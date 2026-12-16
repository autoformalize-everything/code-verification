/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
-- proof-setup: allow-public-import (`AutoOKRel`, `AutoOKRelAcc`, `AutoExprOKRel` in rules & tactics)
public import Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.RelAbsDomain
-- proof-setup: allow-public-import (shared MetaM utilities used by `auto_expr_v2`/`absint_*`)
public meta import Computational.Proofs.WordRAM.Compile.Auto.AstTactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import ProofLib.Solvers
meta import ProofLib.Solvers

/-!
# Unified Proof-Producing `MetaM` Abstract-Interpretation Walker (`Compile/AutoAbsIntV2/UnifiedWalker`)

Untrusted proof automation (`std3` axioms only — zero `native_decide`, zero `bv_decide`, zero
`unsafe`, default heartbeats). Provides `auto_expr_v2`, `runAutoExprV2`, and `runAutoCompV2`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.UnifiedWalker

open Lean Meta Elab Tactic
open _root_.MainSecurity (Fits)
open _root_.ReductionDsl (Comp Env Expr Iface Ops Sig Ty Var)
open Auto.AbsDomain (AbsEnv AbsVal BaseAbs BoolAbs NatAbs OptTag SumTag)
open Auto.Analyzer (AutoExprOK AutoOK AutoOKAcc IfAbsHooks OpAbsHooks)
open Auto.AstTactic (isNatZero mkBleRefl natLit? peelBindersNoUnfold splitNatAdd stripZeroAddLhs
  tryAssumptionHead unfoldToCtorStop)
open AutoAbsInt.RefinedAnalyzer (extractPathVar)
open RelAbsDomain (AutoExprOKRel AutoOKRel AutoOKRelAcc PostTrue RelTrue
  autoExprOKRel_of_autoExprOK autoExprOK_of_rel autoExprRel_add autoExprRel_and autoExprRel_anyB
  autoExprRel_appendL_le autoExprRel_bool autoExprRel_caseOpt_bot autoExprRel_caseOpt_check
  autoExprRel_caseOpt_join autoExprRel_caseOpt_none autoExprRel_caseOpt_some
  autoExprRel_caseSum_bot autoExprRel_caseSum_check autoExprRel_caseSum_inl
  autoExprRel_caseSum_inr autoExprRel_caseSum_join autoExprRel_cons_le autoExprRel_divK
  autoExprRel_eqN autoExprRel_findB autoExprRel_foldrB_inv autoExprRel_fst autoExprRel_inl
  autoExprRel_inl_check autoExprRel_inr autoExprRel_inr_check autoExprRel_ite_join
  autoExprRel_ite_simple autoExprRel_len autoExprRel_letE autoExprRel_lt autoExprRel_mapB
  autoExprRel_modK autoExprRel_mulK autoExprRel_nat autoExprRel_nil autoExprRel_none
  autoExprRel_none_check autoExprRel_not autoExprRel_op_hook autoExprRel_pair autoExprRel_pair_rel
  autoExprRel_renameM autoExprRel_snd autoExprRel_some autoExprRel_some_check autoExprRel_sub
  autoExprRel_take autoExprRel_tconst autoExprRel_tget autoExprRel_tset_le autoExprRel_unit
  autoExprRel_var autoOKAcc_of_rel autoOKRelAcc_anyM_acc autoOKRelAcc_bind_query_acc
  autoOKRelAcc_bind_ret_acc autoOKRelAcc_bind_sample_acc autoOKRelAcc_bind_val
  autoOKRelAcc_caseOpt_acc autoOKRelAcc_caseOpt_bot autoOKRelAcc_caseOpt_none_acc
  autoOKRelAcc_caseOpt_some_acc autoOKRelAcc_caseSum_acc autoOKRelAcc_caseSum_bot
  autoOKRelAcc_caseSum_inl_acc autoOKRelAcc_caseSum_inr_acc autoOKRelAcc_consumeFirstM_acc
  autoOKRelAcc_findM_acc autoOKRelAcc_foldM_const_acc autoOKRelAcc_ite_acc autoOKRelAcc_ite_bot
  autoOKRelAcc_ite_ff_acc autoOKRelAcc_ite_lt_nat_extract autoOKRelAcc_ite_tt_acc
  autoOKRelAcc_iter_const_acc autoOKRelAcc_mapM_acc autoOKRelAcc_of_autoOK
  autoOKRelAcc_of_autoOKAcc autoOKRelAcc_query_acc autoOKRelAcc_renameM autoOKRelAcc_ret
  autoOKRelAcc_ret_pair_check autoOKRelAcc_sample_acc autoOKRel_of_acc autoOK_of_rel)
open DynSites (SiteD)
open Interface (AnsPred EnvFitsW)

/-! ## §1. Environment Projections & Walker Cut Lemmas -/

/-- Drop the head binding of an environment (threads `RelInv` across `letE`/`bind`/loops). -/
@[expose] def envTl {S : Sig} {t : Ty S} {Γ : List (Ty S)} : Env (t :: Γ) → Env Γ
  | .cons _ ρ => ρ

/-- Extract the head value of an extended environment (`ρ.get .zero`). -/
@[expose] def envHd {S : Sig} {t : Ty S} {Γ : List (Ty S)} (ρ : Env (t :: Γ)) : t.denote :=
  ρ.get .zero

section CutLemmas

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {w : Nat}
  {enc : (b : S.Base) → S.den b → List Bool} {B : BaseAbs S enc}
  {opW : (o : O.Op) → (O.dom o).denote → Nat}

theorem autoExprRel_var_zero {Γ : List (Ty S)} {t : Ty S} {a : AbsVal B t}
    {ε : AbsEnv B Γ} {R : Env (t :: Γ) → Prop} :
    AutoExprOKRel w enc B opW (.cons a ε) R (.var .zero) a PostTrue 0 :=
  autoExprRel_var .zero

theorem autoExprRel_var_succ {Γ : List (Ty S)} {u t : Ty S} {a : AbsVal B u}
    {ε : AbsEnv B Γ} {R : Env (u :: Γ) → Prop} {v : Var Γ t} {U : AbsVal B t}
    {P : Env Γ → t.denote → Prop} {wv : Nat}
    (h : AutoExprOKRel w enc B opW ε (fun _ => True) (.var v) U P wv) :
    AutoExprOKRel w enc B opW (.cons a ε) R (.var (.succ v)) U PostTrue wv := fun ρ hF hρ _ => by
  cases ρ with
  | cons _ ρ' => obtain ⟨_, sv, _, hwv⟩ := h ρ' hF.2 hρ.2 trivial; exact ⟨trivial, sv, trivial, hwv⟩

theorem autoExprRel_weaken_out {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {e : Expr O Γ t} {U₁ U₂ : AbsVal B t} {P₁ P₂ : Env Γ → t.denote → Prop} {w₁ w₂ : Nat}
    (h : AutoExprOKRel w enc B opW ε R e U₁ P₁ w₁) (hle : AbsVal.Le B t U₁ U₂)
    (hP : ∀ ρ, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      AbsVal.Sat B w t U₁ (e.eval ρ) → P₁ ρ (e.eval ρ) → P₂ ρ (e.eval ρ))
    (hw : w₁ ≤ w₂) : AutoExprOKRel w enc B opW ε R e U₂ P₂ w₂ := fun ρ hF hρ hR => by
  obtain ⟨fe, se, pe, hwe⟩ := h ρ hF hρ hR
  exact ⟨fe, AbsVal.sat_mono B w t U₁ U₂ _ hle se, hP ρ hF hρ hR se pe, by bound_solve⟩

theorem autoOKRelAcc_weaken_out {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {W : SiteD O I} {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {c : Comp O I Γ t} {U₁ U₂ : AbsVal B t} {P₁ P₂ : Env Γ → t.denote → Prop}
    {used cap₁ cap₂ : Nat}
    (h : AutoOKRelAcc w enc B A Q W ε R c U₁ P₁ used cap₁) (hle : AbsVal.Le B t U₁ U₂)
    (hP : ∀ ρ y, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      AbsVal.Sat B w t U₁ y → P₁ ρ y → P₂ ρ y)
    (hcap : cap₁ ≤ cap₂) : AutoOKRelAcc w enc B A Q W ε R c U₂ P₂ used cap₂ :=
  h.weaken (AbsEnv.le_refl B ε) (fun _ _ _ hR => hR) hle hP (by bound_solve) hcap

theorem min_self_mul_le {wl K wp wOut : Nat} (h : wl + K * wp ≤ wOut) :
    wl + min K K * wp ≤ wOut := by rw [min_self]; bound_solve

theorem min_left_mul_le {wl K L wp wOut : Nat} (h : wl + K * wp ≤ wOut) :
    wl + min K L * wp ≤ wOut :=
  Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right wp (Nat.min_le_left K L)) wl) (by bound_solve)

end CutLemmas

/-! ## §2. `WalkerCtx`, `WalkerState`, & Shared `MetaM` Utilities -/

private meta def gTyC (g : MVarId) : MetaM Expr :=
  g.withContext do return (← instantiateMVars (← g.getType)).cleanupAnnotations

private meta def assignExact (g : MVarId) (val : Expr) : MetaM Unit := do
  let ok ← g.withContext do isDefEq (← g.getType) (← inferType val)
  unless ok do
    throwError "auto_v2: cannot unify{indentD (MessageData.ofGoal g)}with{indentD (← g.withContext do inferType val)}"
  g.assign val

private meta def tryBacktrackTactic (act : TacticM Bool) : TacticM Bool := do
  let saved ← Tactic.saveState
  if ← (try act catch _ => pure false) then return true
  saved.restore; return false

private meta def tryCloseWithTac (g : MVarId) (mkTac : TacticM (TSyntax `tactic)) : TacticM Bool :=
  tryBacktrackTactic do setGoals [g]; evalTactic (← mkTac); pure (← getGoals).isEmpty

private meta def dsimpGoalWith (dsimpTac? : Option Syntax) (g : MVarId) : TacticM (Option MVarId) := do
  if ← g.isAssigned then return none
  let some tac := dsimpTac? | return some g
  setGoals [g]; try evalTactic tac catch _ => pure ()
  return (← getGoals).head?

private meta def solveEqByDsimp (dsimpTac? : Option Syntax) (gEq : MVarId)
    (whnfIfNone : Bool := false) : TacticM Unit := do
  let some g1 ← dsimpGoalWith dsimpTac? gEq | return
  if ← g1.isAssigned then return
  let some (_, lhs, rhs) := (← gTyC g1).eq? |
    throwError "auto_v2: expected eq goal{indentD (MessageData.ofGoal g1)}"
  if rhs.isMVar then
    let v ← if whnfIfNone && dsimpTac?.isNone then g1.withContext (whnf lhs) else pure lhs
    rhs.mvarId!.assign v
  g1.refl

private meta partial def inspectBoolTag (e : Expr) : MetaM (Option Name) := do
  let e ← whnfCore (← instantiateMVars e).cleanupAnnotations
  match e.getAppFn.constName? with
  | some ``BoolAbs.bot | some ``BoolAbs.tt | some ``BoolAbs.ff | some ``BoolAbs.top =>
      return e.getAppFn.constName?
  | some ``BoolAbs.ofBool =>
      let b ← whnfCore e.getAppArgs.back!
      return if b.isAppOf ``Bool.true then some ``BoolAbs.tt
        else if b.isAppOf ``Bool.false then some ``BoolAbs.ff else none
  | _ => match ← unfoldDefinition? e with | some e' => inspectBoolTag e' | none => return none

private meta def inspectPairFirstTag (e : Expr) : MetaM (Option Name) := do
  let e ← unfoldToCtorStop {} (← instantiateMVars e) 16
  unless e.isAppOf ``Prod.mk && e.getAppArgs.size ≥ 4 do return none
  let mut cur ← whnfCore (← instantiateMVars e.getAppArgs[2]!).cleanupAnnotations
  for _ in [:16] do
    cur := cur.cleanupAnnotations
    if let some n := cur.getAppFn.constName? then
      if let some (.ctorInfo _) := (← getEnv).find? n then return some n
    let some next ← unfoldDefinition? cur | return cur.getAppFn.constName?
    cur ← whnfCore next.cleanupAnnotations
  return cur.getAppFn.constName?

private meta partial def isPathVarExpr (e : Expr) : MetaM Bool := do
  let e ← unfoldToCtorStop {} e 16
  match e.getAppFn.constName? with
  | some ``ReductionDsl.Expr.var => return true
  | some ``ReductionDsl.Expr.fst | some ``ReductionDsl.Expr.snd => isPathVarExpr e.getAppArgs.back!
  | _ => return false

private structure HelperTableV2 where
  stopHeads : NameSet := {}
  entries : Array (Option Name × Expr) := #[]

private structure WalkerCtx where
  H : Expr
  hH : Expr
  G? : Option Expr := none
  hS? : Option Expr := none
  hQ? : Option Expr := none
  hooksTac? : Option Syntax := none
  joinTac? : Option Syntax := none
  baseTac? : Option Syntax := none
  leafTac? : Option Syntax := none
  v1Mode : Bool := false
  hasAutoHyp : Bool := true
  helpers : HelperTableV2 := {}

private structure WalkerState where
  opMemo : Std.HashMap (Expr × Expr) (Array (Expr × Expr)) := {}
  leaves : Array MVarId := #[]
  relLeaves : Array MVarId := #[]

private abbrev WalkM := ReaderT WalkerCtx (StateRefT WalkerState TacticM)

private meta instance : MonadBacktrack (Tactic.SavedState × WalkerState) WalkM where
  saveState := do return (← Tactic.saveState, ← get)
  restoreState s := do s.1.restore; set s.2

private meta def pushLeaf (g : MVarId) : WalkM Unit :=
  modify fun st => { st with leaves := st.leaves.push g }

private meta def pushRelLeaf (g : MVarId) : WalkM Unit :=
  modify fun st => { st with relLeaves := st.relLeaves.push g }

private meta def applyRuleExplicit (g : MVarId) (ruleName : Name) (prefixArgs : Array Expr) :
    MetaM (List MVarId) :=
  g.withContext do
    g.apply (mkAppN (← mkConstWithFreshMVarLevels ruleName) prefixArgs)
      { newGoals := .nonDependentOnly }

private meta def assignTrivPostMVar (g : MVarId) (e : Expr) : MetaM Unit := do
  let e ← instantiateMVars e
  if e.isMVar then
    if let .forallE n1 d1 b1 bi1 := ← g.withContext (whnf (← inferType e)) then
      if let .forallE n2 d2 _ bi2 := ← g.withContext (whnf b1) then
        e.mvarId!.assign (Expr.lam n1 d1 (Expr.lam n2 d2 (mkConst ``True) bi2) bi1)
      else e.mvarId!.assign (Expr.lam n1 d1 (mkConst ``True) bi1)

private meta def setV1PostTrue (gs : Array MVarId) : WalkM Unit := do
  if (← read).v1Mode then
    for g in gs do
      let a := (← gTyC g).getAppArgs
      if a.size == 14 && a[12]!.isMVar then
        a[12]!.mvarId!.assign (mkApp3 (mkConst ``PostTrue) a[0]! a[6]! a[7]!)

private meta def solveSumWorkV2 (g : MVarId) : WalkM Unit := do
  if ← g.isAssigned then return
  let some (g', lhs, rhs) ← stripZeroAddLhs g | return
  let (lhs, rhs) ← g'.withContext do return (← instantiateMVars lhs, ← instantiateMVars rhs)
  if rhs.isMVar then rhs.mvarId!.assign lhs; let _ ← g'.applyConst ``Nat.le_refl
  else if ← isNatZero lhs then let _ ← g'.applyConst ``Nat.zero_le
  else if lhs == rhs then let _ ← g'.applyConst ``Nat.le_refl
  else pushLeaf g'

private meta def solveBranchWorkV2 (gwa gwb : MVarId) : WalkM Unit := do
  match (← stripZeroAddLhs gwa), (← stripZeroAddLhs gwb) with
  | none, none => return
  | some (ga, a, rhs), none =>
      if rhs.isMVar then rhs.mvarId!.assign a; let _ ← ga.applyConst ``Nat.le_refl
      else solveSumWorkV2 ga
  | none, some (gb, b, rhs) =>
      if rhs.isMVar then rhs.mvarId!.assign b; let _ ← gb.applyConst ``Nat.le_refl
      else solveSumWorkV2 gb
  | some (ga, a, rhs), some (gb, b, _) =>
      let a ← ga.withContext (instantiateMVars a); let b ← gb.withContext (instantiateMVars b)
      let rhs ← ga.withContext (instantiateMVars rhs)
      if rhs.isMVar then
        if ← isNatZero a then
          rhs.mvarId!.assign b; let _ ← ga.applyConst ``Nat.zero_le; let _ ← gb.applyConst ``Nat.le_refl
        else if ← isNatZero b then
          rhs.mvarId!.assign a; let _ ← ga.applyConst ``Nat.le_refl; let _ ← gb.applyConst ``Nat.zero_le
        else if a == b then
          rhs.mvarId!.assign a; let _ ← ga.applyConst ``Nat.le_refl; let _ ← gb.applyConst ``Nat.le_refl
        else
          rhs.mvarId!.assign (← ga.withContext do mkAppM ``Max.max #[a, b])
          let _ ← ga.applyConst ``Nat.le_max_left; let _ ← gb.applyConst ``Nat.le_max_right
      else solveSumWorkV2 ga; solveSumWorkV2 gb

private meta def solveSum3WorkV2 (g : MVarId) : WalkM Unit := do
  if ← g.isAssigned then return
  let ty ← gTyC g
  unless ty.isAppOfArity ``LE.le 4 do pushLeaf g; return
  let (lhs, rhs) := (ty.getAppArgs[2]!.cleanupAnnotations, ty.getAppArgs[3]!.cleanupAnnotations)
  if rhs.isMVar then
    let mut assignVal := lhs
    if let some (ab, c) := splitNatAdd lhs then
      if let some (a, b) := splitNatAdd ab then
        if (← isNatZero a) && (← isNatZero b) && (← isNatZero c) then assignVal := mkNatLit 0
    rhs.mvarId!.assign assignVal; let _ ← g.applyConst ``Nat.le_refl
  else pushLeaf g

private meta def propZeroWCap (wCap : Expr) (gw : MVarId) (checkPrefix : Option Expr := none) :
    MetaM Unit := do
  if wCap.isMVar then return
  if let some (wx, wb) := splitNatAdd (← gTyC gw).getAppArgs[2]! then
    if wb.isMVar && (← isNatZero (checkPrefix.getD wx)) then wb.mvarId!.assign wCap

private meta def buildHelperTableV2 (g : MVarId) (terms : Array Term) : TacticM HelperTableV2 :=
  g.withContext do
    let mut stopHeads : NameSet := {}; let mut entries : Array (Option Name × Expr) := #[]
    for t in terms do
      let e ← elabTerm t none
      let body := peelBindersNoUnfold (← instantiateMVars (← inferType e))
      let fn := body.getAppFn.consumeMData; let args := body.getAppArgs
      let idx? :=
        if (fn.isConstOf ``AutoExprOKRel || fn.isConstOf ``AutoOKRel || fn.isConstOf ``AutoOKAcc) &&
            args.size ≥ 4 then some 4
        else if fn.isConstOf ``AutoOKRelAcc && args.size ≥ 5 then some 5
        else if (fn.isConstOf ``AutoExprOK || fn.isConstOf ``AutoOK) && args.size ≥ 3 then some 3
        else none
      let some n := idx?.bind fun k => args[args.size - k]!.consumeMData.getAppFn.consumeMData.constName? |
        throwError "auto_v2: could not extract AST head from helper `{t}`"
      stopHeads := stopHeads.insert n; entries := entries.push (some n, e)
    return { stopHeads, entries }

private meta def unfoldToCtorStopV2 (stopHeads : NameSet) (e : Expr) (fuel : Nat := 32) :
    MetaM Expr :=
  unfoldToCtorStop (stopHeads.insert ``ReductionDsl.Expr.renameM |>.insert ``ReductionDsl.Comp.renameM) e fuel

/-! ## §3. Large-Constant-Safe Arithmetic & Leaf Solvers -/

private meta partial def hasLargeNatLit (e : Expr) : Bool :=
  let e := e.cleanupAnnotations
  match natLit? e with
  | some n => n ≥ 1000000000
  | none =>
      let args := e.getAppArgs
      let powArgs? :=
        if e.isAppOfArity ``HPow.hPow 6 then some (args[4]!, args[5]!)
        else if e.isAppOfArity ``Nat.pow 2 then some (args[0]!, args[1]!) else none
      match powArgs? with
      | some (b, x) => match natLit? x with | some k => k ≥ 30 | none => hasLargeNatLit b || hasLargeNatLit x
      | none => match e with
        | .app f a => hasLargeNatLit f || hasLargeNatLit a
        | .lam _ t b _ | .forallE _ t b _ => hasLargeNatLit t || hasLargeNatLit b
        | .letE _ t v b _ => hasLargeNatLit t || hasLargeNatLit v || hasLargeNatLit b
        | .mdata _ b => hasLargeNatLit b | _ => false

private meta partial def isClosedArithExpr (e : Expr) : Bool :=
  let e := e.cleanupAnnotations
  if e.hasFVar || e.hasMVar then false
  else if (natLit? e).isSome then true
  else
    let args := e.getAppArgs
    match e.getAppFn.constName? with
    | some ``Fits | some ``Nat.add | some ``Nat.mul | some ``Nat.sub | some ``Nat.pow =>
        args.size == 2 && isClosedArithExpr args[0]! && isClosedArithExpr args[1]!
    | some ``LE.le | some ``LT.lt | some ``Max.max | some ``Min.min =>
        args.size == 4 && isClosedArithExpr args[2]! && isClosedArithExpr args[3]!
    | some ``HAdd.hAdd | some ``HMul.hMul | some ``HSub.hSub | some ``HDiv.hDiv
    | some ``HMod.hMod | some ``HPow.hPow =>
        args.size == 6 && isClosedArithExpr args[4]! && isClosedArithExpr args[5]!
    | some ``Interface.opFitsK => true | _ => false

private meta def tryFastNatLe (g : MVarId) (ty lhs rhs : Expr) (checkBle : Bool) : MetaM Bool := do
  if lhs == rhs || (natLit? lhs == natLit? rhs && (natLit? lhs).isSome) ||
      ((natLit? lhs).isNone && (natLit? rhs).isNone &&
        (← g.withContext (withTransparency .reducible (isDefEq lhs rhs)))) then
    let _ ← g.applyConst ``Nat.le_refl; return true
  if ← isNatZero lhs then let _ ← g.applyConst ``Nat.zero_le; return true
  if checkBle && ty.getAppArgs[0]!.cleanupAnnotations.isConstOf ``Nat then
    if let (some na, some nb) := (natLit? lhs, natLit? rhs) then
      if na ≤ nb then g.assign (mkBleRefl na nb); return true
  if lhs.isAppOfArity ``Min.min 4 then
    if lhs.getAppArgs[2]! == rhs then let _ ← g.applyConst ``Nat.min_le_left; return true
    if lhs.getAppArgs[3]! == rhs then let _ ← g.applyConst ``Nat.min_le_right; return true
  return false

private meta partial def solveArithV2 (g : MVarId) : TacticM Bool := do
  if ← g.isAssigned then return true
  if ← tryAssumptionHead g then return true
  tryBacktrackTactic do
    setGoals [g]
    try evalTactic (← `(tactic| dsimp only [AutoAbsInt.RefinedAnalyzer.AbsEnv.refineNatLt,
      AutoAbsInt.RefinedAnalyzer.AbsVal.refineNatLt, NatAbs.cap, AbsVal.join, AbsVal.bot,
      NatAbs.join, NatAbs.sub, NatAbs.addMul])) catch _ => pure ()
    try evalTactic (← `(tactic| simp only [Nat.zero_add, Nat.add_zero, Nat.zero_mul, Nat.mul_zero, min_self]))
    catch _ => pure ()
    let gs ← getGoals
    if gs.isEmpty then return true
    let g1 := gs.head!; let ty ← gTyC g1
    if ty.isAppOfArity ``LE.le 4 then
      let lhs := ty.getAppArgs[2]!.cleanupAnnotations; let rhs := ty.getAppArgs[3]!.cleanupAnnotations
      if ← tryFastNatLe g1 ty lhs rhs false then return true
      if lhs.isAppOfArity ``Max.max 4 then
        if ← tryBacktrackTactic do
          let [gA, gB] ← g1.applyConst ``max_le | return false
          pure ((← solveArithV2 gA) && (← solveArithV2 gB))
        then return true
      if rhs.isAppOfArity ``Max.max 4 then
        for lem in #[``le_max_of_le_left, ``le_max_of_le_right] do
          if ← tryBacktrackTactic do
            let [gB] ← g1.applyConst lem | return false
            solveArithV2 gB
          then return true
    if ty.isAppOf ``Fits || isClosedArithExpr ty then
      if ← tryBacktrackTactic do
        let gN ←
          if ty.isAppOfArity ``Fits 2 && !ty.getAppArgs[1]!.hasFVar && !ty.getAppArgs[1]!.hasMVar then
            g1.change (mkApp2 ty.getAppFn ty.getAppArgs[0]! (← g1.withContext (whnf ty.getAppArgs[1]!)))
          else if ty.isAppOfArity ``LE.le 4 || ty.isAppOfArity ``LT.lt 4 then
            let lArg := ty.getAppArgs[2]!; let rArg := ty.getAppArgs[3]!
            if !lArg.hasFVar && !lArg.hasMVar && !rArg.hasFVar && !rArg.hasMVar &&
                !lArg.containsConst (· == ``HPow.hPow) && !rArg.containsConst (· == ``HPow.hPow) then
              g1.change (mkAppN ty.getAppFn #[ty.getAppArgs[0]!, ty.getAppArgs[1]!,
                ← g1.withContext (whnf lArg), ← g1.withContext (whnf rArg)])
            else pure g1
          else pure g1
        tryCloseWithTac gN (if ty.isAppOf ``Fits then `(tactic| (unfold Fits; norm_num)) else `(tactic| norm_num))
      then return true
    if ← tryCloseWithTac g1 (if ty.isAppOf ``Fits then `(tactic| (unfold Fits; linarith)) else `(tactic| linarith)) then
      return true
    if !hasLargeNatLit ty && !ty.isAppOf ``Fits then
      if ← tryCloseWithTac g1 `(tactic| omega) then return true
    return false

private meta partial def whnfStopPred (e : Expr) (fuel : Nat := 16) : MetaM Expr := do
  let mut cur ← whnfCore e.cleanupAnnotations
  for _ in [:fuel] do
    cur := cur.cleanupAnnotations
    match cur.getAppFn.constName? with
    | some ``Fits | some ``LE.le | some ``LT.lt | some ``And | some ``Or
    | some ``Eq | some ``True | some ``False => return cur
    | _ => match ← unfoldDefinition? cur with
        | some next => cur ← whnfCore next.cleanupAnnotations | none => return cur
  return cur

private meta partial def solveAbsLeafV2 (ctx : WalkerCtx) (g : MVarId)
    (leafMemo? : Option (Nat × IO.Ref (Std.HashMap Expr Expr)) := none) :
    TacticM (Array MVarId) := do
  if ← g.isAssigned then return #[]
  let memoLookup (gM : MVarId) : MetaM (Option Expr) := do
    let some (rootSz, ref) := leafMemo? | return none
    if (← gM.getDecl).lctx.size != rootSz then return none
    let tyM ← gTyC gM
    if tyM.hasMVar then return none
    if let some pf := (← ref.get).get? tyM then gM.assign pf; return none
    return some tyM
  let memoStore (tyM? : Option Expr) (gM : MVarId) : MetaM Unit := do
    let (some (_, ref), some tyM) := (leafMemo?, tyM?) | return
    if ← gM.isAssigned then
      let pf ← instantiateMVars (mkMVar gM)
      if !pf.hasMVar then ref.modify (·.insert tyM pf)
  let topKey? ← memoLookup g
  if ← g.isAssigned then return #[]
  if ← tryAssumptionHead g then memoStore topKey? g; return #[]
  let runLeaf (gLeaf : MVarId) : TacticM (Array MVarId) := do
    let leafKey? ← memoLookup gLeaf
    if ← gLeaf.isAssigned then return #[]
    if !ctx.v1Mode then if ← solveArithV2 gLeaf then return #[]
    let some tac := ctx.leafTac? |
      throwError "auto_v2: unhandled leaf goal:{indentD (MessageData.ofGoal gLeaf)}"
    setGoals [gLeaf]; evalTactic tac
    let rem ← getGoals
    if rem.isEmpty then memoStore leafKey? gLeaf; return #[]
    throwError "auto_v2: leaf tactic left {rem.length} goal(s); first:{indentD (MessageData.ofGoal rem.head!)}"
  let dsimpStep (origTy : Expr) (useBase : Bool) (mkTac : TacticM (TSyntax `tactic)) :
      TacticM (Array MVarId) := do
    setGoals [g]; try evalTactic (← mkTac) catch _ => pure ()
    if useBase then if let some d := ctx.baseTac? then try evalTactic d catch _ => pure ()
    let gs ← getGoals
    if gs.isEmpty then return #[]
    let out ←
      if gs.length == 1 then
        let g' := gs.head!
        if (← g'.withContext do instantiateMVars (← g'.getType)) != origTy then
          solveAbsLeafV2 ctx g' leafMemo?
        else runLeaf g'
      else do
        let mut acc : Array MVarId := #[]
        for g' in gs do acc := acc ++ (← solveAbsLeafV2 ctx g' leafMemo?)
        pure acc
    if out.isEmpty then memoStore topKey? g
    return out
  let dsimpAbs (origTy : Expr) (useBase : Bool) :=
    dsimpStep origTy useBase `(tactic| dsimp only [AbsVal.Le, AbsVal.Caps, AbsVal.bot, NatAbs.Le,
      NatAbs.join, BoolAbs.Le, BoolAbs.bot, BoolAbs.ofBool, BoolAbs.and, BoolAbs.not, BoolAbs.join,
      OptTag.Le, OptTag.bot, OptTag.join, SumTag.Le, SumTag.bot, SumTag.join])
  let ty ← gTyC g
  if ty.isAppOf ``True then g.assign (mkConst ``True.intro); return #[]
  if !ctx.v1Mode && (ty.isAppOf ``OpAbsHooks.opCond || ty.isAppOf ``IfAbsHooks.qDomCond ||
      ty.isAppOf ``IfAbsHooks.smpCond) then
    let tyW ← g.withContext (whnfStopPred ty)
    if tyW != ty then return ← solveAbsLeafV2 ctx (← g.change tyW)
  if let some (eqTy, a, b) := ty.eq? then
    if a == b || (eqTy.isConstOf ``Bool && (← g.withContext (isDefEq a b))) ||
        (← g.withContext (withTransparency .reducible (isDefEq a b))) then g.refl; return #[]
  if let .forallE _ dom body _ := ty then
    if !body.hasLooseBVars then
      if let some (_, a, b) := dom.cleanupAnnotations.eq? then
        let (aW, bW) ← if ctx.v1Mode then pure (a, b) else g.withContext do pure (← whnf a, ← whnf b)
        if (aW.isAppOf ``Bool.false && bW.isAppOf ``Bool.true) ||
            (aW.isAppOf ``Bool.true && bW.isAppOf ``Bool.false) then
          let (_, g1) ← g.intro1; g1.contradiction; return #[]
      if let some (_, a, b) := body.cleanupAnnotations.eq? then
        if a == b || (!ctx.v1Mode && (← g.withContext (withTransparency .reducible (isDefEq a b)))) then
          let (_, g1) ← g.intro1; g1.refl; return #[]
  if ty.isAppOf ``And then
    let [g1, g2] ← g.applyConst ``And.intro | return #[]
    let res := (← solveAbsLeafV2 ctx g1 leafMemo?) ++ (← solveAbsLeafV2 ctx g2 leafMemo?)
    if res.isEmpty then memoStore topKey? g
    return res
  if ty.isAppOfArity ``Or 2 then
    for ctor in #[``Or.inl, ``Or.inr] do
      if ← tryBacktrackTactic do
        let [g1] ← g.applyConst ctor | return false
        let r1 ← solveAbsLeafV2 ctx g1 leafMemo?
        pure (r1.isEmpty && (← g1.isAssigned) && (← getMVars (mkMVar g1)).isEmpty)
      then memoStore topKey? g; return #[]
    return ← runLeaf g
  if ty.isAppOf ``AbsVal.Le then
    let args := ty.getAppArgs
    if args.size ≥ 2 && (args[args.size - 2]! == args[args.size - 1]! ||
        (← g.withContext (withTransparency .reducible (isDefEq args[args.size - 2]! args[args.size - 1]!)))) then
      let _ ← g.applyConst ``AbsVal.le_refl; return #[]
    return ← dsimpAbs ty true
  if ty.isAppOf ``AbsVal.Caps then return ← dsimpAbs ty true
  if ty.isAppOf ``NatAbs.Le || ty.isAppOf ``BoolAbs.Le || ty.isAppOf ``OptTag.Le ||
      ty.isAppOf ``SumTag.Le then return ← dsimpAbs ty false
  if ty.isAppOfArity ``LE.le 4 then
    let lhs := ty.getAppArgs[2]!.cleanupAnnotations; let rhs := ty.getAppArgs[3]!.cleanupAnnotations
    if ctx.v1Mode then if ← tryFastNatLe g ty lhs rhs true then return #[]
    if lhs.isAppOfArity ``Max.max 4 then
      let [g1, g2] ← g.applyConst ``max_le | return ← runLeaf g
      let res := (← solveAbsLeafV2 ctx g1 leafMemo?) ++ (← solveAbsLeafV2 ctx g2 leafMemo?)
      if res.isEmpty then memoStore topKey? g
      return res
    let hasBotOrJoin (e : Expr) := e.containsConst (· == ``AbsVal.bot) || e.containsConst (· == ``AbsVal.join)
    if !ty.getAppArgs[0]!.cleanupAnnotations.isConstOf ``Nat || hasBotOrJoin lhs || hasBotOrJoin rhs then
      return ← dsimpStep ty true `(tactic| dsimp only [AbsVal, AbsVal.bot, AbsVal.join])
  runLeaf g

private meta partial def isTrivPred (head : Name) (e : Expr) : Bool :=
  let e := e.headBeta.cleanupAnnotations
  if e.isAppOf head || e.isConstOf ``True then true
  else match e with | .lam _ _ b _ => isTrivPred head b | _ => false

private meta def normTrivRelPost (g : MVarId) (ty : Expr) (ctxIdx tyIdx rIdx pIdx : Nat) :
    MetaM (MVarId × Expr) := do
  let args := ty.getAppArgs
  let fixR := !args[rIdx]!.isAppOf ``RelTrue && isTrivPred ``RelTrue args[rIdx]!
  let fixP := !args[pIdx]!.isAppOf ``PostTrue && isTrivPred ``PostTrue args[pIdx]!
  if !fixR && !fixP then return (g, ty)
  let args' := if fixR then args.set! rIdx (mkApp2 (mkConst ``RelTrue) args[0]! args[ctxIdx]!) else args
  let args'' := if fixP then args'.set! pIdx (mkApp3 (mkConst ``PostTrue) args[0]! args[ctxIdx]! args[tyIdx]!) else args'
  let ty' := mkAppN ty.getAppFn args''
  return (← g.change ty', ty')

private meta def isTrivGoalTy (ty : Expr) : Bool :=
  ty.isAppOf ``True || ty.isAppOf ``PostTrue || ty.isAppOf ``RelTrue

private meta def solveRelLeafV2 (ctx : WalkerCtx) (g : MVarId) : TacticM (Array MVarId) := do
  if ← g.isAssigned then return #[]
  let (_, g1) ← g.intros; let ty ← gTyC g1
  if isTrivGoalTy ty then g1.assign (mkConst ``True.intro); return #[]
  if ctx.v1Mode then
    let tyW := (← g1.withContext (whnfCore ty)).cleanupAnnotations
    if isTrivGoalTy tyW then g1.assign (mkConst ``True.intro); return #[]
    if tyW.getAppFn.isMVar then
      assignTrivPostMVar g1 tyW.getAppFn
      if isTrivGoalTy (← g1.withContext (whnfCore (← gTyC g1))).cleanupAnnotations then
        g1.assign (mkConst ``True.intro); return #[]
  if ← tryAssumptionHead g1 then return #[]
  setGoals [g1]
  try evalTactic (← `(tactic| dsimp only [PostTrue, RelTrue, envHd, envTl, ReductionDsl.Env.get,
    ReductionDsl.Expr.eval, ReductionDsl.Ty.denote, AutoAbsInt.RefinedAnalyzer.PathProj.eval] at *))
  catch _ => pure ()
  let gs ← getGoals
  if gs.isEmpty then return #[]
  let g2 := gs.head!
  if (← gTyC g2).isAppOf ``True then g2.assign (mkConst ``True.intro); return #[]
  if (← tryAssumptionHead g2) || (← solveArithV2 g2) then return #[]
  throwError "auto_v2: unsolved relational leaf:{indentD (MessageData.ofGoal g2)}"

private meta def closeTrivRelImp (g : MVarId) : TacticM Unit := do
  if ← g.isAssigned then return
  let (_, g1) ← g.intros; let fn := (← gTyC g1).getAppFn
  if fn.isMVar then
    if let .forallE nm dom _ bi := ← g1.withContext (whnf (← inferType fn)) then
      let domC := dom.cleanupAnnotations
      fn.mvarId!.assign (if domC.isAppOfArity ``Env 2 then
          mkApp2 (mkConst ``RelTrue) domC.getAppArgs[0]! domC.getAppArgs[1]!
        else Expr.lam nm dom (mkConst ``True) bi)
      g1.assign (mkConst ``True.intro); return
  if (← gTyC g1).isAppOf ``True then g1.assign (mkConst ``True.intro); return
  if ← tryAssumptionHead g1 then return
  throwError "auto_v2: could not auto-close relational goal:{indentD (MessageData.ofGoal g1)}"

private meta def closeRelBranch (keep : Bool) (g : MVarId) (mkPred : MetaM Expr) : WalkM Unit := do
  if (← read).v1Mode || !keep then closeTrivRelImp g; return
  if ← g.isAssigned then return
  let (_, g1) ← g.intros; let fn := (← gTyC g1).getAppFn
  if fn.isMVar then
    fn.mvarId!.assign (← mkPred)
    let g2 ← g1.change (← g1.withContext do whnfCore (← instantiateMVars (← g1.getType)))
    let ok ← tryCloseWithTac g2 `(tactic| (
      (try dsimp only [envHd, envTl, ReductionDsl.Env.get, RelTrue, PostTrue]);
      repeat (first | exact trivial | rfl | assumption | refine ⟨?_, ?_⟩)))
    if !ok then pushRelLeaf g2
    return
  pushRelLeaf g

/-! ## §4. Helper Dispatch, Hook Memoization, & Complete 32+-`Expr` Walker -/

private meta def tryApplyMaybeLegacy (g : MVarId) (lem : Expr) (exactOnly : Bool := false) :
    WalkM (Option (Array MVarId)) := do
  let tC ← gTyC g; let gHead := tC.getAppFn.constName?
  let lHead := (peelBindersNoUnfold (← g.withContext do instantiateMVars (← inferType lem))).getAppFn.consumeMData.constName?
  let runRule (act : WalkM (Array MVarId)) : WalkM (Option (Array MVarId)) := do
    let saved ← saveState
    try
      let gs ← act
      if exactOnly && !gs.isEmpty then throwError ""
      return some gs
    catch _ => restoreState saved; return none
  if lHead == gHead then
    if let some gs ← runRule (do return (← g.apply lem { newGoals := .nonDependentOnly }).toArray) then
      return some gs
  if tC.isAppOfArity ``AutoExprOKRel 14 && lHead == some ``AutoExprOK then
    if let some gs ← runRule (do
        let [gLeg] ← applyRuleExplicit g ``autoExprOKRel_of_autoExprOK tC.getAppArgs[:6] | throwError ""
        return (← gLeg.apply lem { newGoals := .nonDependentOnly }).toArray) then return some gs
  if tC.isAppOfArity ``AutoOKRelAcc 20 then
    if lHead == some ``AutoOKAcc then
      if let some gs ← runRule (do
          let [gLeg] ← applyRuleExplicit g ``autoOKRelAcc_of_autoOKAcc tC.getAppArgs[:11] | throwError ""
          return (← gLeg.apply lem { newGoals := .nonDependentOnly }).toArray) then return some gs
    if lHead == some ``AutoOK then
      if let some gs ← runRule (do
          let [gLeg, gW] ← applyRuleExplicit g ``autoOKRelAcc_of_autoOK tC.getAppArgs[:11] | throwError ""
          let gs ← gLeg.apply lem { newGoals := .nonDependentOnly }; solveSumWorkV2 gW
          return gs.toArray) then return some gs
  return none

private meta def tryWeakenApply (g : MVarId) (lem : Expr) (head : Name) (arity pfxLen : Nat)
    (wRule : Name) (exactOnly : Bool := false) : WalkM (Option (Array MVarId)) := do
  let tyC ← gTyC g
  unless tyC.isAppOfArity head arity do return none
  let saved ← saveState
  try
    let [gIn, gLe, gP, gW] ← applyRuleExplicit g wRule tyC.getAppArgs[:pfxLen] | throwError ""
    let some gs ← tryApplyMaybeLegacy gIn lem exactOnly | throwError ""
    pushLeaf gLe; pushRelLeaf gP; solveSumWorkV2 gW
    return some gs
  catch _ => restoreState saved; return none

private meta def tryHelperOnV2 (astHead : Option Name) (g : MVarId) : WalkM (Option (Array MVarId)) := do
  let ctx ← read
  let some hd := astHead | return none
  unless ctx.helpers.stopHeads.contains hd do return none
  for (h?, lem) in ctx.helpers.entries do
    if h? == some hd then
      if let some gs ← tryApplyMaybeLegacy g lem then return some gs
      if let some gs ← tryWeakenApply g lem ``AutoExprOKRel 14 6 ``autoExprRel_weaken_out then return some gs
      if let some gs ← tryWeakenApply g lem ``AutoOKRelAcc 20 11 ``autoOKRelAcc_weaken_out then return some gs
  return none

private meta def tryAssumptionOrLegacy (g : MVarId) : WalkM Bool := do
  if !(← read).hasAutoHyp then return false
  if ← tryAssumptionHead g then return true
  let tyC ← gTyC g
  let (targetExpr?, matchSpecs) : Option Expr × Array (Name × Nat × Nat) :=
    if tyC.isAppOfArity ``AutoExprOKRel 14 then (some tyC.getAppArgs[10]!, #[(``AutoExprOK, 12, 9)])
    else if tyC.isAppOfArity ``AutoOKRelAcc 20 then
      (some tyC.getAppArgs[15]!, #[(``AutoOKAcc, 18, 14), (``AutoOK, 17, 14)])
    else (none, #[])
  let some goalAst := targetExpr? | return false
  let hyps : Array Expr ← g.withContext do
    let mut out : Array Expr := #[]
    for ldecl in ← getLCtx do
      if ldecl.isImplementationDetail then continue
      let hTy := (← instantiateMVars ldecl.type).cleanupAnnotations
      for (nm, ar, idx) in matchSpecs do
        if hTy.isAppOfArity nm ar then
          let he := hTy.getAppArgs[idx]!
          if he == goalAst || (← withTransparency .reducible (isDefEq he goalAst)) then
            out := out.push ldecl.toExpr
    return out
  for h in hyps do
    if (← tryApplyMaybeLegacy g h true).isSome then return true
    if tyC.isAppOfArity ``AutoExprOKRel 14 then
      if (← tryWeakenApply g h ``AutoExprOKRel 14 6 ``autoExprRel_weaken_out true).isSome then
        return true
  return false

private meta def unfoldOrApplyHelperV2 (g : MVarId) (raw : Expr) (fuel : Nat := 32) :
    WalkM (Sum (Array MVarId) Expr) := do
  let ctx ← read
  let mut cur ← g.withContext do unfoldToCtorStopV2 ctx.helpers.stopHeads raw
  for _ in [:fuel] do
    let hd := cur.getAppFn.constName?
    if let some gs ← tryHelperOnV2 hd g then return .inl gs
    match hd with
    | some n =>
        if ctx.helpers.stopHeads.contains n then
          let some next ← g.withContext (unfoldDefinition? cur) |
            throwError "auto_v2: helper for `{n}` failed and `{n}` cannot be unfolded in{indentD (MessageData.ofGoal g)}"
          cur ← g.withContext do unfoldToCtorStopV2 ctx.helpers.stopHeads next
        else return .inr cur
    | none => return .inr cur
  throwError "auto_v2: exceeded unfold fuel resolving `{cur.getAppFn}` in{indentD (MessageData.ofGoal g)}"

private meta def solveOpHookMemo (tagExpr aExpr : Expr) (gs : Array MVarId) : WalkM Unit := do
  let ctx ← read
  if ctx.v1Mode then
    for g in gs do solveEqByDsimp ctx.hooksTac? g false
    return
  let g0 := gs[0]!
  let key := ((← g0.withContext (instantiateMVars tagExpr)).cleanupAnnotations,
    (← g0.withContext (instantiateMVars aExpr)).cleanupAnnotations)
  if let some entry := (← get).opMemo.get? key then
    if entry.size == gs.size then
      let saved ← saveState
      let ok ← try
        for i in [:gs.size] do
          let (val, pf) := entry[i]!; let gi := gs[i]!
          if let some (_, _, rhs) := (← gi.withContext do instantiateMVars (← gi.getType)).eq? then
            if rhs.isMVar then rhs.mvarId!.assign val
          assignExact gi pf
        pure true
      catch _ => pure false
      if ok then return
      restoreState saved
  for g in gs do solveEqByDsimp ctx.hooksTac? g true
  let mut entry : Array (Expr × Expr) := #[]
  for g in gs do
    let pf ← instantiateMVars (mkMVar g)
    let some (_, _, rhs) := (← g.withContext do instantiateMVars (← g.getType)).eq? | return
    entry := entry.push (rhs, pf)
  modify fun st => { st with opMemo := st.opMemo.insert key entry }

private meta def withExtEnvPred (gBr : MVarId) (ctxIdx : Nat)
    (mkBody : Expr → Expr → MetaM Expr) : MetaM Expr :=
  gBr.withContext do
    let t' ← gTyC gBr
    withLocalDeclD `ρ' (← mkAppM ``Env #[t'.getAppArgs[ctxIdx]!]) fun ρ' => do
      mkLambdaFVars #[ρ'] (← mkBody ρ' (← mkAppM ``envTl #[ρ']))

private meta def mkCasePred (kind : Nat) (gBr : MVarId) (ctxIdx : Nat) (rEnv scrE : Expr) :
    MetaM Expr :=
  if kind == 0 then
    gBr.withContext do
      let t' ← gTyC gBr
      withLocalDeclD `ρ (← mkAppM ``Env #[t'.getAppArgs[ctxIdx]!]) fun ρ => do
        let eEv ← mkAppM ``ReductionDsl.Expr.eval #[scrE, ρ]
        let eTy ← whnf (← inferType eEv)
        mkLambdaFVars #[ρ] (← mkAppM ``And #[mkApp rEnv ρ,
          ← mkEq eEv (← mkAppOptM ``Option.none #[some eTy.getAppArgs[0]!])])
  else
    withExtEnvPred gBr ctxIdx fun ρ' tl => do
      let v0 ← mkAppM ``envHd #[ρ']; let eEv ← mkAppM ``ReductionDsl.Expr.eval #[scrE, tl]
      let rhs ←
        if kind == 1 then mkAppM ``Option.some #[v0]
        else
          let eTy ← whnf (← inferType eEv)
          mkAppOptM (if kind == 2 then ``Sum.inl else ``Sum.inr)
            #[some eTy.getAppArgs[0]!, some eTy.getAppArgs[1]!, some v0]
      mkAppM ``And #[mkApp rEnv tl, ← mkEq eEv rhs]

private meta def unaryExprRules : List (Name × Name) := [
  (``ReductionDsl.Expr.not, ``autoExprRel_not), (``ReductionDsl.Expr.fst, ``autoExprRel_fst),
  (``ReductionDsl.Expr.snd, ``autoExprRel_snd), (``ReductionDsl.Expr.some, ``autoExprRel_some),
  (``ReductionDsl.Expr.inl, ``autoExprRel_inl), (``ReductionDsl.Expr.inr, ``autoExprRel_inr),
  (``ReductionDsl.Expr.len, ``autoExprRel_len), (``ReductionDsl.Expr.tconst, ``autoExprRel_tconst)]

private meta def binaryExprRules : List (Name × Name) := [
  (``ReductionDsl.Expr.and, ``autoExprRel_and), (``ReductionDsl.Expr.sub, ``autoExprRel_sub),
  (``ReductionDsl.Expr.lt, ``autoExprRel_lt), (``ReductionDsl.Expr.eqN, ``autoExprRel_eqN),
  (``ReductionDsl.Expr.pair, ``autoExprRel_pair), (``ReductionDsl.Expr.take, ``autoExprRel_take),
  (``ReductionDsl.Expr.tget, ``autoExprRel_tget)]

mutual

private meta partial def synthScrV2 (g : MVarId) (pfx : Array Expr)
    (ctxE envE rEnvE scrTy scr : Expr) : WalkM (Expr × Expr × Expr) := do
  let scrU ← g.withContext do mkFreshExprMVar (some (mkApp4 (mkConst ``AbsVal) pfx[0]! pfx[3]! pfx[4]! scrTy))
  let postTy := Expr.forallE `_ (← g.withContext do mkAppM ``Env #[ctxE])
    (Expr.forallE `_ (← g.withContext do mkAppM ``ReductionDsl.Ty.denote #[scrTy]) (mkSort .zero) .default) .default
  let scrP ← g.withContext do mkFreshExprMVar (some postTy)
  let scrW ← g.withContext do mkFreshExprMVar (some (mkConst ``Nat))
  let scrMVar ← g.withContext do
    mkFreshExprSyntheticOpaqueMVar (mkAppN (mkConst ``AutoExprOKRel [])
      (pfx ++ #[ctxE, scrTy, envE, rEnvE, scr, scrU, scrP, scrW]))
  stepExprRelSynth scrMVar.mvarId!
  return (scrMVar, scrU, scrW)

private meta partial def dispatchExprHelpers (gs : Array MVarId) : WalkM Unit := do
  for g' in gs do
    let tyC ← gTyC g'
    if tyC.isAppOfArity ``AutoExprOKRel 14 then
      if tyC.getAppArgs[11]!.isMVar then stepExprRelSynth g' else stepExprRelCheck g'
    else if tyC.isAppOf ``AutoExprOK then
      let [gR] ← g'.applyConst ``autoExprOK_of_rel { newGoals := .nonDependentOnly } | pushLeaf g'
      let tyR ← gTyC gR
      if tyR.isAppOfArity ``AutoExprOKRel 14 then
        assignTrivPostMVar gR tyR.getAppArgs[12]!
        if tyR.getAppArgs[11]!.isMVar then stepExprRelSynth gR else stepExprRelCheck gR
      else pushLeaf gR
    else pushLeaf g'

private meta partial def stepExprCase (check isOpt : Bool) (g : MVarId)
    (args pfx : Array Expr) (e : Expr) : WalkM Unit := do
  let ctx ← read
  let eArgs := e.getAppArgs; let scrE := eArgs[eArgs.size - 3]!; let rEnv := args[9]!
  let scrTy := if isOpt then mkApp2 (mkConst ``ReductionDsl.Ty.opt) args[0]! eArgs[eArgs.size - 5]!
    else mkApp3 (mkConst ``ReductionDsl.Ty.sum) args[0]! eArgs[eArgs.size - 6]! eArgs[eArgs.size - 5]!
  let (scrMVar, scrU, scrW) ← synthScrV2 g pfx args[6]! args[8]! rEnv scrTy scrE
  let keepRel := if check then !(isTrivPred ``RelTrue rEnv && isTrivPred ``PostTrue args[12]!) else !isTrivPred ``RelTrue rEnv
  let stepBr (gb : MVarId) := if check then stepExprRelCheck gb else stepExprRelSynth gb
  let propW (gw : MVarId) : WalkM Unit := if check then propZeroWCap args[13]! gw (some scrW) else pure ()
  let (botT, t1, t2, k1, k2, rBot, r1, r2, rBoth) :=
    if isOpt then
      (``OptTag.bot, ``OptTag.none, ``OptTag.some, 0, 1, ``autoExprRel_caseOpt_bot,
        ``autoExprRel_caseOpt_none, ``autoExprRel_caseOpt_some,
        if check then ``autoExprRel_caseOpt_check else ``autoExprRel_caseOpt_join)
    else
      (``SumTag.bot, ``SumTag.inl, ``SumTag.inr, 2, 3, ``autoExprRel_caseSum_bot,
        ``autoExprRel_caseSum_inl, ``autoExprRel_caseSum_inr,
        if check then ``autoExprRel_caseSum_check else ``autoExprRel_caseSum_join)
  let tag? ← g.withContext (inspectPairFirstTag scrU)
  if tag? == some botT then g.assign (← g.withContext do mkAppM rBot #[scrMVar])
  else if tag? == some t1 && isOpt then
    let [ge, g1, gw] ← applyRuleExplicit g r1 pfx | throwError "auto_expr_v2: case.1"
    assignExact ge scrMVar; propW gw; stepBr g1; solveSumWorkV2 gw
  else if tag? == some t1 || tag? == some t2 then
    let (r, k) := if tag? == some t1 then (r1, k1) else (r2, k2)
    let [ge, gR, gBr, gw] ← applyRuleExplicit g r pfx | throwError "auto_expr_v2: case.12"
    assignExact ge scrMVar; closeRelBranch keepRel gR (mkCasePred k gBr 6 rEnv scrE)
    propW gw; stepBr gBr; solveSumWorkV2 gw
  else if check then
    let [ge, gR1, gR2, g1, g2, gw1, gw2] ← applyRuleExplicit g rBoth pfx | throwError "auto_expr_v2: case"
    assignExact ge scrMVar
    closeRelBranch keepRel gR1 (mkCasePred k1 g1 6 rEnv scrE)
    closeRelBranch keepRel gR2 (mkCasePred k2 g2 6 rEnv scrE)
    propW gw1; propW gw2; stepBr g1; stepBr g2; solveBranchWorkV2 gw1 gw2
  else
    let [ge, g1, g2, gEq, gw1, gw2] ← applyRuleExplicit g rBoth pfx | throwError "auto_expr_v2: case"
    assignExact ge scrMVar; stepBr g1; stepBr g2
    solveEqByDsimp ctx.joinTac? gEq (!ctx.v1Mode); solveBranchWorkV2 gw1 gw2

private meta partial def stepExprRelSynth (g : MVarId) : WalkM Unit := do
  if ← g.isAssigned then return
  if ← tryAssumptionOrLegacy g then return
  let ctx ← read; let ty ← gTyC g
  unless ty.isAppOfArity ``AutoExprOKRel 14 do
    throwError "auto_expr_v2: expected `AutoExprOKRel` goal, got{indentD (MessageData.ofGoal g)}"
  let (g, ty) ← normTrivRelPost g ty 6 7 9 12
  let args := ty.getAppArgs; let pfx := args[:6].toArray
  let e ← match ← unfoldOrApplyHelperV2 g args[10]! with
    | .inl gs => dispatchExprHelpers gs; return | .inr e => pure e
  let applyRule (nm : Name) := applyRuleExplicit g nm pfx
  let some hd := e.getAppFn.constName? |
    throwError "auto_expr_v2: unsupported Expr head `{e.getAppFn}` in{indentD (MessageData.ofGoal g)}"
  if let some r := unaryExprRules.lookup hd then
    let [ge] ← applyRule r | throwError "auto_expr_v2: unary"
    stepExprRelSynth ge; return
  if let some r := binaryExprRules.lookup hd then
    let [ga, gb, gw] ← applyRule r | throwError "auto_expr_v2: binary"
    stepExprRelSynth ga; stepExprRelSynth gb; solveSumWorkV2 gw; return
  match hd with
  | ``ReductionDsl.Expr.var =>
      let v ← g.withContext do unfoldToCtorStopV2 {} e.getAppArgs.back!
      match v.getAppFn.constName? with
      | ``ReductionDsl.Var.zero =>
          let s ← saveState
          try let _ ← applyRule ``autoExprRel_var_zero catch _ => restoreState s; let _ ← applyRule ``autoExprRel_var
      | ``ReductionDsl.Var.succ =>
          let s ← saveState
          try
            let [g'] ← applyRule ``autoExprRel_var_succ | throwError ""
            stepExprRelSynth g'
          catch _ => restoreState s; let _ ← applyRule ``autoExprRel_var
      | _ => let _ ← applyRule ``autoExprRel_var
  | ``ReductionDsl.Expr.unit => let _ ← applyRule ``autoExprRel_unit
  | ``ReductionDsl.Expr.bool => let _ ← applyRule ``autoExprRel_bool
  | ``ReductionDsl.Expr.none => let _ ← applyRule ``autoExprRel_none
  | ``ReductionDsl.Expr.nil => let _ ← applyRule ``autoExprRel_nil
  | ``ReductionDsl.Expr.nat =>
      let [gf] ← applyRule ``autoExprRel_nat | throwError "auto_expr_v2: nat"
      pushLeaf gf
  | ``ReductionDsl.Expr.add =>
      let [ga, gb, gf, gw] ← applyRule ``autoExprRel_add | throwError "auto_expr_v2: add"
      stepExprRelSynth ga; stepExprRelSynth gb; pushLeaf gf; solveSumWorkV2 gw
  | ``ReductionDsl.Expr.mulK =>
      let [gk, ga, gf, gw] ← applyRule ``autoExprRel_mulK | throwError "auto_expr_v2: mulK"
      pushLeaf gk; stepExprRelSynth ga; pushLeaf gf; solveSumWorkV2 gw
  | ``ReductionDsl.Expr.divK | ``ReductionDsl.Expr.modK =>
      let r := if hd == ``ReductionDsl.Expr.divK then ``autoExprRel_divK else ``autoExprRel_modK
      let [gk, ga, gw] ← applyRule r | throwError "auto_expr_v2: div/modK"
      pushLeaf gk; stepExprRelSynth ga; solveSumWorkV2 gw
  | ``ReductionDsl.Expr.cons =>
      let [gx, gl, gLe, gL, gw] ← applyRule ``autoExprRel_cons_le | throwError "auto_expr_v2: cons"
      stepExprRelSynth gx; stepExprRelSynth gl; pushLeaf gLe; pushLeaf gL; solveSumWorkV2 gw
  | ``ReductionDsl.Expr.appendL =>
      let [gK, ga, gb, gLa, gLb, gw] ← applyRule ``autoExprRel_appendL_le | throwError "auto_expr_v2: appendL"
      pushLeaf gK; stepExprRelSynth ga; stepExprRelSynth gb
      let aLa := (← gTyC gLa).getAppArgs; let aLb := (← gTyC gLb).getAppArgs
      if aLa.back!.isMVar then
        let aa := aLa[aLa.size - 2]!; let ab := aLb[aLb.size - 2]!
        aLa.back!.mvarId!.assign (if aa == ab then aa else
          mkApp2 (mkApp4 (mkConst ``AbsVal.join) args[0]! args[3]! args[4]! aLa[aLa.size - 3]!) aa ab)
      pushLeaf gLa; pushLeaf gLb; solveSumWorkV2 gw
  | ``ReductionDsl.Expr.tset =>
      let [gm, gi, gv, gLe, gw] ← applyRule ``autoExprRel_tset_le | throwError "auto_expr_v2: tset"
      stepExprRelSynth gm; stepExprRelSynth gi; stepExprRelSynth gv; pushLeaf gLe; solveSum3WorkV2 gw
  | ``ReductionDsl.Expr.letE =>
      let [gx, gRb, gb, gw] ← applyRule ``autoExprRel_letE | throwError "auto_expr_v2: letE"
      stepExprRelSynth gx; let rEnv := args[9]!
      closeRelBranch (!isTrivPred ``RelTrue rEnv) gRb (withExtEnvPred gb 6 fun _ tl => pure (mkApp rEnv tl))
      stepExprRelSynth gb; solveSumWorkV2 gw
  | ``ReductionDsl.Expr.anyB | ``ReductionDsl.Expr.findB | ``ReductionDsl.Expr.mapB =>
      let r := match hd with
        | ``ReductionDsl.Expr.anyB => ``autoExprRel_anyB
        | ``ReductionDsl.Expr.findB => ``autoExprRel_findB | _ => ``autoExprRel_mapB
      let [gK, gl, gp, gw] ← applyRule r | throwError "auto_expr_v2: loopB"
      pushLeaf gK; stepExprRelSynth gl; stepExprRelSynth gp
      let gw' ← try
        let [g1] ← gw.applyConst (if ctx.v1Mode then ``min_left_mul_le else ``min_self_mul_le)
          { newGoals := .nonDependentOnly } | pure gw
        pure g1
      catch _ => pure gw
      solveSumWorkV2 gw'
  | ``ReductionDsl.Expr.foldrB =>
      let [gK, gl, gz, gzLe, gzInv, gf, gw] ← applyRule ``autoExprRel_foldrB_inv | throwError "auto_expr_v2: foldrB"
      pushLeaf gK; stepExprRelSynth gl; stepExprRelSynth gz
      let zArgs := (← gTyC gzLe).getAppArgs
      if zArgs.size ≥ 2 && zArgs[zArgs.size - 1]!.isMVar then
        zArgs[zArgs.size - 1]!.mvarId!.assign zArgs[zArgs.size - 2]!
      pushLeaf gzLe
      assignTrivPostMVar gzInv (peelBindersNoUnfold (← gzInv.withContext do instantiateMVars (← gzInv.getType))).getAppFn
      pushRelLeaf gzInv; stepExprRelCheck gf; solveSum3WorkV2 gw
  | ``ReductionDsl.Expr.op =>
      let [ge, gCond, gOut, gIo, gWork, gCap, gFit, gw] ←
        applyRuleExplicit g ``autoExprRel_op_hook (pfx ++ #[ctx.H, ctx.hH]) |
          throwError "auto_expr_v2: op (OpAbsHooks)"
      stepExprRelSynth ge
      solveOpHookMemo e.getAppArgs[e.getAppArgs.size - 2]! (← gTyC ge).getAppArgs[11]! #[gOut, gIo, gWork]
      if let some gCond' ← dsimpGoalWith ctx.hooksTac? gCond then pushLeaf gCond'
      if let some gCap' ← dsimpGoalWith ctx.hooksTac? gCap then pushLeaf gCap'
      pushLeaf gFit; solveSumWorkV2 gw
  | ``ReductionDsl.Expr.ite =>
      let [gc, ga, gb, gEq, gwa, gwb] ← applyRule ``autoExprRel_ite_join | throwError "auto_expr_v2: ite"
      stepExprRelSynth gc; stepExprRelSynth ga; stepExprRelSynth gb
      solveEqByDsimp ctx.joinTac? gEq (!ctx.v1Mode); solveBranchWorkV2 gwa gwb
  | ``ReductionDsl.Expr.caseOpt => stepExprCase false true g args pfx e
  | ``ReductionDsl.Expr.caseSum => stepExprCase false false g args pfx e
  | ``ReductionDsl.Expr.renameM =>
      let [gXi, gR, gP, ge] ← applyRule ``autoExprRel_renameM | throwError "auto_expr_v2: renameM"
      pushLeaf gXi; pushRelLeaf gR; pushRelLeaf gP; stepExprRelSynth ge
  | _ => throwError "auto_expr_v2: unsupported Expr head `{e.getAppFn}` in{indentD (MessageData.ofGoal g)}"

private meta partial def stepExprRelCheck (g : MVarId) : WalkM Unit := do
  if ← g.isAssigned then return
  if ← tryAssumptionOrLegacy g then return
  let ty ← gTyC g
  unless ty.isAppOfArity ``AutoExprOKRel 14 do
    throwError "auto_expr_v2: expected `AutoExprOKRel` goal, got{indentD (MessageData.ofGoal g)}"
  let (g, ty) ← normTrivRelPost g ty 6 7 9 12
  let args := ty.getAppArgs; let pfx := args[:6].toArray
  let uRaw := args[11]!; let postRaw := args[12]!; let wCap := args[13]!
  let e ← match ← unfoldOrApplyHelperV2 g args[10]! with
    | .inl gs => dispatchExprHelpers gs; return | .inr e => pure e
  let applyRule (nm : Name) := applyRuleExplicit g nm pfx
  let weaken : WalkM Unit := do
    let [ge, gLe, gP, gW] ← applyRule ``autoExprRel_weaken_out | throwError "auto_expr_v2 check: weaken"
    stepExprRelSynth ge; pushLeaf gLe; pushRelLeaf gP; solveSumWorkV2 gW
  match e.getAppFn.constName? with
  | some ``ReductionDsl.Expr.letE =>
      let [gx, gRb, gb, gw] ← applyRule ``autoExprRel_letE | throwError "auto_expr_v2 check: letE"
      stepExprRelSynth gx; let rEnv := args[9]!; let xExpr := e.getAppArgs[e.getAppArgs.size - 2]!
      closeRelBranch (!(isTrivPred ``RelTrue rEnv && isTrivPred ``PostTrue postRaw)) gRb
        (withExtEnvPred gb 6 fun ρ' tl => do
          mkAppM ``And #[mkApp rEnv tl, ← mkEq (← mkAppM ``envHd #[ρ']) (← mkAppM ``ReductionDsl.Expr.eval #[xExpr, tl])])
      propZeroWCap wCap gw; stepExprRelCheck gb; solveSumWorkV2 gw
  | some ``ReductionDsl.Expr.ite =>
      let [gc, ga, gb, gwa, gwb] ← applyRule ``autoExprRel_ite_simple | throwError "auto_expr_v2 check: ite"
      stepExprRelSynth gc; propZeroWCap wCap gwa; propZeroWCap wCap gwb
      stepExprRelCheck ga; stepExprRelCheck gb; solveBranchWorkV2 gwa gwb
  | some ``ReductionDsl.Expr.caseOpt => stepExprCase true true g args pfx e
  | some ``ReductionDsl.Expr.caseSum => stepExprCase true false g args pfx e
  | some ``ReductionDsl.Expr.pair =>
      if (← g.withContext do unfoldToCtorStopV2 {} uRaw 8).isAppOf ``Prod.mk then
        let [ga, gb, gP, gw] ← applyRule ``autoExprRel_pair_rel | throwError "auto_expr_v2 check: pair"
        setV1PostTrue #[ga, gb]; stepExprRelCheck ga; stepExprRelCheck gb; pushRelLeaf gP; solveSumWorkV2 gw
      else weaken
  | some ``ReductionDsl.Expr.none =>
      if (← g.withContext do unfoldToCtorStopV2 {} uRaw 8).isAppOf ``Prod.mk &&
          ((← read).v1Mode || isTrivPred ``PostTrue postRaw) then
        if wCap.isMVar then wCap.mvarId!.assign (mkNatLit 0)
        let [gTag] ← applyRule ``autoExprRel_none_check | throwError "auto_expr_v2 check: none"
        pushLeaf gTag
      else weaken
  | some ``ReductionDsl.Expr.some | some ``ReductionDsl.Expr.inl | some ``ReductionDsl.Expr.inr =>
      if (← g.withContext do unfoldToCtorStopV2 {} uRaw 8).isAppOf ``Prod.mk &&
          ((← read).v1Mode || isTrivPred ``PostTrue postRaw) then
        let r := match e.getAppFn.constName! with
          | ``ReductionDsl.Expr.some => ``autoExprRel_some_check
          | ``ReductionDsl.Expr.inl => ``autoExprRel_inl_check | _ => ``autoExprRel_inr_check
        let [ge, gTag] ← applyRule r | throwError "auto_expr_v2 check: tag"
        setV1PostTrue #[ge]; stepExprRelCheck ge; pushLeaf gTag
      else weaken
  | _ => weaken

end

/-! ## §5. Complete 13-`Comp` Walker (`runAutoCompV2` for `absint_comp`) -/

private meta def synthCompScr (g : MVarId) (args : Array Expr) (scrTy scr : Expr) :
    WalkM (Expr × Expr) := do
  let pfx := #[args[0]!, args[1]!, args[5]!, args[6]!, args[7]!, ← g.withContext do mkProjection args[10]! `f]
  let (m, u, _) ← synthScrV2 g pfx args[11]! args[13]! args[14]! scrTy scr
  return (m, u)

private meta def solveQuerySampHook (ge gCond gOut gWork gCap : MVarId) : WalkM Unit := do
  let ctx ← read
  stepExprRelSynth ge
  solveEqByDsimp ctx.hooksTac? gOut false
  solveEqByDsimp ctx.hooksTac? gWork false
  if let some gCond' ← dsimpGoalWith ctx.hooksTac? gCond then pushLeaf gCond'
  if let some gCap' ← dsimpGoalWith ctx.hooksTac? gCap then pushLeaf gCap'

private meta def liftToCompAcc? (g : MVarId) : MetaM (Option MVarId) := do
  let ty ← gTyC g
  let liftTriv (gA : MVarId) : MetaM (Option MVarId) := do
    let tyA ← gTyC gA
    if tyA.isAppOfArity ``AutoOKRelAcc 20 then assignTrivPostMVar gA tyA.getAppArgs[17]!
    return some gA
  if ty.isAppOf ``AutoOKRelAcc then return some g
  if ty.isAppOf ``AutoOKRel then
    let [gA] ← g.applyConst ``autoOKRel_of_acc { newGoals := .nonDependentOnly } | return none
    return some gA
  if ty.isAppOf ``AutoOKAcc then
    let [gA] ← g.applyConst ``autoOKAcc_of_rel { newGoals := .nonDependentOnly } | return none
    return ← liftTriv gA
  if ty.isAppOf ``AutoOK then
    let [gR] ← g.applyConst ``autoOK_of_rel { newGoals := .nonDependentOnly } | return none
    let [gA] ← gR.applyConst ``autoOKRel_of_acc { newGoals := .nonDependentOnly } | return none
    return ← liftTriv gA
  return none

private meta partial def stepCompRelAcc (g : MVarId) : WalkM Unit := do
  if ← g.isAssigned then return
  if ← tryAssumptionOrLegacy g then return
  let ctx ← read; let ty ← gTyC g
  unless ty.isAppOfArity ``AutoOKRelAcc 20 do
    throwError "auto_comp_v2: expected `AutoOKRelAcc`{indentD (MessageData.ofGoal g)}"
  let (g, ty) ← normTrivRelPost g ty 11 12 14 17
  let args := ty.getAppArgs; let pfx := args[:11].toArray
  let uRaw := args[16]!; let postRaw := args[17]!
  let c ← match ← unfoldOrApplyHelperV2 g args[15]! with
    | .inl gs =>
        for g' in gs do
          if let some gA ← liftToCompAcc? g' then stepCompRelAcc gA
          else if (← gTyC g').isAppOf ``AutoExprOKRel || (← gTyC g').isAppOf ``AutoExprOK then
            dispatchExprHelpers #[g']
          else pushLeaf g'
        return
    | .inr c => pure c
  let applyRule (nm : Name) := applyRuleExplicit g nm pfx
  let liftBodyAcc (gb : MVarId) (trivPost : Bool) : WalkM Unit := do
    let [gAcc] ← applyRuleExplicit gb ``autoOKRel_of_acc pfx | throwError "auto_comp_v2: autoOKRel_of_acc"
    if trivPost then assignTrivPostMVar gAcc (← gTyC gAcc).getAppArgs[17]!
    stepCompRelAcc gAcc
  let initLoopInv (gInit gRInit gOut : MVarId) : WalkM Unit := do
    let outArgs := (← gTyC gOut).getAppArgs
    if outArgs.size ≥ 2 && outArgs[outArgs.size - 2]!.isMVar then
      let val ← if !uRaw.isMVar then pure uRaw else
        do let iArgs := (← gTyC gInit).getAppArgs; pure iArgs[iArgs.size - 2]!
      outArgs[outArgs.size - 2]!.mvarId!.assign val
    let rInvFn := (peelBindersNoUnfold (← gRInit.withContext do instantiateMVars (← gRInit.getType))).getAppFn
    if rInvFn.isMVar then rInvFn.mvarId!.assign postRaw
    pushLeaf gInit; pushRelLeaf gRInit
  let stepCase (isOpt : Bool) : WalkM Unit := do
    let cArgs := c.getAppArgs; let scrE := cArgs[cArgs.size - 3]!
    let scrTy := if isOpt then mkApp2 (mkConst ``ReductionDsl.Ty.opt) args[0]! cArgs[cArgs.size - 5]!
      else mkApp3 (mkConst ``ReductionDsl.Ty.sum) args[0]! cArgs[cArgs.size - 6]! cArgs[cArgs.size - 5]!
    let (scrMVar, scrU) ← synthCompScr g args scrTy scrE
    let (botT, t1, t2, rBot, r1, r2, rBoth) :=
      if isOpt then (``OptTag.bot, ``OptTag.none, ``OptTag.some, ``autoOKRelAcc_caseOpt_bot,
        ``autoOKRelAcc_caseOpt_none_acc, ``autoOKRelAcc_caseOpt_some_acc, ``autoOKRelAcc_caseOpt_acc)
      else (``SumTag.bot, ``SumTag.inl, ``SumTag.inr, ``autoOKRelAcc_caseSum_bot,
        ``autoOKRelAcc_caseSum_inl_acc, ``autoOKRelAcc_caseSum_inr_acc, ``autoOKRelAcc_caseSum_acc)
    let tag? ← g.withContext (inspectPairFirstTag scrU)
    if tag? == some botT then g.assign (← g.withContext do mkAppM rBot #[scrMVar])
    else if tag? == some t1 || tag? == some t2 then
      let [ge, gR, gUsed, gBr] ← applyRule (if tag? == some t1 then r1 else r2) | throwError "auto_comp_v2: case.1"
      assignExact ge scrMVar; closeTrivRelImp gR; solveSumWorkV2 gUsed; stepCompRelAcc gBr
    else
      let [ge, gR1, gR2, gUsed, g1, g2] ← applyRule rBoth | throwError "auto_comp_v2: case"
      assignExact ge scrMVar; closeTrivRelImp gR1; closeTrivRelImp gR2
      solveSumWorkV2 gUsed; stepCompRelAcc g1; stepCompRelAcc g2
  match c.getAppFn.constName? with
  | some ``ReductionDsl.Comp.ret =>
      let e ← g.withContext do unfoldToCtorStopV2 ctx.helpers.stopHeads c.getAppArgs.back!
      if e.getAppFn.constName? == some ``ReductionDsl.Expr.pair && uRaw.cleanupAnnotations.isAppOf ``Prod.mk then
        let [g1, g2, gP, gPair, gW] ← applyRule ``autoOKRelAcc_ret_pair_check | throwError "auto_comp_v2: ret pair"
        setV1PostTrue #[g1, g2]; stepExprRelCheck g1; stepExprRelCheck g2
        pushRelLeaf gP; solveSumWorkV2 gPair; solveSumWorkV2 gW
      else
        let [ge, gLe, gP, gW] ← applyRule ``autoOKRelAcc_ret | throwError "auto_comp_v2: ret"
        stepExprRelSynth ge; pushLeaf gLe; pushRelLeaf gP; solveSumWorkV2 gW
  | some ``ReductionDsl.Comp.query | some ``ReductionDsl.Comp.sample =>
      let isQ := c.getAppFn.constName! == ``ReductionDsl.Comp.query
      let (some gHook, some hHook) := (ctx.G?, if isQ then ctx.hQ? else ctx.hS?) |
        throwError "auto_comp_v2: missing interface hooks"
      let rule := if isQ then ``autoOKRelAcc_query_acc else ``autoOKRelAcc_sample_acc
      let [ge, gCond, gOut, gWork, gCap, gLe, gP, gW] ← applyRuleExplicit g rule (pfx ++ #[gHook, hHook]) |
        throwError "auto_comp_v2: query/sample"
      solveQuerySampHook ge gCond gOut gWork gCap; pushLeaf gLe; pushRelLeaf gP; solveSumWorkV2 gW
  | some ``ReductionDsl.Comp.bind =>
      let lhs ← g.withContext do unfoldToCtorStopV2 ctx.helpers.stopHeads c.getAppArgs[c.getAppArgs.size - 2]!
      match lhs.getAppFn.constName? with
      | some ``ReductionDsl.Comp.ret =>
          let [ge, gRk, gUsed, gk] ← applyRule ``autoOKRelAcc_bind_ret_acc | throwError "auto_comp_v2: bind ret"
          stepExprRelSynth ge; closeTrivRelImp gRk; solveSumWorkV2 gUsed; stepCompRelAcc gk
      | some ``ReductionDsl.Comp.query | some ``ReductionDsl.Comp.sample =>
          let isQ := lhs.getAppFn.constName! == ``ReductionDsl.Comp.query
          let (some gHook, some hHook) := (ctx.G?, if isQ then ctx.hQ? else ctx.hS?) |
            throwError "auto_comp_v2: missing interface hooks"
          let rule := if isQ then ``autoOKRelAcc_bind_query_acc else ``autoOKRelAcc_bind_sample_acc
          let [ge, gCond, gOut, gWork, gCap, gRk, gUsed, gCapLe, gk] ←
            applyRuleExplicit g rule (pfx ++ #[gHook, hHook]) | throwError "auto_comp_v2: bind query/sample"
          solveQuerySampHook ge gCond gOut gWork gCap; closeTrivRelImp gRk
          solveSumWorkV2 gUsed; pushLeaf gCapLe; stepCompRelAcc gk
      | _ =>
          let [hc, gRk, gUsed, gCapLe, gk] ← applyRule ``autoOKRelAcc_bind_val | throwError "auto_comp_v2: bind"
          liftBodyAcc hc true; closeTrivRelImp gRk; solveSumWorkV2 gUsed; pushLeaf gCapLe; stepCompRelAcc gk
  | some ``ReductionDsl.Comp.ite =>
      let bRaw := c.getAppArgs[c.getAppArgs.size - 3]!
      let b ← g.withContext do unfoldToCtorStopV2 ctx.helpers.stopHeads bRaw
      let mut didRefine := false
      if b.getAppFn.constName? == some ``ReductionDsl.Expr.lt then
        let ltArgs := b.getAppArgs; let lhs := ltArgs[ltArgs.size - 2]!
        let rhs ← g.withContext do unfoldToCtorStopV2 {} ltArgs[ltArgs.size - 1]!
        if rhs.getAppFn.constName? == some ``ReductionDsl.Expr.nat && (← g.withContext (isPathVarExpr lhs)) then
          let saved ← Tactic.saveState
          let extracted? ← try
            let [gHex, gLhs, gFk, gRc, gRd, gUsed, gc, gd] ←
              applyRule ``autoOKRelAcc_ite_lt_nat_extract | pure none
            setGoals [gHex]
            evalTactic (← `(tactic| (try dsimp only [extractPathVar,
              AutoAbsInt.RefinedAnalyzer.PathProj.compFst, AutoAbsInt.RefinedAnalyzer.PathProj.compSnd]); try rfl))
            if (← gHex.isAssigned) && (← getMVars (mkMVar gHex)).isEmpty then
              pure (some (gLhs, gFk, gRc, gRd, gUsed, gc, gd))
            else pure none
          catch _ => pure none
          match extracted? with
          | none => saved.restore
          | some (gLhs, gFk, gRc, gRd, gUsed, gc, gd) =>
              stepExprRelSynth gLhs; pushLeaf gFk; closeTrivRelImp gRc; closeTrivRelImp gRd
              solveSumWorkV2 gUsed; setGoals [gc]
              evalTactic (← `(tactic| try dsimp only [AutoAbsInt.RefinedAnalyzer.AbsEnv.refineNatLt,
                AutoAbsInt.RefinedAnalyzer.AbsVal.refineNatLt]))
              stepCompRelAcc (← getMainGoal); stepCompRelAcc gd; didRefine := true
      if !didRefine then
        let (bMVar, btMVar) ← synthCompScr g args (mkApp (mkConst ``ReductionDsl.Ty.bool) args[0]!) bRaw
        let bTag ← g.withContext (inspectBoolTag btMVar)
        match bTag with
        | some ``BoolAbs.bot => g.assign (← g.withContext do mkAppM ``autoOKRelAcc_ite_bot #[bMVar])
        | some ``BoolAbs.tt | some ``BoolAbs.ff =>
            let [gb, gR, gUsed, gBr] ←
              applyRule (if bTag == some ``BoolAbs.tt then ``autoOKRelAcc_ite_tt_acc else ``autoOKRelAcc_ite_ff_acc) |
                throwError "auto_comp_v2: ite.const"
            assignExact gb bMVar; closeTrivRelImp gR; solveSumWorkV2 gUsed; stepCompRelAcc gBr
        | _ =>
            let [gb, gRc, gRd, gUsed, gc, gd] ← applyRule ``autoOKRelAcc_ite_acc | throwError "auto_comp_v2: ite"
            assignExact gb bMVar; closeTrivRelImp gRc; closeTrivRelImp gRd
            solveSumWorkV2 gUsed; stepCompRelAcc gc; stepCompRelAcc gd
  | some ``ReductionDsl.Comp.caseOpt => stepCase true
  | some ``ReductionDsl.Comp.caseSum => stepCase false
  | some ``ReductionDsl.Comp.iter =>
      let [gN, ge, gInit, gRInit, gBody, gOut, gPOut, gW] ← applyRule ``autoOKRelAcc_iter_const_acc |
        throwError "auto_comp_v2: iter"
      pushLeaf gN; stepExprRelSynth ge; initLoopInv gInit gRInit gOut
      liftBodyAcc gBody false; pushLeaf gOut; pushRelLeaf gPOut; solveSum3WorkV2 gW
  | some ``ReductionDsl.Comp.findM | some ``ReductionDsl.Comp.anyM | some ``ReductionDsl.Comp.mapM =>
      let r := match c.getAppFn.constName! with
        | ``ReductionDsl.Comp.findM => ``autoOKRelAcc_findM_acc
        | ``ReductionDsl.Comp.anyM => ``autoOKRelAcc_anyM_acc | _ => ``autoOKRelAcc_mapM_acc
      let [gK, gl, gb, gOut, gP, gW] ← applyRule r | throwError "auto_comp_v2: loopM"
      pushLeaf gK; stepExprRelSynth gl; liftBodyAcc gb true; pushLeaf gOut; pushRelLeaf gP; solveSum3WorkV2 gW
  | some ``ReductionDsl.Comp.consumeFirstM =>
      let [gK, gl, gp, gmk, gLeMk, gOut, gP, gW] ← applyRule ``autoOKRelAcc_consumeFirstM_acc |
        throwError "auto_comp_v2: consumeFirstM"
      pushLeaf gK; stepExprRelSynth gl; liftBodyAcc gp true; stepExprRelSynth gmk
      pushLeaf gLeMk; pushLeaf gOut; pushRelLeaf gP; solveSum3WorkV2 gW
  | some ``ReductionDsl.Comp.foldM =>
      let [gK, gl, gz, gzLe, gRz, gf, gOut, gPOut, gW] ← applyRule ``autoOKRelAcc_foldM_const_acc |
        throwError "auto_comp_v2: foldM"
      pushLeaf gK; stepExprRelSynth gl; stepExprRelSynth gz; initLoopInv gzLe gRz gOut
      liftBodyAcc gf false; pushLeaf gOut; pushRelLeaf gPOut; solveSum3WorkV2 gW
  | some ``ReductionDsl.Comp.renameM =>
      let [gXi, gR, gP, gc] ← applyRule ``autoOKRelAcc_renameM | throwError "auto_comp_v2: renameM"
      pushLeaf gXi; pushRelLeaf gR; pushRelLeaf gP; stepCompRelAcc gc
  | _ => throwError "auto_comp_v2: unsupported Comp head `{c.getAppFn}` in{indentD (MessageData.ofGoal g)}"

/-! ## §6. User-Facing Entry Points (`auto_expr_v2`, `runAutoExprV2`, `runAutoCompV2`) -/

declare_syntax_cat autoV2HooksArg
syntax "hooks:=" tacticSeq : autoV2HooksArg
declare_syntax_cat autoV2JoinArg
syntax "join:=" tacticSeq : autoV2JoinArg
declare_syntax_cat autoV2BaseArg
syntax "base:=" tacticSeq : autoV2BaseArg
declare_syntax_cat autoV2LemmasArg
syntax "lemmas:=[" term,* "]" : autoV2LemmasArg
declare_syntax_cat autoV2LeafArg
syntax "leaf:=" tacticSeq : autoV2LeafArg

private meta def finishWalker (ctx : WalkerCtx) (st : WalkerState) (gRoot : MVarId) : TacticM Unit := do
  let mut remGoals : Array MVarId := #[]
  let leafMemo? ← if ctx.v1Mode then
      pure (some ((← gRoot.getDecl).lctx.size, ← IO.mkRef ({} : Std.HashMap Expr Expr)))
    else pure none
  for leaf in st.leaves do remGoals := remGoals ++ (← solveAbsLeafV2 ctx leaf leafMemo?)
  for rLeaf in st.relLeaves do remGoals := remGoals ++ (← solveRelLeafV2 ctx rLeaf)
  unless remGoals.isEmpty do
    throwError "auto_v2: {remGoals.size} unsolved goal(s); first:{indentD (MessageData.ofGoal remGoals[0]!)}"
  let leftover ← getMVars (mkMVar gRoot)
  unless leftover.isEmpty do
    throwError "auto_v2: {leftover.size} unassigned metavariable(s); first:{indentD (MessageData.ofGoal leftover[0]!)}"
  setGoals []

private meta def buildWalkerCtxV2 (g : MVarId) (H hH : Term) (iface? : Option (Term × Term × Term))
    (hArg jArg bArg lArg leafArg : Option Syntax) (v1Mode : Bool := false) : TacticM WalkerCtx := do
  let gArgs := (← gTyC g).getAppArgs
  let (hE, hHE, gE?, hSE?, hQE?) ← g.withContext do
    let hE ← elabTerm H none
    let hHE ← if v1Mode then
        let (wE, opWE) ← if iface?.isNone then pure (gArgs[2]!, gArgs[5]!)
          else pure (gArgs[5]!, ← mkAppM ``SiteD.f #[gArgs[10]!])
        elabTermEnsuringType hH (← mkAppM ``OpAbsHooks.Sound #[wE, opWE, hE])
      else elabTerm hH none
    match iface? with
    | none => pure (hE, hHE, none, none, none)
    | some (G, hS, hQ) =>
        let gE ← elabTerm G none
        if v1Mode then
          let wE := gArgs[5]!
          let hSE ← elabTermEnsuringType hS (← mkAppM ``IfAbsHooks.SmpSound #[wE, ← mkAppM ``SiteD.s #[gArgs[10]!], gE])
          let hQE ← elabTermEnsuringType hQ (← mkAppM ``IfAbsHooks.QuerySound #[wE, gArgs[8]!, gArgs[9]!, ← mkAppM ``SiteD.q #[gArgs[10]!], gE])
          pure (hE, hHE, some gE, some hSE, some hQE)
        else pure (hE, hHE, some gE, some (← elabTerm hS none), some (← elabTerm hQ none))
  let lemTerms : Array Term := match lArg with | some s => (s.getArg 1).getSepArgs.map (⟨·⟩) | none => #[]
  let hasAutoHyp ← g.withContext do
    for ldecl in ← getLCtx do
      if ldecl.isImplementationDetail then continue
      let hd := (peelBindersNoUnfold (← instantiateMVars ldecl.type)).getAppFn.consumeMData
      if hd.isMVar then return true
      if let some n := hd.constName? then
        if n == ``AutoExprOK || n == ``AutoExprOKRel || n == ``AutoOK || n == ``AutoOKRel ||
            n == ``AutoOKAcc || n == ``AutoOKRelAcc then return true
    return false
  let helpers ← buildHelperTableV2 g lemTerms
  return {
    H := hE, hH := hHE, G? := gE?, hS? := hSE?, hQ? := hQE?,
    hooksTac? := hArg.map (·.getArg 1), joinTac? := jArg.map (·.getArg 1),
    baseTac? := bArg.map (·.getArg 1), leafTac? := leafArg.map (·.getArg 1),
    v1Mode, hasAutoHyp, helpers }

meta def runAutoExprV2 (H hH : Term)
    (hArg jArg bArg lArg leafArg _relArg _resArg : Option Syntax) (v1Mode : Bool := false) :
    TacticM Unit := do
  let g0 ← getMainGoal
  let gWork ← if (← gTyC g0).isAppOf ``AutoExprOK then
      let [gR] ← g0.applyConst ``autoExprOK_of_rel { newGoals := .nonDependentOnly } |
        throwError "auto_expr_v2: failed to lift `AutoExprOK`"
      let tyR ← gTyC gR
      if tyR.isAppOfArity ``AutoExprOKRel 14 then assignTrivPostMVar gR tyR.getAppArgs[12]!
      pure gR
    else pure g0
  let ctx ← buildWalkerCtxV2 gWork H hH none hArg jArg bArg lArg leafArg v1Mode
  let (_, st) ← (stepExprRelCheck gWork |>.run ctx).run {}
  finishWalker ctx st g0

meta def runAutoCompV2 (H G hH hS hQ : Term)
    (hArg jArg bArg lArg leafArg _relArg _resArg : Option Syntax) (v1Mode : Bool := false) :
    TacticM Unit := do
  let g0 ← getMainGoal
  let tyRaw ← g0.withContext do instantiateMVars (← g0.getType)
  let g0 ← if tyRaw.cleanupAnnotations.isLet then g0.change (← g0.withContext (zetaReduce tyRaw)) else pure g0
  let some gAcc ← liftToCompAcc? g0 |
    throwError "auto_comp_v2: expected `AutoOK*`{indentD (MessageData.ofGoal g0)}"
  let ctx ← buildWalkerCtxV2 gAcc H hH (some (G, hS, hQ)) hArg jArg bArg lArg leafArg v1Mode
  let (_, st) ← (stepCompRelAcc gAcc |>.run ctx).run {}
  finishWalker ctx st g0

/-- Unified `Expr` relational proof-producing walker for `AutoExprOKRel` and legacy `AutoExprOK`. -/
elab (name := autoExprV2Tac)
    "auto_expr_v2 " H:term:max hH:term:max
    hArg:optional(autoV2HooksArg) jArg:optional(autoV2JoinArg)
    bArg:optional(autoV2BaseArg) lArg:optional(autoV2LemmasArg)
    leafArg:optional(autoV2LeafArg) : tactic =>
  runAutoExprV2 H hH (hArg.map (·.raw)) (jArg.map (·.raw)) (bArg.map (·.raw))
    (lArg.map (·.raw)) (leafArg.map (·.raw)) none none

end Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.UnifiedWalker
