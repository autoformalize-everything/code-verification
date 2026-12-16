/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public import ProofLib.Core.V5.MidProg.Tactics
public import ProofLib.Core.V5.Tier1.Mem2Reg
public import ProofLib.Core.V5.SymGrind

/-!
# ProofLib V5 Flat-CFG Cutpoint Table & Per-Block VC Splitter (`ProofLib.Core.V5.CfgCases`)

- **Layer / Role**: ISA-agnostic V5 tactic library (`prooflib-core`, `Role::Proof`, zero target-ISA
  imports, zero extra axioms).
- **Exports**:
  - **Tier 0 (`MidProg`) CFG-table combinators**:
    `wpBlockTerm_of_cfgTable`, `wpBlockTerm_of_cfgTable_blocks`, `wpBlockTerm_of_cfgTable_wf`,
    `wpFnTerm_of_cfgTable`, `wpFnTerm_of_cfgTable_blocks`, `MidBlockCtx.of_cfgTable_blocks`, and
    `MidBlockCtx.wpFn_of_cfgTable_blocks`.
  - **Tier 1 (`BufReaches` & `wpPromotedBlock`) CFG-table combinators**:
    `BufReaches.of_cfgTable`, `BufReaches.of_cfgTable_blocks`, `BufReaches.of_cfgTable_blocks_wf`,
    and `wpPromotedBlock_of_cfgTable_blocks`.
  - **`v5_cfg_cases` / `v5_cfg_cases [b₀, b₁, ...]`**: splits the universal block-step VC into one
    cleanly tagged independent subgoal (`case block_<id>`) per block/cutpoint, introducing clean
    binders (`args, m, hJump` for Tier 0; `vs, rs, m, k, hJump, hInv` for Tier 1 `BufReaches`) and
    automatically closing unreachable / `False`-invariant blocks.
-/

set_option autoImplicit false

namespace ProofLib.Core.V5

open AtomSep AtomSep.IPM
open ProofLib.V4

public section

/-! ## 1. Tier-0 (`MidProg`) Flat CFG Cutpoint-Table Induction Combinators -/

/-- Strong `Nat` flat-CFG cutpoint-table induction over `wpBlockTerm` for any `V4Arch`
    (including `progArch` and `progArchN`). -/
theorem wpBlockTerm_of_cfgTable {Prop_ : Type} {A : V4Arch Prop_} {lm : LeakModel}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → Prop_}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    (T : BlockId → List Val → Nat → Prop_)
    (hStep : ∀ (b : BlockId) (args : List Val) (m : Nat),
      (∀ (b' : BlockId) (args' : List Val) (m' : Nat),
        m' < m →
        A.logic.Entails (T b' args' m')
          (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit b' args')) →
      A.logic.Entails (T b args m)
        (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit b args))
    (b : BlockId) (args : List Val) (m : Nat) :
    A.logic.Entails (T b args m)
      (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit b args) := by
  induction m using Nat.strongRecOn generalizing b args with
  | ind m ih =>
    exact hStep b args m fun b' args' m' hlt => ih m' hlt b' args'

/-- Block-list-scoped strong `Nat` flat-CFG cutpoint-table induction over `wpBlockTerm`.
    Only blocks in `blocks` generate proof obligations under `v5_cfg_cases`. -/
theorem wpBlockTerm_of_cfgTable_blocks {Prop_ : Type} {A : V4Arch Prop_} {lm : LeakModel}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → Prop_}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    (blocks : List BlockId)
    (T : BlockId → List Val → Nat → Prop_)
    (hStep : ∀ (b : BlockId), b ∈ blocks → ∀ (args : List Val) (m : Nat),
      (∀ (b' : BlockId), b' ∈ blocks → ∀ (args' : List Val) (m' : Nat),
        m' < m →
        A.logic.Entails (T b' args' m')
          (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit b' args')) →
      A.logic.Entails (T b args m)
        (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit b args))
    (b : BlockId) (hb : b ∈ blocks) (args : List Val) (m : Nat) :
    A.logic.Entails (T b args m)
      (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit b args) := by
  induction m using Nat.strongRecOn generalizing b args with
  | ind m ih =>
    exact hStep b hb args m fun b' hb' args' m' hlt => ih m' hlt b' hb' args'

/-- Whole-function strong `Nat` flat-CFG cutpoint-table induction over `wpFnTerm`. -/
theorem wpFnTerm_of_cfgTable {Prop_ : Type} {A : V4Arch Prop_} {lm : LeakModel}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → Prop_}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    (T : BlockId → List Val → Nat → Prop_)
    (hStep : ∀ (b : BlockId) (args : List Val) (m : Nat),
      (∀ (b' : BlockId) (args' : List Val) (m' : Nat),
        m' < m →
        A.logic.Entails (T b' args' m')
          (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit b' args')) →
      A.logic.Entails (T b args m)
        (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit b args))
    (args : List Val) (m : Nat) :
    A.logic.Entails (T fn.entry args m)
      (wpFnTerm A lm envCtx cfg fn ab post tailPost onExit args) :=
  wpBlockTerm_of_cfgTable T hStep fn.entry args m

/-- Whole-function block-list-scoped strong `Nat` flat-CFG cutpoint-table induction over `wpFnTerm`. -/
theorem wpFnTerm_of_cfgTable_blocks {Prop_ : Type} {A : V4Arch Prop_} {lm : LeakModel}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → Prop_}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    (blocks : List BlockId)
    (T : BlockId → List Val → Nat → Prop_)
    (hEntry : fn.entry ∈ blocks)
    (hStep : ∀ (b : BlockId), b ∈ blocks → ∀ (args : List Val) (m : Nat),
      (∀ (b' : BlockId), b' ∈ blocks → ∀ (args' : List Val) (m' : Nat),
        m' < m →
        A.logic.Entails (T b' args' m')
          (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit b' args')) →
      A.logic.Entails (T b args m)
        (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit b args))
    (args : List Val) (m : Nat) :
    A.logic.Entails (T fn.entry args m)
      (wpFnTerm A lm envCtx cfg fn ab post tailPost onExit args) :=
  wpBlockTerm_of_cfgTable_blocks blocks T hStep fn.entry hEntry args m

/-- Well-founded flat-CFG cutpoint-table induction over `wpBlockTerm` (supports lexicographic
    measures for nested loops). -/
theorem wpBlockTerm_of_cfgTable_wf {Prop_ α : Type} {r : α → α → Prop} (hwf : WellFounded r)
    {A : V4Arch Prop_} {lm : LeakModel}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → Prop_}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    (blocks : List BlockId)
    (T : BlockId → List Val → α → Prop_)
    (hStep : ∀ (b : BlockId), b ∈ blocks → ∀ (args : List Val) (m : α),
      (∀ (b' : BlockId), b' ∈ blocks → ∀ (args' : List Val) (m' : α),
        r m' m →
        A.logic.Entails (T b' args' m')
          (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit b' args')) →
      A.logic.Entails (T b args m)
        (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit b args))
    (b : BlockId) (hb : b ∈ blocks) (args : List Val) (m : α) :
    A.logic.Entails (T b args m)
      (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit b args) := by
  exact hwf.induction (C := fun x => ∀ b, b ∈ blocks → ∀ args,
      A.logic.Entails (T b args x)
        (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit b args))
    m (fun x ih b hb args => hStep b hb args x fun b' hb' args' x' hlt => ih x' hlt b' hb' args')
    b hb args

/-- `MidBlockCtx` shorthand for block-list-scoped flat-CFG cutpoint-table induction. -/
theorem MidBlockCtx.of_cfgTable_blocks {Prop_ : Type} {A : V4Arch Prop_} {lm : LeakModel}
    (ctx : MidBlockCtx A lm) (blocks : List BlockId)
    (T : BlockId → List Val → Nat → Prop_)
    (hStep : ∀ (b : BlockId), b ∈ blocks → ∀ (args : List Val) (m : Nat),
      (∀ (b' : BlockId), b' ∈ blocks → ∀ (args' : List Val) (m' : Nat),
        m' < m → A.logic.Entails (T b' args' m') (ctx.wpBlk b' args')) →
      A.logic.Entails (T b args m) (ctx.wpBlk b args))
    (b : BlockId) (hb : b ∈ blocks) (args : List Val) (m : Nat) :
    A.logic.Entails (T b args m) (ctx.wpBlk b args) :=
  wpBlockTerm_of_cfgTable_blocks blocks T hStep b hb args m

/-- `MidBlockCtx` shorthand for whole-function block-list-scoped flat-CFG cutpoint-table induction. -/
theorem MidBlockCtx.wpFn_of_cfgTable_blocks {Prop_ : Type} {A : V4Arch Prop_} {lm : LeakModel}
    (ctx : MidBlockCtx A lm) (blocks : List BlockId)
    (T : BlockId → List Val → Nat → Prop_)
    (hEntry : ctx.fn.entry ∈ blocks)
    (hStep : ∀ (b : BlockId), b ∈ blocks → ∀ (args : List Val) (m : Nat),
      (∀ (b' : BlockId), b' ∈ blocks → ∀ (args' : List Val) (m' : Nat),
        m' < m → A.logic.Entails (T b' args' m') (ctx.wpBlk b' args')) →
      A.logic.Entails (T b args m) (ctx.wpBlk b args))
    (args : List Val) (m : Nat) :
    A.logic.Entails (T ctx.fn.entry args m) (ctx.wpFn args) :=
  wpFnTerm_of_cfgTable_blocks blocks T hEntry hStep args m

/-! ## 2. Tier-1 (`BufReaches` & `wpPromotedBlock`) Flat CFG Cutpoint-Table Combinators -/

/-- Strong `Nat` flat-CFG cutpoint-table induction over pure `BufReaches`. -/
theorem BufReaches.of_cfgTable {pfn : PromotedFn} {symAddr : SymId → BitVec 64}
    {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop}
    (Inv : BlockId → List Val → RegEnv → BufMem → Nat → Prop)
    (hStep : ∀ (b : BlockId) (vs : List Val) (rs : RegEnv) (m : BufMem) (k : Nat),
      (∀ (b' : BlockId) (vs' : List Val) (rs' : RegEnv) (m' : BufMem) (k' : Nat),
        k' < k → Inv b' vs' rs' m' k' →
        BufReaches pfn symAddr ab tls Stop b' vs' rs' m') →
      Inv b vs rs m k →
      BufReaches pfn symAddr ab tls Stop b vs rs m)
    (b : BlockId) (vs : List Val) (rs : RegEnv) (m : BufMem) (k : Nat)
    (hInv : Inv b vs rs m k) :
    BufReaches pfn symAddr ab tls Stop b vs rs m := by
  induction k using Nat.strongRecOn generalizing b vs rs m with
  | ind k ih =>
    exact hStep b vs rs m k (fun b' vs' rs' m' k' hlt hInv' => ih k' hlt b' vs' rs' m' hInv') hInv

/-- Block-list-scoped strong `Nat` flat-CFG cutpoint-table induction over pure `BufReaches`. -/
theorem BufReaches.of_cfgTable_blocks {pfn : PromotedFn} {symAddr : SymId → BitVec 64}
    {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop}
    (blocks : List BlockId)
    (Inv : BlockId → List Val → RegEnv → BufMem → Nat → Prop)
    (hStep : ∀ (b : BlockId), b ∈ blocks → ∀ (vs : List Val) (rs : RegEnv) (m : BufMem) (k : Nat),
      (∀ (b' : BlockId), b' ∈ blocks → ∀ (vs' : List Val) (rs' : RegEnv) (m' : BufMem) (k' : Nat),
        k' < k → Inv b' vs' rs' m' k' →
        BufReaches pfn symAddr ab tls Stop b' vs' rs' m') →
      Inv b vs rs m k →
      BufReaches pfn symAddr ab tls Stop b vs rs m)
    (b : BlockId) (hb : b ∈ blocks) (vs : List Val) (rs : RegEnv) (m : BufMem) (k : Nat)
    (hInv : Inv b vs rs m k) :
    BufReaches pfn symAddr ab tls Stop b vs rs m := by
  induction k using Nat.strongRecOn generalizing b vs rs m with
  | ind k ih =>
    exact hStep b hb vs rs m k
      (fun b' hb' vs' rs' m' k' hlt hInv' => ih k' hlt b' hb' vs' rs' m' hInv') hInv

/-- Well-founded block-list-scoped flat-CFG cutpoint-table induction over pure `BufReaches`. -/
theorem BufReaches.of_cfgTable_blocks_wf {α : Type} {r : α → α → Prop} (hwf : WellFounded r)
    {pfn : PromotedFn} {symAddr : SymId → BitVec 64}
    {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop}
    (blocks : List BlockId)
    (Inv : BlockId → List Val → RegEnv → BufMem → α → Prop)
    (hStep : ∀ (b : BlockId), b ∈ blocks → ∀ (vs : List Val) (rs : RegEnv) (m : BufMem) (k : α),
      (∀ (b' : BlockId), b' ∈ blocks → ∀ (vs' : List Val) (rs' : RegEnv) (m' : BufMem) (k' : α),
        r k' k → Inv b' vs' rs' m' k' →
        BufReaches pfn symAddr ab tls Stop b' vs' rs' m') →
      Inv b vs rs m k →
      BufReaches pfn symAddr ab tls Stop b vs rs m)
    (b : BlockId) (hb : b ∈ blocks) (vs : List Val) (rs : RegEnv) (m : BufMem) (k : α)
    (hInv : Inv b vs rs m k) :
    BufReaches pfn symAddr ab tls Stop b vs rs m := by
  exact hwf.induction (C := fun x => ∀ b, b ∈ blocks → ∀ vs rs m, Inv b vs rs m x →
      BufReaches pfn symAddr ab tls Stop b vs rs m)
    k (fun x ih b hb vs rs m hInv =>
      hStep b hb vs rs m x (fun b' hb' vs' rs' m' x' hlt hInv' => ih x' hlt b' hb' vs' rs' m' hInv') hInv)
    b hb vs rs m hInv

/-- Block-list-scoped strong `Nat` flat-CFG cutpoint-table induction over Tier-1 `wpPromotedBlock`. -/
theorem wpPromotedBlock_of_cfgTable_blocks {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {fn : V4Fn} {plan : Mem2RegPlan} {post tailPost : List Val → Prop_}
    (blocks : List BlockId)
    (T : BlockId → List Val → RegEnv → Nat → Prop_)
    (hStep : ∀ (b : BlockId), b ∈ blocks → ∀ (args : List Val) (regs : RegEnv) (m : Nat),
      (∀ (b' : BlockId), b' ∈ blocks → ∀ (args' : List Val) (regs' : RegEnv) (m' : Nat),
        m' < m →
        A.logic.Entails (T b' args' regs' m')
          (wpPromotedBlock A envCtx cfg ab onExit fn plan post tailPost b' args' regs')) →
      A.logic.Entails (T b args regs m)
        (wpPromotedBlock A envCtx cfg ab onExit fn plan post tailPost b args regs))
    (b : BlockId) (hb : b ∈ blocks) (args : List Val) (regs : RegEnv) (m : Nat) :
    A.logic.Entails (T b args regs m)
      (wpPromotedBlock A envCtx cfg ab onExit fn plan post tailPost b args regs) := by
  induction m using Nat.strongRecOn generalizing b args regs with
  | ind m ih =>
    exact hStep b hb args regs m fun b' hb' args' regs' m' hlt => ih m' hlt b' hb' args' regs'

/-- Helper lemma for `v5_cfg_cases`: case-split an unrestricted `b : BlockId` against a concrete
    block list `bids`, delegating blocks outside `bids` to `hOther`. -/
theorem v5CfgCases_split_list (bids : List BlockId) {P : BlockId → Prop}
    (hIn : ∀ b ∈ bids, P b) (hOther : ∀ b, b ∉ bids → P b) (b : BlockId) : P b := by
  by_cases h : b ∈ bids
  · exact hIn b h
  · exact hOther b h

/-- Helper lemma for `v5_cfg_cases`: close an entailment whose LHS is `L.pure False`. -/
theorem v5CfgCases_pure_false {Prop_ : Type} (L : IpmLogic Prop_) (Q : Prop_) :
    L.Entails (L.pure False) Q :=
  L.pure_elim False.elim

/-- Flat CFG per-block / cutpoint VC splitter for ProofLib V5 Tier-0 (`MidProg`) and Tier-1
    (`BufReaches` / `wpPromotedBlock`). Emits one cleanly tagged independent subgoal
    (`case block_<id>`) per block/cutpoint and automatically closes unreachable / `False`-invariant
    blocks. -/
syntax (name := v5CfgCasesStx) "v5_cfg_cases" (" [" term,* "]")? : tactic

end

/-! ## 3. `v5_cfg_cases` Tactic Implementation -/

public meta section

open Lean Meta Elab Tactic

/-- Extract a concrete `List Nat` literal expression into an array of `Nat`s. -/
private partial def extractV5NatListLit? (e : Expr) : MetaM (Option (Array Nat)) := do
  let e ← whnfR e
  if e.isAppOfArity ``List.nil 1 then
    return some #[]
  if e.isAppOfArity ``List.cons 3 then
    let args := e.getAppArgs
    let some n ← evalNatLit? args[1]! | return none
    let some tl ← extractV5NatListLit? args[2]! | return none
    return some (#[n] ++ tl)
  return none

/-- Extract the block count of a `V4Fn` or `PromotedFn` referenced in `target`. -/
private partial def findV5FnBlockCount? (e : Expr) : MetaM (Option Nat) := do
  let e := (← instantiateMVars e).consumeMData
  let countList (l : Expr) : MetaM (Option Nat) := do
    let mut cur ← whnfR l
    let mut count := 0
    for _ in [:512] do
      if cur.isAppOfArity ``List.cons 3 then
        count := count + 1
        cur ← whnfR (cur.getArg! 2)
      else if cur.isAppOfArity ``List.nil 1 then
        return some count
      else
        return none
    return none
  let fnExpr? : Option Expr ← do
    if e.isAppOf ``ProofLib.V4.wpBlockTerm || e.isAppOf ``ProofLib.V4.wpBlockStep then
      let args := e.getAppArgs
      if h : 5 < args.size then pure (some args[5]) else pure none
    else if e.isAppOf ``MidBlockCtx.wpBlk then
      let args := e.getAppArgs
      if h : 3 < args.size then
        let ctxW ← whnf args[3]
        if ctxW.isAppOf ``MidBlockCtx.mk && ctxW.getAppNumArgs ≥ 8 then
          pure (some (ctxW.getArg! 7))
        else pure none
      else pure none
    else if e.isAppOf ``wpPromotedBlock then
      let args := e.getAppArgs
      if h : 6 < args.size then pure (some args[6]) else pure none
    else if e.isAppOf ``BufReaches then
      let args := e.getAppArgs
      if h : 0 < args.size then
        let pfnW ← whnf args[0]
        if pfnW.isAppOf ``promoteFn && pfnW.getAppNumArgs ≥ 1 then
          pure (some (pfnW.getArg! 0))
        else if pfnW.isAppOf ``PromotedFn.mk && pfnW.getAppNumArgs ≥ 5 then
          if let some n ← countList (pfnW.getArg! 4) then return some n
          pure none
        else pure none
      else pure none
    else pure none
  if let some fnE := fnExpr? then
    let fnW ← whnf fnE
    if fnW.isAppOf ``ProofLib.V4.V4Fn.mk && fnW.getAppNumArgs ≥ 4 then
      if let some n ← countList (fnW.getArg! 3) then return some n
  match e with
  | .forallE _ d b _ =>
    if let some n ← findV5FnBlockCount? d then return some n
    findV5FnBlockCount? b
  | .app f a =>
    if let some n ← findV5FnBlockCount? f then return some n
    findV5FnBlockCount? a
  | .lam _ d b _ =>
    if let some n ← findV5FnBlockCount? d then return some n
    findV5FnBlockCount? b
  | _ => return none

/-- Introduce standard CFG-table step binders with clean accessible names for Tier 0 (`MidProg`)
    and Tier 1 (`BufReaches` / `wpPromotedBlock`). -/
private def introV5CfgBinders (mvarId : MVarId) : MetaM (Array FVarId × MVarId) := do
  let ty ← mvarId.withContext do instantiateMVars (← mvarId.getType)
  let mut cur := ty
  let mut count := 0
  while cur.isForall do
    count := count + 1
    cur := cur.bindingBody!
  let names : List Name :=
    if count == 3 then [`args, `m, `hJump]
    else if count == 4 then [`args, `regs, `m, `hJump]
    else if count == 6 then [`vs, `rs, `m, `k, `hJump, `hInv]
    else []
  if names.length == count && count > 0 then
    mvarId.introN count names
  else
    mvarId.intros

/-- Safely reduce a `let`-bound CFG table application (`T <lit> ...`) or `match <lit> ...` to its
    selected branch expression without unfolding `SepProp` primitives. -/
private partial def reduceCfgTableHead (e : Expr) (fuel : Nat := 8) : MetaM Expr := do
  if fuel == 0 then return e
  let eC := e.consumeMData
  -- Unfold a local `let`-bound table function (`T`) applied to arguments.
  if let .fvar fv := eC.getAppFn then
    let decl ← fv.getDecl
    if let some val := decl.value? then
      let expanded := (mkAppN val eC.getAppArgs).headBeta
      return ← reduceCfgTableHead expanded (fuel - 1)
  -- Reduce `match <lit>, ... with ...` via Lean's kernel matcher reducer.
  match ← Meta.reduceMatcher? eC with
  | .reduced e' => return ← reduceCfgTableHead e'.headBeta (fuel - 1)
  | _ =>
    let eW ← whnfR eC
    if eW != eC then
      let headNm := eC.getAppFn.constName?
      let isProtected := match headNm with
        | some nm =>
          nm == ``IpmLogic.sepConj || nm == ``IpmLogic.ptsTo || nm == ``IpmLogic.ptsToUninit ||
          nm == ``IpmLogic.pure || nm == ``IpmLogic.emp || nm == ``IpmLogic.sepExistsT ||
          nm == ``IpmLogic.bupd || nm == ``IpmLogic.pers ||
          nm.toString.startsWith "AtomSep."
        | none => false
      if !isProtected then
        return ← reduceCfgTableHead eW (fuel - 1)
    return eC

/-- Prepare one split block-VC subgoal: introduce clean binders, reduce `match <lit>` on the
    substituted block ID without unfolding `SepProp`, close vacuous `False`-invariant blocks
    automatically (including `⌜False⌝ ⊢ ...`, `hInv : False`, and `Sym.Grind` contradiction),
    and restore concrete `⊢` notation. Returns `none` if closed. -/
private def prepV5CfgCaseGoal (mvarId : MVarId) (tag : Name) : TacticM (Option MVarId) := do
  mvarId.setTag tag
  let (fvars, g0) ← introV5CfgBinders mvarId
  let mut cur := g0
  -- 1. Check introduced `Prop` hypotheses for `False` (reducing `let`-tables and `match <lit>`).
  for fv in fvars do
    let isPropHyp ← cur.withContext do
      let decl ← fv.getDecl
      if decl.isLet then return false
      isProp decl.type
    if isPropHyp then
      let st ← saveState
      try
        let decl ← cur.withContext (fv.getDecl)
        let tyW ← cur.withContext (reduceCfgTableHead decl.type)
        if tyW.isConstOf ``False then
          let cur' ← cur.changeLocalDecl fv tyW
          let sub ← cur'.cases fv
          if sub.isEmpty then return none
          restoreState st
        else if tyW != decl.type then
          if !tyW.isAppOf ``IpmLogic.Entails then
            let cur' ← cur.changeLocalDecl fv tyW
            cur := cur'
      catch _ => restoreState st
  -- 2. Check if the LHS of a Tier-0 entailment goal reduces to `L.pure False` (e.g. `match 5 with | _ => ⌜False⌝`).
  let step2Res : Option MVarId ← cur.withContext do
    let target ← instantiateMVars (← cur.getType)
    if let some (ops, lhs, rhs) ← extractProgEntails? target then
      let lhsW ← reduceCfgTableHead lhs
      let isPureFalse : Bool ←
        if lhsW.isAppOfArity ``IpmLogic.pure 3 then
          pure ((← whnfR (lhsW.getArg! 2)).isConstOf ``False)
        else if let some pureFn := ops.pureFn? then
          if lhsW.getAppFn == pureFn && lhsW.getAppNumArgs == 1 then
            pure ((← whnfR (lhsW.getArg! 0)).isConstOf ``False)
          else pure false
        else pure false
      if isPureFalse then
        let st ← saveState
        try
          let pf := mkApp3 (mkConst ``v5CfgCases_pure_false) ops.propTy ops.logic rhs
          if ← isDefEq (← inferType pf) target then
            cur.assign pf
            return none
          restoreState st
        catch _ => restoreState st
      else if lhsW != lhs then
        let newTy := mkEntailsExpr ops lhsW rhs
        if ← isDefEq newTy target then
          return some (← cur.change newTy)
    return some cur
  let some curNext := step2Res | return none
  cur := curNext
  -- 3. Fast contradiction check (`h : False`, `0 ≠ 0`, `b = 5` vs `b ∉ [...]`).
  let stC ← saveState
  try
    if ← cur.contradictionCore { genDiseq := false, useDecide := false } then return none
    restoreState stC
  catch _ => restoreState stC
  -- 4. Restore concrete `AtomSep.Entails` (`⊢`) on Tier-0 goals.
  cur ← cur.withContext do
    let target ← instantiateMVars (← cur.getType)
    if let some (ops, lhs, rhs) ← extractProgEntails? target then
      if ops.entailsFn?.isSome then
        let concrete := mkEntailsExpr ops lhs rhs
        if concrete != target then
          return ← try cur.change concrete catch _ => pure cur
    return cur
  cur.setTag tag
  return some cur

/-- Split a goal of shape `(hb : b ∈ [b₀, b₁, ...]) → P b` into one tagged subgoal
    `case block_<id>` per element of the list. -/
private partial def splitV5MemListGoal (mvarId : MVarId) (bFVar : FVarId)
    (bids : List Nat) : TacticM (List MVarId) := do
  match bids with
  | [] =>
    let st ← saveState
    try
      let (hb, gBody) ← mvarId.intro1
      let sub ← gBody.cases hb
      if sub.isEmpty then return []
      restoreState st
      return [mvarId]
    catch _ =>
      restoreState st
      return [mvarId]
  | bid :: rest =>
    let (hb, gBody) ← mvarId.intro1
    let casesRes ← gBody.withContext do
      let orExpr ← mkAppM ``List.eq_or_mem_of_mem_cons #[mkFVar hb]
      let orTy ← inferType orExpr
      let (hOr, g1) ← (← gBody.assert `hCfgOr orTy orExpr).intro1
      g1.cases hOr
    match casesRes.toList with
    | [csHead, csTail] =>
      let gHead0 := csHead.mvarId
      let hEqFv := csHead.fields[0]!.fvarId!
      let gHead1 ← gHead0.tryClear hb
      let gHead2 ← try subst gHead1 hEqFv catch _ => pure gHead1
      let headGoals ← match ← prepV5CfgCaseGoal gHead2 (Name.mkSimple s!"block_{bid}") with
        | none => pure []
        | some gH => pure [gH]
      let gTail0 := csTail.mvarId
      let hRestFv := csTail.fields[0]!.fvarId!
      let gTail1 ← gTail0.tryClear hb
      let (_, gTail2) ← gTail1.revert #[hRestFv]
      let tailGoals ← splitV5MemListGoal gTail2 bFVar rest
      return headGoals ++ tailGoals
    | _ =>
      return [mvarId]

@[tactic v5CfgCasesStx]
public def evalV5CfgCases : Tactic := fun stx => withMainContext do
  let explicitStx? : Option (Array (TSyntax `term)) := match stx with
    | `(tactic| v5_cfg_cases [$ts,*]) => some ts.getElems
    | _ => none
  let mvarId ← getMainGoal
  let target := (← mvarId.withContext do instantiateMVars (← mvarId.getType)).consumeMData
  let .forallE bName bTy _ _ := target
    | throwError "v5_cfg_cases: expected a `∀ (b : BlockId), ...` goal from `*_of_cfgTable*`"
  let bTyW ← mvarId.withContext (whnf bTy)
  if !bTyW.isConstOf ``Nat then
    throwError "v5_cfg_cases: leading binder `{bName}` has type `{bTy}`, expected `BlockId` (`Nat`)"
  -- Case A: Goal starts with `∀ (b : BlockId), b ∈ blocks → ...` (from `*_of_cfgTable_blocks*`).
  let stIntro ← saveState
  let (bFv, gAfterB) ← mvarId.intro bName
  let tyAfterB := (← gAfterB.withContext do instantiateMVars (← gAfterB.getType)).consumeMData
  if let .forallE _ dom _ _ := tyAfterB then
    let domW ← gAfterB.withContext (whnfR dom)
    if domW.isAppOfArity ``Membership.mem 5 then
      let listExpr := domW.getArg! 3
      if let some bids ← gAfterB.withContext (extractV5NatListLit? listExpr) then
        let subgoals ← splitV5MemListGoal gAfterB bFv bids.toList
        replaceMainGoal subgoals
        return
  -- Case B: Unrestricted `∀ (b : BlockId), ...` (from `*_of_cfgTable`).
  restoreState stIntro
  let bids : Array Nat ← match explicitStx? with
    | some stxs =>
      stxs.mapM fun t => do
        let e ← elabTerm t (some (mkConst ``Nat))
        let some n ← evalNatLit? e
          | throwErrorAt t "v5_cfg_cases: block ID must be a concrete Nat literal, got `{e}`"
        return n
    | none =>
      match ← mvarId.withContext (findV5FnBlockCount? target) with
      | some n => pure ((List.range n).toArray)
      | none =>
        throwError "v5_cfg_cases: could not infer block list automatically; pass explicit block IDs as `v5_cfg_cases [0, 1, ...]`"
  -- Build `bids : List Nat` expression and apply `v5CfgCases_split_list`.
  let natTy := mkConst ``Nat
  let bidsExpr : Expr := bids.foldr
    (fun n acc => mkApp3 (mkConst ``List.cons [Level.zero]) natTy (mkNatLit n) acc)
    (mkApp (mkConst ``List.nil [Level.zero]) natTy)
  let (bFv2, gAfterB2) ← mvarId.intro bName
  let predLam ← gAfterB2.withContext do
    let body ← instantiateMVars (← gAfterB2.getType)
    mkLambdaFVars #[mkFVar bFv2] body
  let hInTy ← gAfterB2.withContext do
    withLocalDeclD `b natTy fun b => do
      let memTy ← mkAppM ``Membership.mem #[bidsExpr, b]
      let pApp := (mkApp predLam b).headBeta
      mkForallFVars #[b] (← mkArrow memTy pApp)
  let hOtherTy ← gAfterB2.withContext do
    withLocalDeclD `b natTy fun b => do
      let notMemTy ← mkAppM ``Not #[← mkAppM ``Membership.mem #[bidsExpr, b]]
      let pApp := (mkApp predLam b).headBeta
      mkForallFVars #[b] (← mkArrow notMemTy pApp)
  let hInMv ← gAfterB2.withContext (mkFreshExprSyntheticOpaqueMVar hInTy `in_blocks)
  let hOtherMv ← gAfterB2.withContext (mkFreshExprSyntheticOpaqueMVar hOtherTy `other)
  let pf ← gAfterB2.withContext do
    mkAppOptM ``v5CfgCases_split_list
      #[some bidsExpr, some predLam, some hInMv, some hOtherMv, some (mkFVar bFv2)]
  gAfterB2.assign pf
  -- Split `hInMv` into `case block_<id>` subgoals.
  let (bInFv, gInAfterB) ← hInMv.mvarId!.intro `b
  let inGoals ← splitV5MemListGoal gInAfterB bInFv bids.toList
  -- Prepare `hOtherMv` (auto-closing if unreachable / `False`-invariant).
  let otherGoals ← match ← prepV5CfgCaseGoal hOtherMv.mvarId! `other with
    | none => pure []
    | some gO => pure [gO]
  replaceMainGoal (inGoals ++ otherGoals)

end

end ProofLib.Core.V5
