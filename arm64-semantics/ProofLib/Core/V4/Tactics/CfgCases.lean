/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public import ProofLib.Core.V4.Shallow.ShallowState
public import ProofLib.Core.V4.Tactics.ErasedStep
public import ProofLib.Core.V4.Tactics.StateSimp
public import ProofLib.Core.V4.Tactics.Frame

/-!
# ProofLib V4 Flat CFG Case Splitting (`v4_cfg_cases`) & Shallow VCGen (`v4_vcgen`)

- **Layer / Role**: ISA-agnostic V4 tactic library (`prooflib-core`, `Role::Proof`, zero target-ISA
  imports, zero extra axioms).
- **Attribution**:
  - `v4_cfg_cases` adopts the flat CFG invariant-table per-block VC splitting design from Kraken's
    `MachineWP.cfg` + `cfg_cases` (`AeneasVerif/kraken`), re-implemented cleanly for ProofLib V4's
    Knaster-Tarski `wpBlockTerm` / `wpFnTerm` / `RegionLiftTerm` CFG tables.
  - `v4_vcgen` adopts the per-block automated VC-generation workflow from Kraken's `vcgen` branch
    (`zrlk/kraken`), re-engineered directly over ProofLib V4's abstract `IpmLogic` separation logic
    (avoiding `Std.Do.PredTrans`'s conjunctivity requirement, which does not hold for general
    relational/nondeterministic `IpmLogic` `wpOps` callees and syscalls) by combining
    `wp_erased_*`, polymorphic Shallow `Op.load`/`Op.store` auto-stepping over `Shallow.interp` /
    `Shallow.interpWorld`, pointer-cached `Sym.Simp` state folding (`v4_state_simp`), branch
    splitting, and automatic CFG-table `hJump` / `hExit` dispatch.
- **Exports**:
  - Polymorphic `IpmLogic` Shallow `.erased` steppers:
    `wpOps_cons_load_shallow_erased_poly`, `wpOps_cons_load_world_erased_poly`,
    `wpOps_cons_store_shallow_erased_poly`, `wpOps_cons_store_world_erased_poly`,
    and bare-LHS (`F = emp`) specializations.
  - `v4_cfg_cases` / `v4_cfg_cases [b₀, b₁, ...]`: emits one named independent VC per block/cutpoint.
  - `v4_vcgen` / `v4_vcgen [h₁, h₂, ...]`: automated basic-block VC generator over Shallow and flat
    `wpOps` / `wpBlockTerm` / `wpFnTerm` goals.
-/

set_option autoImplicit false

namespace ProofLib.V4.Tactics

open AtomSep AtomSep.IPM
open ProofLib.V4 ProofLib.V4.Shallow

public section

/-! ## 1. Polymorphic `IpmLogic` Shallow `.erased` Load & Store Steppers -/

/-- Polymorphic `IpmLogic` `.erased` `Op.load` stepper directly over `Shallow.interp st ∗ F`,
    preserving `Shallow.interp st` and binding `st.loadVal w s` in the continuation environment. -/
theorem wpOps_cons_load_shallow_erased_poly {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {w : MemW} {addrVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → Prop_} {st : Shallow.MemState} {F : Prop_}
    {addr : BitVec 64} {s : Shallow.Slice}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hRes : Shallow.Resolves st.origins addr w.bytes s)
    (hWs : st.WellSized)
    (hCont : A.logic.Entails (A.logic.sepConj (Shallow.interp (L := A.logic) st) F)
      (wpOps A .erased envCtx cfg ab onExit rest (st.loadVal w s :: env) k)) :
    A.logic.Entails (A.logic.sepConj (Shallow.interp (L := A.logic) st) F)
      (wpOps A .erased envCtx cfg ab onExit (.load w addrVar :: rest) env k) := by
  letI : IpmLogic Prop_ := A.logic
  have ⟨hSLen, o, ho, _, hBound, _⟩ := hRes
  have hBytesLen : (st.readSlice s).length = w.bytes := by
    have hSz := hWs s.origin o ho
    simp only [Shallow.MemState.readSlice, List.length_take, List.length_drop]
    omega
  have hFocus : A.logic.Entails (Shallow.interp (L := A.logic) st)
      (A.logic.sepConj (A.logic.ptsTo addr o.kind.dq (st.readSlice s))
        (A.logic.sepImp (A.logic.ptsTo addr o.kind.dq (st.readSlice s))
          (Shallow.interp (L := A.logic) st))) :=
    Shallow.interp_focus_read (L := A.logic) ho hRes hWs
  refine A.logic.entails_trans (A.logic.sepConj_mono_left F hFocus) ?_
  rw [A.logic.sepConj_assoc]
  refine wpOps_load_ptsTo_erased (A := A) hAddr hBytesLen ?_
  rw [← A.logic.sepConj_assoc]
  refine A.logic.entails_trans (A.logic.sepConj_mono_left F ?_) hCont
  rw [A.logic.sepConj_comm (A.logic.ptsTo addr o.kind.dq (st.readSlice s))]
  exact A.logic.sepImp_elim A.logic.entails_rfl

/-- Polymorphic `IpmLogic` `.erased` `Op.load` stepper directly over
    `Shallow.interpWorld stSpec ws ∗ F`, framing user state `ws.user` untouched. -/
theorem wpOps_cons_load_world_erased_poly {Prop_ U : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {w : MemW} {addrVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → Prop_} {stSpec : Shallow.ShallowState U Prop_}
    {ws : Shallow.WorldState U} {F : Prop_}
    {addr : BitVec 64} {s : Shallow.Slice}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hRes : Shallow.Resolves ws.mem.origins addr w.bytes s)
    (hWs : ws.mem.WellSized)
    (hCont : A.logic.Entails (A.logic.sepConj (Shallow.interpWorld (L := A.logic) stSpec ws) F)
      (wpOps A .erased envCtx cfg ab onExit rest (ws.mem.loadVal w s :: env) k)) :
    A.logic.Entails (A.logic.sepConj (Shallow.interpWorld (L := A.logic) stSpec ws) F)
      (wpOps A .erased envCtx cfg ab onExit (.load w addrVar :: rest) env k) := by
  simp only [Shallow.interpWorld] at hCont ⊢
  rw [A.logic.sepConj_assoc] at hCont ⊢
  exact wpOps_cons_load_shallow_erased_poly hAddr hRes hWs hCont

/-- Polymorphic `IpmLogic` `.erased` `Op.store` stepper directly over `Shallow.interp st ∗ F`,
    updating `st` to `st.storeVal w s (envGet env valVar)`. -/
theorem wpOps_cons_store_shallow_erased_poly {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {w : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → Prop_} {st : Shallow.MemState} {F : Prop_}
    {addr : BitVec 64} {s : Shallow.Slice}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hWr : Shallow.Writable st.origins s)
    (hRes : Shallow.Resolves st.origins addr w.bytes s)
    (hWs : st.WellSized)
    (hCont : A.logic.Entails
      (A.logic.sepConj (Shallow.interp (L := A.logic) (st.storeVal w s (envGet env valVar))) F)
      (wpOps A .erased envCtx cfg ab onExit rest env k)) :
    A.logic.Entails (A.logic.sepConj (Shallow.interp (L := A.logic) st) F)
      (wpOps A .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k) := by
  letI : IpmLogic Prop_ := A.logic
  have ⟨hSLen, o, ho, _, hBound, _⟩ := hRes
  have hOldLen : (st.readSlice s).length = w.bytes := by
    have hSz := hWs s.origin o ho
    simp only [Shallow.MemState.readSlice, List.length_take, List.length_drop]
    omega
  have hFocus : A.logic.Entails (Shallow.interp (L := A.logic) st)
      (A.logic.sepConj (A.logic.ptsTo addr .full (st.readSlice s))
        (A.logic.sepForallT fun bs' : Shallow.Bytes =>
          A.logic.sepImp (A.logic.pure (bs'.length = w.bytes))
            (A.logic.sepImp (A.logic.ptsTo addr .full bs')
              (Shallow.interp (L := A.logic) (st.writeSlice s bs'))))) :=
    Shallow.interp_focus_write (L := A.logic) hWr hRes hWs
  refine A.logic.entails_trans (A.logic.sepConj_mono_left F hFocus) ?_
  rw [A.logic.sepConj_assoc]
  refine wpOps_store_full_erased (A := A) hAddr hOldLen ?_
  rw [← A.logic.sepConj_assoc]
  refine A.logic.entails_trans (A.logic.sepConj_mono_left F ?_) hCont
  let newBs := Val.encodeLE w (envGet env valVar)
  have hNewLen : newBs.length = w.bytes := Val.encodeLE_length w (envGet env valVar)
  have hInst : A.logic.Entails
      (A.logic.sepForallT fun bs' : Shallow.Bytes =>
        A.logic.sepImp (A.logic.pure (bs'.length = w.bytes))
          (A.logic.sepImp (A.logic.ptsTo addr .full bs')
            (Shallow.interp (L := A.logic) (st.writeSlice s bs'))))
      (A.logic.sepImp (A.logic.ptsTo addr .full newBs)
        (Shallow.interp (L := A.logic) (st.writeSlice s newBs))) :=
    A.logic.entails_trans (A.logic.sepForallT_elim _ newBs)
      (A.logic.entails_trans (A.logic.entails_of_eq (A.logic.sepConj_emp _).symm)
        (A.logic.entails_trans (A.logic.sepConj_mono_right _ (A.logic.pure_intro hNewLen))
          (A.logic.sepImp_elim A.logic.entails_rfl)))
  refine A.logic.entails_trans (A.logic.sepConj_mono_right _ hInst) ?_
  rw [A.logic.sepConj_comm (A.logic.ptsTo addr .full newBs)]
  exact A.logic.sepImp_elim A.logic.entails_rfl

/-- Polymorphic `IpmLogic` `.erased` `Op.store` stepper directly over
    `Shallow.interpWorld stSpec ws ∗ F`, updating memory to
    `ws.withMem (ws.mem.storeVal w s (envGet env valVar))`. -/
theorem wpOps_cons_store_world_erased_poly {Prop_ U : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {w : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → Prop_} {stSpec : Shallow.ShallowState U Prop_}
    {ws : Shallow.WorldState U} {F : Prop_}
    {addr : BitVec 64} {s : Shallow.Slice}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hWr : Shallow.Writable ws.mem.origins s)
    (hRes : Shallow.Resolves ws.mem.origins addr w.bytes s)
    (hWs : ws.mem.WellSized)
    (hCont : A.logic.Entails
      (A.logic.sepConj
        (Shallow.interpWorld (L := A.logic) stSpec (ws.withMem (ws.mem.storeVal w s (envGet env valVar))))
        F)
      (wpOps A .erased envCtx cfg ab onExit rest env k)) :
    A.logic.Entails (A.logic.sepConj (Shallow.interpWorld (L := A.logic) stSpec ws) F)
      (wpOps A .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k) := by
  simp only [Shallow.interpWorld, WorldState.withMem] at hCont ⊢
  rw [A.logic.sepConj_assoc] at hCont ⊢
  exact wpOps_cons_store_shallow_erased_poly hAddr hWr hRes hWs hCont

/-- Bare-LHS (`F = emp`) wrapper for `wpOps_cons_load_shallow_erased_poly`. -/
theorem wpOps_cons_load_shallow_bare_erased_poly {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {w : MemW} {addrVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → Prop_} {st : Shallow.MemState}
    {addr : BitVec 64} {s : Shallow.Slice}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hRes : Shallow.Resolves st.origins addr w.bytes s)
    (hWs : st.WellSized)
    (hCont : A.logic.Entails (Shallow.interp (L := A.logic) st)
      (wpOps A .erased envCtx cfg ab onExit rest (st.loadVal w s :: env) k)) :
    A.logic.Entails (Shallow.interp (L := A.logic) st)
      (wpOps A .erased envCtx cfg ab onExit (.load w addrVar :: rest) env k) := by
  rw [← A.logic.sepConj_emp (Shallow.interp (L := A.logic) st)] at hCont ⊢
  exact wpOps_cons_load_shallow_erased_poly hAddr hRes hWs hCont

/-- Bare-LHS (`F = emp`) wrapper for `wpOps_cons_store_shallow_erased_poly`. -/
theorem wpOps_cons_store_shallow_bare_erased_poly {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {w : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → Prop_} {st : Shallow.MemState}
    {addr : BitVec 64} {s : Shallow.Slice}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hWr : Shallow.Writable st.origins s)
    (hRes : Shallow.Resolves st.origins addr w.bytes s)
    (hWs : st.WellSized)
    (hCont : A.logic.Entails
      (Shallow.interp (L := A.logic) (st.storeVal w s (envGet env valVar)))
      (wpOps A .erased envCtx cfg ab onExit rest env k)) :
    A.logic.Entails (Shallow.interp (L := A.logic) st)
      (wpOps A .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k) := by
  rw [← A.logic.sepConj_emp (Shallow.interp (L := A.logic) _)] at hCont
  rw [← A.logic.sepConj_emp (Shallow.interp (L := A.logic) st)]
  exact wpOps_cons_store_shallow_erased_poly hAddr hWr hRes hWs hCont

/-- Bare-LHS (`F = emp`) wrapper for `wpOps_cons_load_world_erased_poly`. -/
theorem wpOps_cons_load_world_bare_erased_poly {Prop_ U : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {w : MemW} {addrVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → Prop_} {stSpec : Shallow.ShallowState U Prop_}
    {ws : Shallow.WorldState U} {addr : BitVec 64} {s : Shallow.Slice}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hRes : Shallow.Resolves ws.mem.origins addr w.bytes s)
    (hWs : ws.mem.WellSized)
    (hCont : A.logic.Entails (Shallow.interpWorld (L := A.logic) stSpec ws)
      (wpOps A .erased envCtx cfg ab onExit rest (ws.mem.loadVal w s :: env) k)) :
    A.logic.Entails (Shallow.interpWorld (L := A.logic) stSpec ws)
      (wpOps A .erased envCtx cfg ab onExit (.load w addrVar :: rest) env k) := by
  rw [← A.logic.sepConj_emp (Shallow.interpWorld (L := A.logic) stSpec ws)] at hCont ⊢
  exact wpOps_cons_load_world_erased_poly hAddr hRes hWs hCont

/-- Bare-LHS (`F = emp`) wrapper for `wpOps_cons_store_world_erased_poly`. -/
theorem wpOps_cons_store_world_bare_erased_poly {Prop_ U : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {w : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → Prop_} {stSpec : Shallow.ShallowState U Prop_}
    {ws : Shallow.WorldState U} {addr : BitVec 64} {s : Shallow.Slice}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hWr : Shallow.Writable ws.mem.origins s)
    (hRes : Shallow.Resolves ws.mem.origins addr w.bytes s)
    (hWs : ws.mem.WellSized)
    (hCont : A.logic.Entails
      (Shallow.interpWorld (L := A.logic) stSpec (ws.withMem (ws.mem.storeVal w s (envGet env valVar))))
      (wpOps A .erased envCtx cfg ab onExit rest env k)) :
    A.logic.Entails (Shallow.interpWorld (L := A.logic) stSpec ws)
      (wpOps A .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k) := by
  rw [← A.logic.sepConj_emp (Shallow.interpWorld (L := A.logic) stSpec _)] at hCont
  rw [← A.logic.sepConj_emp (Shallow.interpWorld (L := A.logic) stSpec ws)]
  exact wpOps_cons_store_world_erased_poly hAddr hWr hRes hWs hCont

/-- Helper lemma for `v4_cfg_cases`: peel one block ID off a membership hypothesis `b ∈ bid :: rest`. -/
theorem cfgCases_mem_cons {b bid : BlockId} {rest : List BlockId} {P : BlockId → Prop}
    (hHead : P bid) (hTail : b ∈ rest → P b) (hMem : b ∈ bid :: rest) : P b := by
  rcases List.mem_cons.mp hMem with rfl | hRest
  · exact hHead
  · exact hTail hRest

/-- Helper lemma for `v4_cfg_cases`: close the empty list tail `b ∈ [] → P b`. -/
theorem cfgCases_mem_nil {b : BlockId} {P : BlockId → Prop} (hMem : b ∈ ([] : List BlockId)) :
    P b := by
  cases hMem

/-- Helper lemma for `v4_cfg_cases`: case-split an unrestricted `b : BlockId` against a concrete
    block list `bids`, delegating blocks outside `bids` to `hOther`. -/
theorem cfgCases_split_list (bids : List BlockId) {P : BlockId → Prop}
    (hIn : ∀ b ∈ bids, P b) (hOther : ∀ b, b ∉ bids → P b) (b : BlockId) : P b := by
  by_cases h : b ∈ bids
  · exact hIn b h
  · exact hOther b h

/-- Flat CFG case-splitting tactic (design adopted from Kraken's `cfg_cases`): splits the
    universal block-step obligation from `wp*_of_cfgTable*` / `regionLiftTerm_of_cfgTable*`
    into one cleanly tagged independent VC per basic block (`case block_<id>`), automatically
    closing unreachable / `False`-invariant blocks. -/
syntax (name := v4CfgCasesStx) "v4_cfg_cases" (" [" term,* "]")? : tactic

/-- Automated basic-block VC generator for ProofLib V4 Shallow and flat `.erased` WP goals
    (design adopted from Kraken's per-block `vcgen` workflow, re-engineered directly over
    ProofLib V4's abstract `IpmLogic`). Steps block entry, `O(1)` pure prefixes, Shallow
    `Op.load`/`Op.store` over `Shallow.interp`/`Shallow.interpWorld`, flat `ptsTo` loads/stores,
    `condBr` splits, `Sym.Simp` state folding (`v4_state_simp`), and CFG-table `hJump`/`hExit`
    dispatch. -/
syntax (name := v4VcgenStx) "v4_vcgen" (" [" term,* "]")? : tactic

end

/-! ## 2. Tactic Implementations (`v4_cfg_cases` & `v4_vcgen`) -/

public meta section

open Lean Meta Elab Tactic

initialize registerTraceClass `v4.vcgen

/-- Extract a concrete `List Nat` literal expression into an array of `Nat`s. -/
private partial def extractNatListLit? (e : Expr) : MetaM (Option (Array Nat)) := do
  let e ← whnfR e
  if e.isAppOfArity ``List.nil 1 then
    return some #[]
  if e.isAppOfArity ``List.cons 3 then
    let args := e.getAppArgs
    let hd ← whnfR args[1]!
    let some n := hd.rawNatLit? <|> (if hd.isAppOfArity ``OfNat.ofNat 3 then (hd.getArg! 1).rawNatLit? else none)
      | return none
    let some tl ← extractNatListLit? args[2]! | return none
    return some (#[n] ++ tl)
  return none

/-- Try to extract the number of blocks of a concrete `V4Fn` referenced anywhere in `target`. -/
private partial def findFnBlockCount? (e : Expr) : MetaM (Option Nat) := do
  let e := (← instantiateMVars e).consumeMData
  if e.isAppOf ``ProofLib.V4.wpBlockTerm || e.isAppOf ``ProofLib.V4.wpBlockStep then
    let args := e.getAppArgs
    if h : 5 < args.size then
      let fnExpr ← whnf args[5]
      if fnExpr.isAppOf ``ProofLib.V4.V4Fn.mk then
        let fnArgs := fnExpr.getAppArgs
        if h2 : 3 < fnArgs.size then
          let mut cur ← whnfR fnArgs[3]
          let mut count := 0
          for _ in [:512] do
            if cur.isAppOfArity ``List.cons 3 then
              count := count + 1
              cur ← whnfR (cur.getArg! 2)
            else if cur.isAppOfArity ``List.nil 1 then
              return some count
            else
              return none
  match e with
  | .forallE _ d b _ =>
    if let some n ← findFnBlockCount? d then return some n
    findFnBlockCount? b
  | .app f a =>
    if let some n ← findFnBlockCount? f then return some n
    findFnBlockCount? a
  | .lam _ d b _ =>
    if let some n ← findFnBlockCount? d then return some n
    findFnBlockCount? b
  | _ => return none

/-- Choose accessible user-facing names when introducing the standard CFG-table step binders
    (`args`, `w`, `F`, `m`, `hInv`, `hMeas`, `hJump`, `hExit`) in `v4_cfg_cases`. -/
private def introCfgStepBinders (mvarId : MVarId) : MetaM (Array FVarId × MVarId) := do
  let ty ← mvarId.withContext do instantiateMVars (← mvarId.getType)
  -- Count leading `∀` binders
  let mut cur := ty
  let mut count := 0
  while cur.isForall do
    count := count + 1
    cur := cur.bindingBody!
  let names : List Name :=
    if count == 7 then [`args, `w, `F, `m, `hInv, `hMeas, `hJump]
    else if count == 8 then [`args, `w, `F, `m, `hInv, `hMeas, `hJump, `hExit]
    else if count == 3 then [`args, `m, `hJump]
    else []
  if names.length == count && count > 0 then
    mvarId.introN count names
  else
    mvarId.intros

/-- Introduce block-VC hypotheses cleanly and close the goal automatically if any introduced
    hypothesis is definitionally or propositionally `False`. Returns `none` if closed, or
    `some g'` otherwise. -/
private def prepCfgCaseGoal (mvarId : MVarId) (tag : Name) : MetaM (Option MVarId) := do
  mvarId.setTag tag
  let (fvars, g) ← introCfgStepBinders mvarId
  -- Try to simplify `match <lit> with ...` inside introduced `Prop` hypotheses (e.g. `hInv`, `hMeas`)
  -- without unfolding `interp`/`wp*`.
  let mut cur := g
  for fv in fvars do
    let isPropHyp ← cur.withContext do
      let decl ← fv.getDecl
      if decl.isLet then return false
      isProp decl.type
    if isPropHyp then
      let s ← saveState
      try
        let decl ← cur.withContext (fv.getDecl)
        let ty ← cur.withContext (whnfR decl.type)
        if ty.isConstOf ``False then
          let sub ← cur.cases fv
          if sub.isEmpty then return none
          restoreState s
        else
          -- Try `v4_state_simp` lightly on hypotheses only if it closes a `False` hyp
          let tySimp ← cur.withContext do
            let (ty', h?) ← runV4StateSimpExpr decl.type
            return (ty', h?)
          if let (ty', some hEq) := tySimp then
            let rep ← cur.replaceLocalDecl fv ty' hEq
            cur := rep.mvarId
            if ty'.isConstOf ``False then
              let sub ← cur.cases rep.fvarId
              if sub.isEmpty then return none
      catch _ => restoreState s
  -- Also check `contradiction` (handles `h : False` or `b = 0` vs `b ≠ 0`)
  let s ← saveState
  try
    if ← cur.contradictionCore { genDiseq := false, useDecide := false } then return none
    restoreState s
  catch _ => restoreState s
  cur.setTag tag
  return some cur

/-- Split a goal of shape `(hb : b ∈ [b₀, b₁, ...]) → P b` into one tagged subgoal
    `case block_<id>` per element of the list. -/
private partial def splitMemListGoal (mvarId : MVarId) (bFVar : FVarId)
    (bids : List Nat) : MetaM (List MVarId) := do
  match bids with
  | [] =>
    let s ← saveState
    try
      let (hb, gBody) ← mvarId.intro1
      let sub ← gBody.cases hb
      if sub.isEmpty then return []
      restoreState s
      return [mvarId]
    catch _ =>
      restoreState s
      return [mvarId]
  | bid :: rest =>
    -- Goal has `b : BlockId` in context and target `b ∈ bid :: rest → ...`.
    -- Apply `cfgCases_mem_cons` by reverting `b`? Even cleaner: introduce `hb`, apply
    -- `cfgCases_mem_cons` to `hb` using `Or.elim` via `List.eq_or_mem_of_mem_cons`!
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
      let headGoals ← match ← prepCfgCaseGoal gHead2 (Name.mkSimple s!"block_{bid}") with
        | none => pure []
        | some gH => pure [gH]
      let gTail0 := csTail.mvarId
      let hRestFv := csTail.fields[0]!.fvarId!
      let gTail1 ← gTail0.tryClear hb
      let (_, gTail2) ← gTail1.revert #[hRestFv]
      let tailGoals ← splitMemListGoal gTail2 bFVar rest
      return headGoals ++ tailGoals
    | _ =>
      return [mvarId]

@[tactic v4CfgCasesStx]
public def evalV4CfgCases : Tactic := fun stx => withMainContext do
  let explicitStx? : Option (Array (TSyntax `term)) := match stx with
    | `(tactic| v4_cfg_cases [$ts,*]) => some ts.getElems
    | _ => none
  let mvarId ← getMainGoal
  let target := (← mvarId.withContext do instantiateMVars (← mvarId.getType)).consumeMData
  -- Case A: Goal starts with `∀ (b : BlockId), b ∈ blocks → ...` (from `*_of_cfgTable_blocks`)
  if let .forallE bName bTy _ _ := target then
    let bTyW ← mvarId.withContext (whnf bTy)
    if bTyW.isConstOf ``Nat then
      -- Check whether the next binder is `b ∈ blocks`
      let (bFv, gAfterB) ← mvarId.intro bName
      let nextTy := (← gAfterB.withContext do instantiateMVars (← gAfterB.getType)).consumeMData
      if let .forallE _ memTy _ _ := nextTy then
        let memTyW ← gAfterB.withContext (whnfR memTy)
        if memTyW.isAppOfArity ``Membership.mem 5 then
          let listExpr := memTyW.getArg! 3
          if let some bidsArr ← gAfterB.withContext (extractNatListLit? listExpr) then
            let goals ← splitMemListGoal gAfterB bFv bidsArr.toList
            replaceMainGoal goals
            return
      -- Case B: Unrestricted `∀ (b : BlockId), ...` (from `*_of_cfgTable` / `*_of_cfgTable_wf`)
      let bidsList : List Nat ← match explicitStx? with
        | some ts =>
          let mut out : Array Nat := #[]
          for t in ts do
            let e ← elabTerm t (some (mkConst ``Nat))
            let eW ← whnfR e
            let some n := eW.rawNatLit? <|> (if eW.isAppOfArity ``OfNat.ofNat 3 then (eW.getArg! 1).rawNatLit? else none)
              | throwError "v4_cfg_cases: block ID must be a natural number literal, got `{e}`"
            out := out.push n
          pure out.toList
        | none =>
          match ← gAfterB.withContext (findFnBlockCount? nextTy) with
          | some n => pure (List.range n)
          | none =>
            throwError "v4_cfg_cases: could not infer block list automatically; pass explicit IDs `v4_cfg_cases [0, 1, ...]` or use `*_of_cfgTable_blocks`"
      -- Build the `List BlockId` expression
      let mut listExpr := mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``Nat)
      for bid in bidsList.reverse do
        listExpr := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``Nat) (mkNatLit bid) listExpr
      -- Revert `b` and apply `cfgCases_split_list`
      let (_, gRev) ← gAfterB.revert #[bFv]
      let [gIn, gOther] ← gRev.apply (← mkAppM ``cfgCases_split_list #[listExpr])
        | throwError "v4_cfg_cases: failed to apply `cfgCases_split_list`"
      let (bFvIn, gInBody) ← gIn.intro bName
      let inGoals ← splitMemListGoal gInBody bFvIn bidsList
      let otherGoals ← match ← prepCfgCaseGoal gOther `other with
        | none => pure []
        | some gO => pure [gO]
      replaceMainGoal (inGoals ++ otherGoals)
      return
  throwError "v4_cfg_cases: expected goal `∀ (b : BlockId), ...` from `*_of_cfgTable*` or `regionLiftTerm_of_cfgTable*`"

/-! ### `v4_vcgen`: Shallow & Flat `.erased` Basic-Block VC Generator -/

/-- Match `L.Entails lhs rhs` on either polymorphic `IpmLogic.Entails` or concrete `Entails`. -/
private def matchVcgenEntails? (ty : Expr) : MetaM (Option (Expr × Expr × Expr × Expr)) := do
  let ty := (← instantiateMVars ty).consumeMData
  if ty.isAppOfArity ``AtomSep.IPM.IpmLogic.Entails 4 then
    let a := ty.getAppArgs
    return some (a[0]!, a[1]!, a[2]!.consumeMData, a[3]!.consumeMData)
  if ty.getAppNumArgs == 2 then
    let a := ty.getAppArgs
    let (lhs, rhs) := (a[0]!.consumeMData, a[1]!.consumeMData)
    let propTy ← inferType lhs
    if !(← isDefEq propTy (← inferType rhs)) then return none
    if let some logicExpr ← synthInstance? (mkApp (mkConst ``AtomSep.IPM.IpmLogic) propTy) then
      let entApp := mkApp4 (mkConst ``AtomSep.IPM.IpmLogic.Entails) propTy logicExpr lhs rhs
      if ← withTransparency .default (isDefEq ty entApp) then
        return some (propTy, logicExpr, lhs, rhs)
  return none

/-- Classify a Shallow LHS as `interp st ∗ F`, `interpWorld spec ws ∗ F`, bare `interp st`,
    or bare `interpWorld spec ws`. -/
private inductive ShallowLhsKind where
  | memFramed (st : Expr)
  | memBare (st : Expr)
  | worldFramed (ws : Expr)
  | worldBare (ws : Expr)

private def classifyShallowLhs? (propTy logicExpr lhs : Expr) : MetaM (Option ShallowLhsKind) := do
  let lhs := (← instantiateMVars lhs).consumeMData
  if lhs.isAppOfArity ``ProofLib.V4.Shallow.interp 3 then
    return some (.memBare (lhs.getArg! 2))
  if lhs.isAppOfArity ``ProofLib.V4.Shallow.interpWorld 5 then
    return some (.worldBare (lhs.getArg! 4))
  -- Check `sepConj (interp ...) F` or concrete `∗`
  let sepPair? : Option (Expr × Expr) ←
    if lhs.isAppOfArity ``AtomSep.IPM.IpmLogic.sepConj 4 then
      pure (some (lhs.getArg! 2, lhs.getArg! 3))
    else if lhs.getAppNumArgs == 2 then
      let a := lhs.getAppArgs
      let sepApp := mkApp4 (mkConst ``AtomSep.IPM.IpmLogic.sepConj) propTy logicExpr a[0]! a[1]!
      if ← withTransparency .default (isDefEq lhs sepApp) then
        pure (some (a[0]!, a[1]!))
      else pure none
    else pure none
  if let some (l, _) := sepPair? then
    let l := l.consumeMData
    if l.isAppOfArity ``ProofLib.V4.Shallow.interp 3 then
      return some (.memFramed (l.getArg! 2))
    if l.isAppOfArity ``ProofLib.V4.Shallow.interpWorld 5 then
      return some (.worldFramed (l.getArg! 4))
  return none

/-- Try to close a pure side condition (such as `hAddr`, `hRes`, `hWr`, `hWs`, `b' ∈ blocks`)
    using `rfl`, user hints, local context assumptions, `v4_frame`, `decide`, or `omega`. -/
private def tryCloseVcgenSide (mvarId : MVarId) (hints : Array Expr) : MetaM Bool := do
  -- 1. `rfl`
  let s ← saveState
  try mvarId.refl; return true catch _ => restoreState s
  -- 2. Direct hints
  for h in hints do
    let sh ← saveState
    try
      if (← mvarId.apply h).isEmpty then return true
      restoreState sh
    catch _ => restoreState sh
  -- 3. Local assumption
  let s ← saveState
  try mvarId.assumption; return true catch _ => restoreState s
  -- 4. `v4_state_simp` then `rfl` / `assumption` / `decide`
  let s ← saveState
  try
    match ← runV4StateSimpGoal mvarId with
    | none => return true
    | some g =>
      let sr ← saveState
      try g.refl; return true catch _ => restoreState sr
      let sa ← saveState
      try g.assumption; return true catch _ => restoreState sa
      let ty ← g.withContext do instantiateMVars (← g.getType)
      if !ty.hasFVar && !ty.hasMVar then
        let sd ← saveState
        try
          if ← g.withContext (isDefEq (← mkDecide ty) (mkConst ``true)) then
            g.assign (← g.withContext (mkDecideProof ty))
            return true
          restoreState sd
        catch _ => restoreState sd
      restoreState s
  catch _ => restoreState s
  -- 5. `v4_frame` (handles `Resolves` / `Writable` / `WellSized` preservation across stacked writes!)
  let s ← saveState
  try
    let rem ← mvarId.withContext do
      let gTy ← instantiateMVars (← mvarId.getType)
      let fn := gTy.getAppFn
      if fn.isConstOf ``ProofLib.V4.Shallow.Writable || fn.isConstOf ``ProofLib.V4.Shallow.Resolves ||
         fn.isConstOf ``ProofLib.V4.Shallow.MemState.WellSized then
        -- Try applying hints/hyps via `v4_frame` logic
        for ldecl in (← getLCtx) do
          if ldecl.isImplementationDetail then continue
          let sh ← saveState
          try
            if (← mvarId.apply ldecl.toExpr).isEmpty then return true
            restoreState sh
          catch _ => restoreState sh
      return false
    if rem then return true
    restoreState s
  catch _ => restoreState s
  -- 6. Ground `decide` (with zeta-reduction for `let`-bound `RegionView` membership like `0 ∈ rv.exits`)
  let s ← saveState
  try
    mvarId.withContext do
      let ty ← zetaReduce (← instantiateMVars (← mvarId.getType))
      if ty.hasFVar || ty.hasMVar then throwError "non-ground"
      if !(← isDefEq (← mkDecide ty) (mkConst ``true)) then throwError "false"
      mvarId.assign (← mkDecideProof ty)
    return true
  catch _ => restoreState s
  -- 7. `omega`
  let s ← saveState
  try
    mvarId.withContext do
      let mut facts : List Expr := []
      for ldecl in (← getLCtx) do
        if !ldecl.isImplementationDetail then facts := ldecl.toExpr :: facts
      Lean.Elab.Tactic.Omega.omega facts mvarId
    return true
  catch _ => restoreState s
  return false

/-- Try to step a Shallow `.erased` `Op.load` or `Op.store` directly over `Shallow.interp` /
    `Shallow.interpWorld` using the polymorphic rules in `CfgCases.lean`, discovering the
    matching `Resolves` / `Writable` / `WellSized` proofs from `hints` and the local context
    (plus `v4_frame` preservation across stacked stores). Automatically strips leading `emp ∗`
    on LHS before classifying `Shallow.interp` / `Shallow.interpWorld`. -/
private def tryStepShallowLoadStore (hints : Array Expr) : TacticM Bool := do
  let g0 ← getMainGoal
  let sTop ← saveState
  -- Strip leading `emp ∗ P` or `P ∗ emp` on LHS (e.g. from `emitLeak .erased`) before classifying!
  let mut g := g0
  for _ in [:4] do
    let ty ← g.withContext do instantiateMVars (← g.getType)
    let some (propTy, logicExpr, lhs, _) ← g.withContext (matchVcgenEntails? ty) | break
    let sepPair? : Option (Expr × Expr) ← g.withContext do
      if lhs.isAppOfArity ``AtomSep.IPM.IpmLogic.sepConj 4 then
        return some (lhs.getArg! 2, lhs.getArg! 3)
      else if lhs.getAppNumArgs == 2 then
        let a := lhs.getAppArgs
        let sepApp := mkApp4 (mkConst ``AtomSep.IPM.IpmLogic.sepConj) propTy logicExpr a[0]! a[1]!
        if ← withTransparency .default (isDefEq lhs sepApp) then return some (a[0]!, a[1]!)
      return none
    let some (l, r) := sepPair? | break
    let isEmp (x : Expr) : MetaM Bool := do
      let x := x.consumeMData
      if x.isAppOfArity ``AtomSep.IPM.IpmLogic.emp 2 then return true
      withTransparency .default (isDefEq x (mkApp2 (mkConst ``AtomSep.IPM.IpmLogic.emp) propTy logicExpr))
    if ← g.withContext (isEmp l) then
      if let [g'] ← g.applyConst ``ProofLib.V4.Tactics.entails_emp_left_lhs then g := g' else break
    else if ← g.withContext (isEmp r) then
      if let [g'] ← g.applyConst ``ProofLib.V4.Tactics.entails_emp_right_lhs then g := g' else break
    else break
  let ty ← g.withContext do instantiateMVars (← g.getType)
  let some (propTy, logicExpr, lhs, rhs) ← g.withContext (matchVcgenEntails? ty)
    | restoreState sTop; return false
  let some lhsKind ← g.withContext (classifyShallowLhs? propTy logicExpr lhs)
    | restoreState sTop; return false
  let rhsW ← g.withContext (whnfR rhs)
  if !rhsW.isAppOfArity ``ProofLib.V4.wpOps 10 then restoreState sTop; return false
  let opsW ← g.withContext (whnfR (rhsW.getArg! 7))
  if !opsW.isAppOfArity ``List.cons 3 then restoreState sTop; return false
  let opW ← g.withContext (whnfR (opsW.getArg! 1))
  let isLoad := opW.isAppOfArity ``ProofLib.V4.Op.load 2
  let isStore := opW.isAppOfArity ``ProofLib.V4.Op.store 3
  if !isLoad && !isStore then restoreState sTop; return false
  let lemmaName : Name := match isLoad, lhsKind with
    | true,  .memFramed _   => ``wpOps_cons_load_shallow_erased_poly
    | true,  .memBare _     => ``wpOps_cons_load_shallow_bare_erased_poly
    | true,  .worldFramed _ => ``wpOps_cons_load_world_erased_poly
    | true,  .worldBare _   => ``wpOps_cons_load_world_bare_erased_poly
    | false, .memFramed _   => ``wpOps_cons_store_shallow_erased_poly
    | false, .memBare _     => ``wpOps_cons_store_shallow_bare_erased_poly
    | false, .worldFramed _ => ``wpOps_cons_store_world_erased_poly
    | false, .worldBare _   => ``wpOps_cons_store_world_bare_erased_poly
  try
    -- Pin `A := rhsW.getArg! 1` before `g.apply` so `A.logic` reduces to the goal's `IpmLogic`
    -- (e.g. `(ciscArch L).logic ≡ L` or `arm64V4Arch.logic ≡ instIpmLogicAtomSep`) prior to
    -- left-to-right unification of `IpmLogic.Entails` / `IpmLogic.sepConj`.
    let archExpr := rhsW.getArg! 1
    let lemExpr ← g.withContext do
      let lem ← mkConstWithFreshMVarLevels lemmaName
      let lemTy ← inferType lem
      let (mvars, _, _) ← forallMetaTelescopeReducing lemTy
      -- `A` is parameter index 1 for `*_shallow*` (`{Prop_} {A}`) and index 2 for `*_world*` (`{Prop_} {U} {A}`)
      let archIdx := match lhsKind with
        | .worldFramed _ | .worldBare _ => 2
        | .memFramed _ | .memBare _ => 1
      if h : archIdx < mvars.size then
        discard <| isDefEq mvars[archIdx] archExpr
      return mkAppN lem mvars
    let subgoals ← g.apply lemExpr
    -- Classify subgoals by head rather than position, because `MVarId.apply` appends
    -- unassigned implicit metavariables (`?addr`, `?s`) after `hCont`.
    let mut hAddr? : Option MVarId := none
    let mut hRes? : Option MVarId := none
    let mut hWr? : Option MVarId := none
    let mut hWs? : Option MVarId := none
    let mut contGoal? : Option MVarId := none
    for sg in subgoals do
      let sgTy ← sg.withContext do instantiateMVars (← sg.getType)
      let fn := sgTy.getAppFn
      if hAddr?.isNone && fn.isConstOf ``Eq then hAddr? := some sg
      else if hRes?.isNone && fn.isConstOf ``ProofLib.V4.Shallow.Resolves then hRes? := some sg
      else if hWr?.isNone && fn.isConstOf ``ProofLib.V4.Shallow.Writable then hWr? := some sg
      else if hWs?.isNone && fn.isConstOf ``ProofLib.V4.Shallow.MemState.WellSized then hWs? := some sg
      else if contGoal?.isNone && (← sg.withContext (matchVcgenEntails? sgTy)).isSome then
        contGoal? := some sg
    let some contGoal := contGoal? | restoreState sTop; return false
    -- Solve in dependency order: `hAddr` (instantiates `?addr`), then `hRes` (instantiates `?s`),
    -- then `hWr` (for stores), then `hWs`.
    let closeAddrGoal (gAddr : MVarId) : TacticM Bool := do
      if ← gAddr.isAssigned then return true
      let ty ← gAddr.withContext do instantiateMVars (← gAddr.getType)
      let some (_, lhs, rhs) := ty.eq? | return false
      -- Reduce `(envGet env idx).as64` eagerly via `whnf` (handles arbitrary literal indices
      -- `0, 1, 2, ...` in O(idx)), then fold any pointer arithmetic via `Sym.Simp`.
      let lhsRed ← gAddr.withContext (whnf lhs)
      let (lhsNorm, hSym?) ← gAddr.withContext do
        try runV4StateSimpExpr lhsRed catch _ => pure (lhsRed, none)
      let sr ← saveState
      try
        let ok ← gAddr.withContext <| withAssignableSyntheticOpaque (isDefEq rhs lhsNorm)
        if ok then
          match hSym? with
          | none => gAddr.refl; return true
          | some hEq =>
            gAddr.assign hEq
            return true
        restoreState sr
      catch _ => restoreState sr
      tryCloseVcgenSide gAddr hints
    let rec closeSide : Nat → MVarId → TacticM Bool
      | 0, _ => return false
      | fuel' + 1, sg => do
      if ← sg.isAssigned then return true
      let sg ← match ← try runV4StateSimpGoal sg catch _ => pure (some sg) with
        | none => return true
        | some sg' => pure sg'
      if ← withAssignableSyntheticOpaque (tryCloseVcgenSide sg hints) then return true
      -- Peel `WellSized (st.storeVal w s v)` directly via `wellSized_storeVal_of_resolves`
      -- (handles arbitrary multi-store chains in one block using existing `Resolves` witnesses).
      let sgTy ← sg.withContext do instantiateMVars (← sg.getType)
      if sgTy.isAppOfArity ``ProofLib.V4.Shallow.MemState.WellSized 1 then
        let stArg ← sg.withContext (whnfR sgTy.appArg!)
        if stArg.isAppOf ``ProofLib.V4.Shallow.MemState.storeVal then
          let sw ← saveState
          try
            let subgs ← sg.applyConst ``ProofLib.V4.Shallow.wellSized_storeVal_of_resolves
            -- Solve `Resolves` subgoal(s) first (instantiating `?addr`), then `WellSized`
            let mut resGoals : List MVarId := []
            let mut otherGoals : List MVarId := []
            for ssub in subgs do
              let sty ← ssub.withContext do instantiateMVars (← ssub.getType)
              if sty.isAppOf ``ProofLib.V4.Shallow.Resolves then resGoals := resGoals ++ [ssub]
              else otherGoals := otherGoals ++ [ssub]
            let mut allOk := true
            for ssub in resGoals ++ otherGoals do
              if !(← ssub.isAssigned) then
                if !(← closeSide fuel' ssub) then
                  allOk := false
                  break
            if allOk then return true
            restoreState sw
          catch _ => restoreState sw
      let sf ← saveState
      let savedGoals ← getGoals
      setGoals [sg]
      try
        withAssignableSyntheticOpaque <| evalTactic (← `(tactic| v4_frame))
        if (← getGoals).isEmpty then
          setGoals savedGoals
          return true
        restoreState sf
      catch _ => restoreState sf
      return false
    if let some gAddr := hAddr? then
      if !(← closeAddrGoal gAddr) then
        trace[v4.vcgen] "shallow load/store: failed hAddr: {← gAddr.getType}"
        restoreState sTop; return false
    if let some gRes := hRes? then
      if !(← closeSide 16 gRes) then
        trace[v4.vcgen] "shallow load/store: failed hRes: {← gRes.getType}"
        restoreState sTop; return false
    if let some gWr := hWr? then
      if !(← closeSide 16 gWr) then
        trace[v4.vcgen] "shallow load/store: failed hWr: {← gWr.getType}"
        restoreState sTop; return false
    if let some gWs := hWs? then
      if !(← closeSide 16 gWs) then
        trace[v4.vcgen] "shallow load/store: failed hWs: {← gWs.getType}"
        restoreState sTop; return false
    -- Verify no implicit metavariables (`?addr`, `?s`) remain unassigned
    for sg in subgoals do
      if sg == contGoal then continue
      if !(← sg.isAssigned) then
        trace[v4.vcgen] "shallow load/store: unassigned subgoal {← sg.getType}"
        restoreState sTop; return false
    let contGoal' ←
      try
        match ← runV4StateSimpGoal contGoal with
        | none => replaceMainGoal []; return true
        | some g' => pure g'
      catch _ => pure contGoal
    replaceMainGoal [contGoal']
    return true
  catch ex =>
    trace[v4.vcgen] "shallow load/store exception: {ex.toMessageData}"
    restoreState sTop
    return false

/-- Try to dispatch a `wpBlockTerm ... b' args'` jump goal using a CFG-table `hJump` or
    `RegionLiftTerm` `hExit` hypothesis in the local context. Returns `(dispatched, hasJumpHyps)`. -/
private def tryDispatchCfgJump (hints : Array Expr) : TacticM (Bool × Bool) := do
  let g ← getMainGoal
  let ty ← g.withContext do instantiateMVars (← g.getType)
  let some (_, _, _, rhs) ← g.withContext (matchVcgenEntails? ty) | return (false, false)
  let rhsW ← g.withContext (whnfR rhs)
  if !rhsW.isAppOf ``ProofLib.V4.wpBlockTerm then return (false, false)
  -- Search local context for a jump/exit IH whose conclusion unifies with `ty`
  let hyps ← g.withContext do
    let mut out : Array Expr := #[]
    for ldecl in (← getLCtx) do
      if ldecl.isImplementationDetail || ldecl.isLet then continue
      let hTy ← instantiateMVars ldecl.type
      if hTy.isForall then
        -- Quick structural filter: conclusion mentions `wpBlockTerm`
        let hasWp ← forallTelescopeReducing hTy fun _ body => do
          let body := body.consumeMData
          match ← matchVcgenEntails? body with
          | some (_, _, _, r) => return (← whnfR r).isAppOf ``ProofLib.V4.wpBlockTerm
          | none => return false
        if hasWp then out := out.push ldecl.toExpr
    return out
  if hyps.isEmpty then return (false, false)
  for hJump in hyps do
    let s ← saveState
    try
      let subgoals ← g.apply hJump
      -- If `hJump` carries a membership obligation `b' ∈ blocks` (cutpoint table), reject
      -- `hJump` unless `b' ∈ blocks` actually holds — allowing `v4_vcgen` to step inline
      -- through non-cutpoint straight-line blocks automatically!
      let mut memFailed := false
      let mut remaining : List MVarId := []
      for sg in subgoals do
        if ← sg.isAssigned then continue
        let sgTy ← sg.withContext do whnfR (← instantiateMVars (← sg.getType))
        let isMemGoal := sgTy.isAppOfArity ``Membership.mem 5
        let sg' ← match ← runV4StateSimpGoal sg with
          | none => continue
          | some g' => pure g'
        if ← tryCloseVcgenSide sg' hints then continue
        if isMemGoal then
          memFailed := true
          break
        remaining := remaining ++ [sg']
      if memFailed then
        restoreState s
        continue
      replaceMainGoal remaining
      return (true, true)
    catch _ => restoreState s
  return (false, true)

/-- Extract the concrete `BlockId` argument from a `wpBlockTerm` application, if literal. -/
private def extractWpBlockId? (rhsW : Expr) : MetaM (Option Nat) := do
  if rhsW.isAppOf ``ProofLib.V4.wpBlockTerm && 10 < rhsW.getAppNumArgs then
    let bArg ← whnfR (rhsW.getArg! 10)
    return bArg.rawNatLit? <|>
      (if bArg.isAppOfArity ``OfNat.ofNat 3 then (bArg.getArg! 1).rawNatLit? else none)
  return none

/-- Recursive basic-block VCGen driver: enters the current block (`entered = false → true`),
    steps all pure ops, Shallow loads/stores, flat loads/stores, splits `condBr`, dispatches
    CFG jumps via `hJump`/`hExit` (allowing bounded acyclic inlining through non-cutpoint
    blocks when `inlineFuel > 0` and a jump hypothesis is present), and folds residual states
    with `v4_state_simp`. -/
private partial def runV4VcgenOnGoal (hints : Array Expr) (entered : Bool)
    (visitedBlocks : List Nat) (inlineFuel : Nat) (fuel : Nat) :
    TacticM Bool := do
  if fuel == 0 then return false
  let gs ← getGoals
  if gs.isEmpty then return true
  let g ← getMainGoal
  let ty ← g.withContext do instantiateMVars (← g.getType)
  let some (_, _, _, rhs) ← g.withContext (matchVcgenEntails? ty) | do
    -- Not an entailment goal: just normalize with `v4_state_simp` and try closing
    match ← runV4StateSimpGoal g with
    | none => replaceMainGoal []; return true
    | some g' =>
      if ← tryCloseVcgenSide g' hints then replaceMainGoal []; return true
      replaceMainGoal [g']
      return false
  let rhsW ← g.withContext (whnfR rhs)
  let head := rhsW.getAppFn.constName?
  match head with
  | some ``ProofLib.V4.wpBlockTerm
  | some ``ProofLib.V4.wpFnTerm =>
    let bid? ← g.withContext (extractWpBlockId? rhsW)
    let mut nextInlineFuel := inlineFuel
    -- If we already entered a block, first try dispatching via CFG-table `hJump` / `hExit`.
    -- Only step inline into an unlisted non-cutpoint block if: (a) a jump hypothesis exists
    -- in context (cutpoint table workflow), (b) `inlineFuel > 0`, and (c) `bid` has not
    -- already been visited along this path (never unroll a loop back-edge).
    if entered then
      let (dispatched, hasJumpHyps) ← tryDispatchCfgJump hints
      if dispatched then return true
      if !hasJumpHyps || inlineFuel == 0 then return false
      if let some b := bid? then
        if visitedBlocks.contains b then return false
      nextInlineFuel := inlineFuel - 1
    let nextVisited := match bid? with | some b => b :: visitedBlocks | none => visitedBlocks
    -- Enter the block (preferring L2-aware entry if applicable)
    let enteredOk ← do
      let s ← saveState
      try
        evalTactic (← `(tactic| wp_erased_enter_l2))
        pure true
      catch _ =>
        restoreState s
        try
          evalTactic (← `(tactic| wp_erased_enter))
          pure true
        catch _ =>
          restoreState s
          pure false
    if !enteredOk then return false
    discard <| runV4VcgenOnGoal hints true nextVisited nextInlineFuel (fuel - 1)
    return true
  | some ``ProofLib.V4.wpOps =>
    let opsW ← g.withContext (whnfR (rhsW.getArg! 7))
    if opsW.isAppOfArity ``List.nil 1 then
      let ok ← try evalTactic (← `(tactic| wp_erased_term)); pure true catch _ => pure false
      if ok then
        discard <| runV4VcgenOnGoal hints entered visitedBlocks inlineFuel (fuel - 1)
        return true
      return false
    if opsW.isAppOfArity ``List.cons 3 then
      let opW ← g.withContext (whnfR (opsW.getArg! 1))
      if opW.isAppOf ``ProofLib.V4.Op.pure then
        let ok ← try evalTactic (← `(tactic| wp_erased_pure)); pure true catch _ => pure false
        if ok then
          discard <| runV4VcgenOnGoal hints entered visitedBlocks inlineFuel (fuel - 1)
          return true
        return false
      if opW.isAppOf ``ProofLib.V4.Op.load || opW.isAppOf ``ProofLib.V4.Op.store then
        if ← tryStepShallowLoadStore hints then
          discard <| runV4VcgenOnGoal hints entered visitedBlocks inlineFuel (fuel - 1)
          return true
        let ok ←
          if opW.isAppOf ``ProofLib.V4.Op.load then
            try evalTactic (← `(tactic| wp_erased_load)); pure true catch _ => pure false
          else
            try evalTactic (← `(tactic| wp_erased_store)); pure true catch _ => pure false
        if ok then
          discard <| runV4VcgenOnGoal hints entered visitedBlocks inlineFuel (fuel - 1)
          return true
        return false
    return false
  | some ``ProofLib.V4.wpTerm =>
    let termW ← g.withContext (whnfR (rhsW.getArg! 8))
    if termW.isAppOf ``ProofLib.V4.Term.condBr then
      let s ← saveState
      let hCondId := mkIdent `hCond
      let splitOk ← try evalTactic (← `(tactic| wp_erased_split $hCondId)); pure true catch _ => restoreState s; pure false
      if !splitOk then return false
      let branchGoals ← getGoals
      let mut outGoals : List MVarId := []
      for bg in branchGoals do
        setGoals [bg]
        discard <| runV4VcgenOnGoal hints entered visitedBlocks inlineFuel (fuel - 1)
        outGoals := outGoals ++ (← getGoals)
      setGoals outGoals
      return true
    let ok ← try evalTactic (← `(tactic| wp_erased_term)); pure true catch _ => pure false
    if ok then
      let afterGoals ← getGoals
      let mut outGoals : List MVarId := []
      for ag in afterGoals do
        setGoals [ag]
        discard <| runV4VcgenOnGoal hints entered visitedBlocks inlineFuel (fuel - 1)
        outGoals := outGoals ++ (← getGoals)
      setGoals outGoals
      return true
    return false
  | some ``ite =>
    let s ← saveState
    let hCondId := mkIdent `hCond
    let splitOk ← try evalTactic (← `(tactic| wp_erased_split $hCondId)); pure true catch _ => restoreState s; pure false
    if !splitOk then return false
    let branchGoals ← getGoals
    let mut outGoals : List MVarId := []
    for bg in branchGoals do
      setGoals [bg]
      discard <| runV4VcgenOnGoal hints entered visitedBlocks inlineFuel (fuel - 1)
      outGoals := outGoals ++ (← getGoals)
    setGoals outGoals
    return true
  | _ =>
    -- Reached a postcondition or residual entailment: fold states with `v4_state_simp`
    let g' ← match ← runV4StateSimpGoal g with
      | none => replaceMainGoal []; return true
      | some g' => pure g'
    if ← tryCloseVcgenSide g' hints then
      replaceMainGoal []; return true
    replaceMainGoal [g']
    return false

@[tactic v4VcgenStx]
public def evalV4Vcgen : Tactic := fun stx => withMainContext do
  let hints : Array Expr ← match stx with
    | `(tactic| v4_vcgen [$ts,*]) => ts.getElems.mapM fun t => elabTerm t none
    | _ => pure #[]
  let restGoals := (← getGoals).tail!
  setGoals [← getMainGoal]
  let progressed ← runV4VcgenOnGoal hints false [] 4 64
  if !progressed then
    -- At minimum try `v4_state_simp` on the goal if it's already a pure VC (fail if unchanged)
    let cur ← getGoals
    if cur.length == 1 then
      let s ← saveState
      try
        match ← runV4StateSimpGoal cur[0]! (failIfUnchanged := true) with
        | none => setGoals restGoals; return
        | some g' => setGoals (g' :: restGoals); return
      catch _ => restoreState s
    throwError "v4_vcgen: no VCGen step applies on current goal"
  setGoals ((← getGoals) ++ restGoals)

end

end ProofLib.V4.Tactics
