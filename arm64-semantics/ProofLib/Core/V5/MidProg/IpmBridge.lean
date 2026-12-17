/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public import ProofLib.IPM.Dsl
public import ProofLib.Core.V5.MidProg.Tactics
public import ProofLib.Core.V5.SymGrind

/-!
# Thin Tier-0 `ProofLib.IPM` Bridge for `MidProg` (`ProofLib.Core.V5.MidProg.IpmBridge`)

- **Layer / Role**: ISA-agnostic V5 tactic bridge (`prooflib-core`, `Role::Proof`, zero target-ISA
  imports, zero extra axioms).
- **Exports**:
  - Re-exports the canonical `ProofLib.IPM.Dsl` (`ipm enter`, `ipm have`, `ipm update`, `ipm goal`,
    `ipm frame`, `ipm frame!`, `ipm ctx`, `ipm exit`) for every Tier-0 `MidProg` proof.
  - Completes `ElimBupd` / `ElimUninit` instances across `MidProg` terminators and depth-indexed
    `progArchN` calls so `ipm update` eliminates `|==>` and materializes `ptsToUninit` natively.
  - Clean `EnvsEntails` ↔ `Entails` round-trip helpers (`EnvsEntails.stop_empty_pers`,
    `v5ExitIpmClean`, `v5WithProgEntails`) that avoid `□ emp ∗ ...` clutter when `Δp = .empty`.
  - Ergonomic Tier-0 IPM bridge tactics working uniformly on BOTH `P ⊢ Q` and `EnvsEntails Δp Δs Q`:
    - `v5_ipm_do <tac>` — step any `prog_*` tactic inside IPM mode (`EnvsEntails`) and re-enter
      IPM mode cleanly on surviving goals.
    - `v5_ipm_unpack` — unpack top-level `∃ₛ`, `⌜φ⌝`, and `□` from the LHS into Lean hypotheses
      while keeping concrete `⊢`.
    - `v5_ipm_frame` — enter IPM mode if needed, split leading `⌜φ⌝ ∗ Q` / `Q ∗ ⌜φ⌝` (auto-closing
      pure side goals via `Sym.Grind`), and run `ipm frame!`.
    - `v5_ipm_apply <lem>` — apply an entailment / wand / IH lemma `lem` with automatic IPM framing
      and `Sym.Grind` pure side-goal discharge.
    - `v5_ipm_reclaim` — step `.ret` / `prog_reclaim`, introduce `|==>`, and finish/frame the
      postcondition with `v5_ipm_frame`.
-/

set_option autoImplicit false

namespace ProofLib.Core.V5

open AtomSep AtomSep.IPM
open ProofLib.V4

public section

/-! ## 1. Clean `EnvsEntails` ↔ `Entails` Round-Trip & Modal Instances -/

/-- Clean exit from IPM mode when the persistent context `Δp` is `.empty`, avoiding `□ emp ∗ ...`. -/
theorem envsEntails_stop_empty_pers {Prop_ : Type} [L : IpmLogic Prop_]
    {Δs : Env Prop_} {Q : Prop_}
    (h : L.Entails Δs.interp Q) :
    EnvsEntails (.empty : Env Prop_) Δs Q := by
  unfold EnvsEntails
  rw [Env.interp, L.pers_emp, L.emp_sepConj]
  exact h

/-- Clean exit from IPM mode when `Δp` is a single `[IsPersistent P]` leaf (e.g. `ptsTo ro .discarded bs`),
    stripping the redundant outer `□` so `prog_steps_block` / `v5_vcgen` see `ptsTo` directly. -/
theorem envsEntails_stop_pers_leaf {Prop_ : Type} [L : IpmLogic Prop_]
    {name : String} {P : Prop_} [hPers : IsPersistent P] {Δs : Env Prop_} {Q : Prop_}
    (h : L.Entails (L.sepConj P Δs.interp) Q) :
    EnvsEntails (.leaf name P) Δs Q := by
  unfold EnvsEntails
  rw [Env.interp, L.pers_eq_self P hPers.persistent]
  exact h

/-- Eliminate redundant `□` around any `[IsPersistent P]` proposition (`□ P = P`). -/
theorem pers_strip_of_persistent {Prop_ : Type} [L : IpmLogic Prop_]
    (P : Prop_) [hPers : IsPersistent P] :
    L.pers P = P :=
  L.pers_eq_self P hPers.persistent

/-- Peel top-level `∃ₛ` on the LHS of `L.Entails`. -/
theorem entails_unpack_exists_left {Prop_ α : Type} {L : IpmLogic Prop_}
    {Φ : α → Prop_} {R Q : Prop_}
    (h : ∀ x : α, L.Entails (L.sepConj (Φ x) R) Q) :
    L.Entails (L.sepConj (L.sepExistsT Φ) R) Q := by
  rw [L.sepExistsT_sepConj_left]
  exact L.sepExistsT_elim h

/-- Peel top-level `∃ₛ` on the RHS of a separating conjunction on the LHS of `L.Entails`. -/
theorem entails_unpack_exists_right {Prop_ α : Type} {L : IpmLogic Prop_}
    {P : Prop_} {Φ : α → Prop_} {Q : Prop_}
    (h : ∀ x : α, L.Entails (L.sepConj P (Φ x)) Q) :
    L.Entails (L.sepConj P (L.sepExistsT Φ)) Q := by
  rw [L.sepConj_comm, L.sepExistsT_sepConj_left]
  exact L.sepExistsT_elim fun x => by rw [L.sepConj_comm]; exact h x

/-- Peel top-level `⌜φ⌝` on the RHS of a separating conjunction on the LHS of `L.Entails`. -/
theorem entails_unpack_pure_right {Prop_ : Type} {L : IpmLogic Prop_}
    {P : Prop_} {φ : Prop} {Q : Prop_}
    (h : φ → L.Entails P Q) :
    L.Entails (L.sepConj P (L.pure φ)) Q := by
  rw [L.sepConj_comm]
  exact L.pure_sepConj_elim_left h

/-- Peel top-level `⌜φ⌝` on the LHS of `L.Entails` when alone (`⌜φ⌝ ⊢ Q`). -/
theorem entails_unpack_pure_solo {Prop_ : Type} {L : IpmLogic Prop_}
    {φ : Prop} {Q : Prop_}
    (h : φ → L.Entails L.emp Q) :
    L.Entails (L.pure φ) Q :=
  L.pure_elim h

/-- Structural `ElimBupd` for `Term.br` in `.erased` mode. -/
instance instElimBupdWpTermBr {Prop_ : Type} (A : V4Arch Prop_) (envCtx : A.EnvCtx)
    (blkId : BlockId) (jump : BlockId → List Val → Prop_) (post tailPost : List Val → Prop_)
    (tgt : BlockId) (argVars : List VarId) (env : List Val)
    [hJump : @ElimBupd Prop_ A.logic (jump tgt (envGetList env argVars))] :
    @ElimBupd Prop_ A.logic
      (wpTerm A .erased envCtx blkId jump post tailPost (.br tgt argVars) env) :=
  @ElimBupd.mk Prop_ A.logic _ (by
    dsimp only [wpTerm]
    exact hJump.elim_bupd)

/-- Structural `ElimUninit` for `Term.br` in `.erased` mode. -/
instance instElimUninitWpTermBr {Prop_ : Type} (A : V4Arch Prop_) (envCtx : A.EnvCtx)
    (blkId : BlockId) (jump : BlockId → List Val → Prop_) (post tailPost : List Val → Prop_)
    (tgt : BlockId) (argVars : List VarId) (env : List Val)
    [hJump : @ElimUninit Prop_ A.logic (jump tgt (envGetList env argVars))] :
    @ElimUninit Prop_ A.logic
      (wpTerm A .erased envCtx blkId jump post tailPost (.br tgt argVars) env) :=
  @ElimUninit.mk Prop_ A.logic _ fun addr len R h => by
    dsimp only [wpTerm] at h ⊢
    exact hJump.elim_uninit addr len R h

/-- Structural `ElimBupd` for `Term.condBr` in `.erased` mode. -/
instance instElimBupdWpTermCondBr {Prop_ : Type} (A : V4Arch Prop_) (envCtx : A.EnvCtx)
    (blkId : BlockId) (jump : BlockId → List Val → Prop_) (post tailPost : List Val → Prop_)
    (condVar : VarId) (tb : BlockId) (tArgs : List VarId) (eb : BlockId) (eArgs : List VarId)
    (env : List Val)
    [hT : @ElimBupd Prop_ A.logic (jump tb (envGetList env tArgs))]
    [hE : @ElimBupd Prop_ A.logic (jump eb (envGetList env eArgs))] :
    @ElimBupd Prop_ A.logic
      (wpTerm A .erased envCtx blkId jump post tailPost (.condBr condVar tb tArgs eb eArgs) env) :=
  @ElimBupd.mk Prop_ A.logic _ (by
    dsimp only [wpTerm]
    rw [A.emitLeak_erased, A.logic.emp_sepConj]
    split
    · exact hT.elim_bupd
    · exact hE.elim_bupd)

/-- Structural `ElimUninit` for `Term.condBr` in `.erased` mode. -/
instance instElimUninitWpTermCondBr {Prop_ : Type} (A : V4Arch Prop_) (envCtx : A.EnvCtx)
    (blkId : BlockId) (jump : BlockId → List Val → Prop_) (post tailPost : List Val → Prop_)
    (condVar : VarId) (tb : BlockId) (tArgs : List VarId) (eb : BlockId) (eArgs : List VarId)
    (env : List Val)
    [hT : @ElimUninit Prop_ A.logic (jump tb (envGetList env tArgs))]
    [hE : @ElimUninit Prop_ A.logic (jump eb (envGetList env eArgs))] :
    @ElimUninit Prop_ A.logic
      (wpTerm A .erased envCtx blkId jump post tailPost (.condBr condVar tb tArgs eb eArgs) env) :=
  @ElimUninit.mk Prop_ A.logic _ fun addr len R h => by
    dsimp only [wpTerm] at h ⊢
    rw [A.emitLeak_erased, A.logic.emp_sepConj] at h ⊢
    cases hC : (envGet env condVar).asBool
    · simp only [hC, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact hE.elim_uninit addr len R h
    · simp only [hC, ↓reduceIte] at h ⊢
      exact hT.elim_uninit addr len R h

private theorem wpProgCallN_of_callSpec {Prop_ : Type} (A : V4Arch Prop_) (P : MidProg)
    (ext : A.EnvCtx) (cfg : A.CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (d : Nat) (sym : SymId) (cc : CallConvId) (args : List Val) (cont : List Val → Prop_)
    [hSys : HasSyscallFrame A .erased] :
    A.logic.Entails
      (A.logic.sepExistsT fun spec : V4CallSpec Prop_ =>
        A.logic.sepConj (A.logic.pure (∀ vs, A.logic.Entails (spec.pre vs)
            (wpProgCallN A .erased P ext cfg onExit d sym cc vs (spec.post vs))))
          (A.logic.sepConj (spec.pre args)
            (A.logic.sepForallT fun rets => A.logic.sepImp (spec.post args rets) (cont rets))))
      (wpProgCallN A .erased P ext cfg onExit d sym cc args cont) := by
  letI : IpmLogic Prop_ := A.logic
  refine A.logic.sepExistsT_elim fun spec => A.logic.pure_sepConj_elim_left fun hSpec => ?_
  refine A.logic.entails_trans (IpmLogic.sepConj_mono_left _ (hSpec _)) ?_
  rw [A.logic.sepConj_comm]
  refine A.logic.entails_trans
    (wpProgCallN_frame_l A .erased P ext cfg onExit (hSys.frame_l cfg onExit) d _ sym cc _ _) ?_
  refine wpProgCallN_mono_k A .erased P ext cfg onExit d (fun rets => ?_) sym cc args
  exact A.logic.entails_trans (IpmLogic.sepConj_mono_left _ (A.logic.sepForallT_elim _ rets))
    (IpmLogic.sepImp_mp _ _)

/-- Structural `ElimBupd` for depth-indexed `progArchN` calls (`Op.call`). -/
instance instElimBupdWpOpsProgCallN {Prop_ : Type} (A : V4Arch Prop_) (P : MidProg)
    (ext : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (d : Nat) (sym : SymId) (cc : CallConvId) (argVars : List VarId) (rest : List Op)
    (env : List Val) (k : List Val → Prop_) [HasSyscallFrame A .erased] :
    @ElimBupd Prop_ A.logic
      (wpOps (progArchN A .erased P ext cfg onExit d) .erased ext cfg ab onExit
        (.call sym cc argVars :: rest) env k) :=
  @ElimBupd.mk Prop_ A.logic _ <|
    wpOps_midCall <|
      A.logic.entails_trans
        (A.logic.bupd_mono (wpProgCallN_of_callSpec A P ext cfg onExit d sym cc _ _))
        (wpProgCallN_bupd_elim A .erased P ext cfg onExit d sym cc _ _)

/-- Structural `ElimUninit` for depth-indexed `progArchN` calls (`Op.call`). -/
instance instElimUninitWpOpsProgCallN {Prop_ : Type} (A : V4Arch Prop_) (P : MidProg)
    (ext : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (d : Nat) (sym : SymId) (cc : CallConvId) (argVars : List VarId) (rest : List Op)
    (env : List Val) (k : List Val → Prop_) [HasSyscallFrame A .erased] :
    @ElimUninit Prop_ A.logic
      (wpOps (progArchN A .erased P ext cfg onExit d) .erased ext cfg ab onExit
        (.call sym cc argVars :: rest) env k) :=
  @ElimUninit.mk Prop_ A.logic _ fun addr len R h =>
    wpOps_midCall <|
      wpProgCallN_materialize_uninit A .erased P ext cfg onExit d sym cc _ _ addr len R
        fun bs hbs => A.logic.entails_trans (h bs hbs) (wpProgCallN_of_callSpec A P ext cfg onExit d sym cc _ _)

/-- Structural `ElimBupd` for depth-indexed `progArchN` tail calls (`Term.tailCall`). -/
instance instElimBupdWpTermProgTailCallN {Prop_ : Type} (A : V4Arch Prop_) (P : MidProg)
    (ext : A.EnvCtx) (cfg : A.CallCfg) (blkId : BlockId)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (jump : BlockId → List Val → Prop_) (post tailPost : List Val → Prop_)
    (d : Nat) (sym : SymId) (cc : CallConvId) (argVars : List VarId) (env : List Val)
    [HasSyscallFrame A .erased] :
    @ElimBupd Prop_ A.logic
      (wpTerm (progArchN A .erased P ext cfg onExit d) .erased ext blkId jump post tailPost
        (.tailCall sym cc argVars) env) :=
  @ElimBupd.mk Prop_ A.logic _ <|
    wpTerm_midTailCall <|
      A.logic.entails_trans
        (A.logic.bupd_mono (wpProgCallN_of_callSpec A P ext cfg onExit d sym cc _ _))
        (wpProgCallN_bupd_elim A .erased P ext cfg onExit d sym cc _ _)

/-- Structural `ElimUninit` for depth-indexed `progArchN` tail calls (`Term.tailCall`). -/
instance instElimUninitWpTermProgTailCallN {Prop_ : Type} (A : V4Arch Prop_) (P : MidProg)
    (ext : A.EnvCtx) (cfg : A.CallCfg) (blkId : BlockId)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (jump : BlockId → List Val → Prop_) (post tailPost : List Val → Prop_)
    (d : Nat) (sym : SymId) (cc : CallConvId) (argVars : List VarId) (env : List Val)
    [HasSyscallFrame A .erased] :
    @ElimUninit Prop_ A.logic
      (wpTerm (progArchN A .erased P ext cfg onExit d) .erased ext blkId jump post tailPost
        (.tailCall sym cc argVars) env) :=
  @ElimUninit.mk Prop_ A.logic _ fun addr len R h =>
    wpTerm_midTailCall <|
      wpProgCallN_materialize_uninit A .erased P ext cfg onExit d sym cc _ _ addr len R
        fun bs hbs => A.logic.entails_trans (h bs hbs) (wpProgCallN_of_callSpec A P ext cfg onExit d sym cc _ _)

syntax "v5_ipm_do " tacticSeq : tactic
syntax "v5_ipm_unpack" : tactic
syntax "v5_ipm_frame" : tactic
syntax "v5_ipm_apply " term : tactic
syntax "v5_ipm_reclaim" : tactic

end

/-! ## 2. Tier-0 IPM Bridge MetaM Engine & Tactics -/

public meta section

open Lean Meta Elab Tactic
open AtomSep.IPM.Engine AtomSep.IPM.CoreOps

/-- Check whether `mvarId` is currently an `EnvsEntails Δp Δs Q` IPM goal. -/
def isIpmGoal (mvarId : MVarId) : MetaM Bool := mvarId.withContext do
  return (← parseEnvsEntailsCtx? (← instantiateMVars (← mvarId.getType))).isSome

/-- Cleanly exit `EnvsEntails Δp Δs Q` to a plain entailment (`Δs.interp ⊢ Q` when `Δp = .empty`,
    `P ∗ Δs.interp ⊢ Q` when `Δp = .leaf _ P` with `[IsPersistent P]`, otherwise
    `(□ Δp.interp ∗ Δs.interp) ⊢ Q`), preserving concrete `⊢`. -/
def v5ExitIpmClean (mvarId : MVarId) : TacticM MVarId := do
  let some (ctx, Δp, Δs, Q) ← mvarId.withContext do
    parseEnvsEntailsCtx? (← instantiateMVars (← mvarId.getType))
    | return mvarId
  let dpW ← mvarId.withContext (whnfR Δp)
  if dpW.isAppOfArity ``Env.empty 1 then
    let [g'] ← mvarId.apply (ctx.mkApp ``envsEntails_stop_empty_pers #[])
      | return mvarId
    g'.withContext do
      let sExpr ← interpEnvConcrete ctx Δs
      let qExpr := unfoldIpmProj ctx (← instantiateMVars Q)
      g'.change (ctx.mkEntails sExpr qExpr)
  else if dpW.isAppOfArity ``Env.leaf 3 then
    let leafName := dpW.getArg! 1
    let leafProp := dpW.getArg! 2
    let persInst? ← mvarId.withContext do
      let persTy := mkApp3 (mkConst ``IsPersistent) ctx.propTy ctx.inst leafProp
      if let some inst ← synthInstance? persTy then
        return some inst
      -- Also recognize concrete backend `ptsTo addr .discarded bs` directly via `ctx.isPtsTo?`.
      if let some (addr, dq, bs) := ctx.isPtsTo? leafProp then
        if (← whnfR dq).isConstOf ``AtomSep.Dfrac.discarded then
          let inst := mkApp4 (mkConst ``instIsPersistentPtsToDiscarded) ctx.propTy ctx.inst addr bs
          if ← isDefEq (← inferType inst) persTy then
            return some inst
      return none
    if let some persInst := persInst? then
      let lem ← mvarId.withContext do
        mkAppOptM ``envsEntails_stop_pers_leaf
          #[some ctx.propTy, some ctx.inst, some leafName, some leafProp, some persInst, some Δs, some Q]
      let st ← saveState
      try
        match ← mvarId.apply lem with
        | [g'] =>
          return ← g'.withContext do
            let sExpr ← interpEnvConcrete ctx Δs
            let qExpr := unfoldIpmProj ctx (← instantiateMVars Q)
            g'.change (ctx.mkEntails (ctx.mkSepConj (unfoldIpmProj ctx leafProp) sExpr) qExpr)
        | _ => restoreState st
      catch _ => restoreState st
    let [g'] ← stopCore mvarId | return mvarId
    return g'
  else
    let [g'] ← stopCore mvarId | return mvarId
    return g'

/-- Collect `(name, propExpr)` leaves from an `Env Prop_` expression so hypothesis names can be
    restored after stepping a plain-entailment `MidProg` tactic inside IPM mode. -/
private partial def collectEnvLeafNames (envExpr : Expr) : MetaM (Array (String × Expr)) := do
  let e ← whnfR envExpr
  if e.isAppOfArity ``Env.leaf 3 then
    let nm := match (← whnfR (e.getArg! 1)) with
      | .lit (.strVal s) => s
      | _ => ""
    return if nm.isEmpty then #[] else #[(nm, e.getArg! 2)]
  else if e.isAppOfArity ``Env.node 3 then
    return (← collectEnvLeafNames (e.getArg! 1)) ++ (← collectEnvLeafNames (e.getArg! 2))
  else
    return #[]

/-- Restore user-chosen hypothesis names in `mvarId : EnvsEntails Δp Δs Q` whenever an auto-named
    leaf in `Δp` or `Δs` matches a `(savedName, savedProp)` from before `v5_ipm_do`. -/
def restoreIpmLeafNames (mvarId : MVarId) (saved : Array (String × Expr)) : TacticM MVarId := do
  if saved.isEmpty then return mvarId
  let mut cur := mvarId
  let mut used : Std.HashSet String := {}
  let some (_, Δp, Δs, _) ← cur.withContext do
    parseEnvsEntailsCtx? (← instantiateMVars (← cur.getType))
    | return cur
  let curLeaves ← cur.withContext do
    return (← collectEnvLeafNames Δp) ++ (← collectEnvLeafNames Δs)
  for (curName, curProp) in curLeaves do
    -- Find an unused saved `(origName, origProp)` definitionally equal to `curProp`.
    let mut matchName? : Option String := none
    for (origName, origProp) in saved do
      if used.contains origName then continue
      if ← cur.withContext (withTransparency .reducible <| isDefEq curProp origProp) then
        matchName? := some origName
        break
    if let some origName := matchName? then
      used := used.insert origName
      if origName != curName then
        let st ← saveState
        try
          let gs ← renameHypCore cur curName origName
          if let [g'] := gs then cur := g'
          else restoreState st
        catch _ => restoreState st
  return cur

/-- Run a tactic action expecting a plain `P ⊢ Q` goal seamlessly even when the current goal is an
    `EnvsEntails Δp Δs Q` IPM goal. If started in IPM mode, re-enters IPM mode on every surviving
    entailment subgoal automatically and restores original user hypothesis names for untouched atoms. -/
def v5WithProgEntails (action : TacticM Unit) : TacticM Unit := do
  let g0 ← getMainGoal
  let otherGoals := (← getGoals).tail!
  let wasIpm ← isIpmGoal g0
  if !wasIpm then
    setGoals [g0]
    action
    restoreConcreteEntailsGoal
    setGoals ((← getGoals) ++ otherGoals)
    return
  let savedNames ← g0.withContext do
    match ← parseEnvsEntailsCtx? (← instantiateMVars (← g0.getType)) with
    | some (_, Δp, Δs, _) => return (← collectEnvLeafNames Δp) ++ (← collectEnvLeafNames Δs)
    | none => return #[]
  let gPlain ← v5ExitIpmClean g0
  setGoals [gPlain]
  action
  restoreConcreteEntailsGoal
  -- Re-enter IPM mode on every surviving entailment subgoal and restore user hypothesis names.
  let curGoals ← getGoals
  let mut newGoals : List MVarId := []
  for g in curGoals do
    let isEnt ← g.withContext do
      let ty ← instantiateMVars (← g.getType)
      return (← extractProgEntails? ty).isSome && (← parseEnvsEntailsCtx? ty).isNone
    if isEnt then
      let started ← startCore g none
      for sg in started do
        newGoals := newGoals ++ [← restoreIpmLeafNames sg savedNames]
    else
      newGoals := newGoals ++ [g]
  setGoals (newGoals ++ otherGoals)

/-- Recursively split an introduced pure `And` hypothesis and `subst` variable equalities
    (`args = [...]`, `m = 3`) so CFG cutpoint arguments become concrete before stepping. -/
private partial def splitPureHypAndSubst (mvarId : MVarId) (fv : FVarId) (fuel : Nat := 16) :
    MetaM MVarId := do
  if fuel == 0 then return mvarId
  let decl? ← mvarId.withContext (mvarId.getDecl |> fun _ => do return (← getLCtx).find? fv)
  let some decl := decl? | return mvarId
  let ty ← mvarId.withContext (whnfR decl.type)
  if ty.isAppOfArity ``And 2 then
    let st ← saveState
    try
      let sub ← mvarId.cases fv
      if let #[cs] := sub then
        let g1 := cs.mvarId
        let fv1 := cs.fields[0]!.fvarId!
        let fv2 := cs.fields[1]!.fvarId!
        let g2 ← splitPureHypAndSubst g1 fv1 (fuel - 1)
        return ← splitPureHypAndSubst g2 fv2 (fuel - 1)
      restoreState st
    catch _ => restoreState st
  -- Auto-subst variable equalities like `args = [...]` or `m = 3` (only when one side is a plain FVar
  -- of type `List Val` or `Nat` so we don't accidentally rewrite user constants like `expected`!).
  if let some (eqTy, lhs, rhs) := ty.eq? then
    let isSafeSubstTy :=
      (← mvarId.withContext (whnfR eqTy)).isConstOf ``Nat ||
      (← mvarId.withContext (whnfR eqTy)).isAppOf ``List
    if isSafeSubstTy && (lhs.isFVar || rhs.isFVar) then
      let st ← saveState
      try
        let gSub ← subst mvarId fv
        return gSub
      catch _ => restoreState st
  return mvarId

/-- Unpack top-level `∃ₛ` and `⌜φ⌝` (and `⌜φ⌝ ∗ P`, `P ∗ ⌜φ⌝`) from the LHS of a plain `P ⊢ Q`
    goal into Lean local hypotheses (splitting `And` and `subst`ing `args = [...]` / `m = k`),
    returning `(didProgress, newGoal)`. -/
partial def unpackProgPreMVar (mvarId : MVarId) (fuel : Nat := 32) : MetaM (Bool × MVarId) := do
  if fuel == 0 then return (false, mvarId)
  let res? : Option MVarId ← mvarId.withContext do
    let target ← instantiateMVars (← mvarId.getType)
    let some (ops, lhs, rhs) ← extractProgEntails? target | return none
    let lhsC := lhs.consumeMData
    -- Helper to match `pure φ`
    let matchPure (e : Expr) : Option Expr :=
      let eC := e.consumeMData
      if eC.isAppOfArity ``IpmLogic.pure 3 then some (eC.getArg! 2)
      else match ops.pureFn? with
        | some fn => if eC.getAppFn == fn && eC.getAppNumArgs == 1 then some (eC.getArg! 0) else none
        | none => none
    -- Helper to match `sepExistsT Φ` (either `IpmLogic.sepExistsT` or registered backend `sepExists`)
    let ipmOps? ← findIpmOpsForProp? ops.propTy
    let ipmCtx : IpmCtx := { propTy := ops.propTy, inst := ops.logic, ops := ipmOps? }
    let matchExists (e : Expr) : Option (Expr × Expr) :=
      match ipmCtx.isSepExists? e.consumeMData with
      | some (_, α, Φ) => some (α, Φ)
      | none => none
    -- Helper to match `sepConj a b`
    let matchConj (e : Expr) : Option (Expr × Expr) :=
      let eC := e.consumeMData
      if eC.isAppOfArity ``IpmLogic.sepConj 4 then some (eC.getArg! 2, eC.getArg! 3)
      else match ops.sepConjFn? with
        | some fn => if eC.getAppFn == fn && eC.getAppNumArgs == 2 then some (eC.getArg! 0, eC.getArg! 1) else none
        | none => none
    -- Case 1: Solo `⌜φ⌝ ⊢ Q`
    if let some phi := matchPure lhsC then
      let empE := ops.empFn?.getD (mkApp2 (mkConst ``IpmLogic.emp) ops.propTy ops.logic)
      let contTy ← mkArrow phi (mkEntailsExpr ops empE rhs)
      let mv ← mkFreshExprSyntheticOpaqueMVar contTy
      let pf ← mkAppOptM ``entails_unpack_pure_solo
        #[some ops.propTy, some ops.logic, some phi, some rhs, some mv]
      if ← isDefEq (← inferType pf) target then
        mvarId.assign pf
        let (fv, g1) ← mv.mvarId!.intro1P
        return some (← splitPureHypAndSubst g1 fv)
    -- Case 2: Solo `∃ₛ x, Φ x ⊢ Q`
    if let some (α, φLam) := matchExists lhsC then
      let contTy ← withLocalDeclD `x α fun x => do
        mkForallFVars #[x] (mkEntailsExpr ops ((mkApp φLam x).headBeta) rhs)
      let mv ← mkFreshExprSyntheticOpaqueMVar contTy
      let pf ← mkAppOptM ``IpmLogic.sepExistsT_elim
        #[some ops.propTy, some ops.logic, some α, some φLam, some rhs, some mv]
      if ← isDefEq (← inferType pf) target then
        mvarId.assign pf
        let (_, g1) ← mv.mvarId!.intro1P
        return some g1
    -- Case 3: `a ∗ b ⊢ Q`
    if let some (a, b) := matchConj lhsC then
      -- 3a. `⌜φ⌝ ∗ b ⊢ Q`
      if let some phi := matchPure a then
        let contTy ← mkArrow phi (mkEntailsExpr ops b rhs)
        let mv ← mkFreshExprSyntheticOpaqueMVar contTy
        let pf ← mkAppOptM ``IpmLogic.pure_sepConj_elim_left
          #[some ops.propTy, some ops.logic, some phi, some b, some rhs, some mv]
        if ← isDefEq (← inferType pf) target then
          mvarId.assign pf
          let (fv, g1) ← mv.mvarId!.intro1P
          return some (← splitPureHypAndSubst g1 fv)
      -- 3b. `a ∗ ⌜φ⌝ ⊢ Q`
      if let some phi := matchPure b then
        let contTy ← mkArrow phi (mkEntailsExpr ops a rhs)
        let mv ← mkFreshExprSyntheticOpaqueMVar contTy
        let pf ← mkAppOptM ``entails_unpack_pure_right
          #[some ops.propTy, some ops.logic, some a, some phi, some rhs, some mv]
        if ← isDefEq (← inferType pf) target then
          mvarId.assign pf
          let (fv, g1) ← mv.mvarId!.intro1P
          return some (← splitPureHypAndSubst g1 fv)
      -- 3c. `(∃ₛ x, Φ x) ∗ b ⊢ Q`
      if let some (α, φLam) := matchExists a then
        let contTy ← withLocalDeclD `x α fun x => do
          mkForallFVars #[x] (mkEntailsExpr ops (mkSepConjExpr ops ((mkApp φLam x).headBeta) b) rhs)
        let mv ← mkFreshExprSyntheticOpaqueMVar contTy
        let pf ← mkAppOptM ``entails_unpack_exists_left
          #[some ops.propTy, some α, some ops.logic, some φLam, some b, some rhs, some mv]
        if ← isDefEq (← inferType pf) target then
          mvarId.assign pf
          let (_, g1) ← mv.mvarId!.intro1P
          return some g1
      -- 3d. `a ∗ (∃ₛ x, Φ x) ⊢ Q`
      if let some (α, φLam) := matchExists b then
        let contTy ← withLocalDeclD `x α fun x => do
          mkForallFVars #[x] (mkEntailsExpr ops (mkSepConjExpr ops a ((mkApp φLam x).headBeta)) rhs)
        let mv ← mkFreshExprSyntheticOpaqueMVar contTy
        let pf ← mkAppOptM ``entails_unpack_exists_right
          #[some ops.propTy, some α, some ops.logic, some a, some φLam, some rhs, some mv]
        if ← isDefEq (← inferType pf) target then
          mvarId.assign pf
          let (_, g1) ← mv.mvarId!.intro1P
          return some g1
    return none
  match res? with
  | none => return (false, mvarId)
  | some gNext =>
    let (_, gFinal) ← unpackProgPreMVar gNext (fuel - 1)
    return (true, gFinal)

/-- Frame the current `P ⊢ Q` or `EnvsEntails Δp Δs Q` goal using `ProofLib.IPM` (`ipm goal split`
    + `ipm frame!`) and close any remaining pure `Prop` side goals via `Sym.Grind`. Automatically
    reduces `let`-bound CFG table heads (`T <lit> ...`) on the goal RHS before splitting/framing. -/
def runV5IpmFrame : TacticM Unit := do
  let g0 ← getMainGoal
  let wasIpm ← isIpmGoal g0
  -- Reduce `let`-bound CFG table head (`T b args m`) on the RHS of `P ⊢ T b args m` if present.
  let g0' ←
    if wasIpm then pure g0
    else g0.withContext do
      let target ← instantiateMVars (← g0.getType)
      if let some (ops, lhs, rhs) ← extractProgEntails? target then
        let rhs' ← reduceV5TableHead rhs
        if rhs' != rhs then
          let newTy := mkEntailsExpr ops lhs rhs'
          if ← isDefEq newTy target then
            return ← g0.change newTy
      return g0
  let mut work : List MVarId ←
    if wasIpm then pure [g0'] else startCore g0' none
  let mut remaining : List MVarId := []
  -- Split leading `⌜φ⌝ ∗ Q` / `Q ∗ ⌜φ⌝` / `□ P ∗ Q` and frame!
  let mut fuel := 16
  while !work.isEmpty && fuel > 0 do
    fuel := fuel - 1
    let g :: rest := work | break
    work := rest
    if ← g.isAssigned then continue
    let isIpm ← isIpmGoal g
    if !isIpm then
      -- Pure `Prop` subgoal: try closing with `Sym.Grind`.
      let closed ← g.withContext do
        withV5Grind do
          let gg ← v5GrindSync none g
          v5GrindClosePure? gg
      if !closed then
        remaining := remaining ++ [g]
      continue
    -- Try `splitAutoCore` first if goal is `⌜φ⌝ ∗ Q` / `Q ∗ ⌜φ⌝` / `□ P ∗ Q` / `Q1 ∧ₛ Q2`.
    let stSplit ← saveState
    let splitRes? : Option (List MVarId) ←
      try
        let gs ← splitAutoCore g
        pure (some gs)
      catch _ =>
        restoreState stSplit
        pure none
    if let some gs := splitRes? then
      work := gs ++ work
      continue
    -- Try `pureIntroCore` if goal is `⌜φ⌝` or `emp`.
    let stPure ← saveState
    let pureRes? : Option (List MVarId) ←
      try
        let gs ← pureIntroCore g
        pure (some gs)
      catch _ =>
        restoreState stPure
        pure none
    if let some gs := pureRes? then
      work := gs ++ work
      continue
    -- Run aggressive deterministic framing `iFrameCore g none true`.
    let gs ← iFrameCore g none true
    for sub in gs do
      if ← sub.isAssigned then continue
      let subIsIpm ← isIpmGoal sub
      if !subIsIpm then
        let closed ← sub.withContext do
          withV5Grind do
            let gg ← v5GrindSync none sub
            v5GrindClosePure? gg
        if !closed then
          remaining := remaining ++ [sub]
      else
        let subOut ← if wasIpm then pure sub else v5ExitIpmClean sub
        remaining := remaining ++ [subOut]
  let remWork ← work.mapM fun g => do
    if !wasIpm && (← isIpmGoal g) then v5ExitIpmClean g else pure g
  let outGoals ← (remaining ++ remWork).mapM fun g => do
    if !wasIpm then
      g.withContext do
        let target ← instantiateMVars (← g.getType)
        if let some (ops, lhs, rhs) ← extractProgEntails? target then
          if ops.entailsFn?.isSome then
            let concrete := mkEntailsExpr ops lhs rhs
            if concrete != target then
              return ← try g.change concrete catch _ => pure g
        return g
    else
      pure g
  replaceMainGoal outGoals

elab_rules : tactic
  | `(tactic| v5_ipm_do $tac:tacticSeq) =>
      v5WithProgEntails (evalTactic tac)
  | `(tactic| v5_ipm_unpack) => do
      let g0 ← getMainGoal
      if ← isIpmGoal g0 then
        let gPlain ← v5ExitIpmClean g0
        let (_, gUnpacked) ← unpackProgPreMVar gPlain
        replaceMainGoal (← startCore gUnpacked none)
      else
        let (_, gUnpacked) ← unpackProgPreMVar g0
        replaceMainGoal [gUnpacked]
        restoreConcreteEntailsGoal
  | `(tactic| v5_ipm_frame) => runV5IpmFrame
  | `(tactic| v5_ipm_apply $lem:term) => do
      let g0 ← getMainGoal
      let wasIpm ← isIpmGoal g0
      let initGoals ← if wasIpm then pure [g0] else startCore g0 none
      let mut out : List MVarId := []
      for g in initGoals do
        let applied ← applyLemmaCore g lem
        for sub in applied do
          if ← sub.isAssigned then continue
          if !(← isIpmGoal sub) then
            let closed ← sub.withContext do
              withV5Grind do
                let gg ← v5GrindSync none sub
                v5GrindClosePure? gg
            if !closed then out := out ++ [sub]
          else
            -- Try framing any remaining spatial goal cleanly.
            let framed ← iFrameCore sub none true
            for fsub in framed do
              if ← fsub.isAssigned then continue
              if !(← isIpmGoal fsub) then
                let closed ← fsub.withContext do
                  withV5Grind do
                    let gg ← v5GrindSync none fsub
                    v5GrindClosePure? gg
                if !closed then out := out ++ [fsub]
              else
                let fsubOut ← if wasIpm then pure fsub else v5ExitIpmClean fsub
                out := out ++ [fsubOut]
      replaceMainGoal out
      if !wasIpm then restoreConcreteEntailsGoal
  | `(tactic| v5_ipm_reclaim) => do
      v5WithProgEntails do
        let st ← saveState
        try runProgReclaim catch _ => restoreState st
      if !(← getGoals).isEmpty then
        let g ← getMainGoal
        if ← isIpmGoal g then
          let stM ← saveState
          try replaceMainGoal (← modIntroCore g) catch _ => restoreState stM
        runV5IpmFrame

end

end ProofLib.Core.V5
