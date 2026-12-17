/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public import ProofLib.Core.V4.Shallow.Origins
public import ProofLib.Core.V4.Shallow.CallSite
public import ProofLib.Core.V4.Shallow.ShallowState
public import ProofLib.Core.V4.Shallow.FlatFallback
public import ProofLib.Core.V4.Shallow.CtCallSite
public import ProofLib.Core.V4.Shallow.OriginsBudget

/-!
# ProofLib V4 Single-Pass Framing & Origin Rewrite Tactics (`ProofLib.V4.Tactics`)

- **Layer / Role**: ISA-agnostic shallow framing and origin normalization tactics
  (`prooflib-core`, `Role::Proof`, zero target-ISA imports).
- **Primary tactics**:
  - `v4_frame` / `v4_frame [h₁, ...]` / `v4_frame at h`: single-pass, `O(1)`-dispatch
    framing tactic supporting shallow state goals (`Eq`, `And`, `Writable`, `Resolves`,
    `MemState.WellSized`, `PublicLayout`, `InstOk`, `FdTable`) and polymorphic separation-logic
    entailment goals (`L.Entails P Q` for any `[L : AtomSep.IPM.IpmLogic Prop_]`).
  - `v4_origin_rw` / `v4_origin_rw [t₁, ...]` / `v4_origin_rw at h` / `v4_origin_rw at *`:
    scoped single-pass origin/slice/slab/fd normalizer that never unfolds `interp`, `wpOp`,
    `wpOps`, `wpTerm`, `wpBlockFuel`, `wpFn`, `V4Fn`, or nested continuations.
-/

namespace ProofLib.V4.Tactics

public section

open AtomSep.IPM ProofLib.V4 ProofLib.V4.Shallow

/-! ## Polymorphic Separation-Logic Framing Helpers -/

theorem entails_sepConj_frame_left {Prop_ : Type} [L : IpmLogic Prop_]
    (F : Prop_) {P Q : Prop_} (h : L.Entails P Q) :
    L.Entails (L.sepConj F P) (L.sepConj F Q) := L.sepConj_mono_right F h

theorem entails_sepConj_frame_right {Prop_ : Type} [L : IpmLogic Prop_]
    {P Q : Prop_} (F : Prop_) (h : L.Entails P Q) :
    L.Entails (L.sepConj P F) (L.sepConj Q F) := L.sepConj_mono_left F h

theorem entails_sepConj_cancel_left {Prop_ : Type} [L : IpmLogic Prop_]
    (F : Prop_) {P Q : Prop_} (h : L.Entails P Q) :
    L.Entails (L.sepConj F P) (L.sepConj F Q) := L.sepConj_mono_right F h

theorem entails_sepConj_cancel_right {Prop_ : Type} [L : IpmLogic Prop_]
    {P Q : Prop_} (F : Prop_) (h : L.Entails P Q) :
    L.Entails (L.sepConj P F) (L.sepConj Q F) := L.sepConj_mono_left F h

theorem entails_sepConj_comm_cancel {Prop_ : Type} [L : IpmLogic Prop_]
    {P Q : Prop_} (F : Prop_) (h : L.Entails P Q) :
    L.Entails (L.sepConj P F) (L.sepConj F Q) := by
  rw [L.sepConj_comm P F]; exact L.sepConj_mono_right F h

theorem entails_sepConj_comm_cancel_left {Prop_ : Type} [L : IpmLogic Prop_]
    (F : Prop_) {P Q : Prop_} (h : L.Entails P Q) :
    L.Entails (L.sepConj F P) (L.sepConj Q F) := by
  rw [L.sepConj_comm F P]; exact L.sepConj_mono_left F h

theorem entails_interpWorld_frame_mem {S Prop_ : Type} [L : IpmLogic Prop_]
    {spec : ShallowState S Prop_} {w w' : WorldState S} (hu : w.user = w'.user)
    (h : L.Entails (interp (L := L) w.mem) (interp (L := L) w'.mem)) :
    L.Entails (interpWorld (L := L) spec w) (interpWorld (L := L) spec w') := by
  simp only [interpWorld, hu]; exact L.sepConj_mono_left (spec.interpState w'.user) h

theorem entails_interpWorld_frame_user {S Prop_ : Type} [L : IpmLogic Prop_]
    {spec : ShallowState S Prop_} {w w' : WorldState S} (hm : w.mem = w'.mem)
    (h : L.Entails (spec.interpState w.user) (spec.interpState w'.user)) :
    L.Entails (interpWorld (L := L) spec w) (interpWorld (L := L) spec w') := by
  simp only [interpWorld, hm]; exact L.sepConj_mono_right (interp (L := L) w'.mem) h

theorem sepConj_pull_here {Prop_ : Type} [L : IpmLogic Prop_] (A : Prop_) :
    A = L.sepConj A L.emp := (L.sepConj_emp A).symm

theorem sepConj_pull_left_atom {Prop_ : Type} [L : IpmLogic Prop_] (A B : Prop_) :
    L.sepConj A B = L.sepConj A B := rfl

theorem sepConj_pull_right_atom {Prop_ : Type} [L : IpmLogic Prop_] (A B : Prop_) :
    L.sepConj A B = L.sepConj B A := L.sepConj_comm A B

theorem sepConj_pull_left_eq {Prop_ : Type} [L : IpmLogic Prop_] {A T R : Prop_} (B : Prop_)
    (h : A = L.sepConj T R) : L.sepConj A B = L.sepConj T (L.sepConj R B) := by
  rw [h, L.sepConj_assoc]

theorem sepConj_pull_right_eq {Prop_ : Type} [L : IpmLogic Prop_] (A : Prop_) {B T R : Prop_}
    (h : B = L.sepConj T R) : L.sepConj A B = L.sepConj T (L.sepConj A R) := by
  rw [h, L.sepConj_left_comm]

theorem entails_sepConj_cancel_pulled {Prop_ : Type} [L : IpmLogic Prop_]
    {P P' Q Q' T : Prop_} (hL : P = L.sepConj T P') (hR : Q = L.sepConj T Q')
    (hRest : L.Entails P' Q') : L.Entails P Q := by
  rw [hL, hR]; exact L.sepConj_mono_right T hRest

theorem entails_emp_left_lhs {Prop_ : Type} [L : IpmLogic Prop_] {P Q : Prop_}
    (h : L.Entails P Q) : L.Entails (L.sepConj L.emp P) Q := by rw [L.emp_sepConj]; exact h

theorem entails_emp_right_lhs {Prop_ : Type} [L : IpmLogic Prop_] {P Q : Prop_}
    (h : L.Entails P Q) : L.Entails (L.sepConj P L.emp) Q := by rw [L.sepConj_emp]; exact h

theorem entails_emp_left_rhs {Prop_ : Type} [L : IpmLogic Prop_] {P Q : Prop_}
    (h : L.Entails P Q) : L.Entails P (L.sepConj L.emp Q) := by rw [L.emp_sepConj]; exact h

theorem entails_emp_right_rhs {Prop_ : Type} [L : IpmLogic Prop_] {P Q : Prop_}
    (h : L.Entails P Q) : L.Entails P (L.sepConj Q L.emp) := by rw [L.sepConj_emp]; exact h

/-! ## Shallow State Structural Framing Helpers -/

theorem readOrigin_writeSlice_ne (st : MemState) {s : Slice} {oid : OriginId} (newBs : Bytes)
    (hne : oid ≠ s.origin) : (st.writeSlice s newBs).readOrigin oid = st.readOrigin oid :=
  readOrigin_writeOrigin_ne st _ hne

theorem readOrigin_storeVal_ne (st : MemState) (w : MemW) {s : Slice} {oid : OriginId} (v : Val)
    (hne : oid ≠ s.origin) : (st.storeVal w s v).readOrigin oid = st.readOrigin oid :=
  readOrigin_writeOrigin_ne st _ hne

theorem readSlice_storeVal_ne (st : MemState) (w : MemW) {s₁ s₂ : Slice} (v : Val)
    (hne : s₂.origin ≠ s₁.origin) : (st.storeVal w s₁ v).readSlice s₂ = st.readSlice s₂ :=
  readSlice_writeSlice_ne st _ hne

theorem readSlice_free_eq (st : MemState) (freeId : OriginId) (s : Slice) :
    (st.free freeId).readSlice s = st.readSlice s := rfl

theorem readSlice_alloc_lt (st : MemState) (o : Origin) (bs : Bytes) {s : Slice}
    (hlt : s.origin < st.origins.length) : (st.alloc o bs).1.readSlice s = st.readSlice s := by
  have h := readOrigin_alloc_lt st o bs hlt
  simp only [MemState.readSlice, MemState.readOrigin] at h ⊢; rw [h]

theorem readSlice_applyWrites_immut (st : MemState) {s : Slice}
    (ps : List Bool) (σ : List Slice) (outs : List Bytes)
    (himmut : ∀ (k : Nat) (t : Slice), σ[k]? = some t → t.origin = s.origin → ps[k]? = some false) :
    (st.applyWrites ps σ outs).readSlice s = st.readSlice s := by
  have h := readOrigin_applyWrites_immut st s.origin ps σ outs himmut
  simp only [MemState.readSlice, MemState.readOrigin] at h ⊢; rw [h]

theorem readSlice_applyConsumed_eq (st : MemState) (σ : List Slice) (consumed : List Nat) (s : Slice) :
    (st.applyConsumed σ consumed).readSlice s = st.readSlice s := by
  have h := readOrigin_applyConsumed_eq st s.origin σ consumed
  simp only [MemState.readSlice, MemState.readOrigin] at h ⊢; rw [h]

theorem readSlice_applyFresh_lt (st : MemState) (fresh : List (Origin × Bytes)) {s : Slice}
    (hlt : s.origin < st.origins.length) : (st.applyFresh fresh).readSlice s = st.readSlice s := by
  have h := readOrigin_applyFresh_lt st fresh hlt
  simp only [MemState.readSlice, MemState.readOrigin] at h ⊢; rw [h]

theorem origins_writeOrigin_eq (st : MemState) (oid : OriginId) (newBs : Bytes) :
    (st.writeOrigin oid newBs).origins = st.origins := rfl

theorem origins_writeSlice_eq (st : MemState) (s : Slice) (newBs : Bytes) :
    (st.writeSlice s newBs).origins = st.origins := rfl

theorem origins_storeVal_eq (st : MemState) (w : MemW) (s : Slice) (v : Val) :
    (st.storeVal w s v).origins = st.origins := rfl

theorem applyWrites_origins_getElem? (st : MemState) (ps : List Bool) (σ : List Slice)
    (outs : List Bytes) (oid : OriginId) :
    (st.applyWrites ps σ outs).origins[oid]? = st.origins[oid]? := by rw [applyWrites_origins]

theorem writable_writeOrigin {st : MemState} {oid : OriginId} {newBs : Bytes} {s : Slice}
    (hw : Writable st.origins s) : Writable (st.writeOrigin oid newBs).origins s := hw

theorem writable_writeSlice {st : MemState} {s₁ : Slice} {newBs : Bytes} {s : Slice}
    (hw : Writable st.origins s) : Writable (st.writeSlice s₁ newBs).origins s := hw

theorem writable_storeVal {st : MemState} {w : MemW} {s₁ : Slice} {v : Val} {s : Slice}
    (hw : Writable st.origins s) : Writable (st.storeVal w s₁ v).origins s := hw

theorem writable_applyWrites {st : MemState} {ps : List Bool} {σ : List Slice} {outs : List Bytes}
    {s : Slice} (hw : Writable st.origins s) : Writable (st.applyWrites ps σ outs).origins s := by
  rw [applyWrites_origins]; exact hw

theorem writable_alloc_lt {st : MemState} {o : Origin} {bs : Bytes} {s : Slice}
    (hw : Writable st.origins s) : Writable (st.alloc o bs).1.origins s := by
  rcases hw with ⟨o', ho', hmut, hnw, hbound⟩
  match Nat.lt_or_ge s.origin st.origins.length with
  | .inl hlt =>
    refine ⟨o', ?_, hmut, hnw, hbound⟩
    simp only [MemState.alloc, List.getElem?_append_left hlt]; exact ho'
  | .inr hge => rw [List.getElem?_eq_none hge] at ho'; cases ho'

theorem writable_free_ne {st : MemState} {freeId : OriginId} {s : Slice}
    (hw : Writable st.origins s) (hne : s.origin ≠ freeId) :
    Writable (st.free freeId).origins s := by
  rcases hw with ⟨o', ho', hmut, hnw, hbound⟩
  refine ⟨o', ?_, hmut, hnw, hbound⟩
  simp only [MemState.free, List.getElem?_set_ne (Ne.symm hne)]; exact ho'

theorem resolves_writeOrigin {st : MemState} {oid : OriginId} {newBs : Bytes}
    {addr : BitVec 64} {n : Nat} {s : Slice} (hres : Resolves st.origins addr n s) :
    Resolves (st.writeOrigin oid newBs).origins addr n s := hres

theorem resolves_writeSlice {st : MemState} {s₁ : Slice} {newBs : Bytes}
    {addr : BitVec 64} {n : Nat} {s : Slice} (hres : Resolves st.origins addr n s) :
    Resolves (st.writeSlice s₁ newBs).origins addr n s := hres

theorem resolves_storeVal {st : MemState} {w : MemW} {s₁ : Slice} {v : Val}
    {addr : BitVec 64} {n : Nat} {s : Slice} (hres : Resolves st.origins addr n s) :
    Resolves (st.storeVal w s₁ v).origins addr n s := hres

theorem resolves_applyWrites {st : MemState} {ps : List Bool} {σ : List Slice} {outs : List Bytes}
    {addr : BitVec 64} {n : Nat} {s : Slice} (hres : Resolves st.origins addr n s) :
    Resolves (st.applyWrites ps σ outs).origins addr n s := by rw [applyWrites_origins]; exact hres

theorem publicLayout_of_origins_eq_left {os₁ os₁' os₂ : Origins}
    (heq : os₁ = os₁') (h : PublicLayout os₁' os₂) : PublicLayout os₁ os₂ := heq ▸ h

theorem publicLayout_of_origins_eq_right {os₁ os₂ os₂' : Origins}
    (heq : os₂ = os₂') (h : PublicLayout os₁ os₂') : PublicLayout os₁ os₂ := heq ▸ h

/-! ## Tactic Syntax -/

/-- Single-pass framing tactic for shallow `MemState`/`FdTable`/`PublicLayout` goals
and polymorphic separation-logic `L.Entails P Q` goals. -/
syntax (name := v4FrameStx) "v4_frame" (" [" term,* "]")? (" at " ident)? : tactic

/-- Scoped single-pass origin, slice, flat-slab, and file-descriptor normalizer.
Never unfolds `interp`, `wpOp`, `wpOps`, `wpTerm`, `wpBlockFuel`, `wpFn`, or `V4Fn`. -/
syntax (name := v4OriginRwStx)
  "v4_origin_rw" (" [" Lean.Parser.Tactic.simpLemma,* "]")? (Lean.Parser.Tactic.location)? : tactic

end

/-! ## Tactic Implementations -/

public meta section

open Lean Meta Elab Tactic

/-- Curated shallow normalization lemmas for `v4_origin_rw` (never unfolds `interp`/`wp*`). -/
private def originRwConsts : Array Name := #[
  ``ProofLib.V4.Shallow.readOrigin_writeOrigin_eq, ``ProofLib.V4.Shallow.readOrigin_writeOrigin_ne,
  ``ProofLib.V4.Tactics.readOrigin_writeSlice_ne, ``ProofLib.V4.Tactics.readOrigin_storeVal_ne,
  ``ProofLib.V4.Shallow.readSlice_writeOrigin_ne, ``ProofLib.V4.Shallow.readSlice_writeSlice_ne,
  ``ProofLib.V4.Shallow.readSlice_writeSlice_eq, ``ProofLib.V4.Tactics.readSlice_storeVal_ne,
  ``ProofLib.V4.Tactics.readSlice_free_eq, ``ProofLib.V4.Tactics.readSlice_alloc_lt,
  ``ProofLib.V4.Shallow.readOrigin_alloc_eq, ``ProofLib.V4.Shallow.readOrigin_alloc_lt,
  ``ProofLib.V4.Shallow.readOrigin_free_eq, ``ProofLib.V4.Shallow.readOrigin_applyConsumed_eq,
  ``ProofLib.V4.Shallow.readOrigin_applyFresh_lt, ``ProofLib.V4.Shallow.readOrigin_applyFresh_eq,
  ``ProofLib.V4.Shallow.readOrigin_applyWrites_immut, ``ProofLib.V4.Shallow.readOrigin_applyWrites_untouched,
  ``ProofLib.V4.Shallow.readOrigin_applyCall_immut, ``ProofLib.V4.Shallow.readOrigin_applyCall_untouched,
  ``ProofLib.V4.Shallow.readSlice_applyCall_immut, ``ProofLib.V4.Tactics.readSlice_applyWrites_immut,
  ``ProofLib.V4.Tactics.readSlice_applyConsumed_eq, ``ProofLib.V4.Tactics.readSlice_applyFresh_lt,
  ``ProofLib.V4.Shallow.readOrigin_writeSlice_full, ``ProofLib.V4.Shallow.readOrigin_applyWrites_mut_full_1,
  ``ProofLib.V4.Shallow.readOrigin_applyCall_mut_full_1,
  ``ProofLib.V4.Shallow.readOrigin_applyCall_mut_full_ro_mut,
  ``ProofLib.V4.Shallow.readOrigin_applyCall_mut_full_mut_ro,
  ``ProofLib.V4.Shallow.readOrigin_applyCall_mut_full_ro_mut_mut_1,
  ``ProofLib.V4.Shallow.readOrigin_applyCall_mut_full_ro_mut_mut_2,
  ``ProofLib.V4.Shallow.applyWrites_origins, ``ProofLib.V4.Shallow.applyCall_consumed_nil_fresh_nil_origins,
  ``ProofLib.V4.Shallow.applyCall_origins_length, ``ProofLib.V4.Shallow.applyConsumed_origins_length,
  ``ProofLib.V4.Shallow.applyFresh_origins_length, ``ProofLib.V4.Tactics.origins_writeOrigin_eq,
  ``ProofLib.V4.Tactics.origins_writeSlice_eq, ``ProofLib.V4.Tactics.origins_storeVal_eq,
  ``ProofLib.V4.Shallow.spliceBytes_full, ``ProofLib.V4.Shallow.MemState.loadVal,
  ``ProofLib.V4.Shallow.MemState.storeVal, ``ProofLib.V4.Shallow.FlatSlab.ofBytes_toBytes,
  ``ProofLib.V4.Shallow.FlatSlab.toBytes_writeRange, ``ProofLib.V4.Shallow.FlatSlab.toBytes_length,
  ``ProofLib.V4.Shallow.setFd_eq, ``ProofLib.V4.Shallow.setFd_ne,
  ``ProofLib.V4.Shallow.openFd_eq, ``ProofLib.V4.Shallow.openFd_ne,
  ``ProofLib.V4.Shallow.closeFd_eq, ``ProofLib.V4.Shallow.closeFd_ne,
  ``ProofLib.V4.Shallow.readFd_ne, ``ProofLib.V4.Shallow.writeFd_ne,
  ``ProofLib.V4.Shallow.seekFd_eq, ``ProofLib.V4.Shallow.seekFd_ne,
  ``ProofLib.V4.Shallow.writeFd_append_eq,
  ``ProofLib.V4.Shallow.MemState.liveBytes_writeOrigin,
  ``ProofLib.V4.Shallow.MemState.liveBytes_writeSlice,
  ``ProofLib.V4.Shallow.MemState.liveBytes_storeVal,
  ``ProofLib.V4.Shallow.MemState.liveBytes_applyWrites,
  ``ProofLib.V4.Shallow.MemState.liveBytes_alloc,
  ``ProofLib.V4.Shallow.MemState.liveBytes_alloc_free_cancel,
  ``ProofLib.V4.Shallow.MemState.liveCount_writeOrigin,
  ``ProofLib.V4.Shallow.MemState.liveCount_writeSlice,
  ``ProofLib.V4.Shallow.MemState.liveCount_storeVal,
  ``ProofLib.V4.Shallow.MemState.liveCount_applyWrites,
  ``ProofLib.V4.Shallow.MemState.liveCount_alloc,
  ``ProofLib.V4.Shallow.MemState.liveCount_alloc_free_cancel
]

private def lengthNormConsts : Array Name := #[
  ``ProofLib.V4.Shallow.applyCall_origins_length, ``ProofLib.V4.Shallow.applyWrites_origins,
  ``ProofLib.V4.Shallow.applyConsumed_origins_length, ``ProofLib.V4.Shallow.applyFresh_origins_length,
  ``ProofLib.V4.Tactics.origins_writeOrigin_eq, ``ProofLib.V4.Tactics.origins_writeSlice_eq,
  ``ProofLib.V4.Tactics.origins_storeVal_eq, ``ProofLib.V4.Shallow.MemState.alloc,
  ``ProofLib.V4.Shallow.MemState.free, ``List.length_append, ``List.length_cons,
  ``List.length_nil, ``List.length_set
]

private def listMemConsts : Array Name := #[
  ``List.mem_cons, ``List.mem_nil_iff, ``or_false, ``false_or,
  ``List.getElem?_cons_zero, ``List.getElem?_cons_succ, ``List.getElem?_nil,
  ``Option.some.injEq, ``List.map_nil, ``List.map_cons,
  ``ProofLib.V4.Shallow.Slice.fullOrigin, ``ProofLib.V4.Shallow.Slice.origin,
  ``ProofLib.V4.Shallow.Slice.off, ``ProofLib.V4.Shallow.Slice.len
]

/-- Expand only `let`-bound `fvar`s at the head of `e` (and `Prod.fst` of a `let`-bound pair). -/
private partial def unfoldHeadLet (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  if e.isFVar then
    if let some val := (← e.fvarId!.getDecl).value? then unfoldHeadLet val else return e
  else if e.isAppOfArity ``Prod.fst 3 then
    let inner ← unfoldHeadLet e.appArg!
    if inner.isAppOfArity ``Prod.mk 4 then unfoldHeadLet inner.appFn!.appArg!
    else return e.appFn!.app inner
  else return e

/-- Collect non-`let` `WorldState` and `MemState` `FVarId`s transitively referenced by `target`. -/
private def collectReferencedStateFVars (target : Expr) :
    MetaM (Array FVarId × Array FVarId) := do
  let lctx ← getLCtx
  let mut visited : Std.HashSet FVarId := {}
  let mut queue : Array FVarId := (collectFVars {} (← instantiateMVars target)).fvarIds
  let mut idx := 0
  let mut memFVars : Array FVarId := #[]
  let mut worldFVars : Array FVarId := #[]
  while idx < queue.size do
    let fv := queue[idx]!; idx := idx + 1
    if visited.contains fv then continue
    visited := visited.insert fv
    let some ldecl := lctx.find? fv | continue
    if let some val := ldecl.value? then
      for sfv in (collectFVars {} (← instantiateMVars val)).fvarIds do
        if !visited.contains sfv then queue := queue.push sfv
    else if !ldecl.isImplementationDetail then
      let ty := (← instantiateMVars ldecl.type).getAppFn
      if ty.isConstOf ``ProofLib.V4.Shallow.MemState then memFVars := memFVars.push fv
      else if ty.isConstOf ``ProofLib.V4.Shallow.WorldState then worldFVars := worldFVars.push fv
  return (worldFVars, memFVars)

private def tryRefl (mvarId : MVarId) : MetaM Bool := do
  let s ← saveState; try mvarId.refl; return true catch _ => restoreState s; return false

private def tryAssumption (mvarId : MVarId) : MetaM Bool := do
  let s ← saveState; try mvarId.assumption; return true catch _ => restoreState s; return false

private def tryContradiction (mvarId : MVarId) : MetaM Bool := do
  let s ← saveState
  try
    if ← mvarId.contradictionCore { genDiseq := false, useDecide := false } then return true
    restoreState s; return false
  catch _ => restoreState s; return false

private def tryOmega (mvarId : MVarId) : MetaM Bool := do
  let s ← saveState
  try
    mvarId.withContext do
      let mut facts : List Expr := []
      for ldecl in (← getLCtx) do
        if !ldecl.isImplementationDetail then facts := ldecl.toExpr :: facts
      Lean.Elab.Tactic.Omega.omega facts mvarId
    return true
  catch _ => restoreState s; return false

private def tryDecide (mvarId : MVarId) : MetaM Bool := do
  let s ← saveState
  try
    mvarId.withContext do
      let ty ← instantiateMVars (← mvarId.getType)
      if ty.hasFVar || ty.hasMVar then throwError "non-ground"
      if !(← isDefEq (← mkDecide ty) (mkConst ``true)) then throwError "decided false"
      mvarId.assign (← mkDecideProof ty)
    return true
  catch _ => restoreState s; return false

private def addConstOrUnfold (thms : SimpTheorems) (c : Name) : MetaM SimpTheorems := do
  if ← isProp (← getConstInfo c).type then thms.addConst c
  else return thms.addDeclToUnfoldCore c

private def mkSmallSimpCtx (consts : Array Name) : MetaM Simp.Context := do
  let mut thms : SimpTheorems := {}
  for c in consts do thms ← addConstOrUnfold thms c
  Simp.mkContext (config := { zeta := true, zetaDelta := true, decide := false })
    (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)

private def trySimpThenClose (mvarId : MVarId) (consts : Array Name) : MetaM Bool := do
  let s ← saveState
  try
    let (res?, _) ← simpGoal mvarId (← mkSmallSimpCtx consts)
      (fvarIdsToSimp := ← mvarId.getNondepPropHyps)
    match res? with
    | none => return true
    | some (_, g) =>
      if (← tryRefl g) || (← tryAssumption g) || (← tryContradiction g) ||
         (← tryOmega g) || (← tryDecide g) then return true
      restoreState s; return false
  catch _ => restoreState s; return false

private partial def closeOrHyp (mvarId : MVarId) (hyp : FVarId) (fuel : Nat) : MetaM Bool := do
  let s ← saveState
  try
    let hypTy ← mvarId.withContext do instantiateMVars (← hyp.getType)
    if hypTy.isConstOf ``False then return (← mvarId.cases hyp).isEmpty
    if hypTy.isAppOfArity ``Or 2 && fuel > 0 then
      for cs in (← mvarId.cases hyp) do
        let some e := cs.fields[0]? | restoreState s; return false
        if !e.isFVar || !(← closeOrHyp cs.mvarId e.fvarId! (fuel - 1)) then
          restoreState s; return false
      return true
    let mut g := mvarId
    if hypTy.isEq then
      if let some g' ← (try pure (some (← subst g hyp)) catch _ => pure none) then g := g'
    if (← tryRefl g) || (← tryAssumption g) || (← tryContradiction g) ||
       (← tryOmega g) || (← tryDecide g) || (← trySimpThenClose g listMemConsts) then return true
    restoreState s; return false
  catch _ => restoreState s; return false

/-- Close concrete-list universal side conditions (`∀ s ∈ σ, ...`, `∀ k ∈ consumed, ...`,
`∀ k t, σ[k]? = some t → ...`) purely in `MetaM` with bounded depth. -/
private def tryCloseForallSide (mvarId : MVarId) : MetaM Bool := do
  let s ← saveState
  try
    let (fvars, g) ← mvarId.intros
    if fvars.isEmpty then restoreState s; return false
    let ctx ← mkSmallSimpCtx listMemConsts
    let (res?, _) ← simpGoal g ctx (fvarIdsToSimp := ← g.getNondepPropHyps)
    let some (_, g) := res? | return true
    for fv in (← g.getNondepPropHyps) do
      let hty ← g.withContext do instantiateMVars (← fv.getType)
      if hty.isConstOf ``False || hty.isAppOfArity ``Or 2 then
        if ← closeOrHyp g fv 12 then return true
    let firstFv := fvars[0]!
    let isNat ← g.withContext do
      return (← getLCtx).contains firstFv && (← instantiateMVars (← firstFv.getType)).isConstOf ``Nat
    if isNat then
      let mut cur := g
      let mut kFv := firstFv
      let mut ok := true
      for _ in [:12] do
        match (← cur.cases kFv).toList with
        | [sZero, sSucc] =>
          if !(← trySimpThenClose sZero.mvarId listMemConsts) then
            let (resZ?, _) ← simpGoal sZero.mvarId ctx (fvarIdsToSimp := ← sZero.mvarId.getNondepPropHyps)
            if let some (_, gZ) := resZ? then
              let mut gZ' := gZ
              for ldecl in (← gZ'.withContext getLCtx) do
                if !ldecl.isImplementationDetail && (← gZ'.withContext (instantiateMVars ldecl.type)).isEq then
                  if let some gNext ← (try pure (some (← subst gZ' ldecl.fvarId)) catch _ => pure none) then
                    gZ' := gNext
              if !(← trySimpThenClose gZ' listMemConsts) then ok := false; break
          let some e := sSucc.fields[0]? | ok := false; break
          if !e.isFVar then ok := false; break
          let (resS?, _) ← simpGoal sSucc.mvarId ctx (fvarIdsToSimp := ← sSucc.mvarId.getNondepPropHyps)
          match resS? with
          | none => ok := true; break
          | some (_, gS) =>
            if ← tryContradiction gS then ok := true; break
            cur := gS; kFv := e.fvarId!
        | _ => ok := false; break
      if ok && (← cur.isAssigned) then return true
    restoreState s; return false
  catch _ => restoreState s; return false

/-- Bounded, non-recursive `MetaM` side-obligation closer shared by `v4_frame` and `v4_origin_rw`. -/
private def tryCloseSideGoal (mvarId : MVarId) (hints : Array Expr := #[]) : MetaM Bool := do
  if (← tryRefl mvarId) || (← tryAssumption mvarId) || (← tryContradiction mvarId) then return true
  for h in hints do
    let sh ← saveState
    try if (← mvarId.apply h).isEmpty then return true; restoreState sh catch _ => restoreState sh
  if (← tryOmega mvarId) || (← tryDecide mvarId) || (← trySimpThenClose mvarId lengthNormConsts) then
    return true
  let ty := (← mvarId.withContext do instantiateMVars (← mvarId.getType)).consumeMData
  if ty.isForall then if ← tryCloseForallSide mvarId then return true
  let fn := ty.getAppFn
  if fn.isConstOf ``ProofLib.V4.Shallow.Slice.disjoint then
    let sd ← saveState
    try
      let [gNe] ← mvarId.applyConst ``ProofLib.V4.Shallow.Slice.disjoint_of_origin_ne | restoreState sd
      if (← tryAssumption gNe) || (← tryOmega gNe) || (← tryDecide gNe) then return true
      restoreState sd
    catch _ => restoreState sd
    let sd2 ← saveState
    try
      let [gB] ← mvarId.applyConst ``ProofLib.V4.Shallow.Slice.disjoint_of_disjointB | restoreState sd2
      if ← tryDecide gB then return true
      restoreState sd2
    catch _ => restoreState sd2
    if ← trySimpThenClose mvarId #[``ProofLib.V4.Shallow.Slice.disjoint] then return true
  if fn.isConstOf ``Eq then if ← trySimpThenClose mvarId listMemConsts then return true
  return false

private def tryPeelEqStep (mvarId : MVarId) (lemmaName : Name) (hints : Array Expr) :
    MetaM (Option MVarId) := do
  let s ← saveState
  try
    let gStep :: gRest :: _ ← mvarId.applyConst ``Eq.trans | restoreState s; return none
    for sg in (← gStep.applyConst lemmaName) do
      if !(← tryCloseSideGoal sg hints) then restoreState s; return none
    return some gRest
  catch _ => restoreState s; return none

private def tryPeelEqAny (mvarId : MVarId) (lemmas : Array Name) (hints : Array Expr) :
    MetaM (Option MVarId) := do
  for l in lemmas do
    if let some g ← tryPeelEqStep mvarId l hints then return some g
  return none

private def tryPeelPredStep (mvarId : MVarId) (lemmaName primaryHead : Name) (hints : Array Expr) :
    MetaM (Option MVarId) := do
  let s ← saveState
  try
    let mut primary? : Option MVarId := none
    for sg in (← mvarId.applyConst lemmaName) do
      let sgTy ← sg.withContext do instantiateMVars (← sg.getType)
      if primary?.isNone && sgTy.getAppFn.isConstOf primaryHead then primary? := some sg
      else if !(← tryCloseSideGoal sg hints) then restoreState s; return none
    return primary?
  catch _ => restoreState s; return none

/-- Destructure referenced free `MemState`/`WorldState` variables before `rfl` so stacked
`applyCall`/`writeSlice`/`alloc`/`free` updates reduce linearly instead of exponentially. -/
private def tryDestructureRfl (mvarId : MVarId) : MetaM Bool := do
  let s ← saveState
  try
    let target ← mvarId.withContext do instantiateMVars (← mvarId.getType)
    let (worldFVars, memFVars) ← mvarId.withContext (collectReferencedStateFVars target)
    if worldFVars.isEmpty && memFVars.isEmpty then restoreState s; return false
    let mut g := mvarId
    for wfv in worldFVars do
      let #[cs] ← g.cases wfv | restoreState s; return false
      g := cs.mvarId
    let (_, memFVars') ← g.withContext do collectReferencedStateFVars (← instantiateMVars (← g.getType))
    for mfv in memFVars' do
      let #[cs] ← g.cases mfv | restoreState s; return false
      g := cs.mvarId
    g.refl; return true
  catch _ => restoreState s; return false

private def memStateUpdateHead (recv : Expr) : MetaM Name := do
  let r ← unfoldHeadLet recv
  if r.isAppOfArity ``Prod.fst 3 then
    return (← unfoldHeadLet r.appArg!).getAppFn.constName?.getD Name.anonymous
  return r.getAppFn.constName?.getD Name.anonymous

private def lookupTable (tbl : Array (Name × Array Name)) (k : Name) : Array Name :=
  (tbl.find? fun p => p.1 == k).map (·.2) |>.getD #[]

private def lookupOne (tbl : Array (Name × Name)) (k : Name) : Option Name :=
  (tbl.find? fun p => p.1 == k).map (·.2)

private def readOriginTable : Array (Name × Array Name) := #[
  (``ProofLib.V4.Shallow.MemState.applyCall, #[``ProofLib.V4.Shallow.readOrigin_applyCall_untouched, ``ProofLib.V4.Shallow.readOrigin_applyCall_immut]),
  (``ProofLib.V4.Shallow.MemState.applyWrites, #[``ProofLib.V4.Shallow.readOrigin_applyWrites_untouched, ``ProofLib.V4.Shallow.readOrigin_applyWrites_immut]),
  (``ProofLib.V4.Shallow.MemState.applyConsumed, #[``ProofLib.V4.Shallow.readOrigin_applyConsumed_eq]),
  (``ProofLib.V4.Shallow.MemState.applyFresh, #[``ProofLib.V4.Shallow.readOrigin_applyFresh_lt]),
  (``ProofLib.V4.Shallow.MemState.writeOrigin, #[``ProofLib.V4.Shallow.readOrigin_writeOrigin_ne]),
  (``ProofLib.V4.Shallow.MemState.writeSlice, #[``ProofLib.V4.Tactics.readOrigin_writeSlice_ne]),
  (``ProofLib.V4.Shallow.MemState.storeVal, #[``ProofLib.V4.Tactics.readOrigin_storeVal_ne]),
  (``ProofLib.V4.Shallow.MemState.alloc, #[``ProofLib.V4.Shallow.readOrigin_alloc_lt]),
  (``ProofLib.V4.Shallow.MemState.free, #[``ProofLib.V4.Shallow.readOrigin_free_eq])
]

private def readSliceTable : Array (Name × Array Name) := #[
  (``ProofLib.V4.Shallow.MemState.applyCall, #[``ProofLib.V4.Shallow.readSlice_applyCall_immut]),
  (``ProofLib.V4.Shallow.MemState.applyWrites, #[``ProofLib.V4.Tactics.readSlice_applyWrites_immut]),
  (``ProofLib.V4.Shallow.MemState.applyConsumed, #[``ProofLib.V4.Tactics.readSlice_applyConsumed_eq]),
  (``ProofLib.V4.Shallow.MemState.applyFresh, #[``ProofLib.V4.Tactics.readSlice_applyFresh_lt]),
  (``ProofLib.V4.Shallow.MemState.writeOrigin, #[``ProofLib.V4.Shallow.readSlice_writeOrigin_ne]),
  (``ProofLib.V4.Shallow.MemState.writeSlice, #[``ProofLib.V4.Shallow.readSlice_writeSlice_ne, ``ProofLib.V4.Shallow.readSlice_writeSlice_disjoint]),
  (``ProofLib.V4.Shallow.MemState.storeVal, #[``ProofLib.V4.Tactics.readSlice_storeVal_ne]),
  (``ProofLib.V4.Shallow.MemState.alloc, #[``ProofLib.V4.Tactics.readSlice_alloc_lt]),
  (``ProofLib.V4.Shallow.MemState.free, #[``ProofLib.V4.Tactics.readSlice_free_eq])
]

private def originsEqTable : Array (Name × Name) := #[
  (``ProofLib.V4.Shallow.MemState.applyCall, ``ProofLib.V4.Shallow.applyCall_consumed_nil_fresh_nil_origins),
  (``ProofLib.V4.Shallow.MemState.applyWrites, ``ProofLib.V4.Shallow.applyWrites_origins),
  (``ProofLib.V4.Shallow.MemState.writeOrigin, ``ProofLib.V4.Tactics.origins_writeOrigin_eq),
  (``ProofLib.V4.Shallow.MemState.writeSlice, ``ProofLib.V4.Tactics.origins_writeSlice_eq),
  (``ProofLib.V4.Shallow.MemState.storeVal, ``ProofLib.V4.Tactics.origins_storeVal_eq)
]

private def originsGetTable : Array (Name × Name) := #[
  (``ProofLib.V4.Shallow.MemState.applyCall, ``ProofLib.V4.Shallow.applyCall_origins_untouched),
  (``ProofLib.V4.Shallow.MemState.applyWrites, ``ProofLib.V4.Tactics.applyWrites_origins_getElem?),
  (``ProofLib.V4.Shallow.MemState.applyConsumed, ``ProofLib.V4.Shallow.applyConsumed_origins_getElem?_ne),
  (``ProofLib.V4.Shallow.MemState.applyFresh, ``ProofLib.V4.Shallow.applyFresh_origins_getElem?_lt)
]

private def fdEqTable : Array (Name × Name) := #[
  (``ProofLib.V4.Shallow.FdTable.setFd, ``ProofLib.V4.Shallow.setFd_ne),
  (``ProofLib.V4.Shallow.FdTable.openFd, ``ProofLib.V4.Shallow.openFd_ne),
  (``ProofLib.V4.Shallow.FdTable.closeFd, ``ProofLib.V4.Shallow.closeFd_ne),
  (``ProofLib.V4.Shallow.FdTable.readFd, ``ProofLib.V4.Shallow.readFd_ne),
  (``ProofLib.V4.Shallow.FdTable.writeFd, ``ProofLib.V4.Shallow.writeFd_ne),
  (``ProofLib.V4.Shallow.FdTable.seekFd, ``ProofLib.V4.Shallow.seekFd_ne)
]

private def predTables : Array (Name × Array (Name × Name)) := #[
  (``ProofLib.V4.Shallow.Writable, #[
    (``ProofLib.V4.Shallow.MemState.applyCall, ``ProofLib.V4.Shallow.writable_applyCall_untouched),
    (``ProofLib.V4.Shallow.MemState.alloc, ``ProofLib.V4.Tactics.writable_alloc_lt),
    (``ProofLib.V4.Shallow.MemState.free, ``ProofLib.V4.Tactics.writable_free_ne),
    (``ProofLib.V4.Shallow.MemState.applyWrites, ``ProofLib.V4.Tactics.writable_applyWrites),
    (``ProofLib.V4.Shallow.MemState.writeOrigin, ``ProofLib.V4.Tactics.writable_writeOrigin),
    (``ProofLib.V4.Shallow.MemState.writeSlice, ``ProofLib.V4.Tactics.writable_writeSlice),
    (``ProofLib.V4.Shallow.MemState.storeVal, ``ProofLib.V4.Tactics.writable_storeVal)]),
  (``ProofLib.V4.Shallow.Resolves, #[
    (``ProofLib.V4.Shallow.MemState.applyCall, ``ProofLib.V4.Shallow.resolves_applyCall_untouched),
    (``ProofLib.V4.Shallow.MemState.alloc, ``ProofLib.V4.Shallow.resolves_alloc_lt),
    (``ProofLib.V4.Shallow.MemState.free, ``ProofLib.V4.Shallow.resolves_free_ne),
    (``ProofLib.V4.Shallow.MemState.applyWrites, ``ProofLib.V4.Tactics.resolves_applyWrites),
    (``ProofLib.V4.Shallow.MemState.writeOrigin, ``ProofLib.V4.Tactics.resolves_writeOrigin),
    (``ProofLib.V4.Shallow.MemState.writeSlice, ``ProofLib.V4.Tactics.resolves_writeSlice),
    (``ProofLib.V4.Shallow.MemState.storeVal, ``ProofLib.V4.Tactics.resolves_storeVal)]),
  (``ProofLib.V4.Shallow.MemState.WellSized, #[
    (``ProofLib.V4.Shallow.MemState.writeOrigin, ``ProofLib.V4.Shallow.wellSized_writeOrigin),
    (``ProofLib.V4.Shallow.MemState.writeSlice, ``ProofLib.V4.Shallow.wellSized_writeSlice),
    (``ProofLib.V4.Shallow.MemState.storeVal, ``ProofLib.V4.Shallow.wellSized_storeVal),
    (``ProofLib.V4.Shallow.MemState.alloc, ``ProofLib.V4.Shallow.wellSized_alloc),
    (``ProofLib.V4.Shallow.MemState.free, ``ProofLib.V4.Shallow.wellSized_free),
    (``ProofLib.V4.Shallow.MemState.applyWrites, ``ProofLib.V4.Shallow.wellSized_applyWrites),
    (``ProofLib.V4.Shallow.MemState.applyConsumed, ``ProofLib.V4.Shallow.wellSized_applyConsumed),
    (``ProofLib.V4.Shallow.MemState.applyFresh, ``ProofLib.V4.Shallow.wellSized_applyFresh),
    (``ProofLib.V4.Shallow.MemState.applyCall, ``ProofLib.V4.Shallow.wellSized_applyCall)]),
  (``ProofLib.V4.Shallow.PublicLayout, #[
    (``ProofLib.V4.Shallow.MemState.writeOrigin, ``ProofLib.V4.Shallow.PublicLayout.preserve_writeOrigin),
    (``ProofLib.V4.Shallow.MemState.writeSlice, ``ProofLib.V4.Shallow.PublicLayout.preserve_writeSlice),
    (``ProofLib.V4.Shallow.MemState.storeVal, ``ProofLib.V4.Shallow.PublicLayout.preserve_storeVal),
    (``ProofLib.V4.Shallow.MemState.applyWrites, ``ProofLib.V4.Shallow.PublicLayout.preserve_applyWrites),
    (``ProofLib.V4.Shallow.MemState.free, ``ProofLib.V4.Shallow.PublicLayout.preserve_free_pair),
    (``ProofLib.V4.Shallow.MemState.applyConsumed, ``ProofLib.V4.Shallow.PublicLayout.preserve_applyConsumed),
    (``ProofLib.V4.Shallow.MemState.alloc, ``ProofLib.V4.Shallow.PublicLayout.preserve_alloc),
    (``ProofLib.V4.Shallow.MemState.applyFresh, ``ProofLib.V4.Shallow.PublicLayout.preserve_applyFresh),
    (``ProofLib.V4.Shallow.MemState.applyCall, ``ProofLib.V4.Shallow.PublicLayout.preserve_applyCall)]),
  (``ProofLib.V4.Shallow.InstOk, #[
    (``ProofLib.V4.Shallow.MemState.writeOrigin, ``ProofLib.V4.Shallow.InstOk.preserve_writeOrigin),
    (``ProofLib.V4.Shallow.MemState.writeSlice, ``ProofLib.V4.Shallow.InstOk.preserve_writeSlice),
    (``ProofLib.V4.Shallow.MemState.storeVal, ``ProofLib.V4.Shallow.InstOk.preserve_storeVal),
    (``ProofLib.V4.Shallow.MemState.applyWrites, ``ProofLib.V4.Shallow.InstOk.preserve_applyWrites),
    (``ProofLib.V4.Shallow.MemState.alloc, ``ProofLib.V4.Shallow.InstOk.preserve_alloc),
    (``ProofLib.V4.Shallow.MemState.free, ``ProofLib.V4.Shallow.InstOk.preserve_free_untouched),
    (``ProofLib.V4.Shallow.MemState.applyCall, ``ProofLib.V4.Shallow.InstOk.preserve_applyCall_untouched)])
]

/-- Single `O(1)`-dispatch peel step on a shallow `Eq` framing goal. -/
private def peelEqOnce (mvarId : MVarId) (hints : Array Expr) : MetaM (Option MVarId) := do
  let target := (← mvarId.withContext do instantiateMVars (← mvarId.getType)).consumeMData
  let some (_, lhs, _) := target.eq? | return none
  let lhs ← mvarId.withContext (unfoldHeadLet lhs)
  let fn := lhs.getAppFn
  let args := lhs.getAppArgs
  if fn.isConstOf ``ProofLib.V4.Shallow.MemState.readOrigin && args.size == 2 then
    tryPeelEqAny mvarId (lookupTable readOriginTable (← mvarId.withContext (memStateUpdateHead args[0]!))) hints
  else if fn.isConstOf ``ProofLib.V4.Shallow.MemState.readSlice && args.size == 2 then
    tryPeelEqAny mvarId (lookupTable readSliceTable (← mvarId.withContext (memStateUpdateHead args[0]!))) hints
  else if fn.isConstOf ``ProofLib.V4.Shallow.MemState.origins && args.size == 1 then
    match lookupOne originsEqTable (← mvarId.withContext (memStateUpdateHead args[0]!)) with
    | some l => tryPeelEqStep mvarId l hints
    | none => return none
  else if fn.isConstOf ``GetElem?.getElem? && args.size == 7 then
    let xs ← mvarId.withContext (unfoldHeadLet args[5]!)
    if xs.isAppOfArity ``ProofLib.V4.Shallow.MemState.origins 1 then
      match lookupOne originsGetTable (← mvarId.withContext (memStateUpdateHead xs.appArg!)) with
      | some l => tryPeelEqStep mvarId l hints
      | none => return none
    else return none
  else if lhs.isApp then
    match lookupOne fdEqTable (← mvarId.withContext (memStateUpdateHead lhs.appFn!)) with
    | some l => tryPeelEqStep mvarId l hints
    | none => return none
  else return none

private def tryFastCloseEq (mvarId : MVarId) (hints : Array Expr) : MetaM Bool := do
  let ty ← mvarId.withContext do instantiateMVars (← mvarId.getType)
  if let some (_, lhs, rhs) := ty.eq? then
    if lhs == rhs then if ← tryRefl mvarId then return true
  if ← withTransparency .reducible (tryAssumption mvarId) then return true
  for h in hints do
    let sh ← saveState
    try
      if (← withTransparency .reducible (mvarId.apply h)).isEmpty then return true
      restoreState sh
    catch _ => restoreState sh
  return false

private def solveShallowEq (mvarId : MVarId) (hints : Array Expr) : MetaM (Option MVarId) := do
  if ← tryFastCloseEq mvarId hints then return none
  if ← mvarId.withContext (tryDestructureRfl mvarId) then return none
  let mut g := mvarId
  let mut flipped := false
  for _ in [:32] do
    if ← tryFastCloseEq g hints then return none
    if let some g' ← peelEqOnce g hints then g := g'
    else if !flipped then
      let s ← saveState
      try
        let [gSym] ← g.applyConst ``Eq.symm | restoreState s; break
        if let some g' ← peelEqOnce gSym hints then flipped := true; g := g'
        else restoreState s; break
      catch _ => restoreState s; break
    else break
  if (← tryFastCloseEq g hints) || (← g.withContext (tryDestructureRfl g)) ||
     (← tryCloseSideGoal g hints) then return none
  return some g

private def solveShallowPred (mvarId : MVarId) (head : Name) (hints : Array Expr) :
    MetaM (Option MVarId) := do
  let tbl := (predTables.find? fun p => p.1 == head).map (·.2) |>.getD #[]
  let mut g := mvarId
  for _ in [:32] do
    if ← tryCloseSideGoal g hints then return none
    let target ← g.withContext do instantiateMVars (← g.getType)
    let args := target.getAppArgs
    let next? ←
      if head == ``ProofLib.V4.Shallow.Writable || head == ``ProofLib.V4.Shallow.Resolves then
        let os ← g.withContext (unfoldHeadLet args[0]!)
        if os.isAppOfArity ``ProofLib.V4.Shallow.MemState.origins 1 then
          match lookupOne tbl (← g.withContext (memStateUpdateHead os.appArg!)) with
          | some l => tryPeelPredStep g l head hints
          | none => pure none
        else pure none
      else if head == ``ProofLib.V4.Shallow.PublicLayout then
        let sr ← saveState
        let reflOk ← try pure (← g.applyConst ``ProofLib.V4.Shallow.PublicLayout.refl).isEmpty
          catch _ => restoreState sr; pure false
        if reflOk then return none
        let os1 ← g.withContext (unfoldHeadLet args[0]!)
        let os2 ← g.withContext (unfoldHeadLet args[1]!)
        if os1.isAppOfArity ``ProofLib.V4.Shallow.MemState.origins 1 &&
           os2.isAppOfArity ``ProofLib.V4.Shallow.MemState.origins 1 then
          let h1 ← g.withContext (memStateUpdateHead os1.appArg!)
          let h2 ← g.withContext (memStateUpdateHead os2.appArg!)
          if h1 == h2 then
            match lookupOne tbl h1 with
            | some l => tryPeelPredStep g l head hints
            | none => pure none
          else
            let peelSide (sideLemma : Name) : MetaM (Option MVarId) := do
              let sp ← saveState
              try
                let gEq :: gSub :: _ ← g.applyConst sideLemma | restoreState sp; return none
                if let some gEq' ← peelEqOnce gEq hints then
                  if ← tryRefl gEq' then return some gSub
                restoreState sp; return none
              catch _ => restoreState sp; return none
            if (lookupOne originsEqTable h1).isSome && h1 != ``ProofLib.V4.Shallow.MemState.applyCall then
              peelSide ``ProofLib.V4.Tactics.publicLayout_of_origins_eq_left
            else if (lookupOne originsEqTable h2).isSome && h2 != ``ProofLib.V4.Shallow.MemState.applyCall then
              peelSide ``ProofLib.V4.Tactics.publicLayout_of_origins_eq_right
            else
              let se ← saveState
              try
                let [gEq] ← g.applyConst ``ProofLib.V4.Shallow.PublicLayout.of_origins_eq | restoreState se; pure none
                if (← solveShallowEq gEq hints).isNone then return none
                restoreState se; pure none
              catch _ => restoreState se; pure none
        else pure none
      else
        match lookupOne tbl (← g.withContext (memStateUpdateHead args[0]!)) with
        | some l => tryPeelPredStep g l head hints
        | none => pure none
    match next? with
    | some g' => g := g'
    | none => break
  if ← tryCloseSideGoal g hints then return none
  return some g

/-! ### Case B: `O(n)` Single-Pass Separation-Logic Tree Puller & Framer -/

private inductive SepTree where
  | atom (e : Expr)
  | sep (l r : SepTree) (e : Expr)

private def SepTree.expr : SepTree → Expr | .atom e => e | .sep _ _ e => e

private def matchFrameEntails? (ty : Expr) : MetaM (Option (Expr × Expr × Expr × Expr)) := do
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

private def matchFrameSepConj? (propTy logicExpr e : Expr) : MetaM (Option (Expr × Expr)) := do
  let e := (← instantiateMVars e).consumeMData
  if e.isAppOfArity ``AtomSep.IPM.IpmLogic.sepConj 4 then
    let args := e.getAppArgs
    if args[1]! == logicExpr then return some (args[2]!, args[3]!)
  if e.getAppNumArgs == 2 then
    let args := e.getAppArgs
    let sepApp := mkApp4 (mkConst ``AtomSep.IPM.IpmLogic.sepConj) propTy logicExpr args[0]! args[1]!
    if ← withTransparency .default (isDefEq e sepApp) then
      return some (args[0]!, args[1]!)
  return none

private def isFrameEmp (propTy logicExpr e : Expr) : MetaM Bool := do
  let e := (← instantiateMVars e).consumeMData
  if e.isAppOfArity ``AtomSep.IPM.IpmLogic.emp 2 then return true
  let empApp := mkApp2 (mkConst ``AtomSep.IPM.IpmLogic.emp) propTy logicExpr
  withTransparency .default (isDefEq e empApp)

private partial def parseSepTree (propTy logicExpr e : Expr) : MetaM SepTree := do
  let e := (← instantiateMVars e).consumeMData
  if let some (l, r) ← matchFrameSepConj? propTy logicExpr e then
    return .sep (← parseSepTree propTy logicExpr l) (← parseSepTree propTy logicExpr r) e
  return .atom e

private partial def sepTreeLeaves : SepTree → Array Expr
  | .atom e => #[e]
  | .sep l r _ => sepTreeLeaves l ++ sepTreeLeaves r

/-- Separation-logic predicate heads that `matchClosedAtom` must NEVER unfold via `isDefEq`,
    preventing accidental opaque-predicate unfolding stalls when mixing `Shallow.interp`,
    `UninitRegion`, `FlatSlab`, `ptsTo`, and WP terms (design adopted from Kraken's
    `SeparationTactics` fuel-bounded `matchClosed`). -/
private def opaqueSepHeads : Array Name := #[
  ``ProofLib.V4.Shallow.interp,
  ``ProofLib.V4.Shallow.interpWorld,
  ``ProofLib.V4.Shallow.FlatSlab.interp,
  ``ProofLib.V4.Shallow.uninitRegionState,
  ``ProofLib.V4.Shallow.ShallowState.interpState,
  ``AtomSep.IPM.IpmLogic.ptsTo,
  ``AtomSep.IPM.IpmLogic.ptsToUninit,
  ``ProofLib.V4.wpOp,
  ``ProofLib.V4.wpOps,
  ``ProofLib.V4.wpTerm,
  ``ProofLib.V4.wpBlockFuel,
  ``ProofLib.V4.wpBlockTerm,
  ``ProofLib.V4.wpFn,
  ``ProofLib.V4.wpFnTerm
]

/-- Fuel-bounded structural matcher for closed (metavariable-free) separation-logic atoms
    (design adopted from Kraken's `SeparationTactics.matchClosed` with default `fuel := 2`).

    Matches ground/closed atoms first without instantiating metavariables and without ever
    unfolding opaque separation-logic predicates (`Shallow.interp`, `FlatSlab.interp`,
    `UninitRegion`, `ptsTo`, `wp*`). -/
public partial def matchClosedAtom (fuel : Nat) (a b : Expr) : MetaM Bool := do
  let a := a.consumeMData
  let b := b.consumeMData
  if a.hasExprMVar || b.hasExprMVar then return false
  if a == b then return true
  if fuel == 0 then return false
  let fa := a.getAppFn
  let fb := b.getAppFn
  if fa == fb then
    let aArgs := a.getAppArgs
    let bArgs := b.getAppArgs
    if aArgs.size != bArgs.size then return false
    let isOpaque := match fa.constName? with
      | some n => opaqueSepHeads.contains n
      | none => false
    if isOpaque then
      -- Never unfold an opaque separation-logic head; match its arguments structurally.
      for i in [:aArgs.size] do
        if !(← matchClosedAtom (fuel - 1) aArgs[i]! bArgs[i]!) then return false
      return true
    -- Non-opaque application: try bounded structural recursion first, then reducible-only defeq.
    let mut allStruct := true
    for i in [:aArgs.size] do
      if !(← matchClosedAtom (fuel - 1) aArgs[i]! bArgs[i]!) then
        allStruct := false
        break
    if allStruct then return true
    withConfig (fun c => { c with zeta := false, zetaDelta := false }) do
      withTransparency .reducible (isDefEq a b)
  else
    -- Non-opaque closed subterms with differing heads (e.g. `(ciscArch L).logic` vs `L` or
    -- `w.mem` vs `st0`): allow reducible-only `isDefEq` without unfolding any opaque head.
    let isOpaqueA := match fa.constName? with | some n => opaqueSepHeads.contains n | none => false
    let isOpaqueB := match fb.constName? with | some n => opaqueSepHeads.contains n | none => false
    if isOpaqueA || isOpaqueB then return false
    withConfig (fun c => { c with zeta := false, zetaDelta := false }) do
      withTransparency .reducible (isDefEq a b)

/-- Phase-2 matcher for open (metavariable-containing) separation-logic atoms, invoked ONLY
    after all closed atoms have been cancelled. Preserves opaque-head discipline. -/
private def matchOpenAtom (a b : Expr) : MetaM Bool := do
  let a := a.consumeMData
  let b := b.consumeMData
  if a == b then return true
  if a.isMVar || b.isMVar then
    withConfig (fun c => { c with zeta := false, zetaDelta := false }) do
      withTransparency .reducible (isDefEq a b)
  else if a.getAppFn == b.getAppFn then
    let aArgs := a.getAppArgs
    let bArgs := b.getAppArgs
    if aArgs.size != bArgs.size then return false
    withConfig (fun c => { c with zeta := false, zetaDelta := false }) do
      withTransparency .reducible (isDefEq a b)
  else
    return false

private def sepAtomMatch (closedOnly : Bool) (a b : Expr) : MetaM Bool :=
  if closedOnly then matchClosedAtom 2 a b else matchOpenAtom a b

private partial def pullSepAtom (propTy logicExpr target : Expr) (closedOnly : Bool) :
    SepTree → MetaM (Option (Expr × Expr × Expr))
  | .atom e => do
    if ← sepAtomMatch closedOnly e target then
      return some (e, mkApp2 (mkConst ``AtomSep.IPM.IpmLogic.emp) propTy logicExpr,
        mkApp3 (mkConst ``ProofLib.V4.Tactics.sepConj_pull_here) propTy logicExpr e)
    return none
  | .sep l r _ => do
    if let .atom le := l then
      if ← sepAtomMatch closedOnly le target then
        return some (le, r.expr,
          mkApp4 (mkConst ``ProofLib.V4.Tactics.sepConj_pull_left_atom) propTy logicExpr le r.expr)
    if let some (matchedT, lRest, lPrf) ← pullSepAtom propTy logicExpr target closedOnly l then
      return some (matchedT,
        mkApp4 (mkConst ``AtomSep.IPM.IpmLogic.sepConj) propTy logicExpr lRest r.expr,
        mkAppN (mkConst ``ProofLib.V4.Tactics.sepConj_pull_left_eq)
          #[propTy, logicExpr, l.expr, matchedT, lRest, r.expr, lPrf])
    if let .atom re := r then
      if ← sepAtomMatch closedOnly re target then
        return some (re, l.expr,
          mkApp4 (mkConst ``ProofLib.V4.Tactics.sepConj_pull_right_atom) propTy logicExpr l.expr re)
    if let some (matchedT, rRest, rPrf) ← pullSepAtom propTy logicExpr target closedOnly r then
      return some (matchedT,
        mkApp4 (mkConst ``AtomSep.IPM.IpmLogic.sepConj) propTy logicExpr l.expr rRest,
        mkAppN (mkConst ``ProofLib.V4.Tactics.sepConj_pull_right_eq)
          #[propTy, logicExpr, l.expr, r.expr, matchedT, rRest, rPrf])
    return none

private def stripTopEmp (mvarId : MVarId) : MetaM MVarId := do
  let mut g := mvarId
  for _ in [:16] do
    let some (propTy, logicExpr, lhs, rhs) ← g.withContext (matchFrameEntails? (← g.getType)) | break
    let mut stepped := false
    for (side, lLeft, lRight) in #[
        (lhs, ``ProofLib.V4.Tactics.entails_emp_left_lhs, ``ProofLib.V4.Tactics.entails_emp_right_lhs),
        (rhs, ``ProofLib.V4.Tactics.entails_emp_left_rhs, ``ProofLib.V4.Tactics.entails_emp_right_rhs)] do
      if !stepped then
        if let some (sL, sR) ← g.withContext (matchFrameSepConj? propTy logicExpr side) then
          if ← g.withContext (isFrameEmp propTy logicExpr sL) then
            if let [g'] ← g.applyConst lLeft then g := g'; stepped := true
          else if ← g.withContext (isFrameEmp propTy logicExpr sR) then
            if let [g'] ← g.applyConst lRight then g := g'; stepped := true
    if !stepped then break
  return g

/-- Try a single separation-logic atom cancellation pass over `rhsCandidates`, using either
    fuel-bounded closed-only matching (`closedOnly = true`) or open/metavariable matching
    (`closedOnly = false`). Constructs proof terms directly via `mkAppN` so metavariables
    elsewhere in `lhsTree`/`rhsTree` (such as `?F`) never fail `mkAppM`. -/
private def tryCancelOneAtom (g : MVarId) (propTy logicExpr : Expr)
    (lhsTree rhsTree : SepTree) (rhsCandidates : Array Expr) (closedOnly : Bool) :
    MetaM (Option MVarId) := do
  for rAtom in rhsCandidates do
    if ← g.withContext (isFrameEmp propTy logicExpr rAtom) then continue
    let s ← saveState
    if let some (tL, lRest, hL) ← g.withContext (pullSepAtom propTy logicExpr rAtom closedOnly lhsTree) then
      if let some (_tR, rRest, hR) ← g.withContext (pullSepAtom propTy logicExpr rAtom closedOnly rhsTree) then
        try
          let appPrf := mkAppN (mkConst ``ProofLib.V4.Tactics.entails_sepConj_cancel_pulled)
            #[propTy, logicExpr, lhsTree.expr, lRest, rhsTree.expr, rRest, tL, hL, hR]
          -- Note: `g.apply appPrf` may append pre-existing unassigned metavariables (such as
          -- `?F` inside `rhsTree`) after the `hRest : L.Entails lRest rRest` subgoal, so
          -- take the first (`hRest`) subgoal cleanly.
          let g' :: _ ← g.apply appPrf | restoreState s; continue
          return some g'
        catch _ => restoreState s
      else restoreState s
    else restoreState s
  return none

/-- Two-phase separation-logic entailment canceller (design adopted from Kraken's
    `SeparationTactics.cancelClosedClauses`):
    1. Phase 1: Greedily cancel all closed (mvar-free) clauses using fuel-bounded
       `matchClosedAtom (fuel := 2)` before touching metavariables.
    2. Phase 2: Cancel remaining open (metavariable-containing) clauses only after Phase 1
       reaches a fixed point.
    3. Phase 3: Discharge `entails_rfl` / `affine_elim`, `interpWorld` mem/user framing, and
       pure side conditions only after `∗` cancellation finishes. -/
private def solveSepEntails (mvarId : MVarId) (hints : Array Expr) : MetaM (Option MVarId) := do
  let mut g := mvarId
  -- Phase 1 & 2: closed-first cancellation before open/mvar atoms, solving `∗` before side goals.
  for _ in [:64] do
    g ← g.withContext (stripTopEmp g)
    let ty ← g.withContext do instantiateMVars (← g.getType)
    let some (propTy, logicExpr, lhs, rhs) ← g.withContext (matchFrameEntails? ty) | break
    if ← g.withContext (matchClosedAtom 2 lhs rhs) then
      let prf := mkApp3 (mkConst ``AtomSep.IPM.IpmLogic.entails_rfl) propTy logicExpr lhs
      if ← g.withContext (isDefEq (← inferType prf) ty) then g.assign prf; return none
    if ← g.withContext (isFrameEmp propTy logicExpr rhs) then
      let prf := mkApp3 (mkConst ``AtomSep.IPM.IpmLogic.affine_elim) propTy logicExpr lhs
      if ← g.withContext (isDefEq (← inferType prf) ty) then g.assign prf; return none
    let lhsTree ← g.withContext (parseSepTree propTy logicExpr lhs)
    let rhsTree ← g.withContext (parseSepTree propTy logicExpr rhs)
    let rhsLeaves := sepTreeLeaves rhsTree
    let closedRhs := rhsLeaves.filter fun e => !e.hasExprMVar
    let openRhs := rhsLeaves.filter fun e => e.hasExprMVar
    -- Phase 1: closed-first greedy cancellation (never instantiates metavariables)
    if let some g' ← tryCancelOneAtom g propTy logicExpr lhsTree rhsTree closedRhs true then
      g := g'; continue
    -- Direct bare-mvar reflexivity before splitting multi-atom `lhs` against `?F`
    -- (so `A₁ ∗ A₂ ⊢ ?F` binds `?F := A₁ ∗ A₂` instead of `?F := A₁` + dropping `A₂`)
    if lhs.isMVar || rhs.isMVar then
      let sr ← saveState
      let ok ← g.withContext <| withAssignableSyntheticOpaque do
        if ← matchOpenAtom lhs rhs then
          let prf := mkApp3 (mkConst ``AtomSep.IPM.IpmLogic.entails_rfl) propTy logicExpr lhs
          if ← isDefEq (← inferType prf) ty then
            g.assign prf
            return true
        return false
      if ok then return none
      restoreState sr
    -- Phase 2: structured open atoms (e.g. `ptsTo ?a ...`) first, bare metavariables last
    let structuredOpenRhs := openRhs.filter fun e => !e.isMVar
    let mvarOpenRhs := openRhs.filter fun e => e.isMVar
    if let some g' ← tryCancelOneAtom g propTy logicExpr lhsTree rhsTree structuredOpenRhs false then
      g := g'; continue
    if let some g' ← tryCancelOneAtom g propTy logicExpr lhsTree rhsTree mvarOpenRhs false then
      g := g'; continue
    -- Direct open reflexivity when `lhs` or `rhs` is a single structured open atom
    if lhs.hasExprMVar || rhs.hasExprMVar then
      let sr ← saveState
      let ok ← g.withContext <| withAssignableSyntheticOpaque do
        if ← matchOpenAtom lhs rhs then
          let prf := mkApp3 (mkConst ``AtomSep.IPM.IpmLogic.entails_rfl) propTy logicExpr lhs
          if ← isDefEq (← inferType prf) ty then
            g.assign prf
            return true
        return false
      if ok then return none
      restoreState sr
    break
  g ← g.withContext (stripTopEmp g)
  let ty ← g.withContext do instantiateMVars (← g.getType)
  if let some (_, _, lhs, rhs) ← g.withContext (matchFrameEntails? ty) then
    if lhs.isAppOfArity ``ProofLib.V4.Shallow.interpWorld 5 &&
       rhs.isAppOfArity ``ProofLib.V4.Shallow.interpWorld 5 then
      for lemmaName in #[``ProofLib.V4.Tactics.entails_interpWorld_frame_mem,
                         ``ProofLib.V4.Tactics.entails_interpWorld_frame_user] do
        let s ← saveState
        try
          let [gEq, gSub] ← g.applyConst lemmaName | restoreState s; continue
          if ← tryCloseSideGoal gEq hints then g := gSub; break
          restoreState s
        catch _ => restoreState s
  if ← tryCloseSideGoal g hints then return none
  return some g

/-- Top-level `O(1)` goal-head dispatcher for `v4_frame`. -/
private partial def runV4Frame (mvarId : MVarId) (hints : Array Expr) : MetaM (List MVarId) := do
  let target := (← mvarId.withContext do instantiateMVars (← mvarId.getType)).consumeMData
  let fn := target.getAppFn
  if fn.isConstOf ``And then
    let [g1, g2] ← mvarId.applyConst ``And.intro | return [mvarId]
    return (← runV4Frame g1 hints) ++ (← runV4Frame g2 hints)
  if (← mvarId.withContext (matchFrameEntails? target)).isSome then
    return (← solveSepEntails mvarId hints).toList
  if fn.isConstOf ``Eq then
    return (← solveShallowEq mvarId hints).toList
  if fn.isConstOf ``ProofLib.V4.Shallow.Writable || fn.isConstOf ``ProofLib.V4.Shallow.Resolves ||
     fn.isConstOf ``ProofLib.V4.Shallow.MemState.WellSized ||
     fn.isConstOf ``ProofLib.V4.Shallow.PublicLayout || fn.isConstOf ``ProofLib.V4.Shallow.InstOk then
    return (← solveShallowPred mvarId fn.constName! hints).toList
  if ← tryCloseSideGoal mvarId hints then return []
  return [mvarId]

private def originRwDischargeMeta (e : Expr) : MetaM (Option Expr) := do
  let s ← saveState
  try
    let mvar ← mkFreshExprSyntheticOpaqueMVar e
    if ← tryCloseSideGoal mvar.mvarId! then return some (← instantiateMVars mvar)
    restoreState s; return none
  catch _ => restoreState s; return none

private def runV4OriginRw (userLemmas : Array (TSyntax ``Lean.Parser.Tactic.simpLemma))
    (loc : Location) : TacticM Unit := do
  let mut thms : SimpTheorems := {}
  for c in originRwConsts do thms ← addConstOrUnfold thms c
  let simpStx ←
    if userLemmas.isEmpty then `(tactic| simp only)
    else `(tactic| simp only [$userLemmas,*])
  let { ctx, simprocs, .. } ← mkSimpContext simpStx (eraseLocal := false)
    (kind := .simp) (ignoreStarArg := false)
  let ctx := ctx.setSimpTheorems (ctx.simpTheorems.push thms)
  let ctx ← ctx.setConfig { ctx.config with
    zeta := false, zetaDelta := false, decide := false, failIfUnchanged := false }
  let _ ← simpLocation ctx simprocs (discharge? := some fun e => originRwDischargeMeta e) loc

@[tactic v4FrameStx]
public def evalV4Frame : Tactic := fun stx => withMainContext do
  let hints : Array Expr ← match stx with
    | `(tactic| v4_frame [$ts,*] $[at $_]?) => ts.getElems.mapM fun t => elabTerm t none
    | _ => pure #[]
  match stx with
  | `(tactic| v4_frame $[[$_ ,*]]? at $h:ident) =>
    let userLemmas : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) ← match stx with
      | `(tactic| v4_frame [$ts,*] at $_) =>
        ts.getElems.mapM fun t => `(Lean.Parser.Tactic.simpLemma| $t:term)
      | _ => pure #[]
    runV4OriginRw userLemmas (.targets #[h] false)
  | _ =>
    let mvarId ← getMainGoal
    replaceMainGoal (← runV4Frame mvarId hints)

@[tactic v4OriginRwStx]
public def evalV4OriginRw : Tactic := fun stx => do
  let userLemmas : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) := match stx with
    | `(tactic| v4_origin_rw [$ls,*] $(_)?) => ls.getElems
    | _ => #[]
  let loc : Location := match stx with
    | `(tactic| v4_origin_rw $[[$_ ,*]]? $locStx:location) => expandLocation locStx
    | _ => .targets #[] true
  runV4OriginRw userLemmas loc

end

end ProofLib.V4.Tactics
