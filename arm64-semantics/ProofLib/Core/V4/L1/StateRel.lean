/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V4.Core.IR
public import ProofLib.Core.V4.Core.CallConv
public import ProofLib.Core.V4.WP.Refinement
public import ProofLib.Core.V4.L1.Machine

/-!
# ProofLib V4 Generic L0 → L1 State Relation, Location-Kill, & Demonic Reads (`ProofLib.Core.V4.L1.StateRel`)

- **Layer / Role**: ISA-agnostic L0 → L1 simulation state relation (`prooflib-core`, `Role::Proof`,
  zero target-ISA imports).
- **Design**:
  1. **Symbolic location map (`LocMap`)**: association list mapping tracked architectural locations
     to De Bruijn `VarId`s in the current L1 SSA environment `env`, designed to reduce cleanly under
     cross-module `decide +kernel`.
  2. **First-class location-kill moves (`LocMap.kill`, `LocMap.killAll`)**: dropping a location
     from `LocMap` is a zero-step, zero-op simulation move (`envMatches_kill`, `envMatches_kill_write`)
     so architectural clobbers (undefined flags, syscall scratch kills like `rcx`/`r11`, or
     caller-saved scratch registers) require zero dummy SSA writes.
  3. **Demonic untracked reads (`wpOp_undef_bind`)**: reading an untracked architectural location
     consumes `Op.undef ty`, instantiating the universal quantifier with the live architectural
     value `readLoc s l` and binding `(l, 0)` into the shifted `LocMap`.
  4. **`CallConv`-parameterized frame & entry/return state relations**: `FrameState`, `L1StepRel`,
     `L1EntryRel`, and `L1RetRel` parameterize argument locations, return locations, callee-saved
     preservation, stack alignment, TLS-base invariance (`readTls s = A.tlsBase cfg`), and
     link-register vs. implicit-stack return slots (`CallConv.callerReturnSlot`).
-/

set_option autoImplicit false

public section

namespace ProofLib.V4.L1

open AtomSep AtomSep.IPM ProofLib.V4

/-! ## 1. Symbolic Location Map (`LocMap`) & First-Class Location-Kill -/

/-- Symbolic mapping from tracked architectural locations to De Bruijn `VarId` indices in the L1
    SSA environment `env`. Locations absent from the map are untracked (reading them uses
    demonic `Op.undef`; writing them is a no-op on `EnvMatches`). -/
abbrev LocMap (Loc : Type) := List (Loc × VarId)

namespace LocMap

/-- Look up the SSA `VarId` bound to architectural location `l`, if tracked. -/
@[expose] def lookup {Loc : Type} [DecidableEq Loc] (m : LocMap Loc) (l : Loc) : Option VarId :=
  match m with
  | [] => none
  | (l', v) :: rest => if l' = l then some v else lookup rest l

/-- First-class location-kill move: remove every tracking entry for location `l`. -/
@[expose] def kill {Loc : Type} [DecidableEq Loc] (m : LocMap Loc) (l : Loc) : LocMap Loc :=
  m.filter fun p => decide (p.1 ≠ l)

/-- Kill a list of architectural locations (e.g., `SyscallContract.killedLocs` or caller-saved
    scratch registers across a function call). -/
@[expose] def killAll {Loc : Type} [DecidableEq Loc] (m : LocMap Loc) (ls : List Loc) : LocMap Loc :=
  ls.foldl kill m

/-- Bind architectural location `l` to SSA `VarId` `v`, replacing any prior binding of `l`. -/
@[expose] def set {Loc : Type} [DecidableEq Loc] (m : LocMap Loc) (l : Loc) (v : VarId) :
    LocMap Loc :=
  (l, v) :: m.kill l

/-- Shift every tracked De Bruijn `VarId` in `m` by `+k` when `k` values are pushed onto `env`. -/
@[expose] def shift {Loc : Type} (m : LocMap Loc) (k : Nat) : LocMap Loc :=
  m.map fun (l, v) => (l, v + k)

/-- Auxiliary accumulator for `LocMap.pushLocs` (top-level `@[expose]` for cross-module `decide`). -/
@[expose] def pushLocsAux {Loc : Type} [DecidableEq Loc] :
    List Loc → LocMap Loc → LocMap Loc
  | [], acc => acc
  | l :: rest, acc => pushLocsAux rest (set (shift acc 1) l 0)

/-- Push `newLocs` onto the front of `m` corresponding to `vals.reverse ++ env` (where `newLocs[i]`
    binds to De Bruijn index `newLocs.length - 1 - i` and prior entries shift by `newLocs.length`). -/
@[expose] def pushLocs {Loc : Type} [DecidableEq Loc] (m : LocMap Loc) (newLocs : List Loc) :
    LocMap Loc :=
  pushLocsAux newLocs m

/-- Initial `LocMap` binding ordered parameter locations `locs` to the De Bruijn indices of
    `args.reverse` (so `locs[0]` maps to `locs.length - 1`, ..., last location maps to `0`). -/
@[expose] def ofParams {Loc : Type} [DecidableEq Loc] (locs : List Loc) : LocMap Loc :=
  pushLocs [] locs

theorem lookup_kill_self {Loc : Type} [DecidableEq Loc] (m : LocMap Loc) (l : Loc) :
    lookup (kill m l) l = none := by
  induction m with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨l', v⟩
      unfold kill at ih ⊢
      simp only [List.filter_cons]
      by_cases h : l' = l
      · subst h
        simp only [ne_eq, not_true_eq_false, decide_false]
        exact ih
      · simp only [ne_eq, h, not_false_eq_true, decide_true, ↓reduceIte, lookup]
        exact ih

theorem lookup_kill_ne {Loc : Type} [DecidableEq Loc] (m : LocMap Loc) {l l' : Loc}
    (hne : l' ≠ l) :
    lookup (kill m l) l' = lookup m l' := by
  induction m with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨k, v⟩
      unfold kill at ih ⊢
      simp only [List.filter_cons]
      by_cases hkl : k = l
      · subst hkl
        simp only [ne_eq, not_true_eq_false, decide_false, lookup, Ne.symm hne, ↓reduceIte]
        exact ih
      · simp only [ne_eq, hkl, not_false_eq_true, decide_true, ↓reduceIte, lookup]
        by_cases hkl' : k = l'
        · simp only [hkl', ↓reduceIte]
        · simp only [hkl', ↓reduceIte]
          exact ih

theorem lookup_killAll_mem {Loc : Type} [DecidableEq Loc] (m : LocMap Loc) (ls : List Loc)
    {l : Loc} (hmem : l ∈ ls) :
    lookup (killAll m ls) l = none := by
  induction ls generalizing m with
  | nil => cases hmem
  | cons x rest ih =>
      simp only [killAll, List.foldl_cons]
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hrest
      · clear ih
        suffices ∀ (m' : LocMap Loc), lookup m' l = none → lookup (killAll m' rest) l = none from
          this (kill m l) (lookup_kill_self m l)
        intro m' hm'
        induction rest generalizing m' with
        | nil => exact hm'
        | cons y ys ihy =>
            simp only [killAll, List.foldl_cons]
            apply ihy
            by_cases hly : l = y
            · subst hly; exact lookup_kill_self m' l
            · rw [lookup_kill_ne m' hly]; exact hm'
      · exact ih (kill m x) hrest

theorem lookup_killAll_not_mem {Loc : Type} [DecidableEq Loc] (m : LocMap Loc) (ls : List Loc)
    {l : Loc} (hnot : l ∉ ls) :
    lookup (killAll m ls) l = lookup m l := by
  induction ls generalizing m with
  | nil => rfl
  | cons x rest ih =>
      have hx : l ≠ x := fun h => hnot (by simp [h])
      have hrest : l ∉ rest := fun h => hnot (by simp [h])
      change lookup (killAll (kill m x) rest) l = lookup m l
      rw [ih (kill m x) hrest, lookup_kill_ne m hx]

theorem lookup_set_self {Loc : Type} [DecidableEq Loc] (m : LocMap Loc) (l : Loc) (v : VarId) :
    lookup (set m l v) l = some v := by
  simp [set, lookup]

theorem lookup_set_ne {Loc : Type} [DecidableEq Loc] (m : LocMap Loc) {l l' : Loc} (v : VarId)
    (hne : l' ≠ l) :
    lookup (set m l v) l' = lookup m l' := by
  simp only [set, lookup, Ne.symm hne, ↓reduceIte]
  exact lookup_kill_ne m hne

theorem lookup_shift {Loc : Type} [DecidableEq Loc] (m : LocMap Loc) (k : Nat) (l : Loc) :
    lookup (shift m k) l = (lookup m l).map (· + k) := by
  induction m with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨l', v⟩
      unfold shift at ih ⊢
      simp only [List.map_cons, lookup]
      by_cases h : l' = l
      · simp [h]
      · simp [h, ih]

/-- Semantic invariant relating a symbolic `LocMap` and L1 SSA environment `env` to an
    architectural machine state `s`: every tracked location `l ↦ v` agrees with `envGet env v`. -/
@[expose] def EnvMatches {State Loc : Type} [DecidableEq Loc]
    (readLoc : State → Loc → Val) (m : LocMap Loc) (env : List Val) (s : State) : Prop :=
  ∀ l v, lookup m l = some v → readLoc s l = envGet env v

theorem envMatches_nil {State Loc : Type} [DecidableEq Loc]
    (readLoc : State → Loc → Val) (env : List Val) (s : State) :
    EnvMatches readLoc ([] : LocMap Loc) env s := by
  intro _ _ h
  cases h

/-- Shifting `m` by `vs.length` when prepending `vs` onto `env` preserves `EnvMatches`. -/
theorem envMatches_shift {State Loc : Type} [DecidableEq Loc]
    {readLoc : State → Loc → Val} {m : LocMap Loc} {env vs : List Val} {s : State}
    (h : EnvMatches readLoc m env s) :
    EnvMatches readLoc (shift m vs.length) (vs ++ env) s := by
  intro l v hlook
  rw [lookup_shift] at hlook
  cases hm : lookup m l with
  | none => simp [hm] at hlook
  | some v0 =>
      simp only [hm, Option.map_some, Option.some.injEq] at hlook
      subst hlook
      have h0 := h l v0 hm
      rw [h0]
      simp [envGet, List.getD, List.getElem?_append_right (Nat.le_add_left vs.length v0)]

theorem envMatches_shift_one {State Loc : Type} [DecidableEq Loc]
    {readLoc : State → Loc → Val} {m : LocMap Loc} {env : List Val} {val : Val} {s : State}
    (h : EnvMatches readLoc m env s) :
    EnvMatches readLoc (shift m 1) (val :: env) s := by
  simpa using envMatches_shift (vs := [val]) h

/-- First-class location-kill soundness (no machine write): dropping `l` from `m` preserves
    `EnvMatches`. -/
theorem envMatches_kill {State Loc : Type} [DecidableEq Loc]
    {readLoc : State → Loc → Val} {m : LocMap Loc} {env : List Val} {s : State}
    (h : EnvMatches readLoc m env s) (l : Loc) :
    EnvMatches readLoc (kill m l) env s := by
  intro l' v hlook
  by_cases hEq : l' = l
  · subst hEq
    rw [lookup_kill_self] at hlook
    cases hlook
  · rw [lookup_kill_ne m hEq] at hlook
    exact h l' v hlook

/-- First-class location-kill + architectural clobber soundness: after killing `l`, writing ANY
    value `anyVal` into architectural location `l` preserves `EnvMatches`. -/
theorem envMatches_kill_write {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn)
    {m : LocMap A.Loc} {env : List Val} {s : M.State}
    (h : @EnvMatches M.State A.Loc M.locDecEq M.readLoc m env s)
    (l : A.Loc) (anyVal : Val) :
    @EnvMatches M.State A.Loc M.locDecEq M.readLoc
      (@kill A.Loc M.locDecEq m l) env (M.writeLoc s l anyVal) := by
  letI := M.locDecEq
  intro l' v hlook
  by_cases hEq : l' = l
  · subst hEq
    rw [lookup_kill_self] at hlook
    cases hlook
  · rw [M.readLoc_writeLoc_ne s l l' anyVal hEq]
    rw [lookup_kill_ne m hEq] at hlook
    exact h l' v hlook

/-- Killing a list of locations preserves `EnvMatches` under arbitrary writes to those locations. -/
theorem envMatches_killAll_writes {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn)
    {m : LocMap A.Loc} {env : List Val} {s : M.State}
    (h : @EnvMatches M.State A.Loc M.locDecEq M.readLoc m env s)
    (ls : List A.Loc) (updates : List (A.Loc × Val))
    (hSub : ∀ p ∈ updates, p.1 ∈ ls) :
    @EnvMatches M.State A.Loc M.locDecEq M.readLoc
      (@killAll A.Loc M.locDecEq m ls) env (M.writeLocs s updates) := by
  letI := M.locDecEq
  have hKill : EnvMatches M.readLoc (killAll m ls) env s := by
    intro l' v hlook
    by_cases hmem : l' ∈ ls
    · rw [lookup_killAll_mem m ls hmem] at hlook
      cases hlook
    · rw [lookup_killAll_not_mem m ls hmem] at hlook
      exact h l' v hlook
  clear h
  induction updates generalizing s with
  | nil => exact hKill
  | cons u rest ih =>
      simp only [L0Machine.writeLocs, List.foldl_cons]
      have hu : u.1 ∈ ls := hSub u (by simp)
      apply ih (s := M.writeLoc s u.1 u.2)
      · intro p hp
        exact hSub p (by simp [hp])
      · intro l' v hlook
        by_cases hEq : l' = u.1
        · subst hEq
          rw [lookup_killAll_mem m ls hu] at hlook
          cases hlook
        · rw [M.readLoc_writeLoc_ne s u.1 l' u.2 hEq]
          exact hKill l' v hlook

/-- Writing architectural location `l := val` (with `val.ty = M.locTy l`) and pushing `val` at
    SSA `VarId 0` preserves `EnvMatches` on `set (shift m 1) l 0`. -/
theorem envMatches_push_write {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn)
    {m : LocMap A.Loc} {env : List Val} {s : M.State}
    (h : @EnvMatches M.State A.Loc M.locDecEq M.readLoc m env s)
    (l : A.Loc) (val : Val) (hty : val.ty = M.locTy l) :
    @EnvMatches M.State A.Loc M.locDecEq M.readLoc
      (@set A.Loc M.locDecEq (shift m 1) l 0) (val :: env) (M.writeLoc s l val) := by
  letI := M.locDecEq
  intro l' v hlook
  by_cases hEq : l' = l
  · subst hEq
    rw [lookup_set_self] at hlook
    injection hlook with hv
    subst hv
    rw [M.readLoc_writeLoc_eq s l' val hty]
    rfl
  · rw [lookup_set_ne _ 0 hEq] at hlook
    rw [M.readLoc_writeLoc_ne s l l' val hEq]
    exact envMatches_shift_one h l' v hlook

/-- Binding an existing live location `l` without mutating state `s` (used for demonic untracked
    reads `Op.undef ty`, binding `(l, 0)` to `readLoc s l`). -/
theorem envMatches_bind_live {State Loc : Type} [DecidableEq Loc]
    {readLoc : State → Loc → Val} {m : LocMap Loc} {env : List Val} {s : State}
    (h : EnvMatches readLoc m env s) (l : Loc) :
    EnvMatches readLoc (set (shift m 1) l 0) (readLoc s l :: env) s := by
  intro l' v hlook
  by_cases hEq : l' = l
  · subst hEq
    rw [lookup_set_self] at hlook
    injection hlook with hv
    subst hv
    rfl
  · rw [lookup_set_ne _ 0 hEq] at hlook
    exact envMatches_shift_one h l' v hlook

/-- Pushing a list of well-typed `(loc, val)` pairs via `writeLocs` and `pushLocs` preserves
    `EnvMatches` against `vals.reverse ++ env` (matching `wpOp (.isaRaw ...)` and `wpOp (.call ...)`). -/
theorem envMatches_pushLocs_writeLocs {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn)
    {m : LocMap A.Loc} {env : List Val} {s : M.State}
    (h : @EnvMatches M.State A.Loc M.locDecEq M.readLoc m env s)
    (locs : List A.Loc) (vals : List Val)
    (htys : vals.map Val.ty = locs.map M.locTy) :
    @EnvMatches M.State A.Loc M.locDecEq M.readLoc
      (@pushLocs A.Loc M.locDecEq m locs) (vals.reverse ++ env)
      (M.writeLocs s (locs.zip vals)) := by
  letI := M.locDecEq
  unfold pushLocs
  induction locs generalizing vals m env s with
  | nil =>
      cases vals with
      | nil => exact h
      | cons _ _ => simp at htys
  | cons l rest ih =>
      cases vals with
      | nil => simp at htys
      | cons v vs =>
          simp only [List.map_cons, List.cons.injEq] at htys
          rcases htys with ⟨hvTy, hRestTys⟩
          simp only [pushLocsAux, List.zip_cons_cons, L0Machine.writeLocs, List.foldl_cons,
            List.reverse_cons, List.append_assoc, List.singleton_append]
          have hStep := envMatches_push_write M h l v hvTy
          exact ih hStep vs hRestTys

/-- `ofParams` matches initial block arguments `args.reverse` when `locs` carry `args` in `s`. -/
theorem envMatches_ofParams {State Loc : Type} [DecidableEq Loc]
    {readLoc : State → Loc → Val} {locs : List Loc} {args : List Val} {s : State}
    (hnodup : locs.Nodup) (hargs : locs.map (readLoc s) = args) :
    EnvMatches readLoc (ofParams locs) args.reverse s := by
  unfold ofParams pushLocs
  have hGo : ∀ (ls : List Loc) (m : LocMap Loc) (env : List Val),
      ls.Nodup →
      EnvMatches readLoc m env s →
      EnvMatches readLoc (pushLocsAux ls m) ((ls.map (readLoc s)).reverse ++ env) s := by
    intro ls
    induction ls with
    | nil =>
        intro m env _ hm
        exact hm
    | cons l rest ih =>
        intro m env hnd hm
        simp only [pushLocsAux, List.map_cons, List.reverse_cons, List.append_assoc,
          List.singleton_append]
        have hndRest : rest.Nodup := (List.nodup_cons.mp hnd).2
        exact ih (set (shift m 1) l 0) (readLoc s l :: env) hndRest (envMatches_bind_live hm l)
  rw [← hargs]
  simpa using hGo locs [] [] hnodup (envMatches_nil readLoc [] s)

end LocMap

/-! ## 2. Demonic Untracked Read Rule (`Op.undef`) -/

/-- Demonic untracked read combinator: given `wpOp` for `Op.undef ty`, instantiate the universal
    quantifier with the live architectural value `M.readLoc s l` (assuming `(M.readLoc s l).ty = ty`)
    and advance `LocMap` to `set (shift m 1) l 0` without taking any machine step. -/
theorem wpOp_undef_bind {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (ty : Ty) (env : List Val) (k : List Val → Prop_)
    (s : M.State) (l : A.Loc) (hty : (M.readLoc s l).ty = ty) :
    A.logic.Entails
      (wpOp A lm envCtx cfg ab onExit (.undef ty) env k)
      (k (M.readLoc s l :: env)) := by
  letI : IpmLogic Prop_ := A.logic
  simp only [wpOp]
  refine A.logic.entails_trans (A.logic.sepForallT_elim _ (M.readLoc s l)) ?_
  rw [← IpmLogic.sepConj_emp (A.logic.sepImp _ _)]
  refine A.logic.entails_trans
    (IpmLogic.sepConj_mono_right _ (A.logic.pure_intro hty)) ?_
  exact IpmLogic.sepImp_mp _ _

/-- Demonic `Op.undef` instantiation for an arbitrary well-typed architectural value `val`
    (used for undefined flags or clobbered scratch locations without reading `s`). -/
theorem wpOp_undef_val {Prop_ : Type} {A : V4Arch Prop_}
    (lm : LeakModel) (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (ty : Ty) (env : List Val) (k : List Val → Prop_)
    (val : Val) (hty : val.ty = ty) :
    A.logic.Entails
      (wpOp A lm envCtx cfg ab onExit (.undef ty) env k)
      (k (val :: env)) := by
  letI : IpmLogic Prop_ := A.logic
  simp only [wpOp]
  refine A.logic.entails_trans (A.logic.sepForallT_elim _ val) ?_
  rw [← IpmLogic.sepConj_emp (A.logic.sepImp _ _)]
  refine A.logic.entails_trans
    (IpmLogic.sepConj_mono_right _ (A.logic.pure_intro hty)) ?_
  exact IpmLogic.sepImp_mp _ _

/-! ## 3. `CallConv`-Parameterized Frame, Callee-Saved Tracking, & L0 → L1 State Relation -/

/-- Callee-saved location agreement between machine state `s` and entry snapshot `saved`
    for every non-SP location in `cc.preservedLocs` (`M.spLoc` is tracked directly by
    `M.readSp s = fs.currentSp` / `entrySp` / `entrySp + 8`). -/
@[expose] def PreservedMatch {State Loc : Type} (readLoc : State → Loc → Val)
    (spLoc : Loc) (cc : CallConv Loc) (saved : Loc → Val) (s : State) : Prop :=
  ∀ l ∈ cc.preservedLocs, l ≠ spLoc → readLoc s l = saved l

/-- Convert a signed byte offset `off : Int` to a 64-bit two's-complement displacement. -/
@[expose] def intToBv64 (off : Int) : BitVec 64 :=
  BitVec.ofInt 64 off

/-- Where a callee-saved location's entry value (or a link-register return address) currently
    resides during L0 → L1 simulation:
    - `inReg`: held live in its architectural location;
    - `spilled offFromEntrySp w`: saved in stack memory at `fs.entrySp + intToBv64 offFromEntrySp`
      encoded at width `w` (between prologue save and epilogue reload). -/
inductive SavedLocState where
  | inReg
  | spilled (offFromEntrySp : Int) (w : MemW)
  deriving Repr, Inhabited

@[expose] section
deriving instance DecidableEq for SavedLocState
end

/-- Cross-module computable equality on `MemW`. -/
@[expose] def memWEq : MemW → MemW → Bool
  | .w8, .w8 => true
  | .w16, .w16 => true
  | .w32, .w32 => true
  | .w64, .w64 => true
  | .w128, .w128 => true
  | _, _ => false

/-- Cross-module computable equality on `SavedLocState`. -/
@[expose] def SavedLocState.beq : SavedLocState → SavedLocState → Bool
  | .inReg, .inReg => true
  | .spilled o1 w1, .spilled o2 w2 => decide (o1 = o2) && memWEq w1 w2
  | _, _ => false

instance : BEq SavedLocState := ⟨SavedLocState.beq⟩

/-- Frame and calling-convention context tracked throughout an L0 → L1 function simulation. -/
structure FrameState (Loc : Type) where
  /-- Architectural stack pointer upon entering the function (after caller's call insn). -/
  entrySp : BitVec 64
  /-- Current signed stack-pointer delta relative to `entrySp` (updated across multi-SP prologues). -/
  spOffset : Int := 0
  /-- Concrete base addresses assigned to each `AllocaId` slot inside the stack frame. -/
  ab : AllocaId → BitVec 64
  /-- Return address to jump to on `Term.ret`. -/
  retAddr : BitVec 64
  /-- Snapshot of entry values of `cc.preservedLocs` (verified at `Term.ret`). -/
  savedPreserved : Loc → Val

namespace FrameState

/-- Current expected architectural stack pointer `entrySp + spOffset`. -/
@[expose] def currentSp {Loc : Type} (fs : FrameState Loc) : BitVec 64 :=
  fs.entrySp + intToBv64 fs.spOffset

/-- Advance the frame's tracked SP offset by signed byte delta `d`. -/
@[expose] def adjustSp {Loc : Type} (fs : FrameState Loc) (d : Int) : FrameState Loc :=
  { fs with spOffset := fs.spOffset + d }

theorem currentSp_zero {Loc : Type} (fs : FrameState Loc) (h : fs.spOffset = 0) :
    fs.currentSp = fs.entrySp := by
  simp [currentSp, h, intToBv64]

theorem currentSp_adjustSp {Loc : Type} (fs : FrameState Loc) (d : Int) :
    (fs.adjustSp d).currentSp = fs.currentSp + intToBv64 d := by
  simp [currentSp, adjustSp, intToBv64, BitVec.ofInt_add, BitVec.add_assoc]

end FrameState

/-- Per-block map recording where each non-SP callee-saved location's entry value lives
    (`.inReg` or `.spilled offFromEntrySp w`). -/
abbrev PreservedMap (Loc : Type) := List (Loc × SavedLocState)

namespace PreservedMap

/-- Build an all-`.inReg` `PreservedMap` from a list of callee-saved locations excluding `spLoc`. -/
@[expose] def allInRegList {Loc : Type} [DecidableEq Loc] (spLoc : Loc) (ls : List Loc) :
    PreservedMap Loc :=
  (ls.filter fun l => decide (l ≠ spLoc)).map fun l => (l, .inReg)

/-- Initial `PreservedMap` at function entry: every non-SP location in `cc.preservedLocs`
    lives `.inReg`. -/
@[expose] def allInReg {Loc : Type} [DecidableEq Loc] (spLoc : Loc) (cc : CallConv Loc) :
    PreservedMap Loc :=
  allInRegList spLoc cc.preservedLocs

/-- Look up the current `SavedLocState` of location `l` in `pm`. -/
@[expose] def lookup {Loc : Type} [DecidableEq Loc] (pm : PreservedMap Loc) (l : Loc) :
    Option SavedLocState :=
  match pm with
  | [] => none
  | (l', st) :: rest => if l' = l then some st else lookup rest l

/-- Update the first entry for `l` in `pm` to `newSt`. -/
@[expose] def setState {Loc : Type} [DecidableEq Loc] (pm : PreservedMap Loc)
    (l : Loc) (newSt : SavedLocState) : PreservedMap Loc :=
  match pm with
  | [] => []
  | (l', st) :: rest =>
      if l' = l then (l', newSt) :: rest else (l', st) :: setState rest l newSt

/-- Whether `pm` currently tracks location `l` as live `.inReg`. -/
@[expose] def hasInReg {Loc : Type} [DecidableEq Loc] (pm : PreservedMap Loc) (l : Loc) : Bool :=
  pm.any fun p => match p.2 with | .inReg => decide (p.1 = l) | .spilled _ _ => false

/-- Decidable check that none of `outs` overwrites any currently-`.inReg` entry in `pm`. -/
@[expose] def disjointInReg {Loc : Type} [DecidableEq Loc] (pm : PreservedMap Loc)
    (outs : List Loc) : Bool :=
  outs.all fun l => !hasInReg pm l

/-- Resource / invariant for one entry `(l, st)` of a `PreservedMap`. -/
@[expose] def entryRes {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn) (fs : FrameState A.Loc)
    (l : A.Loc) (st : SavedLocState) (s : M.State) : Prop_ :=
  match st with
  | .inReg => A.logic.pure (M.readLoc s l = fs.savedPreserved l)
  | .spilled off w =>
      A.logic.ptsTo (fs.entrySp + intToBv64 off) .full
        (Val.encodeLE w (fs.savedPreserved l))

/-- Separating conjunction interpreting every entry of `pm` against machine state `s`. -/
@[expose] def interp {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn) (fs : FrameState A.Loc)
    (pm : PreservedMap A.Loc) (s : M.State) : Prop_ :=
  match pm with
  | [] => A.logic.emp
  | (l, st) :: rest =>
      A.logic.sepConj (entryRes M fs l st s) (interp M fs rest s)

private theorem of_preservedMatch_aux {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn) (fs : FrameState A.Loc) (s : M.State)
    (ls : List A.Loc)
    (hPres : ∀ l ∈ ls, l ≠ M.spLoc → M.readLoc s l = fs.savedPreserved l) :
    A.logic.Entails A.logic.emp
      (interp M fs (@allInRegList A.Loc M.locDecEq M.spLoc ls) s) := by
  letI : IpmLogic Prop_ := A.logic
  letI := M.locDecEq
  induction ls with
  | nil =>
      exact A.logic.entails_refl _
  | cons l rest ih =>
      have hRest : ∀ l' ∈ rest, l' ≠ M.spLoc → M.readLoc s l' = fs.savedPreserved l' :=
        fun l' hl' hne => hPres l' (List.mem_cons_of_mem l hl') hne
      by_cases hEq : l = M.spLoc
      · simp only [allInRegList, List.filter_cons, hEq, ne_eq, not_true_eq_false, decide_false]
        exact ih hRest
      · simp only [allInRegList, List.filter_cons, hEq, ne_eq, not_false_eq_true, decide_true,
          ↓reduceIte, List.map_cons, interp, entryRes]
        have hl : M.readLoc s l = fs.savedPreserved l :=
          hPres l (List.mem_cons_self ..) hEq
        exact A.logic.pure_sepConj_intro_left hl (ih hRest)

/-- Introduce `PreservedMap.interp` at function entry from `PreservedMatch`. -/
theorem of_preservedMatch {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn) (cc : CallConv A.Loc) (fs : FrameState A.Loc) (s : M.State)
    (hPres : PreservedMatch M.readLoc M.spLoc cc fs.savedPreserved s) :
    A.logic.Entails A.logic.emp
      (interp M fs (@allInReg A.Loc M.locDecEq M.spLoc cc) s) :=
  of_preservedMatch_aux M fs s cc.preservedLocs hPres

private theorem to_preservedMatch_aux {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn) (fs : FrameState A.Loc) (s : M.State)
    (ls : List A.Loc) :
    A.logic.Entails
      (interp M fs (@allInRegList A.Loc M.locDecEq M.spLoc ls) s)
      (A.logic.pure (∀ l ∈ ls, l ≠ M.spLoc → M.readLoc s l = fs.savedPreserved l)) := by
  letI : IpmLogic Prop_ := A.logic
  letI := M.locDecEq
  induction ls with
  | nil =>
      exact A.logic.pure_intro (fun _ h => nomatch h)
  | cons l rest ih =>
      by_cases hEq : l = M.spLoc
      · simp only [allInRegList, List.filter_cons, hEq, ne_eq, not_true_eq_false, decide_false]
        refine A.logic.entails_trans ih ?_
        rw [← IpmLogic.sepConj_emp (A.logic.pure _)]
        apply A.logic.pure_sepConj_elim_left
        intro hRest
        apply A.logic.pure_intro
        intro l' hl' hne
        cases List.mem_cons.mp hl' with
        | inl h => exact False.elim (hne h)
        | inr h => exact hRest l' h hne
      · simp only [allInRegList, List.filter_cons, hEq, ne_eq, not_false_eq_true, decide_true,
          ↓reduceIte, List.map_cons, interp, entryRes]
        apply A.logic.pure_sepConj_elim_left
        intro hl
        refine A.logic.entails_trans ih ?_
        rw [← IpmLogic.sepConj_emp (A.logic.pure _)]
        apply A.logic.pure_sepConj_elim_left
        intro hRest
        apply A.logic.pure_intro
        intro l' hl' hne
        cases List.mem_cons.mp hl' with
        | inl h => subst h; exact hl
        | inr h => exact hRest l' h hne

/-- Extract `PreservedMatch` at function return once every callee-saved location is back `.inReg`. -/
theorem to_preservedMatch {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn) (cc : CallConv A.Loc) (fs : FrameState A.Loc) (s : M.State) :
    A.logic.Entails
      (interp M fs (@allInReg A.Loc M.locDecEq M.spLoc cc) s)
      (A.logic.pure (PreservedMatch M.readLoc M.spLoc cc fs.savedPreserved s)) :=
  to_preservedMatch_aux M fs s cc.preservedLocs

/-- Writing a single location `l` not currently `.inReg` in `pm` leaves `PreservedMap.interp`
    definitionally equal. -/
theorem interp_writeLoc_eq {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn) (fs : FrameState A.Loc)
    (pm : PreservedMap A.Loc) (s : M.State) (l : A.Loc) (v : Val)
    (hNotIn : @hasInReg A.Loc M.locDecEq pm l = false) :
    interp M fs pm (M.writeLoc s l v) = interp M fs pm s := by
  letI := M.locDecEq
  induction pm with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨l', st⟩
      simp only [hasInReg, List.any_cons, Bool.or_eq_false_iff] at hNotIn
      rcases hNotIn with ⟨hHead, hTail⟩
      simp only [interp, ih hTail]
      congr 1
      cases st with
      | inReg =>
          have hne : l' ≠ l := of_decide_eq_false hHead
          simp only [entryRes, M.readLoc_writeLoc_ne s l l' v hne]
      | spilled off w =>
          rfl

/-- Batch write `M.writeLocs s (outLocs.zip outs)` leaves `PreservedMap.interp` equal whenever
    `pm.disjointInReg outLocs = true`. -/
theorem interp_writeLocs_eq {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn) (fs : FrameState A.Loc)
    (pm : PreservedMap A.Loc) (s : M.State) (outLocs : List A.Loc) (outs : List Val)
    (hDisj : @disjointInReg A.Loc M.locDecEq pm outLocs = true) :
    interp M fs pm (M.writeLocs s (outLocs.zip outs)) = interp M fs pm s := by
  letI := M.locDecEq
  induction outLocs generalizing s outs with
  | nil => rfl
  | cons l rest ih =>
      cases outs with
      | nil => rfl
      | cons v vrest =>
          simp only [disjointInReg, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hDisj
          simp only [List.zip_cons_cons, L0Machine.writeLocs, List.foldl_cons]
          change interp M fs pm (M.writeLocs (M.writeLoc s l v) (rest.zip vrest)) = interp M fs pm s
          rw [ih (M.writeLoc s l v) vrest hDisj.2]
          exact interp_writeLoc_eq M fs pm s l v hDisj.1

/-- Prologue spill rule: move a callee-saved location `l` from `.inReg` to `.spilled off w`
    by consuming `ptsTo (fs.entrySp + intToBv64 off) .full (Val.encodeLE w (M.readLoc s l))`. -/
theorem spill {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn) (fs : FrameState A.Loc)
    (pm : PreservedMap A.Loc) (l : A.Loc) (off : Int) (w : MemW) (s : M.State)
    (hInReg : @lookup A.Loc M.locDecEq pm l = some .inReg) :
    A.logic.Entails
      (A.logic.sepConj
        (interp M fs pm s)
        (A.logic.ptsTo (fs.entrySp + intToBv64 off) .full (Val.encodeLE w (M.readLoc s l))))
      (interp M fs (@setState A.Loc M.locDecEq pm l (.spilled off w)) s) := by
  letI : IpmLogic Prop_ := A.logic
  letI := M.locDecEq
  induction pm with
  | nil => simp [lookup] at hInReg
  | cons p rest ih =>
      rcases p with ⟨l', st⟩
      by_cases hEq : l' = l
      · subst hEq
        simp only [lookup, ↓reduceIte, Option.some.injEq] at hInReg
        subst hInReg
        simp only [setState, ↓reduceIte, interp, entryRes]
        rw [A.logic.sepConj_assoc]
        apply A.logic.pure_sepConj_elim_left
        intro hRead
        rw [hRead, A.logic.sepConj_comm]
        exact A.logic.entails_refl _
      · simp only [lookup, hEq, ↓reduceIte] at hInReg
        simp only [setState, hEq, ↓reduceIte, interp]
        rw [A.logic.sepConj_assoc]
        exact IpmLogic.sepConj_mono_right _ (ih hInReg)

/-- Epilogue reload rule: move a spilled callee-saved location `l` back from `.spilled off w`
    to `.inReg` once `M.readLoc s l = fs.savedPreserved l`, releasing the stack spill slot
    `ptsTo (fs.entrySp + intToBv64 off) .full (Val.encodeLE w (fs.savedPreserved l))` for
    epilogue frame reclamation. -/
theorem reload {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn) (fs : FrameState A.Loc)
    (pm : PreservedMap A.Loc) (l : A.Loc) (off : Int) (w : MemW) (s : M.State)
    (hSpilled : @lookup A.Loc M.locDecEq pm l = some (.spilled off w))
    (hLoaded : M.readLoc s l = fs.savedPreserved l) :
    A.logic.Entails
      (interp M fs pm s)
      (A.logic.sepConj
        (interp M fs (@setState A.Loc M.locDecEq pm l .inReg) s)
        (A.logic.ptsTo (fs.entrySp + intToBv64 off) .full
          (Val.encodeLE w (fs.savedPreserved l)))) := by
  letI : IpmLogic Prop_ := A.logic
  letI := M.locDecEq
  induction pm with
  | nil => simp [lookup] at hSpilled
  | cons p rest ih =>
      rcases p with ⟨l', st⟩
      by_cases hEq : l' = l
      · subst hEq
        simp only [lookup, ↓reduceIte, Option.some.injEq] at hSpilled
        subst hSpilled
        simp only [setState, ↓reduceIte, interp, entryRes]
        rw [A.logic.sepConj_comm (A.logic.ptsTo _ _ _)]
        apply IpmLogic.sepConj_mono_left
        exact A.logic.pure_sepConj_intro_left hLoaded (A.logic.entails_refl _)
      · simp only [lookup, hEq, ↓reduceIte] at hSpilled
        simp only [setState, hEq, ↓reduceIte, interp]
        refine A.logic.entails_trans (IpmLogic.sepConj_mono_right _ (ih hSpilled)) ?_
        rw [← A.logic.sepConj_assoc]
        exact A.logic.entails_refl _

end PreservedMap

/-- Return-address invariant / resource parameterized by `CallConv.callerReturnSlot`,
    `M.lrLoc?`, and `retState : SavedLocState`:
    - When `cc.callerReturnSlot = true` (CISC implicit stack return slot): owns the 8-byte
      return slot `ptsTo fs.entrySp .full (Val.encodeLE .w64 (.int .w64 fs.retAddr))`.
    - When `cc.callerReturnSlot = false` (RISC link register `M.lrLoc?`):
      - `retState = .inReg`: asserts `M.readLoc s lr = .int .w64 fs.retAddr` when `M.lrLoc? = some lr`
        (`emp` when `M.lrLoc? = none`).
      - `retState = .spilled off w`: owns the saved link-register spill slot
        `ptsTo (fs.entrySp + intToBv64 off) .full (Val.encodeLE w (.int .w64 fs.retAddr))`. -/
@[expose] def retAddrRes {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn) (cc : CallConv A.Loc) (fs : FrameState A.Loc)
    (retState : SavedLocState) (s : M.State) : Prop_ :=
  if cc.callerReturnSlot then
    A.logic.ptsTo fs.entrySp .full (Val.encodeLE .w64 (.int .w64 fs.retAddr))
  else
    match retState with
    | .inReg =>
        match M.lrLoc? with
        | some lr => A.logic.pure (M.readLoc s lr = .int .w64 fs.retAddr)
        | none => A.logic.emp
    | .spilled off w =>
        A.logic.ptsTo (fs.entrySp + intToBv64 off) .full
          (Val.encodeLE w (.int .w64 fs.retAddr))

/-- Decidable check that `outs` does not overwrite the live link register when
    `cc.callerReturnSlot = false` and `retState = .inReg`. -/
@[expose] def retAddrDisjoint {Loc : Type} [DecidableEq Loc]
    (lrLoc? : Option Loc) (cc : CallConv Loc) (retState : SavedLocState)
    (outs : List Loc) : Bool :=
  if cc.callerReturnSlot then true
  else
    match retState, lrLoc? with
    | .inReg, some lr => outs.all fun l => decide (l ≠ lr)
    | _, _ => true

theorem retAddrRes_writeLoc_eq {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn) (cc : CallConv A.Loc) (fs : FrameState A.Loc)
    (retState : SavedLocState) (s : M.State) (l : A.Loc) (v : Val)
    (hDisj : @retAddrDisjoint A.Loc M.locDecEq M.lrLoc? cc retState [l] = true) :
    retAddrRes M cc fs retState (M.writeLoc s l v) = retAddrRes M cc fs retState s := by
  letI := M.locDecEq
  unfold retAddrRes
  unfold retAddrDisjoint at hDisj
  cases hSlot : cc.callerReturnSlot with
  | true => rfl
  | false =>
      simp only [hSlot, Bool.false_eq_true, ↓reduceIte] at hDisj ⊢
      cases retState with
      | spilled off w => rfl
      | inReg =>
          cases hLr : M.lrLoc? with
          | none => rfl
          | some lr =>
              simp only [hLr, List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq] at hDisj
              simp only [M.readLoc_writeLoc_ne s l lr v (Ne.symm hDisj)]

theorem retAddrRes_writeLocs_eq {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn) (cc : CallConv A.Loc) (fs : FrameState A.Loc)
    (retState : SavedLocState) (s : M.State) (outLocs : List A.Loc) (outs : List Val)
    (hDisj : @retAddrDisjoint A.Loc M.locDecEq M.lrLoc? cc retState outLocs = true) :
    retAddrRes M cc fs retState (M.writeLocs s (outLocs.zip outs)) =
      retAddrRes M cc fs retState s := by
  letI := M.locDecEq
  induction outLocs generalizing s outs with
  | nil => rfl
  | cons l rest ih =>
      cases outs with
      | nil => rfl
      | cons v vrest =>
          have hSplit :
              retAddrDisjoint M.lrLoc? cc retState [l] = true ∧
              retAddrDisjoint M.lrLoc? cc retState rest = true := by
            unfold retAddrDisjoint at hDisj ⊢
            cases hSlot : cc.callerReturnSlot with
            | true => simp
            | false =>
                simp only [hSlot, Bool.false_eq_true, ↓reduceIte] at hDisj ⊢
                cases retState with
                | spilled _ _ => simp
                | inReg =>
                    cases hLr : M.lrLoc? with
                    | none => simp
                    | some lr =>
                        simp only [hLr, List.all_cons, Bool.and_eq_true] at hDisj
                        exact ⟨by simpa [List.all_cons] using hDisj.1, hDisj.2⟩
          simp only [List.zip_cons_cons, L0Machine.writeLocs, List.foldl_cons]
          change retAddrRes M cc fs retState (M.writeLocs (M.writeLoc s l v) (rest.zip vrest)) =
            retAddrRes M cc fs retState s
          rw [ih (M.writeLoc s l v) vrest hSplit.2]
          exact retAddrRes_writeLoc_eq M cc fs retState s l v hSplit.1

/-- Prologue spill rule for a link register (`cc.callerReturnSlot = false`, `M.lrLoc? = some lr`). -/
theorem retAddrRes_spill {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn) (cc : CallConv A.Loc) (fs : FrameState A.Loc)
    (lr : A.Loc) (off : Int) (w : MemW) (s : M.State)
    (hNoSlot : cc.callerReturnSlot = false) (hLr : M.lrLoc? = some lr) :
    A.logic.Entails
      (A.logic.sepConj
        (retAddrRes M cc fs .inReg s)
        (A.logic.ptsTo (fs.entrySp + intToBv64 off) .full (Val.encodeLE w (M.readLoc s lr))))
      (retAddrRes M cc fs (.spilled off w) s) := by
  letI : IpmLogic Prop_ := A.logic
  simp only [retAddrRes, hNoSlot, hLr, Bool.false_eq_true, ↓reduceIte]
  apply A.logic.pure_sepConj_elim_left
  intro hRead
  rw [hRead]
  exact A.logic.entails_refl _

/-- Epilogue reload rule for a spilled link register (`cc.callerReturnSlot = false`,
    `M.lrLoc? = some lr`). -/
theorem retAddrRes_reload {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn) (cc : CallConv A.Loc) (fs : FrameState A.Loc)
    (lr : A.Loc) (off : Int) (w : MemW) (s : M.State)
    (hNoSlot : cc.callerReturnSlot = false) (hLr : M.lrLoc? = some lr)
    (hLoaded : M.readLoc s lr = .int .w64 fs.retAddr) :
    A.logic.Entails
      (retAddrRes M cc fs (.spilled off w) s)
      (A.logic.sepConj
        (retAddrRes M cc fs .inReg s)
        (A.logic.ptsTo (fs.entrySp + intToBv64 off) .full
          (Val.encodeLE w (.int .w64 fs.retAddr)))) := by
  letI : IpmLogic Prop_ := A.logic
  simp only [retAddrRes, hNoSlot, hLr, Bool.false_eq_true, ↓reduceIte]
  exact A.logic.pure_sepConj_intro_left hLoaded (A.logic.entails_refl _)

/-- Persistent L1 simulation context combining caller context `ctx` with `M.ditCtx lm`
    (`emp` in `.erased` mode, `ditOwn .discarded true` in `.traced` mode). -/
@[expose] def l1Ctx {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn) (lm : LeakModel) (ctx : Prop_) : Prop_ :=
  A.logic.sepConj (A.logic.pers ctx) (M.ditCtx lm)

theorem l1Ctx_pers {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn) (lm : LeakModel) (ctx : Prop_) :
    A.logic.Persistent (l1Ctx M lm ctx) := by
  have h1 : A.logic.pers (A.logic.pers ctx) = A.logic.pers ctx := A.logic.pers_idem ctx
  have h2 : A.logic.pers (M.ditCtx lm) = M.ditCtx lm :=
    A.logic.pers_eq_self _ (M.ditCtx_pers lm)
  apply A.logic.persistent_of_pers_eq
  rw [l1Ctx, A.logic.pers_sepConj, h1, h2]

theorem l1Ctx_erased {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn) (ctx : Prop_) :
    l1Ctx M .erased ctx = A.logic.pers ctx := by
  letI : IpmLogic Prop_ := A.logic
  simp only [l1Ctx, M.ditCtx_erased, IpmLogic.sepConj_emp]

/-- Core L0 → L1 step/block state relation tying architectural state `s` and leakage trace `tr`
    to symbolic `locMap`, callee-saved tracking `savedMap`, return-address tracking `retState`,
    and L1 SSA environment `env`:
    - `EnvMatches M.readLoc locMap env s`
    - `M.readSp s = fs.currentSp`
    - `M.readTls s = A.tlsBase cfg`
    - `M.stateOwn s ∗ M.leakRes lm tr ∗ PreservedMap.interp M fs savedMap s ∗ retAddrRes M cc fs retState s`. -/
@[expose] def L1StepRel {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn) (lm : LeakModel) (cfg : A.CallCfg)
    (cc : CallConv A.Loc) (fs : FrameState A.Loc)
    (locMap : LocMap A.Loc) (savedMap : PreservedMap A.Loc) (retState : SavedLocState)
    (env : List Val) (tr : List (AsmCore.Effect A.DivW)) (s : M.State) : Prop_ :=
  let L := A.logic
  L.sepConj
    (L.pure (
      @LocMap.EnvMatches M.State A.Loc M.locDecEq M.readLoc locMap env s ∧
      M.readSp s = fs.currentSp ∧
      M.readTls s = A.tlsBase cfg))
    (L.sepConj (M.stateOwn s)
      (L.sepConj (M.leakRes lm tr)
        (L.sepConj (PreservedMap.interp M fs savedMap s)
          (retAddrRes M cc fs retState s))))

/-- Function-entry state relation parameterized by `CallConv A.Loc`:
    binds `cc.argLocs` to `entryArgs`, snapshots non-SP `cc.preservedLocs`, binds the return
    address via `retAddrRes M cc fs .inReg s0` (implicit stack slot `[entrySp]` when
    `cc.callerReturnSlot = true`, or `M.readLoc s0 lr = .int .w64 fs.retAddr` when `M.lrLoc? = some lr`),
    checks stack alignment and TLS-base invariance, and carries `M.stateOwn s0 ∗ M.leakRes lm tr0`. -/
@[expose] def L1EntryRel {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn) (lm : LeakModel) (cfg : A.CallCfg)
    (cc : CallConv A.Loc) (fs : FrameState A.Loc) (entryArgs : List Val)
    (tr0 : List (AsmCore.Effect A.DivW)) (s0 : M.State) : Prop_ :=
  let L := A.logic
  L.sepConj
    (L.pure (
      cc.argLocs.map (M.readLoc s0) = entryArgs ∧
      PreservedMatch M.readLoc M.spLoc cc fs.savedPreserved s0 ∧
      M.readSp s0 = fs.entrySp ∧
      fs.spOffset = 0 ∧
      M.readTls s0 = A.tlsBase cfg ∧
      (if cc.callerReturnSlot then
        (fs.entrySp + 8#64).toNat % cc.stackAlign = 0
      else
        fs.entrySp.toNat % cc.stackAlign = 0)))
    (L.sepConj (M.stateOwn s0)
      (L.sepConj (M.leakRes lm tr0)
        (retAddrRes M cc fs .inReg s0)))

/-- Function-return postcondition relation parameterized by `CallConv A.Loc`:
    verifies `cc.retLocs` hold `retVals`, non-SP `cc.preservedLocs` match `fs.savedPreserved`,
    stack pointer is restored (`entrySp + 8` when `cc.callerReturnSlot = true`, `entrySp`
    otherwise), TLS base is preserved, control transfers to `fs.retAddr`, and when
    `cc.callerReturnSlot = true` returns ownership of the popped stack return slot `[entrySp]`. -/
@[expose] def L1RetRel {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn) (lm : LeakModel) (cfg : A.CallCfg)
    (cc : CallConv A.Loc) (fs : FrameState A.Loc)
    (post : List Val → Prop_) (pc' : BitVec 64) : Prop_ :=
  let L := A.logic
  L.sepExistsT fun sRet : M.State =>
    L.sepExistsT fun retVals : List Val =>
      L.sepExistsT fun trRet : List (AsmCore.Effect A.DivW) =>
        L.sepConj
          (L.pure (
            pc' = fs.retAddr ∧
            cc.retLocs.map (M.readLoc sRet) = retVals ∧
            PreservedMatch M.readLoc M.spLoc cc fs.savedPreserved sRet ∧
            M.readSp sRet = (if cc.callerReturnSlot then fs.entrySp + 8#64 else fs.entrySp) ∧
            M.readTls sRet = A.tlsBase cfg))
          (L.sepConj (M.stateOwn sRet)
            (L.sepConj (M.leakRes lm trRet)
              (L.sepConj
                (if cc.callerReturnSlot then
                  L.ptsTo fs.entrySp .full (Val.encodeLE .w64 (.int .w64 fs.retAddr))
                else
                  L.emp)
                (post retVals))))

/-- Transition from `L1EntryRel` into `L1StepRel` at the function's entry block:
    preserves `cc.argLocs`, `PreservedMatch` (via `PreservedMap.allInReg`), and `retAddrRes`. -/
theorem l1StepRel_of_entry {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn) (lm : LeakModel) (cfg : A.CallCfg)
    (cc : CallConv A.Loc) (fs : FrameState A.Loc) (entryArgs : List Val)
    (tr0 : List (AsmCore.Effect A.DivW)) (s0 : M.State)
    (hNodup : cc.argLocs.Nodup) :
    A.logic.Entails
      (L1EntryRel M lm cfg cc fs entryArgs tr0 s0)
      (L1StepRel M lm cfg cc fs (@LocMap.ofParams A.Loc M.locDecEq cc.argLocs)
        (@PreservedMap.allInReg A.Loc M.locDecEq M.spLoc cc) .inReg
        entryArgs.reverse tr0 s0) := by
  letI : IpmLogic Prop_ := A.logic
  letI := M.locDecEq
  unfold L1EntryRel L1StepRel
  apply A.logic.pure_sepConj_elim_left
  rintro ⟨hArgs, hPres, hSp, hOff, hTls, _⟩
  apply A.logic.pure_sepConj_intro_left
  · refine ⟨LocMap.envMatches_ofParams hNodup hArgs, ?_, hTls⟩
    rw [hSp, fs.currentSp_zero hOff]
  · apply IpmLogic.sepConj_mono_right
    apply IpmLogic.sepConj_mono_right
    refine A.logic.entails_trans
      (IpmLogic.entails_of_eq (A.logic.emp_sepConj (retAddrRes M cc fs .inReg s0)).symm) ?_
    exact IpmLogic.sepConj_mono_left _ (PreservedMap.of_preservedMatch M cc fs s0 hPres)

/-- Introduce `L1RetRel` once a return instruction has landed at `pc' = fs.retAddr` with
    all callee-saved locations restored (`PreservedMap.allInReg`) and return-address resource
    held (`retAddrRes M cc fs .inReg sRet`). -/
theorem l1RetRel_intro {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn) (lm : LeakModel) (cfg : A.CallCfg)
    (cc : CallConv A.Loc) (fs : FrameState A.Loc)
    (post : List Val → Prop_) (pc' : BitVec 64)
    (sRet : M.State) (retVals : List Val) (trRet : List (AsmCore.Effect A.DivW))
    (hPc : pc' = fs.retAddr)
    (hRets : cc.retLocs.map (M.readLoc sRet) = retVals)
    (hSp : M.readSp sRet = (if cc.callerReturnSlot then fs.entrySp + 8#64 else fs.entrySp))
    (hTls : M.readTls sRet = A.tlsBase cfg) :
    A.logic.Entails
      (A.logic.sepConj (M.stateOwn sRet)
        (A.logic.sepConj (M.leakRes lm trRet)
          (A.logic.sepConj (PreservedMap.interp M fs (@PreservedMap.allInReg A.Loc M.locDecEq M.spLoc cc) sRet)
            (A.logic.sepConj (retAddrRes M cc fs .inReg sRet) (post retVals)))))
      (L1RetRel M lm cfg cc fs post pc') := by
  letI : IpmLogic Prop_ := A.logic
  unfold L1RetRel
  refine A.logic.entails_trans ?_ (A.logic.sepExistsT_intro _ sRet)
  refine A.logic.entails_trans ?_ (A.logic.sepExistsT_intro _ retVals)
  refine A.logic.entails_trans ?_ (A.logic.sepExistsT_intro _ trRet)
  have hRetSlot :
      A.logic.Entails
        (retAddrRes M cc fs .inReg sRet)
        (if cc.callerReturnSlot then
          A.logic.ptsTo fs.entrySp .full (Val.encodeLE .w64 (.int .w64 fs.retAddr))
        else
          A.logic.emp) := by
    unfold retAddrRes
    cases hSlot : cc.callerReturnSlot with
    | true =>
        simp only [↓reduceIte]
        exact A.logic.entails_refl _
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact IpmLogic.affine_elim _
  refine A.logic.entails_trans
    (IpmLogic.sepConj_mono_right (M.stateOwn sRet)
      (IpmLogic.sepConj_mono_right (M.leakRes lm trRet)
        (A.logic.sepConj_mono
          (PreservedMap.to_preservedMatch M cc fs sRet)
          (IpmLogic.sepConj_mono_left (post retVals) hRetSlot)))) ?_
  rw [IpmLogic.sepConj_left_comm (M.leakRes lm trRet) (A.logic.pure _)]
  rw [IpmLogic.sepConj_left_comm (M.stateOwn sRet) (A.logic.pure _)]
  apply A.logic.pure_sepConj_elim_left
  intro hPres
  exact A.logic.pure_sepConj_intro_left ⟨hPc, hRets, hPres, hSp, hTls⟩ (A.logic.entails_refl _)

/-- First-class location-kill step on `L1StepRel` (zero machine steps, zero IR ops). -/
theorem l1StepRel_kill {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn) (lm : LeakModel) (cfg : A.CallCfg)
    (cc : CallConv A.Loc) (fs : FrameState A.Loc)
    (locMap : LocMap A.Loc) (savedMap : PreservedMap A.Loc) (retState : SavedLocState)
    (env : List Val) (tr : List (AsmCore.Effect A.DivW)) (s : M.State) (l : A.Loc) :
    A.logic.Entails
      (L1StepRel M lm cfg cc fs locMap savedMap retState env tr s)
      (L1StepRel M lm cfg cc fs (@LocMap.kill A.Loc M.locDecEq locMap l) savedMap retState env tr s) := by
  letI := M.locDecEq
  unfold L1StepRel
  apply A.logic.pure_sepConj_elim_left
  rintro ⟨hMatch, hSp, hTls⟩
  exact A.logic.pure_sepConj_intro_left ⟨LocMap.envMatches_kill hMatch l, hSp, hTls⟩
    (A.logic.entails_refl _)

end ProofLib.V4.L1
