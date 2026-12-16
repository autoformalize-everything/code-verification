/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Linux.Effects
public import AsmCore.Process.Types
public import ProofLib.Core.V4.Core.CallConv
public import ProofLib.Core.V4.Core.IR
public import ProofLib.Core.V4.Shallow.Origins
public import ProofLib.Core.V4.WP.Refinement
public import ProofLib.IPM.Core
import ProofLib.IPM.Memory

/-!
# Shallow User-State Combinators, Stream/FD Models, and Multi-Exit `RegionView` Bridges

- **Layer / Role**: ISA-agnostic shallow verification layer (`ProofLib.Core.V4.Shallow`,
  zero target-ISA imports).
- **Contents**:
  1. **User-chosen shallow state combinators**: `WorldState S`, `ShallowState S Prop_`,
     `interpWorld`, algebraic combinators (`unit`, `prod`, `map`, `withPure`),
     user-state-aware `WorldCallSummary` with framing/application lemmas, `UninitRegion` /
     `uninitRegionState` uninitialized-buffer tracking, and memory/user-state framing lemmas.
  2. **Stream / FD shallow state combinators**: `FdId`, `FdStream`, `FdTable`, `rfl`-framing
     descriptor operations (`setFd`, `openFd`, `closeFd`, `readFd`, `writeFd`, `seekFd`),
     `SyscallTransition`, and soundness bridges to `V4Arch.wpSyscall`.
  3. **Certified multi-exit `RegionView` shallow-lift bridges**: `RegionView`, `RegionPost`,
     `RegionLift`, and total-correctness `RegionLiftTerm` (`regionLiftTerm_then`,
     `regionLiftTerm_then_link`, weakening, user-state framing, well-founded multi-exit loop
     induction, and `wpFn` / `wpFnTerm` lifting).
-/

open AtomSep.IPM
open ProofLib.V4

namespace ProofLib.V4.Shallow

public section

/-! ## 1. User-Chosen Shallow State Record Combinators -/

/-- Combined shallow world state pairing memory (`MemState`) with a user-defined state `S`. -/
structure WorldState (S : Type) where
  mem : MemState
  user : S
  deriving Inhabited

/-- Replace the memory component of a `WorldState`, preserving `user`. -/
@[expose] def WorldState.withMem {S : Type} (w : WorldState S) (mem' : MemState) : WorldState S :=
  { w with mem := mem' }

/-- Replace the user-state component of a `WorldState`, preserving `mem`. -/
@[expose] def WorldState.withUser {S : Type} (w : WorldState S) (u' : S) : WorldState S :=
  { w with user := u' }

/-- Transform the user-state component of a `WorldState`, preserving `mem`. -/
@[expose] def WorldState.mapUser {S T : Type} (w : WorldState S) (f : S → T) : WorldState T :=
  { mem := w.mem, user := f w.user }

theorem WorldState.withMem_mem {S : Type} (w : WorldState S) (m : MemState) :
    (w.withMem m).mem = m := rfl

theorem WorldState.withMem_user {S : Type} (w : WorldState S) (m : MemState) :
    (w.withMem m).user = w.user := rfl

theorem WorldState.withUser_mem {S : Type} (w : WorldState S) (u : S) :
    (w.withUser u).mem = w.mem := rfl

theorem WorldState.withUser_user {S : Type} (w : WorldState S) (u : S) :
    (w.withUser u).user = u := rfl

theorem WorldState.withMem_withMem {S : Type} (w : WorldState S) (m₁ m₂ : MemState) :
    (w.withMem m₁).withMem m₂ = w.withMem m₂ := rfl

theorem WorldState.withUser_withUser {S : Type} (w : WorldState S) (u₁ u₂ : S) :
    (w.withUser u₁).withUser u₂ = w.withUser u₂ := rfl

theorem WorldState.withMem_withUser_comm {S : Type} (w : WorldState S) (m : MemState) (u : S) :
    (w.withMem m).withUser u = (w.withUser u).withMem m := rfl

theorem WorldState.mk_mem {S : Type} (m : MemState) (u : S) :
    (WorldState.mk m u).mem = m := rfl

theorem WorldState.mk_user {S : Type} (m : MemState) (u : S) :
    (WorldState.mk m u).user = u := rfl

/-- Separation-logic interpretation of a user-chosen shallow state `S` into `Prop_`. -/
structure ShallowState (S : Type) (Prop_ : Type) where
  interpState : S → Prop_

/-- Interpret `WorldState S` as `interp w.mem ∗ spec.interpState w.user`. -/
@[expose] def interpWorld {S Prop_ : Type} [L : IpmLogic Prop_]
    (spec : ShallowState S Prop_) (w : WorldState S) : Prop_ :=
  L.sepConj (interp (L := L) w.mem) (spec.interpState w.user)

section
variable {Prop_ : Type} [L : IpmLogic Prop_]

/-- Trivial shallow user state carrying `L.emp`. -/
@[expose] def ShallowState.unit : ShallowState Unit Prop_ where
  interpState := fun _ => L.emp

theorem interpWorld_unit_eq (w : WorldState Unit) :
    interpWorld (L := L) (ShallowState.unit (L := L)) w = interp (L := L) w.mem := by
  simp [interpWorld, ShallowState.unit, L.sepConj_emp]

/-- Separating product of two independent shallow user states. -/
@[expose] def ShallowState.prod {S₁ S₂ : Type}
    (A : ShallowState S₁ Prop_) (B : ShallowState S₂ Prop_) : ShallowState (S₁ × S₂) Prop_ where
  interpState := fun s => L.sepConj (A.interpState s.1) (B.interpState s.2)

theorem interpWorld_prod_eq {S₁ S₂ : Type} (A : ShallowState S₁ Prop_) (B : ShallowState S₂ Prop_)
    (m : MemState) (s₁ : S₁) (s₂ : S₂) :
    interpWorld (L := L) (ShallowState.prod A B) ⟨m, (s₁, s₂)⟩ =
      L.sepConj (interpWorld (L := L) A ⟨m, s₁⟩) (B.interpState s₂) := by
  simp only [interpWorld, ShallowState.prod]
  exact (L.sepConj_assoc _ _ _).symm

/-- Frame `s₂` untouched while updating `(m, s₁)` in a product state. -/
theorem interpWorld_prod_frame_left {S₁ S₂ : Type}
    (A : ShallowState S₁ Prop_) (B : ShallowState S₂ Prop_)
    {m m' : MemState} {s₁ s₁' : S₁} (s₂ : S₂)
    (h : L.Entails (interpWorld (L := L) A ⟨m, s₁⟩) (interpWorld (L := L) A ⟨m', s₁'⟩)) :
    L.Entails (interpWorld (L := L) (ShallowState.prod A B) ⟨m, (s₁, s₂)⟩)
      (interpWorld (L := L) (ShallowState.prod A B) ⟨m', (s₁', s₂)⟩) := by
  rw [interpWorld_prod_eq, interpWorld_prod_eq]
  exact L.sepConj_mono_left (B.interpState s₂) h

/-- Frame `s₁` untouched while updating `(m, s₂)` in a product state. -/
theorem interpWorld_prod_frame_right {S₁ S₂ : Type}
    (A : ShallowState S₁ Prop_) (B : ShallowState S₂ Prop_)
    {m m' : MemState} (s₁ : S₁) {s₂ s₂' : S₂}
    (h : L.Entails (interpWorld (L := L) B ⟨m, s₂⟩) (interpWorld (L := L) B ⟨m', s₂'⟩)) :
    L.Entails (interpWorld (L := L) (ShallowState.prod A B) ⟨m, (s₁, s₂)⟩)
      (interpWorld (L := L) (ShallowState.prod A B) ⟨m', (s₁, s₂')⟩) := by
  simp only [interpWorld, ShallowState.prod]
  rw [L.sepConj_left_comm (interp (L := L) m), L.sepConj_left_comm (interp (L := L) m')]
  exact L.sepConj_mono_right (A.interpState s₁) h

/-- Associativity of `ShallowState.prod` under `interpWorld`. -/
theorem interpWorld_prod_assoc {S₁ S₂ S₃ : Type}
    (A : ShallowState S₁ Prop_) (B : ShallowState S₂ Prop_) (C : ShallowState S₃ Prop_)
    (m : MemState) (s₁ : S₁) (s₂ : S₂) (s₃ : S₃) :
    interpWorld (L := L) (ShallowState.prod (ShallowState.prod A B) C) ⟨m, ((s₁, s₂), s₃)⟩ =
      interpWorld (L := L) (ShallowState.prod A (ShallowState.prod B C)) ⟨m, (s₁, (s₂, s₃))⟩ := by
  simp only [interpWorld, ShallowState.prod]
  rw [L.sepConj_assoc (A.interpState s₁)]

/-- Pull back a `ShallowState` along a state projection `f : T → S`. -/
@[expose] def ShallowState.map {S T : Type}
    (f : T → S) (A : ShallowState S Prop_) : ShallowState T Prop_ where
  interpState := fun t => A.interpState (f t)

theorem interpWorld_map_eq {S T : Type} (f : T → S) (A : ShallowState S Prop_) (w : WorldState T) :
    interpWorld (L := L) (A.map f) w = interpWorld (L := L) A (w.mapUser f) := rfl

/-- Attach a pure invariant `inv : S → Prop` to a `ShallowState`. -/
@[expose] def ShallowState.withPure {S : Type}
    (inv : S → Prop) (A : ShallowState S Prop_) : ShallowState S Prop_ where
  interpState := fun s => L.sepConj (L.pure (inv s)) (A.interpState s)

theorem interpWorld_withPure_intro {S : Type} (inv : S → Prop) (A : ShallowState S Prop_)
    {w : WorldState S} (hinv : inv w.user) :
    L.Entails (interpWorld (L := L) A w) (interpWorld (L := L) (A.withPure inv) w) := by
  simp only [interpWorld, ShallowState.withPure]
  rw [L.sepConj_left_comm (interp (L := L) w.mem)]
  exact L.pure_sepConj_intro_left hinv L.entails_rfl

theorem interpWorld_withPure_elim {S : Type} (inv : S → Prop) (A : ShallowState S Prop_)
    {w : WorldState S} {Q : Prop_}
    (h : inv w.user → L.Entails (interpWorld (L := L) A w) Q) :
    L.Entails (interpWorld (L := L) (A.withPure inv) w) Q := by
  simp only [interpWorld, ShallowState.withPure]
  rw [L.sepConj_left_comm (interp (L := L) w.mem)]
  exact L.pure_sepConj_elim_left h

/-- Lift an entailment on `interp w.mem` to `interpWorld spec w`, framing `w.user` untouched. -/
theorem interpWorld_frame_mem {S : Type} (spec : ShallowState S Prop_) (w : WorldState S)
    {P : Prop_} (h : L.Entails (interp (L := L) w.mem) P) :
    L.Entails (interpWorld (L := L) spec w) (L.sepConj P (spec.interpState w.user)) :=
  L.sepConj_mono_left (spec.interpState w.user) h

/-- Lift a memory-state update entailment directly to `interpWorld spec (w.withMem m')`. -/
theorem interpWorld_frame_mem_update {S : Type} (spec : ShallowState S Prop_) (w : WorldState S)
    {m' : MemState} (h : L.Entails (interp (L := L) w.mem) (interp (L := L) m')) :
    L.Entails (interpWorld (L := L) spec w) (interpWorld (L := L) spec (w.withMem m')) :=
  L.sepConj_mono_left (spec.interpState w.user) h

/-- Lift a user-state entailment directly to `interpWorld spec (w.withUser u')`, framing `w.mem`. -/
theorem interpWorld_frame_user {S : Type} (spec : ShallowState S Prop_) (w : WorldState S)
    {u' : S} (h : L.Entails (spec.interpState w.user) (spec.interpState u')) :
    L.Entails (interpWorld (L := L) spec w) (interpWorld (L := L) spec (w.withUser u')) :=
  L.sepConj_mono_right (interp (L := L) w.mem) h

end

/-! ## 1b. User-State-Aware Call Summaries (`WorldCallSummary`) -/

/-- Origin-generic call summary over `WorldState U`, extending `CallSummary` with explicit
    pre/post user-state arguments `u u' : U`. -/
protected structure WorldCallSummary (U DivW : Type) where
  params : List Bool
  pre : List Val → List Extent → List Bytes → U → Prop
  post : List Val → List Extent → List Bytes → U →
    List Val → List Bytes → List (Origin × Bytes) → U → Prop
  consumed : List Nat := []
  ctDelta : Option (List (AsmCore.Effect DivW)) := none

/-- Project a `WorldCallSummary` at a fixed pre-state `u : U` to a `CallSummary` sharing
    `params`, `consumed`, and `ctDelta` (existentially quantifying `u'` in `post`). -/
@[expose] def WorldCallSummary.toCallSummary {U DivW : Type}
    (S : Shallow.WorldCallSummary U DivW) (u : U) : CallSummary DivW where
  params := S.params
  pre := fun args ext ins => S.pre args ext ins u
  post := fun args ext ins rets outs fresh =>
    ∃ u' : U, S.post args ext ins u rets outs fresh u'
  consumed := S.consumed
  ctDelta := S.ctDelta

/-- Lift a memory-only `CallSummary` into a `WorldCallSummary` preserving `u' = u`. -/
@[expose] def WorldCallSummary.ofCallSummary {U DivW : Type}
    (S : CallSummary DivW) : Shallow.WorldCallSummary U DivW where
  params := S.params
  pre := fun args ext ins _ => S.pre args ext ins
  post := fun args ext ins u rets outs fresh u' =>
    u' = u ∧ S.post args ext ins rets outs fresh
  consumed := S.consumed
  ctDelta := S.ctDelta

/-- Lift a `WorldCallSummary` over `U₁` to `U₁ × U₂`, preserving `u.2` untouched. -/
@[expose] def WorldCallSummary.frameUser {U₁ U₂ DivW : Type}
    (S : Shallow.WorldCallSummary U₁ DivW) : Shallow.WorldCallSummary (U₁ × U₂) DivW where
  params := S.params
  pre := fun args ext ins u => S.pre args ext ins u.1
  post := fun args ext ins u rets outs fresh u' =>
    u'.2 = u.2 ∧ S.post args ext ins u.1 rets outs fresh u'.1
  consumed := S.consumed
  ctDelta := S.ctDelta

/-- Valid instantiation of `S : Shallow.WorldCallSummary U DivW` with slices `σ` in world state `w`. -/
@[expose] def WorldCallSummary.instOk {U DivW : Type}
    (S : Shallow.WorldCallSummary U DivW) (w : WorldState U) (σ : List Slice) : Prop :=
  InstOk w.mem (S.toCallSummary w.user) σ

theorem WorldCallSummary.ofCallSummary_instOk_iff {U DivW : Type}
    (S : CallSummary DivW) (w : WorldState U) (σ : List Slice) :
    (Shallow.WorldCallSummary.ofCallSummary (U := U) S).instOk w σ ↔ InstOk w.mem S σ :=
  Iff.rfl

theorem WorldCallSummary.instOk_of_consumed_nil {U DivW : Type}
    {S : Shallow.WorldCallSummary U DivW} {w : WorldState U} {σ : List Slice}
    (hCons : S.consumed = [])
    (hlen : σ.length = S.params.length)
    (hw : ∀ (k : Nat) (s : Slice), σ[k]? = some s → S.params[k]? = some true → Writable w.mem.origins s)
    (hdisj : ∀ (k l : Nat) (s t : Slice), k < l → σ[k]? = some s → σ[l]? = some t →
      (S.params[k]? = some true ∨ S.params[l]? = some true) →
      s.origin ≠ t.origin ∨ s.off + s.len ≤ t.off ∨ t.off + t.len ≤ s.off) :
    S.instOk w σ :=
  InstOk.of_consumed_nil hCons hlen hw hdisj

theorem WorldCallSummary.instOk_of_mem_eq {U DivW : Type}
    {S : Shallow.WorldCallSummary U DivW} {w₁ w₂ : WorldState U} {σ : List Slice}
    (hmem : w₁.mem = w₂.mem) (h : S.instOk w₁ σ) :
    S.instOk w₂ σ := by
  unfold Shallow.WorldCallSummary.instOk Shallow.WorldCallSummary.toCallSummary InstOk at h ⊢
  rw [← hmem]
  exact h

section WorldCallFraming
variable {Prop_ : Type} [L : IpmLogic Prop_]

/-- General `WorldCallSummary` framing rule: split `interp w.mem` into call slices `P` and
    untouched memory frame `R`, step `(P ∗ spec.interpState w.user)` to `(P' ∗ spec.interpState u')`,
    and reassemble `(P' ∗ R)` into `interp (w.mem.applyCall ...)`. -/
theorem interpWorld_worldCall_step {U DivW : Type} (spec : ShallowState U Prop_)
    (S : Shallow.WorldCallSummary U DivW) (w : WorldState U) (σ : List Slice)
    (outs : List Bytes) (fresh : List (Origin × Bytes)) (u' : U)
    {P P' R : Prop_}
    (hSplit : L.Entails (interp (L := L) w.mem) (L.sepConj P R))
    (hCall : L.Entails (L.sepConj P (spec.interpState w.user)) (L.sepConj P' (spec.interpState u')))
    (hRejoin : L.Entails (L.sepConj P' R)
      (interp (L := L) (w.mem.applyCall S.params σ outs S.consumed fresh))) :
    L.Entails (interpWorld (L := L) spec w)
      (interpWorld (L := L) spec ⟨w.mem.applyCall S.params σ outs S.consumed fresh, u'⟩) := by
  simp only [interpWorld]
  refine L.entails_trans (IpmLogic.sepConj_mono_left _ hSplit) ?_
  rw [IpmLogic.sepConj_right_comm P R (spec.interpState w.user)]
  refine L.entails_trans (IpmLogic.sepConj_mono_left R hCall) ?_
  rw [IpmLogic.sepConj_right_comm P' (spec.interpState u') R]
  exact IpmLogic.sepConj_mono_left (spec.interpState u') hRejoin

/-- Wand-based `WorldCallSummary` framing rule: when focusing memory yields call slices `P` and
    a restoration wand `P' -∗ interp (w.mem.applyCall ...)`, combine with a user-state call step
    to obtain `interpWorld spec ⟨w.mem.applyCall ..., u'⟩`. -/
theorem interpWorld_worldCall_wand_step {U DivW : Type} (spec : ShallowState U Prop_)
    (S : Shallow.WorldCallSummary U DivW) (w : WorldState U) (σ : List Slice)
    (outs : List Bytes) (fresh : List (Origin × Bytes)) (u' : U)
    {P P' : Prop_}
    (hFocus : L.Entails (interp (L := L) w.mem)
      (L.sepConj P (L.sepImp P'
        (interp (L := L) (w.mem.applyCall S.params σ outs S.consumed fresh)))))
    (hCall : L.Entails (L.sepConj P (spec.interpState w.user)) (L.sepConj P' (spec.interpState u'))) :
    L.Entails (interpWorld (L := L) spec w)
      (interpWorld (L := L) spec ⟨w.mem.applyCall S.params σ outs S.consumed fresh, u'⟩) :=
  interpWorld_worldCall_step spec S w σ outs fresh u' hFocus hCall (IpmLogic.sepImp_mp_symm _ _)

/-- Framing theorem for a single-mutable-slice `WorldCallSummary` (`params = [true]`,
    `consumed = []`): extracts the mutable slice alongside `spec.interpState w.user` from
    `interpWorld spec w` and returns a restoration wand reassembling
    `interpWorld spec ⟨w.mem.applyCall S.params [sMut] [newBs] S.consumed [], u'⟩`. -/
theorem interpWorld_worldCall_mut1_frame_of_instOk {U DivW : Type}
    (spec : ShallowState U Prop_) {S : Shallow.WorldCallSummary U DivW} {w : WorldState U}
    {addrMut : BitVec 64} {nMut : Nat} {sMut : Slice}
    (hparams : S.params = [true]) (hcons : S.consumed = [])
    (hinst : S.instOk w [sMut])
    (hresMut : Resolves w.mem.origins addrMut nMut sMut)
    (hws : w.mem.WellSized) :
    L.Entails (interpWorld (L := L) spec w)
      (L.sepConj (L.sepConj (L.ptsTo addrMut .full (w.mem.readSlice sMut)) (spec.interpState w.user))
        (L.sepForallT fun newBs : Bytes =>
          L.sepForallT fun u' : U =>
            L.sepImp (L.pure (newBs.length = nMut))
              (L.sepImp (L.sepConj (L.ptsTo addrMut .full newBs) (spec.interpState u'))
                (interpWorld (L := L) spec
                  ⟨w.mem.applyCall S.params [sMut] [newBs] S.consumed [], u'⟩)))) := by
  have hwMut : Writable w.mem.origins sMut :=
    hinst.2.1 0 sMut rfl (by simp [Shallow.WorldCallSummary.toCallSummary, hparams])
  have hfocus := interp_focus_write (L := L) hwMut hresMut hws
  simp only [interpWorld]
  refine L.entails_trans (IpmLogic.sepConj_mono_left _ hfocus) ?_
  rw [IpmLogic.sepConj_right_comm]
  refine IpmLogic.sepConj_mono_right _ ?_
  apply L.sepForallT_intro; intro newBs
  apply L.sepForallT_intro; intro u'
  apply L.sepImp_intro
  rw [L.sepConj_comm]
  refine L.pure_sepConj_elim_left fun hlen => ?_
  apply L.sepImp_intro
  have hinstW :
      L.Entails
        (L.sepForallT fun bs' : Bytes =>
          L.sepImp (L.pure (bs'.length = nMut))
            (L.sepImp (L.ptsTo addrMut .full bs') (interp (L := L) (w.mem.writeSlice sMut bs'))))
        (L.sepImp (L.ptsTo addrMut .full newBs) (interp (L := L) (w.mem.writeSlice sMut newBs))) := by
    refine L.entails_trans (L.sepForallT_elim _ newBs) ?_
    refine L.entails_trans (L.pure_sepConj_intro_left hlen (L.entails_refl _)) ?_
    rw [L.sepConj_comm]
    exact IpmLogic.sepImp_mp _ _
  refine L.entails_trans (IpmLogic.sepConj_mono_left _ hinstW) ?_
  rw [← L.sepConj_assoc, hparams, hcons]
  exact IpmLogic.sepConj_mono_left _ (IpmLogic.sepImp_mp _ _)

/-- Direct application of a single-mutable-slice `WorldCallSummary` (`params = [true]`,
    `consumed = []`) to `interpWorld spec w`. -/
theorem interpWorld_worldCall_mut1_apply_of_instOk {U DivW : Type}
    (spec : ShallowState U Prop_) {S : Shallow.WorldCallSummary U DivW} {w : WorldState U}
    {addrMut : BitVec 64} {nMut : Nat} {sMut : Slice} {newBs : Bytes} {u' : U}
    (hparams : S.params = [true]) (hcons : S.consumed = [])
    (hinst : S.instOk w [sMut])
    (hresMut : Resolves w.mem.origins addrMut nMut sMut)
    (hws : w.mem.WellSized) (hlen : newBs.length = nMut)
    (hCall : L.Entails
      (L.sepConj (L.ptsTo addrMut .full (w.mem.readSlice sMut)) (spec.interpState w.user))
      (L.sepConj (L.ptsTo addrMut .full newBs) (spec.interpState u'))) :
    L.Entails (interpWorld (L := L) spec w)
      (interpWorld (L := L) spec
        ⟨w.mem.applyCall S.params [sMut] [newBs] S.consumed [], u'⟩) := by
  refine L.entails_trans
    (interpWorld_worldCall_mut1_frame_of_instOk spec hparams hcons hinst hresMut hws) ?_
  have hwand :
      L.Entails
        (L.sepForallT fun bs' : Bytes =>
          L.sepForallT fun u'' : U =>
            L.sepImp (L.pure (bs'.length = nMut))
              (L.sepImp (L.sepConj (L.ptsTo addrMut .full bs') (spec.interpState u''))
                (interpWorld (L := L) spec
                  ⟨w.mem.applyCall S.params [sMut] [bs'] S.consumed [], u''⟩)))
        (L.sepImp (L.sepConj (L.ptsTo addrMut .full newBs) (spec.interpState u'))
          (interpWorld (L := L) spec
            ⟨w.mem.applyCall S.params [sMut] [newBs] S.consumed [], u'⟩)) := by
    refine L.entails_trans (L.sepForallT_elim _ newBs) ?_
    refine L.entails_trans (L.sepForallT_elim _ u') ?_
    refine L.entails_trans (L.pure_sepConj_intro_left hlen (L.entails_refl _)) ?_
    rw [L.sepConj_comm]
    exact IpmLogic.sepImp_mp _ _
  exact L.entails_trans (L.sepConj_mono hCall hwand) (IpmLogic.sepImp_mp_symm _ _)

/-- Framing theorem for a mutable + read-only `WorldCallSummary` (`params = [true, false]`,
    `consumed = []`): extracts both slices alongside `spec.interpState w.user` from
    `interpWorld spec w` and returns a restoration wand reassembling
    `interpWorld spec ⟨w.mem.applyCall S.params [sMut, sRo] [newBs, []] S.consumed [], u'⟩`. -/
theorem interpWorld_worldCall_write_frame_of_instOk {U DivW : Type}
    (spec : ShallowState U Prop_) {S : Shallow.WorldCallSummary U DivW} {w : WorldState U}
    {addrMut addrRo : BitVec 64} {nMut nRo : Nat} {sMut sRo : Slice} {oRo : Origin}
    (hparams : S.params = [true, false]) (hcons : S.consumed = [])
    (hinst : S.instOk w [sMut, sRo])
    (hresMut : Resolves w.mem.origins addrMut nMut sMut)
    (hoRo : w.mem.origins[sRo.origin]? = some (some oRo))
    (hresRo : Resolves w.mem.origins addrRo nRo sRo)
    (hws : w.mem.WellSized) :
    L.Entails (interpWorld (L := L) spec w)
      (L.sepConj
        (L.sepConj (L.ptsTo addrMut .full (w.mem.readSlice sMut))
          (L.sepConj (L.ptsTo addrRo oRo.kind.dq (w.mem.readSlice sRo))
            (spec.interpState w.user)))
        (L.sepForallT fun newBs : Bytes =>
          L.sepForallT fun u' : U =>
            L.sepImp (L.pure (newBs.length = nMut))
              (L.sepImp
                (L.sepConj (L.ptsTo addrMut .full newBs)
                  (L.sepConj (L.ptsTo addrRo oRo.kind.dq (w.mem.readSlice sRo))
                    (spec.interpState u')))
                (interpWorld (L := L) spec
                  ⟨w.mem.applyCall S.params [sMut, sRo] [newBs, []] S.consumed [], u'⟩)))) := by
  have hmemFrame := interp_call_write_frame_of_instOk (L := L)
    (S := S.toCallSummary w.user) hparams hinst hresMut hoRo hresRo hws
  simp only [interpWorld]
  refine L.entails_trans (IpmLogic.sepConj_mono_left _ hmemFrame) ?_
  have hrearr : ∀ M R W U₀ : Prop_,
      L.sepConj (L.sepConj M (L.sepConj R W)) U₀ =
        L.sepConj (L.sepConj M (L.sepConj R U₀)) W := by
    intro M R W U₀
    simp only [L.sepConj_assoc]
    rw [L.sepConj_comm W U₀]
  rw [hrearr]
  refine IpmLogic.sepConj_mono_right _ ?_
  apply L.sepForallT_intro; intro newBs
  apply L.sepForallT_intro; intro u'
  apply L.sepImp_intro
  rw [L.sepConj_comm]
  refine L.pure_sepConj_elim_left fun hlen => ?_
  apply L.sepImp_intro
  have hinstW :
      L.Entails
        (L.sepForallT fun bs' : Bytes =>
          L.sepImp (L.pure (bs'.length = nMut))
            (L.sepImp (L.ptsTo addrMut .full bs')
              (L.sepImp (L.ptsTo addrRo oRo.kind.dq (w.mem.readSlice sRo))
                (interp (L := L)
                  (w.mem.applyCall (S.toCallSummary w.user).params [sMut, sRo] [bs', []] [] [])))))
        (L.sepImp (L.ptsTo addrMut .full newBs)
          (L.sepImp (L.ptsTo addrRo oRo.kind.dq (w.mem.readSlice sRo))
            (interp (L := L)
              (w.mem.applyCall S.params [sMut, sRo] [newBs, []] [] [])))) := by
    refine L.entails_trans (L.sepForallT_elim _ newBs) ?_
    refine L.entails_trans (L.pure_sepConj_intro_left hlen (L.entails_refl _)) ?_
    rw [L.sepConj_comm]
    exact IpmLogic.sepImp_mp _ _
  refine L.entails_trans (IpmLogic.sepConj_mono_left _ hinstW) ?_
  have hstep : ∀ W M' R U' : Prop_,
      L.sepConj W (L.sepConj M' (L.sepConj R U')) =
        L.sepConj (L.sepConj (L.sepConj W M') R) U' := by
    intro W M' R U'
    simp only [L.sepConj_assoc]
  rw [hstep, hcons]
  refine IpmLogic.sepConj_mono_left _ ?_
  exact L.entails_trans (IpmLogic.sepConj_mono_left _ (IpmLogic.sepImp_mp _ _)) (IpmLogic.sepImp_mp _ _)

/-- Direct application of a mutable + read-only `WorldCallSummary` (`params = [true, false]`,
    `consumed = []`) to `interpWorld spec w`. -/
theorem interpWorld_worldCall_write_apply_of_instOk {U DivW : Type}
    (spec : ShallowState U Prop_) {S : Shallow.WorldCallSummary U DivW} {w : WorldState U}
    {addrMut addrRo : BitVec 64} {nMut nRo : Nat} {sMut sRo : Slice} {oRo : Origin}
    {newBs : Bytes} {u' : U}
    (hparams : S.params = [true, false]) (hcons : S.consumed = [])
    (hinst : S.instOk w [sMut, sRo])
    (hresMut : Resolves w.mem.origins addrMut nMut sMut)
    (hoRo : w.mem.origins[sRo.origin]? = some (some oRo))
    (hresRo : Resolves w.mem.origins addrRo nRo sRo)
    (hws : w.mem.WellSized) (hlen : newBs.length = nMut)
    (hCall : L.Entails
      (L.sepConj (L.ptsTo addrMut .full (w.mem.readSlice sMut))
        (L.sepConj (L.ptsTo addrRo oRo.kind.dq (w.mem.readSlice sRo))
          (spec.interpState w.user)))
      (L.sepConj (L.ptsTo addrMut .full newBs)
        (L.sepConj (L.ptsTo addrRo oRo.kind.dq (w.mem.readSlice sRo))
          (spec.interpState u')))) :
    L.Entails (interpWorld (L := L) spec w)
      (interpWorld (L := L) spec
        ⟨w.mem.applyCall S.params [sMut, sRo] [newBs, []] S.consumed [], u'⟩) := by
  refine L.entails_trans
    (interpWorld_worldCall_write_frame_of_instOk spec hparams hcons hinst hresMut hoRo hresRo hws) ?_
  have hwand :
      L.Entails
        (L.sepForallT fun bs' : Bytes =>
          L.sepForallT fun u'' : U =>
            L.sepImp (L.pure (bs'.length = nMut))
              (L.sepImp
                (L.sepConj (L.ptsTo addrMut .full bs')
                  (L.sepConj (L.ptsTo addrRo oRo.kind.dq (w.mem.readSlice sRo))
                    (spec.interpState u'')))
                (interpWorld (L := L) spec
                  ⟨w.mem.applyCall S.params [sMut, sRo] [bs', []] S.consumed [], u''⟩)))
        (L.sepImp
          (L.sepConj (L.ptsTo addrMut .full newBs)
            (L.sepConj (L.ptsTo addrRo oRo.kind.dq (w.mem.readSlice sRo))
              (spec.interpState u')))
          (interpWorld (L := L) spec
            ⟨w.mem.applyCall S.params [sMut, sRo] [newBs, []] S.consumed [], u'⟩)) := by
    refine L.entails_trans (L.sepForallT_elim _ newBs) ?_
    refine L.entails_trans (L.sepForallT_elim _ u') ?_
    refine L.entails_trans (L.pure_sepConj_intro_left hlen (L.entails_refl _)) ?_
    rw [L.sepConj_comm]
    exact IpmLogic.sepImp_mp _ _
  exact L.entails_trans (L.sepConj_mono hCall hwand) (IpmLogic.sepImp_mp_symm _ _)

end WorldCallFraming

/-! ## 1c. Uninitialized Memory Region Shallow State (`UninitRegion`) -/

/-- Contiguous uninitialized memory region `[base, base + len)` tracked as shallow user state
    interpreted via `L.ptsToUninit`. -/
structure UninitRegion where
  base : BitVec 64
  len : Nat
  deriving Repr, Inhabited

@[expose] section
deriving instance DecidableEq for UninitRegion
end

/-- Empty uninitialized region at `base`. -/
@[expose] def UninitRegion.empty (base : BitVec 64) : UninitRegion :=
  ⟨base, 0⟩

/-- Advance the start of an `UninitRegion` by `k` bytes, shrinking its remaining length. -/
@[expose] def UninitRegion.advance (u : UninitRegion) (k : Nat) : UninitRegion :=
  ⟨u.base + BitVec.ofNat 64 k, u.len - k⟩

/-- Shallow user state interpreting `u : UninitRegion` as `L.ptsToUninit u.base u.len`. -/
@[expose] def uninitRegionState {Prop_ : Type} [L : IpmLogic Prop_] :
    ShallowState UninitRegion Prop_ where
  interpState := fun u => L.ptsToUninit u.base u.len

section UninitRegionLemmas
variable {Prop_ : Type} [L : IpmLogic Prop_]

theorem uninitRegionState_empty_eq (base : BitVec 64) :
    (uninitRegionState (L := L)).interpState (UninitRegion.empty base) = L.emp :=
  L.ptsToUninit_zero base

theorem interpWorld_uninitRegion_empty_eq (m : MemState) (base : BitVec 64) :
    interpWorld (L := L) (uninitRegionState (L := L)) ⟨m, UninitRegion.empty base⟩ =
      interp (L := L) m := by
  simp [interpWorld, uninitRegionState, UninitRegion.empty, L.ptsToUninit_zero, IpmLogic.sepConj_emp]

/-- Split off a `k`-byte uninitialized prefix from `u : UninitRegion`, leaving `u.advance k`. -/
theorem uninitRegion_split (u : UninitRegion) {k : Nat} (hle : k ≤ u.len) :
    L.Entails ((uninitRegionState (L := L)).interpState u)
      (L.sepConj (L.ptsToUninit u.base k)
        ((uninitRegionState (L := L)).interpState (u.advance k))) :=
  AtomSep.IPM.ptsToUninit_slice0 (L := L) k hle

/-- Merge an adjacent `k`-byte uninitialized prefix back onto an `UninitRegion`. -/
theorem uninitRegion_merge (base : BitVec 64) (k rem : Nat) :
    L.Entails
      (L.sepConj (L.ptsToUninit base k)
        ((uninitRegionState (L := L)).interpState ⟨base + BitVec.ofNat 64 k, rem⟩))
      ((uninitRegionState (L := L)).interpState ⟨base, k + rem⟩) :=
  AtomSep.IPM.ptsToUninit_merge (L := L)

/-- Merge an adjacent `k`-byte uninitialized prefix onto `u : UninitRegion` with explicit address
    equality `u.base = base + k`. -/
theorem uninitRegion_merge_at {base : BitVec 64} {k : Nat} {u : UninitRegion}
    (haddr : u.base = base + BitVec.ofNat 64 k) :
    L.Entails
      (L.sepConj (L.ptsToUninit base k) ((uninitRegionState (L := L)).interpState u))
      ((uninitRegionState (L := L)).interpState ⟨base, k + u.len⟩) :=
  AtomSep.IPM.ptsToUninit_merge_at (L := L) haddr

/-- Materialize an entire `w.user : UninitRegion` into a fresh `.mut` origin in `w.mem` under any
    `ElimUninit` goal `Q`. -/
theorem interpWorld_uninitRegion_materialize {Q : Prop_} [ElimUninit (L := L) Q]
    (w : WorldState UninitRegion) (F : Prop_)
    (hCont : ∀ bs : Bytes, bs.length = w.user.len →
      L.Entails
        (L.sepConj (interp (L := L) (w.mem.alloc ⟨.mut, ⟨w.user.base, w.user.len⟩⟩ bs).1) F)
        Q) :
    L.Entails (L.sepConj (interpWorld (L := L) (uninitRegionState (L := L)) w) F) Q := by
  simp only [interpWorld, uninitRegionState]
  rw [L.sepConj_assoc, IpmLogic.sepConj_left_comm (interp (L := L) w.mem)]
  refine ElimUninit.elim_uninit w.user.base w.user.len (L.sepConj (interp (L := L) w.mem) F) ?_
  intro bs hlen
  rw [IpmLogic.sepConj_left_comm (L.ptsTo w.user.base .full bs), ← L.sepConj_assoc]
  exact L.entails_trans (IpmLogic.sepConj_mono_left F (interp_alloc (L := L) w.mem
    ⟨.mut, ⟨w.user.base, w.user.len⟩⟩ bs)) (hCont bs hlen)

/-- Materialize the first `k ≤ w.user.len` bytes of `w.user : UninitRegion` into a fresh `.mut`
    origin in `w.mem` and advance `w.user` to `w.user.advance k` under any `ElimUninit` goal `Q`. -/
theorem interpWorld_uninitRegion_materialize_prefix {Q : Prop_} [ElimUninit (L := L) Q]
    (w : WorldState UninitRegion) (F : Prop_) {k : Nat} (hle : k ≤ w.user.len)
    (hCont : ∀ bs : Bytes, bs.length = k →
      L.Entails
        (L.sepConj
          (interpWorld (L := L) (uninitRegionState (L := L))
            ⟨(w.mem.alloc ⟨.mut, ⟨w.user.base, k⟩⟩ bs).1, w.user.advance k⟩)
          F)
        Q) :
    L.Entails (L.sepConj (interpWorld (L := L) (uninitRegionState (L := L)) w) F) Q := by
  simp only [interpWorld]
  refine L.entails_trans
    (IpmLogic.sepConj_mono_left F
      (IpmLogic.sepConj_mono_right (interp (L := L) w.mem) (uninitRegion_split (L := L) w.user hle)))
    ?_
  rw [IpmLogic.sepConj_left_comm (interp (L := L) w.mem), L.sepConj_assoc]
  refine ElimUninit.elim_uninit w.user.base k
    (L.sepConj (L.sepConj (interp (L := L) w.mem) ((uninitRegionState (L := L)).interpState (w.user.advance k))) F)
    ?_
  intro bs hlen
  rw [← L.sepConj_assoc, IpmLogic.sepConj_left_comm (L.ptsTo w.user.base .full bs), ← L.sepConj_assoc]
  refine L.entails_trans
    (IpmLogic.sepConj_mono_left F
      (IpmLogic.sepConj_mono_left ((uninitRegionState (L := L)).interpState (w.user.advance k))
        (interp_alloc (L := L) w.mem ⟨.mut, ⟨w.user.base, k⟩⟩ bs)))
    ?_
  exact hCont bs hlen

/-- Materialize the `UninitRegion` component of `WorldState (U × UninitRegion)` into a fresh `.mut`
    origin in `w.mem`, framing `w.user.1` under `specU` and any `ElimUninit` goal `Q`. -/
theorem interpWorld_prod_uninitRegion_materialize {U : Type} (specU : ShallowState U Prop_)
    {Q : Prop_} [ElimUninit (L := L) Q]
    (w : WorldState (U × UninitRegion)) (F : Prop_)
    (hCont : ∀ bs : Bytes, bs.length = w.user.2.len →
      L.Entails
        (L.sepConj
          (interpWorld (L := L) specU
            ⟨(w.mem.alloc ⟨.mut, ⟨w.user.2.base, w.user.2.len⟩⟩ bs).1, w.user.1⟩)
          F)
        Q) :
    L.Entails
      (L.sepConj
        (interpWorld (L := L) (ShallowState.prod specU (uninitRegionState (L := L))) w) F) Q := by
  rw [show w = ⟨w.mem, (w.user.1, w.user.2)⟩ from rfl, interpWorld_prod_eq,
      L.sepConj_comm (interpWorld (L := L) specU ⟨w.mem, w.user.1⟩), L.sepConj_assoc]
  refine ElimUninit.elim_uninit w.user.2.base w.user.2.len
    (L.sepConj (interpWorld (L := L) specU ⟨w.mem, w.user.1⟩) F) ?_
  intro bs hlen
  simp only [interpWorld]
  rw [← L.sepConj_assoc, IpmLogic.sepConj_left_comm (L.ptsTo w.user.2.base .full bs),
      ← L.sepConj_assoc]
  refine L.entails_trans
    (IpmLogic.sepConj_mono_left F
      (IpmLogic.sepConj_mono_left (specU.interpState w.user.1)
        (interp_alloc (L := L) w.mem ⟨.mut, ⟨w.user.2.base, w.user.2.len⟩⟩ bs)))
    ?_
  exact hCont bs hlen

/-- Materialize a `k`-byte prefix of the `UninitRegion` component of `WorldState (U × UninitRegion)`
    into a fresh `.mut` origin in `w.mem`, framing `w.user.1` untouched under any `ElimUninit` goal. -/
theorem interpWorld_prod_uninitRegion_materialize_prefix {U : Type} (specU : ShallowState U Prop_)
    {Q : Prop_} [ElimUninit (L := L) Q]
    (w : WorldState (U × UninitRegion)) (F : Prop_) {k : Nat} (hle : k ≤ w.user.2.len)
    (hCont : ∀ bs : Bytes, bs.length = k →
      L.Entails
        (L.sepConj
          (interpWorld (L := L) (ShallowState.prod specU (uninitRegionState (L := L)))
            ⟨(w.mem.alloc ⟨.mut, ⟨w.user.2.base, k⟩⟩ bs).1, (w.user.1, w.user.2.advance k)⟩)
          F)
        Q) :
    L.Entails
      (L.sepConj
        (interpWorld (L := L) (ShallowState.prod specU (uninitRegionState (L := L))) w) F) Q := by
  rw [show w = ⟨w.mem, (w.user.1, w.user.2)⟩ from rfl, interpWorld_prod_eq]
  refine L.entails_trans
    (IpmLogic.sepConj_mono_left F
      (IpmLogic.sepConj_mono_right (interpWorld (L := L) specU ⟨w.mem, w.user.1⟩)
        (uninitRegion_split (L := L) w.user.2 hle)))
    ?_
  rw [IpmLogic.sepConj_left_comm (interpWorld (L := L) specU ⟨w.mem, w.user.1⟩), L.sepConj_assoc]
  refine ElimUninit.elim_uninit w.user.2.base k
    (L.sepConj
      (L.sepConj (interpWorld (L := L) specU ⟨w.mem, w.user.1⟩)
        ((uninitRegionState (L := L)).interpState (w.user.2.advance k)))
      F) ?_
  intro bs hlen
  simp only [interpWorld]
  rw [← L.sepConj_assoc, IpmLogic.sepConj_left_comm (L.ptsTo w.user.2.base .full bs),
      ← L.sepConj_assoc,
      IpmLogic.sepConj_right_comm (interp (L := L) w.mem) (specU.interpState w.user.1)
        (L.ptsTo w.user.2.base .full bs)]
  refine L.entails_trans
    (IpmLogic.sepConj_mono_left F
      (IpmLogic.sepConj_mono_left ((uninitRegionState (L := L)).interpState (w.user.2.advance k))
        (IpmLogic.sepConj_mono_left (specU.interpState w.user.1)
          (interp_alloc (L := L) w.mem ⟨.mut, ⟨w.user.2.base, k⟩⟩ bs))))
    ?_
  rw [L.sepConj_assoc (interp (L := L) _)]
  exact hCont bs hlen

/-- Reclaim a live `.mut` origin `oid` in `st` via `L.bupd` into `UninitRegion ⟨o.ext.base, o.ext.len⟩`
    while tombstoning `oid`. -/
theorem interp_reclaim_origin_to_uninit {st : MemState} {oid : OriginId} {o : Origin}
    (ho : st.origins[oid]? = some (some o)) (hmut : o.kind = .mut) (hws : st.WellSized) :
    L.Entails (interp (L := L) st)
      (L.bupd (interpWorld (L := L) (uninitRegionState (L := L))
        ⟨st.free oid, ⟨o.ext.base, o.ext.len⟩⟩)) := by
  have hlen : (st.bytes oid).length = o.ext.len := hws oid o ho
  rw [interp_free_eq ho, hmut]
  refine L.entails_trans
    (IpmLogic.sepConj_mono_left (interp (L := L) (st.free oid))
      (L.ptsTo_uninit_of_full o.ext.base (st.bytes oid)))
    ?_
  rw [hlen]
  refine L.entails_trans (L.bupd_frame_r _ _) ?_
  apply L.bupd_mono
  rw [L.sepConj_comm]
  exact L.entails_refl _

/-- Reclaim a live `.mut` origin `oid` adjacent before `w.user : UninitRegion` via `L.bupd`,
    tombstoning `oid` and prepending `[o.ext.base, o.ext.base + o.ext.len)` onto `w.user`. -/
theorem interpWorld_reclaim_origin_prepend_uninit {w : WorldState UninitRegion}
    {oid : OriginId} {o : Origin}
    (ho : w.mem.origins[oid]? = some (some o)) (hmut : o.kind = .mut) (hws : w.mem.WellSized)
    (hadj : w.user.base = o.ext.base + BitVec.ofNat 64 o.ext.len) :
    L.Entails (interpWorld (L := L) (uninitRegionState (L := L)) w)
      (L.bupd (interpWorld (L := L) (uninitRegionState (L := L))
        ⟨w.mem.free oid, ⟨o.ext.base, o.ext.len + w.user.len⟩⟩)) := by
  have hlen : (w.mem.bytes oid).length = o.ext.len := hws oid o ho
  simp only [interpWorld]
  rw [interp_free_eq ho, hmut, L.sepConj_assoc]
  refine L.entails_trans
    (IpmLogic.sepConj_mono_left _ (L.ptsTo_uninit_of_full o.ext.base (w.mem.bytes oid))) ?_
  rw [hlen]
  refine L.entails_trans (L.bupd_frame_r _ _) ?_
  apply L.bupd_mono
  rw [IpmLogic.sepConj_left_comm (L.ptsToUninit o.ext.base o.ext.len)]
  exact IpmLogic.sepConj_mono_right (interp (L := L) (w.mem.free oid))
    (uninitRegion_merge_at (L := L) hadj)

/-- `ElimBupd`-absorbing version of `interpWorld_reclaim_origin_prepend_uninit` under frame `F`. -/
theorem interpWorld_reclaim_origin_prepend_uninit_elim {Q : Prop_} [ElimBupd (L := L) Q]
    {w : WorldState UninitRegion} (F : Prop_) {oid : OriginId} {o : Origin}
    (ho : w.mem.origins[oid]? = some (some o)) (hmut : o.kind = .mut) (hws : w.mem.WellSized)
    (hadj : w.user.base = o.ext.base + BitVec.ofNat 64 o.ext.len)
    (hCont : L.Entails
      (L.sepConj
        (interpWorld (L := L) (uninitRegionState (L := L))
          ⟨w.mem.free oid, ⟨o.ext.base, o.ext.len + w.user.len⟩⟩)
        F)
      Q) :
    L.Entails (L.sepConj (interpWorld (L := L) (uninitRegionState (L := L)) w) F) Q := by
  refine L.entails_trans
    (IpmLogic.sepConj_mono_left F (interpWorld_reclaim_origin_prepend_uninit ho hmut hws hadj)) ?_
  exact L.entails_trans (L.bupd_frame_r _ F) (L.entails_trans (L.bupd_mono hCont) ElimBupd.elim_bupd)

/-- Reclaim a live `.mut` origin `oid` adjacent before the `UninitRegion` component of
    `WorldState (U × UninitRegion)`, framing `w.user.1` untouched under any `ElimBupd` goal `Q`. -/
theorem interpWorld_prod_uninitRegion_reclaim_prepend_elim {U : Type}
    (specU : ShallowState U Prop_) {Q : Prop_} [ElimBupd (L := L) Q]
    {w : WorldState (U × UninitRegion)} (F : Prop_) {oid : OriginId} {o : Origin}
    (ho : w.mem.origins[oid]? = some (some o)) (hmut : o.kind = .mut) (hws : w.mem.WellSized)
    (hadj : w.user.2.base = o.ext.base + BitVec.ofNat 64 o.ext.len)
    (hCont : L.Entails
      (L.sepConj
        (interpWorld (L := L) (ShallowState.prod specU (uninitRegionState (L := L)))
          ⟨w.mem.free oid, (w.user.1, ⟨o.ext.base, o.ext.len + w.user.2.len⟩)⟩)
        F)
      Q) :
    L.Entails
      (L.sepConj
        (interpWorld (L := L) (ShallowState.prod specU (uninitRegionState (L := L))) w) F) Q := by
  simp only [interpWorld, ShallowState.prod]
  rw [L.sepConj_comm (specU.interpState w.user.1), ← L.sepConj_assoc (interp (L := L) w.mem),
      L.sepConj_assoc]
  refine interpWorld_reclaim_origin_prepend_uninit_elim (L := L)
    (w := ⟨w.mem, w.user.2⟩) (F := L.sepConj (specU.interpState w.user.1) F)
    ho hmut hws hadj ?_
  simp only [interpWorld]
  rw [← L.sepConj_assoc, L.sepConj_assoc (interp (L := L) (w.mem.free oid)),
      L.sepConj_comm ((uninitRegionState (L := L)).interpState _)]
  exact hCont

end UninitRegionLemmas

/-! ## 2. Stream / FD Shallow State Combinators for Syscalls -/

/-- Linux file descriptor identifier (32-bit integer). -/
abbrev FdId := BitVec 32

/-- Logical byte-stream state for a single open or closed file descriptor. -/
structure FdStream where
  pos : Nat
  buf : Bytes
  closed : Bool
  readable : Bool
  writable : Bool
  deriving Repr, Inhabited

@[expose] section
deriving instance DecidableEq for FdStream
end

/-- Functional descriptor table mapping `FdId` to optional stream state. -/
abbrev FdTable := FdId → Option FdStream

/-- Read up to `count` bytes from an open, readable `FdStream`, advancing `pos`. -/
@[expose] def FdStream.readChunk (s : FdStream) (count : Nat) : FdStream × Bytes :=
  if s.closed || !s.readable then (s, [])
  else
    let n := min count (s.buf.length - s.pos)
    ({ s with pos := s.pos + n }, (s.buf.drop s.pos).take n)

/-- Write or append `data` at `s.pos` on an open, writable `FdStream`, zero-padding if
`s.pos > s.buf.length`, and advancing `pos` by `data.length`. -/
@[expose] def FdStream.writeChunk (s : FdStream) (data : Bytes) : FdStream × Nat :=
  if s.closed || !s.writable then (s, 0)
  else
    let pad := List.replicate (s.pos - s.buf.length) 0#8
    let newBuf := s.buf.take s.pos ++ pad ++ data ++ s.buf.drop (s.pos + data.length)
    ({ s with pos := s.pos + data.length, buf := newBuf }, data.length)

/-- Point-update `fd` in `tbl`. Distinct literal `FdId`s reduce to `tbl id` by `rfl`. -/
@[expose] def FdTable.setFd (tbl : FdTable) (fd : FdId) (st : Option FdStream) : FdTable :=
  fun id => if id == fd then st else tbl id

/-- Open descriptor `fd` with stream `s`. Preserves distinct literal FDs by `rfl`. -/
@[expose] def FdTable.openFd (tbl : FdTable) (fd : FdId) (s : FdStream) : FdTable :=
  tbl.setFd fd (some s)

/-- Mark `fd` closed while retaining its buffer and offset. Preserves other FDs by `rfl`. -/
@[expose] def FdTable.closeFd (tbl : FdTable) (fd : FdId) : FdTable :=
  tbl.setFd fd ((tbl fd).map fun s => { s with closed := true })

/-- Read `min count (buf.length - pos)` bytes from `fd` and advance `pos`. Preserves other FDs by `rfl`. -/
@[expose] def FdTable.readFd (tbl : FdTable) (fd : FdId) (count : Nat) : FdTable × Bytes :=
  let res := (tbl fd).map fun s => s.readChunk count
  (tbl.setFd fd (res.map Prod.fst), (res.map Prod.snd).getD [])

/-- Write or append `data` at `pos` on `fd` and advance `pos`. Preserves other FDs by `rfl`. -/
@[expose] def FdTable.writeFd (tbl : FdTable) (fd : FdId) (data : Bytes) : FdTable × Nat :=
  let res := (tbl fd).map fun s => s.writeChunk data
  (tbl.setFd fd (res.map Prod.fst), (res.map Prod.snd).getD 0)

/-- Seek descriptor `fd` to `newPos` if present and open. Preserves other FDs by `rfl`. -/
@[expose] def FdTable.seekFd (tbl : FdTable) (fd : FdId) (newPos : Nat) : FdTable :=
  tbl.setFd fd ((tbl fd).map fun s => if s.closed then s else { s with pos := newPos })

theorem setFd_eq (tbl : FdTable) (fd : FdId) (st : Option FdStream) :
    (tbl.setFd fd st) fd = st := by simp [FdTable.setFd]

theorem setFd_ne (tbl : FdTable) {fd fd' : FdId} (st : Option FdStream) (h : fd' ≠ fd) :
    (tbl.setFd fd st) fd' = tbl fd' := by simp [FdTable.setFd, h]

/-- Setting the same file descriptor twice folds to the later update (used by `Sym.Simp`
    state folding, design adopted from Kraken's `StateSimp`). -/
theorem setFd_setFd_self (tbl : FdTable) (fd : FdId) (st₁ st₂ : Option FdStream) :
    (tbl.setFd fd st₁).setFd fd st₂ = tbl.setFd fd st₂ := by
  funext fd'
  by_cases h : fd' == fd
  · simp [FdTable.setFd, h]
  · simp [FdTable.setFd, h]

theorem openFd_openFd_self (tbl : FdTable) (fd : FdId) (s₁ s₂ : FdStream) :
    (tbl.openFd fd s₁).openFd fd s₂ = tbl.openFd fd s₂ :=
  setFd_setFd_self tbl fd (some s₁) (some s₂)

theorem openFd_setFd_self (tbl : FdTable) (fd : FdId) (st : Option FdStream) (s : FdStream) :
    (tbl.setFd fd st).openFd fd s = tbl.openFd fd s :=
  setFd_setFd_self tbl fd st (some s)

theorem openFd_eq (tbl : FdTable) (fd : FdId) (s : FdStream) :
    (tbl.openFd fd s) fd = some s := setFd_eq tbl fd (some s)

theorem openFd_ne (tbl : FdTable) {fd fd' : FdId} (s : FdStream) (h : fd' ≠ fd) :
    (tbl.openFd fd s) fd' = tbl fd' := setFd_ne tbl (some s) h

theorem closeFd_eq (tbl : FdTable) (fd : FdId) :
    (tbl.closeFd fd) fd = (tbl fd).map fun s => { s with closed := true } := setFd_eq tbl fd _

theorem closeFd_ne (tbl : FdTable) {fd fd' : FdId} (h : fd' ≠ fd) :
    (tbl.closeFd fd) fd' = tbl fd' := setFd_ne tbl _ h

theorem readFd_ne (tbl : FdTable) {fd fd' : FdId} (count : Nat) (h : fd' ≠ fd) :
    (tbl.readFd fd count).1 fd' = tbl fd' := setFd_ne tbl _ h

theorem writeFd_ne (tbl : FdTable) {fd fd' : FdId} (data : Bytes) (h : fd' ≠ fd) :
    (tbl.writeFd fd data).1 fd' = tbl fd' := setFd_ne tbl _ h

theorem seekFd_ne (tbl : FdTable) {fd fd' : FdId} (newPos : Nat) (h : fd' ≠ fd) :
    (tbl.seekFd fd newPos) fd' = tbl fd' := setFd_ne tbl _ h

theorem readFd_chunk_length {tbl : FdTable} {fd : FdId} {s : FdStream} (count : Nat)
    (hfd : tbl fd = some s) (hOpen : s.closed = false) (hRead : s.readable = true) :
    (tbl.readFd fd count).2.length = min count (s.buf.length - s.pos) := by
  simp [FdTable.readFd, FdStream.readChunk, hfd, hOpen, hRead]

theorem writeFd_append_eq {tbl : FdTable} {fd : FdId} {s : FdStream} (data : Bytes)
    (hfd : tbl fd = some s) (hOpen : s.closed = false) (hWrite : s.writable = true)
    (hEof : s.pos = s.buf.length) :
    (tbl.writeFd fd data).1 fd =
      some { s with pos := s.buf.length + data.length, buf := s.buf ++ data } ∧
    (tbl.writeFd fd data).2 = data.length := by
  simp [FdTable.writeFd, FdStream.writeChunk, FdTable.setFd, hfd, hOpen, hWrite, hEof]

theorem seekFd_eq {tbl : FdTable} {fd : FdId} {s : FdStream} (newPos : Nat)
    (hfd : tbl fd = some s) (hOpen : s.closed = false) :
    (tbl.seekFd fd newPos) fd = some { s with pos := newPos } := by
  simp [FdTable.seekFd, FdTable.setFd, hfd, hOpen]

/-- Shallow specification of a single non-exiting Linux syscall transition over `WorldState S`. -/
structure SyscallTransition (S : Type) (DivW : Type) where
  nr : BitVec 64
  pre : List Val → WorldState S → Prop
  step : List Val → WorldState S → Val × WorldState S × List (AsmCore.Effect DivW)

/-- Soundness of a `SyscallTransition` against `A.wpSyscall`: under `tr.pre args w`,
`interpWorld spec w ∗ (interpWorld spec w' -∗ k ret)` entails `A.wpSyscall lm cfg onExit tr.nr args k`. -/
@[expose] def SyscallTransition.Sound {S Prop_ : Type} (A : V4Arch Prop_)
    (lm : LeakModel) (cfg : A.CallCfg) (spec : ShallowState S Prop_)
    (tr : SyscallTransition S A.DivW) : Prop :=
  ∀ (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (args : List Val) (w : WorldState S) (k : Val → Prop_),
    tr.pre args w →
    A.logic.Entails
      (A.logic.sepConj (interpWorld (L := A.logic) spec w)
        (A.logic.sepImp (interpWorld (L := A.logic) spec (tr.step args w).2.1)
          (k (tr.step args w).1)))
      (A.wpSyscall lm cfg onExit tr.nr args k)

/-- Lift a `SyscallTransition` over `S₁` into `S₁ × S₂`, leaving `S₂` untouched. -/
@[expose] def SyscallTransition.frameUser {S₁ S₂ DivW : Type}
    (tr : SyscallTransition S₁ DivW) : SyscallTransition (S₁ × S₂) DivW where
  nr := tr.nr
  pre := fun args w => tr.pre args ⟨w.mem, w.user.1⟩
  step := fun args w =>
    let res := tr.step args ⟨w.mem, w.user.1⟩
    (res.1, ⟨res.2.1.mem, (res.2.1.user, w.user.2)⟩, res.2.2)

section
variable {Prop_ : Type} {A : V4Arch Prop_} {lm : LeakModel} {cfg : A.CallCfg}

/-- Apply a sound `SyscallTransition` to discharge `A.wpSyscall` while framing an arbitrary
resource `F : Prop_` (untouched memory origins, extra user state, or ghost state). -/
theorem wpSyscall_of_shallowTransition {S : Type} {spec : ShallowState S Prop_}
    {tr : SyscallTransition S A.DivW} (hSound : tr.Sound A lm cfg spec)
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {args : List Val} {w : WorldState S} {F : Prop_} {k : Val → Prop_} (hPre : tr.pre args w)
    (hPost : A.logic.Entails
      (A.logic.sepConj (interpWorld (L := A.logic) spec (tr.step args w).2.1) F)
      (k (tr.step args w).1)) :
    A.logic.Entails (A.logic.sepConj (interpWorld (L := A.logic) spec w) F)
      (A.wpSyscall lm cfg onExit tr.nr args k) := by
  have hWand : A.logic.Entails F
      (A.logic.sepImp (interpWorld (L := A.logic) spec (tr.step args w).2.1)
        (k (tr.step args w).1)) := by
    apply A.logic.sepImp_intro; rw [A.logic.sepConj_comm]; exact hPost
  exact A.logic.entails_trans
    (A.logic.sepConj_mono_right (interpWorld (L := A.logic) spec w) hWand)
    (hSound onExit args w k hPre)

/-- Unframed specialization of `wpSyscall_of_shallowTransition`. -/
theorem wpSyscall_of_shallowTransition_unframed {S : Type} {spec : ShallowState S Prop_}
    {tr : SyscallTransition S A.DivW} (hSound : tr.Sound A lm cfg spec)
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {args : List Val} {w : WorldState S} {k : Val → Prop_} (hPre : tr.pre args w)
    (hPost : A.logic.Entails (interpWorld (L := A.logic) spec (tr.step args w).2.1)
      (k (tr.step args w).1)) :
    A.logic.Entails (interpWorld (L := A.logic) spec w)
      (A.wpSyscall lm cfg onExit tr.nr args k) := by
  rw [← A.logic.sepConj_emp (interpWorld (L := A.logic) spec w)]
  apply wpSyscall_of_shallowTransition hSound hPre
  rw [A.logic.sepConj_emp]; exact hPost

/-- Soundness of `SyscallTransition.frameUser` under `ShallowState.prod`. -/
theorem SyscallTransition.Sound.frameUser {S₁ S₂ : Type}
    {spec₁ : ShallowState S₁ Prop_} (spec₂ : ShallowState S₂ Prop_)
    {tr : SyscallTransition S₁ A.DivW} (hSound : tr.Sound A lm cfg spec₁) :
    (tr.frameUser (S₂ := S₂)).Sound A lm cfg (ShallowState.prod (L := A.logic) spec₁ spec₂) := by
  intro onExit args w k hPre
  letI : IpmLogic Prop_ := A.logic
  dsimp only [SyscallTransition.frameUser]
  rw [show w = ⟨w.mem, (w.user.1, w.user.2)⟩ from rfl,
    interpWorld_prod_eq, interpWorld_prod_eq, A.logic.sepConj_assoc]
  refine A.logic.entails_trans
    (A.logic.sepConj_mono_right (interpWorld spec₁ ⟨w.mem, w.user.1⟩) ?_)
    (hSound onExit args ⟨w.mem, w.user.1⟩ k hPre)
  apply A.logic.sepImp_intro
  rw [A.logic.sepConj_comm (spec₂.interpState w.user.2), A.logic.sepConj_assoc,
    A.logic.sepConj_comm (spec₂.interpState w.user.2)]
  exact A.logic.sepImp_mp _ _

/-- Discharge `A.wpSyscall` on `S₁ × S₂`, framing the `S₂` component untouched across `tr`. -/
theorem wpSyscall_of_shallowTransition_frame_user {S₁ S₂ : Type}
    {spec₁ : ShallowState S₁ Prop_} (spec₂ : ShallowState S₂ Prop_)
    {tr : SyscallTransition S₁ A.DivW} (hSound : tr.Sound A lm cfg spec₁)
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {args : List Val} {w : WorldState (S₁ × S₂)} {F : Prop_} {k : Val → Prop_}
    (hPre : tr.pre args ⟨w.mem, w.user.1⟩)
    (hPost : A.logic.Entails
      (A.logic.sepConj
        (interpWorld (L := A.logic) (ShallowState.prod (L := A.logic) spec₁ spec₂)
          ⟨(tr.step args ⟨w.mem, w.user.1⟩).2.1.mem,
            ((tr.step args ⟨w.mem, w.user.1⟩).2.1.user, w.user.2)⟩) F)
      (k (tr.step args ⟨w.mem, w.user.1⟩).1)) :
    A.logic.Entails
      (A.logic.sepConj
        (interpWorld (L := A.logic) (ShallowState.prod (L := A.logic) spec₁ spec₂) w) F)
      (A.wpSyscall lm cfg onExit tr.nr args k) :=
  wpSyscall_of_shallowTransition (hSound.frameUser spec₂) hPre hPost

end

/-! ## 3. Certified Multi-Exit `RegionView` Shallow-Lift Bridges -/

/-- Flat-CFG multi-exit sub-region of a `V4Fn`: entry block, internal body blocks, and exits. -/
structure RegionView where
  entry : BlockId
  bodyBlocks : List BlockId
  exits : List BlockId
  deriving Repr, Inhabited

@[expose] section
deriving instance DecidableEq for RegionView
end

/-- Well-formedness: `entry ∈ bodyBlocks` and no body block lies in `exits`. -/
@[expose] def RegionView.wf (rv : RegionView) : Prop :=
  rv.entry ∈ rv.bodyBlocks ∧ ∀ b ∈ rv.bodyBlocks, b ∉ rv.exits

theorem RegionView.entry_not_in_exits {rv : RegionView} (hwf : rv.wf) : rv.entry ∉ rv.exits :=
  hwf.2 rv.entry hwf.1

/-- Multi-exit shallow postcondition indexed by exit block, block arguments, and world state. -/
abbrev RegionPost (S : Type) := BlockId → List Val → WorldState S → Prop

/-- Certified multi-exit shallow lift of `wpBlockFuel` at `rv.entry`.

Whenever `pre args w` holds and every exit `(exitBlk, exitArgs, w')` with `exitBlk ∈ rv.exits`
and `exitPost exitBlk exitArgs w'` discharges `wpBlockFuel` at any remaining budget
`fuel' ≤ fuel` under an arbitrary frame `F`, `interpWorld spec w ∗ F` entails `wpBlockFuel`
at `rv.entry` for budget `fuel`. -/
@[expose] def RegionLift {S Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (spec : ShallowState S Prop_) (rv : RegionView)
    (pre : List Val → WorldState S → Prop) (exitPost : RegionPost S) : Prop :=
  ∀ (fuel : Nat) (args : List Val) (w : WorldState S) (F : Prop_),
    pre args w →
    (∀ (fuel' : Nat) (exitBlk : BlockId) (exitArgs : List Val) (w' : WorldState S),
      fuel' ≤ fuel → exitBlk ∈ rv.exits → exitPost exitBlk exitArgs w' →
      A.logic.Entails (A.logic.sepConj (interpWorld (L := A.logic) spec w') F)
        (wpBlockFuel A lm envCtx cfg fn ab post tailPost onExit fuel' exitBlk exitArgs)) →
    A.logic.Entails (A.logic.sepConj (interpWorld (L := A.logic) spec w) F)
      (wpBlockFuel A lm envCtx cfg fn ab post tailPost onExit fuel rv.entry args)

section
variable {Prop_ : Type} {A : V4Arch Prop_} {lm : LeakModel}
  {envCtx : A.EnvCtx} {cfg : A.CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
  {post tailPost : List Val → Prop_}
  {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}

/-- Trivial zero-step `RegionLift` at an exit boundary block `b`. -/
theorem regionLift_exit {S : Type} (spec : ShallowState S Prop_) (b : BlockId)
    (pre : List Val → WorldState S → Prop) :
    RegionLift A lm envCtx cfg fn ab post tailPost onExit spec
      { entry := b, bodyBlocks := [], exits := [b] }
      pre (fun exitBlk exitArgs w' => exitBlk = b ∧ pre exitArgs w') := by
  intro fuel args w F hPre hExit
  exact hExit fuel b args w (Nat.le_refl fuel) (by simp) ⟨rfl, hPre⟩

/-- Construct a `RegionLift` for a single basic block `blk` at `rv.entry`, discharging `fuel = 0`
by affinity. -/
theorem regionLift_single_block {S : Type} {spec : ShallowState S Prop_}
    {rv : RegionView} {blk : V4Block}
    {pre : List Val → WorldState S → Prop} {exitPost : RegionPost S}
    (hBlk : fn.blocks[rv.entry]? = some blk)
    (hStep : ∀ (fuel : Nat) (args : List Val) (w : WorldState S) (F : Prop_),
      pre args w →
      (∀ (exitBlk : BlockId) (exitArgs : List Val) (w' : WorldState S),
        exitBlk ∈ rv.exits → exitPost exitBlk exitArgs w' →
        A.logic.Entails (A.logic.sepConj (interpWorld (L := A.logic) spec w') F)
          (wpBlockFuel A lm envCtx cfg fn ab post tailPost onExit fuel exitBlk exitArgs)) →
      A.logic.Entails (A.logic.sepConj (interpWorld (L := A.logic) spec w) F)
        (A.logic.sepConj (A.emitLeak lm (.blockEntry rv.entry))
          (wpOps A lm envCtx cfg ab onExit blk.ops args.reverse fun env' =>
            wpTerm A lm envCtx rv.entry
              (wpBlockFuel A lm envCtx cfg fn ab post tailPost onExit fuel)
              post tailPost blk.term env'))) :
    RegionLift A lm envCtx cfg fn ab post tailPost onExit spec rv pre exitPost := by
  intro fuel args w F hPre hExit
  cases fuel with
  | zero => simp only [wpBlockFuel]; exact A.logic.affine_elim _
  | succ fuel' =>
    simp only [wpBlockFuel, hBlk]
    exact hStep fuel' args w F hPre fun exitBlk exitArgs w' hMem hEP =>
      hExit fuel' exitBlk exitArgs w' (Nat.le_succ fuel') hMem hEP

/-- Strengthen the precondition and weaken the multi-exit postcondition of a `RegionLift`. -/
theorem regionLift_weaken {S : Type} {spec : ShallowState S Prop_} {rv : RegionView}
    {pre pre' : List Val → WorldState S → Prop} {exitPost exitPost' : RegionPost S}
    (hLift : RegionLift A lm envCtx cfg fn ab post tailPost onExit spec rv pre exitPost)
    (hPre : ∀ args w, pre' args w → pre args w)
    (hPost : ∀ b args w, b ∈ rv.exits → exitPost b args w → exitPost' b args w) :
    RegionLift A lm envCtx cfg fn ab post tailPost onExit spec rv pre' exitPost' := by
  intro fuel args w F hPre' hExit'
  exact hLift fuel args w F (hPre args w hPre') fun fuel' b a' w' hle hMem hEP =>
    hExit' fuel' b a' w' hle hMem (hPost b a' w' hMem hEP)

/-- Widen the exit boundary of a `RegionLift` to any superset of exits with the same entry. -/
theorem regionLift_widen_exits {S : Type} {spec : ShallowState S Prop_} {rv rv' : RegionView}
    {pre : List Val → WorldState S → Prop} {exitPost : RegionPost S}
    (hEntry : rv'.entry = rv.entry) (hSub : ∀ b ∈ rv.exits, b ∈ rv'.exits)
    (hLift : RegionLift A lm envCtx cfg fn ab post tailPost onExit spec rv pre exitPost) :
    RegionLift A lm envCtx cfg fn ab post tailPost onExit spec rv' pre exitPost := by
  intro fuel args w F hPre hExit'
  rw [hEntry]
  exact hLift fuel args w F hPre fun fuel' b a' w' hle hMem hEP =>
    hExit' fuel' b a' w' hle (hSub b hMem) hEP

/-- Sequentially compose `rv₁` with continuations for every exit in `rv₁.exits`. -/
theorem regionLift_seq {S : Type} {spec : ShallowState S Prop_} {rv₁ rvOut : RegionView}
    {pre : List Val → WorldState S → Prop} {midPost exitPost : RegionPost S}
    (hEntry : rvOut.entry = rv₁.entry)
    (hFirst : RegionLift A lm envCtx cfg fn ab post tailPost onExit spec rv₁ pre midPost)
    (hNext : ∀ (b : BlockId), b ∈ rv₁.exits →
      RegionLift A lm envCtx cfg fn ab post tailPost onExit spec
        { entry := b, bodyBlocks := rvOut.bodyBlocks, exits := rvOut.exits }
        (midPost b) exitPost) :
    RegionLift A lm envCtx cfg fn ab post tailPost onExit spec rvOut pre exitPost := by
  intro fuel args w F hPre hExitOut
  rw [hEntry]
  apply hFirst fuel args w F hPre
  intro fuel' b a' w' hle hMem hMid
  exact hNext b hMem fuel' a' w' F hMid fun fuel'' exitBlk exitArgs w'' hle' hMemOut hEP =>
    hExitOut fuel'' exitBlk exitArgs w'' (Nat.le_trans hle' hle) hMemOut hEP

/-- Plug a downstream `RegionLift` (`rv₂`) into `rv₁`'s exit `rv₂.entry`, forwarding all other
exits of `rv₁` directly to `rvOut.exits`. -/
theorem regionLift_seq_link {S : Type} {spec : ShallowState S Prop_} {rv₁ rv₂ rvOut : RegionView}
    {pre₁ : List Val → WorldState S → Prop} {midPost : RegionPost S}
    {pre₂ : List Val → WorldState S → Prop} {exitPost₂ exitPost : RegionPost S}
    (hEntry : rvOut.entry = rv₁.entry)
    (hExits₂ : ∀ b ∈ rv₂.exits, b ∈ rvOut.exits)
    (hOtherExits : ∀ b ∈ rv₁.exits, b ≠ rv₂.entry → b ∈ rvOut.exits)
    (hFirst : RegionLift A lm envCtx cfg fn ab post tailPost onExit spec rv₁ pre₁ midPost)
    (hMidToPre₂ : ∀ args w, midPost rv₂.entry args w → pre₂ args w)
    (hSecond : RegionLift A lm envCtx cfg fn ab post tailPost onExit spec rv₂ pre₂ exitPost₂)
    (hPost₂ : ∀ b args w, b ∈ rv₂.exits → exitPost₂ b args w → exitPost b args w)
    (hOtherPost : ∀ b args w, b ∈ rv₁.exits → b ≠ rv₂.entry → midPost b args w → exitPost b args w) :
    RegionLift A lm envCtx cfg fn ab post tailPost onExit spec rvOut pre₁ exitPost := by
  apply regionLift_seq hEntry hFirst
  intro b hb fuel args w F hMid hExitOut
  by_cases hEq : b = rv₂.entry
  · subst hEq
    exact hSecond fuel args w F (hMidToPre₂ args w hMid) fun fuel' exitBlk exitArgs w' hle hMem₂ hEP₂ =>
      hExitOut fuel' exitBlk exitArgs w' hle (hExits₂ exitBlk hMem₂) (hPost₂ exitBlk exitArgs w' hMem₂ hEP₂)
  · exact hExitOut fuel b args w (Nat.le_refl fuel) (hOtherExits b hb hEq) (hOtherPost b args w hb hEq hMid)

/-- Lift a `RegionLift` over `S₁` into `S₁ × S₂` via `ShallowState.prod`, framing `S₂`
untouched and preserving `inv₂ : S₂ → Prop`. -/
theorem regionLift_frame_user {S₁ S₂ : Type} {spec₁ : ShallowState S₁ Prop_}
    (spec₂ : ShallowState S₂ Prop_) {rv : RegionView}
    {pre : List Val → WorldState S₁ → Prop} {exitPost : RegionPost S₁}
    (inv₂ : S₂ → Prop)
    (hLift : RegionLift A lm envCtx cfg fn ab post tailPost onExit spec₁ rv pre exitPost) :
    RegionLift A lm envCtx cfg fn ab post tailPost onExit
      (ShallowState.prod (L := A.logic) spec₁ spec₂) rv
      (fun args w => pre args ⟨w.mem, w.user.1⟩ ∧ inv₂ w.user.2)
      (fun b args w' => exitPost b args ⟨w'.mem, w'.user.1⟩ ∧ inv₂ w'.user.2) := by
  intro fuel args w F hPre hExit
  letI : IpmLogic Prop_ := A.logic
  rw [show w = ⟨w.mem, (w.user.1, w.user.2)⟩ from rfl,
    interpWorld_prod_eq, A.logic.sepConj_assoc]
  apply hLift fuel args ⟨w.mem, w.user.1⟩ (A.logic.sepConj (spec₂.interpState w.user.2) F) hPre.1
  intro fuel' exitBlk exitArgs w₁' hle hMem hEP
  rw [← A.logic.sepConj_assoc, ← interpWorld_prod_eq]
  exact hExit fuel' exitBlk exitArgs ⟨w₁'.mem, (w₁'.user, w.user.2)⟩ hle hMem ⟨hEP, hPre.2⟩

/-- Fuel-inductive multi-exit loop rule over a well-founded measure `μ : List Val → WorldState S → Nat`.

Back-edge jumps to `rv.entry` strictly decrease `μ` and preserve `inv`, while any exit in
`rv.exits` discharges `exitPost`. -/
theorem regionLift_loop {S : Type} {spec : ShallowState S Prop_} {rv : RegionView}
    (inv : List Val → WorldState S → Prop) (μ : List Val → WorldState S → Nat)
    (exitPost : RegionPost S)
    (hBody : ∀ (m : Nat),
      RegionLift A lm envCtx cfg fn ab post tailPost onExit spec
        { entry := rv.entry, bodyBlocks := rv.bodyBlocks, exits := rv.entry :: rv.exits }
        (fun args w => inv args w ∧ μ args w = m)
        (fun b args' w' =>
          (b = rv.entry ∧ inv args' w' ∧ μ args' w' < m) ∨
          (b ∈ rv.exits ∧ exitPost b args' w'))) :
    RegionLift A lm envCtx cfg fn ab post tailPost onExit spec rv inv exitPost := by
  intro fuel args w F hInv hExit
  have hInd : ∀ (m fuel : Nat) (args : List Val) (w : WorldState S) (F : Prop_),
      inv args w → μ args w = m →
      (∀ fuel' exitBlk exitArgs w',
        fuel' ≤ fuel → exitBlk ∈ rv.exits → exitPost exitBlk exitArgs w' →
        A.logic.Entails (A.logic.sepConj (interpWorld (L := A.logic) spec w') F)
          (wpBlockFuel A lm envCtx cfg fn ab post tailPost onExit fuel' exitBlk exitArgs)) →
      A.logic.Entails (A.logic.sepConj (interpWorld (L := A.logic) spec w) F)
        (wpBlockFuel A lm envCtx cfg fn ab post tailPost onExit fuel rv.entry args) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro fuel args w F hInv hm hExit
      apply hBody m fuel args w F ⟨hInv, hm⟩
      intro fuel' exitBlk exitArgs w' hle _hMem hPost
      rcases hPost with ⟨rfl, hInv', hlt⟩ | ⟨hExitMem, hExitPost⟩
      · exact ih (μ exitArgs w') hlt fuel' exitArgs w' F hInv' rfl fun fuel'' b a' w'' hle' hb hp =>
          hExit fuel'' b a' w'' (Nat.le_trans hle' hle) hb hp
      · exact hExit fuel' exitBlk exitArgs w' hle hExitMem hExitPost
  exact hInd (μ args w) fuel args w F hInv rfl hExit

/-- Lift a closed `RegionLift` (`rv.entry = fn.entry`, `rv.exits = []`) directly to `wpFn`. -/
theorem wpFn_of_regionLift {S : Type} {spec : ShallowState S Prop_} {rv : RegionView}
    {pre : List Val → WorldState S → Prop} {exitPost : RegionPost S}
    (hEntry : rv.entry = fn.entry) (hExits : rv.exits = [])
    (hLift : RegionLift A lm envCtx cfg fn ab post tailPost onExit spec rv pre exitPost)
    {args : List Val} {w : WorldState S} {F : Prop_} (hPre : pre args w) :
    A.logic.Entails (A.logic.sepConj (interpWorld (L := A.logic) spec w) F)
      (wpFn A lm envCtx cfg fn ab post tailPost onExit args) := by
  rw [wpFn]
  apply A.logic.sepForallT_intro
  intro fuel
  rw [← hEntry]
  apply hLift fuel args w F hPre
  intro _ _ _ _ _ hMem _
  simp [hExits] at hMem

/-! ## 4. Total-Correctness Multi-Exit `RegionView` Shallow-Lift Bridges (`RegionLiftTerm`) -/

/-- Certified multi-exit total-correctness shallow lift of `wpBlockTerm` at `rv.entry`.

Whenever `pre args w` holds and every exit `(exitBlk, exitArgs, w')` with `exitBlk ∈ rv.exits`
and `exitPost exitBlk exitArgs w'` discharges `wpBlockTerm` under an arbitrary frame `F`,
`interpWorld spec w ∗ F` entails `wpBlockTerm` at `rv.entry` (completely fuel-free). -/
@[expose] def RegionLiftTerm {S Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (spec : ShallowState S Prop_) (rv : RegionView)
    (pre : List Val → WorldState S → Prop) (exitPost : RegionPost S) : Prop :=
  ∀ (args : List Val) (w : WorldState S) (F : Prop_),
    pre args w →
    (∀ (exitBlk : BlockId) (exitArgs : List Val) (w' : WorldState S),
      exitBlk ∈ rv.exits → exitPost exitBlk exitArgs w' →
      A.logic.Entails (A.logic.sepConj (interpWorld (L := A.logic) spec w') F)
        (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit exitBlk exitArgs)) →
    A.logic.Entails (A.logic.sepConj (interpWorld (L := A.logic) spec w) F)
      (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit rv.entry args)

/-- Trivial zero-step `RegionLiftTerm` at an exit boundary block `b`. -/
theorem regionLiftTerm_exit {S : Type} (spec : ShallowState S Prop_) (b : BlockId)
    (pre : List Val → WorldState S → Prop) :
    RegionLiftTerm A lm envCtx cfg fn ab post tailPost onExit spec
      { entry := b, bodyBlocks := [], exits := [b] }
      pre (fun exitBlk exitArgs w' => exitBlk = b ∧ pre exitArgs w') := by
  intro args w F hPre hExit
  exact hExit b args w (by simp) ⟨rfl, hPre⟩

/-- Construct a `RegionLiftTerm` for a single basic block `blk` at `rv.entry` via
    `wpBlockTerm_unfold` (zero fuel plumbing). -/
theorem regionLiftTerm_single_block {S : Type} {spec : ShallowState S Prop_}
    {rv : RegionView} {blk : V4Block}
    {pre : List Val → WorldState S → Prop} {exitPost : RegionPost S}
    (hBlk : fn.blocks[rv.entry]? = some blk)
    (hStep : ∀ (args : List Val) (w : WorldState S) (F : Prop_),
      pre args w →
      (∀ (exitBlk : BlockId) (exitArgs : List Val) (w' : WorldState S),
        exitBlk ∈ rv.exits → exitPost exitBlk exitArgs w' →
        A.logic.Entails (A.logic.sepConj (interpWorld (L := A.logic) spec w') F)
          (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit exitBlk exitArgs)) →
      A.logic.Entails (A.logic.sepConj (interpWorld (L := A.logic) spec w) F)
        (A.logic.sepConj (A.emitLeak lm (.blockEntry rv.entry))
          (wpOps A lm envCtx cfg ab onExit blk.ops args.reverse fun env' =>
            wpTerm A lm envCtx rv.entry
              (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit)
              post tailPost blk.term env'))) :
    RegionLiftTerm A lm envCtx cfg fn ab post tailPost onExit spec rv pre exitPost := by
  intro args w F hPre hExit
  refine A.logic.entails_trans ?_
    (wpBlockTerm_unfold A lm envCtx cfg fn ab post tailPost onExit rv.entry args)
  simp only [wpBlockStep, hBlk]
  exact hStep args w F hPre hExit

/-- Strengthen the precondition and weaken the multi-exit postcondition of a `RegionLiftTerm`. -/
theorem regionLiftTerm_weaken {S : Type} {spec : ShallowState S Prop_} {rv : RegionView}
    {pre pre' : List Val → WorldState S → Prop} {exitPost exitPost' : RegionPost S}
    (hLift : RegionLiftTerm A lm envCtx cfg fn ab post tailPost onExit spec rv pre exitPost)
    (hPre : ∀ args w, pre' args w → pre args w)
    (hPost : ∀ b args w, b ∈ rv.exits → exitPost b args w → exitPost' b args w) :
    RegionLiftTerm A lm envCtx cfg fn ab post tailPost onExit spec rv pre' exitPost' := by
  intro args w F hPre' hExit'
  exact hLift args w F (hPre args w hPre') fun b a' w' hMem hEP =>
    hExit' b a' w' hMem (hPost b a' w' hMem hEP)

/-- Widen the exit boundary of a `RegionLiftTerm` to any superset of exits with the same entry. -/
theorem regionLiftTerm_widen_exits {S : Type} {spec : ShallowState S Prop_} {rv rv' : RegionView}
    {pre : List Val → WorldState S → Prop} {exitPost : RegionPost S}
    (hEntry : rv'.entry = rv.entry) (hSub : ∀ b ∈ rv.exits, b ∈ rv'.exits)
    (hLift : RegionLiftTerm A lm envCtx cfg fn ab post tailPost onExit spec rv pre exitPost) :
    RegionLiftTerm A lm envCtx cfg fn ab post tailPost onExit spec rv' pre exitPost := by
  intro args w F hPre hExit'
  rw [hEntry]
  exact hLift args w F hPre fun b a' w' hMem hEP =>
    hExit' b a' w' (hSub b hMem) hEP

/-- Sequentially compose `rv₁` with continuations for every exit in `rv₁.exits`. -/
theorem regionLiftTerm_seq {S : Type} {spec : ShallowState S Prop_} {rv₁ rvOut : RegionView}
    {pre : List Val → WorldState S → Prop} {midPost exitPost : RegionPost S}
    (hEntry : rvOut.entry = rv₁.entry)
    (hFirst : RegionLiftTerm A lm envCtx cfg fn ab post tailPost onExit spec rv₁ pre midPost)
    (hNext : ∀ (b : BlockId), b ∈ rv₁.exits →
      RegionLiftTerm A lm envCtx cfg fn ab post tailPost onExit spec
        { entry := b, bodyBlocks := rvOut.bodyBlocks, exits := rvOut.exits }
        (midPost b) exitPost) :
    RegionLiftTerm A lm envCtx cfg fn ab post tailPost onExit spec rvOut pre exitPost := by
  intro args w F hPre hExitOut
  rw [hEntry]
  apply hFirst args w F hPre
  intro b a' w' hMem hMid
  exact hNext b hMem a' w' F hMid hExitOut

/-- Plug a downstream `RegionLiftTerm` (`rv₂`) into `rv₁`'s exit `rv₂.entry`, forwarding all other
    exits of `rv₁` directly to `rvOut.exits`. -/
theorem regionLiftTerm_seq_link {S : Type} {spec : ShallowState S Prop_} {rv₁ rv₂ rvOut : RegionView}
    {pre₁ : List Val → WorldState S → Prop} {midPost : RegionPost S}
    {pre₂ : List Val → WorldState S → Prop} {exitPost₂ exitPost : RegionPost S}
    (hEntry : rvOut.entry = rv₁.entry)
    (hExits₂ : ∀ b ∈ rv₂.exits, b ∈ rvOut.exits)
    (hOtherExits : ∀ b ∈ rv₁.exits, b ≠ rv₂.entry → b ∈ rvOut.exits)
    (hFirst : RegionLiftTerm A lm envCtx cfg fn ab post tailPost onExit spec rv₁ pre₁ midPost)
    (hMidToPre₂ : ∀ args w, midPost rv₂.entry args w → pre₂ args w)
    (hSecond : RegionLiftTerm A lm envCtx cfg fn ab post tailPost onExit spec rv₂ pre₂ exitPost₂)
    (hPost₂ : ∀ b args w, b ∈ rv₂.exits → exitPost₂ b args w → exitPost b args w)
    (hOtherPost : ∀ b args w, b ∈ rv₁.exits → b ≠ rv₂.entry → midPost b args w → exitPost b args w) :
    RegionLiftTerm A lm envCtx cfg fn ab post tailPost onExit spec rvOut pre₁ exitPost := by
  apply regionLiftTerm_seq hEntry hFirst
  intro b hb args w F hMid hExitOut
  by_cases hEq : b = rv₂.entry
  · subst hEq
    exact hSecond args w F (hMidToPre₂ args w hMid) fun exitBlk exitArgs w' hMem₂ hEP₂ =>
      hExitOut exitBlk exitArgs w' (hExits₂ exitBlk hMem₂) (hPost₂ exitBlk exitArgs w' hMem₂ hEP₂)
  · exact hExitOut b args w (hOtherExits b hb hEq) (hOtherPost b args w hb hEq hMid)

/-- Sequentially compose `rv₁` with continuations for every exit in `rv₁.exits`, placing `hFirst`
    and `hNext` before the defaulted `hEntry` proof so passing `hFirst` pins `rv₁` before
    `rvOut.entry = rv₁.entry` is checked. -/
theorem regionLiftTerm_then {S : Type} {spec : ShallowState S Prop_} {rv₁ rvOut : RegionView}
    {pre : List Val → WorldState S → Prop} {midPost exitPost : RegionPost S}
    (hFirst : RegionLiftTerm A lm envCtx cfg fn ab post tailPost onExit spec rv₁ pre midPost)
    (hNext : ∀ (b : BlockId), b ∈ rv₁.exits →
      RegionLiftTerm A lm envCtx cfg fn ab post tailPost onExit spec
        { entry := b, bodyBlocks := rvOut.bodyBlocks, exits := rvOut.exits }
        (midPost b) exitPost)
    (hEntry : rvOut.entry = rv₁.entry := by rfl) :
    RegionLiftTerm A lm envCtx cfg fn ab post tailPost onExit spec rvOut pre exitPost :=
  regionLiftTerm_seq hEntry hFirst hNext

/-- Plug a downstream `RegionLiftTerm` (`rv₂`) into `rv₁`'s exit `rv₂.entry`, forwarding all other
    exits of `rv₁` directly to `rvOut.exits`. Places `hFirst` and `hSecond` first so both `rv₁`
    and `rv₂` unify before checking exit inclusion or the defaulted `hEntry`. -/
theorem regionLiftTerm_then_link {S : Type} {spec : ShallowState S Prop_}
    {rv₁ rv₂ rvOut : RegionView}
    {pre₁ : List Val → WorldState S → Prop} {midPost : RegionPost S}
    {pre₂ : List Val → WorldState S → Prop} {exitPost₂ exitPost : RegionPost S}
    (hFirst : RegionLiftTerm A lm envCtx cfg fn ab post tailPost onExit spec rv₁ pre₁ midPost)
    (hSecond : RegionLiftTerm A lm envCtx cfg fn ab post tailPost onExit spec rv₂ pre₂ exitPost₂)
    (hMidToPre₂ : ∀ args w, midPost rv₂.entry args w → pre₂ args w)
    (hPost₂ : ∀ b args w, b ∈ rv₂.exits → exitPost₂ b args w → exitPost b args w)
    (hOtherPost : ∀ b args w, b ∈ rv₁.exits → b ≠ rv₂.entry → midPost b args w → exitPost b args w)
    (hExits₂ : ∀ b ∈ rv₂.exits, b ∈ rvOut.exits)
    (hOtherExits : ∀ b ∈ rv₁.exits, b ≠ rv₂.entry → b ∈ rvOut.exits)
    (hEntry : rvOut.entry = rv₁.entry := by rfl) :
    RegionLiftTerm A lm envCtx cfg fn ab post tailPost onExit spec rvOut pre₁ exitPost :=
  regionLiftTerm_seq_link hEntry hExits₂ hOtherExits hFirst hMidToPre₂ hSecond hPost₂ hOtherPost

/-- Lift a `RegionLiftTerm` over `S₁` into `S₁ × S₂` via `ShallowState.prod`, framing `S₂`
    untouched and preserving `inv₂ : S₂ → Prop`. -/
theorem regionLiftTerm_frame_user {S₁ S₂ : Type} {spec₁ : ShallowState S₁ Prop_}
    (spec₂ : ShallowState S₂ Prop_) {rv : RegionView}
    {pre : List Val → WorldState S₁ → Prop} {exitPost : RegionPost S₁}
    (inv₂ : S₂ → Prop)
    (hLift : RegionLiftTerm A lm envCtx cfg fn ab post tailPost onExit spec₁ rv pre exitPost) :
    RegionLiftTerm A lm envCtx cfg fn ab post tailPost onExit
      (ShallowState.prod (L := A.logic) spec₁ spec₂) rv
      (fun args w => pre args ⟨w.mem, w.user.1⟩ ∧ inv₂ w.user.2)
      (fun b args w' => exitPost b args ⟨w'.mem, w'.user.1⟩ ∧ inv₂ w'.user.2) := by
  intro args w F hPre hExit
  letI : IpmLogic Prop_ := A.logic
  rw [show w = ⟨w.mem, (w.user.1, w.user.2)⟩ from rfl,
    interpWorld_prod_eq, A.logic.sepConj_assoc]
  apply hLift args ⟨w.mem, w.user.1⟩ (A.logic.sepConj (spec₂.interpState w.user.2) F) hPre.1
  intro exitBlk exitArgs w₁' hMem hEP
  rw [← A.logic.sepConj_assoc, ← interpWorld_prod_eq]
  exact hExit exitBlk exitArgs ⟨w₁'.mem, (w₁'.user, w.user.2)⟩ hMem ⟨hEP, hPre.2⟩

/-- Well-founded multi-exit loop rule for `RegionLiftTerm` over a measure
    `μ : List Val → WorldState S → Nat` (completely fuel-free!).

Back-edge jumps to `rv.entry` strictly decrease `μ` and preserve `inv`, while any exit in
`rv.exits` discharges `exitPost`. -/
theorem regionLiftTerm_loop {S : Type} {spec : ShallowState S Prop_} {rv : RegionView}
    (inv : List Val → WorldState S → Prop) (μ : List Val → WorldState S → Nat)
    (exitPost : RegionPost S)
    (hBody : ∀ (m : Nat),
      RegionLiftTerm A lm envCtx cfg fn ab post tailPost onExit spec
        { entry := rv.entry, bodyBlocks := rv.bodyBlocks, exits := rv.entry :: rv.exits }
        (fun args w => inv args w ∧ μ args w = m)
        (fun b args' w' =>
          (b = rv.entry ∧ inv args' w' ∧ μ args' w' < m) ∨
          (b ∈ rv.exits ∧ exitPost b args' w'))) :
    RegionLiftTerm A lm envCtx cfg fn ab post tailPost onExit spec rv inv exitPost := by
  intro args w F hInv hExit
  have hInd : ∀ (m : Nat) (args : List Val) (w : WorldState S) (F : Prop_),
      inv args w → μ args w = m →
      (∀ exitBlk exitArgs w',
        exitBlk ∈ rv.exits → exitPost exitBlk exitArgs w' →
        A.logic.Entails (A.logic.sepConj (interpWorld (L := A.logic) spec w') F)
          (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit exitBlk exitArgs)) →
      A.logic.Entails (A.logic.sepConj (interpWorld (L := A.logic) spec w) F)
        (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit rv.entry args) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro args w F hInv hm hExit
      apply hBody m args w F ⟨hInv, hm⟩
      intro exitBlk exitArgs w' _hMem hPost
      rcases hPost with ⟨rfl, hInv', hlt⟩ | ⟨hExitMem, hExitPost⟩
      · exact ih (μ exitArgs w') hlt exitArgs w' F hInv' rfl hExit
      · exact hExit exitBlk exitArgs w' hExitMem hExitPost
  exact hInd (μ args w) args w F hInv rfl hExit

/-- Lift a closed `RegionLiftTerm` (`rv.entry = fn.entry`, `rv.exits = []`) directly to
    `wpFnTerm`. -/
theorem wpFnTerm_of_regionLiftTerm {S : Type} {spec : ShallowState S Prop_} {rv : RegionView}
    {pre : List Val → WorldState S → Prop} {exitPost : RegionPost S}
    (hEntry : rv.entry = fn.entry) (hExits : rv.exits = [])
    (hLift : RegionLiftTerm A lm envCtx cfg fn ab post tailPost onExit spec rv pre exitPost)
    {args : List Val} {w : WorldState S} {F : Prop_} (hPre : pre args w) :
    A.logic.Entails (A.logic.sepConj (interpWorld (L := A.logic) spec w) F)
      (wpFnTerm A lm envCtx cfg fn ab post tailPost onExit args) := by
  rw [wpFnTerm, ← hEntry]
  apply hLift args w F hPre
  intro _ _ _ hMem _
  simp [hExits] at hMem

/-! ## 5. Flat CFG Invariant Tables (`*_of_cfgTable*`)

Design adopted from Kraken's `MachineWP.cfg` flat CFG invariant-table approach (`AeneasVerif/kraken`),
re-implemented cleanly for ProofLib V4's Knaster-Tarski `wpBlockTerm` and `RegionLiftTerm`.

Instead of nesting `regionLiftTerm_seq` / `regionLiftTerm_then_link` / `regionLiftTerm_loop`
combinators on multi-loop, diamond-join, switch-dispatcher, or irreducible CFGs, the user supplies
a single flat invariant table `T : BlockId → List Val → WorldState S → Prop` and a variant `μ`
(either `Nat` or an arbitrary `WellFounded` relation `R`, such as `Prod.Lex` for nested loops).
Each block (or cutpoint in `blocks`) is verified independently as a standalone VC; pair with
`v4_cfg_cases` and `v4_vcgen` in `ProofLib.Core.V4.Tactics.CfgCases`. -/

/-- Well-founded flat CFG invariant-table induction for `wpBlockTerm` over `WorldState S`
    (design adopted from Kraken's `MachineWP.cfg` flat invariant-table approach).

    Generalizes `wpBlockTerm_of_cfgTable` to an arbitrary well-founded relation `R : α → α → Prop`
    and rank `rank : BlockId → List Val → WorldState S → α` (e.g. `Prod.Lex` lexicographic ranks
    for nested loops). -/
theorem wpBlockTerm_of_cfgTable_wf {S α : Type} {spec : ShallowState S Prop_}
    {R : α → α → Prop} (hWf : WellFounded R)
    (T : BlockId → List Val → WorldState S → Prop)
    (rank : BlockId → List Val → WorldState S → α)
    (hStep : ∀ (b : BlockId) (args : List Val) (w : WorldState S) (F : Prop_) (r : α),
      T b args w → rank b args w = r →
      (∀ (b' : BlockId) (args' : List Val) (w' : WorldState S),
        T b' args' w' → R (rank b' args' w') r →
        A.logic.Entails (A.logic.sepConj (interpWorld (L := A.logic) spec w') F)
          (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit b' args')) →
      A.logic.Entails (A.logic.sepConj (interpWorld (L := A.logic) spec w) F)
        (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit b args))
    {b : BlockId} {args : List Val} {w : WorldState S} {F : Prop_}
    (hInit : T b args w) :
    A.logic.Entails (A.logic.sepConj (interpWorld (L := A.logic) spec w) F)
      (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit b args) := by
  have hInd : ∀ (r : α) (b : BlockId) (args : List Val) (w : WorldState S) (F : Prop_),
      T b args w → rank b args w = r →
      A.logic.Entails (A.logic.sepConj (interpWorld (L := A.logic) spec w) F)
        (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit b args) := by
    intro r
    induction r using hWf.induction with
    | h r ih =>
      intro b args w F hT hr
      exact hStep b args w F r hT hr fun b' args' w' hT' hLt =>
        ih (rank b' args' w') hLt b' args' w' F hT' rfl
  exact hInd (rank b args w) b args w F hInit rfl

/-- Flat CFG invariant-table induction for `wpBlockTerm` over `WorldState S` with a `Nat` variant
    `μ : BlockId → List Val → WorldState S → Nat` (design adopted from Kraken's `MachineWP.cfg`). -/
theorem wpBlockTerm_of_cfgTable {S : Type} {spec : ShallowState S Prop_}
    (T : BlockId → List Val → WorldState S → Prop)
    (μ : BlockId → List Val → WorldState S → Nat)
    (hStep : ∀ (b : BlockId) (args : List Val) (w : WorldState S) (F : Prop_) (m : Nat),
      T b args w → μ b args w = m →
      (∀ (b' : BlockId) (args' : List Val) (w' : WorldState S),
        T b' args' w' → μ b' args' w' < m →
        A.logic.Entails (A.logic.sepConj (interpWorld (L := A.logic) spec w') F)
          (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit b' args')) →
      A.logic.Entails (A.logic.sepConj (interpWorld (L := A.logic) spec w) F)
        (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit b args))
    {b : BlockId} {args : List Val} {w : WorldState S} {F : Prop_}
    (hInit : T b args w) :
    A.logic.Entails (A.logic.sepConj (interpWorld (L := A.logic) spec w) F)
      (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit b args) :=
  wpBlockTerm_of_cfgTable_wf Nat.lt_wfRel.wf T μ hStep hInit

/-- Whole-function flat CFG invariant-table induction for `wpFnTerm` with a `Nat` variant
    (design adopted from Kraken's `MachineWP.cfg`). -/
theorem wpFnTerm_of_cfgTable {S : Type} {spec : ShallowState S Prop_}
    (T : BlockId → List Val → WorldState S → Prop)
    (μ : BlockId → List Val → WorldState S → Nat)
    (hStep : ∀ (b : BlockId) (args : List Val) (w : WorldState S) (F : Prop_) (m : Nat),
      T b args w → μ b args w = m →
      (∀ (b' : BlockId) (args' : List Val) (w' : WorldState S),
        T b' args' w' → μ b' args' w' < m →
        A.logic.Entails (A.logic.sepConj (interpWorld (L := A.logic) spec w') F)
          (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit b' args')) →
      A.logic.Entails (A.logic.sepConj (interpWorld (L := A.logic) spec w) F)
        (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit b args))
    {args : List Val} {w : WorldState S} {F : Prop_}
    (hInit : T fn.entry args w) :
    A.logic.Entails (A.logic.sepConj (interpWorld (L := A.logic) spec w) F)
      (wpFnTerm A lm envCtx cfg fn ab post tailPost onExit args) :=
  wpBlockTerm_of_cfgTable T μ hStep hInit

/-- Whole-function well-founded flat CFG invariant-table induction for `wpFnTerm`
    (design adopted from Kraken's `MachineWP.cfg`). -/
theorem wpFnTerm_of_cfgTable_wf {S α : Type} {spec : ShallowState S Prop_}
    {R : α → α → Prop} (hWf : WellFounded R)
    (T : BlockId → List Val → WorldState S → Prop)
    (rank : BlockId → List Val → WorldState S → α)
    (hStep : ∀ (b : BlockId) (args : List Val) (w : WorldState S) (F : Prop_) (r : α),
      T b args w → rank b args w = r →
      (∀ (b' : BlockId) (args' : List Val) (w' : WorldState S),
        T b' args' w' → R (rank b' args' w') r →
        A.logic.Entails (A.logic.sepConj (interpWorld (L := A.logic) spec w') F)
          (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit b' args')) →
      A.logic.Entails (A.logic.sepConj (interpWorld (L := A.logic) spec w) F)
        (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit b args))
    {args : List Val} {w : WorldState S} {F : Prop_}
    (hInit : T fn.entry args w) :
    A.logic.Entails (A.logic.sepConj (interpWorld (L := A.logic) spec w) F)
      (wpFnTerm A lm envCtx cfg fn ab post tailPost onExit args) :=
  wpBlockTerm_of_cfgTable_wf hWf T rank hStep hInit

/-- Cutpoint-restricted flat CFG invariant-table induction for `wpBlockTerm` over an explicit finite
    list `blocks` of invariant-bearing blocks (design adopted from Kraken's `MachineWP.cfg`).

    Carrying `b ∈ blocks` directly in `hStep` allows `v4_cfg_cases` to split `b` into one named
    VC per cutpoint (`case block_<id>`) automatically with zero extra arguments; non-cutpoint
    straight-line blocks can be stepped through inline inside their predecessor cutpoint VC. -/
theorem wpBlockTerm_of_cfgTable_blocks {S : Type} {spec : ShallowState S Prop_}
    (blocks : List BlockId)
    (T : BlockId → List Val → WorldState S → Prop)
    (μ : BlockId → List Val → WorldState S → Nat)
    (hStep : ∀ (b : BlockId), b ∈ blocks →
      ∀ (args : List Val) (w : WorldState S) (F : Prop_) (m : Nat),
      T b args w → μ b args w = m →
      (∀ (b' : BlockId), b' ∈ blocks →
        ∀ (args' : List Val) (w' : WorldState S),
        T b' args' w' → μ b' args' w' < m →
        A.logic.Entails (A.logic.sepConj (interpWorld (L := A.logic) spec w') F)
          (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit b' args')) →
      A.logic.Entails (A.logic.sepConj (interpWorld (L := A.logic) spec w) F)
        (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit b args))
    {b : BlockId} {args : List Val} {w : WorldState S} {F : Prop_}
    (hMem : b ∈ blocks) (hInit : T b args w) :
    A.logic.Entails (A.logic.sepConj (interpWorld (L := A.logic) spec w) F)
      (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit b args) :=
  wpBlockTerm_of_cfgTable
    (fun b args w => b ∈ blocks ∧ T b args w) μ
    (fun b args w F m ⟨hb, hT⟩ hm hJump =>
      hStep b hb args w F m hT hm fun b' hb' args' w' hT' hlt =>
        hJump b' args' w' ⟨hb', hT'⟩ hlt)
    ⟨hMem, hInit⟩

/-- Cutpoint-restricted whole-function flat CFG invariant-table induction for `wpFnTerm`
    (design adopted from Kraken's `MachineWP.cfg`). -/
theorem wpFnTerm_of_cfgTable_blocks {S : Type} {spec : ShallowState S Prop_}
    (blocks : List BlockId)
    (T : BlockId → List Val → WorldState S → Prop)
    (μ : BlockId → List Val → WorldState S → Nat)
    (hStep : ∀ (b : BlockId), b ∈ blocks →
      ∀ (args : List Val) (w : WorldState S) (F : Prop_) (m : Nat),
      T b args w → μ b args w = m →
      (∀ (b' : BlockId), b' ∈ blocks →
        ∀ (args' : List Val) (w' : WorldState S),
        T b' args' w' → μ b' args' w' < m →
        A.logic.Entails (A.logic.sepConj (interpWorld (L := A.logic) spec w') F)
          (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit b' args')) →
      A.logic.Entails (A.logic.sepConj (interpWorld (L := A.logic) spec w) F)
        (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit b args))
    {args : List Val} {w : WorldState S} {F : Prop_}
    (hMem : fn.entry ∈ blocks) (hInit : T fn.entry args w) :
    A.logic.Entails (A.logic.sepConj (interpWorld (L := A.logic) spec w) F)
      (wpFnTerm A lm envCtx cfg fn ab post tailPost onExit args) :=
  wpBlockTerm_of_cfgTable_blocks blocks T μ hStep hMem hInit

/-- Well-founded flat CFG invariant-table induction for a multi-exit `RegionLiftTerm`
    (design adopted from Kraken's `MachineWP.cfg`).

    Each internal block `b` may either jump to another internal table entry `b'` with strictly
    smaller well-founded rank `R (rank b' args' w') r`, or leave the region via any exit
    `exitBlk ∈ rv.exits` establishing `exitPost exitBlk exitArgs w'`. -/
theorem regionLiftTerm_of_cfgTable_wf {S α : Type} {spec : ShallowState S Prop_} {rv : RegionView}
    {R : α → α → Prop} (hWf : WellFounded R)
    (T : BlockId → List Val → WorldState S → Prop)
    (rank : BlockId → List Val → WorldState S → α)
    {pre : List Val → WorldState S → Prop} {exitPost : RegionPost S}
    (hEntry : ∀ args w, pre args w → T rv.entry args w)
    (hStep : ∀ (b : BlockId) (args : List Val) (w : WorldState S) (F : Prop_) (r : α),
      T b args w → rank b args w = r →
      (∀ (b' : BlockId) (args' : List Val) (w' : WorldState S),
        T b' args' w' → R (rank b' args' w') r →
        A.logic.Entails (A.logic.sepConj (interpWorld (L := A.logic) spec w') F)
          (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit b' args')) →
      (∀ (exitBlk : BlockId) (exitArgs : List Val) (w' : WorldState S),
        exitBlk ∈ rv.exits → exitPost exitBlk exitArgs w' →
        A.logic.Entails (A.logic.sepConj (interpWorld (L := A.logic) spec w') F)
          (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit exitBlk exitArgs)) →
      A.logic.Entails (A.logic.sepConj (interpWorld (L := A.logic) spec w) F)
        (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit b args)) :
    RegionLiftTerm A lm envCtx cfg fn ab post tailPost onExit spec rv pre exitPost := by
  intro args w F hPre hExit
  have hInd : ∀ (r : α) (b : BlockId) (a' : List Val) (w' : WorldState S),
      T b a' w' → rank b a' w' = r →
      A.logic.Entails (A.logic.sepConj (interpWorld (L := A.logic) spec w') F)
        (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit b a') := by
    intro r
    induction r using hWf.induction with
    | h r ih =>
      intro b a' w' hT hr
      exact hStep b a' w' F r hT hr
        (fun b' a'' w'' hT' hlt => ih (rank b' a'' w'') hlt b' a'' w'' hT' rfl)
        hExit
  exact hInd (rank rv.entry args w) rv.entry args w (hEntry args w hPre) rfl

/-- Flat CFG invariant-table induction for a multi-exit `RegionLiftTerm` with a `Nat` variant
    (design adopted from Kraken's `MachineWP.cfg`). -/
theorem regionLiftTerm_of_cfgTable {S : Type} {spec : ShallowState S Prop_} {rv : RegionView}
    (T : BlockId → List Val → WorldState S → Prop)
    (μ : BlockId → List Val → WorldState S → Nat)
    {pre : List Val → WorldState S → Prop} {exitPost : RegionPost S}
    (hEntry : ∀ args w, pre args w → T rv.entry args w)
    (hStep : ∀ (b : BlockId) (args : List Val) (w : WorldState S) (F : Prop_) (m : Nat),
      T b args w → μ b args w = m →
      (∀ (b' : BlockId) (args' : List Val) (w' : WorldState S),
        T b' args' w' → μ b' args' w' < m →
        A.logic.Entails (A.logic.sepConj (interpWorld (L := A.logic) spec w') F)
          (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit b' args')) →
      (∀ (exitBlk : BlockId) (exitArgs : List Val) (w' : WorldState S),
        exitBlk ∈ rv.exits → exitPost exitBlk exitArgs w' →
        A.logic.Entails (A.logic.sepConj (interpWorld (L := A.logic) spec w') F)
          (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit exitBlk exitArgs)) →
      A.logic.Entails (A.logic.sepConj (interpWorld (L := A.logic) spec w) F)
        (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit b args)) :
    RegionLiftTerm A lm envCtx cfg fn ab post tailPost onExit spec rv pre exitPost :=
  regionLiftTerm_of_cfgTable_wf Nat.lt_wfRel.wf T μ hEntry hStep

/-- Cutpoint-restricted flat CFG invariant-table induction for a multi-exit `RegionLiftTerm`
    over an explicit list `blocks` (design adopted from Kraken's `MachineWP.cfg`). -/
theorem regionLiftTerm_of_cfgTable_blocks {S : Type} {spec : ShallowState S Prop_} {rv : RegionView}
    (blocks : List BlockId)
    (T : BlockId → List Val → WorldState S → Prop)
    (μ : BlockId → List Val → WorldState S → Nat)
    {pre : List Val → WorldState S → Prop} {exitPost : RegionPost S}
    (hEntryMem : rv.entry ∈ blocks)
    (hEntry : ∀ args w, pre args w → T rv.entry args w)
    (hStep : ∀ (b : BlockId), b ∈ blocks →
      ∀ (args : List Val) (w : WorldState S) (F : Prop_) (m : Nat),
      T b args w → μ b args w = m →
      (∀ (b' : BlockId), b' ∈ blocks →
        ∀ (args' : List Val) (w' : WorldState S),
        T b' args' w' → μ b' args' w' < m →
        A.logic.Entails (A.logic.sepConj (interpWorld (L := A.logic) spec w') F)
          (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit b' args')) →
      (∀ (exitBlk : BlockId) (exitArgs : List Val) (w' : WorldState S),
        exitBlk ∈ rv.exits → exitPost exitBlk exitArgs w' →
        A.logic.Entails (A.logic.sepConj (interpWorld (L := A.logic) spec w') F)
          (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit exitBlk exitArgs)) →
      A.logic.Entails (A.logic.sepConj (interpWorld (L := A.logic) spec w) F)
        (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit b args)) :
    RegionLiftTerm A lm envCtx cfg fn ab post tailPost onExit spec rv pre exitPost :=
  regionLiftTerm_of_cfgTable
    (fun b args w => b ∈ blocks ∧ T b args w) μ
    (fun args w hPre => ⟨hEntryMem, hEntry args w hPre⟩)
    (fun b args w F m ⟨hb, hT⟩ hm hJump hExit =>
      hStep b hb args w F m hT hm
        (fun b' hb' args' w' hT' hlt => hJump b' args' w' ⟨hb', hT'⟩ hlt)
        hExit)

/-- Direct separation-logic (`Prop_`) flat CFG invariant-table induction for `wpBlockTerm`
    with a `Nat` variant (design adopted from Kraken's `MachineWP.cfg`).

    Useful for flat/non-Shallow or alloca-heavy functions where the invariant directly carries
    separation-logic resources `T : BlockId → List Val → Nat → Prop_`. -/
theorem wpBlockTerm_of_cfgTable_sep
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

/-- Whole-function direct separation-logic (`Prop_`) flat CFG invariant-table induction for
    `wpFnTerm` (design adopted from Kraken's `MachineWP.cfg`). -/
theorem wpFnTerm_of_cfgTable_sep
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
  wpBlockTerm_of_cfgTable_sep T hStep fn.entry args m

/-! ## 6. Ghost-Update `tailrec_loop` Combinators

Design adopted from Kraken's `OmniSemantics.tailrec_loop` (`AeneasVerif/kraken`), re-implemented
cleanly for ProofLib V4's `RegionLiftTerm` and `wpBlockTerm`.

Instead of threading an explicit accumulator from loop entry to exit and proving a separate
accumulator-to-result equivalence, each back-edge updates a ghost parameter `g ↦ g'` (with
strictly decreasing measure) and proves a one-step suffix-update implication
`onExit g' → onExit g`. -/

/-- Well-founded ghost-update tail-recursive loop rule for `RegionLiftTerm`
    (design adopted from Kraken's `OmniSemantics.tailrec_loop`). -/
theorem regionLiftTerm_tailrec_loop_wf {S G α : Type} {spec : ShallowState S Prop_}
    {rv : RegionView} {R : α → α → Prop} (hWf : WellFounded R)
    (inv : G → List Val → WorldState S → Prop)
    (rank : G → List Val → WorldState S → α)
    (onExitLoop : G → RegionPost S)
    (hBody : ∀ (g : G) (r : α),
      RegionLiftTerm A lm envCtx cfg fn ab post tailPost onExit spec
        { entry := rv.entry, bodyBlocks := rv.bodyBlocks, exits := rv.entry :: rv.exits }
        (fun args w => inv g args w ∧ rank g args w = r)
        (fun b args' w' =>
          (b = rv.entry ∧ ∃ g' : G, inv g' args' w' ∧ R (rank g' args' w') r ∧
            (∀ exitBlk exitArgs wOut, exitBlk ∈ rv.exits →
              onExitLoop g' exitBlk exitArgs wOut → onExitLoop g exitBlk exitArgs wOut)) ∨
          (b ∈ rv.exits ∧ onExitLoop g b args' w')))
    (g₀ : G) :
    RegionLiftTerm A lm envCtx cfg fn ab post tailPost onExit spec rv (inv g₀) (onExitLoop g₀) := by
  have hInd : ∀ (r : α) (g : G) (args : List Val) (w : WorldState S) (F : Prop_),
      inv g args w → rank g args w = r →
      (∀ exitBlk exitArgs w',
        exitBlk ∈ rv.exits → onExitLoop g exitBlk exitArgs w' →
        A.logic.Entails (A.logic.sepConj (interpWorld (L := A.logic) spec w') F)
          (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit exitBlk exitArgs)) →
      A.logic.Entails (A.logic.sepConj (interpWorld (L := A.logic) spec w) F)
        (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit rv.entry args) := by
    intro r
    induction r using hWf.induction with
    | h r ih =>
      intro g args w F hInv hr hExit
      apply hBody g r args w F ⟨hInv, hr⟩
      intro exitBlk exitArgs w' _hMem hPost
      rcases hPost with ⟨rfl, g', hInv', hlt, hLift⟩ | ⟨hExitMem, hExitPost⟩
      · exact ih (rank g' exitArgs w') hlt g' exitArgs w' F hInv' rfl fun eb ea ew hMem hEP' =>
          hExit eb ea ew hMem (hLift eb ea ew hMem hEP')
      · exact hExit exitBlk exitArgs w' hExitMem hExitPost
  intro args w F hInv hExit
  exact hInd (rank g₀ args w) g₀ args w F hInv rfl hExit

/-- Ghost-update tail-recursive loop rule for `RegionLiftTerm` with a `Nat` measure
    (design adopted from Kraken's `OmniSemantics.tailrec_loop`). -/
theorem regionLiftTerm_tailrec_loop {S G : Type} {spec : ShallowState S Prop_} {rv : RegionView}
    (inv : G → List Val → WorldState S → Prop)
    (μ : G → List Val → WorldState S → Nat)
    (onExitLoop : G → RegionPost S)
    (hBody : ∀ (g : G) (m : Nat),
      RegionLiftTerm A lm envCtx cfg fn ab post tailPost onExit spec
        { entry := rv.entry, bodyBlocks := rv.bodyBlocks, exits := rv.entry :: rv.exits }
        (fun args w => inv g args w ∧ μ g args w = m)
        (fun b args' w' =>
          (b = rv.entry ∧ ∃ g' : G, inv g' args' w' ∧ μ g' args' w' < m ∧
            (∀ exitBlk exitArgs wOut, exitBlk ∈ rv.exits →
              onExitLoop g' exitBlk exitArgs wOut → onExitLoop g exitBlk exitArgs wOut)) ∨
          (b ∈ rv.exits ∧ onExitLoop g b args' w')))
    (g₀ : G) :
    RegionLiftTerm A lm envCtx cfg fn ab post tailPost onExit spec rv (inv g₀) (onExitLoop g₀) :=
  regionLiftTerm_tailrec_loop_wf Nat.lt_wfRel.wf inv μ onExitLoop hBody g₀

/-- Direct `wpBlockTerm` ghost-update tail-recursive loop rule without a `RegionView` wrapper
    (design adopted from Kraken's `OmniSemantics.tailrec_loop`). -/
theorem wpBlockTerm_tailrec_loop {S G : Type} {spec : ShallowState S Prop_}
    (loopHdr : BlockId)
    (inv : G → List Val → WorldState S → Prop)
    (μ : G → List Val → WorldState S → Nat)
    (postOf : G → List Val → Prop_)
    (hBody : ∀ (g : G) (m : Nat) (args : List Val) (w : WorldState S) (F : Prop_),
      inv g args w → μ g args w = m →
      (∀ (g' : G) (args' : List Val) (w' : WorldState S),
        inv g' args' w' → μ g' args' w' < m →
        (∀ rs, A.logic.Entails (postOf g' rs) (postOf g rs)) →
        A.logic.Entails (A.logic.sepConj (interpWorld (L := A.logic) spec w') F)
          (wpBlockTerm A lm envCtx cfg fn ab (postOf g) tailPost onExit loopHdr args')) →
      A.logic.Entails (A.logic.sepConj (interpWorld (L := A.logic) spec w) F)
        (wpBlockTerm A lm envCtx cfg fn ab (postOf g) tailPost onExit loopHdr args))
    {g₀ : G} {args : List Val} {w : WorldState S} {F : Prop_}
    (hInit : inv g₀ args w) :
    A.logic.Entails (A.logic.sepConj (interpWorld (L := A.logic) spec w) F)
      (wpBlockTerm A lm envCtx cfg fn ab (postOf g₀) tailPost onExit loopHdr args) := by
  have hInd : ∀ (m : Nat) (g : G) (args : List Val) (w : WorldState S) (F : Prop_),
      inv g args w → μ g args w = m →
      A.logic.Entails (A.logic.sepConj (interpWorld (L := A.logic) spec w) F)
        (wpBlockTerm A lm envCtx cfg fn ab (postOf g) tailPost onExit loopHdr args) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro g args w F hInv hm
      exact hBody g m args w F hInv hm fun g' args' w' hInv' hlt hPostLift =>
        A.logic.entails_trans (ih (μ g' args' w') hlt g' args' w' F hInv' rfl)
          (wpBlockTerm_mono A lm envCtx cfg fn ab hPostLift
            (fun _ => A.logic.entails_rfl) (fun _ _ h => h) loopHdr args')
  exact hInd (μ g₀ args w) g₀ args w F hInit rfl

end

end

private example (tbl : FdTable) (s : FdStream) (data : Bytes) (count newPos : Nat) :
    ((((((tbl.openFd 3#32 s).writeFd 3#32 data).1.seekFd 3#32 newPos).readFd 3#32 count).1.closeFd 3#32) 1#32) =
      tbl 1#32 :=
  rfl

end ProofLib.V4.Shallow
