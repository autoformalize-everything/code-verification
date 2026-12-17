/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.IPM.Core

/-!
# Architecture-Neutral Instruction-Level Hoare & Context Combinators (`ProofLib.Logic.HoareCore`)

- **Layer / Role**: Untrusted verification infrastructure (`ProofLib:Core`, zero ISA-specific and
  zero `Iris` imports).
- **Purpose**: Factors the ISA-neutral single-exit Hoare judgment (`ReachesAtG`), structural
  consequence/framing/branching/loop combinators, and persistent-code-context continuation rules
  (`step_code_in_ctx`, `step_code_regs_in_ctx`, `step_code_regs_res_in_ctx`,
  `step_code_regs_uninit_read_in_ctx`, `step_code_regs_ptsTo_write_in_ctx`, `with_cur_regs`) over
  any `[IpmLogic Prop_]` separation-logic carrier paired with an `ExecHoareArch Prop_` record.
-/

set_option autoImplicit false

public section

namespace AtomSep

open AtomSep.IPM

/-! ## 1. Architecture-Neutral Execution Hoare Interface (`ExecHoareArch`) -/

/-- Architecture-neutral interface exposing a continuation-passing execution judgment `reaches`,
    code ownership `codeAt`, and register-bank ownership `regsOwn` over any `[IpmLogic Prop_]`
    separation-logic carrier. -/
structure ExecHoareArch (Prop_ : Type) [L : IpmLogic Prop_] where
  /-- Per-run configuration (e.g., exit-outcome postcondition). -/
  Cfg : Type
  /-- Architectural register bank. -/
  Regs : Type
  /-- Continuation-passing Hoare execution judgment starting at `pc`. -/
  reaches : Cfg → BitVec 64 → Prop_ → (BitVec 64 → Prop_) → Prop
  /-- Byte-slice read-execute code ownership. -/
  codeAt : BitVec 64 → List (BitVec 8) → Prop_
  /-- Architectural register-bank ownership. -/
  regsOwn : Regs → Prop_
  /-- Zero-step reflexivity. -/
  reaches_refl : ∀ (cfg : Cfg) (pc : BitVec 64) (P : Prop_),
    reaches cfg pc P (fun pc' => L.sepConj (L.pure (pc' = pc)) P)
  /-- Sequential composition (continuation bind). -/
  reaches_trans : ∀ {cfg : Cfg} {pc : BitVec 64} {P : Prop_} {mid post : BitVec 64 → Prop_},
    reaches cfg pc P mid →
    (∀ pc', reaches cfg pc' (mid pc') post) →
    reaches cfg pc P post
  /-- Right frame rule. -/
  reaches_frame : ∀ {cfg : Cfg} {pc : BitVec 64} {P : Prop_} (R : Prop_) {post : BitVec 64 → Prop_},
    reaches cfg pc P post →
    reaches cfg pc (L.sepConj P R) (fun pc' => L.sepConj (post pc') R)
  /-- Precondition strengthening. -/
  reaches_mono_pre : ∀ {cfg : Cfg} {pc : BitVec 64} {P P' : Prop_} {post : BitVec 64 → Prop_},
    L.Entails P' P →
    reaches cfg pc P post →
    reaches cfg pc P' post
  /-- Postcondition weakening. -/
  reaches_mono_post : ∀ {cfg : Cfg} {pc : BitVec 64} {P : Prop_} {post post' : BitVec 64 → Prop_},
    (∀ pc', L.Entails (post pc') (post' pc')) →
    reaches cfg pc P post →
    reaches cfg pc P post'
  /-- Pure precondition elimination. -/
  reaches_pure_left : ∀ {φ : Prop} {cfg : Cfg} {pc : BitVec 64} {P : Prop_} {post : BitVec 64 → Prop_},
    (φ → reaches cfg pc P post) →
    reaches cfg pc (L.sepConj (L.pure φ) P) post
  /-- Basic-update precondition elimination. -/
  reaches_bupd_left : ∀ {cfg : Cfg} {pc : BitVec 64} {P Q : Prop_} {post : BitVec 64 → Prop_},
    L.Entails P (L.bupd Q) →
    reaches cfg pc Q post →
    reaches cfg pc P post
  /-- Basic-update postcondition elimination. -/
  reaches_bupd_post : ∀ {cfg : Cfg} {pc : BitVec 64} {P : Prop_} {post : BitVec 64 → Prop_},
    reaches cfg pc P (fun pc' => L.bupd (post pc')) →
    reaches cfg pc P post
  /-- Materialize an uninitialized writable byte range into arbitrary initialized bytes. -/
  reaches_materialize_uninit : ∀ {cfg : Cfg} {pc : BitVec 64}
    (addr : BitVec 64) (len : Nat) {R : Prop_} {post : BitVec 64 → Prop_},
    (∀ bs : List (BitVec 8), bs.length = len →
      reaches cfg pc (L.sepConj (L.ptsTo addr .full bs) R) post) →
    reaches cfg pc (L.sepConj (L.ptsToUninit addr len) R) post

/-! ## 2. Single-Exit Block Judgment (`ReachesAtG`) & Structural / Loop Combinators -/

/-- Single-exit specialization of `A.reaches`: starting at `pc` under `P`, execution safely reaches
    `nextPc` establishing `Q` (or terminates cleanly according to `cfg`). -/
@[expose] def ReachesAtG {Prop_ : Type} [L : IpmLogic Prop_] (A : ExecHoareArch Prop_)
    (cfg : A.Cfg) (pc nextPc : BitVec 64) (P Q : Prop_) : Prop :=
  A.reaches cfg pc P (fun pc' => L.sepConj (L.pure (pc' = nextPc)) Q)

namespace ExecHoareArch

section GenericCombinators

variable {Prop_ : Type} [L : IpmLogic Prop_] {A : ExecHoareArch Prop_}

private theorem extract_pers_eq {ctx Q : Prop_}
    (hpers : L.Persistent ctx) (h : L.Entails ctx Q) :
    ctx = L.sepConj Q ctx := by
  have hdup : ctx = L.sepConj ctx ctx := by
    simpa only [L.pers_eq_self ctx hpers] using L.pers_dup_box ctx
  exact L.entails_antisymm
    (L.entails_trans (IpmLogic.entails_of_eq hdup) (IpmLogic.sepConj_mono_left ctx h))
    (IpmLogic.sepConj_elim_right Q ctx)

/-- Sequence a single-target `reaches` step (`fun pc' => ⌜pc' = nextPc⌝ ∗ Q`) with a continuation
    starting at `nextPc`. -/
theorem bind_at {cfg : A.Cfg} {pc nextPc : BitVec 64}
    {P Q : Prop_} {post : BitVec 64 → Prop_}
    (h1 : A.reaches cfg pc P (fun pc' => L.sepConj (L.pure (pc' = nextPc)) Q))
    (h2 : A.reaches cfg nextPc Q post) :
    A.reaches cfg pc P post :=
  A.reaches_trans h1 fun _ => A.reaches_pure_left fun heq => heq ▸ h2

/-- Case-split a `reaches` goal on a boolean branch condition `c : Bool`. -/
theorem branch_bool (c : Bool) {cfg : A.Cfg} {pc : BitVec 64}
    {P : Prop_} {post : BitVec 64 → Prop_}
    (ht : c = true → A.reaches cfg pc P post)
    (hf : c = false → A.reaches cfg pc P post) :
    A.reaches cfg pc P post := by
  cases c
  · exact hf rfl
  · exact ht rfl

/-- Rule of consequence for `A.reaches`: strengthen precondition and weaken postcondition. -/
theorem conseq {cfg : A.Cfg} {pc : BitVec 64}
    {P P' : Prop_} {post post' : BitVec 64 → Prop_}
    (hpre : L.Entails P P')
    (hpost : ∀ pc', L.Entails (post' pc') (post pc'))
    (h : A.reaches cfg pc P' post') :
    A.reaches cfg pc P post :=
  A.reaches_mono_pre hpre (A.reaches_mono_post hpost h)

/-- Left frame rule for `A.reaches`: preserve an untouched resource `F` on the left. -/
theorem frame_left {cfg : A.Cfg} {pc : BitVec 64}
    {P : Prop_} (F : Prop_) {post : BitVec 64 → Prop_}
    (h : A.reaches cfg pc P post) :
    A.reaches cfg pc (L.sepConj F P) (fun pc' => L.sepConj F (post pc')) := by
  rw [L.sepConj_comm F P]
  refine A.reaches_mono_post (fun pc' => IpmLogic.entails_of_eq (L.sepConj_comm (post pc') F)) ?_
  exact A.reaches_frame F h

/-- Name the current register bank `rb` inside a `reaches` goal without rewriting or duplicating
    the register-update expression. -/
theorem with_cur_regs {cfg : A.Cfg} {pc : BitVec 64}
    {ctx rest : Prop_} {rb : A.Regs} {post : BitVec 64 → Prop_}
    (h : let r := rb; A.reaches cfg pc (L.sepConj ctx (L.sepConj (A.regsOwn r) rest)) post) :
    A.reaches cfg pc (L.sepConj ctx (L.sepConj (A.regsOwn rb) rest)) post :=
  h

/-- Counted `Nat` loop combinator for `A.reaches`: repeats a single-exit loop body `n` times at
    `pc`, then finishes via `hbase` at `Inv 0`. -/
theorem loop_nat {cfg : A.Cfg} {pc : BitVec 64}
    (Inv : Nat → Prop_) {post : BitVec 64 → Prop_}
    (hbase : A.reaches cfg pc (Inv 0) post)
    (hstep : ∀ n, ReachesAtG A cfg pc pc (Inv (n + 1)) (Inv n)) :
    ∀ n, A.reaches cfg pc (Inv n) post := by
  intro n
  induction n with
  | zero => exact hbase
  | succ n ih => exact bind_at (hstep n) ih

/-- Well-founded loop combinator for `A.reaches`. -/
theorem loop_wf {α : Type _} {r : α → α → Prop} (hwf : WellFounded r)
    {cfg : A.Cfg} {pc : BitVec 64}
    (Inv : α → Prop_) {post : BitVec 64 → Prop_}
    (hstep : ∀ a, (∀ b, r b a → A.reaches cfg pc (Inv b) post) →
      A.reaches cfg pc (Inv a) post) :
    ∀ a, A.reaches cfg pc (Inv a) post :=
  hwf.fix hstep

/-! ## 3. Persistent-Code-Context Continuation Combinators (`*_in_ctx`) -/

/-- Execute any single-exit step `(codeAt pc codeBs ∗ P) → Q` inside a persistent code context
    `ctx` with frame `R`. -/
theorem step_code_in_ctx {cfg : A.Cfg} {pc nextPc : BitVec 64}
    {ctx P Q R : Prop_} {codeBs : List (BitVec 8)} {post : BitVec 64 → Prop_}
    (hpers : L.Persistent ctx)
    (hcode : L.Entails ctx (A.codeAt pc codeBs))
    (hstep : ReachesAtG A cfg pc nextPc (L.sepConj (A.codeAt pc codeBs) P) Q)
    (hcont : A.reaches cfg nextPc (L.sepConj ctx (L.sepConj Q R)) post) :
    A.reaches cfg pc (L.sepConj ctx (L.sepConj P R)) post := by
  have hpre : L.sepConj ctx (L.sepConj P R) =
      L.sepConj (L.sepConj (A.codeAt pc codeBs) P) (L.sepConj ctx R) := by
    conv => lhs; rw [extract_pers_eq hpers hcode]
    rw [L.sepConj_assoc, IpmLogic.sepConj_left_comm ctx P R, ← L.sepConj_assoc]
  rw [hpre]
  refine A.reaches_trans (A.reaches_frame (L.sepConj ctx R) hstep) fun pc' => ?_
  rw [L.sepConj_assoc, IpmLogic.sepConj_left_comm Q ctx R]
  exact A.reaches_pure_left fun heq => heq ▸ hcont

/-- Execute a register-only single-exit step `(codeAt pc codeBs ∗ regsOwn rb) → regsOwn rb'` inside
    persistent code context `ctx` with frame `R`. -/
theorem step_code_regs_in_ctx {cfg : A.Cfg} {pc nextPc : BitVec 64}
    {ctx R : Prop_} {codeBs : List (BitVec 8)} {rb rb' : A.Regs} {post : BitVec 64 → Prop_}
    (hpers : L.Persistent ctx)
    (hcode : L.Entails ctx (A.codeAt pc codeBs))
    (hstep : ReachesAtG A cfg pc nextPc
      (L.sepConj (A.codeAt pc codeBs) (A.regsOwn rb)) (A.regsOwn rb'))
    (hcont : A.reaches cfg nextPc (L.sepConj ctx (L.sepConj (A.regsOwn rb') R)) post) :
    A.reaches cfg pc (L.sepConj ctx (L.sepConj (A.regsOwn rb) R)) post :=
  step_code_in_ctx hpers hcode hstep hcont

/-- Execute a single-exit step over registers plus one focused resource
    `(codeAt pc codeBs ∗ regsOwn rb ∗ res) → (regsOwn rb' ∗ res')` inside persistent code context
    `ctx` with frame `R`. -/
theorem step_code_regs_res_in_ctx {cfg : A.Cfg} {pc nextPc : BitVec 64}
    {ctx res res' R : Prop_} {codeBs : List (BitVec 8)} {rb rb' : A.Regs}
    {post : BitVec 64 → Prop_}
    (hpers : L.Persistent ctx)
    (hcode : L.Entails ctx (A.codeAt pc codeBs))
    (hstep : ReachesAtG A cfg pc nextPc
      (L.sepConj (A.codeAt pc codeBs) (L.sepConj (A.regsOwn rb) res))
      (L.sepConj (A.regsOwn rb') res'))
    (hcont : A.reaches cfg nextPc
      (L.sepConj ctx (L.sepConj (A.regsOwn rb') (L.sepConj res' R))) post) :
    A.reaches cfg pc
      (L.sepConj ctx (L.sepConj (A.regsOwn rb) (L.sepConj res R))) post := by
  have hpre :
      L.sepConj ctx (L.sepConj (A.regsOwn rb) (L.sepConj res R)) =
      L.sepConj ctx (L.sepConj (L.sepConj (A.regsOwn rb) res) R) := by
    rw [L.sepConj_assoc (A.regsOwn rb) res R]
  rw [hpre]
  refine step_code_in_ctx hpers hcode hstep ?_
  rw [L.sepConj_assoc (A.regsOwn rb') res' R]
  exact hcont

/-- Execute a memory-reading instruction across `ptsToUninit addr len` inside persistent code
    context `ctx` with frame `R`: materializes `bs` (`bs.length = len`), steps over
    `ptsTo addr .full bs`, and demotes `ptsTo addr .full bs` back to `ptsToUninit addr len`. -/
theorem step_code_regs_uninit_read_in_ctx {cfg : A.Cfg} {pc nextPc : BitVec 64}
    {ctx R : Prop_} {codeBs : List (BitVec 8)} {rb : A.Regs}
    {addr : BitVec 64} (len : Nat) {post : BitVec 64 → Prop_}
    (hpers : L.Persistent ctx)
    (hcode : L.Entails ctx (A.codeAt pc codeBs))
    (hstep : ∀ bs : List (BitVec 8), bs.length = len →
      ∃ rb' : A.Regs,
        ReachesAtG A cfg pc nextPc
          (L.sepConj (A.codeAt pc codeBs) (L.sepConj (A.regsOwn rb) (L.ptsTo addr .full bs)))
          (L.sepConj (A.regsOwn rb') (L.ptsTo addr .full bs)) ∧
        A.reaches cfg nextPc
          (L.sepConj ctx (L.sepConj (A.regsOwn rb') (L.sepConj (L.ptsToUninit addr len) R))) post) :
    A.reaches cfg pc
      (L.sepConj ctx (L.sepConj (A.regsOwn rb) (L.sepConj (L.ptsToUninit addr len) R))) post := by
  have hpull : ∀ (P : Prop_),
      L.sepConj ctx (L.sepConj (A.regsOwn rb) (L.sepConj P R)) =
      L.sepConj P (L.sepConj ctx (L.sepConj (A.regsOwn rb) R)) := fun P => by
    rw [IpmLogic.sepConj_left_comm (A.regsOwn rb) P R,
        IpmLogic.sepConj_left_comm ctx P (L.sepConj (A.regsOwn rb) R)]
  rw [hpull (L.ptsToUninit addr len)]
  refine A.reaches_materialize_uninit addr len fun bs hbs => ?_
  obtain ⟨rb', hread, hcont⟩ := hstep bs hbs
  rw [← hpull (L.ptsTo addr .full bs)]
  refine step_code_regs_res_in_ctx hpers hcode hread ?_
  rw [← hbs] at hcont
  refine A.reaches_bupd_left ?_ hcont
  have h1 : L.Entails (L.sepConj (L.ptsTo addr .full bs) R)
      (L.bupd (L.sepConj (L.ptsToUninit addr bs.length) R)) :=
    L.entails_trans (IpmLogic.sepConj_mono_left R (L.ptsTo_uninit_of_full addr bs))
      (L.bupd_frame_r _ _)
  have h2 : L.Entails (L.sepConj (A.regsOwn rb') (L.sepConj (L.ptsTo addr .full bs) R))
      (L.bupd (L.sepConj (A.regsOwn rb') (L.sepConj (L.ptsToUninit addr bs.length) R))) :=
    L.entails_trans (IpmLogic.sepConj_mono_right _ h1) (IpmLogic.bupd_frame_l _ _)
  exact L.entails_trans (IpmLogic.sepConj_mono_right _ h2) (IpmLogic.bupd_frame_l _ _)

/-- Execute a memory-writing instruction into `ptsTo addr .full oldBs` inside persistent code
    context `ctx` with frame `R` by demoting `oldBs` to `ptsToUninit addr newBs.length` and
    stepping via an uninitialized-write `ReachesAtG` rule. -/
theorem step_code_regs_ptsTo_write_in_ctx {cfg : A.Cfg} {pc nextPc : BitVec 64}
    {ctx R : Prop_} {codeBs : List (BitVec 8)} {rb rb' : A.Regs}
    {addr : BitVec 64} {oldBs newBs : List (BitVec 8)} {post : BitVec 64 → Prop_}
    (hpers : L.Persistent ctx)
    (hcode : L.Entails ctx (A.codeAt pc codeBs))
    (hlen : oldBs.length = newBs.length)
    (hstep : ReachesAtG A cfg pc nextPc
      (L.sepConj (A.codeAt pc codeBs) (L.sepConj (A.regsOwn rb) (L.ptsToUninit addr newBs.length)))
      (L.sepConj (A.regsOwn rb') (L.ptsTo addr .full newBs)))
    (hcont : A.reaches cfg nextPc
      (L.sepConj ctx (L.sepConj (A.regsOwn rb') (L.sepConj (L.ptsTo addr .full newBs) R))) post) :
    A.reaches cfg pc
      (L.sepConj ctx (L.sepConj (A.regsOwn rb) (L.sepConj (L.ptsTo addr .full oldBs) R))) post := by
  have huninit :
      A.reaches cfg pc
        (L.sepConj ctx (L.sepConj (A.regsOwn rb) (L.sepConj (L.ptsToUninit addr newBs.length) R)))
        post :=
    step_code_regs_res_in_ctx hpers hcode hstep hcont
  rw [← hlen] at huninit
  refine A.reaches_bupd_left ?_ huninit
  have h1 : L.Entails (L.sepConj (L.ptsTo addr .full oldBs) R)
      (L.bupd (L.sepConj (L.ptsToUninit addr oldBs.length) R)) :=
    L.entails_trans (IpmLogic.sepConj_mono_left R (L.ptsTo_uninit_of_full addr oldBs))
      (L.bupd_frame_r _ _)
  have h2 : L.Entails (L.sepConj (A.regsOwn rb) (L.sepConj (L.ptsTo addr .full oldBs) R))
      (L.bupd (L.sepConj (A.regsOwn rb) (L.sepConj (L.ptsToUninit addr oldBs.length) R))) :=
    L.entails_trans (IpmLogic.sepConj_mono_right _ h1) (IpmLogic.bupd_frame_l _ _)
  exact L.entails_trans (IpmLogic.sepConj_mono_right _ h2) (IpmLogic.bupd_frame_l _ _)

end GenericCombinators

end ExecHoareArch

namespace ReachesAtG

section GenericReachesAt

variable {Prop_ : Type} [L : IpmLogic Prop_] {A : ExecHoareArch Prop_}

/-- Zero-step reflexivity for single-exit `ReachesAtG`. -/
theorem refl (A : ExecHoareArch Prop_) (cfg : A.Cfg) (pc : BitVec 64) (P : Prop_) :
    ReachesAtG A cfg pc pc P P :=
  A.reaches_refl cfg pc P

/-- Sequential composition (transitivity) of two single-exit `ReachesAtG` blocks. -/
theorem trans {cfg : A.Cfg} {pc1 pc2 pc3 : BitVec 64} {P Q R : Prop_}
    (h1 : ReachesAtG A cfg pc1 pc2 P Q)
    (h2 : ReachesAtG A cfg pc2 pc3 Q R) :
    ReachesAtG A cfg pc1 pc3 P R :=
  ExecHoareArch.bind_at h1 h2

/-- Precondition strengthening for `ReachesAtG`. -/
theorem mono_pre {cfg : A.Cfg} {pc nextPc : BitVec 64} {P P' Q : Prop_}
    (hpre : L.Entails P P')
    (h : ReachesAtG A cfg pc nextPc P' Q) :
    ReachesAtG A cfg pc nextPc P Q :=
  A.reaches_mono_pre hpre h

/-- Postcondition weakening for `ReachesAtG`. -/
theorem mono_post {cfg : A.Cfg} {pc nextPc : BitVec 64} {P Q Q' : Prop_}
    (hpost : L.Entails Q' Q)
    (h : ReachesAtG A cfg pc nextPc P Q') :
    ReachesAtG A cfg pc nextPc P Q :=
  A.reaches_mono_post (fun _ => IpmLogic.sepConj_mono_right _ hpost) h

/-- Rule of consequence for `ReachesAtG`: strengthen precondition and weaken postcondition. -/
theorem conseq {cfg : A.Cfg} {pc nextPc : BitVec 64} {P P' Q Q' : Prop_}
    (hpre : L.Entails P P') (hpost : L.Entails Q' Q)
    (h : ReachesAtG A cfg pc nextPc P' Q') :
    ReachesAtG A cfg pc nextPc P Q :=
  mono_pre hpre (mono_post hpost h)

/-- Right frame rule for `ReachesAtG`: preserve an untouched resource `R` on the right. -/
theorem frame {cfg : A.Cfg} {pc nextPc : BitVec 64} {P Q : Prop_} (R : Prop_)
    (h : ReachesAtG A cfg pc nextPc P Q) :
    ReachesAtG A cfg pc nextPc (L.sepConj P R) (L.sepConj Q R) :=
  A.reaches_mono_post
    (fun _ => IpmLogic.entails_of_eq (L.sepConj_assoc _ _ _))
    (A.reaches_frame R h)

/-- Left frame rule for `ReachesAtG`: preserve an untouched resource `F` on the left. -/
theorem frame_left {cfg : A.Cfg} {pc nextPc : BitVec 64} {P Q : Prop_} (F : Prop_)
    (h : ReachesAtG A cfg pc nextPc P Q) :
    ReachesAtG A cfg pc nextPc (L.sepConj F P) (L.sepConj F Q) := by
  rw [L.sepConj_comm F P, L.sepConj_comm F Q]
  exact frame F h

/-- Eliminate a leading pure precondition (`⌜φ⌝`) in a `ReachesAtG` judgment. -/
theorem pure_left {cfg : A.Cfg} {pc nextPc : BitVec 64} {φ : Prop} {P Q : Prop_}
    (h : φ → ReachesAtG A cfg pc nextPc P Q) :
    ReachesAtG A cfg pc nextPc (L.sepConj (L.pure φ) P) Q :=
  A.reaches_pure_left h

/-- Apply a basic update / view shift (`|==>`) to the precondition of `ReachesAtG`. -/
theorem bupd_left {cfg : A.Cfg} {pc nextPc : BitVec 64} {P Q R : Prop_}
    (hupd : L.Entails P (L.bupd Q))
    (h : ReachesAtG A cfg pc nextPc Q R) :
    ReachesAtG A cfg pc nextPc P R :=
  A.reaches_bupd_left hupd h

/-- Eliminate a basic update / view shift (`|==>`) from the postcondition of `ReachesAtG`. -/
theorem bupd_right {cfg : A.Cfg} {pc nextPc : BitVec 64} {P Q : Prop_}
    (h : ReachesAtG A cfg pc nextPc P (L.bupd Q)) :
    ReachesAtG A cfg pc nextPc P Q :=
  A.reaches_bupd_post
    (A.reaches_mono_post (fun _ => IpmLogic.bupd_frame_l _ _) h)

/-- Chain a single-exit `ReachesAtG` prefix into an arbitrary `A.reaches` continuation. -/
theorem to_reaches {cfg : A.Cfg} {pc nextPc : BitVec 64}
    {P Q : Prop_} {post : BitVec 64 → Prop_}
    (h1 : ReachesAtG A cfg pc nextPc P Q)
    (h2 : A.reaches cfg nextPc Q post) :
    A.reaches cfg pc P post :=
  ExecHoareArch.bind_at h1 h2

/-- Case-split a `ReachesAtG` goal on a boolean branch condition `c : Bool`. -/
theorem branch_bool (c : Bool) {cfg : A.Cfg} {pc nextPc : BitVec 64} {P Q : Prop_}
    (ht : c = true → ReachesAtG A cfg pc nextPc P Q)
    (hf : c = false → ReachesAtG A cfg pc nextPc P Q) :
    ReachesAtG A cfg pc nextPc P Q :=
  ExecHoareArch.branch_bool c ht hf

/-- Counted `Nat` loop combinator for single-exit `ReachesAtG`. -/
theorem loop_nat {cfg : A.Cfg} {pc : BitVec 64} (Inv : Nat → Prop_)
    (hstep : ∀ n, ReachesAtG A cfg pc pc (Inv (n + 1)) (Inv n)) :
    ∀ n, ReachesAtG A cfg pc pc (Inv n) (Inv 0) :=
  ExecHoareArch.loop_nat Inv (refl A cfg pc (Inv 0)) hstep

/-- Well-founded loop combinator for single-exit `ReachesAtG`. -/
theorem loop_wf {α : Type _} {r : α → α → Prop} (hwf : WellFounded r)
    {cfg : A.Cfg} {pc nextPc : BitVec 64} (Inv : α → Prop_) {Q : Prop_}
    (hstep : ∀ a, (∀ b, r b a → ReachesAtG A cfg pc nextPc (Inv b) Q) →
      ReachesAtG A cfg pc nextPc (Inv a) Q) :
    ∀ a, ReachesAtG A cfg pc nextPc (Inv a) Q :=
  ExecHoareArch.loop_wf hwf Inv hstep

end GenericReachesAt

end ReachesAtG

end AtomSep
