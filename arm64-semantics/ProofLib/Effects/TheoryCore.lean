/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Process.Semantics
public import AsmCore.Linux.Effects

/-!
# ISA-Agnostic Algebraic Theory of Execution Effect Traces (`ProofLib.Effects.TheoryCore`)

- **Layer / Role**: Untrusted ISA-agnostic effect-trace theory (`ProofLib:Effects`, importing only
  `AsmCore.Process.Semantics` and `AsmCore.Linux.Effects` — zero ISA-specific or `Iris` imports).
- **Purpose**: Reusable foundational lemmas over `AsmCore.Process.Machine` and
  `AsmCore.Linux.Effects`:
  1. `ProcessTerminatedOutcome` non-running / uniqueness laws, `MachineTraceLaws`,
     `processRunsTo_mono_for`, `processExitsWith_iff_exists_trace_for`,
     `processRunsTo_exitsWithTrace_spec_for`, and `processRunsTo_exitsWith_spec_for`.
  2. Polymorphic append homomorphisms for `ctTrace?`, `syscallTrace`, and `memAccessBytes`,
     PER laws for `ctTraceEquiv`, `ListRel`, and the soundness equivalence between `ctTraceEquiv`
     and demonic hardware realizations of `.varTime`.
  3. ISA-agnostic whole-binary reduction theorems (`buildInitialStackFor_eq_of_public`,
     `ElfConstantTimeFor`, `ElfSyscallEquivFor`, `elfConstantTimeFor_of_exists_ctTrace`,
     `elfConstantTimeFor_of_ctTrace_fn`, `elfSyscallEquivFor_of_runsTo`).
-/

set_option autoImplicit false

public section

namespace AtomSep.Effects

open AsmCore AsmCore.Process

/-! ## 1. ISA-Agnostic `AsmCore.Process.Machine` Trace & Termination Foundations -/

/-- A terminated state (`ProcessTerminatedOutcome`) is not `.Running`. -/
theorem terminated_not_running_for {M : Machine} {sf : M.State} {out : ProcessOutcome}
    (h : ProcessTerminatedOutcome M sf out) : M.statusOf sf ≠ .Running := by
  rcases h with ⟨_, hst, _⟩ | ⟨_, hst, _⟩ <;> simp [hst]

/-- `ProcessTerminatedOutcome` uniquely determines `out`. -/
theorem terminated_outcome_unique_for {M : Machine} {sf : M.State} {out1 out2 : ProcessOutcome}
    (h1 : ProcessTerminatedOutcome M sf out1) (h2 : ProcessTerminatedOutcome M sf out2) :
    out1 = out2 := by
  rcases h1 with ⟨_, hs1, ho1⟩ | ⟨_, hs1, ho1⟩
  · rcases h2 with ⟨_, hs2, ho2⟩ | ⟨_, hs2, _⟩
    · rw [hs1] at hs2; cases hs2; rw [ho1, ho2]
    · rw [hs1] at hs2; cases hs2
  · rcases h2 with ⟨_, hs2, _⟩ | ⟨_, hs2, ho2⟩
    · rw [hs1] at hs2; cases hs2
    · rw [hs1] at hs2; cases hs2; rw [ho1, ho2]

/-- Minimal trace-operational laws tying `M.Steps`, `M.StepsTrace`, and `M.StepReachesTrace`
    together for an `AsmCore.Process.Machine` backend. -/
class MachineTraceLaws (M : Machine) : Prop where
  stepsTrace_to_steps : ∀ {prog : M.Program} {s1 s2 : M.State} {tr : List M.Effect},
    M.StepsTrace prog s1 s2 tr → M.Steps prog s1 s2
  steps_to_stepsTrace : ∀ {prog : M.Program} {s1 s2 : M.State},
    M.Steps prog s1 s2 → ∃ tr, M.StepsTrace prog s1 s2 tr
  stepReachesTrace_mono : ∀ {prog : M.Program} {done1 done2 : M.State → List M.Effect → Prop}
    {s : M.State} {tr : List M.Effect},
    M.StepReachesTrace prog done1 s tr →
    (∀ sf trf, done1 sf trf → done2 sf trf) →
    M.StepReachesTrace prog done2 s tr
  stepReachesTrace_exitsWith_spec : ∀ {prog : M.Program}
    {post : ProcessOutcome → Prop}
    {tracePost : ProcessOutcome → List M.Effect → Prop}
    {s0 sf : M.State} {pfx tr : List M.Effect} {out : ProcessOutcome},
    M.StepReachesTrace prog (fun sf tr =>
      (∃ out, ProcessTerminatedOutcome M sf out ∧ post out ∧ tracePost out tr) ∨
      (M.statusOf sf = .OutOfMemory ∧ False)) s0 pfx →
    M.StepsTrace prog s0 sf tr →
    ProcessTerminatedOutcome M sf out →
    post out ∧ tracePost out (pfx ++ tr)

/-- Monotonicity of `ProcessRunsTo` in its outcome, OOM, and trace postconditions. -/
theorem processRunsTo_mono_for {M : Machine} [MachineTraceLaws M] {prog : M.Program} {s0 : M.State}
    {post1 post2 : ProcessOutcome → Prop}
    {oom1 oom2 : M.State → Prop}
    {tracePost1 tracePost2 : ProcessOutcome → List M.Effect → Prop}
    (h : ProcessRunsTo M prog s0 post1 oom1 tracePost1)
    (hpost : ∀ out, post1 out → post2 out)
    (hoom : ∀ s, oom1 s → oom2 s)
    (htr : ∀ out tr, post1 out → tracePost1 out tr → tracePost2 out tr) :
    ProcessRunsTo M prog s0 post2 oom2 tracePost2 :=
  MachineTraceLaws.stepReachesTrace_mono h fun sf tr hd => by
    rcases hd with ⟨out, hterm, hp, ht⟩ | ⟨hst, ho⟩
    · exact Or.inl ⟨out, hterm, hpost out hp, htr out tr hp ht⟩
    · exact Or.inr ⟨hst, hoom sf ho⟩

/-- Trace-free exiting reachability is equivalent to `∃ tr, ProcessExitsWith M prog s0 out tr`. -/
theorem processExitsWith_iff_exists_trace_for {M : Machine} [MachineTraceLaws M]
    {prog : M.Program} {s0 : M.State} {out : ProcessOutcome} :
    (∃ sf, M.Steps prog s0 sf ∧ ProcessTerminatedOutcome M sf out) ↔
      ∃ tr, ProcessExitsWith M prog s0 out tr := by
  constructor
  · rintro ⟨sf, hsteps, hterm⟩
    obtain ⟨tr, htr⟩ := MachineTraceLaws.steps_to_stepsTrace hsteps
    exact ⟨tr, sf, htr, hterm⟩
  · rintro ⟨tr, sf, htr, hterm⟩
    exact ⟨sf, MachineTraceLaws.stepsTrace_to_steps htr, hterm⟩

/-- Every exiting trace `(out, tr)` of a process satisfying
    `ProcessRunsTo M prog s0 post (fun _ => False) tracePost` satisfies `post out ∧ tracePost out tr`. -/
theorem processRunsTo_exitsWithTrace_spec_for {M : Machine} [MachineTraceLaws M]
    {prog : M.Program} {s0 : M.State}
    {post : ProcessOutcome → Prop}
    {tracePost : ProcessOutcome → List M.Effect → Prop}
    {out : ProcessOutcome} {tr : List M.Effect}
    (hrun : ProcessRunsTo M prog s0 post (fun _ => False) tracePost)
    (hex : ProcessExitsWith M prog s0 out tr) :
    post out ∧ tracePost out tr := by
  obtain ⟨sf, hsteps, hterm⟩ := hex
  simpa using MachineTraceLaws.stepReachesTrace_exitsWith_spec hrun hsteps hterm

/-- Every exiting outcome `out` of a process satisfying
    `ProcessRunsTo M prog s0 post (fun _ => False) tracePost` satisfies `post out`. -/
theorem processRunsTo_exitsWith_spec_for {M : Machine} [MachineTraceLaws M]
    {prog : M.Program} {s0 : M.State}
    {post : ProcessOutcome → Prop}
    {tracePost : ProcessOutcome → List M.Effect → Prop}
    {out : ProcessOutcome}
    (hrun : ProcessRunsTo M prog s0 post (fun _ => False) tracePost)
    (hex : ∃ sf, M.Steps prog s0 sf ∧ ProcessTerminatedOutcome M sf out) :
    post out := by
  obtain ⟨tr, hexTr⟩ := processExitsWith_iff_exists_trace_for.mp hex
  exact (processRunsTo_exitsWithTrace_spec_for hrun hexTr).1

/-! ## 2. Trace Projection Homomorphisms & PER Laws -/

private theorem foldl_add_shift {α : Type} (f : α → Nat) (xs : List α) (init : Nat) :
    xs.foldl (fun acc x => acc + f x) init = init + xs.foldl (fun acc x => acc + f x) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + f x), ih (f x), Nat.add_assoc]

private theorem foldl_add_append {α : Type} (f : α → Nat) (xs ys : List α) :
    (xs ++ ys).foldl (fun acc x => acc + f x) 0 =
      xs.foldl (fun acc x => acc + f x) 0 + ys.foldl (fun acc x => acc + f x) 0 := by
  rw [List.foldl_append, foldl_add_shift]

@[simp] theorem ctTrace?_nil {DivW : Type} :
    ctTrace? ([] : List (AsmCore.Effect DivW)) = some [] := rfl

theorem ctTrace?_cons {DivW : Type} (e : AsmCore.Effect DivW) (t : List (AsmCore.Effect DivW)) :
    ctTrace? (e :: t) =
      match ctEffect? e, ctTrace? t with
      | some e', some t' => some (e' :: t')
      | _, _ => none := by
  unfold ctTrace?
  simp only [List.mapM_cons]
  cases h1 : ctEffect? e <;> cases h2 : List.mapM ctEffect? t <;> rfl

theorem ctTrace?_append {DivW : Type} (t1 t2 : List (AsmCore.Effect DivW)) :
    ctTrace? (t1 ++ t2) =
      match ctTrace? t1, ctTrace? t2 with
      | some r1, some r2 => some (r1 ++ r2)
      | _, _ => none := by
  induction t1 with
  | nil =>
    simp only [List.nil_append, ctTrace?_nil]
    cases ctTrace? t2 <;> rfl
  | cons e es ih =>
    simp only [List.cons_append, ctTrace?_cons, ih]
    cases ctEffect? e <;> cases ctTrace? es <;> cases ctTrace? t2 <;> rfl

theorem ctTrace?_append_some {DivW : Type} {t1 t2 r1 r2 : List (AsmCore.Effect DivW)}
    (h1 : ctTrace? t1 = some r1) (h2 : ctTrace? t2 = some r2) :
    ctTrace? (t1 ++ t2) = some (r1 ++ r2) := by
  rw [ctTrace?_append, h1, h2]

theorem ctTrace?_isSome_iff {DivW : Type} (tr : List (AsmCore.Effect DivW)) :
    (∃ t, ctTrace? tr = some t) ↔ ∀ e ∈ tr, e ≠ .varTime := by
  induction tr with
  | nil => simp [ctTrace?_nil]
  | cons e es ih =>
    constructor
    · rintro ⟨t, ht⟩ x hx
      rw [ctTrace?_cons] at ht
      cases he : ctEffect? e with
      | none => simp [he] at ht
      | some e' =>
        cases hes : ctTrace? es with
        | none => simp [he, hes] at ht
        | some es' =>
          rcases List.mem_cons.mp hx with rfl | hx'
          · intro h_vt; rw [h_vt] at he; cases he
          · exact ih.mp ⟨es', hes⟩ x hx'
    · intro h
      have he_ne : e ≠ .varTime := h e (List.mem_cons_self ..)
      have he_some : ∃ e', ctEffect? e = some e' := by
        cases e with
        | varTime => exact absurd rfl he_ne
        | syscall ev =>
          cases ev with
          | write fd data ret => cases data <;> exact ⟨_, rfl⟩
          | _ => exact ⟨_, rfl⟩
        | _ => exact ⟨_, rfl⟩
      obtain ⟨e', he'⟩ := he_some
      obtain ⟨es', hes'⟩ := ih.mpr fun x hx => h x (List.mem_cons_of_mem _ hx)
      refine ⟨e' :: es', ?_⟩
      rw [ctTrace?_cons, he', hes']

theorem ctTraceEquiv_symm {DivW : Type} {tr₁ tr₂ : List (AsmCore.Effect DivW)}
    (h : ctTraceEquiv tr₁ tr₂) :
    ctTraceEquiv tr₂ tr₁ := by
  obtain ⟨t, h1, h2⟩ := h
  exact ⟨t, h2, h1⟩

theorem ctTraceEquiv_trans {DivW : Type} {tr₁ tr₂ tr₃ : List (AsmCore.Effect DivW)}
    (h12 : ctTraceEquiv tr₁ tr₂) (h23 : ctTraceEquiv tr₂ tr₃) :
    ctTraceEquiv tr₁ tr₃ := by
  obtain ⟨t, h1, h2⟩ := h12
  obtain ⟨t', h2', h3⟩ := h23
  rw [h2] at h2'
  injection h2' with ht
  exact ⟨t, h1, ht ▸ h3⟩

theorem ctTraceEquiv_append {DivW : Type} {a₁ a₂ b₁ b₂ : List (AsmCore.Effect DivW)}
    (ha : ctTraceEquiv a₁ a₂) (hb : ctTraceEquiv b₁ b₂) :
    ctTraceEquiv (a₁ ++ b₁) (a₂ ++ b₂) := by
  obtain ⟨ta, ha1, ha2⟩ := ha
  obtain ⟨tb, hb1, hb2⟩ := hb
  refine ⟨ta ++ tb, ?_, ?_⟩
  · rw [ctTrace?_append, ha1, hb1]
  · rw [ctTrace?_append, ha2, hb2]

theorem ctTraceEquiv_self_iff {DivW : Type} (tr : List (AsmCore.Effect DivW)) :
    ctTraceEquiv tr tr ↔ ∀ e ∈ tr, e ≠ .varTime := by
  constructor
  · rintro ⟨t, ht, _⟩
    exact (ctTrace?_isSome_iff tr).mp ⟨t, ht⟩
  · intro h
    obtain ⟨t, ht⟩ := (ctTrace?_isSome_iff tr).mpr h
    exact ⟨t, ht, ht⟩

/-- Pointwise lifting of a binary relation `R` to equal-length lists. -/
inductive ListRel {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : ListRel R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} :
      R a b → ListRel R as bs → ListRel R (a :: as) (b :: bs)

theorem ctTraceEquiv_iff_listRel {DivW : Type} (tr₁ tr₂ : List (AsmCore.Effect DivW)) :
    ctTraceEquiv tr₁ tr₂ ↔ ListRel ctEffectEquiv tr₁ tr₂ := by
  induction tr₁ generalizing tr₂ with
  | nil =>
    cases tr₂ with
    | nil => exact ⟨fun _ => .nil, fun _ => ⟨[], rfl, rfl⟩⟩
    | cons e₂ t₂ =>
      constructor
      · rintro ⟨t, h1, h2⟩
        rw [ctTrace?_nil] at h1
        injection h1 with ht
        subst ht
        rw [ctTrace?_cons] at h2
        cases he : ctEffect? e₂ <;> cases htr : ctTrace? t₂ <;> simp [he, htr] at h2
      · intro h; cases h
  | cons e₁ t₁ ih =>
    cases tr₂ with
    | nil =>
      constructor
      · rintro ⟨t, h1, h2⟩
        rw [ctTrace?_nil] at h2
        injection h2 with ht
        subst ht
        rw [ctTrace?_cons] at h1
        cases he : ctEffect? e₁ <;> cases htr : ctTrace? t₁ <;> simp [he, htr] at h1
      · intro h; cases h
    | cons e₂ t₂ =>
      constructor
      · rintro ⟨t, h1, h2⟩
        rw [ctTrace?_cons] at h1 h2
        cases he1 : ctEffect? e₁ with
        | none => simp [he1] at h1
        | some e1' =>
          cases ht1 : ctTrace? t₁ with
          | none => simp [he1, ht1] at h1
          | some t1' =>
            cases he2 : ctEffect? e₂ with
            | none => simp [he2] at h2
            | some e2' =>
              cases ht2 : ctTrace? t₂ with
              | none => simp [he2, ht2] at h2
              | some t2' =>
                simp only [he1, ht1, Option.some.injEq] at h1
                simp only [he2, ht2, Option.some.injEq] at h2
                subst h1
                injection h2 with heq hteq
                exact .cons ⟨e1', he1, heq ▸ he2⟩ ((ih t₂).mp ⟨t1', ht1, hteq ▸ ht2⟩)
      · intro h
        cases h with
        | cons he ht =>
          obtain ⟨e', he1, he2⟩ := he
          obtain ⟨t', ht1, ht2⟩ := (ih t₂).mpr ht
          refine ⟨e' :: t', ?_, ?_⟩
          · rw [ctTrace?_cons, he1, ht1]
          · rw [ctTrace?_cons, he2, ht2]

/-- Concrete hardware observation realizing one `AsmCore.Effect DivW` under demonic
    under-specification: known effects have a unique observation, while `.varTime` can realize
    any `Bool`. -/
inductive CtRealizedObsFor (DivW : Type) where
  | known (e : AsmCore.Effect DivW)
  | arbitrary (b : Bool)
  deriving DecidableEq, Repr

/-- Helper defining relational realization from `ctEffect? e`. -/
@[expose] def RealizesEffectForAux {DivW : Type} (o : CtRealizedObsFor DivW) :
    Option (AsmCore.Effect DivW) → Prop
  | some e' => o = .known e'
  | none => ∃ b, o = .arbitrary b

/-- Relational realization of one `AsmCore.Effect DivW`: known effects realize uniquely their
    `ctEffect?`, while `.varTime` realizes every `.arbitrary b`. -/
@[expose] def RealizesEffectFor {DivW : Type} (e : AsmCore.Effect DivW)
    (o : CtRealizedObsFor DivW) : Prop :=
  RealizesEffectForAux o (ctEffect? e)

/-- Pointwise trace realization under demonic under-specified leakage. -/
abbrev RealizesTraceFor {DivW : Type} (tr : List (AsmCore.Effect DivW))
    (os : List (CtRealizedObsFor DivW)) : Prop :=
  ListRel RealizesEffectFor tr os

private theorem realizesTraceFor_exists {DivW : Type} (tr : List (AsmCore.Effect DivW)) :
    ∃ os, RealizesTraceFor tr os := by
  induction tr with
  | nil => exact ⟨[], .nil⟩
  | cons e es ih =>
    obtain ⟨os, hos⟩ := ih
    cases he : ctEffect? e with
    | some e' =>
      exact ⟨.known e' :: os, .cons (by simp [RealizesEffectFor, RealizesEffectForAux, he]) hos⟩
    | none =>
      exact ⟨.arbitrary false :: os,
        .cons (by simp [RealizesEffectFor, RealizesEffectForAux, he]) hos⟩

private theorem realizesTraceFor_unique_of_some {DivW : Type}
    {tr t : List (AsmCore.Effect DivW)} {os : List (CtRealizedObsFor DivW)}
    (ht : ctTrace? tr = some t) (hr : RealizesTraceFor tr os) :
    os = t.map CtRealizedObsFor.known := by
  induction tr generalizing t os with
  | nil =>
    cases hr
    rw [ctTrace?_nil] at ht
    injection ht with h; subst h; rfl
  | cons e es ih =>
    cases hr with
    | cons h1 hrest =>
      rw [ctTrace?_cons] at ht
      cases he : ctEffect? e with
      | none => simp [he] at ht
      | some e' =>
        cases hes : ctTrace? es with
        | none => simp [he, hes] at ht
        | some es' =>
          simp only [he, hes, Option.some.injEq] at ht
          subst ht
          simp only [RealizesEffectFor, RealizesEffectForAux, he] at h1
          rw [h1, ih hes hrest]
          rfl

private theorem realizesTraceFor_two_of_none {DivW : Type} {tr : List (AsmCore.Effect DivW)}
    (hnone : ctTrace? tr = none) :
    ∃ o₁ o₂, RealizesTraceFor tr o₁ ∧ RealizesTraceFor tr o₂ ∧ o₁ ≠ o₂ := by
  induction tr with
  | nil => simp [ctTrace?_nil] at hnone
  | cons e es ih =>
    rw [ctTrace?_cons] at hnone
    cases he : ctEffect? e with
    | none =>
      obtain ⟨os, hos⟩ := realizesTraceFor_exists es
      refine ⟨.arbitrary false :: os, .arbitrary true :: os,
        .cons (by simp [RealizesEffectFor, RealizesEffectForAux, he]) hos,
        .cons (by simp [RealizesEffectFor, RealizesEffectForAux, he]) hos, ?_⟩
      intro h; cases h
    | some e' =>
      cases hes : ctTrace? es with
      | some es' => simp [he, hes] at hnone
      | none =>
        obtain ⟨o₁, o₂, hr1, hr2, hne⟩ := ih hes
        refine ⟨.known e' :: o₁, .known e' :: o₂,
          .cons (by simp [RealizesEffectFor, RealizesEffectForAux, he]) hr1,
          .cons (by simp [RealizesEffectFor, RealizesEffectForAux, he]) hr2, ?_⟩
        intro h; injection h with _ htl; exact hne htl

/-- **Soundness equivalence**: the PER `ctTraceEquiv tr₁ tr₂` is logically equivalent to
    requiring equality across *all* demonic hardware realizations of `.varTime` execution. -/
theorem ctTraceEquiv_iff_demonic_realizations_for {DivW : Type}
    (tr₁ tr₂ : List (AsmCore.Effect DivW)) :
    ctTraceEquiv tr₁ tr₂ ↔
      ∀ o₁ o₂, RealizesTraceFor tr₁ o₁ → RealizesTraceFor tr₂ o₂ → o₁ = o₂ := by
  constructor
  · rintro ⟨t, h1, h2⟩ o₁ o₂ hr1 hr2
    rw [realizesTraceFor_unique_of_some h1 hr1, realizesTraceFor_unique_of_some h2 hr2]
  · intro hall
    cases h1 : ctTrace? tr₁ with
    | none =>
      obtain ⟨o₁, o₁', hr1, hr1', hne⟩ := realizesTraceFor_two_of_none h1
      obtain ⟨o₂, hr2⟩ := realizesTraceFor_exists tr₂
      exact absurd ((hall o₁ o₂ hr1 hr2).trans (hall o₁' o₂ hr1' hr2).symm) hne
    | some t₁ =>
      cases h2 : ctTrace? tr₂ with
      | none =>
        obtain ⟨o₂, o₂', hr2, hr2', hne⟩ := realizesTraceFor_two_of_none h2
        obtain ⟨o₁, hr1⟩ := realizesTraceFor_exists tr₁
        exact absurd ((hall o₁ o₂ hr1 hr2).symm.trans (hall o₁ o₂' hr1 hr2')) hne
      | some t₂ =>
        obtain ⟨o₁, hr1⟩ := realizesTraceFor_exists tr₁
        obtain ⟨o₂, hr2⟩ := realizesTraceFor_exists tr₂
        have ho1 := realizesTraceFor_unique_of_some h1 hr1
        have ho2 := realizesTraceFor_unique_of_some h2 hr2
        have hmap : t₁.map CtRealizedObsFor.known = t₂.map CtRealizedObsFor.known :=
          ho1.symm.trans ((hall o₁ o₂ hr1 hr2).trans ho2)
        have hteq : t₁ = t₂ := by
          clear h1 h2 hr1 hr2 ho1 ho2 hall o₁ o₂ tr₁ tr₂
          induction t₁ generalizing t₂ with
          | nil =>
            cases t₂ with
            | nil => rfl
            | cons _ _ => cases hmap
          | cons x xs ih =>
            cases t₂ with
            | nil => cases hmap
            | cons y ys =>
              simp only [List.map_cons, List.cons.injEq, CtRealizedObsFor.known.injEq] at hmap
              rw [hmap.1, ih ys hmap.2]
        exact ⟨t₁, h1, hteq ▸ h2⟩

@[simp] theorem syscallTrace_nil {DivW : Type} :
    syscallTrace ([] : List (AsmCore.Effect DivW)) = [] := rfl

theorem syscallTrace_append {DivW : Type} (t1 t2 : List (AsmCore.Effect DivW)) :
    syscallTrace (t1 ++ t2) = syscallTrace t1 ++ syscallTrace t2 :=
  List.filterMap_append

@[simp] theorem memAccessBytes_nil {DivW : Type} :
    memAccessBytes ([] : List (AsmCore.Effect DivW)) = 0 := rfl

theorem memAccessBytes_append {DivW : Type} (t1 t2 : List (AsmCore.Effect DivW)) :
    memAccessBytes (t1 ++ t2) = memAccessBytes t1 + memAccessBytes t2 := by
  let w : AsmCore.Effect DivW → Nat := fun | .memRead _ n | .memWrite _ n => n | _ => 0
  have h : ∀ xs : List (AsmCore.Effect DivW),
      memAccessBytes xs = xs.foldl (fun acc e => acc + w e) 0 := by
    intro xs; unfold memAccessBytes; congr 1; funext acc e; cases e <;> rfl
  rw [h, h, h, foldl_add_append]

theorem memAccessBytes_cons {DivW : Type} (e : AsmCore.Effect DivW)
    (t : List (AsmCore.Effect DivW)) :
    memAccessBytes (e :: t) = memAccessBytes [e] + memAccessBytes t := by
  simpa using memAccessBytes_append [e] t

@[simp] theorem memAccessBytes_pc {DivW : Type} (pc : BitVec 64) :
    memAccessBytes ([.pc pc] : List (AsmCore.Effect DivW)) = 0 := rfl
@[simp] theorem memAccessBytes_branch {DivW : Type} (taken : Bool) :
    memAccessBytes ([.branch taken] : List (AsmCore.Effect DivW)) = 0 := rfl
@[simp] theorem memAccessBytes_memRead {DivW : Type} (ea : BitVec 64) (n : Nat) :
    memAccessBytes ([.memRead ea n] : List (AsmCore.Effect DivW)) = n := Nat.zero_add n
@[simp] theorem memAccessBytes_memWrite {DivW : Type} (ea : BitVec 64) (n : Nat) :
    memAccessBytes ([.memWrite ea n] : List (AsmCore.Effect DivW)) = n := Nat.zero_add n
@[simp] theorem memAccessBytes_divOp {DivW : Type} (w : DivW) (sg : Bool) (a b : BitVec 64) :
    memAccessBytes ([.divOp w sg a b] : List (AsmCore.Effect DivW)) = 0 := rfl
@[simp] theorem memAccessBytes_nonDit {DivW : Type} (vs : List (BitVec 64)) :
    memAccessBytes ([.nonDit vs] : List (AsmCore.Effect DivW)) = 0 := rfl
@[simp] theorem memAccessBytes_svcObs {DivW : Type} (nr : BitVec 64) (args : List (BitVec 64)) :
    memAccessBytes ([.svcObs nr args] : List (AsmCore.Effect DivW)) = 0 := rfl
@[simp] theorem memAccessBytes_syscall {DivW : Type} (ev : SyscallEvent) :
    memAccessBytes ([.syscall ev] : List (AsmCore.Effect DivW)) = 0 := rfl
@[simp] theorem memAccessBytes_varTime {DivW : Type} :
    memAccessBytes ([.varTime] : List (AsmCore.Effect DivW)) = 0 := rfl

/-! ## 3. ISA-Agnostic Whole-Binary Reduction Theorems -/

/-- `buildInitialStackFor` depends only on `cfg`, `img`, and `(argv, envp, execfn, init)` — never
    on secret `stdin`, `files`, or `dirs`. -/
theorem buildInitialStackFor_eq_of_public {cfg : ElfArchConfig} {img : ElfImage}
    {i₁ i₂ : ProcessInputs}
    (hargv : i₁.argv = i₂.argv) (henvp : i₁.envp = i₂.envp)
    (hexecfn : i₁.execfn = i₂.execfn) (hinit : i₁.init = i₂.init) :
    buildInitialStackFor cfg img i₁ = buildInitialStackFor cfg img i₂ := by
  unfold AsmCore.Process.buildInitialStackFor
  simp only [hargv, henvp, hexecfn, hinit]

/-- ISA-agnostic whole-binary constant-time noninterference over any `AsmCore.Process.Machine`
    whose `Effect` type equals `AsmCore.Effect DivW`. -/
@[expose] def ElfConstantTimeFor {DivW Pub : Type} (M : Machine)
    (hEff : M.Effect = AsmCore.Effect DivW)
    (elfBytes : List (BitVec 8))
    (pre : ProcessInputs → Prop)
    (pub : ProcessInputs → Pub)
    (prog : M.Program := M.defaultProg) : Prop :=
  ∃ img,
    M.parseElf elfBytes = .ok img ∧
    (∀ inputs, pre inputs →
      ∃ s0, M.loadState img inputs = .ok s0 ∧
        ProcessRunsTo M prog s0 (fun _ => True)) ∧
    (∀ i₁ i₂ s0₁ s0₂ out₁ out₂ tr₁ tr₂,
      pre i₁ → pre i₂ → pub i₁ = pub i₂ →
      M.loadState img i₁ = .ok s0₁ → ProcessExitsWith M prog s0₁ out₁ tr₁ →
      M.loadState img i₂ = .ok s0₂ → ProcessExitsWith M prog s0₂ out₂ tr₂ →
      ctTraceEquiv (hEff ▸ tr₁) (hEff ▸ tr₂))

/-- ISA-agnostic whole-binary observational syscall-trace equivalence over any
    `AsmCore.Process.Machine` whose `Effect` type equals `AsmCore.Effect DivW`. -/
@[expose] def ElfSyscallEquivFor {DivW : Type} (M : Machine)
    (hEff : M.Effect = AsmCore.Effect DivW)
    (elfA elfB : List (BitVec 8))
    (pre : ProcessInputs → Prop)
    (prog : M.Program := M.defaultProg) : Prop :=
  ∃ imgA imgB,
    M.parseElf elfA = .ok imgA ∧
    M.parseElf elfB = .ok imgB ∧
    ∀ inputs, pre inputs →
      ∃ s0A s0B,
        M.loadState imgA inputs = .ok s0A ∧
        M.loadState imgB inputs = .ok s0B ∧
        ProcessRunsTo M prog s0A (fun _ => True) ∧
        ProcessRunsTo M prog s0B (fun _ => True) ∧
        ∀ outA trA outB trB,
          ProcessExitsWith M prog s0A outA trA →
          ProcessExitsWith M prog s0B outB trB →
          syscallTrace (hEff ▸ trA) = syscallTrace (hEff ▸ trB) ∧
          outA.exitCode = outB.exitCode ∧
          outA.signal = outB.signal ∧
          outA.stdout = outB.stdout ∧
          outA.stderr = outB.stderr ∧
          outA.fs.entries = outB.fs.entries

/-- Whole-binary constant-time reduction for any `Machine` satisfying `MachineTraceLaws`. -/
theorem elfConstantTimeFor_of_exists_ctTrace {DivW β : Type} {M : Machine} [MachineTraceLaws M]
    (hEff : M.Effect = AsmCore.Effect DivW)
    {elfBytes : List (BitVec 8)} {valid : ProcessInputs → Prop} {pubView : ProcessInputs → β}
    {img : ElfImage} {prog : M.Program}
    (hparse : M.parseElf elfBytes = .ok img)
    (hload_ex : ∀ inputs, valid inputs → ∃ s0, M.loadState img inputs = .ok s0)
    (hrun : ∀ p : β, ∃ ct : List (AsmCore.Effect DivW),
      ∀ inputs s0, valid inputs → pubView inputs = p → M.loadState img inputs = .ok s0 →
        ProcessRunsTo M prog s0 (fun _ => True) (fun _ => False)
          (fun _ tr => ctTrace? (hEff ▸ tr) = some ct)) :
    ElfConstantTimeFor M hEff elfBytes valid pubView prog := by
  refine ⟨img, hparse, ?_, ?_⟩
  · intro inputs hv
    obtain ⟨s0, hl⟩ := hload_ex inputs hv
    obtain ⟨ct, hct⟩ := hrun (pubView inputs)
    refine ⟨s0, hl, processRunsTo_mono_for (hct inputs s0 hv rfl hl)
      (fun _ _ => trivial) (fun _ h => h) (fun _ _ _ _ => trivial)⟩
  · intro i₁ i₂ s0₁ s0₂ out₁ out₂ tr₁ tr₂ hv₁ hv₂ hpub hl₁ hex₁ hl₂ hex₂
    obtain ⟨ct, hct⟩ := hrun (pubView i₁)
    have h1 := (processRunsTo_exitsWithTrace_spec_for (hct i₁ s0₁ hv₁ rfl hl₁) hex₁).2
    have h2 := (processRunsTo_exitsWithTrace_spec_for (hct i₂ s0₂ hv₂ hpub.symm hl₂) hex₂).2
    exact ⟨ct, h1, h2⟩

/-- Convenience specialization of `elfConstantTimeFor_of_exists_ctTrace` when the projected CT
    trace is given as an explicit function `ctOfPub : β → List (AsmCore.Effect DivW)`. -/
theorem elfConstantTimeFor_of_ctTrace_fn {DivW β : Type} {M : Machine} [MachineTraceLaws M]
    (hEff : M.Effect = AsmCore.Effect DivW)
    {elfBytes : List (BitVec 8)} {valid : ProcessInputs → Prop} {pubView : ProcessInputs → β}
    {img : ElfImage} {prog : M.Program} (ctOfPub : β → List (AsmCore.Effect DivW))
    (hparse : M.parseElf elfBytes = .ok img)
    (hload_ex : ∀ inputs, valid inputs → ∃ s0, M.loadState img inputs = .ok s0)
    (hrun : ∀ inputs s0, valid inputs → M.loadState img inputs = .ok s0 →
      ProcessRunsTo M prog s0 (fun _ => True) (fun _ => False)
        (fun _ tr => ctTrace? (hEff ▸ tr) = some (ctOfPub (pubView inputs)))) :
    ElfConstantTimeFor M hEff elfBytes valid pubView prog :=
  elfConstantTimeFor_of_exists_ctTrace hEff hparse hload_ex fun p =>
    ⟨ctOfPub p, fun inputs s0 hv hpub hl => hpub ▸ hrun inputs s0 hv hl⟩

/-- Whole-binary observational syscall-trace equivalence reduction for any `Machine` satisfying
    `MachineTraceLaws`. -/
theorem elfSyscallEquivFor_of_runsTo {DivW : Type} {M : Machine} [MachineTraceLaws M]
    (hEff : M.Effect = AsmCore.Effect DivW)
    {elf₁ elf₂ : List (BitVec 8)} {valid : ProcessInputs → Prop}
    {img₁ img₂ : ElfImage} {prog : M.Program}
    {outPost : ProcessInputs → ProcessOutcome → Prop}
    {syscOf : ProcessInputs → List SyscallEvent}
    (hparse₁ : M.parseElf elf₁ = .ok img₁)
    (hparse₂ : M.parseElf elf₂ = .ok img₂)
    (hload₁ : ∀ inputs, valid inputs → ∃ s0, M.loadState img₁ inputs = .ok s0)
    (hload₂ : ∀ inputs, valid inputs → ∃ s0, M.loadState img₂ inputs = .ok s0)
    (hrun₁ : ∀ inputs s0, valid inputs → M.loadState img₁ inputs = .ok s0 →
      ProcessRunsTo M prog s0 (outPost inputs) (fun _ => False)
        (fun _ tr => syscallTrace (hEff ▸ tr) = syscOf inputs))
    (hrun₂ : ∀ inputs s0, valid inputs → M.loadState img₂ inputs = .ok s0 →
      ProcessRunsTo M prog s0 (outPost inputs) (fun _ => False)
        (fun _ tr => syscallTrace (hEff ▸ tr) = syscOf inputs))
    (hobs_eq : ∀ inputs out₁ out₂, valid inputs → outPost inputs out₁ → outPost inputs out₂ →
      out₁.exitCode = out₂.exitCode ∧
      out₁.signal = out₂.signal ∧
      out₁.stdout = out₂.stdout ∧
      out₁.stderr = out₂.stderr ∧
      out₁.fs.entries = out₂.fs.entries) :
    ElfSyscallEquivFor M hEff elf₁ elf₂ valid prog := by
  refine ⟨img₁, img₂, hparse₁, hparse₂, fun inputs hv => ?_⟩
  obtain ⟨s0₁, hl₁⟩ := hload₁ inputs hv
  obtain ⟨s0₂, hl₂⟩ := hload₂ inputs hv
  have hr₁ := hrun₁ inputs s0₁ hv hl₁
  have hr₂ := hrun₂ inputs s0₂ hv hl₂
  refine ⟨s0₁, s0₂, hl₁, hl₂,
    processRunsTo_mono_for hr₁ (fun _ _ => trivial) (fun _ h => h) (fun _ _ _ _ => trivial),
    processRunsTo_mono_for hr₂ (fun _ _ => trivial) (fun _ h => h) (fun _ _ _ _ => trivial),
    fun out₁ tr₁ out₂ tr₂ hex₁ hex₂ => ?_⟩
  obtain ⟨ho₁, hs₁⟩ := processRunsTo_exitsWithTrace_spec_for hr₁ hex₁
  obtain ⟨ho₂, hs₂⟩ := processRunsTo_exitsWithTrace_spec_for hr₂ hex₂
  obtain ⟨he, hsig, hout, herr, hfs⟩ := hobs_eq inputs out₁ out₂ hv ho₁ ho₂
  exact ⟨hs₁.trans hs₂.symm, he, hsig, hout, herr, hfs⟩

end AtomSep.Effects

end
