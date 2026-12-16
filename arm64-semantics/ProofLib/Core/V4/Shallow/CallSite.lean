/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V4.Shallow.Origins

/-!
# ProofLib V4 Shallow Call-Site Automation & Framing (`ProofLib.Core.V4.Shallow.CallSite`)

- **Layer / Role**: ISA-agnostic shallow call-site automation (`prooflib-core`, `Role::Proof`,
  zero `Arm64` and zero target-ISA imports).
- **Exports**:
  - `Slice.disjoint`, `Slice.disjointB`, `Slice.fullOrigin`, and ergonomic `InstOk` constructors
    for common read-only, mutable, aliased-immutable, and single-consumed calling shapes.
  - Aliased immutable borrow lemmas (`InstOk.immut_alias_pair`, `readSlice_same_origin_alias`,
    `interp_borrow_discarded`, `interp_focus_read_two_discarded`, `interp_focus_read_two_distinct`,
    `interp_focus_read_two_disjoint`).
  - `fresh` / `consumed` origin-table and `WellSized` framing across stacked `applyCall` steps,
    plus polymorphic `interp` soundness (`interpFresh`, `interp_applyFresh_eq`,
    `interp_applyCall_fresh_only`, `interp_applyCall_consume_only`,
    `interp_call_write_frame_ro_mut*`, `interp_call_write_frame_two_mut`).
  - Direct `applyCall` readback helpers for immutable origins and full-origin mutable outputs.
-/

public section

namespace ProofLib.V4.Shallow

open AtomSep.IPM

private theorem lt_of_getElem?_eq_some {α : Type _} {l : List α} {i : Nat} {x : α}
    (h : l[i]? = some x) : i < l.length :=
  Nat.lt_of_not_ge fun hge => by rw [List.getElem?_eq_none hge] at h; cases h

/-! ## 1. `Slice` Disjointness & `InstOk` Constructors -/

/-- Two slices are disjoint when they inhabit distinct origins or non-overlapping byte ranges. -/
@[expose] def Slice.disjoint (s t : Slice) : Prop :=
  s.origin ≠ t.origin ∨ s.off + s.len ≤ t.off ∨ t.off + t.len ≤ s.off

/-- Decidable boolean check for `Slice.disjoint`. -/
@[expose] def Slice.disjointB (s t : Slice) : Bool :=
  (s.origin != t.origin) || decide (s.off + s.len ≤ t.off) || decide (t.off + t.len ≤ s.off)

/-- Slice covering the entire `[0, len)` byte range of origin `oid`. -/
@[expose, reducible] def Slice.fullOrigin (oid : OriginId) (len : Nat) : Slice :=
  ⟨oid, 0, len⟩

theorem Slice.disjoint_of_disjointB {s t : Slice} (h : s.disjointB t = true) : s.disjoint t := by
  simp only [Slice.disjointB, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at h
  rcases h with (h | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

theorem Slice.disjoint_of_origin_ne {s t : Slice} (h : s.origin ≠ t.origin) : s.disjoint t :=
  Or.inl h

theorem Slice.disjoint_symm {s t : Slice} (h : s.disjoint t) : t.disjoint s := by
  rcases h with hne | hle | hge
  · exact Or.inl hne.symm
  · exact Or.inr (Or.inr hle)
  · exact Or.inr (Or.inl hge)

theorem InstOk.of_origins_eq {st₁ st₂ : MemState} {DivW : Type} {S : CallSummary DivW}
    {σ : List Slice} (heq : st₁.origins = st₂.origins) (h : InstOk st₁ S σ) :
    InstOk st₂ S σ := by
  unfold InstOk at h ⊢; rw [← heq]; exact h

theorem InstOk.preserve_writeOrigin {st : MemState} {DivW : Type} {S : CallSummary DivW}
    {σ : List Slice} {oid : OriginId} {newBs : Bytes} (h : InstOk st S σ) :
    InstOk (st.writeOrigin oid newBs) S σ :=
  h.of_origins_eq rfl

theorem InstOk.preserve_writeSlice {st : MemState} {DivW : Type} {S : CallSummary DivW}
    {σ : List Slice} {s : Slice} {newBs : Bytes} (h : InstOk st S σ) :
    InstOk (st.writeSlice s newBs) S σ :=
  h.of_origins_eq rfl

theorem InstOk.preserve_storeVal {st : MemState} {DivW : Type} {S : CallSummary DivW}
    {σ : List Slice} {w : MemW} {s : Slice} {v : Val} (h : InstOk st S σ) :
    InstOk (st.storeVal w s v) S σ :=
  h.of_origins_eq rfl

theorem InstOk.preserve_applyWrites {st : MemState} {DivW : Type} {S : CallSummary DivW}
    {σ : List Slice} {ps : List Bool} {σ' : List Slice} {outs : List Bytes} (h : InstOk st S σ) :
    InstOk (st.applyWrites ps σ' outs) S σ :=
  h.of_origins_eq (applyWrites_origins st ps σ' outs).symm

/-- Any all-immutable, non-consuming summary instantiates cleanly with arbitrary (possibly aliased
    or overlapping) slices of matching arity. -/
theorem InstOk.of_all_immut {st : MemState} {DivW : Type} {S : CallSummary DivW} {σ : List Slice}
    (hAll : S.params.all (· == false) = true) (hCons : S.consumed = [])
    (hlen : σ.length = S.params.length) : InstOk st S σ := by
  have noTrue : ∀ (k : Nat), S.params[k]? = some true → False := fun k hk => by
    have hf := List.all_eq_true.mp hAll true (List.mem_of_getElem? hk)
    simp at hf
  exact InstOk.of_consumed_nil hCons hlen
    (fun k _ _ hp => False.elim (noTrue k hp))
    (fun k l _ _ _ _ _ hor => hor.elim (fun h => False.elim (noTrue k h))
      (fun h => False.elim (noTrue l h)))

theorem InstOk.of_params1_immut {st : MemState} {DivW : Type} {S : CallSummary DivW} (s0 : Slice)
    (hp : S.params = [false]) (hCons : S.consumed = []) : InstOk st S [s0] :=
  InstOk.of_all_immut (by simp [hp]) hCons (by simp [hp])

theorem InstOk.of_params1_mut {st : MemState} {DivW : Type} {S : CallSummary DivW} {s0 : Slice}
    (hp : S.params = [true]) (hCons : S.consumed = []) (hw0 : Writable st.origins s0) :
    InstOk st S [s0] := by
  refine InstOk.of_consumed_nil hCons (by simp [hp]) ?_ ?_
  · intro k s hσ _
    rcases k with _ | k
    · simp at hσ; subst hσ; exact hw0
    · simp at hσ
  · intro k l _ _ hkl hσk hσl _
    rcases k with _ | k <;> rcases l with _ | l <;> simp at hσk hσl <;> omega

theorem InstOk.of_params2_immut_immut {st : MemState} {DivW : Type} {S : CallSummary DivW}
    (s0 s1 : Slice) (hp : S.params = [false, false]) (hCons : S.consumed = []) :
    InstOk st S [s0, s1] :=
  InstOk.of_all_immut (by simp [hp]) hCons (by simp [hp])

theorem InstOk.of_params2_mut_immut {st : MemState} {DivW : Type} {S : CallSummary DivW}
    {s0 s1 : Slice} (hp : S.params = [true, false]) (hCons : S.consumed = [])
    (hw0 : Writable st.origins s0) (hd01 : s0.disjoint s1) : InstOk st S [s0, s1] := by
  refine InstOk.of_consumed_nil hCons (by simp [hp]) ?_ ?_
  · intro k s hσ hpk
    rw [hp] at hpk
    rcases k with _ | _ | k
    · simp at hσ; subst hσ; exact hw0
    · simp at hpk
    · simp at hσ
  · intro k l s t hkl hσk hσl _
    rcases k with _ | _ | k <;> rcases l with _ | _ | l <;>
      first | omega | (simp at hσl; done) | (simp at hσk; done) | (simp at hσk hσl; subst hσk; subst hσl; exact hd01)

theorem InstOk.of_params2_immut_mut {st : MemState} {DivW : Type} {S : CallSummary DivW}
    {s0 s1 : Slice} (hp : S.params = [false, true]) (hCons : S.consumed = [])
    (hw1 : Writable st.origins s1) (hd01 : s0.disjoint s1) : InstOk st S [s0, s1] := by
  refine InstOk.of_consumed_nil hCons (by simp [hp]) ?_ ?_
  · intro k s hσ hpk
    rw [hp] at hpk
    rcases k with _ | _ | k
    · simp at hpk
    · simp at hσ; subst hσ; exact hw1
    · simp at hσ
  · intro k l s t hkl hσk hσl _
    rcases k with _ | _ | k <;> rcases l with _ | _ | l <;>
      first | omega | (simp at hσl; done) | (simp at hσk; done) | (simp at hσk hσl; subst hσk; subst hσl; exact hd01)

theorem InstOk.of_params3_immut_mut_mut {st : MemState} {DivW : Type} {S : CallSummary DivW}
    {s0 s1 s2 : Slice} (hp : S.params = [false, true, true]) (hCons : S.consumed = [])
    (hw1 : Writable st.origins s1) (hw2 : Writable st.origins s2)
    (hd01 : s0.disjoint s1) (hd02 : s0.disjoint s2) (hd12 : s1.disjoint s2) :
    InstOk st S [s0, s1, s2] := by
  refine InstOk.of_consumed_nil hCons (by simp [hp]) ?_ ?_
  · intro k s hσ hpk
    rw [hp] at hpk
    rcases k with _ | _ | _ | k
    · simp at hpk
    · simp at hσ; subst hσ; exact hw1
    · simp at hσ; subst hσ; exact hw2
    · simp at hσ
  · intro k l s t hkl hσk hσl _
    rcases k with _ | _ | _ | k <;> rcases l with _ | _ | _ | l <;>
      first
        | omega | (simp at hσl; done) | (simp at hσk; done)
        | (simp at hσk hσl; subst hσk; subst hσl; exact hd01)
        | (simp at hσk hσl; subst hσk; subst hσl; exact hd02)
        | (simp at hσk hσl; subst hσk; subst hσl; exact hd12)

theorem InstOk.of_params4_immut_immut_mut_mut {st : MemState} {DivW : Type} {S : CallSummary DivW}
    {s0 s1 s2 s3 : Slice} (hp : S.params = [false, false, true, true]) (hCons : S.consumed = [])
    (hw2 : Writable st.origins s2) (hw3 : Writable st.origins s3)
    (hd02 : s0.disjoint s2) (hd03 : s0.disjoint s3)
    (hd12 : s1.disjoint s2) (hd13 : s1.disjoint s3) (hd23 : s2.disjoint s3) :
    InstOk st S [s0, s1, s2, s3] := by
  refine InstOk.of_consumed_nil hCons (by simp [hp]) ?_ ?_
  · intro k s hσ hpk
    rw [hp] at hpk
    rcases k with _ | _ | _ | _ | k
    · simp at hpk
    · simp at hpk
    · simp at hσ; subst hσ; exact hw2
    · simp at hσ; subst hσ; exact hw3
    · simp at hσ
  · intro k l s t hkl hσk hσl hmut
    rw [hp] at hmut
    rcases k with _ | _ | _ | _ | k <;> rcases l with _ | _ | _ | _ | l <;>
      first
        | omega | (simp at hσl; done) | (simp at hσk; done) | (simp at hmut; done)
        | (simp at hσk hσl; subst hσk; subst hσl; exact hd02)
        | (simp at hσk hσl; subst hσk; subst hσl; exact hd03)
        | (simp at hσk hσl; subst hσk; subst hσl; exact hd12)
        | (simp at hσk hσl; subst hσk; subst hσl; exact hd13)
        | (simp at hσk hσl; subst hσk; subst hσl; exact hd23)

/-- General `InstOk` constructor for summaries that consume a single parameter index `k`. -/
theorem InstOk.of_consumed_single {st : MemState} {DivW : Type} {S : CallSummary DivW}
    {σ : List Slice} {k : Nat} {s : Slice} {o : Origin}
    (hCons : S.consumed = [k]) (hlen : σ.length = S.params.length)
    (hw : ∀ (i : Nat) (si : Slice), σ[i]? = some si → S.params[i]? = some true →
      Writable st.origins si)
    (hdisj : ∀ (i j : Nat) (si sj : Slice), i < j → σ[i]? = some si → σ[j]? = some sj →
      (S.params[i]? = some true ∨ S.params[j]? = some true) → si.disjoint sj)
    (hσk : σ[k]? = some s) (hpk : S.params[k]? = some true)
    (ho : st.origins[s.origin]? = some (some o))
    (hmut : o.kind = .mut) (hnw : o.ext.NoWrap) (hoff : s.off = 0) (hslen : s.len = o.ext.len)
    (huniq : ∀ (l : Nat) (t : Slice), l ≠ k → σ[l]? = some t → t.origin ≠ s.origin) :
    InstOk st S σ := by
  refine ⟨hlen, hw, hdisj, by simp [hCons], fun c hc => ?_⟩
  rw [hCons] at hc; simp at hc; subst hc
  exact ⟨s, o, hσk, hpk, ho, hmut, hnw, hoff, hslen, huniq⟩

/-- Single-parameter consuming summary (`params = [true]`, `consumed = [0]`), e.g. `free`. -/
theorem InstOk.of_consumed_single_param1 {st : MemState} {DivW : Type} {S : CallSummary DivW}
    {s : Slice} {o : Origin} (hp : S.params = [true]) (hCons : S.consumed = [0])
    (ho : st.origins[s.origin]? = some (some o)) (hmut : o.kind = .mut) (hnw : o.ext.NoWrap)
    (hoff : s.off = 0) (hslen : s.len = o.ext.len) : InstOk st S [s] := by
  refine InstOk.of_consumed_single hCons (by simp [hp]) ?_ ?_ (by simp) (by simp [hp])
    ho hmut hnw hoff hslen ?_
  · intro i si hσ _
    rcases i with _ | i
    · simp at hσ; subst hσ; exact ⟨o, ho, hmut, hnw, by omega⟩
    · simp at hσ
  · intro i j _ _ hij hσi hσj _
    rcases i with _ | i <;> rcases j with _ | j <;> simp at hσi hσj <;> omega
  · intro l _ hne hσl
    rcases l with _ | l
    · exact False.elim (hne rfl)
    · simp at hσl

theorem InstOk.preserve_alloc {st : MemState} {DivW : Type} {S : CallSummary DivW}
    {σ : List Slice} {o : Origin} {bs : Bytes} (h : InstOk st S σ) :
    InstOk (st.alloc o bs).1 S σ := by
  have get_alloc : ∀ {i : Nat} {o' : Origin},
      st.origins[i]? = some (some o') → (st.alloc o bs).1.origins[i]? = some (some o') :=
    fun hi => by simp only [MemState.alloc]; rw [List.getElem?_append_left (lt_of_getElem?_eq_some hi)]; exact hi
  rcases h with ⟨hlen, hw, hdisj, hnodup, hcons⟩
  refine ⟨hlen, fun k s hσ hpk => ?_, hdisj, hnodup, fun k hk => ?_⟩
  · rcases hw k s hσ hpk with ⟨o', ho', hmut, hnw, hle⟩
    exact ⟨o', get_alloc ho', hmut, hnw, hle⟩
  · rcases hcons k hk with ⟨s, o', hσ, hpk, ho', hmut, hnw, hoff, hslen, huniq⟩
    exact ⟨s, o', hσ, hpk, get_alloc ho', hmut, hnw, hoff, hslen, huniq⟩

theorem InstOk.preserve_free_untouched {st : MemState} {DivW : Type} {S : CallSummary DivW}
    {σ : List Slice} {freeId : OriginId} (h : InstOk st S σ)
    (hnot : ∀ s ∈ σ, s.origin ≠ freeId) : InstOk (st.free freeId) S σ := by
  have get_free : ∀ {i : Nat}, i ≠ freeId → (st.free freeId).origins[i]? = st.origins[i]? :=
    fun hne => by simp [MemState.free, List.getElem?_set_ne (Ne.symm hne)]
  rcases h with ⟨hlen, hw, hdisj, hnodup, hcons⟩
  refine ⟨hlen, fun k s hσ hpk => ?_, hdisj, hnodup, fun k hk => ?_⟩
  · rcases hw k s hσ hpk with ⟨o', ho', hmut, hnw, hle⟩
    exact ⟨o', by rw [get_free (hnot s (List.mem_of_getElem? hσ))]; exact ho', hmut, hnw, hle⟩
  · rcases hcons k hk with ⟨s, o', hσ, hpk, ho', hmut, hnw, hoff, hslen, huniq⟩
    exact ⟨s, o', hσ, hpk, by rw [get_free (hnot s (List.mem_of_getElem? hσ))]; exact ho',
      hmut, hnw, hoff, hslen, huniq⟩

private theorem instOk_preserve_applyConsumed_untouched {st : MemState} {DivW : Type}
    {S : CallSummary DivW} {σ σCall : List Slice} :
    ∀ (consumed : List Nat), InstOk st S σ →
      (∀ k ∈ consumed, ∀ t, σCall[k]? = some t → ∀ s ∈ σ, s.origin ≠ t.origin) →
      InstOk (st.applyConsumed σCall consumed) S σ
  | [], h, _ => h
  | k :: ks, h, hnot => by
      simp only [MemState.applyConsumed]
      cases hσ : σCall[k]? with
      | none =>
          exact instOk_preserve_applyConsumed_untouched ks h
            (fun k' hk' => hnot k' (List.mem_cons_of_mem _ hk'))
      | some t =>
          exact instOk_preserve_applyConsumed_untouched ks
            (h.preserve_free_untouched (hnot k (List.mem_cons_self ..) t hσ))
            (fun k' hk' => hnot k' (List.mem_cons_of_mem _ hk'))

private theorem instOk_preserve_applyFresh {st : MemState} {DivW : Type}
    {S : CallSummary DivW} {σ : List Slice} :
    ∀ (fresh : List (Origin × Bytes)), InstOk st S σ → InstOk (st.applyFresh fresh) S σ
  | [], h => h
  | (_, _) :: rest, h => instOk_preserve_applyFresh rest h.preserve_alloc

/-- `InstOk st S σ` is preserved across any `applyCall` whose `consumed` indices do not free an
    origin referenced by `σ`. -/
theorem InstOk.preserve_applyCall_untouched {st : MemState} {DivW : Type} {S : CallSummary DivW}
    {σ : List Slice} {ps : List Bool} {σCall : List Slice} {outs : List Bytes}
    {consumed : List Nat} {fresh : List (Origin × Bytes)} (h : InstOk st S σ)
    (hnot : ∀ k ∈ consumed, ∀ t, σCall[k]? = some t → ∀ s ∈ σ, s.origin ≠ t.origin) :
    InstOk (st.applyCall ps σCall outs consumed fresh) S σ :=
  instOk_preserve_applyFresh fresh
    (instOk_preserve_applyConsumed_untouched consumed h.preserve_applyWrites hnot)

/-! ## 2. Aliased Immutable Borrow Lemmas -/

/-- Any pair of immutable parameters `(k, l)` in `S.params` may alias the exact same slice (same
    origin and overlapping byte range) without violating `InstOk`. -/
theorem InstOk.immut_alias_pair {st : MemState} {DivW : Type} {S : CallSummary DivW}
    {σ : List Slice} {k l : Nat} {s : Slice} (hinst : InstOk st S σ)
    (hpk : S.params[k]? = some false) (hpl : S.params[l]? = some false) (hσk : σ[k]? = some s) :
    InstOk st S (σ.set l s) := by
  rcases hinst with ⟨hlen, hw, hdisj, hnodup, hcons⟩
  have hlt_l : l < σ.length := by have := lt_of_getElem?_eq_some hpl; omega
  have hdisj_sym : ∀ {i j : Nat} {si sj : Slice}, i ≠ j → σ[i]? = some si → σ[j]? = some sj →
      (S.params[i]? = some true ∨ S.params[j]? = some true) → si.disjoint sj := by
    intro i j si sj hne hσi hσj hmut
    rcases Nat.lt_or_gt_of_ne hne with hij | hji
    · exact hdisj i j si sj hij hσi hσj hmut
    · exact Slice.disjoint_symm (hdisj j i sj si hji hσj hσi hmut.symm)
  refine ⟨by simp [hlen], ?_, ?_, hnodup, ?_⟩
  · intro i si hσi hpi
    have hne : i ≠ l := fun heq => by subst heq; rw [hpl] at hpi; cases hpi
    rw [List.getElem?_set_ne (Ne.symm hne)] at hσi
    exact hw i si hσi hpi
  · intro i j si sj hij hσi hσj hmut
    by_cases hil : i = l
    · subst hil
      have hpj : S.params[j]? = some true :=
        hmut.elim (fun h1 => by rw [hpl] at h1; cases h1) id
      have hjk : j ≠ k := fun heq => by subst heq; rw [hpk] at hpj; cases hpj
      rw [List.getElem?_set_self hlt_l] at hσi; cases hσi
      rw [List.getElem?_set_ne (Ne.symm (Nat.ne_of_gt hij))] at hσj
      exact hdisj_sym (Ne.symm hjk) hσk hσj (Or.inr hpj)
    · by_cases hjl : j = l
      · subst hjl
        have hpi : S.params[i]? = some true :=
          hmut.elim id (fun h2 => by rw [hpl] at h2; cases h2)
        have hik : i ≠ k := fun heq => by subst heq; rw [hpk] at hpi; cases hpi
        rw [List.getElem?_set_ne (Ne.symm hil)] at hσi
        rw [List.getElem?_set_self hlt_l] at hσj; cases hσj
        exact hdisj_sym hik hσi hσk (Or.inl hpi)
      · rw [List.getElem?_set_ne (Ne.symm hil)] at hσi
        rw [List.getElem?_set_ne (Ne.symm hjl)] at hσj
        exact hdisj i j si sj hij hσi hσj hmut
  · intro c hc
    rcases hcons c hc with ⟨sc, oc, hσc, hpc, hoc, hmut, hnw, hoff, hslen, huniq⟩
    have hcl : c ≠ l := fun heq => by subst heq; rw [hpl] at hpc; cases hpc
    have hck : c ≠ k := fun heq => by subst heq; rw [hpk] at hpc; cases hpc
    refine ⟨sc, oc, by rw [List.getElem?_set_ne (Ne.symm hcl)]; exact hσc, hpc, hoc,
      hmut, hnw, hoff, hslen, fun j t hjc hσj => ?_⟩
    by_cases hjl : j = l
    · subst hjl; rw [List.getElem?_set_self hlt_l] at hσj; cases hσj
      exact huniq k s (Ne.symm hck) hσk
    · rw [List.getElem?_set_ne (Ne.symm hjl)] at hσj; exact huniq j t hjc hσj

/-- Overlapping aliased slices on the same origin agree at every shared byte position. -/
theorem readSlice_same_origin_alias (st : MemState) {s₁ s₂ : Slice}
    (horig : s₁.origin = s₂.origin) {i j : Nat}
    (hi : i < s₁.len) (hj : j < s₂.len) (hoff : s₁.off + i = s₂.off + j) :
    (st.readSlice s₁)[i]? = (st.readSlice s₂)[j]? := by
  simp only [MemState.readSlice, List.getElem?_take, List.getElem?_drop, hi, hj, ↓reduceIte,
    horig, hoff]

/-! ## 3. `fresh` / `consumed` Origin Framing & `WellSized` Preservation -/

theorem applyConsumed_origins_getElem?_ne (st : MemState) (σ : List Slice) :
    ∀ (consumed : List Nat) {oid : OriginId},
      (∀ k ∈ consumed, ∀ s, σ[k]? = some s → s.origin ≠ oid) →
      (st.applyConsumed σ consumed).origins[oid]? = st.origins[oid]?
  | [], _, _ => rfl
  | k :: ks, oid, hnot => by
      simp only [MemState.applyConsumed]
      cases hσ : σ[k]? with
      | none =>
          exact applyConsumed_origins_getElem?_ne st σ ks
            (fun k' hk' => hnot k' (List.mem_cons_of_mem _ hk'))
      | some s =>
          rw [applyConsumed_origins_getElem?_ne (st.free s.origin) σ ks
            (fun k' hk' => hnot k' (List.mem_cons_of_mem _ hk'))]
          simp [MemState.free, List.getElem?_set_ne (hnot k (List.mem_cons_self ..) s hσ)]

private theorem applyConsumed_origins_getElem?_none (st : MemState) (σ : List Slice) :
    ∀ (consumed : List Nat) {oid : OriginId},
      st.origins[oid]? = some none →
      (st.applyConsumed σ consumed).origins[oid]? = some none
  | [], _, h => h
  | k :: ks, oid, h => by
      simp only [MemState.applyConsumed]
      cases hσ : σ[k]? with
      | none => exact applyConsumed_origins_getElem?_none st σ ks h
      | some s =>
          refine applyConsumed_origins_getElem?_none (st.free s.origin) σ ks ?_
          by_cases heq : s.origin = oid
          · subst heq; simp [MemState.free, List.getElem?_set_self (lt_of_getElem?_eq_some h)]
          · simp [MemState.free, List.getElem?_set_ne heq, h]

theorem applyConsumed_origins_getElem?_mem (st : MemState) (σ : List Slice) :
    ∀ (consumed : List Nat) {k : Nat} {s : Slice},
      k ∈ consumed → σ[k]? = some s → s.origin < st.origins.length →
      (st.applyConsumed σ consumed).origins[s.origin]? = some none
  | [], _, _, hmem, _, _ => by cases hmem
  | k' :: ks, k, s, hmem, hσ, hlt => by
      simp only [MemState.applyConsumed]
      rcases List.mem_cons.mp hmem with rfl | htail
      · rw [hσ]
        exact applyConsumed_origins_getElem?_none (st.free s.origin) σ ks
          (by simp [MemState.free, List.getElem?_set_self hlt])
      · cases hσ' : σ[k']? with
        | none => exact applyConsumed_origins_getElem?_mem st σ ks htail hσ hlt
        | some s' =>
            exact applyConsumed_origins_getElem?_mem (st.free s'.origin) σ ks htail hσ
              (by simp [MemState.free, hlt])

theorem applyFresh_origins_length (st : MemState) :
    ∀ (fresh : List (Origin × Bytes)),
      (st.applyFresh fresh).origins.length = st.origins.length + fresh.length
  | [] => by simp [MemState.applyFresh]
  | (o, bs) :: rest => by
      simp only [MemState.applyFresh]
      rw [applyFresh_origins_length (st.alloc o bs).1 rest]
      simp [MemState.alloc]; omega

theorem applyFresh_origins_getElem?_lt (st : MemState) :
    ∀ (fresh : List (Origin × Bytes)) {oid : OriginId},
      oid < st.origins.length →
      (st.applyFresh fresh).origins[oid]? = st.origins[oid]?
  | [], _, _ => rfl
  | (o, bs) :: rest, oid, hlt => by
      simp only [MemState.applyFresh]
      rw [applyFresh_origins_getElem?_lt (st.alloc o bs).1 rest (oid := oid)
        (by simp [MemState.alloc]; exact Nat.lt_succ_of_lt hlt)]
      simp only [MemState.alloc]
      exact List.getElem?_append_left hlt

theorem applyFresh_origins_getElem?_ge (st : MemState) :
    ∀ (fresh : List (Origin × Bytes)) {oid : OriginId},
      st.origins.length ≤ oid →
      (st.applyFresh fresh).origins[oid]? =
        (fresh[oid - st.origins.length]?).map (fun p => some p.1)
  | [], oid, hge => by simp [MemState.applyFresh, List.getElem?_eq_none hge]
  | (o, bs) :: rest, oid, hge => by
      simp only [MemState.applyFresh]
      by_cases heq : oid = st.origins.length
      · subst heq
        rw [applyFresh_origins_getElem?_lt (st.alloc o bs).1 rest (oid := st.origins.length)
          (by simp [MemState.alloc])]
        simp [MemState.alloc]
      · have hge' : st.origins.length + 1 ≤ oid :=
          Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hge (Ne.symm heq))
        rw [applyFresh_origins_getElem?_ge (st.alloc o bs).1 rest (oid := oid)
          (by simp [MemState.alloc]; exact hge')]
        have hsub : oid - st.origins.length = (oid - (st.origins.length + 1)) + 1 := by
          dsimp only [OriginId] at hge heq hge' ⊢; omega
        simp [MemState.alloc, hsub]

theorem readOrigin_applyFresh_eq (st : MemState) :
    ∀ (fresh : List (Origin × Bytes)) {j : Nat} {o : Origin} {bs : Bytes},
      fresh[j]? = some (o, bs) →
      (st.applyFresh fresh).readOrigin (st.origins.length + j) = bs
  | [], _, _, _, h => by simp at h
  | (o, bs) :: rest, 0, o', bs', h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp only [MemState.applyFresh, Nat.add_zero]
      rw [readOrigin_applyFresh_lt (st.alloc o bs).1 rest (oid := st.origins.length)
        (by simp [MemState.alloc])]
      exact readOrigin_alloc_eq st o bs
  | (o', bs') :: rest, j + 1, o, bs, h => by
      simp only [List.getElem?_cons_succ] at h
      simp only [MemState.applyFresh]
      rw [show st.origins.length + (j + 1) = (st.alloc o' bs').1.origins.length + j by
        simp [MemState.alloc]; omega]
      exact readOrigin_applyFresh_eq (st.alloc o' bs').1 rest h

theorem applyCall_origins_length (st : MemState) (ps : List Bool) (σ : List Slice)
    (outs : List Bytes) (consumed : List Nat) (fresh : List (Origin × Bytes)) :
    (st.applyCall ps σ outs consumed fresh).origins.length = st.origins.length + fresh.length := by
  unfold MemState.applyCall
  rw [applyFresh_origins_length, applyConsumed_origins_length, applyWrites_origins]

theorem applyCall_origins_untouched (st : MemState) (ps : List Bool) (σ : List Slice)
    (outs : List Bytes) (consumed : List Nat) (fresh : List (Origin × Bytes))
    {oid : OriginId} (hlt : oid < st.origins.length)
    (hnot : ∀ k ∈ consumed, ∀ s, σ[k]? = some s → s.origin ≠ oid) :
    (st.applyCall ps σ outs consumed fresh).origins[oid]? = st.origins[oid]? := by
  unfold MemState.applyCall
  rw [applyFresh_origins_getElem?_lt _ fresh (by rw [applyConsumed_origins_length, applyWrites_origins]; exact hlt),
      applyConsumed_origins_getElem?_ne _ σ consumed hnot, applyWrites_origins]

theorem applyCall_origins_consumed (st : MemState) (ps : List Bool) (σ : List Slice)
    (outs : List Bytes) (consumed : List Nat) (fresh : List (Origin × Bytes))
    {k : Nat} {s : Slice} (hmem : k ∈ consumed) (hσ : σ[k]? = some s)
    (hlt : s.origin < st.origins.length) :
    (st.applyCall ps σ outs consumed fresh).origins[s.origin]? = some none := by
  unfold MemState.applyCall
  rw [applyFresh_origins_getElem?_lt _ fresh (by rw [applyConsumed_origins_length, applyWrites_origins]; exact hlt)]
  exact applyConsumed_origins_getElem?_mem _ σ consumed hmem hσ (by rw [applyWrites_origins]; exact hlt)

theorem applyCall_origins_fresh (st : MemState) (ps : List Bool) (σ : List Slice)
    (outs : List Bytes) (consumed : List Nat) (fresh : List (Origin × Bytes))
    {j : Nat} {o : Origin} {bs : Bytes} (hget : fresh[j]? = some (o, bs)) :
    (st.applyCall ps σ outs consumed fresh).origins[st.origins.length + j]? = some (some o) := by
  unfold MemState.applyCall
  have hlen : ((st.applyWrites ps σ outs).applyConsumed σ consumed).origins.length =
      st.origins.length := by rw [applyConsumed_origins_length, applyWrites_origins]
  rw [applyFresh_origins_getElem?_ge _ fresh (by omega), hlen]; simp [hget]

theorem applyCall_consumed_nil_fresh_nil_origins (st : MemState) (ps : List Bool)
    (σ : List Slice) (outs : List Bytes) :
    (st.applyCall ps σ outs [] []).origins = st.origins :=
  applyWrites_origins st ps σ outs

theorem writable_applyCall_untouched {st : MemState} {ps : List Bool} {σ : List Slice}
    {outs : List Bytes} {consumed : List Nat} {fresh : List (Origin × Bytes)} {s : Slice}
    (hw : Writable st.origins s)
    (hnot : ∀ k ∈ consumed, ∀ t, σ[k]? = some t → t.origin ≠ s.origin) :
    Writable (st.applyCall ps σ outs consumed fresh).origins s := by
  rcases hw with ⟨o, ho, hmut, hnw, hle⟩
  exact ⟨o, by rw [applyCall_origins_untouched st ps σ outs consumed fresh (lt_of_getElem?_eq_some ho) hnot]; exact ho,
    hmut, hnw, hle⟩

theorem resolves_applyCall_untouched {st : MemState} {ps : List Bool} {σ : List Slice}
    {outs : List Bytes} {consumed : List Nat} {fresh : List (Origin × Bytes)}
    {addr : BitVec 64} {n : Nat} {s : Slice} (hres : Resolves st.origins addr n s)
    (hnot : ∀ k ∈ consumed, ∀ t, σ[k]? = some t → t.origin ≠ s.origin) :
    Resolves (st.applyCall ps σ outs consumed fresh).origins addr n s := by
  rcases hres with ⟨hslen, o, ho, hnw, hle, haddr⟩
  exact ⟨hslen, o, by rw [applyCall_origins_untouched st ps σ outs consumed fresh (lt_of_getElem?_eq_some ho) hnot]; exact ho,
    hnw, hle, haddr⟩

theorem wellSized_applyWrites {st : MemState} :
    ∀ (ps : List Bool) (σ : List Slice) (outs : List Bytes), st.WellSized →
      (∀ (k : Nat) (s : Slice) (out : Bytes),
        ps[k]? = some true → σ[k]? = some s → outs[k]? = some out →
        out.length = s.len ∧ ∀ o, st.origins[s.origin]? = some (some o) → s.off + s.len ≤ o.ext.len) →
      (st.applyWrites ps σ outs).WellSized
  | [], _, _, hws, _ => hws
  | true :: _, [], _, hws, _ => hws
  | false :: _, [], _, hws, _ => hws
  | true :: _, _ :: _, [], hws, _ => hws
  | false :: _, _ :: _, [], hws, _ => hws
  | true :: ps, s :: σ, out :: outs, hws, h => by
      simp only [MemState.applyWrites]
      have h0 := h 0 s out rfl rfl rfl
      exact wellSized_applyWrites ps σ outs (wellSized_writeSlice hws h0.1 h0.2)
        (fun k s' out' hp hσ ho => h (k + 1) s' out' hp hσ ho)
  | false :: ps, _ :: σ, _ :: outs, hws, h => by
      simp only [MemState.applyWrites]
      exact wellSized_applyWrites ps σ outs hws
        (fun k s' out' hp hσ ho => h (k + 1) s' out' hp hσ ho)

theorem wellSized_applyConsumed {st : MemState} (σ : List Slice) :
    ∀ (consumed : List Nat), st.WellSized → (st.applyConsumed σ consumed).WellSized
  | [], hws => hws
  | k :: ks, hws => by
      simp only [MemState.applyConsumed]
      cases σ[k]? with
      | none => exact wellSized_applyConsumed σ ks hws
      | some s => exact wellSized_applyConsumed σ ks (wellSized_free hws s.origin)

theorem wellSized_applyFresh {st : MemState} :
    ∀ (fresh : List (Origin × Bytes)), st.WellSized →
      (∀ p ∈ fresh, p.2.length = p.1.ext.len) → (st.applyFresh fresh).WellSized
  | [], hws, _ => hws
  | (o, bs) :: rest, hws, hf =>
      wellSized_applyFresh rest (wellSized_alloc hws (hf (o, bs) (List.mem_cons_self ..)))
        (fun p hp => hf p (List.mem_cons_of_mem _ hp))

theorem wellSized_applyCall {st : MemState} (hws : st.WellSized)
    {ps : List Bool} {σ : List Slice} {outs : List Bytes}
    {consumed : List Nat} {fresh : List (Origin × Bytes)}
    (hw : ∀ (k : Nat) (s : Slice) (out : Bytes),
      ps[k]? = some true → σ[k]? = some s → outs[k]? = some out →
      out.length = s.len ∧ ∀ o, st.origins[s.origin]? = some (some o) → s.off + s.len ≤ o.ext.len)
    (hf : ∀ p ∈ fresh, p.2.length = p.1.ext.len) :
    (st.applyCall ps σ outs consumed fresh).WellSized :=
  wellSized_applyFresh fresh
    (wellSized_applyConsumed σ consumed (wellSized_applyWrites ps σ outs hws hw)) hf

/-! ## 4. Polymorphic Separation-Logic `interp` Call-Site Framing -/

section InterpCallSite

variable {Prop_ : Type} [L : AtomSep.IPM.IpmLogic Prop_]

private theorem interpFrom_congr_live {bytes₁ bytes₂ : Contents} :
    ∀ (i : Nat) (os : Origins),
      (∀ (k : Nat) (o : Origin), os[k]? = some (some o) → bytes₁ (i + k) = bytes₂ (i + k)) →
      interpFrom (L := L) bytes₁ i os = interpFrom (L := L) bytes₂ i os
  | _, [], _ => rfl
  | i, none :: rest, h => by
      simp only [interpFrom]
      refine interpFrom_congr_live (i + 1) rest fun k o hk => ?_
      simpa [show i + 1 + k = i + (k + 1) by omega] using h (k + 1) o hk
  | i, some o :: rest, h => by
      simp only [interpFrom]
      rw [show bytes₁ i = bytes₂ i by simpa using h 0 o rfl]
      congr 1
      refine interpFrom_congr_live (i + 1) rest fun k o' hk => ?_
      simpa [show i + 1 + k = i + (k + 1) by omega] using h (k + 1) o' hk

private theorem interp_free_writeOrigin_eq {st : MemState} {oid : OriginId} (bs' : Bytes) :
    interp (L := L) ((st.writeOrigin oid bs').free oid) = interp (L := L) (st.free oid) := by
  simp only [interp, MemState.free, MemState.writeOrigin]
  refine interpFrom_congr_live 0 (st.origins.set oid none) fun k o hk => ?_
  have hne : k ≠ oid := fun heq => by
    subst heq
    have hlt : k < st.origins.length := by have := lt_of_getElem?_eq_some hk; simp at this; exact this
    rw [List.getElem?_set_self hlt] at hk; cases hk
  simp [hne]

/-- Iterated `ptsTo` interpretation for a list of freshly allocated `(Origin × Bytes)` entries. -/
@[expose] def interpFresh {Prop_ : Type} [L : AtomSep.IPM.IpmLogic Prop_] :
    List (Origin × Bytes) → Prop_
  | [] => L.emp
  | (o, bs) :: rest => L.sepConj (L.ptsTo o.ext.base o.kind.dq bs) (interpFresh rest)

theorem interp_applyFresh_eq (st : MemState) :
    ∀ (fresh : List (Origin × Bytes)),
      interp (L := L) (st.applyFresh fresh) =
        L.sepConj (interp (L := L) st) (interpFresh (L := L) fresh)
  | [] => by simp [MemState.applyFresh, interpFresh, L.sepConj_emp]
  | (o, bs) :: rest => by
      simp only [MemState.applyFresh, interpFresh]
      rw [interp_applyFresh_eq (st.alloc o bs).1 rest, interp_alloc_eq, L.sepConj_assoc]

private theorem applyWrites_of_all_false (st : MemState) :
    ∀ (ps : List Bool) (σ : List Slice) (outs : List Bytes),
      ps.all (· == false) = true → st.applyWrites ps σ outs = st
  | [], _, _, _ => rfl
  | true :: _, _, _, hall => by simp at hall
  | false :: _, [], _, _ => rfl
  | false :: _, _ :: _, [], _ => rfl
  | false :: ps, _ :: σ, _ :: outs, hall => by
      simp only [List.all_cons, beq_self_eq_true, Bool.true_and] at hall
      exact applyWrites_of_all_false st ps σ outs hall

/-- Fresh-only call framing: absorbs `interpFresh fresh` into `interp st` when all parameters are
    immutable (`ps.all (· == false) = true`) and `consumed = []`. -/
theorem interp_applyCall_fresh_only (st : MemState)
    {ps : List Bool} {σ : List Slice} {outs : List Bytes}
    (hall : ps.all (· == false) = true) (fresh : List (Origin × Bytes)) :
    L.Entails (L.sepConj (interp (L := L) st) (interpFresh (L := L) fresh))
      (interp (L := L) (st.applyCall ps σ outs [] fresh)) := by
  unfold MemState.applyCall
  rw [applyWrites_of_all_false st ps σ outs hall]
  exact L.entails_of_eq (interp_applyFresh_eq st fresh).symm

/-- Single-origin consume-only call framing (`params = [true]`, `consumed = [0]`, `fresh = []`):
    splits off the consumed origin's `ptsTo` assertion and leaves `interp` of the post-call state. -/
theorem interp_applyCall_consume_only {st : MemState} {s : Slice} {o : Origin}
    (ho : st.origins[s.origin]? = some (some o)) (outs : List Bytes) :
    L.Entails (interp (L := L) st)
      (L.sepConj (L.ptsTo o.ext.base o.kind.dq (st.bytes s.origin))
        (interp (L := L) (st.applyCall [true] [s] outs [0] []))) := by
  unfold MemState.applyCall
  cases outs with
  | nil => exact interp_free ho
  | cons out _ =>
      simp only [MemState.applyWrites, MemState.applyConsumed, List.getElem?_cons_zero,
        MemState.applyFresh, MemState.writeSlice]
      rw [interp_free_writeOrigin_eq]
      exact interp_free ho

/-- Borrow a `.discarded` read-only slice without consuming `interp st`, using persistence of
    `ptsTo _ .discarded _`. -/
theorem interp_borrow_discarded {st : MemState} {addr : BitVec 64} {n : Nat}
    {s : Slice} {o : Origin} (ho : st.origins[s.origin]? = some (some o))
    (hk : o.kind = .immut .discarded) (hres : Resolves st.origins addr n s) (hws : st.WellSized) :
    L.Entails (interp (L := L) st)
      (L.sepConj (L.ptsTo addr .discarded (st.readSlice s)) (interp (L := L) st)) := by
  have hf := interp_focus_read (L := L) ho hres hws
  rw [hk] at hf; dsimp only [Kind.dq] at hf
  refine L.entails_trans hf (L.entails_trans (L.sepConj_mono_left _ (IsPersistent.dup (L := L) _)) ?_)
  rw [L.sepConj_assoc]
  exact L.sepConj_mono_right _ (L.sepImp_mp_symm _ _)

/-- Focus two possibly-aliased or overlapping slices on `.immut .discarded` origins simultaneously
    while keeping `interp st` intact. -/
theorem interp_focus_read_two_discarded {st : MemState}
    {addr₁ addr₂ : BitVec 64} {n₁ n₂ : Nat} {s₁ s₂ : Slice} {o₁ o₂ : Origin}
    (ho₁ : st.origins[s₁.origin]? = some (some o₁)) (hk₁ : o₁.kind = .immut .discarded)
    (hres₁ : Resolves st.origins addr₁ n₁ s₁)
    (ho₂ : st.origins[s₂.origin]? = some (some o₂)) (hk₂ : o₂.kind = .immut .discarded)
    (hres₂ : Resolves st.origins addr₂ n₂ s₂) (hws : st.WellSized) :
    L.Entails (interp (L := L) st)
      (L.sepConj (L.ptsTo addr₁ .discarded (st.readSlice s₁))
        (L.sepConj (L.ptsTo addr₂ .discarded (st.readSlice s₂)) (interp (L := L) st))) :=
  L.entails_trans (interp_borrow_discarded ho₁ hk₁ hres₁ hws)
    (L.sepConj_mono_right _ (interp_borrow_discarded ho₂ hk₂ hres₂ hws))

private theorem ptsTo_split_three_gen {base : BitVec 64} {dq : AtomSep.Dfrac} {bs : Bytes}
    {off len : Nat} (hbound : off + len ≤ bs.length) (hlen64 : bs.length ≤ 2 ^ 64) :
    L.ptsTo base dq bs =
      L.sepConj (L.ptsTo (base + BitVec.ofNat 64 off) dq ((bs.drop off).take len))
        (L.sepConj (L.ptsTo base dq (bs.take off))
          (L.ptsTo (base + BitVec.ofNat 64 (off + len)) dq (bs.drop (off + len)))) := by
  have hl0 : (bs.take off).length = off := by simp; omega
  have hl1 : ((bs.drop off).take len).length = len := by simp; omega
  have hl2 : (bs.drop (off + len)).length = bs.length - (off + len) := by simp
  have hdecomp : bs = bs.take off ++ ((bs.drop off).take len ++ bs.drop (off + len)) := by
    have h1 : (bs.drop off).take len ++ bs.drop (off + len) = bs.drop off := by
      rw [show bs.drop (off + len) = (bs.drop off).drop len by rw [List.drop_drop]]
      exact List.take_append_drop len (bs.drop off)
    rw [h1, List.take_append_drop]
  conv => lhs; rw [hdecomp]
  rw [L.ptsTo_append (by rw [hl0, List.length_append, hl1, hl2]; omega), hl0]
  rw [L.ptsTo_append (by rw [hl1, hl2]; omega), hl1, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact L.sepConj_left_comm _ _ _

private theorem ptsTo_splice_three_eq {base : BitVec 64} {bs newBs : Bytes} {off len : Nat}
    (hlen : newBs.length = len) (hbound : off + len ≤ bs.length) (hlen64 : bs.length ≤ 2 ^ 64) :
    L.ptsTo base .full (spliceBytes bs off len newBs) =
      L.sepConj (L.ptsTo (base + BitVec.ofNat 64 off) .full newBs)
        (L.sepConj (L.ptsTo base .full (bs.take off))
          (L.ptsTo (base + BitVec.ofNat 64 (off + len)) .full (bs.drop (off + len)))) := by
  have hl0 : (bs.take off).length = off := by simp; omega
  have hl2 : (bs.drop (off + len)).length = bs.length - (off + len) := by simp
  have hsp : spliceBytes bs off len newBs = bs.take off ++ (newBs ++ bs.drop (off + len)) := by
    simp [spliceBytes, List.append_assoc]
  rw [hsp, L.ptsTo_append (by rw [hl0, List.length_append, hlen, hl2]; omega), hl0]
  rw [L.ptsTo_append (by rw [hlen, hl2]; omega), hlen, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact L.sepConj_left_comm _ _ _

private theorem ptsTo_split_two_ordered_gen {base : BitVec 64} {dq : AtomSep.Dfrac} {bs : Bytes}
    {off1 len1 off2 len2 : Nat}
    (h12 : off1 + len1 ≤ off2) (hbound : off2 + len2 ≤ bs.length) (hlen64 : bs.length ≤ 2 ^ 64) :
    L.ptsTo base dq bs =
      L.sepConj (L.ptsTo (base + BitVec.ofNat 64 off1) dq ((bs.drop off1).take len1))
        (L.sepConj (L.ptsTo (base + BitVec.ofNat 64 off2) dq ((bs.drop off2).take len2))
          (L.sepConj (L.ptsTo base dq (bs.take off1))
            (L.sepConj (L.ptsTo (base + BitVec.ofNat 64 (off1 + len1)) dq
                ((bs.drop (off1 + len1)).take (off2 - (off1 + len1))))
              (L.ptsTo (base + BitVec.ofNat 64 (off2 + len2)) dq (bs.drop (off2 + len2)))))) := by
  let gap := off2 - (off1 + len1)
  have hlen12 : (bs.drop (off1 + len1)).length = bs.length - (off1 + len1) := by simp
  have hspl := ptsTo_split_three_gen (L := L) (base := base) (dq := dq) (bs := bs)
    (off := off1) (len := len1) (by omega) hlen64
  have hspl2 := ptsTo_split_three_gen (L := L)
    (base := base + BitVec.ofNat 64 (off1 + len1)) (dq := dq) (bs := bs.drop (off1 + len1))
    (off := gap) (len := len2) (by rw [hlen12]; omega) (by rw [hlen12]; omega)
  have haddr2 : base + BitVec.ofNat 64 (off1 + len1) + BitVec.ofNat 64 gap =
      base + BitVec.ofNat 64 off2 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  have haddr3 : base + BitVec.ofNat 64 (off1 + len1) + BitVec.ofNat 64 (gap + len2) =
      base + BitVec.ofNat 64 (off2 + len2) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  have hd1 : (bs.drop (off1 + len1)).drop gap = bs.drop off2 := by
    rw [List.drop_drop]; congr 1; omega
  have hd2 : (bs.drop (off1 + len1)).drop (gap + len2) = bs.drop (off2 + len2) := by
    rw [List.drop_drop]; congr 1; omega
  rw [haddr2, haddr3, hd1, hd2] at hspl2
  rw [hspl, hspl2, L.sepConj_left_comm (L.ptsTo base dq (bs.take off1))]

private theorem entails_split_two_read_wand {P A B R : Prop_}
    (heq : P = L.sepConj A (L.sepConj B R)) :
    L.Entails P (L.sepConj A (L.sepConj B (L.sepImp A (L.sepImp B P)))) := by
  rw [heq]
  refine L.sepConj_mono_right A (L.sepConj_mono_right B (L.sepImp_intro (L.sepImp_intro ?_)))
  rw [L.sepConj_assoc, L.sepConj_comm A B, ← L.sepConj_assoc, L.sepConj_comm R B,
      L.sepConj_assoc, L.sepConj_comm R A, L.sepConj_left_comm B A R]
  exact L.entails_refl _

/-- Focus two readable slices on distinct origins (arbitrary `Kind`s) simultaneously, with a
    restoration wand back to `interp st`. -/
theorem interp_focus_read_two_distinct {st : MemState}
    {addr₁ addr₂ : BitVec 64} {n₁ n₂ : Nat} {s₁ s₂ : Slice} {o₁ o₂ : Origin}
    (ho₁ : st.origins[s₁.origin]? = some (some o₁)) (hres₁ : Resolves st.origins addr₁ n₁ s₁)
    (ho₂ : st.origins[s₂.origin]? = some (some o₂)) (hres₂ : Resolves st.origins addr₂ n₂ s₂)
    (hws : st.WellSized) (hne : s₁.origin ≠ s₂.origin) :
    L.Entails (interp (L := L) st)
      (L.sepConj (L.ptsTo addr₁ o₁.kind.dq (st.readSlice s₁))
        (L.sepConj (L.ptsTo addr₂ o₂.kind.dq (st.readSlice s₂))
          (L.sepImp (L.ptsTo addr₁ o₁.kind.dq (st.readSlice s₁))
            (L.sepImp (L.ptsTo addr₂ o₂.kind.dq (st.readSlice s₂)) (interp (L := L) st))))) := by
  rcases hres₁ with ⟨_, o₁', ho₁', hnw₁, hle₁, rfl⟩; rw [ho₁] at ho₁'; cases ho₁'
  rcases hres₂ with ⟨_, o₂', ho₂', hnw₂, hle₂, rfl⟩; rw [ho₂] at ho₂'; cases ho₂'
  have hlen₁ := hws s₁.origin o₁ ho₁; have hlen₂ := hws s₂.origin o₂ ho₂
  have h64₁ : (st.bytes s₁.origin).length ≤ 2 ^ 64 := by unfold Extent.NoWrap at hnw₁; omega
  have h64₂ : (st.bytes s₂.origin).length ≤ 2 ^ 64 := by unfold Extent.NoWrap at hnw₂; omega
  have ho₂_free : (st.free s₁.origin).origins[s₂.origin]? = some (some o₂) := by
    simp [MemState.free, List.getElem?_set_ne hne, ho₂]
  refine entails_split_two_read_wand (R := L.sepConj
      (L.sepConj (L.ptsTo o₁.ext.base o₁.kind.dq ((st.bytes s₁.origin).take s₁.off))
        (L.ptsTo (o₁.ext.base + BitVec.ofNat 64 (s₁.off + s₁.len)) o₁.kind.dq
          ((st.bytes s₁.origin).drop (s₁.off + s₁.len))))
      (L.sepConj
        (L.sepConj (L.ptsTo o₂.ext.base o₂.kind.dq ((st.bytes s₂.origin).take s₂.off))
          (L.ptsTo (o₂.ext.base + BitVec.ofNat 64 (s₂.off + s₂.len)) o₂.kind.dq
            ((st.bytes s₂.origin).drop (s₂.off + s₂.len))))
        (interp (L := L) ((st.free s₁.origin).free s₂.origin)))) ?_
  rw [interp_free_eq (L := L) ho₁, interp_free_eq (L := L) ho₂_free]
  simp only [MemState.free, MemState.readSlice]
  rw [ptsTo_split_three_gen (L := L) (off := s₁.off) (len := s₁.len) (by omega) h64₁,
      ptsTo_split_three_gen (L := L) (off := s₂.off) (len := s₂.len) (by omega) h64₂,
      L.sepConj_assoc,
      L.sepConj_assoc (L.ptsTo (o₂.ext.base + BitVec.ofNat 64 s₂.off) o₂.kind.dq _),
      L.sepConj_left_comm _ (L.ptsTo (o₂.ext.base + BitVec.ofNat 64 s₂.off) o₂.kind.dq _)]

private theorem interp_focus_read_two_same_ordered {st : MemState} {s₁ s₂ : Slice} {o : Origin}
    (ho : st.origins[s₁.origin]? = some (some o)) (heq : s₁.origin = s₂.origin)
    (hnw : o.ext.NoWrap) (h12 : s₁.off + s₁.len ≤ s₂.off) (hle2 : s₂.off + s₂.len ≤ o.ext.len)
    (hws : st.WellSized) :
    L.Entails (interp (L := L) st)
      (L.sepConj (L.ptsTo (o.ext.base + BitVec.ofNat 64 s₁.off) o.kind.dq (st.readSlice s₁))
        (L.sepConj (L.ptsTo (o.ext.base + BitVec.ofNat 64 s₂.off) o.kind.dq (st.readSlice s₂))
          (L.sepImp (L.ptsTo (o.ext.base + BitVec.ofNat 64 s₁.off) o.kind.dq (st.readSlice s₁))
            (L.sepImp (L.ptsTo (o.ext.base + BitVec.ofNat 64 s₂.off) o.kind.dq (st.readSlice s₂))
              (interp (L := L) st))))) := by
  have hlen := hws s₁.origin o ho
  have h64 : (st.bytes s₁.origin).length ≤ 2 ^ 64 := by unfold Extent.NoWrap at hnw; omega
  have heq_interp : interp (L := L) st =
      L.sepConj (L.ptsTo (o.ext.base + BitVec.ofNat 64 s₁.off) o.kind.dq (st.readSlice s₁))
        (L.sepConj (L.ptsTo (o.ext.base + BitVec.ofNat 64 s₂.off) o.kind.dq (st.readSlice s₂))
          (L.sepConj
            (L.sepConj (L.ptsTo o.ext.base o.kind.dq ((st.bytes s₁.origin).take s₁.off))
              (L.sepConj
                (L.ptsTo (o.ext.base + BitVec.ofNat 64 (s₁.off + s₁.len)) o.kind.dq
                  (((st.bytes s₁.origin).drop (s₁.off + s₁.len)).take (s₂.off - (s₁.off + s₁.len))))
                (L.ptsTo (o.ext.base + BitVec.ofNat 64 (s₂.off + s₂.len)) o.kind.dq
                  ((st.bytes s₁.origin).drop (s₂.off + s₂.len)))))
            (interp (L := L) (st.free s₁.origin)))) := by
    rw [interp_free_eq (L := L) ho,
        ptsTo_split_two_ordered_gen (L := L) (dq := o.kind.dq) (len2 := s₂.len) h12 (by omega) h64]
    simp only [MemState.readSlice, ← heq]
    rw [L.sepConj_assoc, L.sepConj_assoc]
  exact entails_split_two_read_wand heq_interp

/-- Focus two disjoint readable slices (distinct origins or non-overlapping byte ranges on the
    same origin, arbitrary `Kind`s) simultaneously, with a restoration wand back to `interp st`. -/
theorem interp_focus_read_two_disjoint {st : MemState}
    {addr₁ addr₂ : BitVec 64} {n₁ n₂ : Nat} {s₁ s₂ : Slice} {o₁ o₂ : Origin}
    (ho₁ : st.origins[s₁.origin]? = some (some o₁)) (hres₁ : Resolves st.origins addr₁ n₁ s₁)
    (ho₂ : st.origins[s₂.origin]? = some (some o₂)) (hres₂ : Resolves st.origins addr₂ n₂ s₂)
    (hws : st.WellSized) (hdisj : s₁.disjoint s₂) :
    L.Entails (interp (L := L) st)
      (L.sepConj (L.ptsTo addr₁ o₁.kind.dq (st.readSlice s₁))
        (L.sepConj (L.ptsTo addr₂ o₂.kind.dq (st.readSlice s₂))
          (L.sepImp (L.ptsTo addr₁ o₁.kind.dq (st.readSlice s₁))
            (L.sepImp (L.ptsTo addr₂ o₂.kind.dq (st.readSlice s₂)) (interp (L := L) st))))) := by
  by_cases hne : s₁.origin = s₂.origin
  · have hord : s₁.off + s₁.len ≤ s₂.off ∨ s₂.off + s₂.len ≤ s₁.off :=
      hdisj.elim (fun h => False.elim (h hne)) id
    rcases hres₁ with ⟨_, o₁', ho₁', hnw₁, hle₁, rfl⟩; rw [ho₁] at ho₁'; cases ho₁'
    rcases hres₂ with ⟨_, o₂', ho₂', _, hle₂, rfl⟩; rw [ho₂] at ho₂'; cases ho₂'
    have ho_eq : o₁ = o₂ := by rw [← hne, ho₁] at ho₂; cases ho₂; rfl
    subst ho_eq
    rcases hord with h12 | h21
    · exact interp_focus_read_two_same_ordered ho₁ hne hnw₁ h12 hle₂ hws
    · have h := interp_focus_read_two_same_ordered (L := L) (s₁ := s₂) (s₂ := s₁)
        (by rw [← hne]; exact ho₁) hne.symm hnw₁ h21 hle₁ hws
      refine L.entails_trans h ?_
      rw [L.sepConj_left_comm]
      refine L.sepConj_mono_right _ (L.sepConj_mono_right _ (L.sepImp_intro (L.sepImp_intro ?_)))
      have hmp := L.sepImp_elim (L.sepImp_elim (L.entails_refl
        (L.sepImp (L.ptsTo (o₁.ext.base + BitVec.ofNat 64 s₂.off) o₁.kind.dq (st.readSlice s₂))
          (L.sepImp (L.ptsTo (o₁.ext.base + BitVec.ofNat 64 s₁.off) o₁.kind.dq (st.readSlice s₁))
            (interp (L := L) st)))))
      refine L.entails_trans ?_ hmp
      exact L.entails_of_eq (by rw [L.sepConj_assoc, L.sepConj_comm (L.ptsTo _ _ (st.readSlice s₁)), ← L.sepConj_assoc])
  · exact interp_focus_read_two_distinct ho₁ hres₁ ho₂ hres₂ hws hne

/-- Symmetric framing theorem for a read-only + mutable call summary (`params = [false, true]`,
    `consumed = []`, `fresh = []`). -/
theorem interp_call_write_frame_ro_mut {st : MemState}
    {addrRo addrMut : BitVec 64} {nRo nMut : Nat} {sRo sMut : Slice} {oRo : Origin}
    (hoRo : st.origins[sRo.origin]? = some (some oRo)) (hresRo : Resolves st.origins addrRo nRo sRo)
    (hwMut : Writable st.origins sMut) (hresMut : Resolves st.origins addrMut nMut sMut)
    (hws : st.WellSized) (hdisj : sRo.disjoint sMut) :
    L.Entails (interp (L := L) st)
      (L.sepConj (L.ptsTo addrRo oRo.kind.dq (st.readSlice sRo))
        (L.sepConj (L.ptsTo addrMut .full (st.readSlice sMut))
          (L.sepForallT fun newBs : Bytes =>
            L.sepImp (L.pure (newBs.length = nMut))
              (L.sepImp (L.ptsTo addrRo oRo.kind.dq (st.readSlice sRo))
                (L.sepImp (L.ptsTo addrMut .full newBs)
                  (interp (L := L) (st.applyCall [false, true] [sRo, sMut] [[], newBs] [] []))))))) := by
  have h := interp_call_write_frame (L := L) hwMut hresMut hoRo hresRo hws (Slice.disjoint_symm hdisj)
  refine L.entails_trans h ?_
  rw [L.sepConj_left_comm]
  refine L.sepConj_mono_right _ (L.sepConj_mono_right _
    (L.sepForallT_intro fun newBs => L.entails_trans (L.sepForallT_elim _ newBs)
      (L.sepImp_intro (L.sepImp_intro (L.sepImp_intro ?_)))))
  have h1 := L.sepImp_elim (L.sepImp_elim (L.sepImp_elim (L.entails_refl
    (L.sepImp (L.pure (newBs.length = nMut))
      (L.sepImp (L.ptsTo addrMut .full newBs)
        (L.sepImp (L.ptsTo addrRo oRo.kind.dq (st.readSlice sRo))
          (interp (L := L) (st.applyCall [true, false] [sMut, sRo] [newBs, []] [] []))))))))
  refine L.entails_trans ?_ h1
  exact L.entails_of_eq (by
    rw [L.sepConj_assoc, L.sepConj_assoc,
        L.sepConj_comm (L.ptsTo addrRo oRo.kind.dq (st.readSlice sRo)) (L.ptsTo addrMut .full newBs),
        ← L.sepConj_assoc, ← L.sepConj_assoc])

/-- Convenience specialization of `interp_call_write_frame_ro_mut` from `InstOk st S [sRo, sMut]`. -/
theorem interp_call_write_frame_ro_mut_of_instOk {DivW : Type} {st : MemState}
    {S : CallSummary DivW} {addrRo addrMut : BitVec 64} {nRo nMut : Nat}
    {sRo sMut : Slice} {oRo : Origin}
    (hparams : S.params = [false, true]) (hinst : InstOk st S [sRo, sMut])
    (hoRo : st.origins[sRo.origin]? = some (some oRo)) (hresRo : Resolves st.origins addrRo nRo sRo)
    (hresMut : Resolves st.origins addrMut nMut sMut) (hws : st.WellSized) :
    L.Entails (interp (L := L) st)
      (L.sepConj (L.ptsTo addrRo oRo.kind.dq (st.readSlice sRo))
        (L.sepConj (L.ptsTo addrMut .full (st.readSlice sMut))
          (L.sepForallT fun newBs : Bytes =>
            L.sepImp (L.pure (newBs.length = nMut))
              (L.sepImp (L.ptsTo addrRo oRo.kind.dq (st.readSlice sRo))
                (L.sepImp (L.ptsTo addrMut .full newBs)
                  (interp (L := L) (st.applyCall S.params [sRo, sMut] [[], newBs] [] []))))))) := by
  rw [hparams]
  exact interp_call_write_frame_ro_mut hoRo hresRo
    (hinst.2.1 1 sMut rfl (by simp [hparams])) hresMut hws
    (hinst.2.2.1 0 1 sRo sMut (by omega) rfl rfl (Or.inr (by simp [hparams])))

/-- Framing theorem for a 3-argument call with one read-only and two mutable slices on pairwise
    distinct origins (`params = [false, true, true]`, `consumed = []`, `fresh = []`). -/
theorem interp_call_write_frame_two_mut {st : MemState}
    {addrRo addr1 addr2 : BitVec 64} {nRo n1 n2 : Nat} {sRo s1 s2 : Slice} {oRo : Origin}
    (hoRo : st.origins[sRo.origin]? = some (some oRo)) (hresRo : Resolves st.origins addrRo nRo sRo)
    (hw1 : Writable st.origins s1) (hres1 : Resolves st.origins addr1 n1 s1)
    (hw2 : Writable st.origins s2) (hres2 : Resolves st.origins addr2 n2 s2)
    (hws : st.WellSized) (hne01 : sRo.origin ≠ s1.origin) (hne02 : sRo.origin ≠ s2.origin)
    (hne12 : s1.origin ≠ s2.origin) :
    L.Entails (interp (L := L) st)
      (L.sepConj (L.ptsTo addrRo oRo.kind.dq (st.readSlice sRo))
        (L.sepConj (L.ptsTo addr1 .full (st.readSlice s1))
          (L.sepConj (L.ptsTo addr2 .full (st.readSlice s2))
            (L.sepForallT fun newBs1 : Bytes =>
              L.sepForallT fun newBs2 : Bytes =>
                L.sepImp (L.pure (newBs1.length = n1 ∧ newBs2.length = n2))
                  (L.sepImp (L.ptsTo addrRo oRo.kind.dq (st.readSlice sRo))
                    (L.sepImp (L.ptsTo addr1 .full newBs1)
                      (L.sepImp (L.ptsTo addr2 .full newBs2)
                        (interp (L := L) (st.applyCall [false, true, true] [sRo, s1, s2]
                          [[], newBs1, newBs2] [] []))))))))) := by
  rcases hresRo with ⟨_, oRo', hoRo', hnwRo, hleRo, rfl⟩; rw [hoRo] at hoRo'; cases hoRo'
  rcases hw1 with ⟨o1, ho1, hmut1, hnw1, hle1⟩
  rcases hres1 with ⟨hs1len, o1', ho1', _, _, rfl⟩; rw [ho1] at ho1'; cases ho1'
  rcases hw2 with ⟨o2, ho2, hmut2, hnw2, hle2⟩
  rcases hres2 with ⟨hs2len, o2', ho2', _, _, rfl⟩; rw [ho2] at ho2'; cases ho2'
  have hlenRo := hws sRo.origin oRo hoRo
  have hlen1 := hws s1.origin o1 ho1
  have hlen2 := hws s2.origin o2 ho2
  have h64Ro : (st.bytes sRo.origin).length ≤ 2 ^ 64 := by unfold Extent.NoWrap at hnwRo; omega
  have h64_1 : (st.bytes s1.origin).length ≤ 2 ^ 64 := by unfold Extent.NoWrap at hnw1; omega
  have h64_2 : (st.bytes s2.origin).length ≤ 2 ^ 64 := by unfold Extent.NoWrap at hnw2; omega
  have ho1_f : (st.free sRo.origin).origins[s1.origin]? = some (some o1) := by
    simp [MemState.free, List.getElem?_set_ne hne01, ho1]
  have ho2_f : ((st.free sRo.origin).free s1.origin).origins[s2.origin]? = some (some o2) := by
    simp [MemState.free, List.getElem?_set_ne hne12, List.getElem?_set_ne hne02, ho2]
  let remRo := L.sepConj (L.ptsTo oRo.ext.base oRo.kind.dq ((st.bytes sRo.origin).take sRo.off))
    (L.ptsTo (oRo.ext.base + BitVec.ofNat 64 (sRo.off + sRo.len)) oRo.kind.dq
      ((st.bytes sRo.origin).drop (sRo.off + sRo.len)))
  let rem1 := L.sepConj (L.ptsTo o1.ext.base .full ((st.bytes s1.origin).take s1.off))
    (L.ptsTo (o1.ext.base + BitVec.ofNat 64 (s1.off + s1.len)) .full
      ((st.bytes s1.origin).drop (s1.off + s1.len)))
  let rem2 := L.sepConj (L.ptsTo o2.ext.base .full ((st.bytes s2.origin).take s2.off))
    (L.ptsTo (o2.ext.base + BitVec.ofNat 64 (s2.off + s2.len)) .full
      ((st.bytes s2.origin).drop (s2.off + s2.len)))
  let frame := L.sepConj remRo (L.sepConj rem1
    (L.sepConj rem2 (interp (L := L) (((st.free sRo.origin).free s1.origin).free s2.origin))))
  have hreord : ∀ A B C,
      L.sepConj (L.sepConj A remRo) (L.sepConj (L.sepConj B rem1)
        (L.sepConj (L.sepConj C rem2)
          (interp (L := L) (((st.free sRo.origin).free s1.origin).free s2.origin)))) =
      L.sepConj A (L.sepConj B (L.sepConj C frame)) := fun A B C => by
    dsimp only [frame]
    rw [L.sepConj_assoc A remRo, L.sepConj_assoc B rem1, L.sepConj_assoc C rem2,
        L.sepConj_left_comm remRo B, L.sepConj_left_comm rem1 C, L.sepConj_left_comm remRo C]
  have hpre : interp (L := L) st =
      L.sepConj (L.ptsTo (oRo.ext.base + BitVec.ofNat 64 sRo.off) oRo.kind.dq (st.readSlice sRo))
        (L.sepConj (L.ptsTo (o1.ext.base + BitVec.ofNat 64 s1.off) .full (st.readSlice s1))
          (L.sepConj (L.ptsTo (o2.ext.base + BitVec.ofNat 64 s2.off) .full (st.readSlice s2)) frame)) := by
    rw [interp_free_eq (L := L) hoRo, interp_free_eq (L := L) ho1_f, interp_free_eq (L := L) ho2_f]
    simp only [MemState.free, hmut1, hmut2, Kind.dq, MemState.readSlice]
    rw [ptsTo_split_three_gen (L := L) (off := sRo.off) (len := sRo.len) (by omega) h64Ro,
        ptsTo_split_three_gen (L := L) (off := s1.off) (len := s1.len) (by omega) h64_1,
        ptsTo_split_three_gen (L := L) (off := s2.off) (len := s2.len) (by omega) h64_2]
    exact hreord _ _ _
  rw [hpre]
  refine L.sepConj_mono_right _ (L.sepConj_mono_right _ (L.sepConj_mono_right _
    (L.sepForallT_intro fun newBs1 => L.sepForallT_intro fun newBs2 =>
      L.sepImp_intro ?_)))
  rw [L.sepConj_comm]
  refine L.pure_sepConj_elim_left fun ⟨hl1, hl2⟩ =>
    L.sepImp_intro (L.sepImp_intro (L.sepImp_intro ?_))
  let st' := st.applyCall [false, true, true] [sRo, s1, s2] [[], newBs1, newBs2] [] []
  have hrest_eq : interp (L := L) (((st'.free sRo.origin).free s1.origin).free s2.origin) =
      interp (L := L) (((st.free sRo.origin).free s1.origin).free s2.origin) := by
    simp only [st', MemState.applyCall, MemState.applyWrites, MemState.applyConsumed,
      MemState.applyFresh, interp, MemState.free, MemState.writeSlice, MemState.writeOrigin]
    refine interpFrom_congr_live 0 _ fun k o hk => ?_
    have hlt : k < st.origins.length := by have := lt_of_getElem?_eq_some hk; simp at this; exact this
    have hne_k2 : k ≠ s2.origin := fun heq => by
      subst heq; rw [List.getElem?_set_self (by simp; omega)] at hk; cases hk
    have hne_k1 : k ≠ s1.origin := fun heq => by
      subst heq; rw [List.getElem?_set_ne (Ne.symm hne_k2), List.getElem?_set_self (by simp; omega)] at hk
      cases hk
    simp [hne_k1, hne_k2]
  have hpost : interp (L := L) st' =
      L.sepConj (L.ptsTo (oRo.ext.base + BitVec.ofNat 64 sRo.off) oRo.kind.dq (st.readSlice sRo))
        (L.sepConj (L.ptsTo (o1.ext.base + BitVec.ofNat 64 s1.off) .full newBs1)
          (L.sepConj (L.ptsTo (o2.ext.base + BitVec.ofNat 64 s2.off) .full newBs2) frame)) := by
    rw [interp_free_eq (L := L) (st := st') hoRo,
        interp_free_eq (L := L) (st := st'.free sRo.origin) ho1_f,
        interp_free_eq (L := L) (st := (st'.free sRo.origin).free s1.origin) ho2_f, hrest_eq]
    have hbytesRo : st'.bytes sRo.origin = st.bytes sRo.origin := by
      simp [st', MemState.applyCall, MemState.applyWrites, MemState.applyConsumed,
        MemState.applyFresh, MemState.writeSlice, MemState.writeOrigin, hne01, hne02]
    have hbytes1 : st'.bytes s1.origin = spliceBytes (st.bytes s1.origin) s1.off s1.len newBs1 := by
      simp [st', MemState.applyCall, MemState.applyWrites, MemState.applyConsumed,
        MemState.applyFresh, MemState.writeSlice, MemState.writeOrigin, hne12]
    have hbytes2 : st'.bytes s2.origin = spliceBytes (st.bytes s2.origin) s2.off s2.len newBs2 := by
      simp [st', MemState.applyCall, MemState.applyWrites, MemState.applyConsumed,
        MemState.applyFresh, MemState.writeSlice, MemState.writeOrigin, hne12.symm]
    simp only [MemState.free, hmut1, hmut2, Kind.dq, hbytesRo, hbytes1, hbytes2]
    rw [ptsTo_split_three_gen (L := L) (off := sRo.off) (len := sRo.len) (by omega) h64Ro,
        ptsTo_splice_three_eq (L := L) (by omega) (by omega) h64_1,
        ptsTo_splice_three_eq (L := L) (by omega) (by omega) h64_2]
    exact hreord _ _ _
  rw [hpost]
  exact L.entails_of_eq (by
    rw [L.sepConj_assoc, L.sepConj_assoc, L.sepConj_comm frame,
        L.sepConj_assoc, L.sepConj_assoc])

end InterpCallSite

/-! ## 5. `applyCall` `rfl`-Framing & Slice-Readback Helpers -/

theorem spliceBytes_full (bs newBs : Bytes) : spliceBytes bs 0 bs.length newBs = newBs := by
  simp [spliceBytes]

theorem MemState.eta (st : MemState) : MemState.mk st.origins st.bytes = st := rfl

theorem readOrigin_applyWrites_immut (st : MemState) (oid : OriginId) :
    ∀ (ps : List Bool) (σ : List Slice) (outs : List Bytes),
      (∀ (k : Nat) (s : Slice), σ[k]? = some s → s.origin = oid → ps[k]? = some false) →
      (st.applyWrites ps σ outs).readOrigin oid = st.readOrigin oid
  | [], _, _, _ => rfl
  | true :: _, [], _, _ => rfl
  | false :: _, [], _, _ => rfl
  | true :: _, _ :: _, [], _ => rfl
  | false :: _, _ :: _, [], _ => rfl
  | true :: ps, s :: σ, out :: outs, h => by
      simp only [MemState.applyWrites]
      have hne : s.origin ≠ oid := fun heq => by have h0 := h 0 s rfl heq; simp at h0
      rw [readOrigin_applyWrites_immut (st.writeSlice s out) oid ps σ outs
        (fun k t hσ ht => h (k + 1) t hσ ht)]
      exact readOrigin_writeOrigin_ne st _ hne.symm
  | false :: ps, _ :: σ, _ :: outs, h =>
      readOrigin_applyWrites_immut st oid ps σ outs (fun k t hσ ht => h (k + 1) t hσ ht)

theorem readOrigin_applyCall_immut (st : MemState) {oid : OriginId}
    (ps : List Bool) (σ : List Slice) (outs : List Bytes)
    (consumed : List Nat) (fresh : List (Origin × Bytes)) (hlt : oid < st.origins.length)
    (himmut : ∀ (k : Nat) (s : Slice), σ[k]? = some s → s.origin = oid → ps[k]? = some false) :
    (st.applyCall ps σ outs consumed fresh).readOrigin oid = st.readOrigin oid := by
  unfold MemState.applyCall
  rw [readOrigin_applyFresh_lt _ fresh (by rw [applyConsumed_origins_length, applyWrites_origins]; exact hlt),
      readOrigin_applyConsumed_eq]
  exact readOrigin_applyWrites_immut st oid ps σ outs himmut

theorem readSlice_applyCall_immut (st : MemState) {s : Slice}
    (ps : List Bool) (σ : List Slice) (outs : List Bytes)
    (consumed : List Nat) (fresh : List (Origin × Bytes)) (hlt : s.origin < st.origins.length)
    (himmut : ∀ (k : Nat) (t : Slice), σ[k]? = some t → t.origin = s.origin → ps[k]? = some false) :
    (st.applyCall ps σ outs consumed fresh).readSlice s = st.readSlice s := by
  simp only [MemState.readSlice]
  have h := readOrigin_applyCall_immut st ps σ outs consumed fresh hlt himmut
  simp only [MemState.readOrigin] at h
  rw [h]

theorem readOrigin_writeSlice_full (st : MemState) {oid : OriginId} {len : Nat}
    (newBs : Bytes) (hlen : (st.bytes oid).length = len) :
    (st.writeSlice (Slice.fullOrigin oid len) newBs).readOrigin oid = newBs := by
  simp only [MemState.writeSlice, ← hlen, spliceBytes_full]
  exact readOrigin_writeOrigin_eq st oid newBs

theorem readOrigin_applyWrites_mut_full_1 (st : MemState) {oid : OriginId} {len : Nat}
    (newBs : Bytes) (hlen : (st.bytes oid).length = len) :
    (st.applyWrites [true] [Slice.fullOrigin oid len] [newBs]).readOrigin oid = newBs :=
  readOrigin_writeSlice_full st newBs hlen

theorem readOrigin_applyCall_mut_full_1 (st : MemState) {oid : OriginId} {len : Nat}
    (newBs : Bytes) (consumed : List Nat) (fresh : List (Origin × Bytes))
    (hlt : oid < st.origins.length) (hlen : (st.bytes oid).length = len) :
    (st.applyCall [true] [Slice.fullOrigin oid len] [newBs] consumed fresh).readOrigin oid = newBs := by
  unfold MemState.applyCall
  rw [readOrigin_applyFresh_lt _ fresh (by rw [applyConsumed_origins_length, applyWrites_origins]; exact hlt),
      readOrigin_applyConsumed_eq]
  exact readOrigin_applyWrites_mut_full_1 st newBs hlen

theorem readOrigin_applyCall_mut_full_ro_mut (st : MemState) (sRo : Slice)
    {oid : OriginId} {len : Nat} (outRo newBs : Bytes)
    (consumed : List Nat) (fresh : List (Origin × Bytes))
    (hlt : oid < st.origins.length) (hlen : (st.bytes oid).length = len) :
    (st.applyCall [false, true] [sRo, Slice.fullOrigin oid len] [outRo, newBs]
      consumed fresh).readOrigin oid = newBs := by
  unfold MemState.applyCall
  rw [readOrigin_applyFresh_lt _ fresh (by rw [applyConsumed_origins_length, applyWrites_origins]; exact hlt),
      readOrigin_applyConsumed_eq]
  exact readOrigin_writeSlice_full st newBs hlen

theorem readOrigin_applyCall_mut_full_mut_ro (st : MemState) (sRo : Slice)
    {oid : OriginId} {len : Nat} (newBs outRo : Bytes)
    (consumed : List Nat) (fresh : List (Origin × Bytes))
    (hlt : oid < st.origins.length) (hlen : (st.bytes oid).length = len) :
    (st.applyCall [true, false] [Slice.fullOrigin oid len, sRo] [newBs, outRo]
      consumed fresh).readOrigin oid = newBs := by
  unfold MemState.applyCall
  rw [readOrigin_applyFresh_lt _ fresh (by rw [applyConsumed_origins_length, applyWrites_origins]; exact hlt),
      readOrigin_applyConsumed_eq]
  exact readOrigin_writeSlice_full st newBs hlen

theorem readOrigin_applyCall_mut_full_ro_mut_mut_1 (st : MemState) (sRo : Slice)
    {oid1 oid2 : OriginId} {len1 len2 : Nat} (outRo newBs1 newBs2 : Bytes)
    (consumed : List Nat) (fresh : List (Origin × Bytes))
    (hlt : oid1 < st.origins.length) (hlen1 : (st.bytes oid1).length = len1) (hne : oid1 ≠ oid2) :
    (st.applyCall [false, true, true]
      [sRo, Slice.fullOrigin oid1 len1, Slice.fullOrigin oid2 len2]
      [outRo, newBs1, newBs2] consumed fresh).readOrigin oid1 = newBs1 := by
  unfold MemState.applyCall
  rw [readOrigin_applyFresh_lt _ fresh (by rw [applyConsumed_origins_length, applyWrites_origins]; exact hlt),
      readOrigin_applyConsumed_eq]
  simp only [MemState.applyWrites, MemState.writeSlice]
  rw [readOrigin_writeOrigin_ne _ _ hne]
  exact readOrigin_writeSlice_full st newBs1 hlen1

theorem readOrigin_applyCall_mut_full_ro_mut_mut_2 (st : MemState) (sRo : Slice)
    {oid1 oid2 : OriginId} {len1 len2 : Nat} (outRo newBs1 newBs2 : Bytes)
    (consumed : List Nat) (fresh : List (Origin × Bytes))
    (hlt : oid2 < st.origins.length) (hlen2 : (st.bytes oid2).length = len2) (hne : oid1 ≠ oid2) :
    (st.applyCall [false, true, true]
      [sRo, Slice.fullOrigin oid1 len1, Slice.fullOrigin oid2 len2]
      [outRo, newBs1, newBs2] consumed fresh).readOrigin oid2 = newBs2 := by
  unfold MemState.applyCall
  rw [readOrigin_applyFresh_lt _ fresh (by rw [applyConsumed_origins_length, applyWrites_origins]; exact hlt),
      readOrigin_applyConsumed_eq]
  simp only [MemState.applyWrites]
  have hlen2' : ((st.writeSlice (Slice.fullOrigin oid1 len1) newBs1).bytes oid2).length = len2 := by
    have h := readOrigin_writeOrigin_ne st (oid₁ := oid1) (oid₂ := oid2)
      (spliceBytes (st.bytes oid1) 0 len1 newBs1) hne.symm
    simp only [MemState.readOrigin] at h
    simpa [MemState.writeSlice, h] using hlen2
  exact readOrigin_writeSlice_full (st.writeSlice (Slice.fullOrigin oid1 len1) newBs1) newBs2 hlen2'

end ProofLib.V4.Shallow
