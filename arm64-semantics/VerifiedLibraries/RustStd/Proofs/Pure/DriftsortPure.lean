/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Pure.DriftPure
/-!
# Pure Driftsort & Quicksort Theory (`VerifiedLibraries.RustStd.Proofs.Pure.DriftsortPure`)

- **Role**: Untrusted pure proof module (`Proofs/Pure`, importing only `Pure.DriftPure`)
  supporting Rust `core::slice::sort` (`driftsort_main`, `drift::sort`, `quicksort`,
  `small_sort`) verification.
- **Contents**:
  1. `sqrtApprox`, `SortedByKey`, `StableSortedByKey`, `StrictlyDescendingByKey`, and
     `StableEquivByKey`, together with structural, uniqueness, reversal, and stable-partition
     theorems (`of_partition_lt`, `of_partition_le`).
  2. Stable merge (`stableMerge`) with `map`, forward-drop (`stableMerge_drop_step`), and
     backward-take (`stableMerge_append_last`, `stableMerge_take_step`) lemmas.
  3. Right-to-left stable insertion (`insertSorted`) and split characterizations
     (`insertSorted_eq_take_drop`, `stableSortedByKey_insert_split`, `foldl_insertSorted_stable`).
  4. Exact branchless 4-element stable sorting networks (`sort4Net` for value-level CSEL and
     `sort4NetIdx` for 2-bit index CSEL).
  5. Bidirectional branchless merge (`taggedMerge` / `fwdMerge` / `bwdMerge` /
     `bidirectional_merge_even` / `bidirectional_merge_odd`, plus `mergeTagged` cursor-stepping
     and odd pointer-meeting lemmas).
  6. Partition filter helpers (`sortFilterLt/Ge/Le/Gt`) and double-ended scratch-buffer partition
     invariant (`SortPartBuf`).
  7. Driftsort run-word encoding (`driftRunWord`), run-stack invariants (`runsTotal`,
     `DriftRunsMatch`, `DriftPowersInv`, `DriftRunsArrayMatch`, and `DriftStackRun` /
     `DriftRunStackInv`), list-splicing helpers, and `driftsort_main` / `powersort` / `clz` /
     `sqrtApprox` / `median3_rec` arithmetic bounds.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.Pure.Driftsort

open VerifiedLibraries.RustStd.Pure

/-! ## 1. `sqrtApprox`, `SortedByKey`, `StableSortedByKey`, & Partition Theory -/

/-- Predicate: `xs` is non-decreasing with respect to integer key `key`. -/
@[expose] def SortedByKey {α : Type} (key : α → Nat) : List α → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => key a ≤ key b ∧ SortedByKey key (b :: rest)

/-- Specification of stable sort by `Nat` key (`driftsort_main`): output is a permutation of `xs`,
    sorted by `key`, and preserves relative order of equal-key elements. -/
@[expose] def StableSortedByKey {α : Type} (key : α → Nat) (xs ys : List α) : Prop :=
  ys.Perm xs ∧ SortedByKey key ys ∧
    ∀ k : Nat, ys.filter (fun x => key x == k) = xs.filter (fun x => key x == k)

section SortedLemmas

variable {α : Type} {key : α → Nat}

@[simp] theorem SortedByKey.nil : SortedByKey key ([] : List α) := trivial

@[simp] theorem SortedByKey.singleton (a : α) : SortedByKey key [a] := trivial

theorem SortedByKey.cons_iff {a : α} {xs : List α} :
    SortedByKey key (a :: xs) ↔ (∀ b ∈ xs, key a ≤ key b) ∧ SortedByKey key xs := by
  induction xs generalizing a with
  | nil => simp [SortedByKey]
  | cons b rest ih =>
    constructor
    · rintro ⟨hab, hrest⟩
      have ⟨hb_all, _⟩ := (ih (a := b)).mp hrest
      refine ⟨fun c hc => ?_, hrest⟩
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact hab
      · exact Nat.le_trans hab (hb_all c hc')
    · rintro ⟨hall, hrest⟩
      exact ⟨hall b (List.mem_cons_self ..), hrest⟩

theorem SortedByKey.tail {a : α} {xs : List α} (h : SortedByKey key (a :: xs)) :
    SortedByKey key xs :=
  (SortedByKey.cons_iff.mp h).2

theorem SortedByKey.iff_pairwise {xs : List α} :
    SortedByKey key xs ↔ xs.Pairwise (fun a b => key a ≤ key b) := by
  induction xs with
  | nil => simp [SortedByKey]
  | cons a rest ih =>
    rw [SortedByKey.cons_iff, List.pairwise_cons, ih]

theorem SortedByKey.iff_getElem {xs : List α} :
    SortedByKey key xs ↔
      ∀ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length), i < j → key xs[i] ≤ key xs[j] := by
  rw [SortedByKey.iff_pairwise, List.pairwise_iff_getElem]

theorem SortedByKey.of_getElem {xs : List α}
    (h : ∀ i j (hi : i < xs.length) (hj : j < xs.length), i ≤ j → key xs[i] ≤ key xs[j]) :
    SortedByKey key xs := by
  rw [SortedByKey.iff_getElem]
  intro i j hi hj hij
  exact h i j hi hj (Nat.le_of_lt hij)

theorem SortedByKey.getElem_le {xs : List α} (hs : SortedByKey key xs)
    {i j : Nat} (hi : i < xs.length) (hj : j < xs.length) (hij : i ≤ j) :
    key xs[i] ≤ key xs[j] := by
  rcases Nat.eq_or_lt_of_le hij with rfl | hlt
  · exact Nat.le_refl _
  · exact (SortedByKey.iff_getElem.mp hs) i j hi hj hlt

theorem SortedByKey.append_iff {xs ys : List α} :
    SortedByKey key (xs ++ ys) ↔
      SortedByKey key xs ∧ SortedByKey key ys ∧ (∀ x ∈ xs, ∀ y ∈ ys, key x ≤ key y) := by
  rw [SortedByKey.iff_pairwise, SortedByKey.iff_pairwise, SortedByKey.iff_pairwise,
      List.pairwise_append]

theorem SortedByKey.append {xs ys : List α}
    (hx : SortedByKey key xs) (hy : SortedByKey key ys)
    (hxy : ∀ a ∈ xs, ∀ b ∈ ys, key a ≤ key b) :
    SortedByKey key (xs ++ ys) :=
  SortedByKey.append_iff.mpr ⟨hx, hy, hxy⟩

theorem SortedByKey.of_append_left {xs ys : List α} (h : SortedByKey key (xs ++ ys)) :
    SortedByKey key xs :=
  (SortedByKey.append_iff.mp h).1

theorem SortedByKey.of_append_right {xs ys : List α} (h : SortedByKey key (xs ++ ys)) :
    SortedByKey key ys :=
  (SortedByKey.append_iff.mp h).2.1

theorem SortedByKey.snoc_iff {xs : List α} {a : α} :
    SortedByKey key (xs ++ [a]) ↔ SortedByKey key xs ∧ ∀ x ∈ xs, key x ≤ key a := by
  rw [SortedByKey.append_iff]
  simp

theorem SortedByKey.take {xs : List α} (h : SortedByKey key xs) (n : Nat) :
    SortedByKey key (xs.take n) := by
  rw [SortedByKey.iff_pairwise] at h ⊢
  exact h.sublist (List.take_sublist n xs)

theorem SortedByKey.drop {xs : List α} (h : SortedByKey key xs) (n : Nat) :
    SortedByKey key (xs.drop n) := by
  rw [SortedByKey.iff_pairwise] at h ⊢
  exact h.sublist (List.drop_sublist n xs)

theorem SortedByKey.map {β : Type} {f : β → α} {xs : List β} :
    SortedByKey key (xs.map f) ↔ SortedByKey (fun b => key (f b)) xs := by
  simp only [SortedByKey.iff_pairwise, List.pairwise_map]

/-- A list where every element has the same key `p` is already sorted. -/
theorem SortedByKey.of_all_eq {xs : List α} {p : Nat} (h : ∀ x ∈ xs, key x = p) :
    SortedByKey key xs := by
  rw [SortedByKey.iff_pairwise]
  induction xs with
  | nil => exact .nil
  | cons a rest ih =>
    refine List.pairwise_cons.mpr ⟨fun b hb => ?_, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))⟩
    rw [h a (List.mem_cons_self ..), h b (List.mem_cons_of_mem _ hb)]
    exact Nat.le_refl p

/-- If `xs` and `ys` have the same per-key filters and both are sorted by `key`, then `xs = ys`. -/
theorem SortedByKey.eq_of_filter_eq {xs ys : List α}
    (hxs : SortedByKey key xs) (hys : SortedByKey key ys)
    (hf : ∀ k : Nat, xs.filter (fun x => key x == k) = ys.filter (fun x => key x == k)) :
    xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b bs =>
      have h0 := hf (key b)
      simp at h0
  | cons a as ih =>
    cases ys with
    | nil =>
      have h0 := hf (key a)
      simp at h0
    | cons b bs =>
      have ⟨ha_le, has⟩ := SortedByKey.cons_iff.mp hxs
      have ⟨hb_le, hbs⟩ := SortedByKey.cons_iff.mp hys
      have ha_in_b : a ∈ b :: bs := by
        have hfa := hf (key a)
        have hmem : a ∈ (a :: as).filter (fun x => key x == key a) := by simp
        rw [hfa] at hmem
        exact (List.mem_filter.mp hmem).1
      have hb_in_a : b ∈ a :: as := by
        have hfb := hf (key b)
        have hmem : b ∈ (b :: bs).filter (fun x => key x == key b) := by simp
        rw [← hfb] at hmem
        exact (List.mem_filter.mp hmem).1
      have hkab : key a = key b := by
        have h1 : key b ≤ key a := by
          rcases List.mem_cons.mp ha_in_b with rfl | ha'
          · exact Nat.le_refl _
          · exact hb_le a ha'
        have h2 : key a ≤ key b := by
          rcases List.mem_cons.mp hb_in_a with rfl | hb'
          · exact Nat.le_refl _
          · exact ha_le b hb'
        omega
      have hab : a = b := by
        have hfk := hf (key a)
        simp [hkab] at hfk
        exact hfk.1
      subst hab
      congr 1
      apply ih has hbs
      intro k
      have hfk := hf k
      by_cases hk : key a = k
      · simp [hk] at hfk
        exact hfk
      · have hne : (key a == k) = false := beq_false_of_ne hk
        simpa [hne] using hfk

theorem StableSortedByKey.nil : StableSortedByKey key ([] : List α) [] :=
  ⟨List.Perm.refl _, trivial, fun _ => rfl⟩

theorem StableSortedByKey.singleton (a : α) : StableSortedByKey key [a] [a] :=
  ⟨List.Perm.refl _, trivial, fun _ => rfl⟩

theorem StableSortedByKey.of_sorted {xs : List α} (h : SortedByKey key xs) :
    StableSortedByKey key xs xs :=
  ⟨List.Perm.refl _, h, fun _ => rfl⟩

theorem StableSortedByKey.length_eq {xs ys : List α} (h : StableSortedByKey key xs ys) :
    ys.length = xs.length :=
  h.1.length_eq

theorem StableSortedByKey.trans {xs ys zs : List α}
    (h1 : StableSortedByKey key xs ys) (h2 : StableSortedByKey key ys zs) :
    StableSortedByKey key xs zs :=
  ⟨h2.1.trans h1.1, h2.2.1, fun k => (h2.2.2 k).trans (h1.2.2 k)⟩

theorem StableSortedByKey.trans_perm {xs ys zs : List α}
    (h1 : ys.Perm xs) (h1f : ∀ k, ys.filter (fun x => key x == k) = xs.filter (fun x => key x == k))
    (h2 : StableSortedByKey key ys zs) :
    StableSortedByKey key xs zs :=
  ⟨h2.1.trans h1, h2.2.1, fun k => (h2.2.2 k).trans (h1f k)⟩

theorem StableSortedByKey.unique {xs ys₁ ys₂ : List α}
    (h1 : StableSortedByKey key xs ys₁) (h2 : StableSortedByKey key xs ys₂) :
    ys₁ = ys₂ :=
  SortedByKey.eq_of_filter_eq h1.2.1 h2.2.1 (fun k => (h1.2.2 k).trans (h2.2.2 k).symm)

theorem StableSortedByKey.map {β : Type} {f : β → α} {xs ys : List β}
    (h : StableSortedByKey (fun b => key (f b)) xs ys) :
    StableSortedByKey key (xs.map f) (ys.map f) := by
  refine ⟨h.1.map f, SortedByKey.map.mpr h.2.1, fun k => ?_⟩
  rw [List.filter_map, List.filter_map]
  exact congrArg (List.map f) (h.2.2 k)

/-- Strictly descending by `key`: `key b < key a` for adjacent elements. -/
@[expose] def StrictlyDescendingByKey (key : α → Nat) : List α → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => key b < key a ∧ StrictlyDescendingByKey key (b :: rest)

theorem StrictlyDescendingByKey.iff_pairwise {xs : List α} :
    StrictlyDescendingByKey key xs ↔ xs.Pairwise (fun a b => key b < key a) := by
  induction xs with
  | nil => simp [StrictlyDescendingByKey]
  | cons a rest ih =>
    cases rest with
    | nil => simp [StrictlyDescendingByKey]
    | cons b rest' =>
      simp only [StrictlyDescendingByKey, List.pairwise_cons] at ih ⊢
      constructor
      · rintro ⟨hab, hrest⟩
        have ⟨hbr, hsr⟩ := ih.mp hrest
        refine ⟨?_, hbr, hsr⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hab
        · exact Nat.lt_trans (hbr x hx') hab
      · rintro ⟨hall, hrest⟩
        exact ⟨hall b (List.mem_cons_self ..), ih.mpr hrest⟩

theorem StrictlyDescendingByKey.iff_getElem {xs : List α} :
    StrictlyDescendingByKey key xs ↔
      ∀ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length), i < j → key xs[j] < key xs[i] := by
  rw [StrictlyDescendingByKey.iff_pairwise, List.pairwise_iff_getElem]

/-- Reversing a strictly descending list yields a stably sorted list (all keys are distinct). -/
theorem StableSortedByKey.reverse_of_strictly_desc {xs : List α}
    (hdesc : xs.Pairwise (fun a b => key b < key a)) :
    StableSortedByKey key xs xs.reverse := by
  have hsorted : SortedByKey key xs.reverse := by
    rw [SortedByKey.iff_pairwise, List.pairwise_reverse]
    exact hdesc.imp fun h => Nat.le_of_lt h
  refine ⟨List.reverse_perm xs, hsorted, fun k => ?_⟩
  rw [List.filter_reverse]
  have hsub : (xs.filter (fun x => key x == k)).Pairwise (fun a b => key b < key a) :=
    hdesc.sublist List.filter_sublist
  cases hf : xs.filter (fun x => key x == k) with
  | nil => rfl
  | cons a rest =>
    cases rest with
    | nil => rfl
    | cons b tl =>
      rw [hf, List.pairwise_cons] at hsub
      have ha : key a = k := by
        have := (List.mem_filter.mp (hf ▸ List.mem_cons_self ..)).2
        exact beq_iff_eq.mp this
      have hb : key b = k := by
        have := (List.mem_filter.mp (hf ▸ List.mem_cons_of_mem a (List.mem_cons_self ..))).2
        exact beq_iff_eq.mp this
      have hlt := hsub.1 b (List.mem_cons_self ..)
      omega

theorem StrictlyDescendingByKey.reverse_stable {xs : List α}
    (h : StrictlyDescendingByKey key xs) :
    StableSortedByKey key xs xs.reverse :=
  StableSortedByKey.reverse_of_strictly_desc (StrictlyDescendingByKey.iff_pairwise.mp h)

/-- Congruence for per-key filter & permutation equivalence across `++`. -/
@[expose] def StableEquivByKey (key : α → Nat) (xs ys : List α) : Prop :=
  ys.Perm xs ∧ ∀ k : Nat, ys.filter (fun x => key x == k) = xs.filter (fun x => key x == k)

theorem StableEquivByKey.refl (xs : List α) : StableEquivByKey key xs xs :=
  ⟨List.Perm.refl xs, fun _ => rfl⟩

theorem StableEquivByKey.trans {xs ys zs : List α}
    (h1 : StableEquivByKey key xs ys) (h2 : StableEquivByKey key ys zs) :
    StableEquivByKey key xs zs :=
  ⟨h2.1.trans h1.1, fun k => (h2.2 k).trans (h1.2 k)⟩

theorem StableEquivByKey.append {xs₁ xs₂ ys₁ ys₂ : List α}
    (h1 : StableEquivByKey key xs₁ ys₁) (h2 : StableEquivByKey key xs₂ ys₂) :
    StableEquivByKey key (xs₁ ++ xs₂) (ys₁ ++ ys₂) :=
  ⟨h1.1.append h2.1, fun k => by rw [List.filter_append, List.filter_append, h1.2 k, h2.2 k]⟩

theorem StableSortedByKey.toEquiv {xs ys : List α} (h : StableSortedByKey key xs ys) :
    StableEquivByKey key xs ys :=
  ⟨h.1, h.2.2⟩

theorem StableSortedByKey.of_equiv_sorted {xs ys : List α}
    (heq : StableEquivByKey key xs ys) (hs : SortedByKey key ys) :
    StableSortedByKey key xs ys :=
  ⟨heq.1, hs, heq.2⟩

/-- Stable partition into `< p` and `≥ p`: stably sorting each part and concatenating stably sorts
    the whole list. -/
theorem StableSortedByKey.of_partition_lt {xs ls rs : List α} (p : Nat)
    (hl : StableSortedByKey key (xs.filter (fun x => decide (key x < p))) ls)
    (hr : StableSortedByKey key (xs.filter (fun x => decide (p ≤ key x))) rs) :
    StableSortedByKey key xs (ls ++ rs) := by
  have hpart_perm : (xs.filter (fun x => decide (key x < p)) ++
      xs.filter (fun x => decide (p ≤ key x))).Perm xs := by
    clear hl hr
    induction xs with
    | nil => exact List.Perm.refl _
    | cons a rest ih =>
      by_cases h : key a < p
      · have h1 : decide (key a < p) = true := decide_eq_true h
        have h2 : decide (p ≤ key a) = false := decide_eq_false (by omega)
        simp only [List.filter_cons, h1, h2, ↓reduceIte, List.cons_append]
        exact ih.cons a
      · have h1 : decide (key a < p) = false := decide_eq_false h
        have h2 : decide (p ≤ key a) = true := decide_eq_true (by omega)
        simp only [List.filter_cons, h1, h2, ↓reduceIte]
        exact List.perm_middle.trans (ih.cons a)
  have hl_lt : ∀ x ∈ ls, key x < p := fun x hx =>
    of_decide_eq_true (List.mem_filter.mp (hl.1.subset hx)).2
  have hr_ge : ∀ x ∈ rs, p ≤ key x := fun x hx =>
    of_decide_eq_true (List.mem_filter.mp (hr.1.subset hx)).2
  refine ⟨(hl.1.append hr.1).trans hpart_perm,
    SortedByKey.append hl.2.1 hr.2.1
      (fun a ha b hb => Nat.le_trans (Nat.le_of_lt (hl_lt a ha)) (hr_ge b hb)),
    fun k => ?_⟩
  rw [List.filter_append, hl.2.2 k, hr.2.2 k, List.filter_filter, List.filter_filter]
  by_cases hk : k < p
  · have hleft : xs.filter (fun x => (key x == k) && decide (key x < p)) =
        xs.filter (fun x => key x == k) := by
      apply List.filter_congr; intro x _; by_cases hxk : key x = k
      · simp [hxk, hk]
      · simp [hxk]
    have hright : xs.filter (fun x => (key x == k) && decide (p ≤ key x)) = [] := by
      rw [List.filter_eq_nil_iff]; intro x _; by_cases hxk : key x = k
      · simp [hxk]; omega
      · simp [hxk]
    rw [hleft, hright, List.append_nil]
  · have hleft : xs.filter (fun x => (key x == k) && decide (key x < p)) = [] := by
      rw [List.filter_eq_nil_iff]; intro x _; by_cases hxk : key x = k
      · simp [hxk]; omega
      · simp [hxk]
    have hright : xs.filter (fun x => (key x == k) && decide (p ≤ key x)) =
        xs.filter (fun x => key x == k) := by
      apply List.filter_congr; intro x _; by_cases hxk : key x = k
      · have : p ≤ k := by omega
        simp [hxk, this]
      · simp [hxk]
    rw [hleft, hright, List.nil_append]

/-- Stable partition into `≤ p` and `> p` when all elements satisfy `p ≤ key x`:
    the left partition has all keys equal to `p` (already stably sorted!), so sorting only the
    right partition stably sorts the whole list. -/
theorem StableSortedByKey.of_partition_le {xs rs : List α} (p : Nat)
    (hall : ∀ x ∈ xs, p ≤ key x)
    (hr : StableSortedByKey key (xs.filter (fun x => decide (p < key x))) rs) :
    StableSortedByKey key xs (xs.filter (fun x => decide (key x ≤ p)) ++ rs) := by
  have hl_eq : ∀ x ∈ xs.filter (fun x => decide (key x ≤ p)), key x = p := by
    intro x hx
    have ⟨hmem, hle⟩ := List.mem_filter.mp hx
    have h1 := hall x hmem
    have h2 := of_decide_eq_true hle
    omega
  have hL : StableSortedByKey key (xs.filter (fun x => decide (key x ≤ p)))
      (xs.filter (fun x => decide (key x ≤ p))) :=
    StableSortedByKey.of_sorted (SortedByKey.of_all_eq hl_eq)
  have hL_eq : xs.filter (fun x => decide (key x ≤ p)) =
      xs.filter (fun x => decide (key x < p + 1)) := by
    apply List.filter_congr; intro x _; by_cases h : key x ≤ p <;> simp [h] <;> omega
  have hR_eq : xs.filter (fun x => decide (p < key x)) =
      xs.filter (fun x => decide (p + 1 ≤ key x)) := rfl
  rw [hL_eq] at hL ⊢
  rw [hR_eq] at hr
  exact StableSortedByKey.of_partition_lt (p + 1) hL hr

/-! ## 2. Stable Merge (`stableMerge`) -/

/-- Stable merge of two lists (picking left on equal keys). -/
@[expose] def stableMerge (key : α → Nat) : List α → List α → List α
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if key y < key x then y :: stableMerge key (x :: xs) ys
    else x :: stableMerge key xs (y :: ys)

@[simp] theorem stableMerge_nil_left (ys : List α) : stableMerge key [] ys = ys := by
  cases ys <;> simp [stableMerge]

@[simp] theorem stableMerge_nil_right (xs : List α) : stableMerge key xs [] = xs := by
  cases xs <;> simp [stableMerge]

theorem stableMerge_length (xs ys : List α) :
    (stableMerge key xs ys).length = xs.length + ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ihx =>
    induction ys with
    | nil => simp
    | cons y ys ihy =>
      unfold stableMerge
      split
      · simp [ihy]; omega
      · simp [ihx]; omega

theorem stableMerge_map {β : Type} {f : β → α} (xs ys : List β) :
    (stableMerge (fun b => key (f b)) xs ys).map f =
      stableMerge key (xs.map f) (ys.map f) := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ihx =>
    induction ys with
    | nil => simp
    | cons y ys ihy =>
      simp only [List.map_cons, stableMerge]
      split
      · simp [ihy]
      · simp [ihx]

theorem stableMerge_perm (xs ys : List α) :
    (stableMerge key xs ys).Perm (xs ++ ys) := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ihx =>
    induction ys with
    | nil => simp
    | cons y ys ihy =>
      unfold stableMerge
      split
      · exact (ihy.cons y).trans List.perm_middle.symm
      · exact (ihx (y :: ys)).cons x

theorem stableMerge_sorted {xs ys : List α}
    (hx : SortedByKey key xs) (hy : SortedByKey key ys) :
    SortedByKey key (stableMerge key xs ys) := by
  induction xs generalizing ys with
  | nil => simpa
  | cons x xs ihx =>
    induction ys with
    | nil => simpa
    | cons y ys ihy =>
      unfold stableMerge
      rw [SortedByKey.cons_iff] at hx hy
      split
      · rename_i hlt
        rw [SortedByKey.cons_iff]
        refine ⟨fun c hc => ?_, ihy hy.2⟩
        have hmem := (stableMerge_perm (x :: xs) ys).subset hc
        rcases List.mem_append.mp hmem with hx' | hy'
        · rcases List.mem_cons.mp hx' with rfl | hxs
          · exact Nat.le_of_lt hlt
          · exact Nat.le_trans (Nat.le_of_lt hlt) (hx.1 c hxs)
        · exact hy.1 c hy'
      · rename_i hge
        rw [SortedByKey.cons_iff]
        refine ⟨fun c hc => ?_, ihx hx.2 (SortedByKey.cons_iff.mpr hy)⟩
        have hmem := (stableMerge_perm xs (y :: ys)).subset hc
        rcases List.mem_append.mp hmem with hxs | hy'
        · exact hx.1 c hxs
        · rcases List.mem_cons.mp hy' with rfl | hys
          · omega
          · exact Nat.le_trans (by omega) (hy.1 c hys)

theorem stableMerge_filter {xs ys : List α}
    (hx : SortedByKey key xs) (hy : SortedByKey key ys) (k : Nat) :
    (stableMerge key xs ys).filter (fun z => key z == k) =
      (xs ++ ys).filter (fun z => key z == k) := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ihx =>
    induction ys with
    | nil => simp
    | cons y ys ihy =>
      unfold stableMerge
      rw [SortedByKey.cons_iff] at hx hy
      split
      · rename_i hlt
        have hrec := ihy hy.2
        rw [List.filter_cons, hrec, List.filter_append, List.filter_append, List.filter_cons,
            List.filter_cons]
        by_cases hyk : key y = k
        · have hxs_nil : (x :: xs).filter (fun z => key z == k) = [] := by
            rw [List.filter_eq_nil_iff]; intro z hz
            rcases List.mem_cons.mp hz with rfl | hzm
            · simp; omega
            · have := hx.1 z hzm; simp; omega
          have hxk : (key x == k) = false := by simp; omega
          have hxs_tail : xs.filter (fun z => key z == k) = [] := by
            simpa [List.filter_cons, hxk] using hxs_nil
          simp [hyk, hxk, hxs_tail]
        · simp [hyk]
      · rename_i hge
        have hrec := ihx hx.2 (SortedByKey.cons_iff.mpr hy)
        rw [List.filter_cons, hrec, List.filter_append, List.filter_append, List.filter_cons]
        by_cases hxk : key x = k <;> simp [hxk]

theorem StableSortedByKey.of_stableMerge {xs0 ys0 xs ys : List α}
    (hx : StableSortedByKey key xs0 xs) (hy : StableSortedByKey key ys0 ys) :
    StableSortedByKey key (xs0 ++ ys0) (stableMerge key xs ys) := by
  refine ⟨(stableMerge_perm xs ys).trans (hx.1.append hy.1),
    stableMerge_sorted hx.2.1 hy.2.1, fun k => ?_⟩
  rw [stableMerge_filter hx.2.1 hy.2.1 k, List.filter_append, List.filter_append,
      hx.2.2 k, hy.2.2 k]

/-- Backward step for `stableMerge`: appends the larger trailing element (preferring `y` on tie). -/
theorem stableMerge_append_last {xs ys : List α} {x y : α}
    (hx : SortedByKey key (xs ++ [x])) (hy : SortedByKey key (ys ++ [y])) :
    stableMerge key (xs ++ [x]) (ys ++ [y]) =
      if key y < key x then stableMerge key xs (ys ++ [y]) ++ [x]
      else stableMerge key (xs ++ [x]) ys ++ [y] := by
  have hx_le : ∀ a ∈ xs, key a ≤ key x := by
    rw [SortedByKey.iff_pairwise, List.pairwise_append] at hx
    exact fun a ha => hx.2.2 a ha x (List.mem_singleton_self x)
  have hy_le : ∀ b ∈ ys, key b ≤ key y := by
    rw [SortedByKey.iff_pairwise, List.pairwise_append] at hy
    exact fun b hb => hy.2.2 b hb y (List.mem_singleton_self y)
  induction xs generalizing ys with
  | nil =>
    induction ys with
    | nil =>
      simp only [List.nil_append, stableMerge]
      split <;> rfl
    | cons b ys ihy =>
      have hy_tail : SortedByKey key (ys ++ [y]) := by
        rw [List.cons_append, SortedByKey.cons_iff] at hy; exact hy.2
      have hb_le : key b ≤ key y := hy_le b (List.mem_cons_self ..)
      have ihy' := ihy hy_tail (fun z hz => hy_le z (List.mem_cons_of_mem _ hz))
      simp only [List.nil_append, List.cons_append, stableMerge] at ihy' ⊢
      by_cases hyx : key y < key x
      · have hby : key b < key x := by omega
        simp only [hyx, hby, ↓reduceIte] at ihy' ⊢
        rw [ihy']
      · by_cases hby : key b < key x
        · simp only [hyx, hby, ↓reduceIte, List.cons_append] at ihy' ⊢
          rw [ihy']
        · simp only [hyx, hby, ↓reduceIte, List.cons_append]
  | cons a xs ihx =>
    have hx_tail : SortedByKey key (xs ++ [x]) := by
      rw [List.cons_append, SortedByKey.cons_iff] at hx; exact hx.2
    have ha_le : key a ≤ key x := hx_le a (List.mem_cons_self ..)
    have ihx' := fun (zs : List α) (hz : SortedByKey key (zs ++ [y]))
        (hz_le : ∀ b ∈ zs, key b ≤ key y) =>
      ihx hx_tail hz (fun z hz' => hx_le z (List.mem_cons_of_mem _ hz')) hz_le
    induction ys with
    | nil =>
      simp only [List.nil_append, List.cons_append, stableMerge]
      by_cases hyx : key y < key x
      · by_cases hya : key y < key a
        · simp only [hyx, hya, ↓reduceIte, List.cons_append]
        · simp only [hyx, hya, ↓reduceIte, List.cons_append]
          have h := ihx' [] hy hy_le
          simp only [List.nil_append, hyx, ↓reduceIte] at h
          rw [h]
      · have hya : ¬ (key y < key a) := by omega
        simp only [hyx, hya, ↓reduceIte]
        have h := ihx' [] hy hy_le
        simp only [List.nil_append, hyx, ↓reduceIte, stableMerge_nil_right] at h
        rw [h]
    | cons b ys ihy =>
      have hy_tail : SortedByKey key (ys ++ [y]) := by
        rw [List.cons_append, SortedByKey.cons_iff] at hy; exact hy.2
      simp only [List.cons_append, stableMerge]
      by_cases hba : key b < key a
      · simp only [hba, ↓reduceIte]
        have h := ihy hy_tail (fun z hz => hy_le z (List.mem_cons_of_mem _ hz))
        rw [← List.cons_append, h]; split <;> simp [List.cons_append]
      · simp only [hba, ↓reduceIte]
        have h := ihx' (b :: ys) hy hy_le
        rw [← List.cons_append, h]; split <;> simp [List.cons_append]

theorem stableMerge_take_step {L R : List α}
    (hL : SortedByKey key L) (hR : SortedByKey key R)
    {remL remR : Nat} (hremL : 0 < remL) (hremL_le : remL ≤ L.length)
    (hremR : 0 < remR) (hremR_le : remR ≤ R.length) :
    stableMerge key (L.take remL) (R.take remR) =
      if key (R[remR - 1]'(by omega)) < key (L[remL - 1]'(by omega)) then
        stableMerge key (L.take (remL - 1)) (R.take remR) ++ [L[remL - 1]'(by omega)]
      else
        stableMerge key (L.take remL) (R.take (remR - 1)) ++ [R[remR - 1]'(by omega)] := by
  have hLt : L.take remL = L.take (remL - 1) ++ [L[remL - 1]'(by omega)] := by
    have h := List.take_succ_eq_append_getElem (i := remL - 1) (l := L) (by omega)
    rwa [show remL - 1 + 1 = remL by omega] at h
  have hRt : R.take remR = R.take (remR - 1) ++ [R[remR - 1]'(by omega)] := by
    have h := List.take_succ_eq_append_getElem (i := remR - 1) (l := R) (by omega)
    rwa [show remR - 1 + 1 = remR by omega] at h
  have hLs : SortedByKey key (L.take (remL - 1) ++ [L[remL - 1]'(by omega)]) := by
    rw [← hLt]; exact SortedByKey.take hL remL
  have hRs : SortedByKey key (R.take (remR - 1) ++ [R[remR - 1]'(by omega)]) := by
    rw [← hRt]; exact SortedByKey.take hR remR
  rw [hLt, hRt]
  exact stableMerge_append_last hLs hRs

theorem stableMerge_drop_step {L R : List α}
    {i j : Nat} (hi : i < L.length) (hj : j < R.length) :
    stableMerge key (L.drop i) (R.drop j) =
      if key (R[j]'hj) < key (L[i]'hi) then
        R[j]'hj :: stableMerge key (L.drop i) (R.drop (j + 1))
      else
        L[i]'hi :: stableMerge key (L.drop (i + 1)) (R.drop j) := by
  rw [List.drop_eq_getElem_cons hi, List.drop_eq_getElem_cons hj]
  simp only [stableMerge]

/-! ## 3. Insertion Sort Step (`small_sort_general` & `insert_tail`) -/

/-- Insert `x` into a sorted list `xs` stably (after all elements with key `≤ key x`). -/
@[expose] def insertSorted (key : α → Nat) (x : α) : List α → List α
  | [] => [x]
  | a :: rest =>
    if key x < key a then x :: a :: rest
    else a :: insertSorted key x rest

theorem insertSorted_eq_stableMerge {xs : List α} (x : α) :
    insertSorted key x xs = stableMerge key xs [x] := by
  induction xs with
  | nil => simp [insertSorted]
  | cons a rest ih =>
    simp only [insertSorted, stableMerge]
    split <;> simp [ih]

theorem StableSortedByKey.of_insertSorted {xs0 xs : List α} (x : α)
    (hx : StableSortedByKey key xs0 xs) :
    StableSortedByKey key (xs0 ++ [x]) (insertSorted key x xs) := by
  rw [insertSorted_eq_stableMerge]
  exact StableSortedByKey.of_stableMerge hx (StableSortedByKey.singleton x)

theorem foldl_insertSorted_stable (key : α → Nat) (xs init_src init_sorted : List α)
    (hinit : StableSortedByKey key init_src init_sorted) :
    StableSortedByKey key (init_src ++ xs)
      (xs.foldl (fun acc x => insertSorted key x acc) init_sorted) := by
  induction xs generalizing init_src init_sorted with
  | nil => simpa using hinit
  | cons x xs ih =>
    simp only [List.foldl_cons]
    have hstep := StableSortedByKey.of_insertSorted x hinit
    simpa [List.append_assoc] using ih (init_src ++ [x]) (insertSorted key x init_sorted) hstep

/-- Inserting `x` from the right into a sorted prefix `xs` (matching backward shift loops in
    `small_sort_general`). -/
theorem insertSorted_eq_take_drop {xs : List α} (hs : SortedByKey key xs) (x : α)
    (idx : Nat) (hidx : idx ≤ xs.length)
    (hleft : ∀ j (hj : j < idx), key (xs[j]'(by omega)) ≤ key x)
    (hright : ∀ j (hj : j < xs.length), idx ≤ j → key x < key (xs[j]'hj)) :
    xs.take idx ++ x :: xs.drop idx = insertSorted key x xs := by
  induction xs generalizing idx with
  | nil =>
    simp at hidx
    subst hidx; simp [insertSorted]
  | cons a rest ih =>
    rw [SortedByKey.cons_iff] at hs
    cases idx with
    | zero =>
      have hlt : key x < key a := hright 0 (by simp) (Nat.le_refl 0)
      simp [insertSorted, hlt]
    | succ idx' =>
      have hle : key a ≤ key x := hleft 0 (Nat.zero_lt_succ _)
      have hnot : ¬ (key x < key a) := by omega
      simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append, insertSorted, hnot,
        ↓reduceIte]
      congr 1
      apply ih hs.2 idx' (by simpa using hidx)
      · intro j hj; exact hleft (j + 1) (by omega)
      · intro j hj hge; exact hright (j + 1) (by simpa using Nat.succ_lt_succ hj) (by omega)

/-- Splitting characterization of right-to-left insertion using only the adjacent `j - 1` bound. -/
theorem stableSortedByKey_insert_split {xs ys : List α} (x : α) (j : Nat)
    (h : StableSortedByKey key xs ys) (hj : j ≤ ys.length)
    (hleft : j = 0 ∨ ∀ (hjm : j - 1 < ys.length), key ys[j - 1] ≤ key x)
    (hright : ∀ (i : Nat) (hi : i < ys.length), j ≤ i → key x < key ys[i]) :
    StableSortedByKey key (xs ++ [x]) (ys.take j ++ x :: ys.drop j) := by
  have hleft_all : ∀ k (hk : k < j), key (ys[k]'(by omega)) ≤ key x := by
    intro k hk
    rcases hleft with rfl | hle
    · omega
    · have hjm : j - 1 < ys.length := by omega
      exact Nat.le_trans (SortedByKey.getElem_le h.2.1 (by omega) hjm (by omega)) (hle hjm)
  rw [insertSorted_eq_take_drop h.2.1 x j hj hleft_all hright]
  exact StableSortedByKey.of_insertSorted x h

/-! ## 4. Pure 4-Element Stable Sorting Networks (`sort4Net` & `sort4NetIdx`) -/

/-- Exact 4-element branchless stable sorting network (value-level CSEL form). -/
@[expose] def sort4Net (key : α → Nat) (a b c d : α) : List α :=
  let a0 := if key b < key a then b else a
  let a1 := if key b < key a then a else b
  let b0 := if key d < key c then d else c
  let b1 := if key d < key c then c else d
  let m1 := if key b0 < key a0 then a0 else if key b1 < key a1 then b0 else a1
  let m2 := if key b1 < key a1 then b1 else if key b0 < key a0 then a1 else b0
  let o0 := if key b0 < key a0 then b0 else a0
  let o3 := if key b1 < key a1 then a1 else b1
  let o1 := if key m2 < key m1 then m2 else m1
  let o2 := if key m2 < key m1 then m1 else m2
  [o0, o1, o2, o3]

theorem sort4Net_eq_merge (a b c d : α) :
    sort4Net key a b c d =
      stableMerge key
        (if key b < key a then [b, a] else [a, b])
        (if key d < key c then [d, c] else [c, d]) := by
  dsimp only [sort4Net]
  have h1 : key (if key b < key a then b else a) ≤ key (if key b < key a then a else b) := by
    by_cases h : key b < key a <;> simp [h] <;> omega
  have h2 : key (if key d < key c then d else c) ≤ key (if key d < key c then c else d) := by
    by_cases h : key d < key c <;> simp [h] <;> omega
  have hl1 : (if key b < key a then [b, a] else [a, b]) =
      [if key b < key a then b else a, if key b < key a then a else b] := by
    by_cases h : key b < key a <;> simp [h]
  have hl2 : (if key d < key c then [d, c] else [c, d]) =
      [if key d < key c then d else c, if key d < key c then c else d] := by
    by_cases h : key d < key c <;> simp [h]
  rw [hl1, hl2]
  generalize (if key b < key a then b else a) = a0 at h1 ⊢
  generalize (if key b < key a then a else b) = a1 at h1 ⊢
  generalize (if key d < key c then d else c) = b0 at h2 ⊢
  generalize (if key d < key c then c else d) = b1 at h2 ⊢
  by_cases hc1 : key b0 < key a0 <;> by_cases hc2 : key b1 < key a1
  · by_cases hc3 : key b1 < key a0
    · simp [stableMerge, hc1, hc2, hc3]
    · simp [stableMerge, hc1, hc2, hc3]
  · have hc3 : ¬ (key b1 < key a0) := by omega
    have hc4 : ¬ (key a1 < key a0) := by omega
    simp [stableMerge, hc1, hc2, hc3, hc4]
  · have hc3 : key b0 < key a1 := by omega
    have hc4 : ¬ (key b1 < key b0) := by omega
    simp [stableMerge, hc1, hc2, hc3, hc4]
  · by_cases hc3 : key b0 < key a1
    · simp [stableMerge, hc1, hc2, hc3]
    · simp [stableMerge, hc1, hc2, hc3]

theorem StableSortedByKey.of_sort4Net (a b c d : α) :
    StableSortedByKey key [a, b, c, d] (sort4Net key a b c d) := by
  rw [sort4Net_eq_merge]
  have h2 : ∀ x y : α, StableSortedByKey key [x, y] (if key y < key x then [y, x] else [x, y]) := by
    intro x y
    by_cases h : key y < key x
    · simp only [h, ↓reduceIte]
      have hdesc : [x, y].Pairwise (fun u v => key v < key u) := by simp [h]
      exact StableSortedByKey.reverse_of_strictly_desc hdesc
    · simp only [h, ↓reduceIte]
      exact StableSortedByKey.of_sorted ⟨by omega, trivial⟩
  exact StableSortedByKey.of_stableMerge (h2 a b) (h2 c d)

/-- Exact 4-element branchless stable sorting network (2-bit index CSEL form). -/
@[expose] def sort4NetIdx (key : α → Nat) (a0 a1 a2 a3 : α) : List α :=
  let get4 (i : Nat) : α :=
    match i with | 0 => a0 | 1 => a1 | 2 => a2 | _ => a3
  let b01 : Bool := decide (key a1 < key a0)
  let i_hi01 : Nat := if !b01 then 1 else 0
  let i_lo01 : Nat := if b01 then 1 else 0
  let b23 : Bool := decide (key a3 < key a2)
  let i_hi23 : Nat := if !b23 then 3 else 2
  let i_lo23 : Nat := if b23 then 3 else 2
  let p0 := get4 i_lo01
  let p1 := get4 i_hi01
  let p2 := get4 i_lo23
  let p3 := get4 i_hi23
  let b_hi : Bool := decide (key p3 < key p1)
  let b_lo : Bool := decide (key p2 < key p0)
  let s0 := if b_lo then p2 else p0
  let s3 := if b_hi then p1 else p3
  let i_x4 := if b_hi then i_lo23 else i_hi01
  let i_m1 := if b_lo then i_lo01 else i_x4
  let i_x8 := if b_lo then i_hi01 else i_lo23
  let i_m2 := if b_hi then i_hi23 else i_x8
  let m1 := get4 i_m1
  let m2 := get4 i_m2
  let b_mid : Bool := decide (key m2 < key m1)
  let s1 := if b_mid then m2 else m1
  let s2 := if b_mid then m1 else m2
  [s0, s1, s2, s3]

theorem sort4NetIdx_eq_sort4Net (a0 a1 a2 a3 : α) :
    sort4NetIdx key a0 a1 a2 a3 = sort4Net key a0 a1 a2 a3 := by
  dsimp only [sort4NetIdx, sort4Net]
  by_cases h01 : key a1 < key a0 <;>
  by_cases h23 : key a3 < key a2 <;>
  simp only [h01, h23, decide_true, decide_false, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, ↓reduceIte]
  · by_cases hhi : key a2 < key a0 <;>
    by_cases hlo : key a3 < key a1 <;>
    simp only [hhi, hlo, decide_true, decide_false, decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte]
  · by_cases hhi : key a3 < key a0 <;>
    by_cases hlo : key a2 < key a1 <;>
    simp only [hhi, hlo, decide_true, decide_false, decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte]
  · by_cases hhi : key a2 < key a1 <;>
    by_cases hlo : key a3 < key a0 <;>
    simp only [hhi, hlo, decide_true, decide_false, decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte]
  · by_cases hhi : key a3 < key a1 <;>
    by_cases hlo : key a2 < key a0 <;>
    simp only [hhi, hlo, decide_true, decide_false, decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte]

theorem StableSortedByKey.of_sort4NetIdx (a0 a1 a2 a3 : α) :
    StableSortedByKey key [a0, a1, a2, a3] (sort4NetIdx key a0 a1 a2 a3) := by
  rw [sort4NetIdx_eq_sort4Net]
  exact StableSortedByKey.of_sort4Net a0 a1 a2 a3

/-! ## 5. Bidirectional Branchless Merge (`taggedMerge` / `fwdMerge` / `bwdMerge` & `mergeTagged`) -/

/-- Tagged merge of `L` (left, tagged `.inl`) and `R` (right, tagged `.inr`). -/
@[expose] def taggedMerge (key : α → Nat) : List α → List α → List (α ⊕ α)
  | [], ys => ys.map Sum.inr
  | xs, [] => xs.map Sum.inl
  | x :: xs, y :: ys =>
    if key y < key x then Sum.inr y :: taggedMerge key (x :: xs) ys
    else Sum.inl x :: taggedMerge key xs (y :: ys)

@[expose] def sumVal : α ⊕ α → α
  | .inl x => x
  | .inr y => y

@[expose] def isInl : α ⊕ α → Bool
  | .inl _ => true
  | .inr _ => false

@[expose] def isInr : α ⊕ α → Bool
  | .inl _ => false
  | .inr _ => true

theorem taggedMerge_map_sumVal (xs ys : List α) :
    (taggedMerge key xs ys).map sumVal = stableMerge key xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [taggedMerge, sumVal, Function.comp_def]
  | cons x xs ihx =>
    induction ys with
    | nil => simp [taggedMerge, sumVal, Function.comp_def]
    | cons y ys ihy =>
      simp only [taggedMerge, stableMerge]
      split <;> simp [sumVal, ihy, ihx]

theorem taggedMerge_length (xs ys : List α) :
    (taggedMerge key xs ys).length = xs.length + ys.length := by
  have := congrArg List.length (taggedMerge_map_sumVal (key := key) xs ys)
  rw [List.length_map, stableMerge_length] at this
  exact this

theorem taggedMerge_count_inl (xs ys : List α) :
    (taggedMerge key xs ys).countP isInl = xs.length := by
  induction xs generalizing ys with
  | nil =>
    cases ys <;> simp [taggedMerge, isInl, List.countP_map, Function.comp_def]
  | cons x xs ihx =>
    induction ys with
    | nil => simp [taggedMerge, isInl, List.countP_cons, List.countP_map, Function.comp_def]
    | cons y ys ihy =>
      simp only [taggedMerge]
      split <;> simp [isInl, List.countP_cons, ihy, ihx]

theorem taggedMerge_count_inr (xs ys : List α) :
    (taggedMerge key xs ys).countP isInr = ys.length := by
  induction xs generalizing ys with
  | nil =>
    cases ys <;> simp [taggedMerge, isInr, List.countP_cons, List.countP_map, Function.comp_def]
  | cons x xs ihx =>
    induction ys with
    | nil => simp [taggedMerge, isInr, List.countP_map, Function.comp_def]
    | cons y ys ihy =>
      simp only [taggedMerge]
      split <;> simp [isInr, List.countP_cons, ihy, ihx]

/-- Forward merge of `k` elements from sorted lists `xs` and `ys`. -/
@[expose] def fwdMerge (key : α → Nat) (xs ys : List α) : Nat → Nat × Nat × List α
  | 0 => (0, 0, [])
  | k + 1 =>
    let (l, r, acc) := fwdMerge key xs ys k
    match xs[l]?, ys[r]? with
    | some x, some y =>
      if key y < key x then (l, r + 1, acc ++ [y])
      else (l + 1, r, acc ++ [x])
    | _, _ => (l, r, acc)

theorem fwdMerge_spec (xs ys : List α) (k : Nat) (hk : k ≤ xs.length) (hky : k ≤ ys.length) :
    let res := fwdMerge key xs ys k
    let pref := (taggedMerge key xs ys).take k
    res.1 = pref.countP isInl ∧
    res.2.1 = pref.countP isInr ∧
    res.2.2 = pref.map sumVal ∧
    res.1 + res.2.1 = k ∧
    (taggedMerge key xs ys).drop k = taggedMerge key (xs.drop res.1) (ys.drop res.2.1) := by
  induction k with
  | zero =>
    simp [fwdMerge]
  | succ k ih =>
    have ⟨hl, hr, hout, hsum, hdrop⟩ := ih (by omega) (by omega)
    rcases hres : fwdMerge key xs ys k with ⟨l, r, acc⟩
    simp only [hres] at hl hr hout hsum hdrop
    have hl_lt : l < xs.length := by omega
    have hr_lt : r < ys.length := by omega
    have hx_eq : xs.drop l = xs[l] :: xs.drop (l + 1) := List.drop_eq_getElem_cons hl_lt
    have hy_eq : ys.drop r = ys[r] :: ys.drop (r + 1) := List.drop_eq_getElem_cons hr_lt
    have htm_len : k < (taggedMerge key xs ys).length := by
      rw [taggedMerge_length]; omega
    have htake_succ : (taggedMerge key xs ys).take (k + 1) =
        (taggedMerge key xs ys).take k ++ [(taggedMerge key xs ys)[k]] :=
      List.take_succ_eq_append_getElem htm_len
    have hdrop_k : (taggedMerge key xs ys).drop k =
        (taggedMerge key xs ys)[k] :: (taggedMerge key xs ys).drop (k + 1) :=
      List.drop_eq_getElem_cons htm_len
    rw [hx_eq, hy_eq] at hdrop
    dsimp only [fwdMerge]
    rw [hres, List.getElem?_eq_getElem hl_lt, List.getElem?_eq_getElem hr_lt]
    by_cases hlt : key ys[r] < key xs[l]
    · simp only [hlt, ↓reduceIte]
      simp only [taggedMerge, hlt, ↓reduceIte] at hdrop
      have heq := hdrop_k.symm.trans hdrop
      have hhead : (taggedMerge key xs ys)[k] = Sum.inr ys[r] := (List.cons.inj heq).1
      have htail : (taggedMerge key xs ys).drop (k + 1) =
          taggedMerge key (xs[l] :: xs.drop (l + 1)) (ys.drop (r + 1)) :=
        (List.cons.inj heq).2
      rw [← hx_eq] at htail
      rw [htake_succ, hhead]
      refine ⟨?_, ?_, ?_, by omega, htail⟩
      · simp [List.countP_append, isInl, hl]
      · simp [List.countP_append, List.countP_singleton, isInr, hr]
      · simp [List.map_append, sumVal, hout]
    · simp only [hlt, ↓reduceIte]
      simp only [taggedMerge, hlt, ↓reduceIte] at hdrop
      have heq := hdrop_k.symm.trans hdrop
      have hhead : (taggedMerge key xs ys)[k] = Sum.inl xs[l] := (List.cons.inj heq).1
      have htail : (taggedMerge key xs ys).drop (k + 1) =
          taggedMerge key (xs.drop (l + 1)) (ys[r] :: ys.drop (r + 1)) :=
        (List.cons.inj heq).2
      rw [← hy_eq] at htail
      rw [htake_succ, hhead]
      refine ⟨?_, ?_, ?_, by omega, htail⟩
      · simp [List.countP_append, List.countP_singleton, isInl, hl]
      · simp [List.countP_append, isInr, hr]
      · simp [List.map_append, sumVal, hout]

/-- Backward merge of `k` elements from the back of sorted lists `xs` and `ys`. -/
@[expose] def bwdMerge (key : α → Nat) (xs ys : List α) : Nat → Nat × Nat × List α
  | 0 => (xs.length, ys.length, [])
  | k + 1 =>
    let (l, r, acc) := bwdMerge key xs ys k
    match xs[l - 1]?, ys[r - 1]? with
    | some x, some y =>
      if key y < key x then (l - 1, r, x :: acc)
      else (l, r - 1, y :: acc)
    | _, _ => (l, r, acc)

private theorem taggedMerge_append_last {xs ys : List α} {x y : α}
    (hx : SortedByKey key (xs ++ [x])) (hy : SortedByKey key (ys ++ [y])) :
    taggedMerge key (xs ++ [x]) (ys ++ [y]) =
      if key y < key x then taggedMerge key xs (ys ++ [y]) ++ [Sum.inl x]
      else taggedMerge key (xs ++ [x]) ys ++ [Sum.inr y] := by
  have hx_le : ∀ a ∈ xs, key a ≤ key x := by
    rw [SortedByKey.iff_pairwise, List.pairwise_append] at hx
    exact fun a ha => hx.2.2 a ha x (List.mem_singleton_self x)
  have hy_le : ∀ b ∈ ys, key b ≤ key y := by
    rw [SortedByKey.iff_pairwise, List.pairwise_append] at hy
    exact fun b hb => hy.2.2 b hb y (List.mem_singleton_self y)
  induction xs generalizing ys with
  | nil =>
    induction ys with
    | nil =>
      simp only [List.nil_append, taggedMerge]
      split <;> rfl
    | cons b ys ihy =>
      have hy_tail : SortedByKey key (ys ++ [y]) := by
        rw [List.cons_append, SortedByKey.cons_iff] at hy; exact hy.2
      have hb_le : key b ≤ key y := hy_le b (List.mem_cons_self ..)
      have ihy' := ihy hy_tail (fun z hz => hy_le z (List.mem_cons_of_mem _ hz))
      simp only [List.nil_append, List.cons_append, taggedMerge] at ihy' ⊢
      by_cases hyx : key y < key x
      · have hby : key b < key x := by omega
        simp only [hyx, hby, ↓reduceIte] at ihy' ⊢
        rw [ihy']
        simp [List.map_append]
      · by_cases hby : key b < key x
        · simp only [hyx, hby, ↓reduceIte, List.cons_append] at ihy' ⊢
          rw [ihy']
        · simp only [hyx, hby, ↓reduceIte, List.cons_append]
          simp [List.map_append]
  | cons a xs ihx =>
    have hx_tail : SortedByKey key (xs ++ [x]) := by
      rw [List.cons_append, SortedByKey.cons_iff] at hx; exact hx.2
    have ha_le : key a ≤ key x := hx_le a (List.mem_cons_self ..)
    induction ys with
    | nil =>
      have ihx' := ihx (ys := []) hx_tail hy (fun z hz => hx_le z (List.mem_cons_of_mem _ hz)) hy_le
      simp only [List.nil_append, List.cons_append, taggedMerge] at ihx' ⊢
      by_cases hyx : key y < key x
      · by_cases hay : key y < key a
        · simp only [hyx, hay, ↓reduceIte, List.cons_append]
          simp [List.map_append]
        · simp only [hyx, hay, ↓reduceIte, List.cons_append] at ihx' ⊢
          rw [ihx']
      · have hay : ¬ (key y < key a) := by omega
        simp only [hyx, hay, ↓reduceIte] at ihx' ⊢
        rw [ihx']
        simp [taggedMerge, List.map_append]
    | cons b ys ihy =>
      have hy_tail : SortedByKey key (ys ++ [y]) := by
        rw [List.cons_append, SortedByKey.cons_iff] at hy; exact hy.2
      have ihx' := ihx (ys := b :: ys) hx_tail hy
        (fun z hz => hx_le z (List.mem_cons_of_mem _ hz)) hy_le
      have ihy' := ihy hy_tail (fun z hz => hy_le z (List.mem_cons_of_mem _ hz))
      simp only [List.cons_append, taggedMerge] at ihx' ihy' ⊢
      by_cases hyx : key y < key x
      · by_cases hba : key b < key a
        · simp only [hyx, hba, ↓reduceIte, List.cons_append] at ihy' ⊢
          rw [ihy']
        · simp only [hyx, hba, ↓reduceIte, List.cons_append] at ihx' ⊢
          rw [ihx']
      · by_cases hba : key b < key a
        · simp only [hyx, hba, ↓reduceIte, List.cons_append] at ihy' ⊢
          rw [ihy']
        · simp only [hyx, hba, ↓reduceIte, List.cons_append] at ihx' ⊢
          rw [ihx']

theorem bwdMerge_spec {xs ys : List α} (hx : SortedByKey key xs) (hy : SortedByKey key ys)
    (k : Nat) (hkx : k ≤ xs.length) (hky : k ≤ ys.length) :
    let res := bwdMerge key xs ys k
    let n := xs.length + ys.length - k
    let pref := (taggedMerge key xs ys).take n
    let suff := (taggedMerge key xs ys).drop n
    res.1 = pref.countP isInl ∧
    res.2.1 = pref.countP isInr ∧
    res.2.2 = suff.map sumVal ∧
    res.1 + res.2.1 = n ∧
    pref = taggedMerge key (xs.take res.1) (ys.take res.2.1) := by
  induction k with
  | zero =>
    have hlen := taggedMerge_length (key := key) xs ys
    have htake : (taggedMerge key xs ys).take (xs.length + ys.length) = taggedMerge key xs ys :=
      List.take_of_length_le (by omega)
    have hdrop : (taggedMerge key xs ys).drop (xs.length + ys.length) = [] :=
      List.drop_of_length_le (by omega)
    simp [bwdMerge, htake, hdrop, taggedMerge_count_inl, taggedMerge_count_inr]
  | succ k ih =>
    have ⟨hl, hr, hout, hsum, hpref⟩ := ih (by omega) (by omega)
    rcases hres : bwdMerge key xs ys k with ⟨l, r, acc⟩
    simp only [hres] at hl hr hout hsum hpref
    have hlen_tm : (taggedMerge key xs ys).length = xs.length + ys.length :=
      taggedMerge_length xs ys
    have hl_le : l ≤ xs.length := by
      have h1 : (taggedMerge key xs ys).take (xs.length + ys.length - k) ++
          (taggedMerge key xs ys).drop (xs.length + ys.length - k) = taggedMerge key xs ys :=
        List.take_append_drop _ _
      have := congrArg (List.countP isInl) h1
      rw [List.countP_append, taggedMerge_count_inl] at this
      omega
    have hr_le : r ≤ ys.length := by
      have h1 : (taggedMerge key xs ys).take (xs.length + ys.length - k) ++
          (taggedMerge key xs ys).drop (xs.length + ys.length - k) = taggedMerge key xs ys :=
        List.take_append_drop _ _
      have := congrArg (List.countP isInr) h1
      rw [List.countP_append, taggedMerge_count_inr] at this
      omega
    have hl_pos : 0 < l := by omega
    have hr_pos : 0 < r := by omega
    have hl1_lt : l - 1 < xs.length := by omega
    have hr1_lt : r - 1 < ys.length := by omega
    have htx : xs.take l = xs.take (l - 1) ++ [xs[l - 1]] := by
      have h := List.take_succ_eq_append_getElem hl1_lt
      rwa [show l - 1 + 1 = l by omega] at h
    have hty : ys.take r = ys.take (r - 1) ++ [ys[r - 1]] := by
      have h := List.take_succ_eq_append_getElem hr1_lt
      rwa [show r - 1 + 1 = r by omega] at h
    have hlast := taggedMerge_append_last (key := key)
      (htx ▸ SortedByKey.take hx l) (hty ▸ SortedByKey.take hy r)
    rw [← htx, ← hty] at hlast
    rw [hlast] at hpref
    let n' := xs.length + ys.length - (k + 1)
    have hn_eq : xs.length + ys.length - k = n' + 1 := by omega
    have hn'_lt : n' < (taggedMerge key xs ys).length := by omega
    have htake_n : (taggedMerge key xs ys).take (n' + 1) =
        (taggedMerge key xs ys).take n' ++ [(taggedMerge key xs ys)[n']] :=
      List.take_succ_eq_append_getElem hn'_lt
    have hdrop_n' : (taggedMerge key xs ys).drop n' =
        (taggedMerge key xs ys)[n'] :: (taggedMerge key xs ys).drop (n' + 1) :=
      List.drop_eq_getElem_cons hn'_lt
    rw [hn_eq, htake_n] at hpref
    dsimp only [bwdMerge]
    rw [hres, List.getElem?_eq_getElem hl1_lt, List.getElem?_eq_getElem hr1_lt]
    by_cases hlt : key ys[r - 1] < key xs[l - 1]
    · simp only [hlt, ↓reduceIte]
      simp only [hlt, ↓reduceIte] at hpref
      have hlen_l : ((taggedMerge key xs ys).take n').length =
          (taggedMerge key (xs.take (l - 1)) (ys.take r)).length := by
        rw [List.length_take, hlen_tm, taggedMerge_length, List.length_take, List.length_take]
        omega
      have ⟨hpref', hlast_eq⟩ := List.append_inj hpref hlen_l
      have hhead : (taggedMerge key xs ys)[n'] = Sum.inl xs[l - 1] :=
        (List.cons.inj hlast_eq).1
      have hdrop_eq : (taggedMerge key xs ys).drop n' =
          Sum.inl xs[l - 1] :: (taggedMerge key xs ys).drop (n' + 1) := by
        rw [hdrop_n', hhead]
      have hcount_l : ((taggedMerge key xs ys).take n').countP isInl = l - 1 := by
        rw [hpref', taggedMerge_count_inl, List.length_take]; omega
      have hcount_r : ((taggedMerge key xs ys).take n').countP isInr = r := by
        rw [hpref', taggedMerge_count_inr, List.length_take]; omega
      refine ⟨hcount_l.symm, hcount_r.symm, ?_, by omega, hpref'⟩
      change xs[l - 1] :: acc = ((taggedMerge key xs ys).drop n').map sumVal
      rw [hdrop_eq, List.map_cons, sumVal, hout, hn_eq]
    · simp only [hlt, ↓reduceIte]
      simp only [hlt, ↓reduceIte] at hpref
      have hlen_l : ((taggedMerge key xs ys).take n').length =
          (taggedMerge key (xs.take l) (ys.take (r - 1))).length := by
        rw [List.length_take, hlen_tm, taggedMerge_length, List.length_take, List.length_take]
        omega
      have ⟨hpref', hlast_eq⟩ := List.append_inj hpref hlen_l
      have hhead : (taggedMerge key xs ys)[n'] = Sum.inr ys[r - 1] :=
        (List.cons.inj hlast_eq).1
      have hdrop_eq : (taggedMerge key xs ys).drop n' =
          Sum.inr ys[r - 1] :: (taggedMerge key xs ys).drop (n' + 1) := by
        rw [hdrop_n', hhead]
      have hcount_l : ((taggedMerge key xs ys).take n').countP isInl = l := by
        rw [hpref', taggedMerge_count_inl, List.length_take]; omega
      have hcount_r : ((taggedMerge key xs ys).take n').countP isInr = r - 1 := by
        rw [hpref', taggedMerge_count_inr, List.length_take]; omega
      refine ⟨hcount_l.symm, hcount_r.symm, ?_, by omega, hpref'⟩
      change ys[r - 1] :: acc = ((taggedMerge key xs ys).drop n').map sumVal
      rw [hdrop_eq, List.map_cons, sumVal, hout, hn_eq]

/-- Bidirectional Merge Theorem (even case: `xs.length = ys.length = m`). -/
theorem bidirectional_merge_even {xs ys : List α} (hx : SortedByKey key xs) (hy : SortedByKey key ys)
    (heq : xs.length = ys.length) :
    let m := xs.length
    let f := fwdMerge key xs ys m
    let b := bwdMerge key xs ys m
    f.1 = b.1 ∧ f.2.1 = b.2.1 ∧ f.2.2 ++ b.2.2 = stableMerge key xs ys := by
  intro m f b
  have hf := fwdMerge_spec (key := key) xs ys m (Nat.le_refl m) (by omega)
  have hb := bwdMerge_spec (key := key) hx hy m (Nat.le_refl m) (by omega)
  have hn : xs.length + ys.length - m = m := by omega
  rw [hn] at hb
  refine ⟨hf.1.trans hb.1.symm, hf.2.1.trans hb.2.1.symm, ?_⟩
  rw [hf.2.2.1, hb.2.2.1, ← List.map_append, List.take_append_drop, taggedMerge_map_sumVal]

/-- Bidirectional Merge Theorem (odd case: `ys.length = xs.length + 1`). -/
theorem bidirectional_merge_odd {xs ys : List α} (hx : SortedByKey key xs) (hy : SortedByKey key ys)
    (hodd : ys.length = xs.length + 1) :
    let m := xs.length
    let f := fwdMerge key xs ys m
    let b := bwdMerge key xs ys m
    (f.1 < b.1 → ∃ hlt : f.1 < xs.length, f.1 + 1 = b.1 ∧ f.2.1 = b.2.1 ∧
      f.2.2 ++ [xs[f.1]'hlt] ++ b.2.2 = stableMerge key xs ys) ∧
    (¬ f.1 < b.1 → ∃ hlt : f.2.1 < ys.length, f.1 = b.1 ∧ f.2.1 + 1 = b.2.1 ∧
      f.2.2 ++ [ys[f.2.1]'hlt] ++ b.2.2 = stableMerge key xs ys) := by
  intro m f b
  have hf := fwdMerge_spec (key := key) xs ys m (Nat.le_refl m) (by omega)
  have hb := bwdMerge_spec (key := key) hx hy m (Nat.le_refl m) (by omega)
  have hn : xs.length + ys.length - m = m + 1 := by omega
  rw [hn] at hb
  have htm_len : (taggedMerge key xs ys).length = 2 * m + 1 := by
    rw [taggedMerge_length]; omega
  have hm_lt : m < (taggedMerge key xs ys).length := by omega
  have htake_m1 : (taggedMerge key xs ys).take (m + 1) =
      (taggedMerge key xs ys).take m ++ [(taggedMerge key xs ys)[m]] :=
    List.take_succ_eq_append_getElem hm_lt
  have hdrop_m : (taggedMerge key xs ys).drop m =
      (taggedMerge key xs ys)[m] :: (taggedMerge key xs ys).drop (m + 1) :=
    List.drop_eq_getElem_cons hm_lt
  have hdrop_eq := hf.2.2.2.2
  rw [hdrop_m] at hdrop_eq
  have hb_l : b.1 = f.1 + (if isInl (taggedMerge key xs ys)[m] then 1 else 0) := by
    rw [hb.1, htake_m1, List.countP_append, List.countP_singleton, hf.1]
  have hb_r : b.2.1 = f.2.1 + (if isInr (taggedMerge key xs ys)[m] then 1 else 0) := by
    rw [hb.2.1, htake_m1, List.countP_append, List.countP_singleton, hf.2.1]
  have hrecon : f.2.2 ++ [sumVal (taggedMerge key xs ys)[m]] ++ b.2.2 =
      stableMerge key xs ys := by
    rw [hf.2.2.1, hb.2.2.1]
    have hmap : ((taggedMerge key xs ys).take m).map sumVal ++ [sumVal (taggedMerge key xs ys)[m]] ++
        ((taggedMerge key xs ys).drop (m + 1)).map sumVal =
        ((taggedMerge key xs ys).take m ++ [(taggedMerge key xs ys)[m]] ++
          (taggedMerge key xs ys).drop (m + 1)).map sumVal := by
      simp only [List.map_append, List.map_cons, List.map_nil]
    rw [hmap, ← htake_m1, List.take_append_drop, taggedMerge_map_sumVal]
  constructor
  · intro hlt
    have hisl : isInl (taggedMerge key xs ys)[m] = true := by
      cases hval : isInl (taggedMerge key xs ys)[m]
      · rw [hval] at hb_l; simp at hb_l; omega
      · rfl
    cases htm_m : (taggedMerge key xs ys)[m] with
    | inr y => simp [htm_m, isInl] at hisl
    | inl x =>
      have hfl_lt : f.1 < xs.length := by
        have hlen_l : b.1 ≤ xs.length := by
          have := congrArg (List.countP isInl) (List.take_append_drop (m + 1) (taggedMerge key xs ys))
          rw [List.countP_append, taggedMerge_count_inl] at this
          rw [hb.1]; omega
        omega
      have hx_eq : xs[f.1]'hfl_lt = x := by
        rw [htm_m, List.drop_eq_getElem_cons hfl_lt] at hdrop_eq
        cases hy_drop : ys.drop f.2.1 with
        | nil =>
          rw [hy_drop] at hdrop_eq
          simp only [taggedMerge, List.map_cons] at hdrop_eq
          exact (Sum.inl.inj (List.cons.inj hdrop_eq).1).symm
        | cons y' yt =>
          rw [hy_drop] at hdrop_eq
          simp only [taggedMerge] at hdrop_eq
          split at hdrop_eq
          · exact absurd (List.cons.inj hdrop_eq).1 (by simp)
          · exact (Sum.inl.inj (List.cons.inj hdrop_eq).1).symm
      simp only [htm_m, isInl, isInr, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at hb_l hb_r
      refine ⟨hfl_lt, hb_l.symm, hb_r.symm, ?_⟩
      rw [hx_eq]; simpa [htm_m, sumVal] using hrecon
  · intro hge
    have hisl : isInl (taggedMerge key xs ys)[m] = false := by
      cases hval : isInl (taggedMerge key xs ys)[m]
      · rfl
      · rw [hval] at hb_l; simp at hb_l; omega
    cases htm_m : (taggedMerge key xs ys)[m] with
    | inl x => simp [htm_m, isInl] at hisl
    | inr y =>
      have hfr_lt : f.2.1 < ys.length := by
        have hlen_r : b.2.1 ≤ ys.length := by
          have := congrArg (List.countP isInr) (List.take_append_drop (m + 1) (taggedMerge key xs ys))
          rw [List.countP_append, taggedMerge_count_inr] at this
          rw [hb.2.1]; omega
        simp only [htm_m, isInr, ↓reduceIte] at hb_r; omega
      have hy_eq : ys[f.2.1]'hfr_lt = y := by
        rw [htm_m, List.drop_eq_getElem_cons hfr_lt] at hdrop_eq
        cases hx_drop : xs.drop f.1 with
        | nil =>
          rw [hx_drop] at hdrop_eq
          simp only [taggedMerge, List.map_cons] at hdrop_eq
          exact (Sum.inr.inj (List.cons.inj hdrop_eq).1).symm
        | cons x' xt =>
          rw [hx_drop] at hdrop_eq
          simp only [taggedMerge] at hdrop_eq
          split at hdrop_eq
          · exact (Sum.inr.inj (List.cons.inj hdrop_eq).1).symm
          · exact absurd (List.cons.inj hdrop_eq).1 (by simp)
      simp only [htm_m, isInl, isInr, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at hb_l hb_r
      refine ⟨hfr_lt, hb_l.symm, hb_r.symm, ?_⟩
      rw [hy_eq]; simpa [htm_m, sumVal] using hrecon

/-! ### Bool-Tagged `mergeTagged` Cursor Stepping (`Ccc` 4-byte Driftsort & Smallsort) -/

/-- Tagged stable merge of two sorted lists `L` (`false`) and `R` (`true`). -/
@[expose] def mergeTagged (key : α → Nat) : List α → List α → List (Bool × α)
  | [], R => R.map (true, ·)
  | L, [] => L.map (false, ·)
  | a :: L', b :: R' =>
    if key b < key a then (true, b) :: mergeTagged key (a :: L') R'
    else (false, a) :: mergeTagged key L' (b :: R')

@[simp] theorem mergeTagged_nil_left (R : List α) :
    mergeTagged key [] R = R.map (true, ·) := by
  cases R <;> simp [mergeTagged]

@[simp] theorem mergeTagged_nil_right (L : List α) :
    mergeTagged key L [] = L.map (false, ·) := by
  cases L <;> simp [mergeTagged]

theorem mergeTagged_cons_cons (a : α) (L' : List α) (b : α) (R' : List α) :
    mergeTagged key (a :: L') (b :: R') =
      if key b < key a then (true, b) :: mergeTagged key (a :: L') R'
      else (false, a) :: mergeTagged key L' (b :: R') := by
  simp [mergeTagged]

theorem mergeTagged_snd_eq_stableMerge (L R : List α) :
    (mergeTagged key L R).map Prod.snd = stableMerge key L R := by
  induction L generalizing R with
  | nil => cases R <;> simp [List.map_map, Function.comp_def]
  | cons a L' ihL =>
    induction R with
    | nil => simp [List.map_map, Function.comp_def]
    | cons b R' ihR =>
      rw [mergeTagged_cons_cons]
      unfold stableMerge
      split <;> simp [ihR, ihL]

theorem mergeTagged_length (L R : List α) :
    (mergeTagged key L R).length = L.length + R.length := by
  have := congrArg List.length (mergeTagged_snd_eq_stableMerge (key := key) L R)
  rwa [List.length_map, stableMerge_length] at this

theorem mergeTagged_countP_false (L R : List α) :
    (mergeTagged key L R).countP (fun p => !p.1) = L.length := by
  induction L generalizing R with
  | nil => simp [List.countP_map]
  | cons a L' ihL =>
    induction R with
    | nil => simp [List.countP_map]
    | cons b R' ihR =>
      rw [mergeTagged_cons_cons]
      split <;> simp [ihR, ihL]

theorem mergeTagged_countP_true (L R : List α) :
    (mergeTagged key L R).countP (fun p => p.1) = R.length := by
  induction L generalizing R with
  | nil => simp [List.countP_map]
  | cons a L' ihL =>
    induction R with
    | nil => simp [List.countP_map]
    | cons b R' ihR =>
      rw [mergeTagged_cons_cons]
      split <;> simp [ihR, ihL]

theorem mergeTagged_snd_perm (L R : List α) :
    ((mergeTagged key L R).map Prod.snd).Perm (L ++ R) := by
  rw [mergeTagged_snd_eq_stableMerge]
  exact stableMerge_perm L R

theorem mergeTagged_snd_sorted {L R : List α}
    (hL : SortedByKey key L) (hR : SortedByKey key R) :
    SortedByKey key ((mergeTagged key L R).map Prod.snd) := by
  rw [mergeTagged_snd_eq_stableMerge]
  exact stableMerge_sorted hL hR

theorem mergeTagged_snd_filter {L R : List α}
    (hL : SortedByKey key L) (hR : SortedByKey key R) (k : Nat) :
    ((mergeTagged key L R).map Prod.snd).filter (fun x => key x == k) =
      (L ++ R).filter (fun x => key x == k) := by
  rw [mergeTagged_snd_eq_stableMerge]
  exact stableMerge_filter hL hR k

theorem mergeTagged_snd_stable {L R : List α}
    (hL : SortedByKey key L) (hR : SortedByKey key R) :
    StableSortedByKey key (L ++ R) ((mergeTagged key L R).map Prod.snd) := by
  rw [mergeTagged_snd_eq_stableMerge]
  exact StableSortedByKey.of_stableMerge (StableSortedByKey.of_sorted hL)
    (StableSortedByKey.of_sorted hR)

theorem mergeTagged_snoc_snoc {L R : List α} {a b : α}
    (hL : SortedByKey key (L ++ [a])) (hR : SortedByKey key (R ++ [b])) :
    mergeTagged key (L ++ [a]) (R ++ [b]) =
      if key b < key a then mergeTagged key L (R ++ [b]) ++ [(false, a)]
      else mergeTagged key (L ++ [a]) R ++ [(true, b)] := by
  induction L generalizing R with
  | nil =>
    induction R with
    | nil =>
      simp only [List.nil_append, mergeTagged_cons_cons, mergeTagged_nil_left,
        mergeTagged_nil_right, List.map_cons, List.map_nil]
      split <;> rfl
    | cons r R' ihR =>
      have ⟨hr_le, hR'⟩ := SortedByKey.cons_iff.mp hR
      have hrb : key r ≤ key b := hr_le b (by simp)
      simp only [List.nil_append, List.cons_append, mergeTagged_cons_cons] at ihR ⊢
      by_cases hba : key b < key a
      · have hra : key r < key a := Nat.lt_of_le_of_lt hrb hba
        simp only [hba, hra, ↓reduceIte, ihR hR', mergeTagged_nil_left, List.map_cons,
          List.cons_append]
      · by_cases hra : key r < key a
        · simp only [hba, hra, ↓reduceIte, ihR hR', List.cons_append]
        · simp only [hba, hra, ↓reduceIte, mergeTagged_nil_left, List.map_append, List.map_cons,
            List.map_nil]
          rfl
  | cons l L' ihL =>
    have ⟨hl_le, hL'⟩ := SortedByKey.cons_iff.mp hL
    have hla : key l ≤ key a := hl_le a (by simp)
    induction R with
    | nil =>
      simp only [List.nil_append, List.cons_append, mergeTagged_cons_cons]
      have ihL' := ihL hL' hR
      simp only [List.nil_append] at ihL'
      by_cases hba : key b < key a
      · by_cases hbl : key b < key l
        · simp only [hba, hbl, ↓reduceIte, mergeTagged_nil_right, List.map_append, List.map_cons,
            List.map_nil]
          rfl
        · simp only [hba, hbl, ↓reduceIte, ihL', List.cons_append]
      · have hbl : ¬ (key b < key l) := by omega
        simp only [hba, hbl, ↓reduceIte, ihL', mergeTagged_nil_right, List.map_cons,
          List.cons_append]
    | cons r R' ihR =>
      have ⟨_, hR'⟩ := SortedByKey.cons_iff.mp hR
      simp only [List.cons_append, mergeTagged_cons_cons]
      by_cases hrl : key r < key l
      · simp only [hrl, ↓reduceIte]
        rw [← List.cons_append, ihR hR']
        split <;> rfl
      · simp only [hrl, ↓reduceIte]
        rw [← List.cons_append, ihL hL' hR]
        split <;> rfl

theorem mergeTagged_drop_eq (L R : List α) (t : Nat) (ht : t ≤ L.length + R.length) :
    let M := mergeTagged key L R
    let iL := (M.take t).countP (fun p => !p.1)
    let iR := (M.take t).countP (fun p => p.1)
    iL + iR = t ∧ iL ≤ L.length ∧ iR ≤ R.length ∧
      M.drop t = mergeTagged key (L.drop iL) (R.drop iR) := by
  induction t generalizing L R with
  | zero => simp
  | succ t ih =>
    cases L with
    | nil =>
      cases R with
      | nil => simp at ht
      | cons b R' =>
        simp only [mergeTagged_nil_left, List.map_cons, List.take_succ_cons, List.drop_succ_cons,
          List.countP_cons, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_nil]
        have ⟨h1, h2, h3, h4⟩ := ih [] R' (by simp at ht; omega)
        simp only [mergeTagged_nil_left, List.length_nil, List.drop_nil] at h1 h2 h3 h4
        refine ⟨by omega, by omega, by simp; omega, ?_⟩
        simpa [List.drop_succ_cons] using h4
    | cons a L' =>
      cases R with
      | nil =>
        simp only [mergeTagged_nil_right, List.map_cons, List.take_succ_cons, List.drop_succ_cons,
          List.countP_cons, Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.length_nil]
        have ⟨h1, h2, h3, h4⟩ := ih L' [] (by simp at ht; omega)
        simp only [mergeTagged_nil_right, List.length_nil, List.drop_nil] at h1 h2 h3 h4
        refine ⟨by omega, by simp; omega, by omega, ?_⟩
        simpa [List.drop_succ_cons] using h4
      | cons b R' =>
        rw [mergeTagged_cons_cons]
        split
        · simp only [List.take_succ_cons, List.drop_succ_cons, List.countP_cons,
            Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have ⟨h1, h2, h3, h4⟩ := ih (a :: L') R' (by simp only [List.length_cons] at ht ⊢; omega)
          refine ⟨by omega, h2, by simp; omega, ?_⟩
          simpa [List.drop_succ_cons] using h4
        · simp only [List.take_succ_cons, List.drop_succ_cons, List.countP_cons,
            Bool.not_false, Bool.false_eq_true, ↓reduceIte]
          have ⟨h1, h2, h3, h4⟩ := ih L' (b :: R') (by simp only [List.length_cons] at ht ⊢; omega)
          refine ⟨by omega, by simp; omega, h3, ?_⟩
          simpa [List.drop_succ_cons] using h4

private theorem countP_not_add_countP {β : Type} (p : β → Bool) (xs : List β) :
    xs.countP (fun x => !p x) + xs.countP p = xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => cases hp : p x <;> simp [hp] <;> omega

theorem mergeTagged_take_eq {L R : List α}
    (hL : SortedByKey key L) (hR : SortedByKey key R)
    (t : Nat) (ht : t ≤ L.length + R.length) :
    let M := mergeTagged key L R
    let jL := (M.take t).countP (fun p => !p.1)
    let jR := (M.take t).countP (fun p => p.1)
    jL + jR = t ∧ jL ≤ L.length ∧ jR ≤ R.length ∧
      M.take t = mergeTagged key (L.take jL) (R.take jR) := by
  have hlen : (mergeTagged key L R).length = L.length + R.length := mergeTagged_length L R
  have hdesc : ∀ d : Nat, d ≤ L.length + R.length →
      let t := L.length + R.length - d
      let M := mergeTagged key L R
      let jL := (M.take t).countP (fun p => !p.1)
      let jR := (M.take t).countP (fun p => p.1)
      jL + jR = t ∧ jL ≤ L.length ∧ jR ≤ R.length ∧
        M.take t = mergeTagged key (L.take jL) (R.take jR) := by
    intro d
    induction d with
    | zero =>
      intro _
      simp only [Nat.sub_zero, ← hlen, List.take_length]
      rw [mergeTagged_countP_false, mergeTagged_countP_true]
      simp [hlen]
    | succ d ih =>
      intro hd
      have ⟨hsum, hjL, hjR, htake⟩ := ih (by omega)
      let t' : Nat := L.length + R.length - d
      let t : Nat := L.length + R.length - (d + 1)
      have ht'_eq : t' = t + 1 := by omega
      let M : List (Bool × α) := mergeTagged key L R
      let jL' : Nat := (M.take t').countP (fun p => !p.1)
      let jR' : Nat := (M.take t').countP (fun p => p.1)
      change jL' + jR' = t' at hsum
      change jL' ≤ L.length at hjL
      change jR' ≤ R.length at hjR
      change M.take t' = mergeTagged key (L.take jL') (R.take jR') at htake
      have hMlen : M.length = L.length + R.length := hlen
      have ht_lt_M : t < M.length := by omega
      have hM_snoc : M.take t' = M.take t ++ [M[t]'ht_lt_M] := by
        rw [ht'_eq]; exact List.take_succ_eq_append_getElem ht_lt_M
      have hcount_f : jL' = (M.take t).countP (fun p => !p.1) +
          (if !(M[t]'ht_lt_M).1 then 1 else 0) := by
        show (M.take t').countP (fun p => !p.1) = _
        rw [hM_snoc, List.countP_append, List.countP_singleton]
      have hcount_t : jR' = (M.take t).countP (fun p => p.1) +
          (if (M[t]'ht_lt_M).1 then 1 else 0) := by
        show (M.take t').countP (fun p => p.1) = _
        rw [hM_snoc, List.countP_append, List.countP_singleton]
      by_cases hjL0 : jL' = 0
      · have hjR_pos : 0 < jR' := by omega
        have hRt : R.take jR' = R.take (jR' - 1) ++ [R[jR' - 1]'(by omega)] := by
          have := List.take_succ_eq_append_getElem (i := jR' - 1) (l := R) (by omega)
          rwa [Nat.sub_add_cancel hjR_pos] at this
        have hstep : M.take t ++ [M[t]'ht_lt_M] =
            (R.take (jR' - 1)).map (true, ·) ++ [(true, R[jR' - 1]'(by omega))] := by
          rw [← hM_snoc, htake, hjL0, List.take_zero, mergeTagged_nil_left, hRt, List.map_append,
              List.map_singleton]
        have ⟨hpref, hlast⟩ := List.append_inj hstep (by
          simp only [List.length_take, List.length_map, hMlen]; omega)
        have hMt1 : (M[t]'ht_lt_M).1 = true := by
          have := List.cons.inj hlast; rw [this.1]
        have hjL_new : (M.take t).countP (fun p => !p.1) = 0 := by simp [hMt1] at hcount_f; omega
        have hjR_new : (M.take t).countP (fun p => p.1) = jR' - 1 := by simp [hMt1] at hcount_t; omega
        change (M.take t).countP (fun p => !p.1) + (M.take t).countP (fun p => p.1) = t ∧
          (M.take t).countP (fun p => !p.1) ≤ L.length ∧
          (M.take t).countP (fun p => p.1) ≤ R.length ∧
          M.take t = mergeTagged key (L.take ((M.take t).countP (fun p => !p.1)))
            (R.take ((M.take t).countP (fun p => p.1)))
        refine ⟨by omega, by omega, by omega, ?_⟩
        rw [hjL_new, hjR_new, List.take_zero, mergeTagged_nil_left, hpref]
      · by_cases hjR0 : jR' = 0
        · have hjL_pos : 0 < jL' := by omega
          have hLt : L.take jL' = L.take (jL' - 1) ++ [L[jL' - 1]'(by omega)] := by
            have := List.take_succ_eq_append_getElem (i := jL' - 1) (l := L) (by omega)
            rwa [Nat.sub_add_cancel hjL_pos] at this
          have hstep : M.take t ++ [M[t]'ht_lt_M] =
              (L.take (jL' - 1)).map (false, ·) ++ [(false, L[jL' - 1]'(by omega))] := by
            rw [← hM_snoc, htake, hjR0, List.take_zero, mergeTagged_nil_right, hLt, List.map_append,
                List.map_singleton]
          have ⟨hpref, hlast⟩ := List.append_inj hstep (by
            simp only [List.length_take, List.length_map, hMlen]; omega)
          have hMt1 : (M[t]'ht_lt_M).1 = false := by
            have := List.cons.inj hlast; rw [this.1]
          have hjL_new : (M.take t).countP (fun p => !p.1) = jL' - 1 := by simp [hMt1] at hcount_f; omega
          have hjR_new : (M.take t).countP (fun p => p.1) = 0 := by simp [hMt1] at hcount_t; omega
          change (M.take t).countP (fun p => !p.1) + (M.take t).countP (fun p => p.1) = t ∧
            (M.take t).countP (fun p => !p.1) ≤ L.length ∧
            (M.take t).countP (fun p => p.1) ≤ R.length ∧
            M.take t = mergeTagged key (L.take ((M.take t).countP (fun p => !p.1)))
              (R.take ((M.take t).countP (fun p => p.1)))
          refine ⟨by omega, by omega, by omega, ?_⟩
          rw [hjL_new, hjR_new, List.take_zero, mergeTagged_nil_right, hpref]
        · have hjL_pos : 0 < jL' := by omega
          have hjR_pos : 0 < jR' := by omega
          have hLt : L.take jL' = L.take (jL' - 1) ++ [L[jL' - 1]'(by omega)] := by
            have := List.take_succ_eq_append_getElem (i := jL' - 1) (l := L) (by omega)
            rwa [Nat.sub_add_cancel hjL_pos] at this
          have hRt : R.take jR' = R.take (jR' - 1) ++ [R[jR' - 1]'(by omega)] := by
            have := List.take_succ_eq_append_getElem (i := jR' - 1) (l := R) (by omega)
            rwa [Nat.sub_add_cancel hjR_pos] at this
          have hLs : SortedByKey key (L.take (jL' - 1) ++ [L[jL' - 1]'(by omega)]) := by
            rw [← hLt]; exact SortedByKey.take hL jL'
          have hRs : SortedByKey key (R.take (jR' - 1) ++ [R[jR' - 1]'(by omega)]) := by
            rw [← hRt]; exact SortedByKey.take hR jR'
          have hsnoc := mergeTagged_snoc_snoc hLs hRs
          rw [← hLt, ← hRt] at hsnoc
          have hstep : M.take t ++ [M[t]'ht_lt_M] = mergeTagged key (L.take jL') (R.take jR') := by
            rw [← hM_snoc, htake]
          rw [hsnoc] at hstep
          split at hstep
          · have hlen_pref : (M.take t).length =
                (mergeTagged key (L.take (jL' - 1)) (R.take jR')).length := by
              simp only [List.length_take, mergeTagged_length, hMlen]; omega
            have ⟨hpref, hlast⟩ := List.append_inj hstep hlen_pref
            have hMt1 : (M[t]'ht_lt_M).1 = false := by
              have := List.cons.inj hlast; rw [this.1]
            have hjL_new : (M.take t).countP (fun p => !p.1) = jL' - 1 := by simp [hMt1] at hcount_f; omega
            have hjR_new : (M.take t).countP (fun p => p.1) = jR' := by simp [hMt1] at hcount_t; omega
            change (M.take t).countP (fun p => !p.1) + (M.take t).countP (fun p => p.1) = t ∧
              (M.take t).countP (fun p => !p.1) ≤ L.length ∧
              (M.take t).countP (fun p => p.1) ≤ R.length ∧
              M.take t = mergeTagged key (L.take ((M.take t).countP (fun p => !p.1)))
                (R.take ((M.take t).countP (fun p => p.1)))
            refine ⟨by omega, by omega, by omega, ?_⟩
            rw [hjL_new, hjR_new, hpref]
          · have hlen_pref : (M.take t).length =
                (mergeTagged key (L.take jL') (R.take (jR' - 1))).length := by
              simp only [List.length_take, mergeTagged_length, hMlen]; omega
            have ⟨hpref, hlast⟩ := List.append_inj hstep hlen_pref
            have hMt1 : (M[t]'ht_lt_M).1 = true := by
              have := List.cons.inj hlast; rw [this.1]
            have hjL_new : (M.take t).countP (fun p => !p.1) = jL' := by simp [hMt1] at hcount_f; omega
            have hjR_new : (M.take t).countP (fun p => p.1) = jR' - 1 := by simp [hMt1] at hcount_t; omega
            change (M.take t).countP (fun p => !p.1) + (M.take t).countP (fun p => p.1) = t ∧
              (M.take t).countP (fun p => !p.1) ≤ L.length ∧
              (M.take t).countP (fun p => p.1) ≤ R.length ∧
              M.take t = mergeTagged key (L.take ((M.take t).countP (fun p => !p.1)))
                (R.take ((M.take t).countP (fun p => p.1)))
            refine ⟨by omega, by omega, by omega, ?_⟩
            rw [hjL_new, hjR_new, hpref]
  have := hdesc (L.length + R.length - t) (by omega)
  have hsub : L.length + R.length - (L.length + R.length - t) = t := by omega
  simpa only [hsub] using this

theorem mergeTagged_fwd_step (L R : List α) (t : Nat)
    (hiL : ((mergeTagged key L R).take t).countP (fun p => !p.1) < L.length)
    (hiR : ((mergeTagged key L R).take t).countP (fun p => p.1) < R.length) :
    let M := mergeTagged key L R
    let iL := (M.take t).countP (fun p => !p.1)
    let iR := (M.take t).countP (fun p => p.1)
    have ht : t < M.length := by
      have hlen : M.length = L.length + R.length := mergeTagged_length L R
      have hsum : iL + iR = (M.take t).length := countP_not_add_countP (fun p : Bool × α => p.1) (M.take t)
      rw [List.length_take] at hsum
      change iL < L.length at hiL
      change iR < R.length at hiR
      omega
    M[t]'ht = (if key (R[iR]'hiR) < key (L[iL]'hiL) then (true, R[iR]'hiR) else (false, L[iL]'hiL)) ∧
    (M.take (t + 1)).countP (fun p => !p.1) = iL + (if key (R[iR]'hiR) < key (L[iL]'hiL) then 0 else 1) ∧
    (M.take (t + 1)).countP (fun p => p.1) = iR + (if key (R[iR]'hiR) < key (L[iL]'hiL) then 1 else 0) := by
  intro M iL iR ht
  have hlen : M.length = L.length + R.length := mergeTagged_length L R
  have ⟨_, _, _, hdrop⟩ := mergeTagged_drop_eq (key := key) L R t (by omega)
  change M.drop t = mergeTagged key (L.drop iL) (R.drop iR) at hdrop
  have hL_drop : L.drop iL = L[iL]'hiL :: L.drop (iL + 1) := List.drop_eq_getElem_cons hiL
  have hR_drop : R.drop iR = R[iR]'hiR :: R.drop (iR + 1) := List.drop_eq_getElem_cons hiR
  have hM_drop : M.drop t = M[t]'ht :: M.drop (t + 1) := List.drop_eq_getElem_cons ht
  rw [hM_drop, hL_drop, hR_drop, mergeTagged_cons_cons] at hdrop
  have hMt : M[t]'ht =
      if key (R[iR]'hiR) < key (L[iL]'hiL) then (true, R[iR]'hiR) else (false, L[iL]'hiL) := by
    by_cases hcmp : key (R[iR]'hiR) < key (L[iL]'hiL)
    · simp only [hcmp, ↓reduceIte] at hdrop ⊢
      exact (List.cons.inj hdrop).1
    · simp only [hcmp, ↓reduceIte] at hdrop ⊢
      exact (List.cons.inj hdrop).1
  refine ⟨hMt, ?_, ?_⟩
  · rw [List.take_succ_eq_append_getElem ht, List.countP_append, List.countP_singleton, hMt]
    split <;> simp [iL]
  · rw [List.take_succ_eq_append_getElem ht, List.countP_append, List.countP_singleton, hMt]
    split <;> simp [iR]

theorem mergeTagged_bwd_step {L R : List α}
    (hL : SortedByKey key L) (hR : SortedByKey key R)
    (t : Nat) (ht : t ≤ L.length + R.length)
    (hjL : 0 < ((mergeTagged key L R).take t).countP (fun p => !p.1))
    (hjR : 0 < ((mergeTagged key L R).take t).countP (fun p => p.1)) :
    let M := mergeTagged key L R
    let jL := (M.take t).countP (fun p => !p.1)
    let jR := (M.take t).countP (fun p => p.1)
    have hsum : jL + jR = t := (mergeTagged_take_eq hL hR t ht).1
    have hjL_le : jL ≤ L.length := (mergeTagged_take_eq hL hR t ht).2.1
    have hjR_le : jR ≤ R.length := (mergeTagged_take_eq hL hR t ht).2.2.1
    have hjL_pos : 0 < jL := hjL
    have hjR_pos : 0 < jR := hjR
    have ht_pos : 0 < t := by omega
    have htm : t - 1 < M.length := by
      have hlen : M.length = L.length + R.length := mergeTagged_length L R
      omega
    M[t - 1]'htm =
      (if key (R[jR - 1]'(by omega)) < key (L[jL - 1]'(by omega))
       then (false, L[jL - 1]'(by omega)) else (true, R[jR - 1]'(by omega))) ∧
    (M.take (t - 1)).countP (fun p => !p.1) =
      jL - (if key (R[jR - 1]'(by omega)) < key (L[jL - 1]'(by omega)) then 1 else 0) ∧
    (M.take (t - 1)).countP (fun p => p.1) =
      jR - (if key (R[jR - 1]'(by omega)) < key (L[jL - 1]'(by omega)) then 0 else 1) := by
  intro M jL jR hsum hjL_le hjR_le hjL_pos hjR_pos ht_pos htm
  have htake : M.take t = mergeTagged key (L.take jL) (R.take jR) :=
    (mergeTagged_take_eq hL hR t ht).2.2.2
  have hM_snoc : M.take t = M.take (t - 1) ++ [M[t - 1]'htm] := by
    have := List.take_succ_eq_append_getElem htm
    rwa [Nat.sub_add_cancel ht_pos] at this
  have hLt : L.take jL = L.take (jL - 1) ++ [L[jL - 1]'(by omega)] := by
    have := List.take_succ_eq_append_getElem (i := jL - 1) (l := L) (by omega)
    rwa [Nat.sub_add_cancel hjL_pos] at this
  have hRt : R.take jR = R.take (jR - 1) ++ [R[jR - 1]'(by omega)] := by
    have := List.take_succ_eq_append_getElem (i := jR - 1) (l := R) (by omega)
    rwa [Nat.sub_add_cancel hjR_pos] at this
  have hLs : SortedByKey key (L.take (jL - 1) ++ [L[jL - 1]'(by omega)]) := by
    rw [← hLt]; exact SortedByKey.take hL jL
  have hRs : SortedByKey key (R.take (jR - 1) ++ [R[jR - 1]'(by omega)]) := by
    rw [← hRt]; exact SortedByKey.take hR jR
  have hsnoc := mergeTagged_snoc_snoc hLs hRs
  rw [← hLt, ← hRt] at hsnoc
  rw [hM_snoc, hsnoc] at htake
  have hMlen : M.length = L.length + R.length := mergeTagged_length L R
  have hMt : M[t - 1]'htm =
      if key (R[jR - 1]'(by omega)) < key (L[jL - 1]'(by omega))
      then (false, L[jL - 1]'(by omega)) else (true, R[jR - 1]'(by omega)) := by
    by_cases hcmp : key (R[jR - 1]'(by omega)) < key (L[jL - 1]'(by omega))
    · simp only [hcmp, ↓reduceIte] at htake ⊢
      have hlen_p : (M.take (t - 1)).length =
          (mergeTagged key (L.take (jL - 1)) (R.take jR)).length := by
        simp only [List.length_take, mergeTagged_length, hMlen]; omega
      exact (List.cons.inj (List.append_inj htake hlen_p).2).1
    · simp only [hcmp, ↓reduceIte] at htake ⊢
      have hlen_p : (M.take (t - 1)).length =
          (mergeTagged key (L.take jL) (R.take (jR - 1))).length := by
        simp only [List.length_take, mergeTagged_length, hMlen]; omega
      exact (List.cons.inj (List.append_inj htake hlen_p).2).1
  have hcf : jL = (M.take (t - 1)).countP (fun p => !p.1) + (if !(M[t - 1]'htm).1 then 1 else 0) := by
    show (M.take t).countP (fun p => !p.1) = _
    rw [hM_snoc, List.countP_append, List.countP_singleton]
  have hct : jR = (M.take (t - 1)).countP (fun p => p.1) + (if (M[t - 1]'htm).1 then 1 else 0) := by
    show (M.take t).countP (fun p => p.1) = _
    rw [hM_snoc, List.countP_append, List.countP_singleton]
  refine ⟨hMt, ?_, ?_⟩
  · rw [hMt] at hcf; split at hcf <;> simp at hcf <;> split <;> omega
  · rw [hMt] at hct; split at hct <;> simp at hct <;> split <;> omega

theorem mergeTagged_biMerge_odd {L R : List α}
    (hL : SortedByKey key L) (hR : SortedByKey key R)
    (mid : Nat) (hodd : L.length + R.length = 2 * mid + 1) :
    let M := mergeTagged key L R
    let iL := (M.take mid).countP (fun p => !p.1)
    let iR := (M.take mid).countP (fun p => p.1)
    let jL := (M.take (mid + 1)).countP (fun p => !p.1)
    let jR := (M.take (mid + 1)).countP (fun p => p.1)
    have hmid_lt : mid < M.length := by rw [mergeTagged_length]; omega
    (iL < jL ∧ jL = iL + 1 ∧ jR = iR ∧
      ∃ (hiL : iL < L.length), (M[mid]'hmid_lt).2 = L[iL]'hiL) ∨
    (iL = jL ∧ jR = iR + 1 ∧
      ∃ (hiR : iR < R.length), (M[mid]'hmid_lt).2 = R[iR]'hiR) := by
  intro M iL iR jL jR hmid_lt
  have hM_snoc : M.take (mid + 1) = M.take mid ++ [M[mid]'hmid_lt] :=
    List.take_succ_eq_append_getElem hmid_lt
  have hjL_eq : jL = iL + (if !(M[mid]'hmid_lt).1 then 1 else 0) := by
    show (M.take (mid + 1)).countP (fun p => !p.1) = _
    rw [hM_snoc, List.countP_append, List.countP_singleton]
  have hjR_eq : jR = iR + (if (M[mid]'hmid_lt).1 then 1 else 0) := by
    show (M.take (mid + 1)).countP (fun p => p.1) = _
    rw [hM_snoc, List.countP_append, List.countP_singleton]
  have ⟨_, hiL_le, hiR_le, hdrop⟩ := mergeTagged_drop_eq (key := key) L R mid (by omega)
  have ⟨_, hjL_le, hjR_le, _⟩ := mergeTagged_take_eq hL hR (mid + 1) (by omega)
  change iL ≤ L.length at hiL_le
  change iR ≤ R.length at hiR_le
  change jL ≤ L.length at hjL_le
  change jR ≤ R.length at hjR_le
  change M.drop mid = mergeTagged key (L.drop iL) (R.drop iR) at hdrop
  have hM_drop : M.drop mid = M[mid]'hmid_lt :: M.drop (mid + 1) :=
    List.drop_eq_getElem_cons hmid_lt
  cases hb : (M[mid]'hmid_lt).1
  · left
    have h1 : jL = iL + 1 := by simp [hb] at hjL_eq; exact hjL_eq
    have h2 : jR = iR := by simp [hb] at hjR_eq; exact hjR_eq
    have hiL_lt : iL < L.length := by omega
    refine ⟨by omega, h1, h2, hiL_lt, ?_⟩
    rw [hM_drop, List.drop_eq_getElem_cons hiL_lt] at hdrop
    cases hRd : R.drop iR with
    | nil =>
      rw [hRd, mergeTagged_nil_right, List.map_cons] at hdrop
      exact congrArg Prod.snd (List.cons.inj hdrop).1
    | cons r R' =>
      rw [hRd, mergeTagged_cons_cons] at hdrop
      split at hdrop
      · have := congrArg Prod.fst (List.cons.inj hdrop).1
        simp [hb] at this
      · exact congrArg Prod.snd (List.cons.inj hdrop).1
  · right
    have h1 : jL = iL := by simp [hb] at hjL_eq; exact hjL_eq
    have h2 : jR = iR + 1 := by simp [hb] at hjR_eq; exact hjR_eq
    have hiR_lt : iR < R.length := by omega
    refine ⟨h1.symm, h2, hiR_lt, ?_⟩
    rw [hM_drop, List.drop_eq_getElem_cons hiR_lt] at hdrop
    cases hLd : L.drop iL with
    | nil =>
      rw [hLd, mergeTagged_nil_left, List.map_cons] at hdrop
      exact congrArg Prod.snd (List.cons.inj hdrop).1
    | cons l L' =>
      rw [hLd, mergeTagged_cons_cons] at hdrop
      split at hdrop
      · exact congrArg Prod.snd (List.cons.inj hdrop).1
      · have := congrArg Prod.fst (List.cons.inj hdrop).1
        simp [hb] at this

/-! ## 6. Partition Filter Helpers & Double-Ended Scratch Buffer (`SortPartBuf`) -/

/-- Elements with key strictly less than `pk`. -/
@[expose] def sortFilterLt (key : α → Nat) (pk : Nat) (ws : List α) : List α :=
  ws.filter (fun w => decide (key w < pk))

/-- Elements with key greater than or equal to `pk`. -/
@[expose] def sortFilterGe (key : α → Nat) (pk : Nat) (ws : List α) : List α :=
  ws.filter (fun w => decide (pk ≤ key w))

/-- Elements with key less than or equal to `pk`. -/
@[expose] def sortFilterLe (key : α → Nat) (pk : Nat) (ws : List α) : List α :=
  ws.filter (fun w => decide (key w ≤ pk))

/-- Elements with key strictly greater than `pk`. -/
@[expose] def sortFilterGt (key : α → Nat) (pk : Nat) (ws : List α) : List α :=
  ws.filter (fun w => decide (pk < key w))

theorem sortFilterLt_ge_len (pk : Nat) (ws : List α) :
    (sortFilterLt key pk ws).length + (sortFilterGe key pk ws).length = ws.length := by
  induction ws with
  | nil => simp [sortFilterLt, sortFilterGe]
  | cons w t ih =>
    by_cases h : key w < pk
    · have h1 : decide (key w < pk) = true := decide_eq_true h
      have h2 : decide (pk ≤ key w) = false := decide_eq_false (by omega)
      simp only [sortFilterLt, sortFilterGe, List.filter_cons, h1, h2, Bool.false_eq_true,
        ↓reduceIte, List.length_cons] at ih ⊢
      omega
    · have h1 : decide (key w < pk) = false := decide_eq_false h
      have h2 : decide (pk ≤ key w) = true := decide_eq_true (by omega)
      simp only [sortFilterLt, sortFilterGe, List.filter_cons, h1, h2, Bool.false_eq_true,
        ↓reduceIte, List.length_cons] at ih ⊢
      omega

theorem sortFilterLe_gt_len (pk : Nat) (ws : List α) :
    (sortFilterLe key pk ws).length + (sortFilterGt key pk ws).length = ws.length := by
  induction ws with
  | nil => simp [sortFilterLe, sortFilterGt]
  | cons w t ih =>
    by_cases h : key w ≤ pk
    · have h1 : decide (key w ≤ pk) = true := decide_eq_true h
      have h2 : decide (pk < key w) = false := decide_eq_false (by omega)
      simp only [sortFilterLe, sortFilterGt, List.filter_cons, h1, h2, Bool.false_eq_true,
        ↓reduceIte, List.length_cons] at ih ⊢
      omega
    · have h1 : decide (key w ≤ pk) = false := decide_eq_false h
      have h2 : decide (pk < key w) = true := decide_eq_true (by omega)
      simp only [sortFilterLe, sortFilterGt, List.filter_cons, h1, h2, Bool.false_eq_true,
        ↓reduceIte, List.length_cons] at ih ⊢
      omega

theorem sortFilterGe_pos_of_mem {pk : Nat} {ws : List α} {w : α}
    (hmem : w ∈ ws) (hge : pk ≤ key w) : 1 ≤ (sortFilterGe key pk ws).length :=
  List.length_pos_of_mem (List.mem_filter.mpr ⟨hmem, decide_eq_true hge⟩)

theorem sortFilterLe_pos_of_mem {pk : Nat} {ws : List α} {w : α}
    (hmem : w ∈ ws) (hle : key w ≤ pk) : 1 ≤ (sortFilterLe key pk ws).length :=
  List.length_pos_of_mem (List.mem_filter.mpr ⟨hmem, decide_eq_true hle⟩)

theorem sortFilterLt_nil_imp_ge_eq {pk : Nat} {ws : List α}
    (h0 : (sortFilterLt key pk ws).length = 0) :
    sortFilterLt key pk ws = [] ∧ sortFilterGe key pk ws = ws ∧ ∀ w ∈ ws, pk ≤ key w := by
  have hnil : sortFilterLt key pk ws = [] := List.eq_nil_of_length_eq_zero h0
  have hall : ∀ w ∈ ws, pk ≤ key w := by
    intro w hw
    have hnf := (List.filter_eq_nil_iff.mp hnil) w hw
    simp only [decide_eq_true_eq] at hnf
    omega
  have hge : sortFilterGe key pk ws = ws :=
    List.filter_eq_self.mpr fun w hw => decide_eq_true (hall w hw)
  exact ⟨hnil, hge, hall⟩

theorem sortFilterLe_eq_self_of_gt_nil {pk : Nat} {ws : List α}
    (h : sortFilterGt key pk ws = []) :
    sortFilterLe key pk ws = ws := by
  refine List.filter_eq_self.mpr fun w hw => ?_
  have hnf := (List.filter_eq_nil_iff.mp h) w hw
  simp only [decide_eq_true_eq] at hnf
  exact decide_eq_true (by omega)

theorem sortFilterLt_map {β : Type} (f : β → α) (pk : Nat) (ws : List β) :
    (sortFilterLt (fun b => key (f b)) pk ws).map f =
      (ws.map f).filter (fun e => decide (key e < pk)) := by
  induction ws with
  | nil => rfl
  | cons w t ih =>
    by_cases h : key (f w) < pk <;> simp [sortFilterLt, h] at ih ⊢ <;> exact ih

theorem sortFilterGe_map {β : Type} (f : β → α) (pk : Nat) (ws : List β) :
    (sortFilterGe (fun b => key (f b)) pk ws).map f =
      (ws.map f).filter (fun e => decide (pk ≤ key e)) := by
  induction ws with
  | nil => rfl
  | cons w t ih =>
    by_cases h : pk ≤ key (f w) <;> simp [sortFilterGe, h] at ih ⊢ <;> exact ih

theorem sortFilterLe_map {β : Type} (f : β → α) (pk : Nat) (ws : List β) :
    (sortFilterLe (fun b => key (f b)) pk ws).map f =
      (ws.map f).filter (fun e => decide (key e ≤ pk)) := by
  induction ws with
  | nil => rfl
  | cons w t ih =>
    by_cases h : key (f w) ≤ pk <;> simp [sortFilterLe, h] at ih ⊢ <;> exact ih

theorem sortFilterGt_map {β : Type} (f : β → α) (pk : Nat) (ws : List β) :
    (sortFilterGt (fun b => key (f b)) pk ws).map f =
      (ws.map f).filter (fun e => decide (pk < key e)) := by
  induction ws with
  | nil => rfl
  | cons w t ih =>
    by_cases h : pk < key (f w) <;> simp [sortFilterGt, h] at ih ⊢ <;> exact ih

theorem sortFilterLt_take_succ {ws : List α} {pk i : Nat} (hi : i < ws.length) :
    sortFilterLt key pk (ws.take (i + 1)) =
      if decide (key ws[i] < pk)
      then sortFilterLt key pk (ws.take i) ++ [ws[i]]
      else sortFilterLt key pk (ws.take i) := by
  rw [List.take_succ_eq_append_getElem hi]
  simp only [sortFilterLt, List.filter_append, List.filter_cons, List.filter_nil]
  split <;> simp

theorem sortFilterGe_take_succ {ws : List α} {pk i : Nat} (hi : i < ws.length) :
    sortFilterGe key pk (ws.take (i + 1)) =
      if decide (key ws[i] < pk)
      then sortFilterGe key pk (ws.take i)
      else sortFilterGe key pk (ws.take i) ++ [ws[i]] := by
  rw [List.take_succ_eq_append_getElem hi]
  simp only [sortFilterGe, List.filter_append, List.filter_cons, List.filter_nil]
  by_cases h : key ws[i] < pk
  · have h1 : decide (key ws[i] < pk) = true := decide_eq_true h
    have h2 : decide (pk ≤ key ws[i]) = false := decide_eq_false (by omega)
    simp [h1, h2]
  · have h1 : decide (key ws[i] < pk) = false := decide_eq_false h
    have h2 : decide (pk ≤ key ws[i]) = true := decide_eq_true (by omega)
    simp [h1, h2]

theorem sortFilterLe_take_succ {ws : List α} {pk i : Nat} (hi : i < ws.length) :
    sortFilterLe key pk (ws.take (i + 1)) =
      if decide (key ws[i] ≤ pk)
      then sortFilterLe key pk (ws.take i) ++ [ws[i]]
      else sortFilterLe key pk (ws.take i) := by
  rw [List.take_succ_eq_append_getElem hi]
  simp only [sortFilterLe, List.filter_append, List.filter_cons, List.filter_nil]
  split <;> simp

theorem sortFilterGt_take_succ {ws : List α} {pk i : Nat} (hi : i < ws.length) :
    sortFilterGt key pk (ws.take (i + 1)) =
      if decide (key ws[i] ≤ pk)
      then sortFilterGt key pk (ws.take i)
      else sortFilterGt key pk (ws.take i) ++ [ws[i]] := by
  rw [List.take_succ_eq_append_getElem hi]
  simp only [sortFilterGt, List.filter_append, List.filter_cons, List.filter_nil]
  by_cases h : key ws[i] ≤ pk
  · have h1 : decide (key ws[i] ≤ pk) = true := decide_eq_true h
    have h2 : decide (pk < key ws[i]) = false := decide_eq_false (by omega)
    simp [h1, h2]
  · have h1 : decide (key ws[i] ≤ pk) = false := decide_eq_false h
    have h2 : decide (pk < key ws[i]) = true := decide_eq_true (by omega)
    simp [h1, h2]

/-- Scratch-buffer partition invariant: `scBuf[0 .. leftWs.length) = leftWs` in forward order and
    `scBuf[len - rightWs.length .. len) = rightWs.reverse` in reverse order. -/
@[expose] def SortPartBuf (scBuf : List α) (len : Nat) (leftWs rightWs : List α) : Prop :=
  len ≤ scBuf.length ∧
  leftWs.length + rightWs.length ≤ len ∧
  scBuf.take leftWs.length = leftWs ∧
  (scBuf.drop (len - rightWs.length)).take rightWs.length = rightWs.reverse

theorem SortPartBuf.init {scBuf : List α} {len : Nat} (hle : len ≤ scBuf.length) :
    SortPartBuf scBuf len [] [] :=
  ⟨hle, by simp, rfl, rfl⟩

theorem SortPartBuf.pushLeft {scBuf leftWs rightWs : List α} {len : Nat}
    (h : SortPartBuf scBuf len leftWs rightWs) (hlt : leftWs.length + rightWs.length < len)
    (w : α) :
    SortPartBuf (scBuf.set leftWs.length w) len (leftWs ++ [w]) rightWs := by
  rcases h with ⟨hsc, _, htake, hdrop⟩
  refine ⟨by simpa using hsc, by simp; omega, ?_, ?_⟩
  · apply List.ext_getElem (by simp; omega)
    intro j hj _
    simp only [List.length_take, List.length_set, List.length_append, List.length_singleton] at hj
    simp only [List.getElem_take]
    by_cases hjl : j < leftWs.length
    · rw [List.getElem_set_ne (by omega), List.getElem_append_left hjl]
      have hg := congrArg (fun xs : List α => xs[j]?) htake
      simp [hjl, show j < scBuf.length by omega] at hg
      exact hg
    · have hjeq : j = leftWs.length := by omega
      subst hjeq
      rw [List.getElem_set_self, List.getElem_append_right (Nat.le_refl _)]
      simp
  · apply List.ext_getElem (by simp; omega)
    intro j hj _
    simp only [List.length_take, List.length_drop, List.length_set] at hj
    simp only [List.getElem_take, List.getElem_drop]
    rw [List.getElem_set_ne (by omega)]
    have hg := congrArg (fun xs : List α => xs[j]?) hdrop
    have hjr : j < rightWs.length := by omega
    simp [List.getElem?_drop, hjr,
      show len - rightWs.length + j < scBuf.length by omega] at hg
    simpa [List.getElem_reverse] using hg

theorem SortPartBuf.pushRight {scBuf leftWs rightWs : List α} {len : Nat}
    (h : SortPartBuf scBuf len leftWs rightWs) (hlt : leftWs.length + rightWs.length < len)
    (w : α) :
    SortPartBuf (scBuf.set (len - 1 - rightWs.length) w) len leftWs (rightWs ++ [w]) := by
  rcases h with ⟨hsc, _, htake, hdrop⟩
  refine ⟨by simpa using hsc, by simp; omega, ?_, ?_⟩
  · apply List.ext_getElem (by simp; omega)
    intro j hj _
    simp only [List.length_take, List.length_set] at hj
    simp only [List.getElem_take]
    rw [List.getElem_set_ne (by omega)]
    have hg := congrArg (fun xs : List α => xs[j]?) htake
    have hjl : j < leftWs.length := by omega
    simp [hjl, show j < scBuf.length by omega] at hg
    exact hg
  · apply List.ext_getElem (by simp; omega)
    intro j hj _
    simp only [List.length_take, List.length_drop, List.length_set, List.length_append,
      List.length_singleton] at hj
    simp only [List.getElem_take, List.getElem_drop, List.reverse_append, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.singleton_append]
    cases j with
    | zero =>
      simp only [Nat.add_zero, List.getElem_cons_zero]
      have hidx : len - (rightWs ++ [w]).length = len - 1 - rightWs.length := by simp; omega
      simp only [hidx, List.getElem_set_self]
    | succ j =>
      simp only [List.getElem_cons_succ]
      have hidx : len - (rightWs ++ [w]).length + (j + 1) = len - rightWs.length + j := by
        simp; omega
      simp only [hidx]
      rw [List.getElem_set_ne (by omega)]
      have hg := congrArg (fun xs : List α => xs[j]?) hdrop
      have hjr : j < rightWs.length := by omega
      simp [List.getElem?_drop, hjr,
        show len - rightWs.length + j < scBuf.length by omega] at hg
      simpa [List.getElem_reverse] using hg

theorem SortPartBuf.step {scBuf leftWs rightWs : List α} {len : Nat}
    (h : SortPartBuf scBuf len leftWs rightWs) (hlt : leftWs.length + rightWs.length < len)
    (goLeft : Bool) (w : α) :
    SortPartBuf
      (scBuf.set (if goLeft then leftWs.length else len - 1 - rightWs.length) w)
      len
      (if goLeft then leftWs ++ [w] else leftWs)
      (if goLeft then rightWs else rightWs ++ [w]) := by
  cases goLeft with
  | true => exact h.pushLeft hlt w
  | false => exact h.pushRight hlt w

end SortedLemmas

/-! ## 7. List Splicing, Run-Word Encoding, Run-Stack Invariants & Arithmetic Bounds -/

theorem drift_list_take_set_eq_append {α : Type} (xs : List α) (k : Nat) (x : α)
    (hk : k < xs.length) :
    (xs.set k x).take (k + 1) = xs.take k ++ [x] := by
  apply List.ext_getElem (by simp; omega)
  intro i hi _
  simp only [List.length_take, List.length_set] at hi
  by_cases hik : i < k
  · simp [List.getElem_take, List.getElem_set_ne (by omega : k ≠ i),
      List.getElem_append_left (by simp; omega : i < (xs.take k).length)]
  · have heq : i = k := by omega
    subst i
    simp [List.getElem_take, List.getElem_set_self,
      List.getElem_append_right (by simp; omega : (xs.take k).length ≤ k),
      Nat.min_eq_left (by omega : k ≤ xs.length)]

theorem drift_list_drop_set_lt {α : Type} (xs : List α) (k d : Nat) (x : α) (h : k < d) :
    (xs.set k x).drop d = xs.drop d := by
  apply List.ext_getElem (by simp)
  intro i hi _
  simp [List.getElem_drop, List.getElem_set_ne (by omega : k ≠ d + i)]

theorem drift_list_take_set_ge {α : Type} (xs : List α) (k d : Nat) (x : α) (h : d ≤ k) :
    (xs.set k x).take d = xs.take d := by
  apply List.ext_getElem (by simp)
  intro i hi _
  simp only [List.length_take, List.length_set] at hi
  simp [List.getElem_take, List.getElem_set_ne (by omega : k ≠ i)]

theorem drift_list_drop_set_eq_cons {α : Type} (xs : List α) (k : Nat) (x : α)
    (hk : k < xs.length) :
    (xs.set k x).drop k = x :: xs.drop (k + 1) := by
  apply List.ext_getElem (by simp; omega)
  intro i hi _
  cases i with
  | zero => simp [List.getElem_drop, List.getElem_set_self]
  | succ i' =>
    simp [List.getElem_drop, List.getElem_set_ne (by omega : k ≠ k + (i' + 1)), Nat.add_assoc,
      Nat.add_comm 1 i']

theorem drift_list_drop_take_split {α : Type} (xs : List α) (p a b : Nat) :
    (xs.drop p).take (a + b) = (xs.drop p).take a ++ (xs.drop (p + a)).take b := by
  rw [← List.take_append_drop a ((xs.drop p).take (a + b)), List.take_take,
      Nat.min_eq_left (by omega), List.drop_take, List.drop_drop]
  have h1 : a + b - a = b := by omega
  rw [h1]

theorem drift_list_splice_drop_take {α : Type} (xs seg : List α) (p n : Nat)
    (hp : p + n ≤ xs.length) (hseg : seg.length = n) :
    let ys := xs.take p ++ seg ++ xs.drop (p + n)
    ys.length = xs.length ∧
    ys.take p = xs.take p ∧
    (ys.drop p).take n = seg ∧
    ys.drop (p + n) = xs.drop (p + n) := by
  intro ys
  have htlen : (xs.take p).length = p := by simp; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [ys, List.length_append, htlen, hseg]; omega
  · simp [ys, List.append_assoc, htlen]
  · simp only [ys, List.append_assoc]
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
        show p - (xs.take p).length = 0 by omega, List.drop_zero,
        List.take_append_of_le_length (by omega), ← hseg, List.take_length]
  · simp only [ys]
    have hl : (xs.take p ++ seg).length = p + n := by simp [htlen, hseg]
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
        show p + n - (xs.take p ++ seg).length = 0 by omega, List.drop_zero]

/-- Packed 64-bit `DriftRun` word: `(runLen <<< 1) ||| (if sorted then 1 else 0)`. -/
@[expose] def driftRunWord (runLen : Nat) (sorted : Bool) : BitVec 64 :=
  BitVec.ofNat 64 (2 * runLen + if sorted then 1 else 0)

theorem driftRunWord_lsr1 {rLen : Nat} {rSorted : Bool} (h : rLen < 2 ^ 63) :
    driftRunWord rLen rSorted >>> 1 = BitVec.ofNat 64 rLen := by
  apply BitVec.eq_of_toNat_eq
  simp only [driftRunWord, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  cases rSorted <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] <;> omega

theorem driftRunWord_lsb {rLen : Nat} {rSorted : Bool} :
    ((driftRunWord rLen rSorted).truncate 32).getLsbD 0 = rSorted := by
  simp only [driftRunWord, BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat,
    show (0 : Nat) < 32 by omega, show (0 : Nat) < 64 by omega, decide_true, Bool.true_and]
  cases rSorted <;> simp [Nat.testBit_zero]

theorem driftRunWord_lsb64 {rLen : Nat} {rSorted : Bool} :
    (driftRunWord rLen rSorted).getLsbD 0 = rSorted := by
  simp only [driftRunWord, BitVec.getLsbD_ofNat, show (0 : Nat) < 64 by omega, decide_true,
    Bool.true_and]
  cases rSorted <;> simp [Nat.testBit_zero]

theorem driftRunWord_bit0 {rLen : Nat} {rSorted : Bool} :
    ((driftRunWord rLen rSorted >>> (0 : Nat)) &&& 1#64 == 0#64) = !rSorted := by
  have h : (driftRunWord rLen rSorted &&& 1#64) = if rSorted then 1#64 else 0#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [driftRunWord, BitVec.toNat_and, BitVec.toNat_ofNat]
    cases rSorted <;> simp <;> omega
  simp only [BitVec.ushiftRight_zero, h]
  cases rSorted <;> decide

theorem driftRunWord_orr_and1 {lLen rLen : Nat} {lS rS : Bool} :
    (BitVec.setWidth 64
      ((driftRunWord lLen lS).truncate 32 ||| (driftRunWord rLen rS).truncate 32) &&& 1#64) =
      if (lS || rS) then 1#64 else 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  by_cases hi : i = 0
  · subst hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
      BitVec.truncate, show (0 : Nat) < 32 by omega, decide_true, Bool.true_and,
      driftRunWord_lsb64]
    cases lS <;> cases rS <;> decide
  · cases lS <;> cases rS <;> simp [hi]

theorem driftRunWord_make_true {rLen : Nat} (h : rLen < 2 ^ 63) :
    (1#64 ||| (BitVec.ofNat 64 rLen <<< 1)) = driftRunWord rLen true := by
  apply BitVec.eq_of_toNat_eq
  simp only [driftRunWord, ↓reduceIte, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : rLen < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : rLen * 2 ^ 1 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 2 * rLen + 1 < 2 ^ 64)]
  apply Nat.eq_of_testBit_eq; intro i
  cases i with
  | zero => simp [Nat.testBit_zero]
  | succ i =>
    rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
    have h0 : (1 : Nat) / 2 = 0 := rfl
    have h2 : rLen * 2 ^ 1 / 2 = rLen := by omega
    have h3 : (2 * rLen + 1) / 2 = rLen := by omega
    rw [h0, h2, h3, Nat.zero_testBit, Bool.false_or]

theorem driftRunWord_make_false {rLen : Nat} (h : rLen < 2 ^ 63) :
    (BitVec.ofNat 64 rLen <<< 1) = driftRunWord rLen false := by
  apply BitVec.eq_of_toNat_eq
  simp only [driftRunWord, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_shiftLeft,
    BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : rLen < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : rLen * 2 ^ 1 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 2 * rLen + 0 < 2 ^ 64)]
  omega

/-- Sum of run lengths in a run stack. -/
@[expose] def runsTotal (stk : List (Nat × Bool)) : Nat :=
  (stk.map Prod.fst).sum

@[simp] theorem runsTotal_nil : runsTotal [] = 0 := rfl

@[simp] theorem runsTotal_cons (r : Nat × Bool) (rest : List (Nat × Bool)) :
    runsTotal (r :: rest) = r.1 + runsTotal rest := rfl

theorem runsTotal_append (a b : List (Nat × Bool)) :
    runsTotal (a ++ b) = runsTotal a + runsTotal b := by
  simp [runsTotal, List.map_append, List.sum_append]

/-- Contiguous run-stack semantic invariant relating current slice `ws` to initial slice `ws0`
    under projection `proj : Raw → Elem` and key `key : Elem → Nat`. -/
@[expose] def DriftRunsMatch {Raw Elem : Type} (proj : Raw → Elem) (key : Elem → Nat)
    (ws0 ws : List Raw) (scLen : Nat) (eager : Bool) :
    Nat → List (Nat × Bool) → Prop
  | _, [] => True
  | off, (rLen, rSorted) :: rest =>
    0 < rLen ∧
    (eager = true → rSorted = true) ∧
    (rSorted = true →
      StableSortedByKey key
        (((ws0.drop off).take rLen).map proj)
        (((ws.drop off).take rLen).map proj)) ∧
    (rSorted = false →
      rLen ≤ scLen ∧
      (ws.drop off).take rLen = (ws0.drop off).take rLen) ∧
    DriftRunsMatch proj key ws0 ws scLen eager (off + rLen) rest

theorem DriftRunsMatch.congr_prefix {Raw Elem : Type} {proj : Raw → Elem} {key : Elem → Nat}
    {ws0 ws ws' : List Raw} {scLen : Nat} {eager : Bool}
    {off : Nat} {stk : List (Nat × Bool)}
    (h : DriftRunsMatch proj key ws0 ws scLen eager off stk)
    (heq : ws'.take (off + runsTotal stk) = ws.take (off + runsTotal stk)) :
    DriftRunsMatch proj key ws0 ws' scLen eager off stk := by
  induction stk generalizing off with
  | nil => trivial
  | cons r rest ih =>
    rcases r with ⟨rLen, rSorted⟩
    rcases h with ⟨hpos, heag, hst, huns, hrest⟩
    have hseg : (ws'.drop off).take rLen = (ws.drop off).take rLen := by
      have h1 : off + rLen ≤ off + runsTotal ((rLen, rSorted) :: rest) := by
        simp [runsTotal]
      have htake : ws'.take (off + rLen) = ws.take (off + rLen) := by
        have := congrArg (List.take (off + rLen)) heq
        simpa [List.take_take, Nat.min_eq_left h1] using this
      have := congrArg (List.drop off) htake
      simpa [List.drop_take] using this
    refine ⟨hpos, heag, fun hs => by rw [hseg]; exact hst hs,
      fun hu => ⟨(huns hu).1, by rw [hseg]; exact (huns hu).2⟩, ?_⟩
    apply ih hrest
    simpa [runsTotal, Nat.add_assoc] using heq

theorem DriftRunsMatch.congr_ws0 {Raw Elem : Type} {proj : Raw → Elem} {key : Elem → Nat}
    {ws0 ws0' ws : List Raw} {scLen : Nat} {eager : Bool}
    {off : Nat} {stk : List (Nat × Bool)}
    (h : DriftRunsMatch proj key ws0 ws scLen eager off stk)
    (heq : ws0'.take (off + runsTotal stk) = ws0.take (off + runsTotal stk)) :
    DriftRunsMatch proj key ws0' ws scLen eager off stk := by
  induction stk generalizing off with
  | nil => trivial
  | cons r rest ih =>
    rcases r with ⟨rLen, rSorted⟩
    rcases h with ⟨hpos, heag, hst, huns, hrest⟩
    have hseg : (ws0'.drop off).take rLen = (ws0.drop off).take rLen := by
      have h1 : off + rLen ≤ off + runsTotal ((rLen, rSorted) :: rest) := by
        simp [runsTotal]
      have htake : ws0'.take (off + rLen) = ws0.take (off + rLen) := by
        have := congrArg (List.take (off + rLen)) heq
        simpa [List.take_take, Nat.min_eq_left h1] using this
      have := congrArg (List.drop off) htake
      simpa [List.drop_take] using this
    refine ⟨hpos, heag, fun hs => by rw [hseg]; exact hst hs,
      fun hu => ⟨(huns hu).1, by rw [hseg]; exact (huns hu).2⟩, ?_⟩
    apply ih hrest
    simpa [runsTotal, Nat.add_assoc] using heq

theorem DriftRunsMatch.append {Raw Elem : Type} {proj : Raw → Elem} {key : Elem → Nat}
    {ws0 ws : List Raw} {scLen : Nat} {eager : Bool}
    {off : Nat} {a b : List (Nat × Bool)}
    (ha : DriftRunsMatch proj key ws0 ws scLen eager off a)
    (hb : DriftRunsMatch proj key ws0 ws scLen eager (off + runsTotal a) b) :
    DriftRunsMatch proj key ws0 ws scLen eager off (a ++ b) := by
  induction a generalizing off with
  | nil => simpa [runsTotal] using hb
  | cons r rest ih =>
    rcases r with ⟨rLen, rSorted⟩
    rcases ha with ⟨hpos, heag, hst, huns, hrest⟩
    refine ⟨hpos, heag, hst, huns, ih hrest ?_⟩
    simpa [runsTotal, Nat.add_assoc] using hb

theorem DriftRunsMatch.split_append {Raw Elem : Type} {proj : Raw → Elem} {key : Elem → Nat}
    {ws0 ws : List Raw} {scLen : Nat} {eager : Bool}
    {off : Nat} {a b : List (Nat × Bool)}
    (h : DriftRunsMatch proj key ws0 ws scLen eager off (a ++ b)) :
    DriftRunsMatch proj key ws0 ws scLen eager off a ∧
      DriftRunsMatch proj key ws0 ws scLen eager (off + runsTotal a) b := by
  induction a generalizing off with
  | nil => exact ⟨trivial, by simpa [runsTotal] using h⟩
  | cons r rest ih =>
    rcases r with ⟨rLen, rSorted⟩
    rcases h with ⟨hpos, heag, hst, huns, hrest⟩
    obtain ⟨ha, hb⟩ := ih hrest
    exact ⟨⟨hpos, heag, hst, huns, ha⟩, by simpa [runsTotal, Nat.add_assoc] using hb⟩

theorem DriftRunsMatch.singleton_sorted {Raw Elem : Type} {proj : Raw → Elem} {key : Elem → Nat}
    {ws0 ws : List Raw} {len scLen : Nat} {eager : Bool}
    (hws0 : ws0.length = len) (hws : ws.length = len)
    (h : DriftRunsMatch proj key ws0 ws scLen eager 0 [(len, true)]) :
    StableSortedByKey key (ws0.map proj) (ws.map proj) := by
  have h1 := h.2.2.1 rfl
  rw [List.drop_zero, List.drop_zero, ← hws0, List.take_length, hws0, ← hws, List.take_length] at h1
  exact h1

theorem DriftRunsMatch.singleton_unsorted {Raw Elem : Type} {proj : Raw → Elem} {key : Elem → Nat}
    {ws0 ws : List Raw} {len scLen : Nat} {eager : Bool}
    (hws0 : ws0.length = len) (hws : ws.length = len)
    (h : DriftRunsMatch proj key ws0 ws scLen eager 0 [(len, false)]) :
    eager = false ∧ len ≤ scLen ∧ ws = ws0 := by
  rcases h with ⟨_, heag, _, huns, _⟩
  have h1 := huns rfl
  have heag_f : eager = false := by
    cases eager with
    | false => rfl
    | true => exact Bool.noConfusion (heag rfl)
  refine ⟨heag_f, h1.1, ?_⟩
  have h2 := h1.2
  rw [List.drop_zero, List.drop_zero, ← hws0, List.take_length, hws0, ← hws, List.take_length] at h2
  exact h2

/-- Strictly-increasing powers array invariant on `powers[1 .. top - 1]`. -/
@[expose] def DriftPowersInv (powers : List (BitVec 8)) (top : Nat) : Prop :=
  powers.length = 66 ∧
  (∀ i, 1 ≤ i → i < top →
    1 ≤ (powers.getD i 0#8).toNat ∧ (powers.getD i 0#8).toNat ≤ 64) ∧
  (∀ i j, 1 ≤ i → i < j → j < top →
    (powers.getD i 0#8).toNat < (powers.getD j 0#8).toNat)

theorem DriftPowersInv_init : DriftPowersInv (List.replicate 66 0#8) 0 :=
  ⟨by simp, fun _ _ h => by omega, fun _ _ _ _ h => by omega⟩

theorem DriftPowersInv_nonvacuous :
    DriftPowersInv (((List.replicate 66 0#8).set 1 1#8).set 2 2#8) 3 := by
  refine ⟨by simp, ?_, ?_⟩
  · intro i hi1 hit
    have hi : i = 1 ∨ i = 2 := by omega
    rcases hi with rfl | rfl <;> decide
  · intro i j hi1 hij hjt
    have hij' : i = 1 ∧ j = 2 := by omega
    rcases hij' with ⟨rfl, rfl⟩
    decide

theorem DriftPowersInv.ge_idx {powers : List (BitVec 8)} {top : Nat}
    (h : DriftPowersInv powers top) {i : Nat} (hi1 : 1 ≤ i) (hit : i < top) :
    i ≤ (powers.getD i 0#8).toNat := by
  induction i with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; exact (h.2.1 1 (by omega) hit).1
    · have hprev := ih (by omega) (by omega)
      have hlt := h.2.2 k (k + 1) (by omega) (by omega) hit
      omega

theorem DriftPowersInv.top_le {powers : List (BitVec 8)} {top : Nat}
    (h : DriftPowersInv powers top) : top ≤ 65 := by
  by_cases h2 : 2 ≤ top
  · have hge := h.ge_idx (i := top - 1) (by omega) (by omega)
    have hle := (h.2.1 (top - 1) (by omega) (by omega)).2
    omega
  · omega

theorem DriftPowersInv.top_le_64_of_lt {powers : List (BitVec 8)} {top p : Nat}
    (h : DriftPowersInv powers top) (h2 : 2 ≤ top) (hp : p ≤ 64)
    (hlt : (powers.getD (top - 1) 0#8).toNat < p) :
    top ≤ 64 := by
  have hge := h.ge_idx (i := top - 1) (by omega) (by omega)
  omega

theorem DriftPowersInv.shrink {powers : List (BitVec 8)} {top top' : Nat}
    (h : DriftPowersInv powers top) (hle : top' ≤ top) :
    DriftPowersInv powers top' :=
  ⟨h.1, fun i h1 h2 => h.2.1 i h1 (by omega), fun i j h1 h2 h3 => h.2.2 i j h1 h2 (by omega)⟩

theorem DriftPowersInv.push_set {powers : List (BitVec 8)} {top p : Nat}
    (h : DriftPowersInv powers top) (htop : top < 66)
    (hp : 1 ≤ top → 1 ≤ p ∧ p ≤ 64)
    (hlt : 2 ≤ top → (powers.getD (top - 1) 0#8).toNat < p) :
    DriftPowersInv (powers.set top (BitVec.ofNat 8 p)) (top + 1) := by
  have hplen : powers.length = 66 := h.1
  have hgetD_set : ∀ i, i < 66 →
      (powers.set top (BitVec.ofNat 8 p)).getD i 0#8 =
        if i = top then BitVec.ofNat 8 p else powers.getD i 0#8 := by
    intro i hi
    simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
    by_cases heq : top = i
    · subst heq; simp [show top < powers.length by omega]
    · have hne : i ≠ top := fun h' => heq h'.symm
      simp [heq, hne]
  refine ⟨by simp [hplen], fun i hi1 hit => ?_, fun i j hi1 hij hjt => ?_⟩
  · rw [hgetD_set i (by omega)]
    by_cases hie : i = top
    · subst hie
      have hp1 := hp hi1
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : p < 2 ^ 8)]
      omega
    · simp only [hie, ↓reduceIte]; exact h.2.1 i hi1 (by omega)
  · rw [hgetD_set i (by omega), hgetD_set j (by omega)]
    have hne_i : i ≠ top := by omega
    simp only [hne_i, ↓reduceIte]
    by_cases hje : j = top
    · subst j
      have hp1 := hp (by omega)
      simp only [↓reduceIte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : p < 2 ^ 8)]
      have hlast := hlt (by omega)
      by_cases hil : i = top - 1
      · subst i; exact hlast
      · exact Nat.lt_trans (h.2.2 i (top - 1) hi1 (by omega) (by omega)) hlast
    · simp only [hje, ↓reduceIte]; exact h.2.2 i j hi1 hij (by omega)

/-- Runs array in memory matches `stk` at slots `1 .. stk.length` (`runs[i + 1] = driftRunWord`). -/
@[expose] def DriftRunsArrayMatch (runs : List (BitVec 64)) (stk : List (Nat × Bool)) : Prop :=
  runs.length = 66 ∧
  stk.length ≤ 64 ∧
  ∀ i (hi : i < stk.length) (hri : i + 1 < runs.length),
    runs[i + 1]'hri = driftRunWord (stk[i]'hi).1 (stk[i]'hi).2

/-! ### Segment-List Run-Stack Model (`DriftStackRun` / `DriftRunStackInv`) -/

/-- Logical model of a run on `drift::sort`'s run stack with explicit segment lists. -/
structure DriftStackRun (α : Type) where
  orig : List α
  cur : List α
  sorted : Bool

/-- Per-run validity invariant for `DriftStackRun`. -/
@[expose] def DriftStackRunValid {α : Type} (key : α → Nat)
    (eager : Bool) (scLen : Nat) (r : DriftStackRun α) : Prop :=
  1 ≤ r.orig.length ∧
  (r.sorted = true → StableSortedByKey key r.orig r.cur) ∧
  (r.sorted = false → eager = false ∧ r.cur = r.orig ∧ r.orig.length ≤ scLen)

theorem DriftStackRunValid_init {α : Type} (key : α → Nat) (eager : Bool) (scLen : Nat) (x : α) :
    DriftStackRunValid key eager scLen { orig := [x], cur := [x], sorted := true } :=
  ⟨Nat.le_refl 1, fun _ => ⟨List.Perm.refl _, SortedByKey.singleton x, fun _ => rfl⟩,
   fun h => Bool.noConfusion h⟩

theorem DriftStackRunValid.cur_length {α : Type} {key : α → Nat}
    {eager : Bool} {scLen : Nat} {r : DriftStackRun α}
    (hv : DriftStackRunValid key eager scLen r) : r.cur.length = r.orig.length := by
  cases hs : r.sorted with
  | true => exact StableSortedByKey.length_eq (hv.2.1 hs)
  | false => rw [(hv.2.2 hs).2.1]

@[expose] def driftStackRunsOrig {α : Type} (st : List (DriftStackRun α × Nat)) : List α :=
  (st.map (fun p => p.1.orig)).flatten

@[expose] def driftStackRunsCur {α : Type} (st : List (DriftStackRun α × Nat)) : List α :=
  (st.map (fun p => p.1.cur)).flatten

@[simp] theorem driftStackRunsOrig_nil {α : Type} : driftStackRunsOrig ([] : List (DriftStackRun α × Nat)) = [] := rfl
@[simp] theorem driftStackRunsCur_nil {α : Type} : driftStackRunsCur ([] : List (DriftStackRun α × Nat)) = [] := rfl

theorem driftStackRunsOrig_append_singleton {α : Type}
    (st : List (DriftStackRun α × Nat)) (r : DriftStackRun α) (p : Nat) :
    driftStackRunsOrig (st ++ [(r, p)]) = driftStackRunsOrig st ++ r.orig := by
  simp [driftStackRunsOrig]

theorem driftStackRunsCur_append_singleton {α : Type}
    (st : List (DriftStackRun α × Nat)) (r : DriftStackRun α) (p : Nat) :
    driftStackRunsCur (st ++ [(r, p)]) = driftStackRunsCur st ++ r.cur := by
  simp [driftStackRunsCur]

/-- Run-stack and power-stack invariant for `runsMem[1..st.length]` and `powersMem[1..st.length]`. -/
structure DriftRunStackInv {α : Type} (key : α → Nat) (eager : Bool) (scLen : Nat)
    (runsMem : List (BitVec 64)) (powersMem : List (BitVec 8))
    (st : List (DriftStackRun α × Nat)) : Prop where
  hruns_len : runsMem.length = 66
  hpow_len : powersMem.length = 66
  hlen_le : st.length ≤ 63
  hvalid : ∀ i (hi : i < st.length), DriftStackRunValid key eager scLen (st[i]'hi).1
  hpow_bounds : ∀ i (hi : i < st.length), 1 ≤ (st[i]'hi).2 ∧ (st[i]'hi).2 ≤ 63
  hpow_inc : ∀ i j (hi : i < st.length) (hj : j < st.length),
    i < j → (st[i]'hi).2 < (st[j]'hj).2
  hruns_mem : ∀ i (hi : i < st.length),
    runsMem[i + 1]'(by omega) = driftRunWord (st[i]'hi).1.orig.length (st[i]'hi).1.sorted
  hpow_mem : ∀ i (hi : i < st.length),
    powersMem[i + 1]'(by omega) = BitVec.ofNat 8 (st[i]'hi).2

theorem DriftRunStackInv_init {α : Type} (key : α → Nat) (eager : Bool) (scLen : Nat) :
    DriftRunStackInv (α := α) key eager scLen (List.replicate 66 0#64) (List.replicate 66 0#8) [] :=
  ⟨by simp, by simp, by simp,
   fun _ hi => by simp at hi,
   fun _ hi => by simp at hi,
   fun _ _ hi => by simp at hi,
   fun _ hi => by simp at hi,
   fun _ hi => by simp at hi⟩

theorem DriftRunStackInv_nonvacuous {α : Type} (key : α → Nat) (eager : Bool) (scLen : Nat)
    (x : α) :
    DriftRunStackInv key eager scLen
      ((List.replicate 66 0#64).set 1 (driftRunWord 1 true))
      ((List.replicate 66 0#8).set 1 1#8)
      [({ orig := [x], cur := [x], sorted := true }, 1)] := by
  refine ⟨by simp, by simp, by simp, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    exact DriftStackRunValid_init key eager scLen x
  · intro i hi
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    simp
  · intro i j hi hj hlt
    simp at hi hj; omega
  · intro i hi
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    simp
  · intro i hi
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    simp

theorem DriftRunStackInv.pow_ge_succ {α : Type} {key : α → Nat} {eager : Bool} {scLen : Nat}
    {runsMem : List (BitVec 64)} {powersMem : List (BitVec 8)}
    {st : List (DriftStackRun α × Nat)}
    (hinv : DriftRunStackInv key eager scLen runsMem powersMem st) :
    ∀ i (hi : i < st.length), i + 1 ≤ (st[i]'hi).2 := by
  intro i
  induction i with
  | zero => intro hi; exact (hinv.hpow_bounds 0 hi).1
  | succ k ih =>
    intro hi
    have hprev := ih (by omega)
    have hlt := hinv.hpow_inc k (k + 1) (by omega) hi (by omega)
    omega

theorem DriftRunStackInv.length_le_63 {α : Type} {key : α → Nat} {eager : Bool} {scLen : Nat}
    {runsMem : List (BitVec 64)} {powersMem : List (BitVec 8)}
    {st : List (DriftStackRun α × Nat)}
    (hinv : DriftRunStackInv key eager scLen runsMem powersMem st) :
    st.length ≤ 63 :=
  hinv.hlen_le

theorem DriftRunStackInv.pop {α : Type} {key : α → Nat} {eager : Bool} {scLen : Nat}
    {runsMem : List (BitVec 64)} {powersMem : List (BitVec 8)}
    {rest : List (DriftStackRun α × Nat)} {leftRun : DriftStackRun α} {leftPow : Nat}
    (hinv : DriftRunStackInv key eager scLen runsMem powersMem (rest ++ [(leftRun, leftPow)])) :
    DriftRunStackInv key eager scLen runsMem powersMem rest ∧
    DriftStackRunValid key eager scLen leftRun ∧
    1 ≤ leftPow ∧ leftPow ≤ 63 ∧
    runsMem[rest.length + 1]'(by have := hinv.length_le_63; rw [hinv.hruns_len]; simp at this; omega) =
      driftRunWord leftRun.orig.length leftRun.sorted ∧
    powersMem[rest.length + 1]'(by have := hinv.length_le_63; rw [hinv.hpow_len]; simp at this; omega) =
      BitVec.ofNat 8 leftPow := by
  have hlen := hinv.length_le_63
  simp at hlen
  refine ⟨⟨hinv.hruns_len, hinv.hpow_len, by omega,
    fun i hi => by
      have h := hinv.hvalid i (by simp; omega)
      rw [List.getElem_append_left hi] at h; exact h,
    fun i hi => by
      have h := hinv.hpow_bounds i (by simp; omega)
      rw [List.getElem_append_left hi] at h; exact h,
    fun i j hi hj hij => by
      have h := hinv.hpow_inc i j (by simp; omega) (by simp; omega) hij
      rw [List.getElem_append_left hi, List.getElem_append_left hj] at h; exact h,
    fun i hi => by
      have h := hinv.hruns_mem i (by simp; omega)
      rw [List.getElem_append_left hi] at h; exact h,
    fun i hi => by
      have h := hinv.hpow_mem i (by simp; omega)
      rw [List.getElem_append_left hi] at h; exact h⟩,
    by simpa using hinv.hvalid rest.length (by simp),
    by simpa using (hinv.hpow_bounds rest.length (by simp)).1,
    by simpa using (hinv.hpow_bounds rest.length (by simp)).2,
    by simpa using hinv.hruns_mem rest.length (by simp),
    by simpa using hinv.hpow_mem rest.length (by simp)⟩

theorem DriftRunStackInv.cur_length_eq_orig {α : Type} {key : α → Nat} {eager : Bool} {scLen : Nat}
    {runsMem : List (BitVec 64)} {powersMem : List (BitVec 8)}
    {st : List (DriftStackRun α × Nat)}
    (hinv : DriftRunStackInv key eager scLen runsMem powersMem st) :
    (driftStackRunsCur st).length = (driftStackRunsOrig st).length := by
  suffices ∀ (l : List (DriftStackRun α × Nat)),
      (∀ i (hi : i < l.length), (l[i]'hi).1.cur.length = (l[i]'hi).1.orig.length) →
      (driftStackRunsCur l).length = (driftStackRunsOrig l).length from
    this st (fun i hi => (hinv.hvalid i hi).cur_length)
  intro l
  induction l with
  | nil => intro _; rfl
  | cons hd tl ih =>
    intro h
    simp only [driftStackRunsCur, driftStackRunsOrig, List.map_cons, List.flatten_cons, List.length_append]
    have h0 : hd.1.cur.length = hd.1.orig.length := h 0 (by simp)
    have htl : (List.map (fun p => p.1.cur) tl).flatten.length =
        (List.map (fun p => p.1.orig) tl).flatten.length :=
      ih (fun i hi => h (i + 1) (by simp; omega))
    rw [h0, htl]

theorem DriftRunStackInv.push {α : Type} {key : α → Nat} {eager : Bool} {scLen : Nat}
    {runsMem : List (BitVec 64)} {powersMem : List (BitVec 8)}
    {st : List (DriftStackRun α × Nat)} {topRun : DriftStackRun α} {newPow : Nat}
    (hinv : DriftRunStackInv key eager scLen runsMem powersMem st)
    (htop : DriftStackRunValid key eager scLen topRun)
    (hp_lo : 1 ≤ newPow) (hp_hi : newPow ≤ 63)
    (hlt : ∀ i (hi : i < st.length), (st[i]'hi).2 < newPow) :
    DriftRunStackInv key eager scLen
      (runsMem.set (st.length + 1) (driftRunWord topRun.orig.length topRun.sorted))
      (powersMem.set (st.length + 1) (BitVec.ofNat 8 newPow))
      (st ++ [(topRun, newPow)]) := by
  have hnew_len : st.length + 1 ≤ 63 := by
    cases h : st.length with
    | zero => omega
    | succ k =>
      have hge := hinv.pow_ge_succ k (by omega)
      have hlt_k := hlt k (by omega)
      omega
  have hr_len : runsMem.length = 66 := hinv.hruns_len
  have hp_len : powersMem.length = 66 := hinv.hpow_len
  refine ⟨by simp [hr_len], by simp [hp_len], by simp; omega, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    by_cases h : i < st.length
    · simpa [List.getElem_append_left h] using hinv.hvalid i h
    · have hieq : i = st.length := by omega
      subst hieq; simpa using htop
  · intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    by_cases h : i < st.length
    · simpa [List.getElem_append_left h] using hinv.hpow_bounds i h
    · have hieq : i = st.length := by omega
      subst hieq; simpa using ⟨hp_lo, hp_hi⟩
  · intro i j hi hj hij
    simp only [List.length_append, List.length_singleton] at hi hj
    by_cases hjlt : j < st.length
    · have hilt : i < st.length := by omega
      simpa [List.getElem_append_left hilt, List.getElem_append_left hjlt] using
        hinv.hpow_inc i j hilt hjlt hij
    · have hjeq : j = st.length := by omega
      have hilt : i < st.length := by omega
      subst hjeq
      simpa [List.getElem_append_left hilt] using hlt i hilt
  · intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    by_cases h : i < st.length
    · have hne : st.length + 1 ≠ i + 1 := by omega
      rw [List.getElem_set_ne hne]
      simpa [List.getElem_append_left h] using hinv.hruns_mem i h
    · have hieq : i = st.length := by omega
      subst hieq
      rw [List.getElem_set_self]
      simp
  · intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    by_cases h : i < st.length
    · have hne : st.length + 1 ≠ i + 1 := by omega
      rw [List.getElem_set_ne hne]
      simpa [List.getElem_append_left h] using hinv.hpow_mem i h
    · have hieq : i = st.length := by omega
      subst hieq
      rw [List.getElem_set_self]
      simp

/-! ## 8. `driftsort_main` / `drift::sort` / `quicksort` Arithmetic & Budget Bounds -/

/-- Exact scratch capacity (in 16-byte elements) allocated on heap by `driftsort_main`
    when `len > 256` (for `len ≤ 256`, `driftsort_main` uses a 256-element stack buffer). -/
@[expose] def driftsort16ScratchCap (len : Nat) : Nat :=
  let half := len - len / 2
  let capped := min len 500000
  let s := max capped half
  max s 48

/-- Exact heap allocation size in bytes (`16 * driftsort16ScratchCap len`) when `len > 256`,
    or `0` when `len ≤ 256`. -/
@[expose] def driftsort16HeapScratchBytes (len : Nat) : Nat :=
  if len ≤ 256 then 0 else 16 * driftsort16ScratchCap len

/-- Recursion limit `2 * floor(log2(max len 1))` passed by `drift::sort` to `quicksort`. -/
@[expose] def driftsortQsortMaxLimit (len : Nat) : Nat :=
  2 * (63 - ((BitVec.ofNat 64 len) ||| 1#64).clz.toNat)

/-- Recursion depth of `median3_rec` (`1`-based: `depth ≤ 21` for `n < 2^61`, frame `64B`). -/
@[expose] def driftsortMedian3Depth : Nat → Nat
  | n => if n < 8 then 1 else 1 + driftsortMedian3Depth (n / 8)
termination_by n => n

theorem driftsortMedian3Depth_le_22 (n : Nat) (hn : n < 2 ^ 64) :
    driftsortMedian3Depth n ≤ 22 := by
  have hstep : ∀ k m, m < 8 ^ (k + 1) → driftsortMedian3Depth m ≤ k + 1 := by
    intro k
    induction k with
    | zero =>
      intro m hm
      unfold driftsortMedian3Depth
      have hlt : m < 8 := by simpa using hm
      simp [hlt]
    | succ k ih =>
      intro m hm
      unfold driftsortMedian3Depth
      dsimp only
      split
      · omega
      · have hdiv : m / 8 < 8 ^ (k + 1) := by
          have : 8 ^ (k + 2) = 8 ^ (k + 1) * 8 := Nat.pow_succ 8 (k + 1)
          omega
        have := ih (m / 8) hdiv
        omega
  exact hstep 21 n (by omega)

theorem driftsortMedian3Depth_le_21 (n : Nat) (hn : n < 2 ^ 61) :
    driftsortMedian3Depth n ≤ 21 := by
  have hstep : ∀ k m, m < 8 ^ (k + 1) → driftsortMedian3Depth m ≤ k + 1 := by
    intro k
    induction k with
    | zero =>
      intro m hm
      unfold driftsortMedian3Depth
      have hlt : m < 8 := by simpa using hm
      simp [hlt]
    | succ k ih =>
      intro m hm
      unfold driftsortMedian3Depth
      dsimp only
      split
      · omega
      · have hdiv : m / 8 < 8 ^ (k + 1) := by
          have : 8 ^ (k + 2) = 8 ^ (k + 1) * 8 := Nat.pow_succ 8 (k + 1)
          omega
        have := ih (m / 8) hdiv
        omega
  exact hstep 20 n (by omega)

/-- Stack bytes needed by 16-byte `quicksort` with budget `limit` (`128 * limit + 1472`). -/
@[expose] def driftsort16QsortStack (limit : Nat) : Nat :=
  128 * limit + 1472

/-- Stack bytes needed by 16-byte `drift::sort` for slice length `len` (`816B` + `quicksort`). -/
@[expose] def driftsort16DriftStack (len : Nat) : Nat :=
  816 + driftsort16QsortStack (driftsortQsortMaxLimit len)

/-- Stack bytes needed by 16-byte `driftsort_main` for slice length `len` and `allocStack`. -/
@[expose] def driftsort16Stack (len allocStack : Nat) : Nat :=
  4176 + max (driftsort16DriftStack len) (if len ≤ 256 then 0 else allocStack)

theorem driftsort16ScratchCap_ge_48 (len : Nat) : 48 ≤ driftsort16ScratchCap len := by
  simp only [driftsort16ScratchCap]; omega

theorem driftsort16ScratchCap_ge_half (len : Nat) : len - len / 2 ≤ driftsort16ScratchCap len := by
  simp only [driftsort16ScratchCap]; omega

theorem driftsort16ScratchCap_le_len_of_gt_256 {len : Nat} (h : 256 < len) :
    driftsort16ScratchCap len ≤ len := by
  simp only [driftsort16ScratchCap]; omega

/-- Exact bit-level identity for `((clz (k ||| 1)) <<< 1) ^^^ 0x7e` in `drift::sort`. -/
theorem clz_limit_formula (k : BitVec 64) :
    let c := (k ||| 1#64).clz
    (((c.truncate 32) <<< 1) ^^^ 0x7e#32).toNat = 2 * (63 - c.toNat) := by
  intro c
  have hc_lt : c.toNat ≤ 63 := by
    have h := bv64_or_one_clz_lt k
    change (k ||| 1#64).clz.toNat ≤ 63
    omega
  have hc32 : (c.truncate 32).toNat = c.toNat := by
    change (BitVec.setWidth 32 c).toNat = c.toNat
    rw [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (by omega)
  have hsub : ∀ n : Nat, n ≤ 63 →
      ((BitVec.ofNat 32 n <<< 1) ^^^ 0x7e#32).toNat = 2 * (63 - n) := by
    intro n hn
    have hbit : ((BitVec.ofNat 32 n <<< 1) ^^^ 0x7e#32) = BitVec.ofNat 32 (2 * (63 - n)) := by
      have hfin : ∀ m : Fin 64,
          ((BitVec.ofNat 32 m.val <<< 1) ^^^ 0x7e#32) = BitVec.ofNat 32 (2 * (63 - m.val)) := by
        decide
      exact hfin ⟨n, by omega⟩
    rw [hbit, BitVec.toNat_ofNat]
    omega
  have hct : c.truncate 32 = BitVec.ofNat 32 c.toNat := by
    apply BitVec.eq_of_toNat_eq; rw [hc32, BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt (by omega)).symm
  rw [hct]
  exact hsub c.toNat hc_lt

theorem driftsort_clz_limit_bv32 {n : Nat} :
    (((BitVec.ofNat 64 n ||| 1#64).clz.truncate 32) <<< 1 ^^^ 0x7e#32) =
      BitVec.ofNat 32 (driftsortQsortMaxLimit n) := by
  apply BitVec.eq_of_toNat_eq
  rw [clz_limit_formula, BitVec.toNat_ofNat]
  have hc : (BitVec.ofNat 64 n ||| 1#64).clz.toNat < 64 := bv64_or_one_clz_lt _
  simp only [driftsortQsortMaxLimit]
  exact (Nat.mod_eq_of_lt (by omega)).symm

theorem driftsort_clz_limit_bv32_raw {n : Nat} :
    BitVec.setWidth 32
      (BitVec.setWidth 64
          (BitVec.setWidth 32
            (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 n ||| 1#64).clz) <<< 1)) ^^^
        541165879422#64) =
      BitVec.ofNat 32 (driftsortQsortMaxLimit n) := by
  rw [← driftsort_clz_limit_bv32 (n := n)]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.truncate, hi, show i - 1 < 64 by omega]

theorem driftsortQsortLimit_eq_two_mul_log2 {n : Nat} (hlo : 1 ≤ n) (hhi : n < 2 ^ 64) :
    driftsortQsortMaxLimit n = 2 * Nat.log2 n := by
  simp only [driftsortQsortMaxLimit]
  have hor_ne : (BitVec.ofNat 64 n ||| 1#64) ≠ 0#64 := bv64_or_one_ne_zero _
  have hclz := bv64_clz_toNat_eq hor_ne
  have hlog_eq : Nat.log2 (BitVec.ofNat 64 n ||| 1#64).toNat = Nat.log2 n := by
    rw [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hhi, Nat.one_mod, nat_or_one_eq n]
    split
    · next heven =>
      have hn2 : 2 ≤ n := by omega
      have hpow_le : 2 ^ Nat.log2 n ≤ n := (Nat.le_log2 (by omega)).mp (Nat.le_refl _)
      have hlo_pow : 2 ^ Nat.log2 n ≤ n + 1 := Nat.le_trans hpow_le (by omega)
      have hhi_pow : n + 1 < 2 ^ (Nat.log2 n + 1) := by
        have hlt : n < 2 ^ (Nat.log2 n + 1) := by
          by_cases h : n < 2 ^ (Nat.log2 n + 1)
          · exact h
          · exfalso
            have := (Nat.le_log2 (by omega)).mpr (show 2 ^ (Nat.log2 n + 1) ≤ n by omega)
            omega
        have hpow_even : 2 ^ (Nat.log2 n + 1) % 2 = 0 := by
          rw [Nat.pow_succ]; omega
        omega
      have hge := (Nat.le_log2 (by omega)).mpr hlo_pow
      have hlt : Nat.log2 (n + 1) < Nat.log2 n + 1 := by
        by_cases h : Nat.log2 (n + 1) < Nat.log2 n + 1
        · exact h
        · exfalso
          have := (Nat.le_log2 (by omega)).mp (show Nat.log2 n + 1 ≤ Nat.log2 (n + 1) by omega)
          omega
      omega
    · rfl
  have hlog_lt64 : Nat.log2 n < 64 := by
    by_cases h : Nat.log2 n < 64
    · exact h
    · exfalso
      have := (Nat.le_log2 (by omega)).mp (show 64 ≤ Nat.log2 n by omega)
      omega
  rw [hclz, hlog_eq]
  omega

theorem driftsortQsortMaxLimit_mono {a b : Nat} (hab : a ≤ b) (hb : b < 2 ^ 64) :
    driftsortQsortMaxLimit a ≤ driftsortQsortMaxLimit b := by
  simp only [driftsortQsortMaxLimit]
  suffices h : ((BitVec.ofNat 64 b) ||| 1#64).clz.toNat ≤ ((BitVec.ofNat 64 a) ||| 1#64).clz.toNat by
    omega
  have hle : ((BitVec.ofNat 64 a) ||| 1#64).toNat ≤ ((BitVec.ofNat 64 b) ||| 1#64).toNat := by
    have ha : a < 2 ^ 64 := by omega
    have h1 : ∀ n < 2 ^ 64, ((BitVec.ofNat 64 n) ||| 1#64).toNat = n ||| 1 := by
      intro n hn
      simp [BitVec.toNat_or, Nat.mod_eq_of_lt hn]
    rw [h1 a ha, h1 b hb, nat_or_one_eq a, nat_or_one_eq b]
    split <;> split <;> omega
  exact bv64_clz_anti hle

/-- Ceiling-division identity for `powersort` scale factor `ceil(2^62 / len)`. -/
theorem powersort_scale_eq {len : Nat} (hlen1 : 1 ≤ len) (hlen_hi : len < 2 ^ 62) :
    let q : BitVec 64 := (0x4000000000000000#64) / (BitVec.ofNat 64 len)
    (if (q * BitVec.ofNat 64 len == 0x4000000000000000#64) = false then q + 1#64 else q) =
      BitVec.ofNat 64 ((2 ^ 62 + len - 1) / len) := by
  intro q
  have hq : q.toNat = 2 ^ 62 / len := by
    simp only [q, BitVec.toNat_udiv, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : len < 2 ^ 64)]
  have hq_le : 2 ^ 62 / len ≤ 2 ^ 62 := Nat.div_le_self _ _
  have hmul_le : (2 ^ 62 / len) * len ≤ 2 ^ 62 := by
    rw [Nat.mul_comm]; exact Nat.mul_div_le (2 ^ 62) len
  have hmul_eq : (q * BitVec.ofNat 64 len).toNat = (2 ^ 62 / len) * len := by
    simp only [BitVec.toNat_mul, hq, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : len < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (2 ^ 62 / len) * len < 2 ^ 64)]
  have hdiv_mod : (2 ^ 62 / len) * len + 2 ^ 62 % len = 2 ^ 62 := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod (2 ^ 62) len
  by_cases hrem : 2 ^ 62 % len = 0
  · have heq : q * BitVec.ofNat 64 len = 0x4000000000000000#64 := by
      apply BitVec.eq_of_toNat_eq; rw [hmul_eq]; change _ = 2 ^ 62; omega
    simp only [heq, beq_self_eq_true, Bool.true_eq_false, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq; rw [hq, BitVec.toNat_ofNat]
    have hceil : (2 ^ 62 + len - 1) / len = 2 ^ 62 / len := by
      have hsub : 2 ^ 62 + len - 1 = (len - 1) + (2 ^ 62 / len) * len := by omega
      rw [hsub, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega)]; omega
    rw [hceil, Nat.mod_eq_of_lt (by omega)]
  · have hne : q * BitVec.ofNat 64 len ≠ 0x4000000000000000#64 := by
      intro h
      have h1 := congrArg BitVec.toNat h
      rw [hmul_eq] at h1; change (2 ^ 62 / len) * len = 2 ^ 62 at h1; omega
    have hbeq : (q * BitVec.ofNat 64 len == 0x4000000000000000#64) = false :=
      beq_false_of_ne hne
    simp only [hbeq, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hq, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have hceil : (2 ^ 62 + len - 1) / len = 2 ^ 62 / len + 1 := by
      have hsub : 2 ^ 62 + len - 1 = (2 ^ 62 % len - 1) + (2 ^ 62 / len + 1) * len := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      rw [hsub, Nat.add_mul_div_right _ _ (by omega),
          Nat.div_eq_of_lt (by have := Nat.mod_lt (2 ^ 62) (by omega : 0 < len); omega)]
      omega
    rw [hceil, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

/-- Powersort `node_power` bound: for `2 ≤ len < 2 ^ 30` and `0 ≤ a, b < 2 * len`,
    multiplying by `scale = ceil(2^62 / len)` stays strictly below `2^63`, so `clz (xor)` lies
    in `[1, 64]` (and in `[1, 63]` whenever `a < b`). -/
theorem powersort_clz_bounds {len a b : Nat} (hlen2 : 2 ≤ len) (hlen_hi : len < 2 ^ 30)
    (ha : a < 2 * len) (hb : b < 2 * len) :
    let scale := (2 ^ 62 + len - 1) / len
    let va := BitVec.ofNat 64 a * BitVec.ofNat 64 scale
    let vb := BitVec.ofNat 64 b * BitVec.ofNat 64 scale
    1 ≤ (va ^^^ vb).clz.toNat ∧ (va ^^^ vb).clz.toNat ≤ 64 ∧
      (a < b → (va ^^^ vb).clz.toNat ≤ 63) := by
  intro scale va vb
  have hscale_pos : 1 ≤ scale := by
    dsimp only [scale]
    exact Nat.div_pos (by omega) (by omega)
  have hscale_ub : scale ≤ 2 ^ 62 / len + 1 := by
    dsimp only [scale]
    have hle1 : 2 ^ 62 + len - 1 ≤ 2 ^ 62 + len := by omega
    have hdiv1 : (2 ^ 62 + len - 1) / len ≤ (2 ^ 62 + len) / len :=
      Nat.div_le_div_right hle1
    rw [Nat.add_div_right _ (by omega)] at hdiv1
    exact hdiv1
  have hmul_ub : ∀ x, x < 2 * len → x * scale < 2 ^ 63 := by
    intro x hx
    have h1 : x * scale ≤ (2 * len - 1) * (2 ^ 62 / len + 1) :=
      Nat.mul_le_mul (by omega) hscale_ub
    have h2 : (2 * len - 1) * (2 ^ 62 / len + 1) =
        2 * (len * (2 ^ 62 / len)) + (2 * len - 1) - (2 ^ 62 / len) := by
      have hmul_sub : (2 * len - 1) * (2 ^ 62 / len) + (2 ^ 62 / len) =
          2 * len * (2 ^ 62 / len) := by
        rw [← Nat.succ_mul]; congr 1; omega
      have hmul_add : (2 * len - 1) * (2 ^ 62 / len + 1) =
          (2 * len - 1) * (2 ^ 62 / len) + (2 * len - 1) := by
        rw [Nat.mul_add, Nat.mul_one]
      have hassoc : 2 * len * (2 ^ 62 / len) = 2 * (len * (2 ^ 62 / len)) := Nat.mul_assoc ..
      omega
    have h3 : len * (2 ^ 62 / len) ≤ 2 ^ 62 := Nat.mul_div_le (2 ^ 62) len
    have h4 : 2 * len ≤ 2 ^ 62 / len := by
      have : 2 * len * len ≤ 2 ^ 62 := by
        have hlt : len * len < 2 ^ 60 := by
          calc len * len < 2 ^ 30 * 2 ^ 30 := Nat.mul_lt_mul'' hlen_hi hlen_hi
            _ = 2 ^ 60 := by decide
        rw [Nat.mul_assoc]
        omega
      exact (Nat.le_div_iff_mul_le (by omega)).mpr this
    omega
  have hs_lt : scale < 2 ^ 64 := by
    have : 2 ^ 62 / len ≤ 2 ^ 62 := Nat.div_le_self _ _
    omega
  have hva_eq : va.toNat = a * scale := by
    have h1 := hmul_ub a ha
    simp only [va, BitVec.toNat_mul, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt hs_lt,
      Nat.mod_eq_of_lt (by omega : a * scale < 2 ^ 64)]
  have hvb_eq : vb.toNat = b * scale := by
    have h1 := hmul_ub b hb
    simp only [vb, BitVec.toNat_mul, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : b < 2 ^ 64), Nat.mod_eq_of_lt hs_lt,
      Nat.mod_eq_of_lt (by omega : b * scale < 2 ^ 64)]
  have hva_lt : va.toNat < 2 ^ 63 := hva_eq ▸ hmul_ub a ha
  have hvb_lt : vb.toNat < 2 ^ 63 := hvb_eq ▸ hmul_ub b hb
  have hxor_lt : (va ^^^ vb).toNat < 2 ^ 63 := by
    rw [BitVec.toNat_xor]
    exact Nat.xor_lt_two_pow hva_lt hvb_lt
  refine ⟨?_, bv64_clz_toNat_le (va ^^^ vb), fun hab => ?_⟩
  · have hne0 : (va ^^^ vb).clz.toNat ≠ 0 := by
      intro hz
      have hge := (BitVec.clz_eq_zero_iff (x := va ^^^ vb) (by omega)).mp hz
      omega
    omega
  · have hlt : va.toNat < vb.toNat := by
      rw [hva_eq, hvb_eq]
      exact Nat.mul_lt_mul_of_pos_right hab hscale_pos
    have hne : va ^^^ vb ≠ 0#64 := by
      intro h0
      have heq : va = vb := BitVec.xor_eq_zero_iff.mp h0
      rw [heq] at hlt
      exact Nat.lt_irrefl _ hlt
    rw [bv64_clz_toNat_eq hne]
    omega

theorem powersort_power_eq {len scanPos curLen nextLen : Nat}
    (hlen2 : 2 ≤ len) (hlen_hi : len < 2 ^ 30)
    (hcur_le : curLen ≤ scanPos) (hnext_le : scanPos + nextLen ≤ len)
    (hnext_pos : 1 ≤ nextLen) :
    let scale := (2 ^ 62 + len - 1) / len
    let a := 2 * scanPos - curLen
    let b := 2 * scanPos + nextLen
    let p := ((BitVec.ofNat 64 b * BitVec.ofNat 64 scale) ^^^
              (BitVec.ofNat 64 a * BitVec.ofNat 64 scale)).clz.toNat
    1 ≤ p ∧ p ≤ 63 ∧
      ((BitVec.ofNat 64 b * BitVec.ofNat 64 scale) ^^^
       (BitVec.ofNat 64 a * BitVec.ofNat 64 scale)).clz = BitVec.ofNat 64 p := by
  intro scale a b p
  have hbnd := powersort_clz_bounds (a := a) (b := b) hlen2 hlen_hi (by omega) (by omega)
  have hcomm : (BitVec.ofNat 64 b * BitVec.ofNat 64 scale) ^^^
      (BitVec.ofNat 64 a * BitVec.ofNat 64 scale) =
      (BitVec.ofNat 64 a * BitVec.ofNat 64 scale) ^^^
      (BitVec.ofNat 64 b * BitVec.ofNat 64 scale) := BitVec.xor_comm _ _
  have hp1 : 1 ≤ p := by dsimp only [p]; rw [hcomm]; exact hbnd.1
  have hp2 : p ≤ 63 := by dsimp only [p]; rw [hcomm]; exact hbnd.2.2 (by omega)
  refine ⟨hp1, hp2, ?_⟩
  apply BitVec.eq_of_toNat_eq
  change p = p % 2 ^ 64
  exact (Nat.mod_eq_of_lt (by omega)).symm

theorem minGood_small_eq {len : Nat} (h2 : 2 ≤ len) (hle : len ≤ 4096) :
    let half := BitVec.ofNat 64 len - BitVec.ofNat 64 len >>> 1
    (if half.ult 64#64 = true then half else 64#64) =
      BitVec.ofNat 64 (min (len - len / 2) 64) := by
  intro half
  have hhalf : half = BitVec.ofNat 64 (len - len / 2) := by
    apply BitVec.eq_of_toNat_eq
    simp only [half, BitVec.toNat_sub, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega : len < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : len - len / 2 < 2 ^ 64)]
    omega
  rw [hhalf]
  simp only [BitVec.ult, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : len - len / 2 < 2 ^ 64)]
  by_cases hlt : len - len / 2 < 64
  · simp [hlt, Nat.min_eq_left (by omega : len - len / 2 ≤ 64)]
  · simp [hlt, Nat.min_eq_right (by omega : 64 ≤ len - len / 2)]

end VerifiedLibraries.RustStd.Pure.Driftsort
