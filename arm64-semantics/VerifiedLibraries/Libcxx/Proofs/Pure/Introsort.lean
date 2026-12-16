/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Pure

/-!
# Generic ISA-Free `libc++` Introsort Pure Theory (`VerifiedLibraries.Libcxx.Proofs.Pure.Introsort`)

Polymorphic pure sorting, partitioning, heap, and recursion invariants for LLVM `libc++`
`<__algorithm/sort.h>` over an arbitrary element type `α` and boolean strict weak order
`lt : α → α → Bool` (reusable across `uint16_t`, DER byte slices, CBS spans, etc.):

1. **Strict Weak Orders & `SortedBy`**: `StrictWeakOrder lt`, pullback `strictWeakOrder_comap`,
   `u16Lt` instance, `SortedBy lt xs`, adjacent/index/append/equivalence characterizations, and
   `PrefixSorted` / `SuffixSorted` / `PrefixLeSuffix`.
2. **Swaps & Small Sorting Networks**: `listSwap`, `cswap2`, `sort2`/`sort3`/`sort4`/`sort5`
   networks with permutation & sortedness theorems (plus median-of-3 / Tukey's ninther ordering).
3. **Insertion Sort (Guarded & Unguarded)**: `InsHoleInv` hole-shifting invariant covering both
   `__insertion_sort_incomplete` and unguarded `__insertion_sort_unguarded` (with left sentinel).
4. **Heapsort / `__partial_sort_impl`**: `IsMaxHeapFrom`, `IsMaxHeap`, `SiftDownHoleInv`
   (top-down & Floyd bottom-up sift-down), `SiftUpHoleInv`, `make_heap`, and `sort_heap` /
   `pop_heap` suffix-extension lemmas.
5. **Partitioning & 64-Bit Bitsets**: `IsPartitionedAt`, `IsPartLeftResult`, `IsPartRightResult`,
   `BitsetPartInv` block-swap invariant, `ctz64` / `clz64` / `hb64` bitmask algebra (`m & (m - 1)`,
   `bic`), and `sortedBy_of_partition_join` / `sortedBy_of_equal_pivot_join`.
6. **`__introsort` Depth-Bounded Recursion**: `introsortDepth`, `clz64`-to-depth correspondence,
   and recursive left/right partition-join + sentinel preservation lemmas.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Libcxx.Pure.Introsort

/-! ## 1. Strict Weak Orders & `SortedBy` -/

/-- A boolean strict weak ordering (as required by C++ `Compare` / `std::sort`).
    The derived total preorder is `le a b := (lt b a = false)`. -/
structure StrictWeakOrder {α : Type} (lt : α → α → Bool) : Prop where
  irrefl : ∀ a, lt a a = false
  asymm : ∀ a b, lt a b = true → lt b a = false
  trans : ∀ a b c, lt a b = true → lt b c = true → lt a c = true
  trans_incomp : ∀ a b c,
    lt a b = false → lt b a = false →
    lt b c = false → lt c b = false →
    lt a c = false ∧ lt c a = false

namespace StrictWeakOrder

variable {α : Type} {lt : α → α → Bool}

theorem le_refl (h : StrictWeakOrder lt) (a : α) : lt a a = false :=
  h.irrefl a

theorem le_of_lt (h : StrictWeakOrder lt) {a b : α} (hab : lt a b = true) : lt b a = false :=
  h.asymm a b hab

theorem le_total (h : StrictWeakOrder lt) (a b : α) : lt b a = false ∨ lt a b = false := by
  cases hab : lt b a with
  | false => exact Or.inl rfl
  | true => exact Or.inr (h.asymm b a hab)

theorem le_trans (h : StrictWeakOrder lt) {a b c : α}
    (hab : lt b a = false) (hbc : lt c b = false) : lt c a = false := by
  cases hca : lt c a with
  | false => rfl
  | true =>
    cases hcb : lt b c with
    | true =>
      have hba := h.trans b c a hcb hca
      rw [hba] at hab; cases hab
    | false =>
      cases hba' : lt a b with
      | true =>
        have hcb' := h.trans c a b hca hba'
        rw [hcb'] at hbc; cases hbc
      | false =>
        have ⟨_, hca'⟩ := h.trans_incomp a b c hba' hab hcb hbc
        rw [hca'] at hca; cases hca

theorem lt_of_lt_of_le (h : StrictWeakOrder lt) {a b c : α}
    (hab : lt a b = true) (hbc : lt c b = false) : lt a c = true := by
  cases hac : lt a c with
  | true => rfl
  | false =>
    cases hca : lt c a with
    | true =>
      have hcb := h.trans c a b hca hab
      rw [hcb] at hbc; cases hbc
    | false =>
      have hba : lt b a = false := h.asymm a b hab
      cases hbc' : lt b c with
      | true =>
        have hba' := h.le_trans (a := c) (b := a) (c := b) hac hba
        rw [hbc'] at hba'; cases hba'
      | false =>
        have ⟨hab', _⟩ := h.trans_incomp a c b hac hca hbc hbc'
        rw [hab'] at hab; cases hab

theorem lt_of_le_of_lt (h : StrictWeakOrder lt) {a b c : α}
    (hab : lt b a = false) (hbc : lt b c = true) : lt a c = true := by
  cases hac : lt a c with
  | true => rfl
  | false =>
    cases hca : lt c a with
    | true =>
      have hba := h.trans b c a hbc hca
      rw [hba] at hab; cases hab
    | false =>
      cases hab' : lt a b with
      | true =>
        have hac' := h.trans a b c hab' hbc
        rw [hac'] at hac; cases hac
      | false =>
        have ⟨hbc', _⟩ := h.trans_incomp b a c hab hab' hac hca
        rw [hbc'] at hbc; cases hbc

theorem eq_of_not_lt_not_gt {a b : α} (h1 : lt a b = false) (h2 : lt b a = false) :
    lt b a = false ∧ lt a b = false := ⟨h2, h1⟩

end StrictWeakOrder

/-- Pullback of a `StrictWeakOrder` along a key projection `f : β → α`. -/
theorem strictWeakOrder_comap {α β : Type} {lt : α → α → Bool} (h : StrictWeakOrder lt)
    (f : β → α) : StrictWeakOrder (fun x y => lt (f x) (f y)) where
  irrefl a := h.irrefl (f a)
  asymm a b hab := h.asymm (f a) (f b) hab
  trans a b c hab hbc := h.trans (f a) (f b) (f c) hab hbc
  trans_incomp a b c h1 h2 h3 h4 := h.trans_incomp (f a) (f b) (f c) h1 h2 h3 h4

/-- Canonical unsigned strict `<` comparator on `BitVec 16` (`uint16_t`). -/
@[expose] def u16Lt (a b : BitVec 16) : Bool := decide (a < b)

theorem strictWeakOrder_u16 : StrictWeakOrder u16Lt where
  irrefl a := by simp [u16Lt]
  asymm a b hab := by
    simp only [u16Lt, decide_eq_true_eq, decide_eq_false_iff_not] at hab ⊢
    bv_omega
  trans a b c hab hbc := by
    simp only [u16Lt, decide_eq_true_eq] at hab hbc ⊢
    bv_omega
  trans_incomp a b c h1 h2 h3 h4 := by
    simp only [u16Lt, decide_eq_false_iff_not] at h1 h2 h3 h4 ⊢
    constructor <;> bv_omega

theorem u16Lt_eq_false_iff_le (a b : BitVec 16) : u16Lt b a = false ↔ a ≤ b := by
  simp only [u16Lt, decide_eq_false_iff_not]
  constructor <;> intro h <;> bv_omega

theorem u16Lt_eq_true_iff_lt (a b : BitVec 16) : u16Lt a b = true ↔ a < b := by
  simp [u16Lt]

/-- Non-decreasing sortedness under the total preorder induced by `lt`:
    for all `i < j`, `lt xs[j] xs[i] = false` (equivalently `xs[i] ≤ xs[j]`). -/
@[expose] def SortedBy {α : Type} (lt : α → α → Bool) (xs : List α) : Prop :=
  xs.Pairwise (fun a b => lt b a = false)

theorem sortedBy_u16_iff_pairwise_le (xs : List (BitVec 16)) :
    SortedBy u16Lt xs ↔ xs.Pairwise (· ≤ ·) := by
  unfold SortedBy
  have hfn : (fun a b : BitVec 16 => u16Lt b a = false) = (· ≤ ·) := by
    funext a b; exact propext (u16Lt_eq_false_iff_le a b)
  rw [hfn]

theorem sortedBy_nil {α : Type} (lt : α → α → Bool) : SortedBy lt [] :=
  List.Pairwise.nil

theorem sortedBy_singleton {α : Type} (lt : α → α → Bool) (a : α) : SortedBy lt [a] :=
  List.pairwise_singleton _ _

theorem sortedBy_two {α : Type} {lt : α → α → Bool} {a b : α} (h : lt b a = false) :
    SortedBy lt [a, b] := by
  simp [SortedBy, h]

theorem sortedBy_iff_forall_lt {α : Type} {lt : α → α → Bool} {xs : List α} :
    SortedBy lt xs ↔
      ∀ i j (hi : i < xs.length) (hj : j < xs.length), i < j → lt xs[j] xs[i] = false := by
  unfold SortedBy
  exact List.pairwise_iff_getElem

theorem sortedBy_of_adjacent {α : Type} {lt : α → α → Bool} (hord : StrictWeakOrder lt)
    {xs : List α}
    (hadj : ∀ i (hi : i + 1 < xs.length), lt xs[i + 1] xs[i] = false) :
    SortedBy lt xs := by
  rw [sortedBy_iff_forall_lt]
  intro i j hi hj hij
  have hstep : ∀ d (hd : i + d < xs.length), lt xs[i + d] xs[i] = false := by
    intro d
    induction d with
    | zero => intro _; exact hord.irrefl _
    | succ k ih =>
      intro hkd
      have hk : i + k < xs.length := by omega
      exact hord.le_trans (ih hk) (hadj (i + k) hkd)
  have hji : i + (j - i) = j := by omega
  have h := hstep (j - i) (by omega)
  simpa [hji] using h

theorem sortedBy_append_all_le {α : Type} {lt : α → α → Bool} {xs ys : List α}
    (hx : SortedBy lt xs) (hy : SortedBy lt ys)
    (hxy : ∀ a ∈ xs, ∀ b ∈ ys, lt b a = false) :
    SortedBy lt (xs ++ ys) :=
  List.pairwise_append.mpr ⟨hx, hy, hxy⟩

theorem sortedBy_append_pivot {α : Type} {lt : α → α → Bool} (hord : StrictWeakOrder lt)
    {xs ys : List α} {p : α}
    (hx : SortedBy lt xs) (hy : SortedBy lt ys)
    (hxp : ∀ a ∈ xs, lt p a = false)
    (hpy : ∀ b ∈ ys, lt b p = false) :
    SortedBy lt (xs ++ p :: ys) := by
  apply sortedBy_append_all_le hx
  · exact List.pairwise_cons.mpr ⟨hpy, hy⟩
  · intro a ha b hb
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact hxp a ha
    · exact hord.le_trans (hxp a ha) (hpy b hb')

theorem sortedBy_all_equiv {α : Type} {lt : α → α → Bool} (hord : StrictWeakOrder lt)
    {xs : List α} {p : α}
    (hall : ∀ x ∈ xs, lt x p = false ∧ lt p x = false) :
    SortedBy lt xs := by
  rw [sortedBy_iff_forall_lt]
  intro i j hi hj _
  have hi' := hall xs[i] (List.getElem_mem hi)
  have hj' := hall xs[j] (List.getElem_mem hj)
  exact hord.le_trans hi'.2 hj'.1

theorem sortedBy_take {α : Type} {lt : α → α → Bool} {xs : List α} (k : Nat)
    (h : SortedBy lt xs) : SortedBy lt (xs.take k) :=
  h.take

theorem sortedBy_drop {α : Type} {lt : α → α → Bool} {xs : List α} (k : Nat)
    (h : SortedBy lt xs) : SortedBy lt (xs.drop k) :=
  h.drop

/-- Prefix `xs[0..k)` is sorted. -/
@[expose] def PrefixSorted {α : Type} (lt : α → α → Bool) (xs : List α) (k : Nat) : Prop :=
  ∀ i j (hi : i < xs.length) (hj : j < xs.length), i < j → j < k → lt xs[j] xs[i] = false

/-- Suffix `xs[k..n)` is sorted. -/
@[expose] def SuffixSorted {α : Type} (lt : α → α → Bool) (xs : List α) (k : Nat) : Prop :=
  ∀ i j (hi : i < xs.length) (hj : j < xs.length), k ≤ i → i < j → lt xs[j] xs[i] = false

/-- Every element in `xs[0..k)` is `≤` every element in `xs[k..n)`. -/
@[expose] def PrefixLeSuffix {α : Type} (lt : α → α → Bool) (xs : List α) (k : Nat) : Prop :=
  ∀ i j (hi : i < xs.length) (hj : j < xs.length), i < k → k ≤ j → lt xs[j] xs[i] = false

theorem sortedBy_of_prefixSorted_ge {α : Type} {lt : α → α → Bool} {xs : List α} {k : Nat}
    (hk : xs.length ≤ k) (hp : PrefixSorted lt xs k) : SortedBy lt xs := by
  rw [sortedBy_iff_forall_lt]
  intro i j hi hj hij
  exact hp i j hi hj hij (by omega)

theorem sortedBy_of_suffixSorted_le_one {α : Type} {lt : α → α → Bool} {xs : List α} {k : Nat}
    (hk : k ≤ 1) (hs : SuffixSorted lt xs k) (hpl : PrefixLeSuffix lt xs k) :
    SortedBy lt xs := by
  rw [sortedBy_iff_forall_lt]
  intro i j hi hj hij
  by_cases hik : i < k
  · exact hpl i j hi hj hik (by omega)
  · exact hs i j hi hj (by omega) hij

/-- On a sorted list with total `lt`, `Nodup` holds iff all adjacent elements are distinct. -/
theorem sortedBy_nodup_iff_adj_ne {α : Type} {lt : α → α → Bool}
    (hord : StrictWeakOrder lt)
    (hanti : ∀ a b, lt a b = false → lt b a = false → a = b)
    {xs : List α} (hs : SortedBy lt xs) :
    xs.Nodup ↔ ∀ i (hi : i + 1 < xs.length), xs[i] ≠ xs[i + 1] := by
  unfold List.Nodup
  rw [List.pairwise_iff_getElem]
  constructor
  · intro h i hi
    exact h i (i + 1) (by omega) hi (by omega)
  · intro hadj i j hi hj hij heq
    have h1 := (sortedBy_iff_forall_lt.mp hs) i (i + 1) hi (by omega) (by omega)
    have h2 : lt xs[j] xs[i + 1] = false := by
      by_cases he : i + 1 = j
      · subst he; exact hord.irrefl _
      · exact (sortedBy_iff_forall_lt.mp hs) (i + 1) j (by omega) hj (by omega)
    have h3 : lt xs[i] xs[i + 1] = false := by
      rw [heq]; exact h2
    exact hadj i (by omega) (hanti _ _ h3 h1)

/-! ## 2. List Swap, Conditional Swap, & Small Sorting Networks (`sort2`–`sort5`) -/

/-- Swap elements at indices `i` and `j` (identity when either index is out of bounds). -/
@[expose] def listSwap {α : Type} (xs : List α) (i j : Nat) : List α :=
  match xs[i]?, xs[j]? with
  | some a, some b => (xs.set i b).set j a
  | _, _ => xs

theorem listSwap_length {α : Type} (xs : List α) (i j : Nat) :
    (listSwap xs i j).length = xs.length := by
  unfold listSwap
  cases xs[i]? <;> cases xs[j]? <;> simp

theorem listSwap_eq_set_set {α : Type} (xs : List α) {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) :
    listSwap xs i j = (xs.set i xs[j]).set j xs[i] := by
  simp [listSwap, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]

theorem listSwap_getElem_left {α : Type} (xs : List α) {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) :
    (listSwap xs i j)[i]'(by rw [listSwap_length]; exact hi) = xs[j] := by
  by_cases hij : i = j
  · subst hij; simp [listSwap_eq_set_set xs hi hi]
  · simp [listSwap_eq_set_set xs hi hj, List.getElem_set_ne (Ne.symm hij)]

theorem listSwap_getElem_right {α : Type} (xs : List α) {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) :
    (listSwap xs i j)[j]'(by rw [listSwap_length]; exact hj) = xs[i] := by
  simp [listSwap_eq_set_set xs hi hj]

theorem listSwap_getElem_other {α : Type} (xs : List α) {i j k : Nat}
    (hi : i < xs.length) (hj : j < xs.length) (hk : k < xs.length)
    (hki : k ≠ i) (hkj : k ≠ j) :
    (listSwap xs i j)[k]'(by rw [listSwap_length]; exact hk) = xs[k] := by
  simp [listSwap_eq_set_set xs hi hj, List.getElem_set_ne (Ne.symm hkj),
    List.getElem_set_ne (Ne.symm hki)]

private theorem list_perm_set_swap_aux {α : Type} :
    ∀ (xs : List α) (i j : Nat) (hi : i < xs.length) (hj : j < xs.length),
      i < j → ((xs.set i xs[j]).set j xs[i]).Perm xs
  | [], _, _, hi, _, _ => by simp at hi
  | _ :: _, _, 0, _, _, hij => by omega
  | a :: t, 0, j + 1, _, hj, _ => by
    simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.set_cons_zero, List.set_cons_succ]
    have hjt : j < t.length := by simpa using hj
    have hsplit : t = t.take j ++ t[j] :: t.drop (j + 1) := by
      conv => lhs; rw [← List.take_append_drop j t]
      congr 1
      exact List.drop_eq_getElem_cons hjt
    have hset : t.set j a = t.take j ++ a :: t.drop (j + 1) := by
      simp [List.set_eq_take_append_cons_drop, hjt]
    rw [hset]
    have p1 : (t[j] :: (t.take j ++ a :: t.drop (j + 1))).Perm
        (t[j] :: a :: (t.take j ++ t.drop (j + 1))) :=
      List.Perm.cons _ List.perm_middle
    have p2 : (t[j] :: a :: (t.take j ++ t.drop (j + 1))).Perm
        (a :: t[j] :: (t.take j ++ t.drop (j + 1))) :=
      List.Perm.swap _ _ _
    have p3 : (a :: t[j] :: (t.take j ++ t.drop (j + 1))).Perm
        (a :: (t.take j ++ t[j] :: t.drop (j + 1))) :=
      List.Perm.cons _ List.perm_middle.symm
    rw [← hsplit] at p3
    exact p1.trans (p2.trans p3)
  | a :: t, i + 1, j + 1, hi, hj, hij => by
    simp only [List.getElem_cons_succ, List.set_cons_succ]
    exact List.Perm.cons a (list_perm_set_swap_aux t i j (by simpa using hi) (by simpa using hj) (by omega))

theorem listSwap_perm {α : Type} (xs : List α) (i j : Nat) :
    (listSwap xs i j).Perm xs := by
  unfold listSwap
  cases hi : xs[i]? with
  | none => exact List.Perm.refl _
  | some a =>
    cases hj : xs[j]? with
    | none => exact List.Perm.refl _
    | some b =>
      have hi' : i < xs.length := by
        cases Nat.lt_or_ge i xs.length with
        | inl h => exact h
        | inr h => simp [List.getElem?_eq_none h] at hi
      have hj' : j < xs.length := by
        cases Nat.lt_or_ge j xs.length with
        | inl h => exact h
        | inr h => simp [List.getElem?_eq_none h] at hj
      have ha : xs[i] = a := by simpa [List.getElem?_eq_getElem hi'] using hi
      have hb : xs[j] = b := by simpa [List.getElem?_eq_getElem hj'] using hj
      subst ha; subst hb
      dsimp only
      rcases Nat.lt_trichotomy i j with hij | rfl | hji
      · exact list_perm_set_swap_aux xs i j hi' hj' hij
      · simp [List.set_getElem_self]
      · have hcomm : (xs.set i xs[j]).set j xs[i] = (xs.set j xs[i]).set i xs[j] := by
          apply List.ext_getElem (by simp)
          intro k hk1 hk2
          by_cases hki : k = i
          · subst k; simp [List.getElem_set_ne (by omega : j ≠ i)]
          · by_cases hkj : k = j
            · subst k; simp [List.getElem_set_ne (by omega : i ≠ j)]
            · simp [List.getElem_set_ne (Ne.symm hki), List.getElem_set_ne (Ne.symm hkj)]
        rw [hcomm]
        exact list_perm_set_swap_aux xs j i hj' hi' hji

/-- Branchless conditional swap of two elements: `(min, max)` under `lt`. -/
@[expose] def cswap2 {α : Type} (lt : α → α → Bool) (a b : α) : α × α :=
  if lt b a then (b, a) else (a, b)

theorem cswap2_ordered {α : Type} {lt : α → α → Bool} (hord : StrictWeakOrder lt) (a b : α) :
    let (x, y) := cswap2 lt a b
    lt y x = false := by
  dsimp [cswap2]
  cases h : lt b a with
  | true => exact hord.asymm b a h
  | false => exact h

theorem cswap2_perm {α : Type} (lt : α → α → Bool) (a b : α) :
    let (x, y) := cswap2 lt a b
    [x, y].Perm [a, b] := by
  dsimp [cswap2]
  cases lt b a
  · exact List.Perm.refl _
  · exact List.Perm.swap _ _ _

/-- `libc++` 2-element sorting network. -/
@[expose] def sort2 {α : Type} (lt : α → α → Bool) (a b : α) : List α :=
  let (x, y) := cswap2 lt a b
  [x, y]

/-- `libc++` 3-element sorting network (`__sort3`). -/
@[expose] def sort3 {α : Type} (lt : α → α → Bool) (a b c : α) : List α :=
  let (b1, c1) := cswap2 lt b c
  let (a2, c2) := cswap2 lt a c1
  let (a3, b3) := cswap2 lt a2 b1
  [a3, b3, c2]

/-- `libc++` 4-element sorting network (`__sort4`). -/
@[expose] def sort4 {α : Type} (lt : α → α → Bool) (a b c d : α) : List α :=
  let (a1, b1) := cswap2 lt a b
  let (c1, d1) := cswap2 lt c d
  let (a2, c2) := cswap2 lt a1 c1
  let (b2, d2) := cswap2 lt b1 d1
  let (b3, c3) := cswap2 lt b2 c2
  [a2, b3, c3, d2]

/-- `libc++` 5-element sorting network (`__sort5`): `sort4` followed by inserting `e`. -/
@[expose] def sort5 {α : Type} (lt : α → α → Bool) (a b c d e : α) : List α :=
  let s4 := sort4 lt a b c d
  match s4 with
  | [x0, x1, x2, x3] =>
    let (x3', e1) := cswap2 lt x3 e
    let (x2', x3'') := cswap2 lt x2 x3'
    let (x1', x2'') := cswap2 lt x1 x2'
    let (x0', x1'') := cswap2 lt x0 x1'
    [x0', x1'', x2'', x3'', e1]
  | _ => [a, b, c, d, e]

theorem sort2_perm {α : Type} (lt : α → α → Bool) (a b : α) :
    (sort2 lt a b).Perm [a, b] :=
  cswap2_perm lt a b

theorem sort2_sorted {α : Type} {lt : α → α → Bool} (hord : StrictWeakOrder lt) (a b : α) :
    SortedBy lt (sort2 lt a b) :=
  sortedBy_two (cswap2_ordered hord a b)

theorem sort3_perm {α : Type} (lt : α → α → Bool) (a b c : α) :
    (sort3 lt a b c).Perm [a, b, c] := by
  unfold sort3
  dsimp only [cswap2]
  cases lt c b <;> cases lt _ a <;> cases lt _ _ <;>
    first
    | exact List.Perm.refl _
    | exact List.Perm.swap _ _ _
    | exact List.Perm.cons _ (List.Perm.swap _ _ _)
    | (apply List.Perm.trans (List.Perm.swap _ _ _); exact List.Perm.cons _ (List.Perm.swap _ _ _))
    | (apply List.Perm.trans (List.Perm.cons _ (List.Perm.swap _ _ _)); exact List.Perm.swap _ _ _)
    | (apply List.Perm.trans (List.Perm.swap _ _ _)
       apply List.Perm.trans (List.Perm.cons _ (List.Perm.swap _ _ _))
       exact List.Perm.swap _ _ _)

private theorem le_of_cswap2_cases {α : Type} {lt : α → α → Bool} (hord : StrictWeakOrder lt)
    (a b : α) :
    (lt b a = true → lt a b = false) ∧ (lt b a = false → lt b a = false) :=
  ⟨fun h => hord.asymm b a h, id⟩

theorem sort3_sorted {α : Type} {lt : α → α → Bool} (hord : StrictWeakOrder lt) (a b c : α) :
    SortedBy lt (sort3 lt a b c) := by
  dsimp only [sort3, cswap2]
  cases hcb : lt c b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hca : lt c a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hba : lt b a
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact sortedBy_of_adjacent hord (fun i hi => by
          match i with
          | 0 => exact hba
          | 1 => exact hcb
          | _ + 2 => simp at hi; omega)
      · simp only [↓reduceIte]
        have hab : lt a b = false := hord.asymm b a hba
        exact sortedBy_of_adjacent hord (fun i hi => by
          match i with
          | 0 => exact hab
          | 1 => exact hca
          | _ + 2 => simp at hi; omega)
    · simp only [↓reduceIte]
      have hac : lt a c = false := hord.asymm c a hca
      cases hbc : lt b c
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact sortedBy_of_adjacent hord (fun i hi => by
          match i with
          | 0 => exact hbc
          | 1 => exact hord.le_trans hcb hac
          | _ + 2 => simp at hi; omega)
      · simp only [↓reduceIte]
        exact sortedBy_of_adjacent hord (fun i hi => by
          match i with
          | 0 => exact hcb
          | 1 => exact hac
          | _ + 2 => simp at hi; omega)
  · simp only [↓reduceIte]
    have hbc : lt b c = false := hord.asymm c b hcb
    cases hba : lt b a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hca : lt c a
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact sortedBy_of_adjacent hord (fun i hi => by
          match i with
          | 0 => exact hca
          | 1 => exact hbc
          | _ + 2 => simp at hi; omega)
      · simp only [↓reduceIte]
        have hac : lt a c = false := hord.asymm c a hca
        exact sortedBy_of_adjacent hord (fun i hi => by
          match i with
          | 0 => exact hac
          | 1 => exact hba
          | _ + 2 => simp at hi; omega)
    · simp only [↓reduceIte]
      have hab : lt a b = false := hord.asymm b a hba
      simp only [hcb, ↓reduceIte]
      exact sortedBy_of_adjacent hord (fun i hi => by
        match i with
        | 0 => exact hbc
        | 1 => exact hab
        | _ + 2 => simp at hi; omega)

private theorem perm_four_swap12 {α : Type} (a b c d : α) : [b, a, c, d].Perm [a, b, c, d] :=
  List.Perm.swap _ _ _

private theorem perm_four_swap23 {α : Type} (a b c d : α) : [a, c, b, d].Perm [a, b, c, d] :=
  List.Perm.cons _ (List.Perm.swap _ _ _)

private theorem perm_four_swap34 {α : Type} (a b c d : α) : [a, b, d, c].Perm [a, b, c, d] :=
  List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))

private theorem perm_four_cswap13 {α : Type} (lt : α → α → Bool) (a b c d : α) :
    let (x, z) := cswap2 lt a c
    [x, b, z, d].Perm [a, b, c, d] := by
  dsimp [cswap2]
  cases lt c a
  · exact List.Perm.refl _
  · exact (List.Perm.swap b c [a, d]).trans
      ((List.Perm.cons b (List.Perm.swap a c [d])).trans (List.Perm.swap a b [c, d]))

private theorem perm_four_cswap24 {α : Type} (lt : α → α → Bool) (a b c d : α) :
    let (y, w) := cswap2 lt b d
    [a, y, c, w].Perm [a, b, c, d] := by
  dsimp [cswap2]
  cases lt d b
  · exact List.Perm.refl _
  · exact List.Perm.cons a
      ((List.Perm.swap c d [b]).trans
        ((List.Perm.cons c (List.Perm.swap b d [])).trans (List.Perm.swap b c [d])))

theorem sort4_perm {α : Type} (lt : α → α → Bool) (a b c d : α) :
    (sort4 lt a b c d).Perm [a, b, c, d] := by
  unfold sort4
  dsimp only
  have h1 : [(cswap2 lt a b).1, (cswap2 lt a b).2, c, d].Perm [a, b, c, d] := by
    have := cswap2_perm lt a b
    exact this.append_right [c, d]
  have h2 : [(cswap2 lt a b).1, (cswap2 lt a b).2, (cswap2 lt c d).1, (cswap2 lt c d).2].Perm
      [(cswap2 lt a b).1, (cswap2 lt a b).2, c, d] := by
    have := cswap2_perm lt c d
    exact List.Perm.cons _ (List.Perm.cons _ this)
  have h3 := perm_four_cswap13 lt (cswap2 lt a b).1 (cswap2 lt a b).2 (cswap2 lt c d).1 (cswap2 lt c d).2
  have h4 := perm_four_cswap24 lt
    (cswap2 lt (cswap2 lt a b).1 (cswap2 lt c d).1).1 (cswap2 lt a b).2
    (cswap2 lt (cswap2 lt a b).1 (cswap2 lt c d).1).2 (cswap2 lt c d).2
  have h5 : [(cswap2 lt (cswap2 lt a b).1 (cswap2 lt c d).1).1,
      (cswap2 lt (cswap2 lt (cswap2 lt a b).2 (cswap2 lt c d).2).1
        (cswap2 lt (cswap2 lt a b).1 (cswap2 lt c d).1).2).1,
      (cswap2 lt (cswap2 lt (cswap2 lt a b).2 (cswap2 lt c d).2).1
        (cswap2 lt (cswap2 lt a b).1 (cswap2 lt c d).1).2).2,
      (cswap2 lt (cswap2 lt a b).2 (cswap2 lt c d).2).2].Perm
      [(cswap2 lt (cswap2 lt a b).1 (cswap2 lt c d).1).1,
       (cswap2 lt (cswap2 lt a b).2 (cswap2 lt c d).2).1,
       (cswap2 lt (cswap2 lt a b).1 (cswap2 lt c d).1).2,
       (cswap2 lt (cswap2 lt a b).2 (cswap2 lt c d).2).2] := by
    refine List.Perm.cons _ ?_
    exact (cswap2_perm lt _ _).append_right [_]
  exact h5.trans (h4.trans (h3.trans (h2.trans h1)))

theorem sort4_sorted {α : Type} {lt : α → α → Bool} (hord : StrictWeakOrder lt) (a b c d : α) :
    SortedBy lt (sort4 lt a b c d) := by
  unfold sort4
  dsimp only
  let p1 := cswap2 lt a b
  let p2 := cswap2 lt c d
  have hab : lt p1.2 p1.1 = false := cswap2_ordered hord a b
  have hcd : lt p2.2 p2.1 = false := cswap2_ordered hord c d
  let q1 := cswap2 lt p1.1 p2.1
  let q2 := cswap2 lt p1.2 p2.2
  have hq1_ord : lt q1.2 q1.1 = false := cswap2_ordered hord p1.1 p2.1
  have hq2_ord : lt q2.2 q2.1 = false := cswap2_ordered hord p1.2 p2.2
  have hq1_min : lt p1.1 q1.1 = false ∧ lt p2.1 q1.1 = false := by
    dsimp only [q1, cswap2]
    cases h : lt p2.1 p1.1
    · exact ⟨hord.irrefl _, h⟩
    · exact ⟨hord.asymm _ _ h, hord.irrefl _⟩
  have hq2_max : lt q2.2 p1.2 = false ∧ lt q2.2 p2.2 = false := by
    dsimp only [q2, cswap2]
    cases h : lt p2.2 p1.2
    · exact ⟨h, hord.irrefl _⟩
    · exact ⟨hord.irrefl _, hord.asymm _ _ h⟩
  have hq1_le_q2_1 : lt q2.1 q1.1 = false := by
    dsimp only [q2, cswap2]
    cases lt p2.2 p1.2
    · exact hord.le_trans hq1_min.1 hab
    · exact hord.le_trans hq1_min.2 hcd
  have hq1_2_le_q2_2 : lt q2.2 q1.2 = false := by
    dsimp only [q1, cswap2]
    cases lt p2.1 p1.1
    · exact hord.le_trans hcd hq2_max.2
    · exact hord.le_trans hab hq2_max.1
  let r := cswap2 lt q2.1 q1.2
  have hr_ord : lt r.2 r.1 = false := cswap2_ordered hord q2.1 q1.2
  have h01 : lt r.1 q1.1 = false := by
    dsimp only [r, cswap2]
    cases lt q1.2 q2.1
    · exact hq1_le_q2_1
    · exact hq1_ord
  have h23 : lt q2.2 r.2 = false := by
    dsimp only [r, cswap2]
    cases lt q1.2 q2.1
    · exact hq1_2_le_q2_2
    · exact hq2_ord
  exact sortedBy_of_adjacent hord (fun i hi => by
    match i with
    | 0 => exact h01
    | 1 => exact hr_ord
    | 2 => exact h23
    | _ + 3 => simp at hi; omega)

theorem sort5_perm {α : Type} (lt : α → α → Bool) (a b c d e : α) :
    (sort5 lt a b c d e).Perm [a, b, c, d, e] := by
  unfold sort5
  have h4 := sort4_perm lt a b c d
  rcases h4eq : sort4 lt a b c d with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩
  · exfalso; have := h4.length_eq; rw [h4eq] at this; simp at this
  · exfalso; have := h4.length_eq; rw [h4eq] at this; simp at this
  · exfalso; have := h4.length_eq; rw [h4eq] at this; simp at this
  · exfalso; have := h4.length_eq; rw [h4eq] at this; simp at this
  · rw [h4eq] at h4
    dsimp only
    have p3 := cswap2_perm lt x3 e
    have p2 := cswap2_perm lt x2 (cswap2 lt x3 e).1
    have p1 := cswap2_perm lt x1 (cswap2 lt x2 (cswap2 lt x3 e).1).1
    have p0 := cswap2_perm lt x0 (cswap2 lt x1 (cswap2 lt x2 (cswap2 lt x3 e).1).1).1
    have s0 : [(cswap2 lt x0 (cswap2 lt x1 (cswap2 lt x2 (cswap2 lt x3 e).1).1).1).1,
               (cswap2 lt x0 (cswap2 lt x1 (cswap2 lt x2 (cswap2 lt x3 e).1).1).1).2,
               (cswap2 lt x1 (cswap2 lt x2 (cswap2 lt x3 e).1).1).2,
               (cswap2 lt x2 (cswap2 lt x3 e).1).2,
               (cswap2 lt x3 e).2].Perm
              [x0, (cswap2 lt x1 (cswap2 lt x2 (cswap2 lt x3 e).1).1).1,
               (cswap2 lt x1 (cswap2 lt x2 (cswap2 lt x3 e).1).1).2,
               (cswap2 lt x2 (cswap2 lt x3 e).1).2,
               (cswap2 lt x3 e).2] := p0.append_right _
    have s1 : [x0, (cswap2 lt x1 (cswap2 lt x2 (cswap2 lt x3 e).1).1).1,
               (cswap2 lt x1 (cswap2 lt x2 (cswap2 lt x3 e).1).1).2,
               (cswap2 lt x2 (cswap2 lt x3 e).1).2,
               (cswap2 lt x3 e).2].Perm
              [x0, x1, (cswap2 lt x2 (cswap2 lt x3 e).1).1,
               (cswap2 lt x2 (cswap2 lt x3 e).1).2,
               (cswap2 lt x3 e).2] := List.Perm.cons _ (p1.append_right _)
    have s2 : [x0, x1, (cswap2 lt x2 (cswap2 lt x3 e).1).1,
               (cswap2 lt x2 (cswap2 lt x3 e).1).2,
               (cswap2 lt x3 e).2].Perm
              [x0, x1, x2, (cswap2 lt x3 e).1, (cswap2 lt x3 e).2] :=
      List.Perm.cons _ (List.Perm.cons _ (p2.append_right _))
    have s3 : [x0, x1, x2, (cswap2 lt x3 e).1, (cswap2 lt x3 e).2].Perm [x0, x1, x2, x3, e] :=
      List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ p3))
    exact s0.trans (s1.trans (s2.trans (s3.trans (h4.append_right [e]))))
  · exfalso; have := h4.length_eq; rw [h4eq] at this; simp at this

private theorem insert_into_sorted_cswap {α : Type} {lt : α → α → Bool} (hord : StrictWeakOrder lt)
    {x0 x1 x2 x3 e : α}
    (h01 : lt x1 x0 = false) (h12 : lt x2 x1 = false) (h23 : lt x3 x2 = false) :
    let (x3', e1) := cswap2 lt x3 e
    let (x2', x3'') := cswap2 lt x2 x3'
    let (x1', x2'') := cswap2 lt x1 x2'
    let (x0', x1'') := cswap2 lt x0 x1'
    SortedBy lt [x0', x1'', x2'', x3'', e1] := by
  dsimp only
  let p3 := cswap2 lt x3 e
  let p2 := cswap2 lt x2 p3.1
  let p1 := cswap2 lt x1 p2.1
  let p0 := cswap2 lt x0 p1.1
  have hp3_ord : lt p3.2 p3.1 = false := cswap2_ordered hord x3 e
  have hp2_ord : lt p2.2 p2.1 = false := cswap2_ordered hord x2 p3.1
  have hp1_ord : lt p1.2 p1.1 = false := cswap2_ordered hord x1 p2.1
  have hp0_ord : lt p0.2 p0.1 = false := cswap2_ordered hord x0 p1.1
  have hp3_ge : lt p3.2 x3 = false := by
    dsimp only [p3, cswap2]
    cases h : lt e x3
    · exact h
    · exact hord.irrefl _
  have hp2_max_le : lt p3.2 p2.2 = false := by
    dsimp only [p2, cswap2]
    cases lt p3.1 x2
    · exact hp3_ord
    · exact hord.le_trans h23 hp3_ge
  have hp1_max_le : lt p2.2 p1.2 = false := by
    have hx2_le_p22 : lt p2.2 x2 = false := by
      dsimp only [p2, cswap2]
      cases h : lt p3.1 x2
      · exact h
      · exact hord.irrefl _
    dsimp only [p1, cswap2]
    cases lt p2.1 x1
    · exact hp2_ord
    · exact hord.le_trans h12 hx2_le_p22
  have hp0_max_le : lt p1.2 p0.2 = false := by
    have hx1_le_p12 : lt p1.2 x1 = false := by
      dsimp only [p1, cswap2]
      cases h : lt p2.1 x1
      · exact h
      · exact hord.irrefl _
    dsimp only [p0, cswap2]
    cases lt p1.1 x0
    · exact hp1_ord
    · exact hord.le_trans h01 hx1_le_p12
  exact sortedBy_of_adjacent hord (fun i hi => by
    match i with
    | 0 => exact hp0_ord
    | 1 => exact hp0_max_le
    | 2 => exact hp1_max_le
    | 3 => exact hp2_max_le
    | _ + 4 => simp at hi; omega)

theorem sort5_sorted {α : Type} {lt : α → α → Bool} (hord : StrictWeakOrder lt) (a b c d e : α) :
    SortedBy lt (sort5 lt a b c d e) := by
  unfold sort5
  have hs4 := sort4_sorted hord a b c d
  have hp4 := sort4_perm lt a b c d
  rcases h4eq : sort4 lt a b c d with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩
  · exfalso; have := hp4.length_eq; rw [h4eq] at this; simp at this
  · exfalso; have := hp4.length_eq; rw [h4eq] at this; simp at this
  · exfalso; have := hp4.length_eq; rw [h4eq] at this; simp at this
  · exfalso; have := hp4.length_eq; rw [h4eq] at this; simp at this
  · rw [h4eq] at hs4
    have hall := sortedBy_iff_forall_lt.mp hs4
    exact insert_into_sorted_cswap hord
      (hall 0 1 (by simp) (by simp) (by omega))
      (hall 1 2 (by simp) (by simp) (by omega))
      (hall 2 3 (by simp) (by simp) (by omega))
  · exfalso; have := hp4.length_eq; rw [h4eq] at this; simp at this

/-! ## 3. Insertion Sort Invariants (Guarded & Unguarded) -/

/-- Hole-shifting invariant for `libc++` insertion sort (both guarded `__insertion_sort_incomplete`
    and unguarded `__insertion_sort_unguarded`):
    - `xs.length = orig.length`, `j ≤ i < xs.length`.
    - Filling the hole at `j` with `v` yields a permutation of `orig`.
    - All pairs `p < q ≤ i` with `p ≠ j` and `q ≠ j` are in sorted order (`lt xs[q] xs[p] = false`).
    - Every element shifted right of the hole (`j < q ≤ i`) is strictly greater than `v`
      (`lt v xs[q] = true`), hence `lt xs[q] v = false`. -/
@[expose] def InsHoleInv {α : Type} (lt : α → α → Bool)
    (orig xs : List α) (i j : Nat) (v : α) : Prop :=
  xs.length = orig.length ∧
  j ≤ i ∧ i < xs.length ∧
  (xs.set j v).Perm orig ∧
  (∀ p q (hp : p < xs.length) (hq : q < xs.length),
    p < q → q ≤ i → p ≠ j → q ≠ j → lt xs[q] xs[p] = false) ∧
  (∀ q (hq : q < xs.length), j < q → q ≤ i → lt v xs[q] = true)

theorem insHoleInv_init {α : Type} {lt : α → α → Bool} {orig xs : List α} {i : Nat}
    (hperm : xs.Perm orig) (hi : i < xs.length)
    (hpref : PrefixSorted lt xs i) :
    InsHoleInv lt orig xs i i xs[i] := by
  refine ⟨hperm.length_eq, Nat.le_refl i, hi, ?_, ?_, ?_⟩
  · simpa [List.set_getElem_self] using hperm
  · intro p q hp hq hpq hqi _ hqj
    exact hpref p q hp hq hpq (by omega)
  · intro q _ hjq hqi; omega

theorem insHoleInv_step_shift {α : Type} {lt : α → α → Bool} {orig xs : List α} {i j : Nat} {v : α}
    (hinv : InsHoleInv lt orig xs i (j + 1) v)
    (hlt : lt v (xs[j]'(by have := hinv.2.1; have := hinv.2.2.1; omega)) = true) :
    InsHoleInv lt orig (xs.set (j + 1) (xs[j]'(by have := hinv.2.1; have := hinv.2.2.1; omega))) i j v := by
  rcases hinv with ⟨hlen, hj1i, hi, hperm, hsorted, hgt⟩
  have hj : j < xs.length := by omega
  have hj1 : j + 1 < xs.length := by omega
  refine ⟨by simp [hlen], by omega, by simp [hi], ?_, ?_, ?_⟩
  · -- Permutation: swapping `(j, j+1)` then setting `j` to `v` equals setting `j+1` to `v` after swapping.
    have hset : ((xs.set (j + 1) xs[j]).set j v) = listSwap (xs.set (j + 1) v) j (j + 1) := by
      apply List.ext_getElem (by simp [listSwap_length])
      intro k hk1 hk2
      have hk : k < xs.length := by simpa using hk1
      by_cases hkj : k = j
      · subst hkj
        rw [listSwap_getElem_left _ (by simp [hj]) (by simp [hj1])]
        simp
      · by_cases hkj1 : k = j + 1
        · subst hkj1
          rw [listSwap_getElem_right _ (by simp [hj]) (by simp [hj1])]
          simp [List.getElem_set_ne (by omega : j ≠ j + 1), List.getElem_set_ne (by omega : j + 1 ≠ j)]
        · rw [listSwap_getElem_other _ (by simp [hj]) (by simp [hj1]) (by simp [hk]) hkj hkj1]
          simp [List.getElem_set_ne (Ne.symm hkj), List.getElem_set_ne (Ne.symm hkj1)]
    rw [hset]
    exact (listSwap_perm _ _ _).trans hperm
  · intro p q hp hq hpq hqi hpj hqj
    have hp' : p < xs.length := by simpa using hp
    have hq' : q < xs.length := by simpa using hq
    by_cases hqj1 : q = j + 1
    · subst hqj1
      have hpj_lt : p < j := by omega
      simp only [List.getElem_set_self, List.getElem_set_ne (by omega : j + 1 ≠ p)]
      exact hsorted p j hp' hj hpj_lt (by omega) (by omega) (by omega)
    · by_cases hpj1 : p = j + 1
      · subst hpj1
        simp only [List.getElem_set_self, List.getElem_set_ne (Ne.symm hqj1)]
        exact hsorted j q hj hq' (by omega) hqi (by omega) hqj1
      · simp only [List.getElem_set_ne (Ne.symm hpj1), List.getElem_set_ne (Ne.symm hqj1)]
        exact hsorted p q hp' hq' hpq hqi hpj1 hqj1
  · intro q hq hjq hqi
    have hq' : q < xs.length := by simpa using hq
    by_cases hqj1 : q = j + 1
    · subst hqj1; simp [hlt]
    · simp only [List.getElem_set_ne (Ne.symm hqj1)]
      exact hgt q hq' (by omega) hqi

theorem insHoleInv_finish_zero {α : Type} {lt : α → α → Bool} (hord : StrictWeakOrder lt)
    {orig xs : List α} {i : Nat} {v : α}
    (hinv : InsHoleInv lt orig xs i 0 v) :
    (xs.set 0 v).Perm orig ∧ PrefixSorted lt (xs.set 0 v) (i + 1) := by
  rcases hinv with ⟨_, _, hi, hperm, hsorted, hgt⟩
  refine ⟨hperm, ?_⟩
  intro p q hp hq hpq hqi
  have hp' : p < xs.length := by simpa using hp
  have hq' : q < xs.length := by simpa using hq
  by_cases hp0 : p = 0
  · subst hp0
    simp only [List.getElem_set_self, List.getElem_set_ne (by omega : 0 ≠ q)]
    exact hord.asymm v xs[q] (hgt q hq' (by omega) (by omega))
  · simp only [List.getElem_set_ne (Ne.symm hp0), List.getElem_set_ne (by omega : 0 ≠ q)]
    exact hsorted p q hp' hq' hpq (by omega) hp0 (by omega)

theorem insHoleInv_finish_ge {α : Type} {lt : α → α → Bool} (hord : StrictWeakOrder lt)
    {orig xs : List α} {i j : Nat} {v : α}
    (hinv : InsHoleInv lt orig xs i (j + 1) v)
    (hge : lt v (xs[j]'(by have := hinv.2.1; have := hinv.2.2.1; omega)) = false) :
    (xs.set (j + 1) v).Perm orig ∧ PrefixSorted lt (xs.set (j + 1) v) (i + 1) := by
  rcases hinv with ⟨_, hj1i, hi, hperm, hsorted, hgt⟩
  have hj : j < xs.length := by omega
  refine ⟨hperm, ?_⟩
  intro p q hp hq hpq hqi
  have hp' : p < xs.length := by simpa using hp
  have hq' : q < xs.length := by simpa using hq
  by_cases hpj1 : p = j + 1
  · subst hpj1
    simp only [List.getElem_set_self, List.getElem_set_ne (by omega : j + 1 ≠ q)]
    exact hord.asymm v xs[q] (hgt q hq' (by omega) (by omega))
  · by_cases hqj1 : q = j + 1
    · subst hqj1
      simp only [List.getElem_set_self, List.getElem_set_ne (Ne.symm hpj1)]
      by_cases hpj : p = j
      · subst hpj; exact hge
      · exact hord.le_trans (hsorted p j hp' hj (by omega) (by omega) hpj1 (by omega)) hge
    · simp only [List.getElem_set_ne (Ne.symm hpj1), List.getElem_set_ne (Ne.symm hqj1)]
      exact hsorted p q hp' hq' hpq (by omega) hpj1 hqj1

/-- No-shift step: if `xs[0..i)` is sorted and `xs[i - 1] ≤ xs[i]`, then `xs[0..i+1)` is sorted. -/
theorem prefixSorted_step_no_shift {α : Type} {lt : α → α → Bool} (hord : StrictWeakOrder lt)
    {xs : List α} {i : Nat} (hi : i < xs.length) (hi0 : 0 < i)
    (hpref : PrefixSorted lt xs i)
    (hge : lt xs[i] (xs[i - 1]'(by omega)) = false) :
    PrefixSorted lt xs (i + 1) := by
  intro p q hp hq hpq hqi
  by_cases hqeq : q = i
  · subst q
    by_cases hpeq : p = i - 1
    · subst p; exact hge
    · exact hord.le_trans (hpref p (i - 1) hp (by omega) (by omega) (by omega)) hge
  · exact hpref p q hp hq hpq (by omega)

/-- Unguarded insertion sort guard: if a left sentinel `sent` satisfies `∀ x ∈ xs, lt x sent = false`
    and `v ∈ xs`, then the sentinel comparison `lt v sent` is `false`, guaranteeing termination
    at index `0` without a bounds check. -/
theorem unguarded_sentinel_stops {α : Type} {lt : α → α → Bool} {xs : List α} {sent v : α}
    (hsent : ∀ x ∈ xs, lt x sent = false) (hv : v ∈ xs) :
    lt v sent = false :=
  hsent v hv

/-! ## 4. Heapsort / `__partial_sort_impl` (`sift_down`, `sift_up`, `make_heap`, `sort_heap`) -/

/-- Max-heap property on the subarray `xs[0..n)` for all parent indices `p ≥ start`. -/
@[expose] def IsMaxHeapFrom {α : Type} (lt : α → α → Bool) (xs : List α) (start n : Nat) : Prop :=
  ∀ p c (hp : p < xs.length) (hc : c < xs.length),
    start ≤ p → c < n → (c = 2 * p + 1 ∨ c = 2 * p + 2) → lt xs[p] xs[c] = false

/-- Full max-heap property on `xs[0..n)`. -/
@[expose] def IsMaxHeap {α : Type} (lt : α → α → Bool) (xs : List α) (n : Nat) : Prop :=
  IsMaxHeapFrom lt xs 0 n

theorem isMaxHeapFrom_vacuous {α : Type} (lt : α → α → Bool) (xs : List α) {start n : Nat}
    (h : n ≤ 2 * start + 1) : IsMaxHeapFrom lt xs start n := by
  intro p c _ _ hsp hcn hch
  omega

/-- In a max-heap `xs[0..n)`, the root `xs[0]` dominates every element `xs[k]` for `k < n`. -/
theorem isMaxHeap_root_ge {α : Type} {lt : α → α → Bool} (hord : StrictWeakOrder lt)
    {xs : List α} {n : Nat} (hn : n ≤ xs.length) (hheap : IsMaxHeap lt xs n)
    {k : Nat} (hk : k < n) :
    lt (xs[0]'(by omega)) (xs[k]'(by omega)) = false := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero => exact hord.irrefl _
    | succ m =>
      let p := m / 2
      have hp_lt : p < m + 1 := by omega
      have hch : m + 1 = 2 * p + 1 ∨ m + 1 = 2 * p + 2 := by omega
      have hroot_p := ih p hp_lt (by omega)
      have hp_c := hheap p (m + 1) (by omega) (by omega) (Nat.zero_le p) hk hch
      exact hord.le_trans hp_c hroot_p

/-- Top-down `sift_down` hole invariant on `xs[0..n)` starting at `start ≤ hole < n`:
    - `xs.length = orig.length`, `(xs.set hole v).Perm orig`.
    - All heap edges `(p, c)` with `start ≤ p`, `c < n`, `p ≠ hole`, `c ≠ hole` hold.
    - Every ancestor edge passing *through* `hole` (`p` parent of `hole` with `start ≤ p`, `c` child
      of `hole` with `c < n`) holds transitively (`lt xs[p] xs[c] = false`), and `lt xs[p] v = false`. -/
@[expose] def SiftDownHoleInv {α : Type} (lt : α → α → Bool)
    (orig xs : List α) (start n hole : Nat) (v : α) : Prop :=
  xs.length = orig.length ∧
  start ≤ hole ∧ hole < n ∧ n ≤ xs.length ∧
  (xs.set hole v).Perm orig ∧
  (∀ p c (hp : p < xs.length) (hc : c < xs.length),
    start ≤ p → c < n → p ≠ hole → c ≠ hole → (c = 2 * p + 1 ∨ c = 2 * p + 2) →
    lt xs[p] xs[c] = false) ∧
  (∀ p (hp : p < xs.length),
    start ≤ p → (hole = 2 * p + 1 ∨ hole = 2 * p + 2) →
    lt xs[p] v = false ∧
    ∀ c (hc : c < xs.length), c < n → (c = 2 * hole + 1 ∨ c = 2 * hole + 2) →
      lt xs[p] xs[c] = false)

theorem siftDownHoleInv_init {α : Type} {lt : α → α → Bool} {orig xs : List α} {start n : Nat}
    (hperm : xs.Perm orig) (hstart : start < n) (hn : n ≤ xs.length)
    (hheap : IsMaxHeapFrom lt xs (start + 1) n) :
    SiftDownHoleInv lt orig xs start n start (xs[start]'(by omega)) := by
  refine ⟨hperm.length_eq, Nat.le_refl _, hstart, hn, ?_, ?_, ?_⟩
  · simpa [List.set_getElem_self] using hperm
  · intro p c hp hc hsp hcn hpne _ hch
    exact hheap p c hp hc (by omega) hcn hch
  · intro p _ hsp hch; omega

theorem siftDownHoleInv_step {α : Type} {lt : α → α → Bool} (hord : StrictWeakOrder lt)
    {orig xs : List α} {start n hole child : Nat} {v : α}
    (hinv : SiftDownHoleInv lt orig xs start n hole v)
    (hcn : child < n)
    (hch : child = 2 * hole + 1 ∨ child = 2 * hole + 2)
    (hmax : ∀ sib (hsib : sib < xs.length), sib < n →
      (sib = 2 * hole + 1 ∨ sib = 2 * hole + 2) →
      lt (xs[child]'(by have := hinv.2.2.2.1; omega)) xs[sib] = false)
    (hgt : lt v (xs[child]'(by have := hinv.2.2.2.1; omega)) = true) :
    SiftDownHoleInv lt orig
      (xs.set hole (xs[child]'(by have := hinv.2.2.2.1; omega))) start n child v := by
  rcases hinv with ⟨hlen, hsh, hhn, hnx, hperm, hedges, hpar⟩
  have hhole_lt : hole < xs.length := by omega
  have hchild_lt : child < xs.length := by omega
  have hne_hc : hole ≠ child := by omega
  refine ⟨by simp [hlen], by omega, hcn, by simp [hnx], ?_, ?_, ?_⟩
  · have hset : (xs.set hole xs[child]).set child v = listSwap (xs.set hole v) hole child := by
      apply List.ext_getElem (by simp [listSwap_length])
      intro k hk1 hk2
      have hk : k < xs.length := by simpa using hk1
      by_cases hkh : k = hole
      · subst k
        rw [listSwap_getElem_left _ (by simp [hhole_lt]) (by simp [hchild_lt])]
        simp [List.getElem_set_ne (Ne.symm hne_hc), List.getElem_set_ne hne_hc]
      · by_cases hkc : k = child
        · subst k
          rw [listSwap_getElem_right _ (by simp [hhole_lt]) (by simp [hchild_lt])]
          simp
        · rw [listSwap_getElem_other _ (by simp [hhole_lt]) (by simp [hchild_lt]) (by simp [hk]) hkh hkc]
          simp [List.getElem_set_ne (Ne.symm hkh), List.getElem_set_ne (Ne.symm hkc)]
    rw [hset]
    exact (listSwap_perm _ _ _).trans hperm
  · intro p c hp hc hsp hc_n hpc hcc hpc_ch
    have hp' : p < xs.length := by simpa using hp
    have hc' : c < xs.length := by simpa using hc
    by_cases hph : p = hole
    · subst p
      simp only [List.getElem_set_self, List.getElem_set_ne (by omega : hole ≠ c)]
      exact hmax c hc' hc_n hpc_ch
    · by_cases hch' : c = hole
      · subst c
        simp only [List.getElem_set_self, List.getElem_set_ne (Ne.symm hph)]
        exact (hpar p hp' hsp hpc_ch).2 child hchild_lt hcn hch
      · simp only [List.getElem_set_ne (Ne.symm hph), List.getElem_set_ne (Ne.symm hch')]
        exact hedges p c hp' hc' hsp hc_n hph hch' hpc_ch
  · intro p hp hsp hpc_ch
    have hp' : p < xs.length := by simpa using hp
    have hpeq : p = hole := by omega
    subst p
    simp only [List.getElem_set_self]
    refine ⟨hord.asymm _ _ hgt, ?_⟩
    intro c hc hc_n hcc_ch
    have hc' : c < xs.length := by simpa using hc
    simp only [List.getElem_set_ne (by omega : hole ≠ c)]
    exact hedges child c hchild_lt hc' (by omega) hc_n (by omega) (by omega) hcc_ch

theorem siftDownHoleInv_finish {α : Type} {lt : α → α → Bool}
    {orig xs : List α} {start n hole : Nat} {v : α}
    (hinv : SiftDownHoleInv lt orig xs start n hole v)
    (hdom : ∀ c (hc : c < xs.length), c < n → (c = 2 * hole + 1 ∨ c = 2 * hole + 2) →
      lt v xs[c] = false) :
    (xs.set hole v).Perm orig ∧ IsMaxHeapFrom lt (xs.set hole v) start n := by
  rcases hinv with ⟨_, hsh, hhn, hnx, hperm, hedges, hpar⟩
  refine ⟨hperm, ?_⟩
  intro p c hp hc hsp hcn hch
  have hp' : p < xs.length := by simpa using hp
  have hc' : c < xs.length := by simpa using hc
  by_cases hph : p = hole
  · subst p
    simp only [List.getElem_set_self, List.getElem_set_ne (by omega : hole ≠ c)]
    exact hdom c hc' hcn hch
  · by_cases hch' : c = hole
    · subst c
      simp only [List.getElem_set_self, List.getElem_set_ne (Ne.symm hph)]
      exact (hpar p hp' hsp hch).1
    · simp only [List.getElem_set_ne (Ne.symm hph), List.getElem_set_ne (Ne.symm hch')]
      exact hedges p c hp' hc' hsp hcn hph hch' hch

/-- Bottom-up `sift_up` hole invariant used by `libc++` Floyd `pop_heap` / `sort_heap`:
    after pushing the hole all the way to a leaf, `v` is sifted *upward* from `hole` to root. -/
@[expose] def SiftUpHoleInv {α : Type} (lt : α → α → Bool)
    (orig xs : List α) (n hole : Nat) (v : α) : Prop :=
  xs.length = orig.length ∧
  hole < n ∧ n ≤ xs.length ∧
  (xs.set hole v).Perm orig ∧
  (∀ p c (hp : p < xs.length) (hc : c < xs.length),
    c < n → p ≠ hole → c ≠ hole → (c = 2 * p + 1 ∨ c = 2 * p + 2) →
    lt xs[p] xs[c] = false) ∧
  (∀ c (hc : c < xs.length), c < n → (c = 2 * hole + 1 ∨ c = 2 * hole + 2) →
    lt v xs[c] = false ∧
    ∀ p (hp : p < xs.length), (hole = 2 * p + 1 ∨ hole = 2 * p + 2) →
      lt xs[p] xs[c] = false)

theorem siftUpHoleInv_nonvacuous {α : Type} (lt : α → α → Bool) (v : α) :
    SiftUpHoleInv lt [v] [v] 1 0 v := by
  refine ⟨rfl, by omega, by simp, by simp, ?_, ?_⟩
  · intro p c _ _ hcn _ _ hch; omega
  · intro c _ hcn hch; omega

theorem siftUpHoleInv_of_floyd_leaf {α : Type} {lt : α → α → Bool}
    {orig xs : List α} {n hole : Nat} {v : α}
    (hinv : SiftDownHoleInv lt orig xs 0 n hole v)
    (hleaf : n ≤ 2 * hole + 1) :
    SiftUpHoleInv lt orig xs n hole v := by
  rcases hinv with ⟨hlen, _, hhn, hnx, hperm, hedges, _⟩
  refine ⟨hlen, hhn, hnx, hperm, ?_, ?_⟩
  · intro p c hp hc hcn hph hch hpc
    exact hedges p c hp hc (Nat.zero_le p) hcn hph hch hpc
  · intro c _ hcn hch; omega

theorem siftUpHoleInv_step {α : Type} {lt : α → α → Bool} (hord : StrictWeakOrder lt)
    {orig xs : List α} {n hole : Nat} {v : α}
    (hinv : SiftUpHoleInv lt orig xs n hole v)
    (hpos : 0 < hole)
    (hlt : lt (xs[(hole - 1) / 2]'(by have := hinv.2.1; have := hinv.2.2.1; omega)) v = true) :
    SiftUpHoleInv lt orig
      (xs.set hole (xs[(hole - 1) / 2]'(by have := hinv.2.1; have := hinv.2.2.1; omega)))
      n ((hole - 1) / 2) v := by
  rcases hinv with ⟨hlen, hhn, hnx, hperm, hedges, hchinv⟩
  let par := (hole - 1) / 2
  have hpar_lt : par < hole := by omega
  have hpar_x : par < xs.length := by omega
  have hhole_x : hole < xs.length := by omega
  have hph_rel : hole = 2 * par + 1 ∨ hole = 2 * par + 2 := by omega
  refine ⟨by simp [hlen], by omega, by simp [hnx], ?_, ?_, ?_⟩
  · have hset : (xs.set hole xs[par]).set par v = listSwap (xs.set hole v) hole par := by
      apply List.ext_getElem (by simp [listSwap_length])
      intro k hk1 hk2
      have hk : k < xs.length := by simpa using hk1
      by_cases hkh : k = hole
      · subst k
        rw [listSwap_getElem_left _ (by simp [hhole_x]) (by simp [hpar_x])]
        simp [List.getElem_set_ne (by omega : par ≠ hole), List.getElem_set_ne (by omega : hole ≠ par)]
      · by_cases hkp : k = par
        · subst k
          rw [listSwap_getElem_right _ (by simp [hhole_x]) (by simp [hpar_x])]
          simp
        · rw [listSwap_getElem_other _ (by simp [hhole_x]) (by simp [hpar_x]) (by simp [hk]) hkh hkp]
          simp [List.getElem_set_ne (Ne.symm hkh), List.getElem_set_ne (Ne.symm hkp)]
    rw [hset]
    exact (listSwap_perm _ _ _).trans hperm
  · intro p c hp hc hcn hpp hcp hpc_ch
    have hp' : p < xs.length := by simpa using hp
    have hc' : c < xs.length := by simpa using hc
    by_cases hph : p = hole
    · subst p
      simp only [List.getElem_set_self, List.getElem_set_ne (by omega : hole ≠ c)]
      exact (hchinv c hc' hcn hpc_ch).2 par hpar_x hph_rel
    · by_cases hch : c = hole
      · subst c
        exfalso; apply hpp; omega
      · simp only [List.getElem_set_ne (Ne.symm hph), List.getElem_set_ne (Ne.symm hch)]
        exact hedges p c hp' hc' hcn hph hch hpc_ch
  · intro c hc hcn hpc_ch
    have hc' : c < xs.length := by simpa using hc
    by_cases hch : c = hole
    · subst c
      simp only [List.getElem_set_self]
      refine ⟨hord.asymm _ _ hlt, ?_⟩
      intro gp hgp hgp_par
      have hgp' : gp < xs.length := by simpa using hgp
      simp only [List.getElem_set_ne (by omega : hole ≠ gp)]
      exact hedges gp par hgp' hpar_x (by omega) (by omega) (by omega) hgp_par
    · simp only [List.getElem_set_ne (Ne.symm hch)]
      have hpc_ge : lt xs[par] xs[c] = false :=
        hedges par c hpar_x hc' hcn (by omega) hch hpc_ch
      refine ⟨hord.le_trans hpc_ge (hord.asymm _ _ hlt), ?_⟩
      intro gp hgp hgp_par
      have hgp' : gp < xs.length := by simpa using hgp
      simp only [List.getElem_set_ne (by omega : hole ≠ gp)]
      exact hord.le_trans hpc_ge (hedges gp par hgp' hpar_x (by omega) (by omega) (by omega) hgp_par)

theorem siftUpHoleInv_finish {α : Type} {lt : α → α → Bool}
    {orig xs : List α} {n hole : Nat} {v : α}
    (hinv : SiftUpHoleInv lt orig xs n hole v)
    (hstop : hole = 0 ∨
      ∀ p (hp : p < xs.length), (hole = 2 * p + 1 ∨ hole = 2 * p + 2) → lt xs[p] v = false) :
    (xs.set hole v).Perm orig ∧ IsMaxHeap lt (xs.set hole v) n := by
  rcases hinv with ⟨_, hhn, hnx, hperm, hedges, hchinv⟩
  refine ⟨hperm, ?_⟩
  intro p c hp hc _ hcn hch
  have hp' : p < xs.length := by simpa using hp
  have hc' : c < xs.length := by simpa using hc
  by_cases hph : p = hole
  · subst p
    simp only [List.getElem_set_self, List.getElem_set_ne (by omega : hole ≠ c)]
    exact (hchinv c hc' hcn hch).1
  · by_cases hch' : c = hole
    · subst c
      simp only [List.getElem_set_self, List.getElem_set_ne (Ne.symm hph)]
      rcases hstop with h0 | hge
      · omega
      · exact hge p hp' hch
    · simp only [List.getElem_set_ne (Ne.symm hph), List.getElem_set_ne (Ne.symm hch')]
      exact hedges p c hp' hc' hcn hph hch' hch

/-- One `pop_heap` step in `sort_heap`: placing the heap root `xs[0]` at `k` (with `k + 1` the
    current heap size) extends `SuffixSorted` and `PrefixLeSuffix` from `k + 1` down to `k`. -/
theorem sortHeap_pop_extends_suffix {α : Type} {lt : α → α → Bool} (hord : StrictWeakOrder lt)
    {xs ys : List α} {k : Nat}
    (hk : k + 1 ≤ xs.length)
    (hheap : IsMaxHeap lt xs (k + 1))
    (hsuf : SuffixSorted lt xs (k + 1))
    (hpl : PrefixLeSuffix lt xs (k + 1))
    (hylen : ys.length = xs.length)
    (hy_pref : (ys.take k).Perm (xs[k] :: ((xs.take (k + 1)).drop 1).take (k - 1)) ∨
               ∀ i (hi : i < k), ∃ (j : Nat) (hj : j < k + 1), ys[i]'(by omega) = xs[j]'(by omega))
    (hy_k : ys[k]'(by omega) = xs[0]'(by omega))
    (hy_suf : ∀ j (hj : j < xs.length), k + 1 ≤ j → ys[j]'(by omega) = xs[j]) :
    SuffixSorted lt ys k ∧ PrefixLeSuffix lt ys k := by
  have hmem : ∀ i (hi : i < k), ∃ (j : Nat) (hj : j < k + 1), ys[i]'(by omega) = xs[j]'(by omega) := by
    rcases hy_pref with hperm | hall
    · intro i hi
      have hmem1 : ys[i]'(by omega) ∈ ys.take k := by
        rw [List.mem_iff_getElem]
        exact ⟨i, by simp [hylen]; omega, by simp⟩
      have hmem2 := hperm.subset hmem1
      rcases List.mem_cons.mp hmem2 with heq | hmem3
      · exact ⟨k, by omega, heq⟩
      · have hmem4 := List.mem_of_mem_take hmem3
        have hmem5 := List.mem_of_mem_drop hmem4
        rw [List.mem_iff_getElem] at hmem5
        rcases hmem5 with ⟨j, hj, hjeq⟩
        simp only [List.length_take, Nat.min_eq_left hk] at hj
        exact ⟨j, hj, by simpa using hjeq.symm⟩
    · exact hall
  constructor
  · intro i j hi hj hki hij
    have hi' : i < xs.length := by omega
    have hj' : j < xs.length := by omega
    by_cases hieq : i = k
    · subst i
      rw [hy_k, hy_suf j hj' (by omega)]
      exact hpl 0 j (by omega) hj' (by omega) (by omega)
    · rw [hy_suf i hi' (by omega), hy_suf j hj' (by omega)]
      exact hsuf i j hi' hj' (by omega) hij
  · intro i j hi hj hik hkj
    have hj' : j < xs.length := by omega
    rcases hmem i hik with ⟨idx, hidx, hyi⟩
    rw [hyi]
    by_cases hjeq : j = k
    · subst j
      rw [hy_k]
      exact isMaxHeap_root_ge hord hk hheap hidx
    · rw [hy_suf j hj' (by omega)]
      exact hpl idx j (by omega) hj' hidx (by omega)

/-! ## 5. Partitioning, 64-Bit Bitsets, & Partition Join -/

/-- `xs` is partitioned around index `k`: elements before `k` are `≤ xs[k]` and elements after `k`
    are `≥ xs[k]`. -/
@[expose] def IsPartitionedAt {α : Type} (lt : α → α → Bool) (xs : List α) (k : Nat) : Prop :=
  k < xs.length ∧
  (∀ (hk : k < xs.length) i (hi : i < xs.length), i < k → lt xs[k] xs[i] = false) ∧
  (∀ (hk : k < xs.length) j (hj : j < xs.length), k < j → lt xs[j] xs[k] = false)

/-- Result of `libc++` `__partition_with_equals_on_left` around `pivot`:
    `xs[0..k)` are `≤ pivot` and `xs[k..n)` are strictly `> pivot`. -/
@[expose] def IsPartLeftResult {α : Type} (lt : α → α → Bool) (xs : List α) (pivot : α) (k : Nat) : Prop :=
  k ≤ xs.length ∧
  (∀ i (hi : i < xs.length), i < k → lt pivot xs[i] = false) ∧
  (∀ j (hj : j < xs.length), k ≤ j → lt pivot xs[j] = true)

/-- Result of `libc++` `__partition_with_equals_on_right` around `pivot`:
    `xs[0..k)` are strictly `< pivot` and `xs[k..n)` are `≥ pivot`. -/
@[expose] def IsPartRightResult {α : Type} (lt : α → α → Bool) (xs : List α) (pivot : α) (k : Nat) : Prop :=
  k ≤ xs.length ∧
  (∀ i (hi : i < xs.length), i < k → lt xs[i] pivot = true) ∧
  (∀ j (hj : j < xs.length), k ≤ j → lt xs[j] pivot = false)

/-- Loop invariant for branchless 64-bit block-swap partitioning (`__bitset_partition`):
    - `xs.Perm orig`, `1 ≤ lo ≤ hi ≤ xs.length`.
    - `xs[0]` holds the pivot (temporarily parked at index `0`), `xs[1..lo)` are `≤ pivot`,
      and `xs[hi..n)` are `≥ pivot`. -/
@[expose] def BitsetPartInv {α : Type} (lt : α → α → Bool)
    (orig xs : List α) (pivot : α) (lo hi : Nat) : Prop :=
  xs.Perm orig ∧
  1 ≤ lo ∧ lo ≤ hi ∧ hi ≤ xs.length ∧
  (∀ (h0 : 0 < xs.length), xs[0] = pivot) ∧
  (∀ i (hi_lt : i < xs.length), 1 ≤ i → i < lo → lt pivot xs[i] = false) ∧
  (∀ j (hj_lt : j < xs.length), hi ≤ j → lt xs[j] pivot = false)

theorem bitsetPartInv_init {α : Type} (lt : α → α → Bool) {orig xs : List α}
    (hperm : xs.Perm orig) (h0 : 0 < xs.length) :
    BitsetPartInv lt orig xs (xs[0]'h0) 1 xs.length :=
  ⟨hperm, Nat.le_refl 1, h0, Nat.le_refl _, fun _ => rfl,
    fun _ _ _ hlt => by omega, fun _ hj hge => by omega⟩

theorem bitsetPartInv_swap_inner {α : Type} {lt : α → α → Bool}
    {orig xs : List α} {pivot : α} {lo hi a b : Nat}
    (hinv : BitsetPartInv lt orig xs pivot lo hi)
    (ha : lo ≤ a) (hab : a < b) (hb : b < hi) :
    BitsetPartInv lt orig (listSwap xs a b) pivot lo hi := by
  rcases hinv with ⟨hperm, h1lo, hlohi, hhi, hp0, hL, hR⟩
  have ha_lt : a < xs.length := by omega
  have hb_lt : b < xs.length := by omega
  refine ⟨(listSwap_perm xs a b).trans hperm, h1lo, hlohi, by rw [listSwap_length]; exact hhi, ?_, ?_, ?_⟩
  · intro h0
    rw [listSwap_getElem_other xs ha_lt hb_lt (by omega) (by omega) (by omega)]
    exact hp0 (by omega)
  · intro i hi_lt h1i hilo
    have hi' : i < xs.length := by rwa [listSwap_length] at hi_lt
    rw [listSwap_getElem_other xs ha_lt hb_lt hi' (by omega) (by omega)]
    exact hL i hi' h1i hilo
  · intro j hj_lt hhij
    have hj' : j < xs.length := by rwa [listSwap_length] at hj_lt
    rw [listSwap_getElem_other xs ha_lt hb_lt hj' (by omega) (by omega)]
    exact hR j hj' hhij

/-- Final pivot placement in `__bitset_partition`: once `lo = hi`, swapping `xs[0]` (the parked
    pivot) with `xs[lo - 1]` produces `IsPartitionedAt lt _ (lo - 1)`. -/
theorem bitsetPartInv_finish_pivot {α : Type} {lt : α → α → Bool} (hord : StrictWeakOrder lt)
    {orig xs : List α} {pivot : α} {lo : Nat}
    (hinv : BitsetPartInv lt orig xs pivot lo lo) :
    let ys := listSwap xs 0 (lo - 1)
    ys.Perm orig ∧ IsPartitionedAt lt ys (lo - 1) := by
  have _ := hord
  rcases hinv with ⟨hperm, h1lo, _, hlo_len, hp0, hL, hR⟩
  have h0_lt : 0 < xs.length := by omega
  have hk_lt : lo - 1 < xs.length := by omega
  refine ⟨(listSwap_perm xs 0 (lo - 1)).trans hperm, ?_, ?_, ?_⟩
  · rw [listSwap_length]; exact hk_lt
  · intro _ i hi hil
    have hi' : i < xs.length := by rwa [listSwap_length] at hi
    rw [listSwap_getElem_right xs h0_lt hk_lt, hp0 h0_lt]
    by_cases hi0 : i = 0
    · subst i
      rw [listSwap_getElem_left xs h0_lt hk_lt]
      exact hL (lo - 1) hk_lt (by omega) (by omega)
    · rw [listSwap_getElem_other xs h0_lt hk_lt hi' hi0 (by omega)]
      exact hL i hi' (by omega) (by omega)
  · intro _ j hj hkj
    have hj' : j < xs.length := by rwa [listSwap_length] at hj
    rw [listSwap_getElem_right xs h0_lt hk_lt, hp0 h0_lt]
    rw [listSwap_getElem_other xs h0_lt hk_lt hj' (by omega) (by omega)]
    exact hR j hj' (by omega)

/-- Join theorem: if `xs` is partitioned at `k` and both `xs.take k` and `xs.drop (k + 1)` are
    sorted, then `xs` is sorted. -/
theorem sortedBy_of_partition_join {α : Type} {lt : α → α → Bool} (hord : StrictWeakOrder lt)
    {xs : List α} {k : Nat}
    (hpart : IsPartitionedAt lt xs k)
    (hL : SortedBy lt (xs.take k))
    (hR : SortedBy lt (xs.drop (k + 1))) :
    SortedBy lt xs := by
  rcases hpart with ⟨hk, hle, hge⟩
  have hsplit : xs = xs.take k ++ xs[k] :: xs.drop (k + 1) := by
    conv => lhs; rw [← List.take_append_drop k xs]
    congr 1
    exact List.drop_eq_getElem_cons hk
  rw [hsplit]
  apply sortedBy_append_pivot hord hL hR
  · intro a ha
    rw [List.mem_iff_getElem] at ha
    rcases ha with ⟨i, hi, rfl⟩
    simp only [List.length_take, Nat.min_eq_left (Nat.le_of_lt hk)] at hi
    simpa [List.getElem_take] using hle hk i (by omega) hi
  · intro b hb
    rw [List.mem_iff_getElem] at hb
    rcases hb with ⟨j, hj, rfl⟩
    simp only [List.length_drop] at hj
    simpa [List.getElem_drop] using hge hk (k + 1 + j) (by omega) (by omega)

/-- Equal-pivot join theorem (used in `__introsort`'s `leftmost = false` sentinel-equal arm):
    when `xs[0..k)` are all equivalent to `pivot` and `xs[k..n)` are `≥ pivot` and sorted,
    the whole list `xs` is sorted. -/
theorem sortedBy_of_equal_pivot_join {α : Type} {lt : α → α → Bool} (hord : StrictWeakOrder lt)
    {xs : List α} {pivot : α} {k : Nat}
    (hk : k ≤ xs.length)
    (hEqL : ∀ i (hi : i < xs.length), i < k → lt xs[i] pivot = false ∧ lt pivot xs[i] = false)
    (hGeR : ∀ j (hj : j < xs.length), k ≤ j → lt xs[j] pivot = false)
    (hR : SortedBy lt (xs.drop k)) :
    SortedBy lt xs := by
  rw [← List.take_append_drop k xs]
  apply sortedBy_append_all_le
  · apply sortedBy_all_equiv hord (p := pivot)
    intro x hx
    rw [List.mem_iff_getElem] at hx
    rcases hx with ⟨i, hi, rfl⟩
    simp only [List.length_take, Nat.min_eq_left hk] at hi
    simpa [List.getElem_take] using hEqL i (by omega) hi
  · exact hR
  · intro a ha b hb
    rw [List.mem_iff_getElem] at ha hb
    rcases ha with ⟨i, hi, rfl⟩
    rcases hb with ⟨j, hj, rfl⟩
    simp only [List.length_take, Nat.min_eq_left hk] at hi
    simp only [List.length_drop] at hj
    have h1 := (hEqL i (by omega) hi).2
    have h2 := hGeR (k + j) (by omega) (by omega)
    simpa [List.getElem_take, List.getElem_drop] using hord.le_trans h1 h2

/-! ### 5.1. 64-Bit Bitset Operations for `__bitset_partition` -/

/-- Count leading zeros of a 64-bit word (exact match for AArch64 `CLZ Xd, Xn`). -/
@[expose] def clz64 (x : BitVec 64) : Nat :=
  let rec go : Nat → Nat
    | 0 => 64
    | k + 1 => if x.getLsbD k then 63 - k else go k
  go 64

/-- Count trailing zeros of a 64-bit word (exact match for AArch64 `RBIT` + `CLZ`). -/
@[expose] def ctz64 (x : BitVec 64) : Nat :=
  let rec go : Nat → Nat
    | 0 => 64
    | k + 1 => if x.getLsbD (63 - k) then 63 - k else go k
  go 64

/-- Highest set bit index of a non-zero 64-bit word (`63 - clz64 x`). -/
@[expose] def hb64 (x : BitVec 64) : Nat := 63 - clz64 x

private theorem ctz64_go_spec (x : BitVec 64) :
    ∀ n, n ≤ 64 →
      (ctz64.go x n = 64 ∧ ∀ i, 64 - n ≤ i → i < 64 → x.getLsbD i = false) ∨
      (64 - n ≤ ctz64.go x n ∧ ctz64.go x n < 64 ∧
        x.getLsbD (ctz64.go x n) = true ∧
        ∀ i, 64 - n ≤ i → i < ctz64.go x n → x.getLsbD i = false) := by
  intro n
  induction n with
  | zero =>
    intro _
    exact Or.inl ⟨rfl, fun i hi1 hi2 => by omega⟩
  | succ k ih =>
    intro hk
    unfold ctz64.go
    cases hbit : x.getLsbD (63 - k) with
    | true =>
      simp only [↓reduceIte]
      refine Or.inr ⟨by omega, by omega, hbit, fun i hi1 hi2 => by omega⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rcases ih (by omega) with ⟨h64, hall⟩ | ⟨hlo, hhi, htrue, hbelow⟩
      · refine Or.inl ⟨h64, fun i hi1 hi2 => ?_⟩
        by_cases heq : i = 63 - k
        · subst i; exact hbit
        · exact hall i (by omega) hi2
      · refine Or.inr ⟨by omega, hhi, htrue, fun i hi1 hi2 => ?_⟩
        by_cases heq : i = 63 - k
        · subst i; exact hbit
        · exact hbelow i (by omega) hi2

theorem ctz64_spec {x : BitVec 64} (hne : x ≠ 0#64) :
    ctz64 x < 64 ∧ x.getLsbD (ctz64 x) = true ∧
    ∀ i < ctz64 x, x.getLsbD i = false := by
  rcases ctz64_go_spec x 64 (Nat.le_refl _) with ⟨_, hall⟩ | ⟨_, hhi, htrue, hbelow⟩
  · exfalso; apply hne
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hall i (Nat.zero_le _) hi]
  · exact ⟨hhi, htrue, fun i hi => hbelow i (Nat.zero_le _) hi⟩

theorem ctz64_zero : ctz64 0#64 = 64 := by decide

private theorem clz64_go_spec (x : BitVec 64) :
    ∀ n, n ≤ 64 →
      (clz64.go x n = 64 ∧ ∀ i, i < n → x.getLsbD i = false) ∨
      (64 - n ≤ clz64.go x n ∧ clz64.go x n < 64 ∧
        x.getLsbD (63 - clz64.go x n) = true ∧
        ∀ i, 63 - clz64.go x n < i → i < n → x.getLsbD i = false) := by
  intro n
  induction n with
  | zero =>
    intro _
    exact Or.inl ⟨rfl, fun i hi => by omega⟩
  | succ k ih =>
    intro hk
    unfold clz64.go
    cases hbit : x.getLsbD k with
    | true =>
      simp only [↓reduceIte]
      have heq : 63 - (63 - k) = k := by omega
      exact Or.inr ⟨by omega, by omega, by rwa [heq], fun i hi1 hi2 => by omega⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rcases ih (by omega) with ⟨h64, hall⟩ | ⟨hlo, hhi, htrue, habove⟩
      · refine Or.inl ⟨h64, fun i hi => ?_⟩
        by_cases heq : i = k
        · subst i; exact hbit
        · exact hall i (by omega)
      · refine Or.inr ⟨by omega, hhi, htrue, fun i hi1 hi2 => ?_⟩
        by_cases heq : i = k
        · subst i; exact hbit
        · exact habove i hi1 (by omega)

theorem clz64_spec {x : BitVec 64} (hne : x ≠ 0#64) :
    clz64 x < 64 ∧ x.getLsbD (63 - clz64 x) = true ∧
    ∀ i, 63 - clz64 x < i → i < 64 → x.getLsbD i = false := by
  rcases clz64_go_spec x 64 (Nat.le_refl _) with ⟨_, hall⟩ | ⟨_, hhi, htrue, habove⟩
  · exfalso; apply hne
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hall i hi]
  · exact ⟨hhi, htrue, habove⟩

theorem clz64_zero : clz64 0#64 = 64 := by decide

/-- Clearing the lowest set bit (`m &&& (m - 1#64)`) strictly decreases `.toNat` for `m ≠ 0`. -/
theorem bv64_clear_lsb_lt {m : BitVec 64} (hne : m ≠ 0#64) :
    (m &&& (m - 1#64)).toNat < m.toNat := by
  have hpos : 0 < m.toNat := by
    apply Nat.pos_of_ne_zero
    intro h0
    apply hne; apply BitVec.eq_of_toNat_eq; simpa using h0
  have hsub : (m - 1#64).toNat = m.toNat - 1 := by
    bv_omega
  have hle : (m &&& (m - 1#64)).toNat ≤ (m - 1#64).toNat := by
    rw [BitVec.toNat_and]
    exact Nat.and_le_right
  omega

/-- Clearing any set bit `k` via `m &&& ~~~(1#64 <<< k)` strictly decreases `.toNat`. -/
theorem bv64_bic_set_bit_lt {m : BitVec 64} {k : Nat} (hk : k < 64) (hbit : m.getLsbD k = true) :
    (m &&& ~~~(1#64 <<< k)).toNat < m.toNat := by
  have hle : (m &&& ~~~(1#64 <<< k)).toNat ≤ m.toNat := by
    rw [BitVec.toNat_and]; exact Nat.and_le_left
  have hne : m &&& ~~~(1#64 <<< k) ≠ m := by
    intro heq
    have hb := congrArg (fun v => v.getLsbD k) heq
    rw [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft] at hb
    simp [hk] at hb hbit
    rw [hbit] at hb; cases hb
  have hneNat : (m &&& ~~~(1#64 <<< k)).toNat ≠ m.toNat := fun h => hne (BitVec.eq_of_toNat_eq h)
  omega

/-- `m &&& (m - 1#64)` preserves all bits strictly above `ctz64 m` and clears `ctz64 m` (and below). -/
theorem bv64_clear_lsb_getLsbD {m : BitVec 64} (hne : m ≠ 0#64) {i : Nat} (hi : i < 64) :
    (m &&& (m - 1#64)).getLsbD i = (if i == ctz64 m then false else m.getLsbD i) := by
  rcases ctz64_spec hne with ⟨hctz_lt, hctz_true, hbelow⟩
  have hsub_eq : m - 1#64 = m ^^^ ((1#64 <<< (ctz64 m + 1)) - 1#64) := by
    -- `m` has `0`s in bits `0..ctz-1` and `1` at bit `ctz`; subtracting `1` flips exactly bits `0..ctz`.
    have hdvd : 2 ^ ctz64 m ∣ m.toNat := by
      rw [Nat.dvd_iff_mod_eq_zero]
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_mod_two_pow]
      by_cases hjl : j < ctz64 m
      · simp [hjl]
        have := hbelow j hjl
        simpa [BitVec.getLsbD] using this
      · simp [hjl]
    have hodd : (m.toNat / 2 ^ ctz64 m) % 2 = 1 := by
      have ht := hctz_true
      rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq] at ht
      simpa using ht
    have hpow_pos : 0 < 2 ^ ctz64 m := Nat.pow_pos (by omega)
    have hpow_le : 2 ^ ctz64 m ≤ m.toNat :=
      Nat.ge_two_pow_of_testBit (by simpa [BitVec.getLsbD] using hctz_true)
    have hlt2 : 2 ^ ctz64 m < 2 ^ (ctz64 m + 1) := by
      rw [Nat.pow_succ]; omega
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have hm1_toNat : (m - 1#64).toNat = m.toNat - 1 := by
      bv_omega
    have hbit_m1 : (m - 1#64).getLsbD j = (m.toNat - 1).testBit j := by
      rw [BitVec.getLsbD, hm1_toNat]
    have hmask_bit : ((1#64 <<< (ctz64 m + 1)) - 1#64).getLsbD j = decide (j ≤ ctz64 m) := by
      by_cases h63 : ctz64 m = 63
      · rw [h63]
        have hval : (1#64 <<< (63 + 1)) - 1#64 = BitVec.allOnes 64 := by decide
        rw [hval, BitVec.getLsbD_allOnes]
        simp [hj, show j ≤ 63 by omega]
      · have hlt64 : ctz64 m + 1 < 64 := by omega
        have hpow_lt : 2 ^ (ctz64 m + 1) < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hlt64
        have htoNat : ((1#64 <<< (ctz64 m + 1)) - 1#64).toNat = 2 ^ (ctz64 m + 1) - 1 := by
          have hsh : (1#64 <<< (ctz64 m + 1)).toNat = 2 ^ (ctz64 m + 1) := by
            rw [BitVec.toNat_shiftLeft]; simp [Nat.shiftLeft_eq, Nat.mod_eq_of_lt hpow_lt]
          rw [BitVec.toNat_sub, hsh]
          have h1 : 1 ≤ 2 ^ (ctz64 m + 1) := Nat.one_le_pow _ _ (by omega)
          simp only [BitVec.toNat_ofNat]
          omega
        rw [BitVec.getLsbD, htoNat, Nat.testBit_two_pow_sub_one]
        simp [show (j < ctz64 m + 1) ↔ (j ≤ ctz64 m) by omega]
    rw [BitVec.getLsbD_xor, hbit_m1, hmask_bit]
    have hm_decomp : m.toNat =
        2 ^ (ctz64 m + 1) * (m.toNat / 2 ^ (ctz64 m + 1)) + 2 ^ ctz64 m := by
      have h1 : m.toNat = (m.toNat / 2 ^ ctz64 m) * 2 ^ ctz64 m :=
        (Nat.div_mul_cancel hdvd).symm
      have h2 : m.toNat / 2 ^ ctz64 m = 2 * ((m.toNat / 2 ^ ctz64 m) / 2) + 1 := by omega
      have h3 : (m.toNat / 2 ^ ctz64 m) / 2 = m.toNat / 2 ^ (ctz64 m + 1) := by
        rw [Nat.div_div_eq_div_mul, Nat.pow_succ]
      rw [h3] at h2
      conv => lhs; rw [h1, h2, Nat.add_mul, Nat.one_mul]
      rw [Nat.pow_succ]
      have : 2 * (m.toNat / (2 ^ ctz64 m * 2)) * 2 ^ ctz64 m =
          2 ^ ctz64 m * 2 * (m.toNat / (2 ^ ctz64 m * 2)) := by
        rw [Nat.mul_comm 2, Nat.mul_assoc, Nat.mul_comm 2 (2 ^ ctz64 m), Nat.mul_comm]
      omega
    have hdecomp : m.toNat - 1 =
        2 ^ (ctz64 m + 1) * (m.toNat / 2 ^ (ctz64 m + 1)) + (2 ^ ctz64 m - 1) := by
      omega
    by_cases hlt : j < ctz64 m
    · have hlo : j ≤ ctz64 m := by omega
      have hb0 := hbelow j hlt
      simp only [hlo, decide_true, hb0, Bool.false_xor]
      rw [hdecomp, Nat.testBit_two_pow_mul_add _ (by omega : 2 ^ ctz64 m - 1 < 2 ^ (ctz64 m + 1))]
      have : j < ctz64 m + 1 := by omega
      simp [this, Nat.testBit_two_pow_sub_one, hlt]
    · by_cases heq : j = ctz64 m
      · subst j
        simp only [Nat.le_refl, decide_true, hctz_true, Bool.true_xor]
        rw [hdecomp, Nat.testBit_two_pow_mul_add _ (by omega : 2 ^ ctz64 m - 1 < 2 ^ (ctz64 m + 1))]
        have : ctz64 m < ctz64 m + 1 := by omega
        simp [this, Nat.testBit_two_pow_sub_one]
      · have hgt : ¬ (j ≤ ctz64 m) := by omega
        simp only [hgt, decide_false, Bool.xor_false]
        rw [hdecomp]
        conv => rhs; rw [BitVec.getLsbD, hm_decomp]
        rw [Nat.testBit_two_pow_mul_add _ (by omega : 2 ^ ctz64 m - 1 < 2 ^ (ctz64 m + 1))]
        rw [Nat.testBit_two_pow_mul_add _ hlt2]
        simp [show ¬ (j < ctz64 m + 1) by omega]
  rw [hsub_eq, BitVec.getLsbD_and, BitVec.getLsbD_xor]
  by_cases heq : i = ctz64 m
  · subst heq
    have h1 : ((1#64 <<< (ctz64 m + 1)) - 1#64).getLsbD (ctz64 m) = true := by
      by_cases h63 : ctz64 m = 63
      · rw [h63]; decide
      · have hlt64 : ctz64 m + 1 < 64 := by omega
        have hpow_lt : 2 ^ (ctz64 m + 1) < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hlt64
        have htoNat : ((1#64 <<< (ctz64 m + 1)) - 1#64).toNat = 2 ^ (ctz64 m + 1) - 1 := by
          have hsh : (1#64 <<< (ctz64 m + 1)).toNat = 2 ^ (ctz64 m + 1) := by
            rw [BitVec.toNat_shiftLeft]; simp [Nat.shiftLeft_eq, Nat.mod_eq_of_lt hpow_lt]
          rw [BitVec.toNat_sub, hsh]
          have h1 : 1 ≤ 2 ^ (ctz64 m + 1) := Nat.one_le_pow _ _ (by omega)
          simp only [BitVec.toNat_ofNat]; omega
        rw [BitVec.getLsbD, htoNat, Nat.testBit_two_pow_sub_one]; simp
    simp [hctz_true, h1]
  · simp only [beq_iff_eq, heq, ↓reduceIte]
    by_cases hlt : i < ctz64 m
    · simp [hbelow i hlt]
    · have h0 : ((1#64 <<< (ctz64 m + 1)) - 1#64).getLsbD i = false := by
        have hlt64 : ctz64 m + 1 < 64 := by omega
        have hpow_lt : 2 ^ (ctz64 m + 1) < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hlt64
        have htoNat : ((1#64 <<< (ctz64 m + 1)) - 1#64).toNat = 2 ^ (ctz64 m + 1) - 1 := by
          have hsh : (1#64 <<< (ctz64 m + 1)).toNat = 2 ^ (ctz64 m + 1) := by
            rw [BitVec.toNat_shiftLeft]; simp [Nat.shiftLeft_eq, Nat.mod_eq_of_lt hpow_lt]
          rw [BitVec.toNat_sub, hsh]
          have h1 : 1 ≤ 2 ^ (ctz64 m + 1) := Nat.one_le_pow _ _ (by omega)
          simp only [BitVec.toNat_ofNat]; omega
        rw [BitVec.getLsbD, htoNat, Nat.testBit_two_pow_sub_one]
        simp [show ¬ (i < ctz64 m + 1) by omega]
      rw [h0, Bool.xor_false, Bool.and_self]

/-! ## 6. `__introsort` Depth-Bounded Recursion -/

/-- `libc++` initial depth limit `2 * floor(log2(n))` (`0` for `n = 0`), matching
    `2 * (63 - clz64(n))` in `std::__1::__sort`. -/
@[expose] def introsortDepth (n : Nat) : Nat :=
  if n = 0 then 0 else 2 * Nat.log2 n

theorem clz64_eq_63_sub_log2 {n : Nat} (hpos : 0 < n) (hlt : n < 2 ^ 64) :
    clz64 (BitVec.ofNat 64 n) = 63 - Nat.log2 n := by
  have hne : BitVec.ofNat 64 n ≠ 0#64 := by
    intro h
    have := congrArg BitVec.toNat h
    simp [Nat.mod_eq_of_lt hlt] at this
    omega
  rcases clz64_spec hne with ⟨hclz_lt, hbit, habove⟩
  let b := 63 - clz64 (BitVec.ofNat 64 n)
  have hbit_n : n.testBit b = true := by
    simpa [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] using hbit
  have hge_pow : 2 ^ b ≤ n := Nat.ge_two_pow_of_testBit hbit_n
  have hlt_pow : n < 2 ^ (b + 1) := by
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    by_cases hi64 : i < 64
    · have h0 := habove i (by omega) hi64
      simpa [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] using h0
    · apply Nat.testBit_lt_two_pow
      have hle64 : 2 ^ 64 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
      omega
  have hlog : Nat.log2 n = b := by
    apply Nat.le_antisymm
    · exact Nat.le_of_lt_succ ((Nat.log2_lt (by omega)).mpr hlt_pow)
    · exact (Nat.le_log2 (by omega)).mpr hge_pow
  omega

theorem introsortDepth_eq_two_mul_63_sub_clz {n : Nat} (hpos : 0 < n) (hlt : n < 2 ^ 64) :
    introsortDepth n = 2 * (63 - clz64 (BitVec.ofNat 64 n)) := by
  have hclz := clz64_eq_63_sub_log2 hpos hlt
  have hlog_lt : Nat.log2 n < 64 := (Nat.log2_lt (by omega)).mpr hlt
  simp only [introsortDepth, show n ≠ 0 by omega, ↓reduceIte]
  omega

theorem introsortDepth_lt_127 {n : Nat} (hlt : n < 2 ^ 64) :
    introsortDepth n < 127 := by
  by_cases h0 : n = 0
  · simp [introsortDepth, h0]
  · have hlog_lt : Nat.log2 n < 64 := (Nat.log2_lt h0).mpr hlt
    simp only [introsortDepth, h0, ↓reduceIte]
    omega

/-- Recursive `__introsort` step: given a partitioned array `ys` at pivot `k` (`ys.Perm orig`),
    sorting the left slice `ys.take k` to `leftS` and the right slice `ys.drop (k + 1)` to `rightS`
    yields `leftS ++ ys[k] :: rightS` which is a sorted permutation of `orig`. -/
theorem introsort_rec_join {α : Type} {lt : α → α → Bool} (hord : StrictWeakOrder lt)
    {orig ys leftS rightS : List α} {k : Nat}
    (hperm : ys.Perm orig)
    (hpart : IsPartitionedAt lt ys k)
    (hL_perm : leftS.Perm (ys.take k)) (hL_sort : SortedBy lt leftS)
    (hR_perm : rightS.Perm (ys.drop (k + 1))) (hR_sort : SortedBy lt rightS) :
    (leftS ++ ys[k]'(hpart.1) :: rightS).Perm orig ∧
    SortedBy lt (leftS ++ ys[k]'(hpart.1) :: rightS) := by
  rcases hpart with ⟨hk, hle, hge⟩
  have hsplit : ys = ys.take k ++ ys[k] :: ys.drop (k + 1) := by
    conv => lhs; rw [← List.take_append_drop k ys]
    congr 1
    exact List.drop_eq_getElem_cons hk
  constructor
  · have hp1 : (leftS ++ ys[k] :: rightS).Perm (ys.take k ++ ys[k] :: ys.drop (k + 1)) :=
      hL_perm.append (List.Perm.cons _ hR_perm)
    rw [← hsplit] at hp1
    exact hp1.trans hperm
  · apply sortedBy_append_pivot hord hL_sort hR_sort
    · intro a ha
      have ha' := hL_perm.subset ha
      rw [List.mem_iff_getElem] at ha'
      rcases ha' with ⟨i, hi, rfl⟩
      simp only [List.length_take, Nat.min_eq_left (Nat.le_of_lt hk)] at hi
      simpa [List.getElem_take] using hle hk i (by omega) hi
    · intro b hb
      have hb' := hR_perm.subset hb
      rw [List.mem_iff_getElem] at hb'
      rcases hb' with ⟨j, hj, rfl⟩
      simp only [List.length_drop] at hj
      simpa [List.getElem_drop] using hge hk (k + 1 + j) (by omega) (by omega)

/-- Sentinel bound for the right partition in `__introsort`: every element in `ys.drop (k + 1)`
    is `≥ ys[k]`, so `ys[k]` serves as a valid left sentinel (`leftmost = false`) for the right
    tail-loop iteration. -/
theorem introsort_right_sentinel {α : Type} {lt : α → α → Bool} {ys : List α} {k : Nat}
    (hpart : IsPartitionedAt lt ys k) :
    ∀ x ∈ ys.drop (k + 1), lt x (ys[k]'(hpart.1)) = false := by
  intro x hx
  rw [List.mem_iff_getElem] at hx
  rcases hx with ⟨j, hj, rfl⟩
  simp only [List.length_drop] at hj
  simpa [List.getElem_drop] using hpart.2.2 hpart.1 (k + 1 + j) (by omega) (by omega)

/-- Sentinel preservation under permutation: if `sent ≤ x` for all `x ∈ xs` and `ys.Perm xs`,
    then `sent ≤ y` for all `y ∈ ys`. -/
theorem sentinel_of_perm {α : Type} {lt : α → α → Bool} {xs ys : List α} {sent : α}
    (hperm : ys.Perm xs) (hsent : ∀ x ∈ xs, lt x sent = false) :
    ∀ y ∈ ys, lt y sent = false :=
  fun y hy => hsent y (hperm.subset hy)

end VerifiedLibraries.Libcxx.Pure.Introsort

end
