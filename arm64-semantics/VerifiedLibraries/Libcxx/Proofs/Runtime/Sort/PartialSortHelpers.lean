/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V5
public import VerifiedLibraries.Libcxx.Proofs.Pure.Introsort

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx.Sort

open ProofLib.V4 ProofLib.Core.V5
open VerifiedLibraries.Libcxx.Pure.Introsort

public section

/-! ## 1. Uniqueness of Sorted `List (BitVec 16)` -/

/-- Canonical sorted permutation of a `List (BitVec 16)` via `List.mergeSort`. -/
@[expose] def u16CanonicalSorted (xs : List (BitVec 16)) : List (BitVec 16) :=
  xs.mergeSort (fun a b => decide (a ≤ b))

theorem u16CanonicalSorted_perm (xs : List (BitVec 16)) :
    (u16CanonicalSorted xs).Perm xs :=
  List.mergeSort_perm xs (fun a b => decide (a ≤ b))

theorem u16CanonicalSorted_pairwise (xs : List (BitVec 16)) :
    (u16CanonicalSorted xs).Pairwise (· ≤ ·) := by
  have hBool : (u16CanonicalSorted xs).Pairwise (fun a b => decide (a ≤ b) = true) :=
    List.pairwise_mergeSort
      (le := fun a b : BitVec 16 => decide (a ≤ b))
      (fun a b c hab hbc => by
        simp only [decide_eq_true_eq] at hab hbc ⊢
        exact BitVec.le_trans hab hbc)
      (fun a b => by
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        exact BitVec.le_total a b)
      xs
  exact hBool.imp (fun {a b} h => of_decide_eq_true h)

theorem u16_eq_canonicalSorted {orig xs : List (BitVec 16)}
    (hperm : xs.Perm orig) (hpair : xs.Pairwise (· ≤ ·)) :
    xs = u16CanonicalSorted orig :=
  List.Perm.eq_of_pairwise
    (fun _ _ _ _ hab hba => BitVec.le_antisymm hab hba)
    hpair
    (u16CanonicalSorted_pairwise orig)
    (hperm.trans (u16CanonicalSorted_perm orig).symm)

/-! ## 2. Pure Heap & Floyd `pop_heap` Lemmas -/

/-- `SiftDownHoleInv` step under weak dominance `lt xs[child] v = false` (matching LLVM's `>=u`
    loop condition in `make_heap`'s `__sift_down`). -/
theorem siftDownHoleInv_step_le {α : Type} {lt : α → α → Bool}
    {orig xs : List α} {start n hole child : Nat} {v : α}
    (hinv : SiftDownHoleInv lt orig xs start n hole v)
    (hcn : child < n)
    (hch : child = 2 * hole + 1 ∨ child = 2 * hole + 2)
    (hmax : ∀ sib (hsib : sib < xs.length), sib < n →
      (sib = 2 * hole + 1 ∨ sib = 2 * hole + 2) →
      lt (xs[child]'(by have := hinv.2.2.2.1; omega)) xs[sib] = false)
    (hge : lt (xs[child]'(by have := hinv.2.2.2.1; omega)) v = false) :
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
    refine ⟨hge, ?_⟩
    intro c hc hc_n hcc_ch
    have hc' : c < xs.length := by simpa using hc
    simp only [List.getElem_set_ne (by omega : hole ≠ c)]
    exact hedges child c hchild_lt hc' (by omega) hc_n (by omega) (by omega) hcc_ch

theorem isMaxHeap_shrink {α : Type} {lt : α → α → Bool} {xs : List α} {m n : Nat}
    (h : IsMaxHeap lt xs n) (hmn : m ≤ n) : IsMaxHeap lt xs m :=
  fun p c hp hc hsp hcm hch => h p c hp hc hsp (by omega) hch

theorem siftUpHoleInv_push_last {α : Type} {lt : α → α → Bool} {orig xs : List α} {n : Nat}
    (hperm : xs.Perm orig) (hn2 : 2 ≤ n) (hn : n ≤ xs.length)
    (hheap : IsMaxHeap lt xs (n - 1)) :
    SiftUpHoleInv lt orig xs n (n - 1) (xs[n - 1]'(by omega)) := by
  refine ⟨hperm.length_eq, by omega, hn, ?_, ?_, ?_⟩
  · simpa [List.set_getElem_self] using hperm
  · intro p c hp hc hcn _ hcne hch
    exact hheap p c hp hc (Nat.zero_le p) (by omega) hch
  · intro c _ hcn hch
    omega

theorem suffixSorted_vacuous {α : Type} (lt : α → α → Bool) (xs : List α) :
    SuffixSorted lt xs xs.length := by
  intro i j _ hj hki hij; omega

theorem prefixLeSuffix_vacuous {α : Type} (lt : α → α → Bool) (xs : List α) :
    PrefixLeSuffix lt xs xs.length := by
  intro i j _ hj _ hkj; omega

/-- Helper: setting an element at index `i < len` preserves `xs.drop len`. -/
theorem list_drop_set_of_lt {α : Type} (xs : List α) {i len : Nat} (hi : i < len) (v : α) :
    (xs.set i v).drop len = xs.drop len := by
  apply List.ext_getElem (by simp)
  intro k _ _
  simp [List.getElem_drop, List.getElem_set_ne (by omega : i ≠ len + k)]

/-- Helper: if `ys.Perm xs` and `ys.drop len = xs.drop len`, then `(ys.take len).Perm (xs.take len)`. -/
theorem list_perm_take_of_drop_eq {α : Type} {xs ys : List α} {len : Nat}
    (hperm : ys.Perm xs) (hdrop : ys.drop len = xs.drop len) :
    (ys.take len).Perm (xs.take len) := by
  have h1 : (ys.take len ++ ys.drop len).Perm (xs.take len ++ xs.drop len) := by
    simpa [List.take_append_drop] using hperm
  rw [hdrop] at h1
  exact (List.perm_append_right_iff (xs.drop len)).mp h1

/-- Floyd bottom-up `pop_heap` downward-pass hole invariant on `xs[0..len)`:
    `xs₀` is the max-heap at the start of the `pop_heap` iteration (with root `xs₀[0]`).
    Every step copies the larger child into `hole`, pushing `hole` from `0` down to a leaf. -/
@[expose] def FloydPopInv (xs₀ xs : List (BitVec 16)) (len hole : Nat) : Prop :=
  xs.length = xs₀.length ∧
  hole < len ∧ len ≤ xs.length ∧
  (∀ h0 : 0 < xs₀.length, (xs.set hole (xs₀[0]'h0)).Perm xs₀) ∧
  xs.drop len = xs₀.drop len ∧
  (∀ p c (hp : p < xs.length) (hc : c < xs.length),
    c < len → p ≠ hole → c ≠ hole → (c = 2 * p + 1 ∨ c = 2 * p + 2) →
    u16Lt xs[p] xs[c] = false) ∧
  (∀ p (hp : p < xs.length),
    (hole = 2 * p + 1 ∨ hole = 2 * p + 2) →
    ∀ c (hc : c < xs.length), c < len → (c = 2 * hole + 1 ∨ c = 2 * hole + 2) →
      u16Lt xs[p] xs[c] = false)

theorem floydPopInv_init {xs₀ : List (BitVec 16)} {len : Nat}
    (hlen2 : 2 ≤ len) (hlen : len ≤ xs₀.length) (hheap : IsMaxHeap u16Lt xs₀ len) :
    FloydPopInv xs₀ xs₀ len 0 := by
  refine ⟨rfl, by omega, hlen, ?_, rfl, ?_, ?_⟩
  · intro h0
    simp [List.set_getElem_self]
  · intro p c hp hc hcl _ _ hch
    exact hheap p c hp hc (Nat.zero_le p) hcl hch
  · intro p _ hch; omega

theorem floydPopInv_step {xs₀ xs : List (BitVec 16)} {len hole child : Nat}
    (hinv : FloydPopInv xs₀ xs len hole)
    (hcn : child < len)
    (hch : child = 2 * hole + 1 ∨ child = 2 * hole + 2)
    (hmax : ∀ sib (hsib : sib < xs.length), sib < len →
      (sib = 2 * hole + 1 ∨ sib = 2 * hole + 2) →
      u16Lt (xs[child]'(by have := hinv.2.2.1; omega)) xs[sib] = false) :
    FloydPopInv xs₀ (xs.set hole (xs[child]'(by have := hinv.2.2.1; omega))) len child := by
  rcases hinv with ⟨hlen, hhl, hlx, hperm, hdrop, hedges, hpar⟩
  have hhole_lt : hole < xs.length := by omega
  have hchild_lt : child < xs.length := by omega
  have hne_hc : hole ≠ child := by omega
  refine ⟨by simp [hlen], hcn, by simp [hlx], ?_, ?_, ?_, ?_⟩
  · intro h0
    have hset : (xs.set hole xs[child]).set child (xs₀[0]'h0) =
        listSwap (xs.set hole (xs₀[0]'h0)) hole child := by
      apply List.ext_getElem (by simp [listSwap_length])
      intro k hk1 _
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
    exact (listSwap_perm _ _ _).trans (hperm h0)
  · rw [list_drop_set_of_lt xs (by omega), hdrop]
  · intro p c hp hc hc_l hpc hcc hpc_ch
    have hp' : p < xs.length := by simpa using hp
    have hc' : c < xs.length := by simpa using hc
    by_cases hph : p = hole
    · subst p
      simp only [List.getElem_set_self, List.getElem_set_ne (by omega : hole ≠ c)]
      exact hmax c hc' hc_l hpc_ch
    · by_cases hch' : c = hole
      · subst c
        simp only [List.getElem_set_self, List.getElem_set_ne (Ne.symm hph)]
        exact hpar p hp' hpc_ch child hchild_lt hcn hch
      · simp only [List.getElem_set_ne (Ne.symm hph), List.getElem_set_ne (Ne.symm hch')]
        exact hedges p c hp' hc' hc_l hph hch' hpc_ch
  · intro p hp hpc_ch c hc hc_l hcc_ch
    have hpeq : p = hole := by omega
    subst p
    have hc' : c < xs.length := by simpa using hc
    simp only [List.getElem_set_self, List.getElem_set_ne (by omega : hole ≠ c)]
    exact hedges child c hchild_lt hc' hc_l (by omega) (by omega) hcc_ch

/-- When Floyd's downward pass lands at `hole = len - 1` (B42 -> B35), storing `xs₀[0]` at
    `len - 1` completes the `pop_heap` step directly without sifting up. -/
theorem floydPopInv_leaf_at_end {xs₀ xs : List (BitVec 16)} {len : Nat}
    (hlen2 : 2 ≤ len)
    (hheap₀ : IsMaxHeap u16Lt xs₀ len)
    (hsuf₀ : SuffixSorted u16Lt xs₀ len)
    (hpl₀ : PrefixLeSuffix u16Lt xs₀ len)
    (hinv : FloydPopInv xs₀ xs len (len - 1)) :
    let ys := xs.set (len - 1) (xs₀[0]'(by have := hinv.1; have := hinv.2.2.1; omega))
    ys.Perm xs₀ ∧ IsMaxHeap u16Lt ys (len - 1) ∧
      SuffixSorted u16Lt ys (len - 1) ∧ PrefixLeSuffix u16Lt ys (len - 1) := by
  rcases hinv with ⟨hlen, hhl, hlx, hperm, hdrop, hedges, _⟩
  intro ys
  have hperm0 := hperm (by omega : 0 < xs₀.length)
  have hylen : ys.length = xs₀.length := by simp [ys, hlen]
  have hys_drop : ys.drop len = xs₀.drop len := by
    rw [list_drop_set_of_lt xs (by omega), hdrop]
  have htake_perm : (ys.take len).Perm (xs₀.take len) :=
    list_perm_take_of_drop_eq hperm0 hys_drop
  have hys_k : ys[len - 1]'(by omega) = xs₀[0]'(by omega) := by
    simp [ys]
  have hys_suf : ∀ j (hj : j < xs₀.length), (len - 1) + 1 ≤ j →
      ys[j]'(by omega) = xs₀[j] := by
    intro j hj hjge
    have h1 : (ys.drop len)[j - len]'(by simp [hylen]; omega) =
        (xs₀.drop len)[j - len]'(by simp; omega) := by simp [hys_drop]
    simp only [List.getElem_drop] at h1
    have heq : len + (j - len) = j := by omega
    simpa [heq] using h1
  have hys_pref : ∀ i (hi : i < len - 1), ∃ (j : Nat) (hj : j < (len - 1) + 1),
      ys[i]'(by omega) = xs₀[j]'(by omega) := by
    intro i hi
    have hmem : ys[i]'(by omega) ∈ ys.take len := by
      rw [List.mem_iff_getElem]
      exact ⟨i, by simp [hylen]; omega, by simp⟩
    have hmem' := htake_perm.subset hmem
    rw [List.mem_iff_getElem] at hmem'
    rcases hmem' with ⟨j, hj, hjeq⟩
    simp only [List.length_take, Nat.min_eq_left (by omega : len ≤ xs₀.length)] at hj
    exact ⟨j, by omega, by simpa using hjeq.symm⟩
  have hExt := sortHeap_pop_extends_suffix strictWeakOrder_u16 (k := len - 1)
    (by omega) (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ len)] using hheap₀)
    (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ len)] using hsuf₀)
    (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ len)] using hpl₀)
    hylen (Or.inr hys_pref) hys_k hys_suf
  refine ⟨hperm0, ?_, hExt.1, hExt.2⟩
  intro p c hp hc _ hc_l hch
  have hp' : p < xs.length := by simpa [ys] using hp
  have hc' : c < xs.length := by simpa [ys] using hc
  simp only [ys, List.getElem_set_ne (by omega : len - 1 ≠ p),
    List.getElem_set_ne (by omega : len - 1 ≠ c)]
  exact hedges p c hp' hc' (by omega) (by omega) (by omega) hch

/-- When Floyd's downward pass lands at a leaf `hole < len - 1` (B42 -> B43), writing `xs[len - 1]`
    into `hole` and `xs₀[0]` into `len - 1` establishes `SiftUpHoleInv` on `[0..len - 1)`. -/
theorem floydPopInv_leaf_lt_end {xs₀ xs : List (BitVec 16)} {len hole : Nat}
    (hlen2 : 2 ≤ len) (hhl : hole < len - 1) (hleaf : len ≤ 2 * hole + 1)
    (hinv : FloydPopInv xs₀ xs len hole) :
    let v := xs[len - 1]'(by have := hinv.2.2.1; omega)
    let ys := (xs.set hole v).set (len - 1) (xs₀[0]'(by have := hinv.1; have := hinv.2.2.1; omega))
    ys.Perm xs₀ ∧ ys.drop len = xs₀.drop len ∧
      ys[len - 1]'(by simp [ys]; have := hinv.2.2.1; omega) = xs₀[0]'(by have := hinv.1; have := hinv.2.2.1; omega) ∧
      SiftUpHoleInv u16Lt ys ys (len - 1) hole v := by
  rcases hinv with ⟨hlen, _, hlx, hperm, hdrop, hedges, _⟩
  intro v ys
  have hhole_lt : hole < xs.length := by omega
  have hlast_lt : len - 1 < xs.length := by omega
  have hys_swap : ys = listSwap (xs.set hole (xs₀[0]'(by omega))) hole (len - 1) := by
    apply List.ext_getElem (by simp [ys, listSwap_length])
    intro k hk1 hk2
    have hk : k < xs.length := by simpa [ys] using hk1
    by_cases hkh : k = hole
    · subst k
      rw [listSwap_getElem_left _ (by simp [hhole_lt]) (by simp [hlast_lt])]
      simp [ys, v, List.getElem_set_ne (by omega : len - 1 ≠ hole),
        List.getElem_set_ne (by omega : hole ≠ len - 1)]
    · by_cases hkl : k = len - 1
      · subst k
        rw [listSwap_getElem_right _ (by simp [hhole_lt]) (by simp [hlast_lt])]
        simp [ys]
      · rw [listSwap_getElem_other _ (by simp [hhole_lt]) (by simp [hlast_lt]) (by simp [hk]) hkh hkl]
        simp [ys, List.getElem_set_ne (Ne.symm hkh), List.getElem_set_ne (Ne.symm hkl)]
  have hys_perm : ys.Perm xs₀ := by
    rw [hys_swap]
    exact (listSwap_perm _ _ _).trans (hperm (by omega))
  have hys_drop : ys.drop len = xs₀.drop len := by
    simp only [ys]
    rw [list_drop_set_of_lt _ (by omega), list_drop_set_of_lt _ (by omega), hdrop]
  have hys_last : ys[len - 1]'(by simp [ys]; omega) = xs₀[0]'(by omega) := by
    simp [ys]
  refine ⟨hys_perm, hys_drop, hys_last, ?_⟩
  refine ⟨rfl, hhl, by simp [ys]; omega, ?_, ?_, ?_⟩
  · have hself : ys.set hole v = ys := by
      apply List.ext_getElem (by simp)
      intro k hk1 hk2
      by_cases hkh : k = hole
      · subst k
        simp [ys, List.getElem_set_ne (by omega : len - 1 ≠ hole)]
      · simp [List.getElem_set_ne (Ne.symm hkh)]
    rw [hself]
  · intro p c hp hc hc_l hph hch hpc
    have hp' : p < xs.length := by simpa [ys] using hp
    have hc' : c < xs.length := by simpa [ys] using hc
    simp only [ys, List.getElem_set_ne (by omega : len - 1 ≠ p),
      List.getElem_set_ne (by omega : len - 1 ≠ c),
      List.getElem_set_ne (Ne.symm hph), List.getElem_set_ne (Ne.symm hch)]
    exact hedges p c hp' hc' (by omega) hph hch hpc
  · intro c _ hc_l hch; omega

/-- Finishing `sift_up` after B43..B47 extends `SuffixSorted` and `PrefixLeSuffix` from `len`
    down to `len - 1` and establishes `IsMaxHeap u16Lt zs' (len - 1)`. -/
theorem siftUp_pop_finish {xs₀ ys zs : List (BitVec 16)} {len hole : Nat} {v : BitVec 16}
    (hlen2 : 2 ≤ len)
    (hheap₀ : IsMaxHeap u16Lt xs₀ len)
    (hsuf₀ : SuffixSorted u16Lt xs₀ len)
    (hpl₀ : PrefixLeSuffix u16Lt xs₀ len)
    (hys_perm : ys.Perm xs₀)
    (hys_drop : ys.drop len = xs₀.drop len)
    (hinv_len : len ≤ xs₀.length)
    (hys_last : ys[len - 1]'(by have := hys_perm.length_eq; omega) =
      xs₀[0]'(by omega))
    (hinv : SiftUpHoleInv u16Lt ys zs (len - 1) hole v)
    (hzs_drop : zs.drop (len - 1) = ys.drop (len - 1))
    (hstop : hole = 0 ∨
      ∀ p (hp : p < zs.length), (hole = 2 * p + 1 ∨ hole = 2 * p + 2) →
        u16Lt zs[p] v = false) :
    let zs' := zs.set hole v
    zs'.Perm xs₀ ∧ IsMaxHeap u16Lt zs' (len - 1) ∧
      SuffixSorted u16Lt zs' (len - 1) ∧ PrefixLeSuffix u16Lt zs' (len - 1) := by
  intro zs'
  have ⟨hzs'_perm_ys, hzs'_heap⟩ := siftUpHoleInv_finish hinv hstop
  have hzs'_perm : zs'.Perm xs₀ := hzs'_perm_ys.trans hys_perm
  have hzs'_len : zs'.length = xs₀.length := hzs'_perm.length_eq
  have hhole_lt : hole < len - 1 := hinv.2.1
  have hzs'_drop1 : zs'.drop (len - 1) = ys.drop (len - 1) := by
    rw [list_drop_set_of_lt zs hhole_lt, hzs_drop]
  have hzs'_drop : zs'.drop len = xs₀.drop len := by
    have h1 : (zs'.drop (len - 1)).drop 1 = (ys.drop (len - 1)).drop 1 := by rw [hzs'_drop1]
    simp only [List.drop_drop, Nat.sub_add_cancel (by omega : 1 ≤ len)] at h1
    rw [h1, hys_drop]
  have hzs'_last : zs'[len - 1]'(by omega) = xs₀[0]'(by omega) := by
    have h1 : (zs'.drop (len - 1))[0]'(by simp [hzs'_len]; omega) =
        (ys.drop (len - 1))[0]'(by simp [hys_perm.length_eq]; omega) := by simp [hzs'_drop1]
    simp only [List.getElem_drop, Nat.add_zero] at h1
    rw [h1, hys_last]
  have hzs'_suf : ∀ j (hj : j < xs₀.length), (len - 1) + 1 ≤ j →
      zs'[j]'(by omega) = xs₀[j] := by
    intro j hj hjge
    have h1 : (zs'.drop len)[j - len]'(by simp [hzs'_len]; omega) =
        (xs₀.drop len)[j - len]'(by simp; omega) := by simp [hzs'_drop]
    simp only [List.getElem_drop] at h1
    have heq : len + (j - len) = j := by omega
    simpa [heq] using h1
  have htake_perm : (zs'.take len).Perm (xs₀.take len) :=
    list_perm_take_of_drop_eq hzs'_perm hzs'_drop
  have hzs'_pref : ∀ i (hi : i < len - 1), ∃ (j : Nat) (hj : j < (len - 1) + 1),
      zs'[i]'(by omega) = xs₀[j]'(by omega) := by
    intro i hi
    have hmem : zs'[i]'(by omega) ∈ zs'.take len := by
      rw [List.mem_iff_getElem]
      exact ⟨i, by simp [hzs'_len]; omega, by simp⟩
    have hmem' := htake_perm.subset hmem
    rw [List.mem_iff_getElem] at hmem'
    rcases hmem' with ⟨j, hj, hjeq⟩
    simp only [List.length_take, Nat.min_eq_left hinv_len] at hj
    exact ⟨j, by omega, by simpa using hjeq.symm⟩
  have hExt := sortHeap_pop_extends_suffix strictWeakOrder_u16 (k := len - 1)
    (by omega) (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ len)] using hheap₀)
    (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ len)] using hsuf₀)
    (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ len)] using hpl₀)
    hzs'_len (Or.inr hzs'_pref) hzs'_last hzs'_suf
  exact ⟨hzs'_perm, hzs'_heap, hExt.1, hExt.2⟩

/-! ## 3. Generic `BufReaches` Sequencing -/

/-- Compositional sequencing for pure `BufReaches` phases. -/
theorem bufReaches_bind {pfn : PromotedFn} {symAddr : SymId → BitVec 64}
    {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop₁ Stop₂ : StepOutcome → BufMem → Prop}
    {b : BlockId} {vs : List Val} {rs : RegEnv} {m : BufMem}
    (h1 : BufReaches pfn symAddr ab tls Stop₁ b vs rs m)
    (hRet : ∀ vals nrs m₁, Stop₁ (.ret vals nrs) m₁ → Stop₂ (.ret vals nrs) m₁)
    (hJump : ∀ nb nvs nrs m₁, Stop₁ (.jump nb nvs nrs) m₁ →
      BufReaches pfn symAddr ab tls Stop₂ nb nvs nrs m₁) :
    BufReaches pfn symAddr ab tls Stop₂ b vs rs m := by
  induction h1 with
  | done b vs rs m h => exact hJump b vs rs m h
  | stepMid b vs rs m Mid hStep hR _ ih =>
    exact .stepMid b vs rs m Mid hStep
      (fun vals nrs m₁ hm => hRet vals nrs m₁ (hR vals nrs m₁ hm)) ih

/-! ## 4. BitVec Arithmetic Lemmas for `__partial_sort_impl<uint16_t*>` -/

theorem bv64_or_zero_left (x : BitVec 64) : 0#64 ||| x = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i; simp

theorem bv64_eq_add_two_mul_iff (base : BitVec 64) {n : Nat} (hn : 2 * n < 2 ^ 64) :
    (base == base + BitVec.ofNat 64 (2 * n)) = decide (n = 0) := by
  by_cases h0 : n = 0
  · subst h0; simp
  · rw [decide_eq_false h0, beq_eq_false_iff_ne]
    intro heq
    have hdiff : (base + BitVec.ofNat 64 (2 * n)) - base = 0#64 := by
      rw [← heq]; simp
    have hsub : (base + BitVec.ofNat 64 (2 * n)) - base = BitVec.ofNat 64 (2 * n) := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel]
    rw [hsub] at hdiff
    have hnat := congrArg BitVec.toNat hdiff
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at hnat
    omega

theorem bv64_add_two_mul_eq_iff (base : BitVec 64) {i j : Nat}
    (hi : 2 * i < 2 ^ 64) (hj : 2 * j < 2 ^ 64) :
    (base + BitVec.ofNat 64 (2 * i) == base + BitVec.ofNat 64 (2 * j)) = decide (i = j) := by
  by_cases h : i = j
  · subst h; simp
  · rw [decide_eq_false h, beq_eq_false_iff_ne]
    intro heq
    have hsub : BitVec.ofNat 64 (2 * i) = BitVec.ofNat 64 (2 * j) := by
      have h1 := congrArg (fun x => x - base) heq
      simpa [BitVec.add_comm, BitVec.add_sub_cancel] using h1
    have hnat := congrArg BitVec.toNat hsub
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hnat
    omega

theorem bv64_add_sub_cancel_left (base x : BitVec 64) : (base + x) - base = x := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel]

theorem bv64_ofNat_add (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod]

theorem bv64_ofNat_sub {a b : Nat} (h : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show a - b < 2 ^ 64 by omega)]
  omega

theorem bv64_ofNat_eq_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a == BitVec.ofNat 64 b) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · rw [decide_eq_false h, beq_eq_false_iff_ne]
    intro heq
    have hnat := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hnat
    exact h hnat

theorem bv64_ofNat_ult {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = decide (a < b) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem bv64_ofNat_slt {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    (BitVec.ofNat 64 a).slt (BitVec.ofNat 64 b) = decide (a < b) := by
  have ha' : (BitVec.ofNat 64 a).toInt = (a : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a < 2 ^ 64)]
    split <;> omega
  have hb' : (BitVec.ofNat 64 b).toInt = (b : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64)]
    split <;> omega
  simp only [BitVec.slt, ha', hb']
  by_cases h : a < b <;> simp [h]

theorem bv64_ofNat_sle {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    (BitVec.ofNat 64 a).sle (BitVec.ofNat 64 b) = decide (a ≤ b) := by
  have ha' : (BitVec.ofNat 64 a).toInt = (a : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a < 2 ^ 64)]
    split <;> omega
  have hb' : (BitVec.ofNat 64 b).toInt = (b : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64)]
    split <;> omega
  simp only [BitVec.sle, ha', hb']
  by_cases h : a ≤ b <;> simp [h]

theorem bv64_ofNat_shl1 (a : Nat) :
    BitVec.ofNat 64 a <<< 1 = BitVec.ofNat 64 (2 * a) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mul_comm 2 a]
  simp [Nat.mul_mod]

theorem bv64_ofNat_shl2 (a : Nat) :
    BitVec.ofNat 64 a <<< 2 = BitVec.ofNat 64 (4 * a) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mul_comm 4 a]
  simp [Nat.mul_mod]

theorem bv64_ofNat_lshr1 {a : Nat} (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a >>> 1 = BitVec.ofNat 64 (a / 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (show a / 2 < 2 ^ 64 by omega)]

theorem bv64_ofNat_lshr63_zero {a : Nat} (ha : a < 2 ^ 63) :
    BitVec.ofNat 64 a >>> 63 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega)]
  omega

theorem bv64_ofNat_ashr1 {a : Nat} (ha : a < 2 ^ 63) :
    (BitVec.ofNat 64 a).sshiftRight 1 = BitVec.ofNat 64 (a / 2) := by
  have hmsb : (BitVec.ofNat 64 a).msb = false := by
    rw [BitVec.msb_eq_decide]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega)]
    exact decide_eq_false (by omega)
  rw [BitVec.sshiftRight_eq_of_msb_false hmsb]
  exact bv64_ofNat_lshr1 (by omega)

theorem bv64_ofNat_and1 (a : Nat) :
    BitVec.ofNat 64 a &&& 1#64 = BitVec.ofNat 64 (a % 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show 1 % 2 ^ 64 = 1 by decide, Nat.and_one_is_mod]
  omega

theorem bv64_insertBits_1_62 {i : Nat} (hi : i < 2 ^ 62) :
    bvInsertBits 1 62 1#64 (BitVec.ofNat 64 i) = BitVec.ofNat 64 (2 * i + 1) := by
  have hlow : BitVec.ofNat 64 i &&& BitVec.ofNat 64 (2 ^ 62 - 1) = BitVec.ofNat 64 i := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show 2 ^ 62 - 1 < 2 ^ 64 by decide)]
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hi]
  have hdst : (1#64 : BitVec 64) &&& ~~~(BitVec.ofNat 64 (2 ^ 62 - 1) <<< 1) = 1#64 := by decide
  dsimp only [bvInsertBits]
  rw [hlow, hdst, bv64_ofNat_shl1]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  cases k with
  | zero =>
    simp [BitVec.getLsbD_ofNat, Nat.testBit_zero]
  | succ k' =>
    simp [BitVec.getLsbD_or, BitVec.getLsbD_ofNat, Nat.testBit_succ,
      show 2 * i / 2 = i by omega, show (2 * i + 1) / 2 = i by omega]

theorem bv64_insertBits_1_63 {i : Nat} (hi : i < 2 ^ 63) :
    bvInsertBits 1 63 1#64 (BitVec.ofNat 64 i) = BitVec.ofNat 64 (2 * i + 1) := by
  have hlow : BitVec.ofNat 64 i &&& BitVec.ofNat 64 (2 ^ 63 - 1) = BitVec.ofNat 64 i := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show 2 ^ 63 - 1 < 2 ^ 64 by decide)]
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hi]
  have hdst : (1#64 : BitVec 64) &&& ~~~(BitVec.ofNat 64 (2 ^ 63 - 1) <<< 1) = 1#64 := by decide
  dsimp only [bvInsertBits]
  rw [hlow, hdst, bv64_ofNat_shl1]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  cases k with
  | zero =>
    simp [BitVec.getLsbD_ofNat, Nat.testBit_zero]
  | succ k' =>
    simp [BitVec.getLsbD_or, BitVec.getLsbD_ofNat, Nat.testBit_succ,
      show 2 * i / 2 = i by omega, show (2 * i + 1) / 2 = i by omega]

theorem bv16_zext64_trunc16 (x : BitVec 16) : (x.zeroExtend 64).truncate 16 = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (show x.toNat < 2 ^ 64 by have := x.isLt; omega),
    Nat.mod_eq_of_lt x.isLt]

theorem bv16_zext64_trunc32 (x : BitVec 16) : (x.zeroExtend 64).truncate 32 = x.zeroExtend 32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (show x.toNat < 2 ^ 64 by have := x.isLt; omega),
    Nat.mod_eq_of_lt (show x.toNat < 2 ^ 32 by have := x.isLt; omega)]

theorem bv16_zext32_zext64 (x : BitVec 16) : (x.zeroExtend 32).zeroExtend 64 = x.zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (show x.toNat < 2 ^ 32 by have := x.isLt; omega),
    Nat.mod_eq_of_lt (show x.toNat < 2 ^ 64 by have := x.isLt; omega)]

theorem bv32_ult_zext16 (a b : BitVec 16) :
    (a.zeroExtend 32).ult (b.zeroExtend 32) = u16Lt a b := by
  simp only [BitVec.ult, BitVec.zeroExtend, BitVec.toNat_setWidth, u16Lt, BitVec.lt_def,
    Nat.mod_eq_of_lt (show a.toNat < 2 ^ 32 by have := a.isLt; omega),
    Nat.mod_eq_of_lt (show b.toNat < 2 ^ 32 by have := b.isLt; omega)]

theorem bv32_ule_zext16 (a b : BitVec 16) :
    (a.zeroExtend 32).ule (b.zeroExtend 32) = !u16Lt b a := by
  simp only [BitVec.ule, BitVec.zeroExtend, BitVec.toNat_setWidth, u16Lt, BitVec.lt_def,
    Nat.mod_eq_of_lt (show a.toNat < 2 ^ 32 by have := a.isLt; omega),
    Nat.mod_eq_of_lt (show b.toNat < 2 ^ 32 by have := b.isLt; omega)]
  by_cases h : a.toNat ≤ b.toNat <;> simp [h] <;> omega

theorem bv64_add_neg2_of_pos (base : BitVec 64) {i : Nat} (hi : 0 < i) :
    base + BitVec.ofNat 64 (2 * i) + 0xfffffffffffffffe#64 = base + BitVec.ofNat 64 (2 * (i - 1)) := by
  have hadd : (2#64 : BitVec 64) + 0xfffffffffffffffe#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [BitVec.add_assoc]
  apply congrArg (base + ·)
  have h1 : 2 * i = 2 * (i - 1) + 2 := by omega
  rw [h1, ← bv64_ofNat_add]
  change BitVec.ofNat 64 (2 * (i - 1)) + 2#64 + 0xfffffffffffffffe#64 =
    BitVec.ofNat 64 (2 * (i - 1))
  rw [BitVec.add_assoc, hadd, BitVec.add_zero]

theorem bv64_addr_add_four (base : BitVec 64) (i : Nat) :
    base + BitVec.ofNat 64 (4 * i) + 4#64 = base + BitVec.ofNat 64 (2 * (2 * i + 2)) := by
  rw [BitVec.add_assoc]
  congr 1
  change BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 4 = BitVec.ofNat 64 (2 * (2 * i + 2))
  rw [bv64_ofNat_add]
  congr 1; omega

theorem bv64_addr_add_two_mul_add_two (base : BitVec 64) (i : Nat) :
    base + BitVec.ofNat 64 (2 * i) + BitVec.ofNat 64 (2 * i) + 2#64 =
      base + BitVec.ofNat 64 (2 * (2 * i + 1)) := by
  rw [BitVec.add_assoc, BitVec.add_assoc]
  congr 1
  change BitVec.ofNat 64 (2 * i) + (BitVec.ofNat 64 (2 * i) + BitVec.ofNat 64 2) =
    BitVec.ofNat 64 (2 * (2 * i + 1))
  rw [bv64_ofNat_add, bv64_ofNat_add]
  congr 1; omega

theorem bv64_addr_add_two_mul_add_four (base : BitVec 64) (i : Nat) :
    base + BitVec.ofNat 64 (2 * i) + BitVec.ofNat 64 (2 * i) + 4#64 =
      base + BitVec.ofNat 64 (2 * (2 * i + 2)) := by
  rw [BitVec.add_assoc, BitVec.add_assoc]
  congr 1
  change BitVec.ofNat 64 (2 * i) + (BitVec.ofNat 64 (2 * i) + BitVec.ofNat 64 4) =
    BitVec.ofNat 64 (2 * (2 * i + 2))
  rw [bv64_ofNat_add, bv64_ofNat_add]
  congr 1; omega

/-! ## 5. Max-Child Selection Lemmas (Used in `make_heap` B8/B11 & Floyd B38) -/

/-- Index of the larger child of `i` given left child `a` and right child `b`. -/
@[expose] def maxChildIdx (a b : BitVec 16) (i : Nat) : Nat :=
  if u16Lt a b then 2 * i + 2 else 2 * i + 1

theorem maxChildIdx_rel (a b : BitVec 16) (i : Nat) :
    maxChildIdx a b i = 2 * i + 1 ∨ maxChildIdx a b i = 2 * i + 2 := by
  unfold maxChildIdx; split <;> simp

theorem maxChildIdx_lt {a b : BitVec 16} {i n : Nat} (h : 2 * i + 2 < n) :
    maxChildIdx a b i < n := by
  rcases maxChildIdx_rel a b i with h1 | h1 <;> omega

theorem maxChildIdx_gt (a b : BitVec 16) (i : Nat) : i < maxChildIdx a b i := by
  rcases maxChildIdx_rel a b i with h1 | h1 <;> omega

theorem maxChildIdx_bv64_shl (a b : BitVec 16) (i : Nat) :
    (if (a.zeroExtend 32).ult (b.zeroExtend 32) = true
      then (BitVec.ofNat 64 i <<< 1) + 2#64
      else (BitVec.ofNat 64 i <<< 1) + 1#64) = BitVec.ofNat 64 (maxChildIdx a b i) := by
  unfold maxChildIdx
  rw [bv32_ult_zext16, bv64_ofNat_shl1]
  cases u16Lt a b <;> simp only [ite_true, Bool.false_eq_true, ite_false]
  · change BitVec.ofNat 64 (2 * i) + BitVec.ofNat 64 1 = _; rw [bv64_ofNat_add]
  · change BitVec.ofNat 64 (2 * i) + BitVec.ofNat 64 2 = _; rw [bv64_ofNat_add]

theorem maxChildIdx_bv64_plain (a b : BitVec 16) (i : Nat) :
    (if (a.zeroExtend 32).ult (b.zeroExtend 32) = true
      then BitVec.ofNat 64 (2 * i + 2)
      else BitVec.ofNat 64 (2 * i + 1)) = BitVec.ofNat 64 (maxChildIdx a b i) := by
  unfold maxChildIdx; rw [bv32_ult_zext16]
  cases u16Lt a b <;> simp

theorem maxChildIdx_ptr_ite (base : BitVec 64) (a b : BitVec 16) (i : Nat) :
    (if (a.zeroExtend 32).ult (b.zeroExtend 32) = true
      then base + BitVec.ofNat 64 (2 * (2 * i + 2))
      else base + BitVec.ofNat 64 (2 * (2 * i + 1))) =
      base + BitVec.ofNat 64 (2 * maxChildIdx a b i) := by
  unfold maxChildIdx; rw [bv32_ult_zext16]
  cases u16Lt a b <;> simp

theorem maxChildIdx_getElem_ite (xs : List (BitVec 16)) {i : Nat}
    (hL : 2 * i + 1 < xs.length) (hR : 2 * i + 2 < xs.length) :
    let a := xs[2 * i + 1]'hL
    let b := xs[2 * i + 2]'hR
    let c := maxChildIdx a b i
    (if (b.zeroExtend 32).ult (a.zeroExtend 32) = true
      then a.zeroExtend 32 else b.zeroExtend 32).zeroExtend 64 =
      (xs[c]'(maxChildIdx_lt hR)).zeroExtend 64 := by
  intro a b c
  rw [bv32_ult_zext16]
  by_cases hba : u16Lt b a = true
  · have hab : u16Lt a b = false := strictWeakOrder_u16.asymm _ _ hba
    have hc : c = 2 * i + 1 := by simp [c, maxChildIdx, hab]
    simp [hba, hc, a]
  · have hbaF : u16Lt b a = false := Bool.eq_false_iff.mpr hba
    simp only [hbaF, Bool.false_eq_true, ite_false, bv16_zext32_zext64]
    by_cases hab : u16Lt a b = true
    · have hc : c = 2 * i + 2 := by simp [c, maxChildIdx, hab]
      simp [hc, b]
    · have habF : u16Lt a b = false := Bool.eq_false_iff.mpr hab
      have hc : c = 2 * i + 1 := by simp [c, maxChildIdx, habF]
      have heq : a = b := BitVec.le_antisymm
        ((u16Lt_eq_false_iff_le a b).mp hbaF) ((u16Lt_eq_false_iff_le b a).mp habF)
      simp [hc, a, b, heq]

theorem maxChildIdx_dominates (xs : List (BitVec 16)) {i : Nat}
    (hL : 2 * i + 1 < xs.length) (hR : 2 * i + 2 < xs.length) :
    let c := maxChildIdx (xs[2 * i + 1]'hL) (xs[2 * i + 2]'hR) i
    ∀ sib (hsib : sib < xs.length), (sib = 2 * i + 1 ∨ sib = 2 * i + 2) →
      u16Lt (xs[c]'(maxChildIdx_lt hR)) xs[sib] = false := by
  intro c sib hsib hch
  by_cases hLR : u16Lt (xs[2 * i + 1]'hL) (xs[2 * i + 2]'hR) = true
  · have hc : c = 2 * i + 2 := by simp [c, maxChildIdx, hLR]
    rcases hch with rfl | rfl
    · simp only [hc]; exact strictWeakOrder_u16.asymm _ _ hLR
    · simp only [hc]; exact strictWeakOrder_u16.irrefl _
  · have hLRf : u16Lt (xs[2 * i + 1]'hL) (xs[2 * i + 2]'hR) = false := Bool.eq_false_iff.mpr hLR
    have hc : c = 2 * i + 1 := by simp [c, maxChildIdx, hLRf]
    rcases hch with rfl | rfl
    · simp only [hc]; exact strictWeakOrder_u16.irrefl _
    · simp only [hc]; exact hLRf

theorem maxChildIdx_dom_of_gt (xs : List (BitVec 16)) {i : Nat} {v : BitVec 16}
    (hL : 2 * i + 1 < xs.length) (hR : 2 * i + 2 < xs.length)
    (hlt : u16Lt (xs[maxChildIdx (xs[2 * i + 1]'hL) (xs[2 * i + 2]'hR) i]'(maxChildIdx_lt hR)) v = true) :
    ∀ c (hc : c < xs.length), (c = 2 * i + 1 ∨ c = 2 * i + 2) → u16Lt v xs[c] = false := by
  intro c hc hch
  have hmax := maxChildIdx_dominates xs hL hR c hc hch
  exact strictWeakOrder_u16.le_trans hmax (strictWeakOrder_u16.le_of_lt hlt)

end

end VerifiedLibraries.Libcxx.Sort
