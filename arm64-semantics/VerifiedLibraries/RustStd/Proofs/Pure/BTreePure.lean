/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Pure

/-!
# Pure ISA-Free B-Tree Theory for `alloc::collections::btree` (`VerifiedLibraries.RustStd.Proofs.Pure.BTreePure`)

Mathematical specification and structural algebra for Rust's `B = 6` B-tree (`BTreeMap`/`BTreeSet`):
1. Rust `alloc::collections::btree` constants (`BTREE_B = 6`, `BTREE_CAPACITY = 11`,
   `BTREE_MIN_LEN = 5`, `BTREE_MAX_EDGES = 12`).
2. Strict total order (`StrictOrder K`), strictly sorted key lists (`IsStrictSorted`), and
   `lookupList` / `updateListVal` lemmas.
3. Inductive `BTreeNode K V` (`leaf` / `internal`) and `BTreeRoot K V` (`empty` / `root h node`),
   in-order `toList` / `size`, height-balance (`BTreeHeightWf`), node-length (`BTreeLenWf`),
   strict-order (`BTreeSorted`), and combined invariants (`BTreeInv`, `BTreeRootInv`).
4. Linear node search (`searchLinear`) and recursive `lookup` / `updateVal` with exact equivalence
   to `lookupList` / `updateListVal` and invariant preservation.
5. Upward zipper algebra (`BTreeZipFrame`, `BTreeZipper`, `plug`, `toList_plug`, `size_plug`,
   `heightWf_plug`, `lenWf_plug`).
6. Split-on-insert (`splitNodeAt`, `ascendInsert`) and borrow/merge-on-remove (`stealFromRight`,
   `stealFromLeft`, `mergeNodes`, `collapseRoot`) with `toList` and invariant preservation.

Imports **only** `ProofLib.Pure` (`pure-import-boundary`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.Pure.BTree

/-! ## 1. Rust `alloc::collections::btree` Constants -/

/-- Branching factor `B` of Rust's `alloc::collections::btree` (`B = 6`). -/
@[expose] def BTREE_B : Nat := 6

/-- Maximum number of key-value entries per node (`2 * B - 1 = 11`). -/
@[expose] def BTREE_CAPACITY : Nat := 2 * BTREE_B - 1

/-- Minimum number of key-value entries in a non-root node (`B - 1 = 5`). -/
@[expose] def BTREE_MIN_LEN : Nat := BTREE_B - 1

/-- Maximum number of child edge pointers in an internal node (`2 * B = 12`). -/
@[expose] def BTREE_MAX_EDGES : Nat := 2 * BTREE_B

theorem btree_constants_eq :
    BTREE_B = 6 ∧ BTREE_CAPACITY = 11 ∧ BTREE_MIN_LEN = 5 ∧ BTREE_MAX_EDGES = 12 := by
  decide

/-! ## 2. Strict Total Order & Strictly Sorted Lists -/

/-- A law-abiding strict total order on keys `K` (matching Rust `Ord`). -/
structure StrictOrder (K : Type) where
  cmp : K → K → Ordering
  cmp_refl : ∀ a, cmp a a = .eq
  cmp_eq_iff : ∀ a b, cmp a b = .eq ↔ a = b
  cmp_antisymm : ∀ a b, cmp a b = .gt ↔ cmp b a = .lt
  cmp_trans_lt : ∀ a b c, cmp a b = .lt → cmp b c = .lt → cmp a c = .lt

namespace StrictOrder

@[expose] def lt {K : Type} (ord : StrictOrder K) (a b : K) : Prop :=
  ord.cmp a b = .lt

@[expose] def le {K : Type} (ord : StrictOrder K) (a b : K) : Prop :=
  ord.cmp a b ≠ .gt

theorem lt_irrefl {K : Type} (ord : StrictOrder K) (a : K) : ¬ ord.lt a a := by
  simp [lt, ord.cmp_refl]

theorem lt_trans {K : Type} (ord : StrictOrder K) {a b c : K}
    (hab : ord.lt a b) (hbc : ord.lt b c) : ord.lt a c :=
  ord.cmp_trans_lt a b c hab hbc

theorem lt_asymm {K : Type} (ord : StrictOrder K) {a b : K} (hab : ord.lt a b) : ¬ ord.lt b a :=
  fun hba => ord.lt_irrefl a (ord.lt_trans hab hba)

theorem gt_iff_lt {K : Type} (ord : StrictOrder K) (a b : K) :
    ord.cmp a b = .gt ↔ ord.lt b a :=
  ord.cmp_antisymm a b

theorem ne_of_lt {K : Type} (ord : StrictOrder K) {a b : K} (hab : ord.lt a b) : a ≠ b := by
  intro h; subst h; exact ord.lt_irrefl a hab

/-- Standard strict order on `Nat`. -/
def nat : StrictOrder Nat where
  cmp := compare
  cmp_refl := fun a => by simp [compare, compareOfLessAndEq]
  cmp_eq_iff := fun a b => by
    by_cases h1 : a < b
    · simp [compare, compareOfLessAndEq, h1]; omega
    · by_cases h2 : a = b
      · simp [compare, compareOfLessAndEq, h2]
      · simp [compare, compareOfLessAndEq, h1, h2]
  cmp_antisymm := fun a b => by
    simp only [compare, compareOfLessAndEq]
    split <;> split <;> (try split) <;> (try split) <;> simp <;> omega
  cmp_trans_lt := fun a b c hab hbc => by
    simp only [compare, compareOfLessAndEq] at hab hbc ⊢
    split at hab
    · split at hbc
      · have hac : a < c := by omega
        simp [hac]
      · split at hbc <;> cases hbc
    · split at hab <;> cases hab

/-- Standard unsigned strict order on `BitVec 64`. -/
def bv64 : StrictOrder (BitVec 64) where
  cmp a b := compare a.toNat b.toNat
  cmp_refl := fun a => nat.cmp_refl a.toNat
  cmp_eq_iff := fun a b =>
    ⟨fun h => BitVec.eq_of_toNat_eq ((nat.cmp_eq_iff a.toNat b.toNat).mp h),
     fun h => by subst h; exact nat.cmp_refl _⟩
  cmp_antisymm := fun a b => nat.cmp_antisymm a.toNat b.toNat
  cmp_trans_lt := fun a b c => nat.cmp_trans_lt a.toNat b.toNat c.toNat

end StrictOrder

/-- Strict ascending key order (`List.Pairwise ord.lt`). -/
@[expose] def IsStrictSorted {K : Type} (ord : StrictOrder K) (ks : List K) : Prop :=
  List.Pairwise ord.lt ks

/-- Association-list lookup using `ord.cmp`. -/
@[expose] def lookupList {K V : Type} (ord : StrictOrder K) : List (K × V) → K → Option V
  | [], _ => none
  | (k', v) :: rest, k =>
      if ord.cmp k k' = .eq then some v else lookupList ord rest k

/-- Association-list value update preserving all keys and list length. -/
@[expose] def updateListVal {K V : Type} (ord : StrictOrder K) :
    List (K × V) → K → V → List (K × V)
  | [], _, _ => []
  | (k', v) :: rest, k, v' =>
      if ord.cmp k k' = .eq then (k', v') :: rest else (k', v) :: updateListVal ord rest k v'

theorem lookupList_nil {K V : Type} (ord : StrictOrder K) (k : K) :
    lookupList ord ([] : List (K × V)) k = none := rfl

theorem lookupList_append {K V : Type} (ord : StrictOrder K)
    (xs ys : List (K × V)) (k : K) :
    lookupList ord (xs ++ ys) k = (lookupList ord xs k).or (lookupList ord ys k) := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨k', v⟩
      simp only [List.cons_append, lookupList]
      split
      · rfl
      · exact ih

theorem lookupList_none_of_forall_ne {K V : Type} (ord : StrictOrder K)
    {xs : List (K × V)} {k : K} (hne : ∀ p ∈ xs, k ≠ p.1) :
    lookupList ord xs k = none := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨k', v⟩
      have h1 : k ≠ k' := hne (k', v) (List.mem_cons_self ..)
      have hcmp : ord.cmp k k' ≠ .eq := fun h => h1 ((ord.cmp_eq_iff k k').mp h)
      simp only [lookupList, hcmp, ↓reduceIte]
      exact ih (fun p hp => hne p (List.mem_cons_of_mem _ hp))

theorem lookupList_none_of_all_lt {K V : Type} (ord : StrictOrder K)
    {xs : List (K × V)} {k : K} (hlt : ∀ p ∈ xs, ord.lt p.1 k) :
    lookupList ord xs k = none :=
  lookupList_none_of_forall_ne ord (fun p hp heq => by
    subst heq; exact ord.lt_irrefl _ (hlt p hp))

theorem lookupList_none_of_all_gt {K V : Type} (ord : StrictOrder K)
    {xs : List (K × V)} {k : K} (hgt : ∀ p ∈ xs, ord.lt k p.1) :
    lookupList ord xs k = none :=
  lookupList_none_of_forall_ne ord (fun p hp heq => by
    subst heq; exact ord.lt_irrefl _ (hgt p hp))

theorem updateListVal_map_fst {K V : Type} (ord : StrictOrder K)
    (xs : List (K × V)) (k : K) (v' : V) :
    (updateListVal ord xs k v').map Prod.fst = xs.map Prod.fst := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨k', v⟩
      simp only [updateListVal]
      split <;> simp [ih]

theorem updateListVal_length {K V : Type} (ord : StrictOrder K)
    (xs : List (K × V)) (k : K) (v' : V) :
    (updateListVal ord xs k v').length = xs.length := by
  have h := congrArg List.length (updateListVal_map_fst ord xs k v')
  simpa using h

theorem lookupList_updateListVal_self {K V : Type} (ord : StrictOrder K)
    {xs : List (K × V)} {k : K} {v : V} (v' : V) (hget : lookupList ord xs k = some v) :
    lookupList ord (updateListVal ord xs k v') k = some v' := by
  induction xs with
  | nil => cases hget
  | cons hd tl ih =>
      rcases hd with ⟨k', w⟩
      simp only [lookupList] at hget
      split at hget
      · rename_i heq
        simp only [updateListVal, heq, ↓reduceIte, lookupList]
      · rename_i hne
        simp only [updateListVal, hne, ↓reduceIte, lookupList]
        exact ih hget

theorem lookupList_updateListVal_ne {K V : Type} (ord : StrictOrder K)
    (xs : List (K × V)) {k k2 : K} (v' : V) (hne : k2 ≠ k) :
    lookupList ord (updateListVal ord xs k v') k2 = lookupList ord xs k2 := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨k', w⟩
      simp only [updateListVal]
      split
      · rename_i heq
        have hkk : k = k' := (ord.cmp_eq_iff k k').mp heq
        subst hkk
        have hcmp : ord.cmp k2 k ≠ .eq := fun h => hne ((ord.cmp_eq_iff k2 k).mp h)
        simp [lookupList, hcmp]
      · simp only [lookupList]
        split
        · rfl
        · exact ih

/-! ## 3. Pure B-Tree Nodes, Root, and In-Order Flattening -/

/-- Pure inductive B-tree node (leaf or internal). -/
inductive BTreeNode (K V : Type) where
  | leaf (entries : List (K × V))
  | internal (entries : List (K × V)) (children : List (BTreeNode K V))

/-- Pure B-tree root matching Rust's `Option<Root<K, V>>`:
    - `empty`: unallocated (`root_node = 0`, `height` uninit, `length = 0`).
    - `root h node`: allocated root of uniform height `h` (note `BTreeMap::remove` of the last
      element may leave an allocated empty height-0 leaf `root 0 (.leaf [])`). -/
inductive BTreeRoot (K V : Type) where
  | empty
  | root (height : Nat) (node : BTreeNode K V)

/-- Interleave `n` entries with `n + 1` flattened child lists in-order:
    `c_0 ++ [e_0] ++ c_1 ++ [e_1] ++ ... ++ c_n`. -/
@[expose] def interleaveEntries {K V : Type} :
    List (K × V) → List (List (K × V)) → List (K × V)
  | [], [] => []
  | [], [c] => c
  | [], c :: _ :: _ => c
  | _ :: _, [] => []
  | e :: es, c :: cs => c ++ e :: interleaveEntries es cs

/-- Interleave `n` keys with `n + 1` key lists in-order. -/
@[expose] def interleaveKeys {K : Type} : List K → List (List K) → List K
  | [], [] => []
  | [], [c] => c
  | [], c :: _ :: _ => c
  | _ :: _, [] => []
  | k :: ks, c :: cs => c ++ k :: interleaveKeys ks cs

theorem interleaveEntries_map_fst {K V : Type} :
    ∀ (es : List (K × V)) (cs : List (List (K × V))),
      (interleaveEntries es cs).map Prod.fst =
        interleaveKeys (es.map Prod.fst) (cs.map (List.map Prod.fst))
  | [], [] => rfl
  | [], [_] => rfl
  | [], _ :: _ :: _ => rfl
  | _ :: _, [] => rfl
  | _ :: es, _ :: cs => by
      simp only [interleaveEntries, interleaveKeys, List.map_append, List.map_cons]
      rw [interleaveEntries_map_fst es cs]

theorem interleaveEntries_snoc {K V : Type} :
    ∀ (es : List (K × V)) (cs : List (List (K × V))) (e : K × V) (c : List (K × V)),
      cs.length = es.length + 1 →
      interleaveEntries (es ++ [e]) (cs ++ [c]) = interleaveEntries es cs ++ e :: c
  | [], [_], _, _, _ => by simp [interleaveEntries]
  | _ :: es, _ :: cs, e, c, hlen => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.cons_append, interleaveEntries]
      rw [interleaveEntries_snoc es cs e c hlen]
      simp [List.append_assoc]

theorem interleaveEntries_split_hole {K V : Type}
    (es1 es2 : List (K × V)) (cs1 : List (List (K × V))) (hole : List (K × V))
    (cs2 : List (List (K × V))) (hlen : cs1.length = es1.length) :
    interleaveEntries (es1 ++ es2) (cs1 ++ hole :: cs2) =
      interleaveEntries es1 (cs1 ++ [[]]) ++ hole ++ interleaveEntries es2 ([] :: cs2) := by
  induction es1 generalizing cs1 with
  | nil =>
      cases cs1 with
      | nil =>
          cases es2 with
          | nil => cases cs2 <;> simp [interleaveEntries]
          | cons _ _ => simp [interleaveEntries]
      | cons _ _ => simp at hlen
  | cons e1 es1' ih =>
      cases cs1 with
      | nil => simp at hlen
      | cons c1 cs1' =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
          simp only [List.cons_append, interleaveEntries]
          rw [ih cs1' hlen]
          simp [List.append_assoc]

theorem interleaveEntries_merge {K V : Type}
    (es1 es2 : List (K × V)) (sep : K × V) (cs1 cs2 : List (List (K × V)))
    (h1 : cs1.length = es1.length + 1) :
    interleaveEntries (es1 ++ sep :: es2) (cs1 ++ cs2) =
      interleaveEntries es1 cs1 ++ sep :: interleaveEntries es2 cs2 := by
  induction es1 generalizing cs1 with
  | nil =>
      cases cs1 with
      | nil => simp at h1
      | cons c0 rest =>
          cases rest with
          | nil => simp [interleaveEntries]
          | cons _ _ => simp at h1
  | cons e1 es1' ih =>
      cases cs1 with
      | nil => simp at h1
      | cons c1 cs1' =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at h1
          simp only [List.cons_append, interleaveEntries]
          rw [ih cs1' h1]
          simp [List.append_assoc]

private theorem interleaveEntries_length {K V : Type} :
    ∀ (es : List (K × V)) (cs : List (List (K × V))),
      cs.length = es.length + 1 →
      (interleaveEntries es cs).length = es.length + (cs.map List.length).sum
  | [], [_], _ => by simp [interleaveEntries]
  | _ :: es, _ :: cs, hlen => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [interleaveEntries, List.length_append, List.length_cons, List.map_cons,
        List.sum_cons]
      rw [interleaveEntries_length es cs hlen]
      omega

namespace BTreeNode

/-- Entries stored directly in a node. -/
@[expose] def entries {K V : Type} : BTreeNode K V → List (K × V)
  | .leaf es => es
  | .internal es _ => es

/-- Keys stored directly in a node. -/
@[expose] def keys {K V : Type} (t : BTreeNode K V) : List K :=
  t.entries.map Prod.fst

/-- Values stored directly in a node. -/
@[expose] def vals {K V : Type} (t : BTreeNode K V) : List V :=
  t.entries.map Prod.snd

/-- Whether a node is a leaf. -/
@[expose] def isLeaf {K V : Type} : BTreeNode K V → Bool
  | .leaf _ => true
  | .internal _ _ => false

mutual
  /-- In-order flattening of a B-tree node to its sorted entry list. -/
  def toList {K V : Type} : BTreeNode K V → List (K × V)
    | .leaf es => es
    | .internal es cs => interleaveEntries es (toListChildren cs)

  def toListChildren {K V : Type} : List (BTreeNode K V) → List (List (K × V))
    | [] => []
    | c :: rest => toList c :: toListChildren rest
end

theorem toListChildren_eq_map {K V : Type} :
    ∀ cs : List (BTreeNode K V), toListChildren cs = cs.map toList
  | [] => rfl
  | _ :: rest => by simp [toListChildren, toListChildren_eq_map rest]

@[simp] theorem toList_leaf {K V : Type} (es : List (K × V)) :
    (BTreeNode.leaf es).toList = es := by simp [toList]

@[simp] theorem toList_internal {K V : Type} (es : List (K × V)) (cs : List (BTreeNode K V)) :
    (BTreeNode.internal es cs).toList = interleaveEntries es (cs.map toList) := by
  simp [toList, toListChildren_eq_map]

/-- Number of key-value entries in a B-tree node (`t.toList.length`). -/
@[expose] def size {K V : Type} (t : BTreeNode K V) : Nat :=
  t.toList.length

theorem size_leaf {K V : Type} (es : List (K × V)) :
    (BTreeNode.leaf es).size = es.length := by simp [size, toList_leaf]

theorem size_internal {K V : Type} (es : List (K × V)) (cs : List (BTreeNode K V))
    (hlen : cs.length = es.length + 1) :
    (BTreeNode.internal es cs).size = es.length + (cs.map size).sum := by
  simp only [size, toList_internal]
  have h1 : (cs.map toList).length = es.length + 1 := by simp [hlen]
  rw [interleaveEntries_length es (cs.map toList) h1, List.map_map]
  rfl

end BTreeNode

namespace BTreeRoot

/-- In-order entry list of a `BTreeRoot`. -/
@[expose] def toList {K V : Type} : BTreeRoot K V → List (K × V)
  | .empty => []
  | .root _ t => t.toList

/-- Total number of entries in a `BTreeRoot`. -/
@[expose] def size {K V : Type} (r : BTreeRoot K V) : Nat :=
  r.toList.length

/-- Root height when allocated. -/
@[expose] def height? {K V : Type} : BTreeRoot K V → Option Nat
  | .empty => Option.none
  | .root h _ => Option.some h

end BTreeRoot

/-! ## 4. Structural & Ordering Invariants (`BTreeLenWf`, `BTreeHeightWf`, `BTreeSorted`, `BTreeInv`) -/

mutual
  /-- Node occupancy well-formedness for Rust `B = 6` B-trees:
      - Non-root nodes hold `BTREE_MIN_LEN ≤ len ≤ BTREE_CAPACITY` (`5 ≤ len ≤ 11`).
      - Root leaves hold `0 ≤ len ≤ 11`; root internal nodes hold `1 ≤ len ≤ 11`.
      - Every internal node has `children.length = entries.length + 1`. -/
  def BTreeLenWf {K V : Type} (isRoot : Bool) : BTreeNode K V → Prop
    | .leaf es =>
        (if isRoot then True else BTREE_MIN_LEN ≤ es.length) ∧ es.length ≤ BTREE_CAPACITY
    | .internal es cs =>
        (if isRoot then 1 ≤ es.length else BTREE_MIN_LEN ≤ es.length) ∧
        es.length ≤ BTREE_CAPACITY ∧
        cs.length = es.length + 1 ∧
        BTreeLenWfChildren cs

  def BTreeLenWfChildren {K V : Type} : List (BTreeNode K V) → Prop
    | [] => True
    | c :: rest => BTreeLenWf false c ∧ BTreeLenWfChildren rest
end

theorem btreeLenWfChildren_iff {K V : Type} :
    ∀ cs : List (BTreeNode K V),
      BTreeLenWfChildren cs ↔ ∀ c ∈ cs, BTreeLenWf false c
  | [] => by simp [BTreeLenWfChildren]
  | _ :: rest => by simp [BTreeLenWfChildren, btreeLenWfChildren_iff rest]

theorem btreeLenWf_leaf_iff {K V : Type} (isRoot : Bool) (es : List (K × V)) :
    BTreeLenWf isRoot (.leaf es) ↔
      (if isRoot then True else BTREE_MIN_LEN ≤ es.length) ∧ es.length ≤ BTREE_CAPACITY :=
  Iff.rfl

theorem btreeLenWf_internal_iff {K V : Type} (isRoot : Bool)
    (es : List (K × V)) (cs : List (BTreeNode K V)) :
    BTreeLenWf isRoot (.internal es cs) ↔
      (if isRoot then 1 ≤ es.length else BTREE_MIN_LEN ≤ es.length) ∧
      es.length ≤ BTREE_CAPACITY ∧
      cs.length = es.length + 1 ∧
      ∀ c ∈ cs, BTreeLenWf false c := by
  simp [BTreeLenWf, btreeLenWfChildren_iff]

theorem btreeLenWf_entries_le {K V : Type} {isRoot : Bool} {t : BTreeNode K V}
    (hwf : BTreeLenWf isRoot t) : t.entries.length ≤ BTREE_CAPACITY := by
  cases t with
  | leaf es => exact hwf.2
  | internal es cs => exact hwf.2.1

theorem btreeLenWf_of_nonRoot_to_root {K V : Type} {t : BTreeNode K V}
    (hwf : BTreeLenWf false t) : BTreeLenWf true t := by
  cases t with
  | leaf es =>
      simp only [btreeLenWf_leaf_iff, ↓reduceIte, true_and] at hwf ⊢
      exact hwf.2
  | internal es cs =>
      simp only [btreeLenWf_internal_iff, Bool.false_eq_true, ↓reduceIte] at hwf ⊢
      refine ⟨?_, hwf.2.1, hwf.2.2.1, hwf.2.2.2⟩
      have hmin : BTREE_MIN_LEN = 5 := rfl
      omega

mutual
  /-- Uniform height invariant: leaves have height `0`, internal nodes of height `h + 1` have all
      children of height `h`. -/
  def BTreeHeightWf {K V : Type} : Nat → BTreeNode K V → Prop
    | 0, .leaf _ => True
    | 0, .internal _ _ => False
    | _ + 1, .leaf _ => False
    | h + 1, .internal _ cs => BTreeHeightWfChildren h cs

  def BTreeHeightWfChildren {K V : Type} (h : Nat) : List (BTreeNode K V) → Prop
    | [] => True
    | c :: rest => BTreeHeightWf h c ∧ BTreeHeightWfChildren h rest
end

theorem btreeHeightWfChildren_iff {K V : Type} (h : Nat) :
    ∀ cs : List (BTreeNode K V),
      BTreeHeightWfChildren h cs ↔ ∀ c ∈ cs, BTreeHeightWf h c
  | [] => by simp [BTreeHeightWfChildren]
  | _ :: rest => by simp [BTreeHeightWfChildren, btreeHeightWfChildren_iff h rest]

theorem btreeHeightWf_internal_iff {K V : Type} (h : Nat)
    (es : List (K × V)) (cs : List (BTreeNode K V)) :
    BTreeHeightWf (h + 1) (.internal es cs) ↔ ∀ c ∈ cs, BTreeHeightWf h c := by
  simp [BTreeHeightWf, btreeHeightWfChildren_iff]

/-- Strict ascending key order on a node's in-order flattening. -/
@[expose] def BTreeSorted {K V : Type} (ord : StrictOrder K) (t : BTreeNode K V) : Prop :=
  IsStrictSorted ord (t.toList.map Prod.fst)

/-- Full B-tree node invariant combining occupancy, uniform height, and strict key order. -/
@[expose] def BTreeInv {K V : Type} (ord : StrictOrder K) (isRoot : Bool) (h : Nat)
    (t : BTreeNode K V) : Prop :=
  BTreeLenWf isRoot t ∧ BTreeHeightWf h t ∧ BTreeSorted ord t

/-- Full invariant for a `BTreeRoot`. -/
@[expose] def BTreeRootInv {K V : Type} (ord : StrictOrder K) : BTreeRoot K V → Prop
  | .empty => True
  | .root h t => BTreeInv ord true h t

/-- Non-vacuity witness for `BTreeLenWf` on an empty root leaf. -/
theorem BTreeLenWf_init {K V : Type} : BTreeLenWf true (.leaf ([] : List (K × V))) := by
  simp [btreeLenWf_leaf_iff, BTREE_CAPACITY]

/-- Non-vacuity witness for `BTreeHeightWf` on an empty leaf. -/
theorem BTreeHeightWf_init {K V : Type} : BTreeHeightWf 0 (.leaf ([] : List (K × V))) := by
  simp [BTreeHeightWf]

/-- Non-vacuity witness for `BTreeInv` on an empty root leaf. -/
theorem BTreeInv_init {K V : Type} (ord : StrictOrder K) :
    BTreeInv ord true 0 (.leaf ([] : List (K × V))) :=
  ⟨BTreeLenWf_init, BTreeHeightWf_init, by simp [BTreeSorted, IsStrictSorted]⟩

/-- Non-empty root witness for `BTreeInv` on a singleton leaf. -/
theorem BTreeInv_singleton {K V : Type} (ord : StrictOrder K) (k : K) (v : V) :
    BTreeInv ord true 0 (.leaf [(k, v)]) :=
  ⟨by simp [btreeLenWf_leaf_iff, BTREE_CAPACITY, BTREE_B],
   by simp [BTreeHeightWf],
   by simp [BTreeSorted, IsStrictSorted]⟩

/-- Non-vacuity witness for `BTreeRootInv` on an empty `BTreeRoot`. -/
theorem BTreeRootInv_init {K V : Type} (ord : StrictOrder K) :
    BTreeRootInv ord (.empty : BTreeRoot K V) :=
  trivial

/-- Non-empty witness for `BTreeRootInv` on a singleton root leaf. -/
theorem BTreeRootInv_singleton {K V : Type} (ord : StrictOrder K) (k : K) (v : V) :
    BTreeRootInv ord (.root 0 (.leaf [(k, v)])) :=
  BTreeInv_singleton ord k v

/-! ## 5. Linear Search, Lookup, and Value Update -/

/-- Auxiliary index-accumulating loop for `searchLinear`. -/
@[expose] def searchLinearGo {K : Type} (ord : StrictOrder K) (target : K)
    (idx : Nat) : List K → Nat × Bool
  | [] => (idx, false)
  | k :: rest =>
      match ord.cmp target k with
      | .gt => searchLinearGo ord target (idx + 1) rest
      | .eq => (idx, true)
      | .lt => (idx, false)

/-- Exact model of `alloc::collections::btree::search::search_linear`:
    returns `(idx, true)` when `keys[idx] == target`, or `(idx, false)` where `idx` is the
    first index with `target < keys[idx]` (or `keys.length` if all keys are `< target`). -/
@[expose] def searchLinear {K : Type} (ord : StrictOrder K) (keys : List K) (target : K) :
    Nat × Bool :=
  searchLinearGo ord target 0 keys

private theorem searchLinearGo_spec {K : Type} (ord : StrictOrder K) (target : K) :
    ∀ (idx : Nat) (ks : List K),
      idx ≤ (searchLinearGo ord target idx ks).1 ∧
      (searchLinearGo ord target idx ks).1 ≤ idx + ks.length ∧
      (∀ j, j < (searchLinearGo ord target idx ks).1 - idx → ∀ (hjb : j < ks.length),
        ord.lt (ks[j]'hjb) target) ∧
      ((searchLinearGo ord target idx ks).2 = true →
        ∃ hlt : (searchLinearGo ord target idx ks).1 - idx < ks.length,
          ks[(searchLinearGo ord target idx ks).1 - idx]'hlt = target) ∧
      ((searchLinearGo ord target idx ks).2 = false →
        ∀ hlt : (searchLinearGo ord target idx ks).1 - idx < ks.length,
          ord.lt target (ks[(searchLinearGo ord target idx ks).1 - idx]'hlt))
  | idx, [] => by simp [searchLinearGo]
  | idx, k :: rest => by
      cases hcmp : ord.cmp target k with
      | gt =>
          have hstep : searchLinearGo ord target idx (k :: rest) =
              searchLinearGo ord target (idx + 1) rest := by
            simp [searchLinearGo, hcmp]
          rw [hstep]
          have hlt : ord.lt k target := (ord.gt_iff_lt target k).mp hcmp
          have ih := searchLinearGo_spec ord target (idx + 1) rest
          refine ⟨by omega, by simp; omega, ?_, ?_, ?_⟩
          · intro j hj hjb
            cases j with
            | zero => simpa using hlt
            | succ j' => simpa using ih.2.2.1 j' (by omega) (by simp at hjb; omega)
          · intro htrue
            rcases ih.2.2.2.1 htrue with ⟨hlt', heq⟩
            refine ⟨by simp; omega, ?_⟩
            have hidx : (searchLinearGo ord target (idx + 1) rest).1 - idx =
                ((searchLinearGo ord target (idx + 1) rest).1 - (idx + 1)) + 1 := by omega
            simpa [hidx] using heq
          · intro hfalse hlt'
            have hidx : (searchLinearGo ord target (idx + 1) rest).1 - idx =
                ((searchLinearGo ord target (idx + 1) rest).1 - (idx + 1)) + 1 := by omega
            have hlt2 : (searchLinearGo ord target (idx + 1) rest).1 - (idx + 1) < rest.length := by
              simp at hlt'; omega
            simpa [hidx] using ih.2.2.2.2 hfalse hlt2
      | eq =>
          have hstep : searchLinearGo ord target idx (k :: rest) = (idx, true) := by
            simp [searchLinearGo, hcmp]
          rw [hstep]
          have heq : target = k := (ord.cmp_eq_iff target k).mp hcmp
          refine ⟨Nat.le_refl _, by simp, fun _ hj _ => by omega,
            fun _ => ⟨by simp, by simpa using heq.symm⟩, fun h => by cases h⟩
      | lt =>
          have hstep : searchLinearGo ord target idx (k :: rest) = (idx, false) := by
            simp [searchLinearGo, hcmp]
          rw [hstep]
          refine ⟨Nat.le_refl _, by simp, fun _ hj _ => by omega,
            (fun h => by cases h), fun _ _ => by simpa [StrictOrder.lt] using hcmp⟩

theorem searchLinear_le_length {K : Type} (ord : StrictOrder K) (keys : List K) (target : K) :
    (searchLinear ord keys target).1 ≤ keys.length := by
  simpa [searchLinear] using (searchLinearGo_spec ord target 0 keys).2.1

theorem searchLinear_prefix_lt {K : Type} (ord : StrictOrder K) (keys : List K) (target : K)
    {j : Nat} (hj : j < (searchLinear ord keys target).1) :
    ord.lt (keys[j]'(Nat.lt_of_lt_of_le hj (searchLinear_le_length ord keys target))) target := by
  simpa [searchLinear] using (searchLinearGo_spec ord target 0 keys).2.2.1 j
    (by simpa [searchLinear] using hj)
    (Nat.lt_of_lt_of_le hj (searchLinear_le_length ord keys target))

theorem searchLinear_found {K : Type} (ord : StrictOrder K) (keys : List K) (target : K)
    (hfound : (searchLinear ord keys target).2 = true) :
    keys[(searchLinear ord keys target).1]? = some target := by
  rcases (searchLinearGo_spec ord target 0 keys).2.2.2.1 (by simpa [searchLinear] using hfound) with ⟨hlt, heq⟩
  simp only [searchLinear] at hlt heq ⊢
  rw [List.getElem?_eq_getElem (by simpa using hlt)]
  simpa using congrArg some heq

theorem searchLinear_not_found_next_gt {K : Type} (ord : StrictOrder K) (keys : List K)
    (target : K) (hnot : (searchLinear ord keys target).2 = false)
    (hlt : (searchLinear ord keys target).1 < keys.length) :
    ord.lt target (keys[(searchLinear ord keys target).1]'hlt) := by
  simpa [searchLinear] using
    (searchLinearGo_spec ord target 0 keys).2.2.2.2
      (by simpa [searchLinear] using hnot) (by simpa [searchLinear] using hlt)

mutual
  /-- Recursive B-tree lookup via `searchLinear`. -/
  def BTreeNode.lookup {K V : Type} (ord : StrictOrder K) : BTreeNode K V → K → Option V
    | .leaf es, k =>
        let (idx, found) := searchLinear ord (es.map Prod.fst) k
        if found then (es[idx]?).map Prod.snd else none
    | .internal es cs, k =>
        let (idx, found) := searchLinear ord (es.map Prod.fst) k
        if found then (es[idx]?).map Prod.snd
        else BTreeNode.lookupChild ord cs idx k

  def BTreeNode.lookupChild {K V : Type} (ord : StrictOrder K) :
      List (BTreeNode K V) → Nat → K → Option V
    | [], _, _ => none
    | c :: _, 0, k => BTreeNode.lookup ord c k
    | _ :: rest, idx + 1, k => BTreeNode.lookupChild ord rest idx k
end

theorem BTreeNode.lookupChild_eq {K V : Type} (ord : StrictOrder K) :
    ∀ (cs : List (BTreeNode K V)) (idx : Nat) (k : K),
      BTreeNode.lookupChild ord cs idx k =
        match cs[idx]? with
        | some c => c.lookup ord k
        | none => none
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: rest, idx + 1, k => BTreeNode.lookupChild_eq ord rest idx k

@[simp] theorem BTreeNode.lookup_leaf {K V : Type} (ord : StrictOrder K)
    (es : List (K × V)) (k : K) :
    (BTreeNode.leaf es).lookup ord k =
      let (idx, found) := searchLinear ord (es.map Prod.fst) k
      if found then (es[idx]?).map Prod.snd else none := by
  simp [BTreeNode.lookup]

@[simp] theorem BTreeNode.lookup_internal {K V : Type} (ord : StrictOrder K)
    (es : List (K × V)) (cs : List (BTreeNode K V)) (k : K) :
    (BTreeNode.internal es cs).lookup ord k =
      let (idx, found) := searchLinear ord (es.map Prod.fst) k
      if found then (es[idx]?).map Prod.snd
      else BTreeNode.lookupChild ord cs idx k := by
  simp [BTreeNode.lookup]

/-- Lookup on a `BTreeRoot`. -/
@[expose] def BTreeRoot.lookup {K V : Type} (ord : StrictOrder K) : BTreeRoot K V → K → Option V
  | .empty, _ => none
  | .root _ t, k => t.lookup ord k

private theorem pairwise_append_lt {K : Type} {ord : StrictOrder K} {xs ys : List K}
    (h : List.Pairwise ord.lt (xs ++ ys)) :
    List.Pairwise ord.lt xs ∧ List.Pairwise ord.lt ys ∧ ∀ x ∈ xs, ∀ y ∈ ys, ord.lt x y := by
  have h1 := List.pairwise_append.mp h
  exact ⟨h1.1, h1.2.1, h1.2.2⟩

private theorem interleaveEntries_split_idx {K V : Type}
    (es : List (K × V)) (cs : List (List (K × V))) (idx : Nat)
    (hlen : cs.length = es.length + 1) (hidx : idx ≤ es.length) :
    interleaveEntries es cs =
      interleaveEntries (es.take idx) (cs.take idx ++ [[]]) ++
      (cs[idx]'(by omega)) ++
      interleaveEntries (es.drop idx) ([] :: cs.drop (idx + 1)) := by
  have hes : es = es.take idx ++ es.drop idx := (List.take_append_drop idx es).symm
  have hcs : cs = cs.take idx ++ (cs[idx]'(by omega)) :: cs.drop (idx + 1) := by
    have h1 := List.take_append_drop idx cs
    rw [List.drop_eq_getElem_cons (by omega)] at h1
    exact h1.symm
  have hlen1 : (cs.take idx).length = (es.take idx).length := by
    simp [List.length_take]; omega
  calc interleaveEntries es cs
      = interleaveEntries (es.take idx ++ es.drop idx)
          (cs.take idx ++ (cs[idx]'(by omega)) :: cs.drop (idx + 1)) := by
            rw [← hes, ← hcs]
    _ = interleaveEntries (es.take idx) (cs.take idx ++ [[]]) ++
        (cs[idx]'(by omega)) ++
        interleaveEntries (es.drop idx) ([] :: cs.drop (idx + 1)) :=
          interleaveEntries_split_hole (es.take idx) (es.drop idx) (cs.take idx)
            (cs[idx]'(by omega)) (cs.drop (idx + 1)) hlen1

private theorem interleaveEntries_take_snoc_last {K V : Type}
    (es : List (K × V)) (cs : List (List (K × V))) (idx : Nat)
    (hlen : cs.length = es.length + 1) (hpos : 0 < idx) (hidx : idx ≤ es.length) :
    ∃ pre', interleaveEntries (es.take idx) (cs.take idx ++ [[]]) =
      pre' ++ [es[idx - 1]'(by omega)] := by
  have h1 : es.take idx = es.take (idx - 1) ++ [es[idx - 1]'(by omega)] := by
    have := List.take_succ_eq_append_getElem (l := es) (i := idx - 1) (by omega)
    rw [Nat.sub_add_cancel hpos] at this; exact this
  have h2 : cs.take idx = cs.take (idx - 1) ++ [cs[idx - 1]'(by omega)] := by
    have := List.take_succ_eq_append_getElem (l := cs) (i := idx - 1) (by omega)
    rw [Nat.sub_add_cancel hpos] at this; exact this
  rw [h1, h2]
  have hlen' : (cs.take (idx - 1) ++ [cs[idx - 1]'(by omega)]).length =
      (es.take (idx - 1)).length + 1 := by
    simp [List.length_take]; omega
  refine ⟨interleaveEntries (es.take (idx - 1)) (cs.take (idx - 1) ++ [cs[idx - 1]'(by omega)]), ?_⟩
  exact interleaveEntries_snoc (es.take (idx - 1)) (cs.take (idx - 1) ++ [cs[idx - 1]'(by omega)])
    (es[idx - 1]'(by omega)) [] hlen'

private theorem interleaveEntries_drop_cons_head {K V : Type}
    (es : List (K × V)) (cs : List (List (K × V))) (idx : Nat)
    (hlt : idx < es.length) :
    interleaveEntries (es.drop idx) ([] :: cs.drop (idx + 1)) =
      (es[idx]'hlt) :: interleaveEntries (es.drop (idx + 1)) (cs.drop (idx + 1)) := by
  rw [List.drop_eq_getElem_cons hlt]
  simp [interleaveEntries]

private theorem lookupList_of_middle_eq {K V : Type} (ord : StrictOrder K)
    {pre mid post : List (K × V)} {k : K}
    (hpre : ∀ p ∈ pre, ord.lt p.1 k) (hpost : ∀ p ∈ post, ord.lt k p.1) :
    lookupList ord (pre ++ mid ++ post) k = lookupList ord mid k := by
  rw [lookupList_append, lookupList_append,
    lookupList_none_of_all_lt ord hpre, lookupList_none_of_all_gt ord hpost]
  cases lookupList ord mid k <;> rfl

/-- For any sorted B-tree node satisfying `BTreeLenWf`, recursive `BTreeNode.lookup` agrees
    identically with `lookupList` on `t.toList`. -/
theorem BTreeNode.lookup_eq_lookupList {K V : Type} (ord : StrictOrder K) :
    ∀ (t : BTreeNode K V) (isRoot : Bool),
      BTreeLenWf isRoot t → BTreeSorted ord t →
      ∀ k, t.lookup ord k = lookupList ord t.toList k
  | .leaf es, _, _, hsort, k => by
      simp only [BTreeNode.lookup, toList_leaf]
      have hle := searchLinear_le_length ord (es.map Prod.fst) k
      simp only [List.length_map] at hle
      generalize hr : searchLinear ord (es.map Prod.fst) k = r
      rcases r with ⟨idx, found⟩
      simp only [hr] at hle
      cases found with
      | true =>
          have hfound : (es.map Prod.fst)[idx]? = some k := by
            simpa [hr] using searchLinear_found ord (es.map Prod.fst) k (by simp [hr])
          have hidx : idx < es.length := by
            cases Nat.lt_or_ge idx es.length with
            | inl h => exact h
            | inr hge =>
                rw [List.getElem?_eq_none (by simp; exact hge)] at hfound; cases hfound
          have hk : (es[idx]'hidx).1 = k := by
            rw [List.getElem?_eq_getElem (by simp; exact hidx)] at hfound
            simpa using hfound
          simp only [↓reduceIte, List.getElem?_eq_getElem hidx, Option.map_some]
          have hsplit : es = es.take idx ++ [es[idx]'hidx] ++ es.drop (idx + 1) := by
            have h1 := List.take_append_drop idx es
            rw [List.drop_eq_getElem_cons hidx] at h1
            exact h1.symm.trans (by simp)
          have hsort' : List.Pairwise ord.lt
              ((es.take idx).map Prod.fst ++ [(es[idx]'hidx).1] ++ (es.drop (idx + 1)).map Prod.fst) := by
            have h0 : List.Pairwise ord.lt ((es.take idx ++ [es[idx]'hidx] ++ es.drop (idx + 1)).map Prod.fst) := by
              rw [← hsplit]; exact hsort
            simp only [List.map_append, List.map_cons, List.map_nil] at h0
            exact h0
          rcases pairwise_append_lt hsort' with ⟨hleft, _, hlr⟩
          rcases pairwise_append_lt hleft with ⟨_, _, hpm⟩
          have hpre : ∀ p ∈ es.take idx, ord.lt p.1 k := fun p hp => by
            rw [← hk]
            exact hpm p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩) _ (List.mem_singleton.mpr rfl)
          have hpost : ∀ p ∈ es.drop (idx + 1), ord.lt k p.1 := fun p hp => by
            rw [← hk]
            exact hlr _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))
              p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)
          have hres : lookupList ord (es.take idx ++ [es[idx]'hidx] ++ es.drop (idx + 1)) k =
              some (es[idx]'hidx).2 := by
            rw [lookupList_of_middle_eq ord hpre hpost]
            simp [lookupList, hk, ord.cmp_refl]
          have hres2 : lookupList ord es k = some (es[idx]'hidx).2 := by
            have heq := congrArg (fun l => lookupList ord l k) hsplit
            exact heq.trans hres
          exact hres2.symm
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hsplit : es = es.take idx ++ es.drop idx := (List.take_append_drop idx es).symm
          have hpre : ∀ p ∈ es.take idx, ord.lt p.1 k := fun p hp => by
            rcases List.mem_iff_getElem.mp hp with ⟨j, hj, hpj⟩
            rw [List.length_take] at hj
            have hjlt : j < idx := by omega
            have hltj := searchLinear_prefix_lt ord (es.map Prod.fst) k (by simpa [hr] using hjlt)
            have hget : (es.take idx)[j]'(by rw [List.length_take]; omega) = es[j]'(by omega) :=
              List.getElem_take
            rw [hget] at hpj; subst hpj; simpa using hltj
          have hpost : ∀ p ∈ es.drop idx, ord.lt k p.1 := fun p hp => by
            by_cases hidx : idx < es.length
            · have hnext := searchLinear_not_found_next_gt ord (es.map Prod.fst) k
                (by simp [hr]) (by simpa [hr] using hidx)
              simp only [hr, List.getElem_map] at hnext
              rw [List.drop_eq_getElem_cons hidx] at hp
              rcases List.mem_cons.mp hp with rfl | hmem
              · exact hnext
              · have hsort' : List.Pairwise ord.lt ((es.drop idx).map Prod.fst) := by
                  have h0 : List.Pairwise ord.lt ((es.take idx ++ es.drop idx).map Prod.fst) := by
                    rw [← hsplit]; exact hsort
                  simp only [List.map_append] at h0
                  exact (pairwise_append_lt h0).2.1
                rw [List.drop_eq_getElem_cons hidx, List.map_cons, List.pairwise_cons] at hsort'
                exact ord.lt_trans hnext (hsort'.1 p.1 (List.mem_map.mpr ⟨p, hmem, rfl⟩))
            · have hdrop : es.drop idx = [] := List.drop_eq_nil_of_le (by omega)
              rw [hdrop] at hp; cases hp
          have hres : lookupList ord es k = none := by
            have heq := congrArg (fun l => lookupList ord l k) hsplit
            rw [heq, lookupList_append, lookupList_none_of_all_lt ord hpre,
              lookupList_none_of_all_gt ord hpost]
            rfl
          exact hres.symm
  | .internal es cs, isRoot, hlenWf, hsort, k => by
      have hlenWf' := (btreeLenWf_internal_iff isRoot es cs).mp hlenWf
      have hcsLen : cs.length = es.length + 1 := hlenWf'.2.2.1
      have hcsMapLen : (cs.map toList).length = es.length + 1 := by simp [hcsLen]
      simp only [BTreeNode.lookup, toList_internal]
      have hle := searchLinear_le_length ord (es.map Prod.fst) k
      simp only [List.length_map] at hle
      generalize hr : searchLinear ord (es.map Prod.fst) k = r
      rcases r with ⟨idx, found⟩
      simp only [hr] at hle
      have hsplit := interleaveEntries_split_idx es (cs.map toList) idx hcsMapLen hle
      have hsortFlat : List.Pairwise ord.lt ((interleaveEntries es (cs.map toList)).map Prod.fst) := by
        simpa [BTreeSorted, IsStrictSorted, toList_internal] using hsort
      rw [hsplit] at hsortFlat ⊢
      cases found with
      | true =>
          have hfound : (es.map Prod.fst)[idx]? = some k := by
            simpa [hr] using searchLinear_found ord (es.map Prod.fst) k (by simp [hr])
          have hidx : idx < es.length := by
            cases Nat.lt_or_ge idx es.length with
            | inl h => exact h
            | inr hge =>
                rw [List.getElem?_eq_none (by simp; exact hge)] at hfound; cases hfound
          have hk : (es[idx]'hidx).1 = k := by
            rw [List.getElem?_eq_getElem (by simp; exact hidx)] at hfound
            simpa using hfound
          simp only [↓reduceIte, List.getElem?_eq_getElem hidx, Option.map_some]
          rw [interleaveEntries_drop_cons_head es (cs.map toList) idx hidx] at hsortFlat ⊢
          have hsortFlat' : List.Pairwise ord.lt
              (((interleaveEntries (es.take idx) ((cs.map toList).take idx ++ [[]]) ++
                  (cs.map toList)[idx]'(by omega)).map Prod.fst) ++
                [(es[idx]'hidx).1] ++
                (interleaveEntries (es.drop (idx + 1)) ((cs.map toList).drop (idx + 1))).map Prod.fst) := by
            simpa [List.map_append, List.append_assoc] using hsortFlat
          rcases pairwise_append_lt hsortFlat' with ⟨hleft, _, hlr⟩
          rcases pairwise_append_lt hleft with ⟨_, _, hpm⟩
          have hpre : ∀ p ∈ interleaveEntries (es.take idx) ((cs.map toList).take idx ++ [[]]) ++
              (cs.map toList)[idx]'(by omega), ord.lt p.1 k := fun p hp => by
            rw [← hk]
            exact hpm p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩) _ (List.mem_singleton.mpr rfl)
          have hpost : ∀ p ∈ interleaveEntries (es.drop (idx + 1)) ((cs.map toList).drop (idx + 1)),
              ord.lt k p.1 := fun p hp => by
            rw [← hk]
            exact hlr _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))
              p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)
          have hreassoc :
              interleaveEntries (es.take idx) ((cs.map toList).take idx ++ [[]]) ++
                (cs.map toList)[idx]'(by omega) ++
                (es[idx]'hidx) :: interleaveEntries (es.drop (idx + 1)) ((cs.map toList).drop (idx + 1)) =
              (interleaveEntries (es.take idx) ((cs.map toList).take idx ++ [[]]) ++
                (cs.map toList)[idx]'(by omega)) ++
                [es[idx]'hidx] ++
                interleaveEntries (es.drop (idx + 1)) ((cs.map toList).drop (idx + 1)) := by
            simp [List.append_assoc]
          rw [hreassoc, lookupList_of_middle_eq ord hpre hpost]
          simp [lookupList, hk, ord.cmp_refl]
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [BTreeNode.lookupChild_eq]
          have hidxCs : idx < cs.length := by omega
          rw [List.getElem?_eq_getElem hidxCs]
          have hchildLenWf : BTreeLenWf false (cs[idx]'hidxCs) := hlenWf'.2.2.2 _ (List.getElem_mem hidxCs)
          have hsortFlat' : List.Pairwise ord.lt
              (((interleaveEntries (es.take idx) ((cs.map toList).take idx ++ [[]])).map Prod.fst ++
                ((cs.map toList)[idx]'(by omega)).map Prod.fst) ++
                (interleaveEntries (es.drop idx) ([] :: (cs.map toList).drop (idx + 1))).map Prod.fst) := by
            simpa only [List.map_append] using hsortFlat
          have hsortParts := pairwise_append_lt hsortFlat'
          have hsortLeft := pairwise_append_lt hsortParts.1
          have hchildSorted : BTreeSorted ord (cs[idx]'hidxCs) := by
            simpa [BTreeSorted, IsStrictSorted, List.getElem_map] using hsortLeft.2.1
          have hpre : ∀ p ∈ interleaveEntries (es.take idx) ((cs.map toList).take idx ++ [[]]),
              ord.lt p.1 k := fun p hp => by
            by_cases hpos : 0 < idx
            · rcases interleaveEntries_take_snoc_last es (cs.map toList) idx hcsMapLen hpos hle with
                ⟨pre', hpreEq⟩
              have hltPrev : ord.lt (es[idx - 1]'(by omega)).1 k := by
                have hlt := searchLinear_prefix_lt ord (es.map Prod.fst) k
                  (by simpa [hr] using (by omega : idx - 1 < idx))
                simpa [List.getElem_map] using hlt
              rw [hpreEq] at hp
              rcases List.mem_append.mp hp with hp' | hlast
              · have hsortPre : List.Pairwise ord.lt ((pre' ++ [es[idx - 1]'(by omega)]).map Prod.fst) := by
                  rw [← hpreEq]; exact hsortLeft.1
                have hltLast := (pairwise_append_lt (by simpa [List.map_append] using hsortPre)).2.2
                  p.1 (List.mem_map.mpr ⟨p, hp', rfl⟩) _ (List.mem_singleton.mpr rfl)
                exact ord.lt_trans hltLast hltPrev
              · rw [List.mem_singleton.mp hlast]; exact hltPrev
            · have hidx0 : idx = 0 := by omega
              subst hidx0
              simp [interleaveEntries] at hp
          have hpost : ∀ p ∈ interleaveEntries (es.drop idx) ([] :: (cs.map toList).drop (idx + 1)),
              ord.lt k p.1 := fun p hp => by
            by_cases hlt : idx < es.length
            · have hltNext : ord.lt k (es[idx]'hlt).1 := by
                have h1 := searchLinear_not_found_next_gt ord (es.map Prod.fst) k
                  (by simp [hr]) (by simpa [hr] using hlt)
                simpa [hr, List.getElem_map] using h1
              rw [interleaveEntries_drop_cons_head es (cs.map toList) idx hlt] at hp
              rcases List.mem_cons.mp hp with rfl | htail
              · exact hltNext
              · have hsortPost : List.Pairwise ord.lt
                    (((es[idx]'hlt) ::
                      interleaveEntries (es.drop (idx + 1)) ((cs.map toList).drop (idx + 1))).map Prod.fst) := by
                  rw [← interleaveEntries_drop_cons_head es (cs.map toList) idx hlt]
                  exact hsortParts.2.1
                rw [List.map_cons, List.pairwise_cons] at hsortPost
                exact ord.lt_trans hltNext (hsortPost.1 p.1 (List.mem_map.mpr ⟨p, htail, rfl⟩))
            · have hdrop : es.drop idx = [] := List.drop_eq_nil_of_le (by omega)
              have hdropCs : (cs.map toList).drop (idx + 1) = [] :=
                List.drop_eq_nil_of_le (by omega)
              rw [hdrop, hdropCs] at hp
              simp [interleaveEntries] at hp
          rw [lookupList_of_middle_eq ord hpre hpost]
          have hmem : cs[idx]'hidxCs ∈ cs := List.getElem_mem hidxCs
          have _ : sizeOf (cs[idx]'hidxCs) < sizeOf (BTreeNode.internal es cs) := by
            have h1 := List.sizeOf_lt_of_mem hmem
            simp only [BTreeNode.internal.sizeOf_spec]
            omega
          simpa [List.getElem_map] using
            BTreeNode.lookup_eq_lookupList ord (cs[idx]'hidxCs) false hchildLenWf hchildSorted k
termination_by t => sizeOf t

theorem BTreeRoot.lookup_eq_lookupList {K V : Type} (ord : StrictOrder K)
    {r : BTreeRoot K V} (hinv : BTreeRootInv ord r) (k : K) :
    r.lookup ord k = lookupList ord r.toList k := by
  cases r with
  | empty => rfl
  | root _ t => exact BTreeNode.lookup_eq_lookupList ord t true hinv.1 hinv.2.2 k

mutual
  /-- Pure in-place value update at key `k` (preserving all keys, structure, and occupancy). -/
  def BTreeNode.updateVal {K V : Type} (ord : StrictOrder K) :
      BTreeNode K V → K → V → BTreeNode K V
    | .leaf es, k, v' =>
        let (idx, found) := searchLinear ord (es.map Prod.fst) k
        if found then .leaf (es.set idx (k, v')) else .leaf es
    | .internal es cs, k, v' =>
        let (idx, found) := searchLinear ord (es.map Prod.fst) k
        if found then .internal (es.set idx (k, v')) cs
        else .internal es (BTreeNode.updateChild ord cs idx k v')

  def BTreeNode.updateChild {K V : Type} (ord : StrictOrder K) :
      List (BTreeNode K V) → Nat → K → V → List (BTreeNode K V)
    | [], _, _, _ => []
    | c :: rest, 0, k, v' => BTreeNode.updateVal ord c k v' :: rest
    | c :: rest, idx + 1, k, v' => c :: BTreeNode.updateChild ord rest idx k v'
end

theorem BTreeNode.updateChild_length {K V : Type} (ord : StrictOrder K) :
    ∀ (cs : List (BTreeNode K V)) (idx : Nat) (k : K) (v' : V),
      (BTreeNode.updateChild ord cs idx k v').length = cs.length
  | [], _, _, _ => rfl
  | _ :: _, 0, _, _ => rfl
  | _ :: rest, idx + 1, k, v' => by
      simp [BTreeNode.updateChild, updateChild_length ord rest idx k v']

theorem BTreeNode.updateChild_eq_set {K V : Type} (ord : StrictOrder K) :
    ∀ (cs : List (BTreeNode K V)) (idx : Nat) (k : K) (v' : V),
      BTreeNode.updateChild ord cs idx k v' =
        match cs[idx]? with
        | some c => cs.set idx (c.updateVal ord k v')
        | none => cs
  | [], _, _, _ => rfl
  | _ :: _, 0, _, _ => rfl
  | c :: rest, idx + 1, k, v' => by
      simp only [BTreeNode.updateChild, List.getElem?_cons_succ,
        updateChild_eq_set ord rest idx k v']
      cases rest[idx]? <;> rfl

@[simp] theorem BTreeNode.updateVal_leaf {K V : Type} (ord : StrictOrder K)
    (es : List (K × V)) (k : K) (v' : V) :
    (BTreeNode.leaf es).updateVal ord k v' =
      let (idx, found) := searchLinear ord (es.map Prod.fst) k
      if found then .leaf (es.set idx (k, v')) else .leaf es := by
  simp [BTreeNode.updateVal]

@[simp] theorem BTreeNode.updateVal_internal {K V : Type} (ord : StrictOrder K)
    (es : List (K × V)) (cs : List (BTreeNode K V)) (k : K) (v' : V) :
    (BTreeNode.internal es cs).updateVal ord k v' =
      let (idx, found) := searchLinear ord (es.map Prod.fst) k
      if found then .internal (es.set idx (k, v')) cs
      else .internal es (BTreeNode.updateChild ord cs idx k v') := by
  simp [BTreeNode.updateVal]

/-- Value update on a `BTreeRoot`. -/
@[expose] def BTreeRoot.updateVal {K V : Type} (ord : StrictOrder K) :
    BTreeRoot K V → K → V → BTreeRoot K V
  | .empty, _, _ => .empty
  | .root h t, k, v' => .root h (t.updateVal ord k v')

private theorem mem_of_mem_set {α : Type} :
    ∀ {xs : List α} {idx : Nat} {a b : α}, a ∈ xs.set idx b → a ∈ xs ∨ a = b
  | [], _, _, _, h => by simp at h
  | x :: xs, 0, a, b, h => by
      simp only [List.set, List.mem_cons] at h
      rcases h with rfl | hmem
      · exact Or.inr rfl
      · exact Or.inl (List.mem_cons_of_mem _ hmem)
  | x :: xs, idx + 1, a, b, h => by
      simp only [List.set, List.mem_cons] at h
      rcases h with rfl | hmem
      · exact Or.inl (List.mem_cons_self ..)
      · rcases mem_of_mem_set hmem with h1 | h2
        · exact Or.inl (List.mem_cons_of_mem _ h1)
        · exact Or.inr h2

mutual
  theorem BTreeNode.updateVal_lenWf {K V : Type} (ord : StrictOrder K) :
      ∀ (t : BTreeNode K V) (isRoot : Bool) (k : K) (v' : V),
        BTreeLenWf isRoot t → BTreeLenWf isRoot (t.updateVal ord k v')
    | .leaf es, isRoot, k, v', hwf => by
        simp only [BTreeNode.updateVal]
        split <;> simpa [btreeLenWf_leaf_iff] using hwf
    | .internal es cs, isRoot, k, v', hwf => by
        rw [btreeLenWf_internal_iff] at hwf
        simp only [BTreeNode.updateVal]
        split
        · rw [btreeLenWf_internal_iff]; simpa using hwf
        · rw [btreeLenWf_internal_iff]
          refine ⟨hwf.1, hwf.2.1, ?_, ?_⟩
          · rw [updateChild_length]; exact hwf.2.2.1
          · exact BTreeNode.updateChild_lenWf ord cs _ k v' hwf.2.2.2

  theorem BTreeNode.updateChild_lenWf {K V : Type} (ord : StrictOrder K) :
      ∀ (cs : List (BTreeNode K V)) (idx : Nat) (k : K) (v' : V),
        (∀ c ∈ cs, BTreeLenWf false c) →
        ∀ c ∈ BTreeNode.updateChild ord cs idx k v', BTreeLenWf false c
    | [], _, _, _, _, _, hc => by simp [BTreeNode.updateChild] at hc
    | c0 :: rest, 0, k, v', hwf, c, hc => by
        simp only [BTreeNode.updateChild, List.mem_cons] at hc
        rcases hc with rfl | hmem
        · exact BTreeNode.updateVal_lenWf ord c0 false k v' (hwf c0 (List.mem_cons_self ..))
        · exact hwf c (List.mem_cons_of_mem _ hmem)
    | c0 :: rest, idx + 1, k, v', hwf, c, hc => by
        simp only [BTreeNode.updateChild, List.mem_cons] at hc
        rcases hc with rfl | hmem
        · exact hwf c (List.mem_cons_self ..)
        · exact BTreeNode.updateChild_lenWf ord rest idx k v'
            (fun x hx => hwf x (List.mem_cons_of_mem _ hx)) c hmem
end

theorem BTreeNode.updateVal_heightWf {K V : Type} (ord : StrictOrder K) :
    ∀ (h : Nat) (t : BTreeNode K V) (k : K) (v' : V),
      BTreeHeightWf h t → BTreeHeightWf h (t.updateVal ord k v')
  | 0, .leaf _, _, _, _ => by simp only [BTreeNode.updateVal]; split <;> trivial
  | 0, .internal _ _, _, _, hwf => by cases hwf
  | _ + 1, .leaf _, _, _, hwf => by cases hwf
  | h + 1, .internal es cs, k, v', hwf => by
      rw [btreeHeightWf_internal_iff] at hwf
      simp only [BTreeNode.updateVal]
      split
      · rw [btreeHeightWf_internal_iff]; exact hwf
      · rw [btreeHeightWf_internal_iff]
        intro c hc
        rw [updateChild_eq_set] at hc
        cases hget : cs[(searchLinear ord (es.map Prod.fst) k).1]? with
        | none => rw [hget] at hc; exact hwf c hc
        | some c0 =>
            rw [hget] at hc
            rcases mem_of_mem_set hc with hmem | rfl
            · exact hwf c hmem
            · exact BTreeNode.updateVal_heightWf ord h c0 k v' (hwf c0 (List.mem_of_getElem? hget))

private theorem lt_of_getElem?_some {α : Type} {xs : List α} {i : Nat} {x : α}
    (h : xs[i]? = some x) : i < xs.length := by
  cases Nat.lt_or_ge i xs.length with
  | inl hlt => exact hlt
  | inr hge => rw [List.getElem?_eq_none hge] at h; cases h

mutual
  theorem BTreeNode.updateVal_map_fst {K V : Type} (ord : StrictOrder K) :
      ∀ (t : BTreeNode K V) (k : K) (v' : V),
        (t.updateVal ord k v').toList.map Prod.fst = t.toList.map Prod.fst
    | .leaf es, k, v' => by
        simp only [BTreeNode.updateVal]
        generalize hr : searchLinear ord (es.map Prod.fst) k = r
        rcases r with ⟨idx, found⟩
        cases found with
        | false => rfl
        | true =>
            have hfound : (es.map Prod.fst)[idx]? = some k := by
              simpa [hr] using searchLinear_found ord (es.map Prod.fst) k (by simp [hr])
            simp only [↓reduceIte, toList_leaf, List.map_set]
            have hidx := lt_of_getElem?_some hfound
            have hk : (es.map Prod.fst)[idx]'hidx = k := by
              rw [List.getElem?_eq_getElem hidx] at hfound; simpa using hfound
            rw [← hk]
            exact List.set_getElem_self hidx
    | .internal es cs, k, v' => by
        simp only [BTreeNode.updateVal]
        generalize hr : searchLinear ord (es.map Prod.fst) k = r
        rcases r with ⟨idx, found⟩
        cases found with
        | true =>
            have hfound : (es.map Prod.fst)[idx]? = some k := by
              simpa [hr] using searchLinear_found ord (es.map Prod.fst) k (by simp [hr])
            have hidx := lt_of_getElem?_some hfound
            have hk : (es.map Prod.fst)[idx]'hidx = k := by
              rw [List.getElem?_eq_getElem hidx] at hfound; simpa using hfound
            simp only [↓reduceIte, toList_internal]
            rw [interleaveEntries_map_fst, interleaveEntries_map_fst, List.map_set, ← hk,
              List.set_getElem_self hidx]
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, toList_internal]
            rw [interleaveEntries_map_fst, interleaveEntries_map_fst]
            congr 1
            exact BTreeNode.updateChild_map_fst ord cs idx k v'

  theorem BTreeNode.updateChild_map_fst {K V : Type} (ord : StrictOrder K) :
      ∀ (cs : List (BTreeNode K V)) (idx : Nat) (k : K) (v' : V),
        ((BTreeNode.updateChild ord cs idx k v').map toList).map (List.map Prod.fst) =
          (cs.map toList).map (List.map Prod.fst)
    | [], _, _, _ => rfl
    | c0 :: rest, 0, k, v' => by
        simp only [BTreeNode.updateChild, List.map_cons, BTreeNode.updateVal_map_fst ord c0 k v']
    | c0 :: rest, idx + 1, k, v' => by
        simp only [BTreeNode.updateChild, List.map_cons,
          BTreeNode.updateChild_map_fst ord rest idx k v']
end

theorem BTreeNode.updateVal_sorted {K V : Type} (ord : StrictOrder K)
    {t : BTreeNode K V} (k : K) (v' : V) (hsort : BTreeSorted ord t) :
    BTreeSorted ord (t.updateVal ord k v') := by
  unfold BTreeSorted at hsort ⊢
  rw [BTreeNode.updateVal_map_fst]
  exact hsort

theorem BTreeNode.updateVal_size {K V : Type} (ord : StrictOrder K)
    (t : BTreeNode K V) (k : K) (v' : V) :
    (t.updateVal ord k v').size = t.size := by
  have h := congrArg List.length (BTreeNode.updateVal_map_fst ord t k v')
  simpa [BTreeNode.size] using h

theorem BTreeNode.updateVal_inv {K V : Type} (ord : StrictOrder K)
    {isRoot : Bool} {h : Nat} {t : BTreeNode K V} (k : K) (v' : V)
    (hinv : BTreeInv ord isRoot h t) :
    BTreeInv ord isRoot h (t.updateVal ord k v') :=
  ⟨t.updateVal_lenWf ord isRoot k v' hinv.1,
   t.updateVal_heightWf ord h k v' hinv.2.1,
   t.updateVal_sorted ord k v' hinv.2.2⟩

theorem BTreeRoot.updateVal_inv {K V : Type} (ord : StrictOrder K)
    {r : BTreeRoot K V} (k : K) (v' : V) (hinv : BTreeRootInv ord r) :
    BTreeRootInv ord (r.updateVal ord k v') := by
  cases r with
  | empty => trivial
  | root _ t => exact t.updateVal_inv ord k v' hinv

theorem BTreeRoot.updateVal_size {K V : Type} (ord : StrictOrder K)
    (r : BTreeRoot K V) (k : K) (v' : V) :
    (r.updateVal ord k v').size = r.size := by
  cases r with
  | empty => rfl
  | root _ t => exact t.updateVal_size ord k v'

/-! ## 6. Upward Zipper Algebra (`BTreeZipFrame`, `BTreeZipper`) -/

/-- One parent-level frame in an upward B-tree zipper, with a child hole at index
    `leftEntries.length`. -/
structure BTreeZipFrame (K V : Type) where
  leftEntries : List (K × V)
  rightEntries : List (K × V)
  leftChildren : List (BTreeNode K V)
  rightChildren : List (BTreeNode K V)

/-- Upward B-tree zipper: innermost frame at the head, root frame at the tail. -/
abbrev BTreeZipper (K V : Type) := List (BTreeZipFrame K V)

namespace BTreeZipFrame

@[expose] def holeIdx {K V : Type} (f : BTreeZipFrame K V) : Nat :=
  f.leftEntries.length

@[expose] def totalEntries {K V : Type} (f : BTreeZipFrame K V) : Nat :=
  f.leftEntries.length + f.rightEntries.length

@[expose] def plug {K V : Type} (f : BTreeZipFrame K V) (child : BTreeNode K V) :
    BTreeNode K V :=
  .internal (f.leftEntries ++ f.rightEntries) (f.leftChildren ++ child :: f.rightChildren)

@[expose] def leftToList {K V : Type} (f : BTreeZipFrame K V) : List (K × V) :=
  interleaveEntries f.leftEntries (f.leftChildren.map BTreeNode.toList ++ [[]])

@[expose] def rightToList {K V : Type} (f : BTreeZipFrame K V) : List (K × V) :=
  interleaveEntries f.rightEntries ([] :: f.rightChildren.map BTreeNode.toList)

@[expose] def HeightWf {K V : Type} (childH : Nat) (f : BTreeZipFrame K V) : Prop :=
  (∀ c ∈ f.leftChildren, BTreeHeightWf childH c) ∧
  (∀ c ∈ f.rightChildren, BTreeHeightWf childH c)

@[expose] def LenWf {K V : Type} (isRoot : Bool) (f : BTreeZipFrame K V) : Prop :=
  (if isRoot then 1 ≤ f.totalEntries else BTREE_MIN_LEN ≤ f.totalEntries) ∧
  f.totalEntries ≤ BTREE_CAPACITY ∧
  f.leftChildren.length = f.leftEntries.length ∧
  f.rightChildren.length = f.rightEntries.length ∧
  (∀ c ∈ f.leftChildren, BTreeLenWf false c) ∧
  (∀ c ∈ f.rightChildren, BTreeLenWf false c)

/-- Non-vacuity witness for `BTreeZipFrame.HeightWf`. -/
theorem HeightWf_init {K V : Type} (childH : Nat) :
    BTreeZipFrame.HeightWf childH
      ({ leftEntries := [], rightEntries := [], leftChildren := [], rightChildren := [] } :
        BTreeZipFrame K V) := by
  simp [HeightWf]

/-- Non-vacuity witness for `BTreeZipFrame.LenWf` on a 1-entry root frame. -/
theorem LenWf_init {K V : Type} (e0 e1 e2 e3 e4 e5 : K × V) :
    BTreeZipFrame.LenWf true
      ({ leftEntries := [], rightEntries := [e0], leftChildren := [],
         rightChildren := [.leaf [e1, e2, e3, e4, e5]] } : BTreeZipFrame K V) := by
  simp [LenWf, totalEntries, BTREE_CAPACITY, BTREE_MIN_LEN, BTREE_B, btreeLenWf_leaf_iff]

theorem toList_plug {K V : Type} (f : BTreeZipFrame K V) (child : BTreeNode K V)
    (hlen : f.leftChildren.length = f.leftEntries.length) :
    (f.plug child).toList = f.leftToList ++ child.toList ++ f.rightToList := by
  simp only [plug, BTreeNode.toList_internal, leftToList, rightToList, List.map_append,
    List.map_cons]
  exact interleaveEntries_split_hole f.leftEntries f.rightEntries
    (f.leftChildren.map BTreeNode.toList) child.toList (f.rightChildren.map BTreeNode.toList)
    (by simp [hlen])

theorem heightWf_plug {K V : Type} {childH : Nat} {f : BTreeZipFrame K V} {child : BTreeNode K V}
    (hf : f.HeightWf childH) (hc : BTreeHeightWf childH child) :
    BTreeHeightWf (childH + 1) (f.plug child) := by
  rw [plug, btreeHeightWf_internal_iff]
  intro c hmem
  rcases List.mem_append.mp hmem with hl | hr
  · exact hf.1 c hl
  · rcases List.mem_cons.mp hr with rfl | hr'
    · exact hc
    · exact hf.2 c hr'

theorem lenWf_plug {K V : Type} {isRoot : Bool} {f : BTreeZipFrame K V} {child : BTreeNode K V}
    (hf : f.LenWf isRoot) (hc : BTreeLenWf false child) :
    BTreeLenWf isRoot (f.plug child) := by
  rw [plug, btreeLenWf_internal_iff]
  refine ⟨by simpa [totalEntries] using hf.1, by simpa [totalEntries] using hf.2.1, ?_, ?_⟩
  · simp [hf.2.2.1, hf.2.2.2.1]; omega
  · intro c hmem
    rcases List.mem_append.mp hmem with hl | hr
    · exact hf.2.2.2.2.1 c hl
    · rcases List.mem_cons.mp hr with rfl | hr'
      · exact hc
      · exact hf.2.2.2.2.2 c hr'

end BTreeZipFrame

namespace BTreeZipper

/-- Plug a subtree upward through all frames of a zipper. -/
@[expose] def plug {K V : Type} : BTreeZipper K V → BTreeNode K V → BTreeNode K V
  | [], child => child
  | f :: rest, child => plug rest (f.plug child)

@[expose] def leftToList {K V : Type} : BTreeZipper K V → List (K × V)
  | [] => []
  | f :: rest => leftToList rest ++ f.leftToList

@[expose] def rightToList {K V : Type} : BTreeZipper K V → List (K × V)
  | [] => []
  | f :: rest => f.rightToList ++ rightToList rest

@[expose] def outerSize {K V : Type} (z : BTreeZipper K V) : Nat :=
  (leftToList z).length + (rightToList z).length

/-- Structural height well-formedness along a zipper whose hole has height `childH`. -/
@[expose] def HeightWf {K V : Type} : Nat → BTreeZipper K V → Prop
  | _, [] => True
  | childH, f :: rest => f.HeightWf childH ∧ HeightWf (childH + 1) rest

/-- Occupancy well-formedness along a zipper whose outermost frame is the tree root. -/
@[expose] def LenWf {K V : Type} : BTreeZipper K V → Prop
  | [] => True
  | [f] => f.LenWf true
  | f :: g :: rest => f.LenWf false ∧ LenWf (g :: rest)

/-- Non-vacuity witness for `BTreeZipper.HeightWf` on the empty zipper. -/
theorem HeightWf_init {K V : Type} (childH : Nat) :
    BTreeZipper.HeightWf childH ([] : BTreeZipper K V) :=
  trivial

/-- Non-vacuity witness for `BTreeZipper.LenWf` on the empty zipper. -/
theorem LenWf_init {K V : Type} :
    BTreeZipper.LenWf ([] : BTreeZipper K V) :=
  trivial

theorem toList_plug {K V : Type} :
    ∀ (z : BTreeZipper K V) (child : BTreeNode K V),
      (∀ f ∈ z, f.leftChildren.length = f.leftEntries.length) →
      (plug z child).toList = leftToList z ++ child.toList ++ rightToList z
  | [], child, _ => by simp [plug, leftToList, rightToList]
  | f :: rest, child, hlen => by
      simp only [plug, leftToList, rightToList]
      rw [toList_plug rest (f.plug child) (fun g hg => hlen g (List.mem_cons_of_mem _ hg))]
      rw [f.toList_plug child (hlen f (List.mem_cons_self ..))]
      simp [List.append_assoc]

theorem size_plug {K V : Type} (z : BTreeZipper K V) (child : BTreeNode K V)
    (hlen : ∀ f ∈ z, f.leftChildren.length = f.leftEntries.length) :
    (plug z child).size = outerSize z + child.size := by
  simp only [BTreeNode.size, outerSize, toList_plug z child hlen, List.length_append]
  omega

theorem heightWf_plug {K V : Type} :
    ∀ (z : BTreeZipper K V) (childH : Nat) (child : BTreeNode K V),
      HeightWf childH z → BTreeHeightWf childH child →
      BTreeHeightWf (childH + z.length) (plug z child)
  | [], _, child, _, hc => by simpa [plug] using hc
  | f :: rest, childH, child, ⟨hf, hrest⟩, hc => by
      have h1 := heightWf_plug rest (childH + 1) (f.plug child) hrest (f.heightWf_plug hf hc)
      simpa [plug, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h1

theorem lenWf_plug {K V : Type} :
    ∀ (z : BTreeZipper K V) (child : BTreeNode K V),
      LenWf z →
      (if z.isEmpty then BTreeLenWf true child else BTreeLenWf false child) →
      BTreeLenWf true (plug z child)
  | [], child, _, hc => by simpa [plug] using hc
  | [f], child, hf, hc => by simpa [plug] using f.lenWf_plug hf hc
  | f :: g :: rest, child, ⟨hf, hrest⟩, hc =>
      lenWf_plug (g :: rest) (f.plug child) hrest (by simpa using f.lenWf_plug hf hc)

end BTreeZipper

/-! ## 7. Split-on-Insert & Borrow/Merge-on-Remove Algebra -/

/-- Split a node of `≥ mid + 1` entries at index `mid` (typically `mid = BTREE_MIN_LEN = 5` on
    a full `BTREE_CAPACITY = 11` node), yielding `(left, promotedSep, right)`. -/
@[expose] def splitNodeAt {K V : Type} (mid : Nat) :
    BTreeNode K V → Option (BTreeNode K V × (K × V) × BTreeNode K V)
  | .leaf es =>
      match es[mid]? with
      | none => none
      | some sep => some (.leaf (es.take mid), sep, .leaf (es.drop (mid + 1)))
  | .internal es cs =>
      match es[mid]? with
      | none => none
      | some sep =>
          some (.internal (es.take mid) (cs.take (mid + 1)), sep,
                .internal (es.drop (mid + 1)) (cs.drop (mid + 1)))

theorem splitNodeAt_toList {K V : Type} {mid : Nat} {t left right : BTreeNode K V} {sep : K × V}
    (hsplit : splitNodeAt mid t = some (left, sep, right))
    (hcs : match t with | .leaf _ => True | .internal es cs => cs.length = es.length + 1) :
    left.toList ++ sep :: right.toList = t.toList := by
  cases t with
  | leaf es =>
      simp only [splitNodeAt] at hsplit
      cases hget : es[mid]? with
      | none => rw [hget] at hsplit; cases hsplit
      | some s =>
          rw [hget] at hsplit
          simp only [Option.some.injEq, Prod.mk.injEq] at hsplit
          rcases hsplit with ⟨rfl, rfl, rfl⟩
          have hlt := lt_of_getElem?_some hget
          have hs : es[mid]'hlt = s := by
            rw [List.getElem?_eq_getElem hlt] at hget; simpa using hget
          simp only [BTreeNode.toList_leaf]
          have h1 := List.take_append_drop mid es
          rw [List.drop_eq_getElem_cons hlt, hs] at h1
          exact h1
  | internal es cs =>
      simp only [splitNodeAt] at hsplit
      cases hget : es[mid]? with
      | none => rw [hget] at hsplit; cases hsplit
      | some s =>
          rw [hget] at hsplit
          simp only [Option.some.injEq, Prod.mk.injEq] at hsplit
          rcases hsplit with ⟨rfl, rfl, rfl⟩
          have hlt := lt_of_getElem?_some hget
          have hs : es[mid]'hlt = s := by
            rw [List.getElem?_eq_getElem hlt] at hget; simpa using hget
          simp only [BTreeNode.toList_internal]
          have hes : es = es.take mid ++ s :: es.drop (mid + 1) := by
            have h1 := List.take_append_drop mid es
            rw [List.drop_eq_getElem_cons hlt, hs] at h1
            exact h1.symm
          have hcsEq : cs = cs.take (mid + 1) ++ cs.drop (mid + 1) :=
            (List.take_append_drop (mid + 1) cs).symm
          have hlen1 : ((cs.take (mid + 1)).map BTreeNode.toList).length = (es.take mid).length + 1 := by
            simp [List.length_take]; omega
          calc interleaveEntries (es.take mid) ((cs.take (mid + 1)).map BTreeNode.toList) ++
                s :: interleaveEntries (es.drop (mid + 1)) ((cs.drop (mid + 1)).map BTreeNode.toList)
              = interleaveEntries (es.take mid ++ s :: es.drop (mid + 1))
                  ((cs.take (mid + 1)).map BTreeNode.toList ++ (cs.drop (mid + 1)).map BTreeNode.toList) :=
                (interleaveEntries_merge (es.take mid) (es.drop (mid + 1)) s
                  ((cs.take (mid + 1)).map BTreeNode.toList) ((cs.drop (mid + 1)).map BTreeNode.toList)
                  hlen1).symm
            _ = interleaveEntries es (cs.map BTreeNode.toList) := by
                rw [← List.map_append, ← hes, ← hcsEq]

theorem splitNodeAt_heightWf {K V : Type} {h mid : Nat} {t left right : BTreeNode K V} {sep : K × V}
    (hsplit : splitNodeAt mid t = some (left, sep, right)) (hh : BTreeHeightWf h t) :
    BTreeHeightWf h left ∧ BTreeHeightWf h right := by
  cases t with
  | leaf es =>
      cases h with
      | zero =>
          simp only [splitNodeAt] at hsplit
          cases hget : es[mid]? with
          | none => rw [hget] at hsplit; cases hsplit
          | some s =>
              rw [hget] at hsplit
              simp only [Option.some.injEq, Prod.mk.injEq] at hsplit
              rcases hsplit with ⟨rfl, rfl, rfl⟩
              exact ⟨trivial, trivial⟩
      | succ _ => cases hh
  | internal es cs =>
      cases h with
      | zero => cases hh
      | succ h' =>
          rw [btreeHeightWf_internal_iff] at hh
          simp only [splitNodeAt] at hsplit
          cases hget : es[mid]? with
          | none => rw [hget] at hsplit; cases hsplit
          | some s =>
              rw [hget] at hsplit
              simp only [Option.some.injEq, Prod.mk.injEq] at hsplit
              rcases hsplit with ⟨rfl, rfl, rfl⟩
              refine ⟨(btreeHeightWf_internal_iff ..).mpr ?_, (btreeHeightWf_internal_iff ..).mpr ?_⟩
              · intro c hc; exact hh c (List.mem_of_mem_take hc)
              · intro c hc; exact hh c (List.mem_of_mem_drop hc)

theorem splitNodeAt_full_lenWf {K V : Type} {isRoot : Bool} {t left right : BTreeNode K V}
    {sep : K × V} (hfull : t.entries.length = BTREE_CAPACITY)
    (hwf : BTreeLenWf isRoot t) (hsplit : splitNodeAt BTREE_MIN_LEN t = some (left, sep, right)) :
    BTreeLenWf false left ∧ BTreeLenWf false right := by
  have hcap : BTREE_CAPACITY = 11 := rfl
  have hmin : BTREE_MIN_LEN = 5 := rfl
  cases t with
  | leaf es =>
      simp only [BTreeNode.entries] at hfull
      simp only [splitNodeAt] at hsplit
      cases hget : es[BTREE_MIN_LEN]? with
      | none =>
          have := List.getElem?_eq_none_iff.mp hget; omega
      | some s =>
          rw [hget] at hsplit
          simp only [Option.some.injEq, Prod.mk.injEq] at hsplit
          rcases hsplit with ⟨rfl, rfl, rfl⟩
          simp only [btreeLenWf_leaf_iff, Bool.false_eq_true, ↓reduceIte, List.length_take,
            List.length_drop]
          omega
  | internal es cs =>
      rw [btreeLenWf_internal_iff] at hwf
      simp only [BTreeNode.entries] at hfull
      simp only [splitNodeAt] at hsplit
      cases hget : es[BTREE_MIN_LEN]? with
      | none =>
          have := List.getElem?_eq_none_iff.mp hget; omega
      | some s =>
          rw [hget] at hsplit
          simp only [Option.some.injEq, Prod.mk.injEq] at hsplit
          rcases hsplit with ⟨rfl, rfl, rfl⟩
          refine ⟨(btreeLenWf_internal_iff ..).mpr ?_, (btreeLenWf_internal_iff ..).mpr ?_⟩
          · refine ⟨by simp [List.length_take]; omega, by simp [List.length_take]; omega,
              by simp [List.length_take]; omega, fun c hc => hwf.2.2.2 c (List.mem_of_mem_take hc)⟩
          · refine ⟨by simp [List.length_drop]; omega, by simp [List.length_drop]; omega,
              by simp [List.length_drop]; omega, fun c hc => hwf.2.2.2 c (List.mem_of_mem_drop hc)⟩

/-- Ascend a zipper inserting `(sep, right)` next to `left`, splitting full internal ancestors
    or creating a new root of height `+1` when the zipper is exhausted. Returns `(heightDelta, root)`. -/
@[expose] def ascendInsert {K V : Type} :
    BTreeZipper K V → BTreeNode K V → (K × V) → BTreeNode K V → Nat × BTreeNode K V
  | [], left, sep, right =>
      (1, .internal [sep] [left, right])
  | f :: rest, left, sep, right =>
      let es := f.leftEntries ++ sep :: f.rightEntries
      let cs := f.leftChildren ++ left :: right :: f.rightChildren
      if es.length ≤ BTREE_CAPACITY then
        (0, BTreeZipper.plug rest (.internal es cs))
      else
        match splitNodeAt BTREE_MIN_LEN (.internal es cs) with
        | some (pLeft, pSep, pRight) => ascendInsert rest pLeft pSep pRight
        | none => (0, BTreeZipper.plug rest (.internal es cs))

theorem ascendInsert_toList {K V : Type} :
    ∀ (z : BTreeZipper K V) (left : BTreeNode K V) (sep : K × V) (right : BTreeNode K V),
      (∀ f ∈ z, f.leftChildren.length = f.leftEntries.length ∧
                f.rightChildren.length = f.rightEntries.length) →
      (ascendInsert z left sep right).2.toList =
        BTreeZipper.leftToList z ++ left.toList ++ sep :: right.toList ++ BTreeZipper.rightToList z
  | [], left, sep, right, _ => by
      simp [ascendInsert, BTreeZipper.leftToList, BTreeZipper.rightToList, interleaveEntries]
  | f :: rest, left, sep, right, hlen => by
      have hf := hlen f (List.mem_cons_self ..)
      have hrest : ∀ g ∈ rest, g.leftChildren.length = g.leftEntries.length ∧
          g.rightChildren.length = g.rightEntries.length :=
        fun g hg => hlen g (List.mem_cons_of_mem _ hg)
      have hnodeToList :
          (BTreeNode.internal (f.leftEntries ++ sep :: f.rightEntries)
            (f.leftChildren ++ left :: right :: f.rightChildren)).toList =
          f.leftToList ++ left.toList ++ sep :: right.toList ++ f.rightToList := by
        simp only [BTreeNode.toList_internal, BTreeZipFrame.leftToList, BTreeZipFrame.rightToList,
          List.map_append, List.map_cons]
        have h1 : (f.leftChildren.map BTreeNode.toList ++ [left.toList]).length =
            f.leftEntries.length + 1 := by simp [hf.1]
        have hreassoc :
            f.leftChildren.map BTreeNode.toList ++ left.toList :: right.toList ::
              f.rightChildren.map BTreeNode.toList =
            (f.leftChildren.map BTreeNode.toList ++ [left.toList]) ++
              (right.toList :: f.rightChildren.map BTreeNode.toList) := by
          simp [List.append_assoc]
        rw [hreassoc, interleaveEntries_merge f.leftEntries f.rightEntries sep _ _ h1]
        have hleftSplit := interleaveEntries_split_hole f.leftEntries []
          (f.leftChildren.map BTreeNode.toList) left.toList [] (by simp [hf.1])
        simp only [List.append_nil, interleaveEntries] at hleftSplit
        have hrightSplit := interleaveEntries_split_hole [] f.rightEntries [] right.toList
          (f.rightChildren.map BTreeNode.toList) rfl
        simp only [List.nil_append, interleaveEntries] at hrightSplit
        rw [hleftSplit, hrightSplit]
        simp [List.append_assoc]
      simp only [ascendInsert, BTreeZipper.leftToList, BTreeZipper.rightToList]
      split
      · rw [BTreeZipper.toList_plug rest _ (fun g hg => (hrest g hg).1), hnodeToList]
        simp [List.append_assoc]
      · cases hsp : splitNodeAt BTREE_MIN_LEN
            (BTreeNode.internal (f.leftEntries ++ sep :: f.rightEntries)
              (f.leftChildren ++ left :: right :: f.rightChildren)) with
        | none =>
            rw [BTreeZipper.toList_plug rest _ (fun g hg => (hrest g hg).1), hnodeToList]
            simp [List.append_assoc]
        | some tri =>
            rcases tri with ⟨pLeft, pSep, pRight⟩
            rw [ascendInsert_toList rest pLeft pSep pRight hrest]
            have hcsLen : (f.leftChildren ++ left :: right :: f.rightChildren).length =
                (f.leftEntries ++ sep :: f.rightEntries).length + 1 := by
              simp [hf.1, hf.2]; omega
            have hspList := splitNodeAt_toList hsp hcsLen
            rw [hnodeToList] at hspList
            have hreassoc :
                BTreeZipper.leftToList rest ++ pLeft.toList ++ pSep :: pRight.toList ++
                  BTreeZipper.rightToList rest =
                BTreeZipper.leftToList rest ++ (pLeft.toList ++ pSep :: pRight.toList) ++
                  BTreeZipper.rightToList rest := by
              simp [List.append_assoc]
            rw [hreassoc, hspList]
            simp [List.append_assoc]

/-- Merge two sibling nodes `left` and `right` (of matching height) around parent separator `sep`
    when `left.entries.length + 1 + right.entries.length ≤ BTREE_CAPACITY`. -/
@[expose] def mergeNodes {K V : Type} :
    BTreeNode K V → (K × V) → BTreeNode K V → Option (BTreeNode K V)
  | .leaf es1, sep, .leaf es2 =>
      some (.leaf (es1 ++ sep :: es2))
  | .internal es1 cs1, sep, .internal es2 cs2 =>
      some (.internal (es1 ++ sep :: es2) (cs1 ++ cs2))
  | _, _, _ => none

theorem mergeNodes_toList {K V : Type} {left right merged : BTreeNode K V} {sep : K × V}
    (hm : mergeNodes left sep right = some merged)
    (hcs1 : match left with | .leaf _ => True | .internal es1 cs1 => cs1.length = es1.length + 1) :
    merged.toList = left.toList ++ sep :: right.toList := by
  cases left with
  | leaf es1 =>
      cases right with
      | leaf es2 =>
          simp only [mergeNodes, Option.some.injEq] at hm
          subst hm; rfl
      | internal _ _ => simp [mergeNodes] at hm
  | internal es1 cs1 =>
      cases right with
      | leaf _ => simp [mergeNodes] at hm
      | internal es2 cs2 =>
          simp only [mergeNodes, Option.some.injEq] at hm
          subst hm
          simp only [BTreeNode.toList_internal, List.map_append]
          exact interleaveEntries_merge es1 es2 sep (cs1.map BTreeNode.toList)
            (cs2.map BTreeNode.toList) (by simp [hcs1])

theorem mergeNodes_heightWf {K V : Type} {h : Nat} {left right merged : BTreeNode K V} {sep : K × V}
    (hm : mergeNodes left sep right = some merged)
    (hl : BTreeHeightWf h left) (hr : BTreeHeightWf h right) :
    BTreeHeightWf h merged := by
  cases left with
  | leaf es1 =>
      cases right with
      | leaf es2 =>
          cases h with
          | zero => simp only [mergeNodes, Option.some.injEq] at hm; subst hm; trivial
          | succ _ => cases hl
      | internal _ _ => simp [mergeNodes] at hm
  | internal es1 cs1 =>
      cases right with
      | leaf _ => simp [mergeNodes] at hm
      | internal es2 cs2 =>
          cases h with
          | zero => cases hl
          | succ h' =>
              simp only [mergeNodes, Option.some.injEq] at hm
              subst hm
              rw [btreeHeightWf_internal_iff] at hl hr ⊢
              intro c hc
              rcases List.mem_append.mp hc with h1 | h2
              · exact hl c h1
              · exact hr c h2

/-- Bulk-steal `k` (`1 ≤ k ≤ right.entries.length`) entries from `right` into `left` through
    parent separator `sep`, returning `(newLeft, newSep, newRight)` (matching Rust's
    `BalancingContext::bulk_steal_right`). -/
@[expose] def stealFromRight {K V : Type} (k : Nat) :
    BTreeNode K V → (K × V) → BTreeNode K V → Option (BTreeNode K V × (K × V) × BTreeNode K V)
  | .leaf es1, sep, .leaf es2 =>
      if k = 0 then none
      else match es2[k - 1]? with
      | none => none
      | some newSep =>
          some (.leaf (es1 ++ sep :: es2.take (k - 1)), newSep, .leaf (es2.drop k))
  | .internal es1 cs1, sep, .internal es2 cs2 =>
      if k = 0 then none
      else match es2[k - 1]? with
      | none => none
      | some newSep =>
          some (.internal (es1 ++ sep :: es2.take (k - 1)) (cs1 ++ cs2.take k),
                newSep,
                .internal (es2.drop k) (cs2.drop k))
  | _, _, _ => none

/-- Bulk-steal `k` (`1 ≤ k ≤ left.entries.length`) entries from `left` into `right` through
    parent separator `sep`, returning `(newLeft, newSep, newRight)` (matching Rust's
    `BalancingContext::bulk_steal_left`). -/
@[expose] def stealFromLeft {K V : Type} (k : Nat) :
    BTreeNode K V → (K × V) → BTreeNode K V → Option (BTreeNode K V × (K × V) × BTreeNode K V)
  | .leaf es1, sep, .leaf es2 =>
      if k = 0 ∨ es1.length < k then none
      else
        let splitIdx := es1.length - k
        match es1[splitIdx]? with
        | none => none
        | some newSep =>
            some (.leaf (es1.take splitIdx), newSep,
                  .leaf (es1.drop (splitIdx + 1) ++ sep :: es2))
  | .internal es1 cs1, sep, .internal es2 cs2 =>
      if k = 0 ∨ es1.length < k then none
      else
        let splitIdx := es1.length - k
        match es1[splitIdx]? with
        | none => none
        | some newSep =>
            some (.internal (es1.take splitIdx) (cs1.take (splitIdx + 1)),
                  newSep,
                  .internal (es1.drop (splitIdx + 1) ++ sep :: es2)
                            (cs1.drop (splitIdx + 1) ++ cs2))
  | _, _, _ => none

theorem stealFromRight_toList {K V : Type} {k : Nat}
    {left right left' right' : BTreeNode K V} {sep sep' : K × V}
    (hs : stealFromRight k left sep right = some (left', sep', right'))
    (hcs1 : match left with | .leaf _ => True | .internal es1 cs1 => cs1.length = es1.length + 1)
    (hcs2 : match right with | .leaf _ => True | .internal es2 cs2 => cs2.length = es2.length + 1) :
    left'.toList ++ sep' :: right'.toList = left.toList ++ sep :: right.toList := by
  cases left with
  | leaf es1 =>
      cases right with
      | leaf es2 =>
          simp only [stealFromRight] at hs
          split at hs
          · cases hs
          · rename_i hne0
            cases hget : es2[k - 1]? with
            | none => rw [hget] at hs; cases hs
            | some ns =>
                rw [hget] at hs
                simp only [Option.some.injEq, Prod.mk.injEq] at hs
                rcases hs with ⟨rfl, rfl, rfl⟩
                have hlt := lt_of_getElem?_some hget
                have hns : es2[k - 1]'hlt = ns := by
                  rw [List.getElem?_eq_getElem hlt] at hget; simpa using hget
                have hsplit2 : es2.take (k - 1) ++ ns :: es2.drop k = es2 := by
                  have h1 := List.take_append_drop (k - 1) es2
                  rw [List.drop_eq_getElem_cons hlt, hns] at h1
                  have hk : k - 1 + 1 = k := by omega
                  rw [hk] at h1
                  exact h1
                simp only [BTreeNode.toList_leaf, List.append_assoc, List.cons_append]
                rw [hsplit2]
      | internal _ _ => simp [stealFromRight] at hs
  | internal es1 cs1 =>
      cases right with
      | leaf _ => simp [stealFromRight] at hs
      | internal es2 cs2 =>
          simp only [stealFromRight] at hs
          split at hs
          · cases hs
          · rename_i hne0
            cases hget : es2[k - 1]? with
            | none => rw [hget] at hs; cases hs
            | some ns =>
                rw [hget] at hs
                simp only [Option.some.injEq, Prod.mk.injEq] at hs
                rcases hs with ⟨rfl, rfl, rfl⟩
                have hlt := lt_of_getElem?_some hget
                have hns : es2[k - 1]'hlt = ns := by
                  rw [List.getElem?_eq_getElem hlt] at hget; simpa using hget
                have hsplitEs2 : es2 = es2.take (k - 1) ++ ns :: es2.drop k := by
                  have h1 := List.take_append_drop (k - 1) es2
                  rw [List.drop_eq_getElem_cons hlt, hns] at h1
                  have hk : k - 1 + 1 = k := by omega
                  rw [hk] at h1
                  exact h1.symm
                have hsplitCs2 : cs2 = cs2.take k ++ cs2.drop k := (List.take_append_drop k cs2).symm
                simp only [BTreeNode.toList_internal, List.map_append]
                rw [interleaveEntries_merge es1 (es2.take (k - 1)) sep
                  (cs1.map BTreeNode.toList) ((cs2.take k).map BTreeNode.toList) (by simp [hcs1])]
                have hlen2 : ((cs2.take k).map BTreeNode.toList).length = (es2.take (k - 1)).length + 1 := by
                  simp [List.length_take]; omega
                have hrhs : interleaveEntries es2 (cs2.map BTreeNode.toList) =
                    interleaveEntries (es2.take (k - 1)) ((cs2.take k).map BTreeNode.toList) ++
                      ns :: interleaveEntries (es2.drop k) ((cs2.drop k).map BTreeNode.toList) := by
                  calc interleaveEntries es2 (cs2.map BTreeNode.toList)
                      = interleaveEntries (es2.take (k - 1) ++ ns :: es2.drop k)
                          ((cs2.take k ++ cs2.drop k).map BTreeNode.toList) := by
                            rw [← hsplitEs2, ← hsplitCs2]
                    _ = _ := by
                        rw [List.map_append]
                        exact interleaveEntries_merge (es2.take (k - 1)) (es2.drop k) ns
                          ((cs2.take k).map BTreeNode.toList) ((cs2.drop k).map BTreeNode.toList) hlen2
                rw [hrhs]
                simp [List.append_assoc]

theorem stealFromLeft_toList {K V : Type} {k : Nat}
    {left right left' right' : BTreeNode K V} {sep sep' : K × V}
    (hs : stealFromLeft k left sep right = some (left', sep', right'))
    (hcs1 : match left with | .leaf _ => True | .internal es1 cs1 => cs1.length = es1.length + 1) :
    left'.toList ++ sep' :: right'.toList = left.toList ++ sep :: right.toList := by
  cases left with
  | leaf es1 =>
      cases right with
      | leaf es2 =>
          simp only [stealFromLeft] at hs
          split at hs
          · cases hs
          · rename_i hok
            cases hget : es1[es1.length - k]? with
            | none => rw [hget] at hs; cases hs
            | some ns =>
                rw [hget] at hs
                simp only [Option.some.injEq, Prod.mk.injEq] at hs
                rcases hs with ⟨rfl, rfl, rfl⟩
                have hlt := lt_of_getElem?_some hget
                have hns : es1[es1.length - k]'hlt = ns := by
                  rw [List.getElem?_eq_getElem hlt] at hget; simpa using hget
                have hsplit1 : es1.take (es1.length - k) ++ ns :: es1.drop (es1.length - k + 1) = es1 := by
                  have h1 := List.take_append_drop (es1.length - k) es1
                  rw [List.drop_eq_getElem_cons hlt, hns] at h1
                  exact h1
                simp only [BTreeNode.toList_leaf]
                calc es1.take (es1.length - k) ++ ns :: (es1.drop (es1.length - k + 1) ++ sep :: es2)
                    = (es1.take (es1.length - k) ++ ns :: es1.drop (es1.length - k + 1)) ++ sep :: es2 := by
                        simp [List.append_assoc]
                  _ = es1 ++ sep :: es2 := by rw [hsplit1]
      | internal _ _ => simp [stealFromLeft] at hs
  | internal es1 cs1 =>
      cases right with
      | leaf _ => simp [stealFromLeft] at hs
      | internal es2 cs2 =>
          simp only [stealFromLeft] at hs
          split at hs
          · cases hs
          · rename_i hok
            cases hget : es1[es1.length - k]? with
            | none => rw [hget] at hs; cases hs
            | some ns =>
                rw [hget] at hs
                simp only [Option.some.injEq, Prod.mk.injEq] at hs
                rcases hs with ⟨rfl, rfl, rfl⟩
                have hlt := lt_of_getElem?_some hget
                have hns : es1[es1.length - k]'hlt = ns := by
                  rw [List.getElem?_eq_getElem hlt] at hget; simpa using hget
                have hsplitEs1 : es1 =
                    es1.take (es1.length - k) ++ ns :: es1.drop (es1.length - k + 1) := by
                  have h1 := List.take_append_drop (es1.length - k) es1
                  rw [List.drop_eq_getElem_cons hlt, hns] at h1
                  exact h1.symm
                have hsplitCs1 : cs1 =
                    cs1.take (es1.length - k + 1) ++ cs1.drop (es1.length - k + 1) :=
                  (List.take_append_drop (es1.length - k + 1) cs1).symm
                simp only [BTreeNode.toList_internal, List.map_append]
                have hlenLeft : ((cs1.take (es1.length - k + 1)).map BTreeNode.toList).length =
                    (es1.take (es1.length - k)).length + 1 := by
                  simp [List.length_take]; omega
                have hlenMid : ((cs1.drop (es1.length - k + 1)).map BTreeNode.toList).length =
                    (es1.drop (es1.length - k + 1)).length + 1 := by
                  simp [List.length_drop]; omega
                rw [interleaveEntries_merge (es1.drop (es1.length - k + 1)) es2 sep
                  ((cs1.drop (es1.length - k + 1)).map BTreeNode.toList)
                  (cs2.map BTreeNode.toList) hlenMid]
                have hrhs : interleaveEntries es1 (cs1.map BTreeNode.toList) =
                    interleaveEntries (es1.take (es1.length - k))
                      ((cs1.take (es1.length - k + 1)).map BTreeNode.toList) ++
                    ns :: interleaveEntries (es1.drop (es1.length - k + 1))
                      ((cs1.drop (es1.length - k + 1)).map BTreeNode.toList) := by
                  calc interleaveEntries es1 (cs1.map BTreeNode.toList)
                      = interleaveEntries
                          (es1.take (es1.length - k) ++ ns :: es1.drop (es1.length - k + 1))
                          ((cs1.take (es1.length - k + 1) ++ cs1.drop (es1.length - k + 1)).map BTreeNode.toList) := by
                            rw [← hsplitEs1, ← hsplitCs1]
                    _ = _ := by
                        rw [List.map_append]
                        exact interleaveEntries_merge (es1.take (es1.length - k))
                          (es1.drop (es1.length - k + 1)) ns
                          ((cs1.take (es1.length - k + 1)).map BTreeNode.toList)
                          ((cs1.drop (es1.length - k + 1)).map BTreeNode.toList) hlenLeft
                rw [hrhs]
                simp [List.append_assoc]

/-- Collapse a height-`(h + 1)` internal root whose entry list became empty (`pop_internal_level`). -/
@[expose] def collapseRoot {K V : Type} : BTreeRoot K V → BTreeRoot K V
  | .root (h + 1) (.internal [] [only]) => .root h only
  | r => r

theorem collapseRoot_toList {K V : Type} (r : BTreeRoot K V) :
    (collapseRoot r).toList = r.toList := by
  cases r with
  | empty => rfl
  | root h t =>
      cases h with
      | zero => rfl
      | succ h' =>
          cases t with
          | leaf _ => rfl
          | internal es cs =>
              cases es with
              | cons _ _ => rfl
              | nil =>
                  cases cs with
                  | nil => rfl
                  | cons only rest =>
                      cases rest with
                      | cons _ _ => rfl
                      | nil => simp [collapseRoot, BTreeRoot.toList, interleaveEntries]

theorem collapseRoot_inv {K V : Type} (ord : StrictOrder K) {h : Nat} {only : BTreeNode K V}
    (hchild : BTreeInv ord false h only) :
    BTreeRootInv ord (collapseRoot (.root (h + 1) (.internal [] [only]))) := by
  simp only [collapseRoot, BTreeRootInv, BTreeInv]
  exact ⟨btreeLenWf_of_nonRoot_to_root hchild.1, hchild.2.1, hchild.2.2⟩

end VerifiedLibraries.RustStd.Pure.BTree

end
