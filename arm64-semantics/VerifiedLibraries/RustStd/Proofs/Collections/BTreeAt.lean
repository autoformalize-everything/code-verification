/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Proofs.Focus
public import VerifiedLibraries.RustStd.Proofs.Containers.ElemRep
public import VerifiedLibraries.RustStd.Proofs.Pure.BTreePure
public import VerifiedLibraries.RustStd.Proofs.Pure.IterPure
public import VerifiedLibraries.RustStd.Proofs.Iter.LoopRules

/-!
# Higher-Order `elemRep`-Parametric B-Tree Spatial Container (`VerifiedLibraries.RustStd.Proofs.Collections.BTreeAt`)

Lifts `Pure.BTreePure` into a reusable separation-logic container framework for Rust's
`alloc::collections::btree::{BTreeMap, BTreeSet, IntoIter}` parameterized over arbitrary
`keyRep : BitVec 64 → K → SepProp`, `valRep : BitVec 64 → V → SepProp`, allocator block
ownership `block : BitVec 64 → Nat → SepProp`, and offset-parametric `BTreeNodeLayout`
(supporting `rustc`'s `#[repr(Rust)]` field reordering of `LeafNode<K, V>` and `#[repr(C)]`
`InternalNode<K, V>`):
1. `BTreeNodeLayout` with `PadOwn`, `Valid`, and pointer helpers.
2. Spatial node & tree predicates: `BTreeNodeHdrAt`, `BTreeNodeDataAt`, `RustBTreeLeafAt`,
   `RustBTreeInternalAt`, `RustBTreeNodeAt`, `RustBTreeAt`, `RustBTreeSetAt`, and
   `RustBTreeIntoIterInitAt` (72-byte `IntoIter<K, V>` unstepped header).
3. Upward zipper ownership: `BTreeZipPtrFrame`, `RustBTreeZipFrameAt`, `RustBTreeZipperAt`,
   with `rustBTreeZipFrameAt_plug`, `rustBTreeZipperAt_plug`, and `rustBTreeInternalAt_unplug_child`.
4. Ramified-frame mutable value lookup (`ContainerFocus`): `btreeNodeDataAt_val_lookup_acc`,
   `rustBTreeNodeAt_val_lookup_acc`, and `rustBTreeAt_val_lookup_acc` (`BTreeMap::get_mut`).
5. Reusable drop and in-order walk combinators (`reaches_btree_drop_of_contract`,
   `reaches_btree_inorder_try_fold`, `reaches_btree_inorder_walk`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.Collections

open Arm64 Arm64.Process AtomSep VerifiedLibraries.RustStd VerifiedLibraries.RustStd.Pure
  VerifiedLibraries.RustStd.Pure.BTree

/-! ## 1. Offset-Parametric Rust `LeafNode<K, V>` / `InternalNode<K, V>` Layout -/

/-- Exact byte layout descriptor for Rust's `#[repr(Rust)] LeafNode<K, V>` and
    `#[repr(C)] InternalNode<K, V> { data: LeafNode<K, V>, edges: [MaybeUninit<BoxedNode>; 12] }`.
    Because `LeafNode` is `#[repr(Rust)]`, `rustc` may reorder `parent`, `keys`, `vals`,
    `parent_idx`, and `len` depending on `(size_of::<K>(), align_of::<K>(), size_of::<V>(),
    align_of::<V>())`. Explicit `padSegs` lists all `(offset, length)` padding gaps inside
    `[0, leafBytes)`. -/
structure BTreeNodeLayout where
  parentOff     : Nat
  parentIdxOff  : Nat
  lenOff        : Nat
  keysOff       : Nat
  keySize       : Nat
  valsOff       : Nat
  valSize       : Nat
  edgesOff      : Nat
  leafBytes     : Nat
  internalBytes : Nat
  nodeAlign     : Nat
  padSegs       : List (Nat × Nat) := []
  deriving Repr, DecidableEq

namespace BTreeNodeLayout

@[expose] def parentPtr (L : BTreeNodeLayout) (nodePtr : BitVec 64) : BitVec 64 :=
  nodePtr + BitVec.ofNat 64 L.parentOff

@[expose] def parentIdxPtr (L : BTreeNodeLayout) (nodePtr : BitVec 64) : BitVec 64 :=
  nodePtr + BitVec.ofNat 64 L.parentIdxOff

@[expose] def lenPtr (L : BTreeNodeLayout) (nodePtr : BitVec 64) : BitVec 64 :=
  nodePtr + BitVec.ofNat 64 L.lenOff

@[expose] def keyPtr (L : BTreeNodeLayout) (nodePtr : BitVec 64) (i : Nat) : BitVec 64 :=
  nodePtr + BitVec.ofNat 64 (L.keysOff + L.keySize * i)

@[expose] def valPtr (L : BTreeNodeLayout) (nodePtr : BitVec 64) (i : Nat) : BitVec 64 :=
  nodePtr + BitVec.ofNat 64 (L.valsOff + L.valSize * i)

@[expose] def edgePtr (L : BTreeNodeLayout) (nodePtr : BitVec 64) (i : Nat) : BitVec 64 :=
  nodePtr + BitVec.ofNat 64 (L.edgesOff + 8 * i)

/-- Ownership of a list of `(offset, length)` padding segments inside a node. -/
@[expose] def padSegsOwn (nodePtr : BitVec 64) : List (Nat × Nat) → SepProp
  | [] => emp
  | (off, len) :: rest =>
      ptsToUninit (nodePtr + BitVec.ofNat 64 off) len ∗ padSegsOwn nodePtr rest

/-- Ownership of all padding bytes within a `LeafNode<K, V>`. -/
@[expose] def leafPadOwn (L : BTreeNodeLayout) (nodePtr : BitVec 64) : SepProp :=
  padSegsOwn nodePtr L.padSegs

/-- Ownership of any alignment padding between `LeafNode<K, V>` and `InternalNode.edges`. -/
@[expose] def internalPadOwn (L : BTreeNodeLayout) (nodePtr : BitVec 64) : SepProp :=
  ptsToUninit (nodePtr + BitVec.ofNat 64 L.leafBytes) (L.edgesOff - L.leafBytes)

/-- Witness that `padSegsOwn` is inhabited by `emp` for an empty padding list. -/
theorem padSegsOwn_init (nodePtr : BitVec 64) :
    emp ⊢ padSegsOwn nodePtr [] :=
  Entails.rfl

/-- Witness that `leafPadOwn` is inhabited by `emp` when `padSegs = []`. -/
theorem leafPadOwn_init (L : BTreeNodeLayout) (nodePtr : BitVec 64) (h : L.padSegs = []) :
    emp ⊢ L.leafPadOwn nodePtr := by
  simp only [leafPadOwn, h, padSegsOwn]; exact Entails.rfl

/-- Witness that `internalPadOwn` is inhabited by `emp` when `edgesOff = leafBytes`. -/
theorem internalPadOwn_init (L : BTreeNodeLayout) (nodePtr : BitVec 64)
    (h : L.edgesOff = L.leafBytes) :
    emp ⊢ L.internalPadOwn nodePtr := by
  simp only [internalPadOwn, h, Nat.sub_self, ptsToUninit_zero]; exact Entails.rfl

/-- Basic structural validity of a `BTreeNodeLayout`. -/
@[expose] def Valid (L : BTreeNodeLayout) : Prop :=
  0 < L.nodeAlign ∧ 8 ∣ L.nodeAlign ∧
  L.parentOff + 8 ≤ L.leafBytes ∧
  L.parentIdxOff + 2 ≤ L.leafBytes ∧
  L.lenOff + 2 ≤ L.leafBytes ∧
  L.keysOff + BTREE_CAPACITY * L.keySize ≤ L.leafBytes ∧
  L.valsOff + BTREE_CAPACITY * L.valSize ≤ L.leafBytes ∧
  L.leafBytes ≤ L.edgesOff ∧
  L.edgesOff + BTREE_MAX_EDGES * 8 ≤ L.internalBytes

/-- All non-empty byte ranges `(offset, length)` belonging to a `LeafNode<K, V>`. -/
@[expose] def leafRanges (L : BTreeNodeLayout) : List (Nat × Nat) :=
  let fields : List (Nat × Nat) :=
    [(L.parentOff, 8), (L.parentIdxOff, 2), (L.lenOff, 2),
     (L.keysOff, BTREE_CAPACITY * L.keySize),
     (L.valsOff, BTREE_CAPACITY * L.valSize)]
  (fields ++ L.padSegs).filter (fun seg => 0 < seg.2)

@[expose] def insertRange (seg : Nat × Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [seg]
  | h :: t => if seg.1 ≤ h.1 then seg :: h :: t else h :: insertRange seg t

@[expose] def sortRanges : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | h :: t => insertRange h (sortRanges t)

@[expose] def rangesPartitionFrom (cur total : Nat) : List (Nat × Nat) → Bool
  | [] => cur == total
  | (off, len) :: rest => (off == cur) && rangesPartitionFrom (cur + len) total rest

/-- Decidable check that the leaf fields plus `padSegs` exactly partition `[0, leafBytes)`. -/
@[expose] def leafPartitionOk (L : BTreeNodeLayout) : Bool :=
  rangesPartitionFrom 0 L.leafBytes (sortRanges L.leafRanges)

end BTreeNodeLayout

/-! ## 2. Spatial Predicates: Leaf, Internal, Node, Root, and `IntoIter` -/

/-- Header and padding ownership for a B-tree node (`parent`, `parent_idx`, `len`, padding).
    For root nodes `parentIdx? = none` (uninitialized `MaybeUninit<u16>`), while for non-root
    nodes `parentIdx? = some idx` holds the child's edge index in its parent. -/
@[expose] def BTreeNodeHdrAt (L : BTreeNodeLayout) (nodePtr parentPtr : BitVec 64)
    (parentIdx? : Option Nat) (len : Nat) : SepProp :=
  ptsToU64 (L.parentPtr nodePtr) .full parentPtr ∗
  (match parentIdx? with
   | none => ptsToUninit (L.parentIdxPtr nodePtr) 2
   | some idx => ptsToU16 (L.parentIdxPtr nodePtr) .full (BitVec.ofNat 16 idx)) ∗
  ptsToU16 (L.lenPtr nodePtr) .full (BitVec.ofNat 16 len) ∗
  L.leafPadOwn nodePtr

/-- Ownership of the `LeafNode<K, V>` payload (header, live keys/values, and uninitialized
    trailing key/value slots up to `BTREE_CAPACITY = 11`). -/
@[expose] def BTreeNodeDataAt {K V : Type} (L : BTreeNodeLayout)
    (keyRep : BitVec 64 → K → SepProp) (valRep : BitVec 64 → V → SepProp)
    (nodePtr parentPtr : BitVec 64) (parentIdx? : Option Nat) (entries : List (K × V)) : SepProp :=
  ⌜nodePtr ≠ 0#64 ∧ nodePtr.toNat % L.nodeAlign = 0 ∧
    nodePtr.toNat + L.leafBytes ≤ 2 ^ 64 ∧ entries.length ≤ BTREE_CAPACITY⌝ ∗
  BTreeNodeHdrAt L nodePtr parentPtr parentIdx? entries.length ∗
  RustElemsAt L.keySize keyRep (nodePtr + BitVec.ofNat 64 L.keysOff) (entries.map Prod.fst) ∗
  ptsToUninit (nodePtr + BitVec.ofNat 64 (L.keysOff + L.keySize * entries.length))
    (L.keySize * (BTREE_CAPACITY - entries.length)) ∗
  RustElemsAt L.valSize valRep (nodePtr + BitVec.ofNat 64 L.valsOff) (entries.map Prod.snd) ∗
  ptsToUninit (nodePtr + BitVec.ofNat 64 (L.valsOff + L.valSize * entries.length))
    (L.valSize * (BTREE_CAPACITY - entries.length))

/-- Full ownership of a heap-allocated `LeafNode<K, V>` (allocator block + leaf data). -/
@[expose] def RustBTreeLeafAt {K V : Type} (block : BitVec 64 → Nat → SepProp)
    (L : BTreeNodeLayout) (keyRep : BitVec 64 → K → SepProp) (valRep : BitVec 64 → V → SepProp)
    (nodePtr parentPtr : BitVec 64) (parentIdx? : Option Nat) (entries : List (K × V)) : SepProp :=
  block nodePtr L.leafBytes ∗
  BTreeNodeDataAt L keyRep valRep nodePtr parentPtr parentIdx? entries

mutual
  /-- Recursive ownership of a B-tree node (leaf or internal) and its entire subtree. -/
  def RustBTreeNodeAt {K V : Type} (block : BitVec 64 → Nat → SepProp) (L : BTreeNodeLayout)
      (keyRep : BitVec 64 → K → SepProp) (valRep : BitVec 64 → V → SepProp)
      (nodePtr parentPtr : BitVec 64) (parentIdx? : Option Nat) : BTreeNode K V → SepProp
    | .leaf entries =>
        RustBTreeLeafAt block L keyRep valRep nodePtr parentPtr parentIdx? entries
    | .internal entries children =>
        ∃ₛ childPtrs : List (BitVec 64),
          ⌜childPtrs.length = children.length ∧ children.length = entries.length + 1 ∧
            nodePtr.toNat + L.internalBytes ≤ 2 ^ 64⌝ ∗
          block nodePtr L.internalBytes ∗
          BTreeNodeDataAt L keyRep valRep nodePtr parentPtr parentIdx? entries ∗
          L.internalPadOwn nodePtr ∗
          RustElemsAt 8 (fun p c => ptsToU64 p .full c) (nodePtr + BitVec.ofNat 64 L.edgesOff) childPtrs ∗
          ptsToUninit (nodePtr + BitVec.ofNat 64 (L.edgesOff + 8 * childPtrs.length))
            (8 * (BTREE_MAX_EDGES - childPtrs.length)) ∗
          RustBTreeChildrenAt block L keyRep valRep nodePtr 0 childPtrs children

  /-- Ownership of a contiguous slice of child subtrees starting at edge index `startIdx`. -/
  def RustBTreeChildrenAt {K V : Type} (block : BitVec 64 → Nat → SepProp) (L : BTreeNodeLayout)
      (keyRep : BitVec 64 → K → SepProp) (valRep : BitVec 64 → V → SepProp)
      (parentPtr : BitVec 64) (startIdx : Nat) :
      List (BitVec 64) → List (BTreeNode K V) → SepProp
    | [], [] => emp
    | cp :: cps, c :: cs =>
        RustBTreeNodeAt block L keyRep valRep cp parentPtr (some startIdx) c ∗
        RustBTreeChildrenAt block L keyRep valRep parentPtr (startIdx + 1) cps cs
    | _, _ => ⌜False⌝
end

/-- Explicit internal-node ownership parameterized by the concrete `childPtrs` edge array. -/
@[expose] def RustBTreeInternalAt {K V : Type} (block : BitVec 64 → Nat → SepProp)
    (L : BTreeNodeLayout) (keyRep : BitVec 64 → K → SepProp) (valRep : BitVec 64 → V → SepProp)
    (nodePtr parentPtr : BitVec 64) (parentIdx? : Option Nat)
    (entries : List (K × V)) (childPtrs : List (BitVec 64)) (children : List (BTreeNode K V)) :
    SepProp :=
  ⌜childPtrs.length = children.length ∧ children.length = entries.length + 1 ∧
    nodePtr.toNat + L.internalBytes ≤ 2 ^ 64⌝ ∗
  block nodePtr L.internalBytes ∗
  BTreeNodeDataAt L keyRep valRep nodePtr parentPtr parentIdx? entries ∗
  L.internalPadOwn nodePtr ∗
  RustElemsAt 8 (fun p c => ptsToU64 p .full c) (nodePtr + BitVec.ofNat 64 L.edgesOff) childPtrs ∗
  ptsToUninit (nodePtr + BitVec.ofNat 64 (L.edgesOff + 8 * childPtrs.length))
    (8 * (BTREE_MAX_EDGES - childPtrs.length)) ∗
  RustBTreeChildrenAt block L keyRep valRep nodePtr 0 childPtrs children

theorem rustBTreeNodeAt_leaf_eq {K V : Type} (block : BitVec 64 → Nat → SepProp)
    (L : BTreeNodeLayout) (keyRep : BitVec 64 → K → SepProp) (valRep : BitVec 64 → V → SepProp)
    (nodePtr parentPtr : BitVec 64) (parentIdx? : Option Nat) (entries : List (K × V)) :
    RustBTreeNodeAt block L keyRep valRep nodePtr parentPtr parentIdx? (.leaf entries) =
      RustBTreeLeafAt block L keyRep valRep nodePtr parentPtr parentIdx? entries := by
  simp [RustBTreeNodeAt]

/-- Every owned B-tree node pointer is non-null (`nodePtr ≠ 0#64`). -/
theorem rustBTreeNodeAt_ptr_ne_zero {K V : Type} (block : BitVec 64 → Nat → SepProp)
    (L : BTreeNodeLayout) (keyRep : BitVec 64 → K → SepProp) (valRep : BitVec 64 → V → SepProp)
    (nodePtr parentPtr : BitVec 64) (parentIdx? : Option Nat) (t : BTreeNode K V) :
    RustBTreeNodeAt block L keyRep valRep nodePtr parentPtr parentIdx? t ⊢
      ⌜nodePtr ≠ 0#64⌝ ∗ RustBTreeNodeAt block L keyRep valRep nodePtr parentPtr parentIdx? t := by
  cases t with
  | leaf entries =>
      rw [rustBTreeNodeAt_leaf_eq]
      unfold RustBTreeLeafAt BTreeNodeDataAt
      refine Entails.trans (by sep_perm : _ ⊢
        (⌜nodePtr ≠ 0#64 ∧ nodePtr.toNat % L.nodeAlign = 0 ∧
          nodePtr.toNat + L.leafBytes ≤ 2 ^ 64 ∧ entries.length ≤ BTREE_CAPACITY⌝ ∗ _)) ?_
      refine pure_sepConj_elim_left fun h => ?_
      exact Entails.trans (pure_sepConj_intro_left h Entails.rfl)
        (Entails.trans (pure_sepConj_intro_left h.1 Entails.rfl) (by sep_perm))
  | internal entries children =>
      simp only [RustBTreeNodeAt]
      refine sepExists_elim fun childPtrs => ?_
      unfold BTreeNodeDataAt
      refine Entails.trans (by sep_perm : _ ⊢
        (⌜nodePtr ≠ 0#64 ∧ nodePtr.toNat % L.nodeAlign = 0 ∧
          nodePtr.toNat + L.leafBytes ≤ 2 ^ 64 ∧ entries.length ≤ BTREE_CAPACITY⌝ ∗ _)) ?_
      refine pure_sepConj_elim_left fun h => ?_
      refine pure_sepConj_intro_left h.1 ?_
      refine Entails.trans ?_ (sepExists_intro _ childPtrs)
      exact Entails.trans (pure_sepConj_intro_left h Entails.rfl) (by sep_perm)

theorem rustBTreeNodeAt_internal_eq {K V : Type} (block : BitVec 64 → Nat → SepProp)
    (L : BTreeNodeLayout) (keyRep : BitVec 64 → K → SepProp) (valRep : BitVec 64 → V → SepProp)
    (nodePtr parentPtr : BitVec 64) (parentIdx? : Option Nat)
    (entries : List (K × V)) (children : List (BTreeNode K V)) :
    RustBTreeNodeAt block L keyRep valRep nodePtr parentPtr parentIdx? (.internal entries children) =
      ∃ₛ childPtrs : List (BitVec 64),
        RustBTreeInternalAt block L keyRep valRep nodePtr parentPtr parentIdx? entries childPtrs children := by
  simp [RustBTreeNodeAt, RustBTreeInternalAt]

theorem rustBTreeChildrenAt_nil {K V : Type} (block : BitVec 64 → Nat → SepProp)
    (L : BTreeNodeLayout) (keyRep : BitVec 64 → K → SepProp) (valRep : BitVec 64 → V → SepProp)
    (parentPtr : BitVec 64) (startIdx : Nat) :
    RustBTreeChildrenAt block L keyRep valRep parentPtr startIdx [] [] = emp := by
  simp [RustBTreeChildrenAt]

theorem rustBTreeChildrenAt_cons {K V : Type} (block : BitVec 64 → Nat → SepProp)
    (L : BTreeNodeLayout) (keyRep : BitVec 64 → K → SepProp) (valRep : BitVec 64 → V → SepProp)
    (parentPtr : BitVec 64) (startIdx : Nat)
    (cp : BitVec 64) (cps : List (BitVec 64)) (c : BTreeNode K V) (cs : List (BTreeNode K V)) :
    RustBTreeChildrenAt block L keyRep valRep parentPtr startIdx (cp :: cps) (c :: cs) =
      (RustBTreeNodeAt block L keyRep valRep cp parentPtr (some startIdx) c ∗
       RustBTreeChildrenAt block L keyRep valRep parentPtr (startIdx + 1) cps cs) := by
  simp [RustBTreeChildrenAt]

theorem rustBTreeChildrenAt_append {K V : Type} (block : BitVec 64 → Nat → SepProp)
    (L : BTreeNodeLayout) (keyRep : BitVec 64 → K → SepProp) (valRep : BitVec 64 → V → SepProp)
    (parentPtr : BitVec 64) :
    ∀ (startIdx : Nat) (ps1 ps2 : List (BitVec 64)) (cs1 cs2 : List (BTreeNode K V)),
      ps1.length = cs1.length →
      RustBTreeChildrenAt block L keyRep valRep parentPtr startIdx (ps1 ++ ps2) (cs1 ++ cs2) =
        (RustBTreeChildrenAt block L keyRep valRep parentPtr startIdx ps1 cs1 ∗
         RustBTreeChildrenAt block L keyRep valRep parentPtr (startIdx + ps1.length) ps2 cs2)
  | startIdx, [], ps2, [], cs2, _ => by
      simp [rustBTreeChildrenAt_nil]
  | _, _ :: _, _, [], _, hlen => by simp at hlen
  | _, [], _, _ :: _, _, hlen => by simp at hlen
  | startIdx, p :: ps1, ps2, c :: cs1, cs2, hlen => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.cons_append, rustBTreeChildrenAt_cons]
      rw [rustBTreeChildrenAt_append block L keyRep valRep parentPtr (startIdx + 1) ps1 ps2 cs1 cs2 hlen]
      have hidx : startIdx + 1 + ps1.length = startIdx + (ps1.length + 1) := by omega
      rw [hidx]
      sep_perm

/-- Ownership of a 24-byte `alloc::collections::btree::map::BTreeMap<K, V>` header and its
    entire backing tree:
    - `+0x00`: `root_node : Option<NonNull<LeafNode>>` (`0#64` = `empty`)
    - `+0x08`: `height : usize` (uninitialized when `root_node = 0#64`)
    - `+0x10`: `length : usize` (`0#64` when empty). -/
@[expose] def RustBTreeAt {K V : Type} (block : BitVec 64 → Nat → SepProp) (L : BTreeNodeLayout)
    (ord : StrictOrder K) (keyRep : BitVec 64 → K → SepProp) (valRep : BitVec 64 → V → SepProp)
    (mapPtr : BitVec 64) (root : BTreeRoot K V) : SepProp :=
  ⌜mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 24 ≤ 2 ^ 64 ∧ BTreeRootInv ord root⌝ ∗
  match root with
  | .empty =>
      ptsToU64 mapPtr .full 0#64 ∗
      ptsToUninit (mapPtr + 8#64) 8 ∗
      ptsToU64 (mapPtr + 16#64) .full 0#64
  | .root h t =>
      ∃ₛ rootPtr : BitVec 64,
        ptsToU64 mapPtr .full rootPtr ∗
        ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
        ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
        RustBTreeNodeAt block L keyRep valRep rootPtr 0#64 none t

/-- Specialization of `RustBTreeAt` for `alloc::collections::btree::set::BTreeSet<K>`
    (`V = Unit`, zero-sized `SetValZST`). -/
@[expose] def RustBTreeSetAt {K : Type} (block : BitVec 64 → Nat → SepProp) (L : BTreeNodeLayout)
    (ord : StrictOrder K) (keyRep : BitVec 64 → K → SepProp)
    (setPtr : BitVec 64) (root : BTreeRoot K Unit) : SepProp :=
  RustBTreeAt block L ord keyRep (fun _ _ => emp) setPtr root

/-- Ownership of a 32-byte `Option<LazyLeafHandle>` slot in `IntoIter<K, V>` right after
    `BTreeMap::into_iter` / `<BTreeMap as Drop>::drop` initializes it:
    - `none` (empty map): `[+0: 0#64, +8..+32: uninit(24)]`
    - `some (rootPtr, h)`: `[+0: 1#64, +8: 0#64, +16: rootPtr, +24: h]`. -/
@[expose] def RustBTreeLazyHandleInitAt (ptr : BitVec 64) : Option (BitVec 64 × Nat) → SepProp
  | none =>
      ptsToU64 ptr .full 0#64 ∗ ptsToUninit (ptr + 8#64) 24
  | some (rootPtr, h) =>
      ptsToU64 ptr .full 1#64 ∗
      ptsToU64 (ptr + 8#64) .full 0#64 ∗
      ptsToU64 (ptr + 16#64) .full rootPtr ∗
      ptsToU64 (ptr + 24#64) .full (BitVec.ofNat 64 h)

/-- Ownership of a freshly constructed 72-byte `alloc::collections::btree::map::IntoIter<K, V>`
    (`front` at `+0`, `back` at `+32`, `length` at `+64`) owning `root`. -/
@[expose] def RustBTreeIntoIterInitAt {K V : Type} (block : BitVec 64 → Nat → SepProp)
    (L : BTreeNodeLayout) (ord : StrictOrder K)
    (keyRep : BitVec 64 → K → SepProp) (valRep : BitVec 64 → V → SepProp)
    (iterPtr : BitVec 64) (root : BTreeRoot K V) : SepProp :=
  ⌜iterPtr ≠ 0#64 ∧ iterPtr.toNat % 8 = 0 ∧ iterPtr.toNat + 72 ≤ 2 ^ 64 ∧ BTreeRootInv ord root⌝ ∗
  match root with
  | .empty =>
      RustBTreeLazyHandleInitAt iterPtr none ∗
      RustBTreeLazyHandleInitAt (iterPtr + 32#64) none ∗
      ptsToU64 (iterPtr + 64#64) .full 0#64
  | .root h t =>
      ∃ₛ rootPtr : BitVec 64,
        RustBTreeLazyHandleInitAt iterPtr (some (rootPtr, h)) ∗
        RustBTreeLazyHandleInitAt (iterPtr + 32#64) (some (rootPtr, h)) ∗
        ptsToU64 (iterPtr + 64#64) .full (BitVec.ofNat 64 t.size) ∗
        RustBTreeNodeAt block L keyRep valRep rootPtr 0#64 none t

/-! ## 3. Upward Zipper Ownership (`RustBTreeZipFrameAt`, `RustBTreeZipperAt`) -/

/-- Pointer-annotated parent frame for an upward spatial B-tree zipper. -/
structure BTreeZipPtrFrame (K V : Type) where
  nodePtr        : BitVec 64
  leftEntries    : List (K × V)
  rightEntries   : List (K × V)
  leftChildPtrs  : List (BitVec 64)
  rightChildPtrs : List (BitVec 64)
  leftChildren   : List (BTreeNode K V)
  rightChildren  : List (BTreeNode K V)

namespace BTreeZipPtrFrame

@[expose] def holeIdx {K V : Type} (f : BTreeZipPtrFrame K V) : Nat :=
  f.leftEntries.length

@[expose] def toPure {K V : Type} (f : BTreeZipPtrFrame K V) : BTreeZipFrame K V :=
  { leftEntries := f.leftEntries
    rightEntries := f.rightEntries
    leftChildren := f.leftChildren
    rightChildren := f.rightChildren }

end BTreeZipPtrFrame

/-- Spatial ownership of one upward internal-node frame whose child edge at `f.holeIdx` points
    to `holePtr` (owned separately by the caller). -/
@[expose] def RustBTreeZipFrameAt {K V : Type} (block : BitVec 64 → Nat → SepProp)
    (L : BTreeNodeLayout) (keyRep : BitVec 64 → K → SepProp) (valRep : BitVec 64 → V → SepProp)
    (parentPtr : BitVec 64) (parentIdx? : Option Nat) (holePtr : BitVec 64)
    (f : BTreeZipPtrFrame K V) : SepProp :=
  ⌜f.leftChildPtrs.length = f.leftChildren.length ∧
    f.leftChildren.length = f.leftEntries.length ∧
    f.rightChildPtrs.length = f.rightChildren.length ∧
    f.rightChildren.length = f.rightEntries.length ∧
    f.nodePtr.toNat + L.internalBytes ≤ 2 ^ 64⌝ ∗
  block f.nodePtr L.internalBytes ∗
  BTreeNodeDataAt L keyRep valRep f.nodePtr parentPtr parentIdx? (f.leftEntries ++ f.rightEntries) ∗
  L.internalPadOwn f.nodePtr ∗
  RustElemsAt 8 (fun p c => ptsToU64 p .full c) (f.nodePtr + BitVec.ofNat 64 L.edgesOff)
    (f.leftChildPtrs ++ holePtr :: f.rightChildPtrs) ∗
  ptsToUninit
    (f.nodePtr + BitVec.ofNat 64 (L.edgesOff + 8 * (f.leftChildPtrs ++ holePtr :: f.rightChildPtrs).length))
    (8 * (BTREE_MAX_EDGES - (f.leftChildPtrs ++ holePtr :: f.rightChildPtrs).length)) ∗
  RustBTreeChildrenAt block L keyRep valRep f.nodePtr 0 f.leftChildPtrs f.leftChildren ∗
  RustBTreeChildrenAt block L keyRep valRep f.nodePtr (f.holeIdx + 1) f.rightChildPtrs f.rightChildren

/-- Parent pointer seen by the hole of a spatial zipper. -/
@[expose] def zipHoleParent {K V : Type} (topParentPtr : BitVec 64) :
    List (BTreeZipPtrFrame K V) → BitVec 64
  | [] => topParentPtr
  | f :: _ => f.nodePtr

/-- Parent edge index seen by the hole of a spatial zipper. -/
@[expose] def zipHoleParentIdx {K V : Type} (topParentIdx? : Option Nat) :
    List (BTreeZipPtrFrame K V) → Option Nat
  | [] => topParentIdx?
  | f :: _ => some f.holeIdx

/-- Ownership of a full upward spatial zipper from `holePtr` up to `topPtr`
    (innermost frame at head, outermost frame at tail). -/
@[expose] def RustBTreeZipperAt {K V : Type} (block : BitVec 64 → Nat → SepProp)
    (L : BTreeNodeLayout) (keyRep : BitVec 64 → K → SepProp) (valRep : BitVec 64 → V → SepProp)
    (topPtr topParentPtr : BitVec 64) (topParentIdx? : Option Nat) :
    BitVec 64 → List (BTreeZipPtrFrame K V) → SepProp
  | holePtr, [] => ⌜holePtr = topPtr⌝
  | holePtr, f :: rest =>
      RustBTreeZipFrameAt block L keyRep valRep
        (zipHoleParent topParentPtr rest) (zipHoleParentIdx topParentIdx? rest) holePtr f ∗
      RustBTreeZipperAt block L keyRep valRep topPtr topParentPtr topParentIdx? f.nodePtr rest

/-- Plug a child subtree into a single spatial zipper frame. -/
theorem rustBTreeZipFrameAt_plug {K V : Type} (block : BitVec 64 → Nat → SepProp)
    (L : BTreeNodeLayout) (keyRep : BitVec 64 → K → SepProp) (valRep : BitVec 64 → V → SepProp)
    (parentPtr : BitVec 64) (parentIdx? : Option Nat) (holePtr : BitVec 64)
    (f : BTreeZipPtrFrame K V) (child : BTreeNode K V) :
    (RustBTreeZipFrameAt block L keyRep valRep parentPtr parentIdx? holePtr f ∗
     RustBTreeNodeAt block L keyRep valRep holePtr f.nodePtr (some f.holeIdx) child) ⊢
      RustBTreeNodeAt block L keyRep valRep f.nodePtr parentPtr parentIdx? (f.toPure.plug child) := by
  simp only [BTreeZipPtrFrame.toPure, BTreeZipFrame.plug]
  rw [rustBTreeNodeAt_internal_eq]
  unfold RustBTreeZipFrameAt
  refine Entails.trans (by sep_perm : _ ⊢
    (⌜f.leftChildPtrs.length = f.leftChildren.length ∧
      f.leftChildren.length = f.leftEntries.length ∧
      f.rightChildPtrs.length = f.rightChildren.length ∧
      f.rightChildren.length = f.rightEntries.length ∧
      f.nodePtr.toNat + L.internalBytes ≤ 2 ^ 64⌝ ∗
     (block f.nodePtr L.internalBytes ∗
      BTreeNodeDataAt L keyRep valRep f.nodePtr parentPtr parentIdx? (f.leftEntries ++ f.rightEntries) ∗
      L.internalPadOwn f.nodePtr ∗
      RustElemsAt 8 (fun p c => ptsToU64 p .full c) (f.nodePtr + BitVec.ofNat 64 L.edgesOff)
        (f.leftChildPtrs ++ holePtr :: f.rightChildPtrs) ∗
      ptsToUninit
        (f.nodePtr + BitVec.ofNat 64 (L.edgesOff + 8 * (f.leftChildPtrs ++ holePtr :: f.rightChildPtrs).length))
        (8 * (BTREE_MAX_EDGES - (f.leftChildPtrs ++ holePtr :: f.rightChildPtrs).length)) ∗
      RustBTreeChildrenAt block L keyRep valRep f.nodePtr 0 f.leftChildPtrs f.leftChildren ∗
      RustBTreeNodeAt block L keyRep valRep holePtr f.nodePtr (some f.holeIdx) child ∗
      RustBTreeChildrenAt block L keyRep valRep f.nodePtr (f.holeIdx + 1) f.rightChildPtrs f.rightChildren))) ?_
  refine pure_sepConj_elim_left fun ⟨hlp, hlc, hrp, hrc, hhi⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro _ (f.leftChildPtrs ++ holePtr :: f.rightChildPtrs))
  unfold RustBTreeInternalAt
  have hpure :
      (f.leftChildPtrs ++ holePtr :: f.rightChildPtrs).length =
        (f.leftChildren ++ child :: f.rightChildren).length ∧
      (f.leftChildren ++ child :: f.rightChildren).length =
        (f.leftEntries ++ f.rightEntries).length + 1 ∧
      f.nodePtr.toNat + L.internalBytes ≤ 2 ^ 64 := by
    simp [hlp, hlc, hrp, hrc]; omega
  refine pure_sepConj_intro_left hpure ?_
  have hchildren :
      RustBTreeChildrenAt block L keyRep valRep f.nodePtr 0
        (f.leftChildPtrs ++ holePtr :: f.rightChildPtrs)
        (f.leftChildren ++ child :: f.rightChildren) =
      (RustBTreeChildrenAt block L keyRep valRep f.nodePtr 0 f.leftChildPtrs f.leftChildren ∗
       (RustBTreeNodeAt block L keyRep valRep holePtr f.nodePtr (some f.holeIdx) child ∗
        RustBTreeChildrenAt block L keyRep valRep f.nodePtr (f.holeIdx + 1) f.rightChildPtrs f.rightChildren)) := by
    rw [rustBTreeChildrenAt_append block L keyRep valRep f.nodePtr 0
      f.leftChildPtrs (holePtr :: f.rightChildPtrs) f.leftChildren (child :: f.rightChildren) hlp]
    have hidx : 0 + f.leftChildPtrs.length = f.holeIdx := by
      simp [BTreeZipPtrFrame.holeIdx, hlp, hlc]
    rw [hidx, rustBTreeChildrenAt_cons]
  rw [hchildren]
  sep_perm

/-- Plug a subtree all the way up through a multi-level spatial zipper. -/
theorem rustBTreeZipperAt_plug {K V : Type} (block : BitVec 64 → Nat → SepProp)
    (L : BTreeNodeLayout) (keyRep : BitVec 64 → K → SepProp) (valRep : BitVec 64 → V → SepProp)
    (topPtr topParentPtr : BitVec 64) (topParentIdx? : Option Nat) :
    ∀ (z : List (BTreeZipPtrFrame K V)) (holePtr : BitVec 64) (child : BTreeNode K V),
      (RustBTreeZipperAt block L keyRep valRep topPtr topParentPtr topParentIdx? holePtr z ∗
       RustBTreeNodeAt block L keyRep valRep holePtr
         (zipHoleParent topParentPtr z) (zipHoleParentIdx topParentIdx? z) child) ⊢
        RustBTreeNodeAt block L keyRep valRep topPtr topParentPtr topParentIdx?
          (BTreeZipper.plug (z.map BTreeZipPtrFrame.toPure) child)
  | [], holePtr, child => by
      simp only [RustBTreeZipperAt, zipHoleParent, zipHoleParentIdx, List.map_nil, BTreeZipper.plug]
      refine pure_sepConj_elim_left fun h => ?_
      subst h; exact Entails.rfl
  | f :: rest, holePtr, child => by
      simp only [RustBTreeZipperAt, zipHoleParent, zipHoleParentIdx, List.map_cons, BTreeZipper.plug]
      refine Entails.trans (by sep_perm : _ ⊢
        (RustBTreeZipperAt block L keyRep valRep topPtr topParentPtr topParentIdx? f.nodePtr rest ∗
         (RustBTreeZipFrameAt block L keyRep valRep
            (zipHoleParent topParentPtr rest) (zipHoleParentIdx topParentIdx? rest) holePtr f ∗
          RustBTreeNodeAt block L keyRep valRep holePtr f.nodePtr (some f.holeIdx) child))) ?_
      refine Entails.trans
        (sepConj_mono_right _
          (rustBTreeZipFrameAt_plug block L keyRep valRep
            (zipHoleParent topParentPtr rest) (zipHoleParentIdx topParentIdx? rest) holePtr f child)) ?_
      exact rustBTreeZipperAt_plug block L keyRep valRep topPtr topParentPtr topParentIdx?
        rest f.nodePtr (f.toPure.plug child)

/-- Unplug child `idx` from an internal node, splitting `RustBTreeInternalAt` into a
    `RustBTreeZipFrameAt` and ownership of the `idx`-th child subtree. -/
theorem rustBTreeInternalAt_unplug_child {K V : Type} (block : BitVec 64 → Nat → SepProp)
    (L : BTreeNodeLayout) (keyRep : BitVec 64 → K → SepProp) (valRep : BitVec 64 → V → SepProp)
    (nodePtr parentPtr : BitVec 64) (parentIdx? : Option Nat)
    (entries : List (K × V)) (childPtrs : List (BitVec 64)) (children : List (BTreeNode K V))
    {idx : Nat} (hidx : idx < children.length) :
    RustBTreeInternalAt block L keyRep valRep nodePtr parentPtr parentIdx? entries childPtrs children ⊢
      ∃ₛ (cp : BitVec 64) (f : BTreeZipPtrFrame K V),
        ⌜childPtrs[idx]? = some cp ∧
          f.nodePtr = nodePtr ∧ f.holeIdx = idx ∧ f.leftChildren.length = idx ∧
          f.toPure.plug (children[idx]'hidx) = .internal entries children⌝ ∗
        RustBTreeZipFrameAt block L keyRep valRep parentPtr parentIdx? cp f ∗
        RustBTreeNodeAt block L keyRep valRep cp nodePtr (some idx) (children[idx]'hidx) := by
  unfold RustBTreeInternalAt
  refine pure_sepConj_elim_left fun ⟨hclen, helen, hhi⟩ => ?_
  have hidxP : idx < childPtrs.length := by omega
  let cp := childPtrs[idx]'hidxP
  let f : BTreeZipPtrFrame K V :=
    { nodePtr := nodePtr
      leftEntries := entries.take idx
      rightEntries := entries.drop idx
      leftChildPtrs := childPtrs.take idx
      rightChildPtrs := childPtrs.drop (idx + 1)
      leftChildren := children.take idx
      rightChildren := children.drop (idx + 1) }
  refine Entails.trans ?_ (sepExists_intro _ cp)
  refine Entails.trans ?_ (sepExists_intro _ f)
  have hhole : f.holeIdx = idx := by
    simp only [f, BTreeZipPtrFrame.holeIdx, List.length_take]; omega
  have hlenLC : f.leftChildren.length = idx := by
    simp only [f, List.length_take]; omega
  have hes : f.leftEntries ++ f.rightEntries = entries := List.take_append_drop idx entries
  have hps : f.leftChildPtrs ++ cp :: f.rightChildPtrs = childPtrs := by
    have h1 := List.take_append_drop idx childPtrs
    rw [List.drop_eq_getElem_cons hidxP] at h1
    exact h1
  have hcs : f.leftChildren ++ (children[idx]'hidx) :: f.rightChildren = children := by
    have h1 := List.take_append_drop idx children
    rw [List.drop_eq_getElem_cons hidx] at h1
    exact h1
  have hmeta :
      childPtrs[idx]? = some cp ∧ f.nodePtr = nodePtr ∧ f.holeIdx = idx ∧
      f.leftChildren.length = idx ∧
      f.toPure.plug (children[idx]'hidx) = .internal entries children := by
    refine ⟨List.getElem?_eq_getElem hidxP, rfl, hhole, hlenLC, ?_⟩
    simp [BTreeZipPtrFrame.toPure, BTreeZipFrame.plug, hes, hcs]
  refine pure_sepConj_intro_left hmeta ?_
  unfold RustBTreeZipFrameAt
  have hfpure :
      f.leftChildPtrs.length = f.leftChildren.length ∧
      f.leftChildren.length = f.leftEntries.length ∧
      f.rightChildPtrs.length = f.rightChildren.length ∧
      f.rightChildren.length = f.rightEntries.length ∧
      f.nodePtr.toNat + L.internalBytes ≤ 2 ^ 64 := by
    simp only [f, List.length_take, List.length_drop]; omega
  have hchildren :
      RustBTreeChildrenAt block L keyRep valRep nodePtr 0 childPtrs children =
      (RustBTreeChildrenAt block L keyRep valRep nodePtr 0 f.leftChildPtrs f.leftChildren ∗
       (RustBTreeNodeAt block L keyRep valRep cp nodePtr (some idx) (children[idx]'hidx) ∗
        RustBTreeChildrenAt block L keyRep valRep nodePtr (idx + 1) f.rightChildPtrs f.rightChildren)) := by
    have h1 := rustBTreeChildrenAt_append block L keyRep valRep nodePtr 0
      f.leftChildPtrs (cp :: f.rightChildPtrs) f.leftChildren ((children[idx]'hidx) :: f.rightChildren)
      hfpure.1
    rw [hps, hcs] at h1
    have hlenL : 0 + f.leftChildPtrs.length = idx := by
      simp only [f, List.length_take]; omega
    rw [hlenL, rustBTreeChildrenAt_cons] at h1
    exact h1
  rw [hchildren, hes, hps, hhole]
  have hfn : f.nodePtr = nodePtr := rfl
  rw [hfn]
  have hfpure' :
      f.leftChildPtrs.length = f.leftChildren.length ∧
      f.leftChildren.length = f.leftEntries.length ∧
      f.rightChildPtrs.length = f.rightChildren.length ∧
      f.rightChildren.length = f.rightEntries.length ∧
      nodePtr.toNat + L.internalBytes ≤ 2 ^ 64 := hfpure
  exact Entails.trans (pure_sepConj_intro_left hfpure' Entails.rfl) (by sep_perm)

/-! ## 4. Ramified-Frame Mutable Value Lookup (`ContainerFocus`) -/

private theorem map_fst_set_val {K V : Type} :
    ∀ (es : List (K × V)) (i : Nat) (k : K) (v v' : V),
      es[i]? = some (k, v) → (es.set i (k, v')).map Prod.fst = es.map Prod.fst
  | [], _, _, _, _, h => by simp at h
  | (k0, v0) :: rest, 0, k, v, v', h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rfl
  | e :: rest, i + 1, k, v, v', h => by
      simp only [List.getElem?_cons_succ] at h
      simp only [List.set, List.map_cons, map_fst_set_val rest i k v v' h]

private theorem map_snd_set_val {K V : Type} (es : List (K × V)) (i : Nat) (k : K) (v' : V) :
    (es.set i (k, v')).map Prod.snd = (es.map Prod.snd).set i v' := by
  simp [List.map_set]

/-- Focus on the value slot `i` of a single `BTreeNodeDataAt`, returning a `ContainerFocus`
    that keeps the header, keys, padding, and all other value slots inside the wand. -/
theorem btreeNodeDataAt_val_lookup_acc {K V : Type} (L : BTreeNodeLayout)
    (keyRep : BitVec 64 → K → SepProp) (valRep : BitVec 64 → V → SepProp)
    (nodePtr parentPtr : BitVec 64) (parentIdx? : Option Nat) (entries : List (K × V))
    {i : Nat} {k : K} {v : V} (hget : entries[i]? = some (k, v)) :
    BTreeNodeDataAt L keyRep valRep nodePtr parentPtr parentIdx? entries ⊢
      ContainerFocus valRep
        (BTreeNodeDataAt L keyRep valRep nodePtr parentPtr parentIdx?)
        (fun v' => entries.set i (k, v'))
        (L.valPtr nodePtr i) v := by
  have hgetVal : (entries.map Prod.snd)[i]? = some v := by
    rw [List.getElem?_map, hget]; rfl
  have hvalAcc := rustElemsAt_lookup_acc L.valSize valRep
    (nodePtr + BitVec.ofNat 64 L.valsOff) (entries.map Prod.snd) i v hgetVal
  have hptrEq :
      (nodePtr + BitVec.ofNat 64 L.valsOff) + BitVec.ofNat 64 (L.valSize * i) = L.valPtr nodePtr i := by
    simp only [BTreeNodeLayout.valPtr, BitVec.add_assoc, BitVec.ofNat_add]
  rw [hptrEq] at hvalAcc
  let rest : SepProp :=
    ⌜nodePtr ≠ 0#64 ∧ nodePtr.toNat % L.nodeAlign = 0 ∧
      nodePtr.toNat + L.leafBytes ≤ 2 ^ 64 ∧ entries.length ≤ BTREE_CAPACITY⌝ ∗
    BTreeNodeHdrAt L nodePtr parentPtr parentIdx? entries.length ∗
    RustElemsAt L.keySize keyRep (nodePtr + BitVec.ofNat 64 L.keysOff) (entries.map Prod.fst) ∗
    ptsToUninit (nodePtr + BitVec.ofNat 64 (L.keysOff + L.keySize * entries.length))
      (L.keySize * (BTREE_CAPACITY - entries.length)) ∗
    ptsToUninit (nodePtr + BitVec.ofNat 64 (L.valsOff + L.valSize * entries.length))
      (L.valSize * (BTREE_CAPACITY - entries.length))
  let valWand : SepProp :=
    ∀ₛ y, valRep (L.valPtr nodePtr i) y -∗
      RustElemsAt L.valSize valRep (nodePtr + BitVec.ofNat 64 L.valsOff) ((entries.map Prod.snd).set i y)
  refine ContainerFocus.intro (R := rest ∗ valWand) ?_ ?_
  · refine Entails.trans ?_ (Entails.of_eq (by sep_perm :
        (rest ∗ (valRep (L.valPtr nodePtr i) v ∗ valWand)) =
        (valRep (L.valPtr nodePtr i) v ∗ (rest ∗ valWand))))
    refine Entails.trans ?_ (sepConj_mono_right rest hvalAcc)
    unfold BTreeNodeDataAt; dsimp only [rest]; exact Entails.of_eq (by sep_perm)
  · intro v'
    refine Entails.trans (Entails.of_eq (by sep_perm :
        ((rest ∗ valWand) ∗ valRep (L.valPtr nodePtr i) v') =
        (rest ∗ (valRep (L.valPtr nodePtr i) v' ∗ valWand)))) ?_
    refine Entails.trans
      (sepConj_mono_right rest
        (ContainerFocus.close valRep
          (RustElemsAt L.valSize valRep (nodePtr + BitVec.ofNat 64 L.valsOff))
          ((entries.map Prod.snd).set i) (L.valPtr nodePtr i) v')) ?_
    unfold BTreeNodeDataAt
    rw [List.length_set, map_fst_set_val entries i k v v' hget, map_snd_set_val entries i k v']
    dsimp only [rest]
    exact Entails.of_eq (by sep_perm)

private theorem rustBTreeNodeAt_val_lookup_acc_aux {K V : Type}
    (block : BitVec 64 → Nat → SepProp) (L : BTreeNodeLayout) (ord : StrictOrder K)
    (keyRep : BitVec 64 → K → SepProp) (valRep : BitVec 64 → V → SepProp) :
    ∀ (t : BTreeNode K V) (nodePtr parentPtr : BitVec 64) (parentIdx? : Option Nat)
      {k : K} {v : V},
      t.lookup ord k = some v →
      RustBTreeNodeAt block L keyRep valRep nodePtr parentPtr parentIdx? t ⊢
        ∃ₛ valPtr : BitVec 64,
          ContainerFocus valRep
            (RustBTreeNodeAt block L keyRep valRep nodePtr parentPtr parentIdx?)
            (fun v' => t.updateVal ord k v')
            valPtr v
  | .leaf es, nodePtr, parentPtr, parentIdx?, k, v, hlook => by
      simp only [BTreeNode.lookup_leaf] at hlook
      generalize hr : searchLinear ord (es.map Prod.fst) k = r at hlook
      rcases r with ⟨idx, found⟩
      cases found with
      | false => simp at hlook
      | true =>
          simp only [↓reduceIte] at hlook
          cases hget : es[idx]? with
          | none => rw [hget] at hlook; cases hlook
          | some kv =>
              rcases kv with ⟨k0, v0⟩
              rw [hget] at hlook
              simp only [Option.map_some, Option.some.injEq] at hlook
              subst hlook
              have hfound : (es.map Prod.fst)[idx]? = some k := by
                simpa [hr] using searchLinear_found ord (es.map Prod.fst) k (by simp [hr])
              rw [List.getElem?_map, hget] at hfound
              simp only [Option.map_some, Option.some.injEq] at hfound
              subst hfound
              refine Entails.trans ?_ (sepExists_intro _ (L.valPtr nodePtr idx))
              have hdataAcc := btreeNodeDataAt_val_lookup_acc L keyRep valRep
                nodePtr parentPtr parentIdx? es hget
              have hupd : ∀ v', (BTreeNode.leaf es).updateVal ord k0 v' = .leaf (es.set idx (k0, v')) := by
                intro v'; simp [BTreeNode.updateVal_leaf, hr]
              refine ContainerFocus.intro
                (R := block nodePtr L.leafBytes ∗
                  (∀ₛ y, valRep (L.valPtr nodePtr idx) y -∗
                    BTreeNodeDataAt L keyRep valRep nodePtr parentPtr parentIdx? (es.set idx (k0, y))))
                ?_ ?_
              · rw [rustBTreeNodeAt_leaf_eq]; unfold RustBTreeLeafAt
                refine Entails.trans (sepConj_mono_right _ hdataAcc) ?_
                simp only [ContainerFocus]; sep_perm
              · intro v'
                rw [hupd v', rustBTreeNodeAt_leaf_eq]; unfold RustBTreeLeafAt
                have hcl := ContainerFocus.close valRep
                  (BTreeNodeDataAt L keyRep valRep nodePtr parentPtr parentIdx?)
                  (fun y => es.set idx (k0, y)) (L.valPtr nodePtr idx) v'
                refine Entails.trans (by sep_perm : _ ⊢
                  (block nodePtr L.leafBytes ∗
                   (valRep (L.valPtr nodePtr idx) v' ∗
                    (∀ₛ y, valRep (L.valPtr nodePtr idx) y -∗
                      BTreeNodeDataAt L keyRep valRep nodePtr parentPtr parentIdx? (es.set idx (k0, y)))))) ?_
                exact sepConj_mono_right _ hcl
  | .internal es cs, nodePtr, parentPtr, parentIdx?, k, v, hlook => by
      simp only [BTreeNode.lookup_internal] at hlook
      generalize hr : searchLinear ord (es.map Prod.fst) k = r at hlook
      rcases r with ⟨idx, found⟩
      cases found with
      | true =>
          simp only [↓reduceIte] at hlook
          cases hget : es[idx]? with
          | none => rw [hget] at hlook; cases hlook
          | some kv =>
              rcases kv with ⟨k0, v0⟩
              rw [hget] at hlook
              simp only [Option.map_some, Option.some.injEq] at hlook
              subst hlook
              have hfound : (es.map Prod.fst)[idx]? = some k := by
                simpa [hr] using searchLinear_found ord (es.map Prod.fst) k (by simp [hr])
              rw [List.getElem?_map, hget] at hfound
              simp only [Option.map_some, Option.some.injEq] at hfound
              subst hfound
              rw [rustBTreeNodeAt_internal_eq]
              refine sepExists_elim fun childPtrs => ?_
              refine Entails.trans ?_ (sepExists_intro _ (L.valPtr nodePtr idx))
              have hdataAcc := btreeNodeDataAt_val_lookup_acc L keyRep valRep
                nodePtr parentPtr parentIdx? es hget
              have hupd : ∀ v', (BTreeNode.internal es cs).updateVal ord k0 v' =
                  .internal (es.set idx (k0, v')) cs := by
                intro v'; simp [BTreeNode.updateVal_internal, hr]
              let frameRest : SepProp :=
                ⌜childPtrs.length = cs.length ∧ cs.length = es.length + 1 ∧
                  nodePtr.toNat + L.internalBytes ≤ 2 ^ 64⌝ ∗
                block nodePtr L.internalBytes ∗
                L.internalPadOwn nodePtr ∗
                RustElemsAt 8 (fun p c => ptsToU64 p .full c) (nodePtr + BitVec.ofNat 64 L.edgesOff) childPtrs ∗
                ptsToUninit (nodePtr + BitVec.ofNat 64 (L.edgesOff + 8 * childPtrs.length))
                  (8 * (BTREE_MAX_EDGES - childPtrs.length)) ∗
                RustBTreeChildrenAt block L keyRep valRep nodePtr 0 childPtrs cs
              let dataWand : SepProp :=
                ∀ₛ y, valRep (L.valPtr nodePtr idx) y -∗
                  BTreeNodeDataAt L keyRep valRep nodePtr parentPtr parentIdx? (es.set idx (k0, y))
              refine ContainerFocus.intro (R := frameRest ∗ dataWand) ?_ ?_
              · unfold RustBTreeInternalAt
                refine Entails.trans (by dsimp only [frameRest]; sep_perm : _ ⊢
                  (frameRest ∗ BTreeNodeDataAt L keyRep valRep nodePtr parentPtr parentIdx? es)) ?_
                refine Entails.trans (sepConj_mono_right _ hdataAcc) ?_
                simp only [ContainerFocus, dataWand]; sep_perm
              · intro v'
                rw [hupd v', rustBTreeNodeAt_internal_eq]
                refine Entails.trans ?_ (sepExists_intro _ childPtrs)
                have hcl := ContainerFocus.close valRep
                  (BTreeNodeDataAt L keyRep valRep nodePtr parentPtr parentIdx?)
                  (fun y => es.set idx (k0, y)) (L.valPtr nodePtr idx) v'
                refine Entails.trans (by sep_perm : _ ⊢
                  (frameRest ∗ (valRep (L.valPtr nodePtr idx) v' ∗ dataWand))) ?_
                refine Entails.trans (sepConj_mono_right _ hcl) ?_
                unfold RustBTreeInternalAt
                dsimp only [frameRest]
                rw [List.length_set]
                sep_perm
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hlook
          rw [BTreeNode.lookupChild_eq] at hlook
          cases hget : cs[idx]? with
          | none => rw [hget] at hlook; cases hlook
          | some c0 =>
              rw [hget] at hlook
              have hidx : idx < cs.length := by
                cases Nat.lt_or_ge idx cs.length with
                | inl h => exact h
                | inr hge => rw [List.getElem?_eq_none hge] at hget; cases hget
              have hc0 : cs[idx]'hidx = c0 := by
                rw [List.getElem?_eq_getElem hidx] at hget; simpa using hget
              have hmem : c0 ∈ cs := by rw [← hc0]; exact List.getElem_mem hidx
              have _ : sizeOf c0 < sizeOf (BTreeNode.internal es cs) := by
                have h1 := List.sizeOf_lt_of_mem hmem
                simp only [BTreeNode.internal.sizeOf_spec]; omega
              rw [rustBTreeNodeAt_internal_eq]
              refine sepExists_elim fun childPtrs => ?_
              refine Entails.trans
                (rustBTreeInternalAt_unplug_child block L keyRep valRep
                  nodePtr parentPtr parentIdx? es childPtrs cs hidx) ?_
              refine sepExists_elim fun cp => sepExists_elim fun f => ?_
              refine pure_sepConj_elim_left fun ⟨_, hfnode, hfhole, hflenLC, hfplug⟩ => ?_
              rw [hc0] at hfplug ⊢
              have hchildAcc := rustBTreeNodeAt_val_lookup_acc_aux block L ord keyRep valRep
                c0 cp nodePtr (some idx) hlook
              refine Entails.trans (sepConj_mono_right _ hchildAcc) ?_
              refine Entails.trans (Entails.of_eq (sepExists_sepConj_right _ _)) ?_
              refine sepExists_elim fun valPtr => ?_
              refine Entails.trans ?_ (sepExists_intro _ valPtr)
              have hsetAppend : ∀ {α : Type} (l r : List α) (x y : α),
                  (l ++ x :: r).set l.length y = l ++ y :: r := by
                intro α l r x y
                induction l with
                | nil => rfl
                | cons _ tl ih => simp [ih]
              have hupd : ∀ v', (BTreeNode.internal es cs).updateVal ord k v' =
                  f.toPure.plug (c0.updateVal ord k v') := by
                intro v'
                simp only [BTreeNode.updateVal_internal, hr, Bool.false_eq_true, ↓reduceIte,
                  BTreeNode.updateChild_eq_set, hget]
                simp only [BTreeZipPtrFrame.toPure, BTreeZipFrame.plug] at hfplug ⊢
                injection hfplug with hesEq hcsEq
                rw [← hesEq, ← hcsEq, ← hflenLC, hsetAppend]
              let childWand : SepProp :=
                ∀ₛ y, valRep valPtr y -∗
                  RustBTreeNodeAt block L keyRep valRep cp nodePtr (some idx) (c0.updateVal ord k y)
              refine ContainerFocus.intro
                (R := RustBTreeZipFrameAt block L keyRep valRep parentPtr parentIdx? cp f ∗ childWand)
                ?_ ?_
              · simp only [ContainerFocus, childWand]; sep_perm
              · intro v'
                rw [hupd v']
                have hcl := ContainerFocus.close valRep
                  (RustBTreeNodeAt block L keyRep valRep cp nodePtr (some idx))
                  (fun y => c0.updateVal ord k y) valPtr v'
                refine Entails.trans (by sep_perm : _ ⊢
                  (RustBTreeZipFrameAt block L keyRep valRep parentPtr parentIdx? cp f ∗
                   (valRep valPtr v' ∗ childWand))) ?_
                refine Entails.trans (sepConj_mono_right _ hcl) ?_
                have hplug := rustBTreeZipFrameAt_plug block L keyRep valRep
                  parentPtr parentIdx? cp f (c0.updateVal ord k v')
                rw [hfnode, hfhole] at hplug
                exact hplug
termination_by t => sizeOf t

/-- Ramified-frame mutable value lookup on a B-tree node: given `t.lookup ord k = some v`,
    yields `valPtr` and a `ContainerFocus` isolating `valRep valPtr v` while keeping the entire
    surrounding tree structure, keys, and allocator blocks inside the magic wand. -/
theorem rustBTreeNodeAt_val_lookup_acc {K V : Type}
    (block : BitVec 64 → Nat → SepProp) (L : BTreeNodeLayout) (ord : StrictOrder K)
    (keyRep : BitVec 64 → K → SepProp) (valRep : BitVec 64 → V → SepProp)
    (nodePtr parentPtr : BitVec 64) (parentIdx? : Option Nat) (t : BTreeNode K V)
    {k : K} {v : V} (hlook : t.lookup ord k = some v) :
    RustBTreeNodeAt block L keyRep valRep nodePtr parentPtr parentIdx? t ⊢
      ∃ₛ valPtr : BitVec 64,
        ContainerFocus valRep
          (RustBTreeNodeAt block L keyRep valRep nodePtr parentPtr parentIdx?)
          (fun v' => t.updateVal ord k v')
          valPtr v :=
  rustBTreeNodeAt_val_lookup_acc_aux block L ord keyRep valRep t nodePtr parentPtr parentIdx? hlook

/-- Ramified-frame mutable value lookup on `RustBTreeAt` (`BTreeMap::get_mut` / `OccupiedEntry`):
    mirrors `swissTableAt_val_lookup_acc`, isolating `valRep valPtr v` while preserving
    `BTreeRootInv ord`, `size`, keys, and all node allocations inside the closing wand. -/
theorem rustBTreeAt_val_lookup_acc {K V : Type}
    (block : BitVec 64 → Nat → SepProp) (L : BTreeNodeLayout) (ord : StrictOrder K)
    (keyRep : BitVec 64 → K → SepProp) (valRep : BitVec 64 → V → SepProp)
    (mapPtr : BitVec 64) (root : BTreeRoot K V) {k : K} {v : V}
    (hlook : root.lookup ord k = some v) :
    RustBTreeAt block L ord keyRep valRep mapPtr root ⊢
      ∃ₛ valPtr : BitVec 64,
        ContainerFocus valRep
          (RustBTreeAt block L ord keyRep valRep mapPtr)
          (fun v' => root.updateVal ord k v')
          valPtr v := by
  cases root with
  | empty => simp [BTreeRoot.lookup] at hlook
  | root h t =>
      simp only [BTreeRoot.lookup] at hlook
      unfold RustBTreeAt
      refine pure_sepConj_elim_left fun ⟨hne, halign, hbnd, hinv⟩ => ?_
      refine sepExists_elim fun rootPtr => ?_
      have hnodeAcc := rustBTreeNodeAt_val_lookup_acc block L ord keyRep valRep
        rootPtr 0#64 none t hlook
      let hdr : SepProp :=
        ptsToU64 mapPtr .full rootPtr ∗
        ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
        ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size)
      refine Entails.trans (by dsimp only [hdr]; sep_perm : _ ⊢
        (hdr ∗ RustBTreeNodeAt block L keyRep valRep rootPtr 0#64 none t)) ?_
      refine Entails.trans (sepConj_mono_right hdr hnodeAcc) ?_
      refine Entails.trans (Entails.of_eq (sepExists_sepConj_right _ _)) ?_
      refine sepExists_elim fun valPtr => ?_
      refine Entails.trans ?_ (sepExists_intro _ valPtr)
      let nodeWand : SepProp :=
        ∀ₛ y, valRep valPtr y -∗
          RustBTreeNodeAt block L keyRep valRep rootPtr 0#64 none (t.updateVal ord k y)
      refine ContainerFocus.intro (R := hdr ∗ nodeWand) ?_ ?_
      · simp only [ContainerFocus, nodeWand]; sep_perm
      · intro v'
        have hcl := ContainerFocus.close valRep
          (RustBTreeNodeAt block L keyRep valRep rootPtr 0#64 none)
          (fun y => t.updateVal ord k y) valPtr v'
        have hinv' : BTreeRootInv ord (BTreeRoot.root h (t.updateVal ord k v')) :=
          BTreeNode.updateVal_inv ord k v' hinv
        have hsize' : (t.updateVal ord k v').size = t.size :=
          BTreeNode.updateVal_size ord t k v'
        simp only [BTreeRoot.updateVal]
        refine pure_sepConj_intro_left ⟨hne, halign, hbnd, hinv'⟩ ?_
        refine Entails.trans ?_ (sepExists_intro _ rootPtr)
        rw [hsize']
        refine Entails.trans (by sep_perm : _ ⊢
          (hdr ∗ (valRep valPtr v' ∗ nodeWand))) ?_
        refine Entails.trans (sepConj_mono_right hdr hcl) ?_
        dsimp only [hdr]
        sep_perm

/-! ## 5. Reusable In-Order Walk & Drop Combinators -/

/-- Universal short-circuiting in-order traversal rule over a `BTreeRoot`'s flattened sorted
    entries `root.toList`, bridging directly to `Iter.LoopRules.reaches_iter_try_fold`. -/
theorem reaches_btree_inorder_try_fold {K V B C : Type}
    (onExit : ProcessOutcome → Prop) (loopPc : BitVec 64) (ctx : SepProp) [SepPersistent ctx]
    (inv : C → List (K × V) → MachineRegs → SepProp)
    (donePost : ControlFlow B C → BitVec 64 → SepProp)
    (f : C → (K × V) → ControlFlow B C)
    (hDone : ∀ c rb,
      Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ inv c [] rb) (donePost (.continue_ c)))
    (hStep : ∀ c kv rest rb,
      Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ inv c (kv :: rest) rb) (fun pc' =>
        match f c kv with
        | .break_ b => donePost (.break_ b) pc'
        | .continue_ c' => ⌜pc' = loopPc⌝ ∗ ∃ₛ rb', regsOwn rb' ∗ inv c' rest rb'))
    (root : BTreeRoot K V) (c0 : C) (rb : MachineRegs) :
    Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ inv c0 root.toList rb)
      (donePost (listTryFold f c0 root.toList)) :=
  reaches_iter_try_fold onExit loopPc ctx inv donePost f hDone hStep root.toList c0 rb

/-- In-order `for_each` walk rule over a `BTreeRoot`'s sorted entry list `root.toList`. -/
theorem reaches_btree_inorder_walk {K V : Type}
    (onExit : ProcessOutcome → Prop) (loopPc : BitVec 64) (ctx : SepProp) [SepPersistent ctx]
    (inv : List (K × V) → MachineRegs → SepProp)
    (donePost : BitVec 64 → SepProp)
    (hDone : ∀ rb, Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ inv [] rb) donePost)
    (hStep : ∀ kv rest rb,
      Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ inv (kv :: rest) rb) (fun pc' =>
        ⌜pc' = loopPc⌝ ∗ ∃ₛ rb', regsOwn rb' ∗ inv rest rb'))
    (root : BTreeRoot K V) (rb : MachineRegs) :
    Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ inv root.toList rb) donePost :=
  reaches_iter_for_each onExit loopPc ctx inv donePost hDone hStep root.toList rb

/-- Reusable drop-loop combinator for `BTreeMap<K, V>` / `IntoIter<K, V>::drop` parameterized
    over separate `DropAtomContract`s for keys (`keyDrop`) and values (`valDrop`):
    on each non-empty step `(k, v) :: rest`, the loop advances the dying iterator to expose
    `(keyPtr, valPtr)` (`hNext`), invokes `keyDrop` and `valDrop` automatically (framing `pool`
    and any surrounding dying-iterator/node state `mid`), and latches back to `loopPc` (`hLatch`),
    until `rem = []` finishes at `donePost` (`hDone`). -/
theorem reaches_btree_drop_of_contract {K V : Type}
    (onExit : ProcessOutcome → Prop) (loopPc keyDropPc valDropPc : BitVec 64)
    (ctx : SepProp) [SepPersistent ctx]
    (keySize valSize : Nat)
    (keyRep : BitVec 64 → K → SepProp) (valRep : BitVec 64 → V → SepProp)
    (pool : SepProp) (kStackNeed vStackNeed cap : Nat)
    (hkCap : kStackNeed ≤ cap) (hvCap : vStackNeed ≤ cap)
    (hKeyDrop : DropAtomContract keySize keyRep onExit ctx keyDropPc pool kStackNeed)
    (hValDrop : DropAtomContract valSize valRep onExit ctx valDropPc pool vStackNeed)
    (inv : List (K × V) → MachineRegs → SepProp)
    (midAfterKey : BitVec 64 → K → V → List (K × V) → MachineRegs → SepProp)
    (midAfterVal : List (K × V) → MachineRegs → SepProp)
    (donePost : BitVec 64 → SepProp)
    (hDone : ∀ rb, Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ pool ∗ inv [] rb) donePost)
    (hNext : ∀ k v rest rb,
      Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ inv ((k, v) :: rest) rb) (fun pc' =>
        ⌜pc' = keyDropPc⌝ ∗ ∃ₛ (rb1 : MachineRegs) (kp vp : BitVec 64),
          ⌜rb1.x0 = kp ∧ rb1.sp.toNat % 16 = 0⌝ ∗
          regsOwn rb1 ∗
          StackBelow rb1.sp cap ∗
          keyRep kp k ∗ valRep vp v ∗
          midAfterKey vp k v rest rb1))
    (hBetween : ∀ vp k v rest rb1 rb2,
      CalleeSavedPreserved rb1 rb2 →
      Reaches onExit rb1.x30
        (ctx ∗ regsOwn rb2 ∗
         StackBelow rb1.sp cap ∗
         ptsToUninit rb1.x0 keySize ∗ valRep vp v ∗
         midAfterKey vp k v rest rb1)
        (fun pc' =>
          ⌜pc' = valDropPc⌝ ∗ ∃ₛ (rb3 : MachineRegs),
            ⌜rb3.x0 = vp ∧ rb3.sp.toNat % 16 = 0⌝ ∗
            regsOwn rb3 ∗
            StackBelow rb3.sp cap ∗
            valRep vp v ∗
            midAfterVal rest rb3))
    (hLatch : ∀ rest rb3 rb4,
      CalleeSavedPreserved rb3 rb4 →
      Reaches onExit rb3.x30
        (ctx ∗ regsOwn rb4 ∗
         StackBelow rb3.sp cap ∗
         ptsToUninit rb3.x0 valSize ∗
         midAfterVal rest rb3)
        (fun pc' => ⌜pc' = loopPc⌝ ∗ ∃ₛ rb', regsOwn rb' ∗ inv rest rb'))
    (root : BTreeRoot K V) (rb : MachineRegs) :
    Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ pool ∗ inv root.toList rb) donePost := by
  let invWithPool : List (K × V) → MachineRegs → SepProp := fun rem rb' => pool ∗ inv rem rb'
  refine reaches_iter_for_each onExit loopPc ctx invWithPool donePost
    (fun rb' => hDone rb') ?_ root.toList rb
  intro kv rest rb'
  rcases kv with ⟨k, v⟩
  dsimp only [invWithPool]
  -- 1. Advance dying iterator to `keyDropPc`, framing `ctx ∗ pool`
  have h1 := Reaches.frame (R := ctx ∗ pool) (hNext k v rest rb')
  refine Reaches.mono_pre ?_ (Reaches.bind h1 fun pc1 => ?_)
  · refine Entails.trans (sepConj_mono_left _ (Entails.of_eq (pers_dup ctx))) ?_; sep_perm
  · refine Reaches.mono_pre (Entails.of_eq (sepConj_assoc _ _ _)) (Reaches.pure_left fun hpc1 => ?_)
    subst hpc1
    refine Reaches.mono_pre (Entails.of_eq (sepExists_sepConj_left _ _)) (Reaches.exists_left fun rb1 => ?_)
    refine Reaches.mono_pre (Entails.of_eq (sepExists_sepConj_left _ _)) (Reaches.exists_left fun kp => ?_)
    refine Reaches.mono_pre (Entails.of_eq (sepExists_sepConj_left _ _)) (Reaches.exists_left fun vp => ?_)
    refine Reaches.mono_pre (Entails.of_eq (sepConj_assoc _ _ _)) (Reaches.pure_left fun ⟨hx0k, hsp1⟩ => ?_)
    -- 2. Invoke `hKeyDrop` at `keyDropPc`
    have hkCall := (AbiCallOk.def_iff.mp (hKeyDrop.call_ok kp k)) rb1 cap hsp1 hkCap
    dsimp only at hkCall
    have hkFramed := Reaches.frame (R := ctx ∗ valRep vp v ∗ midAfterKey vp k v rest rb1) hkCall
    refine Reaches.mono_pre ?_ (Reaches.bind hkFramed fun pc2 => ?_)
    · refine Entails.trans (by sep_perm : _ ⊢ (ctx ∗ _)) ?_
      refine Entails.trans (sepConj_mono_left _ (Entails.of_eq (pers_dup ctx))) ?_
      exact Entails.trans (pure_sepConj_intro_left hx0k Entails.rfl) (by sep_perm)
    · refine Reaches.mono_pre (Entails.of_eq (sepConj_assoc _ _ _)) (Reaches.pure_left fun hpc2 => ?_)
      subst hpc2
      refine Reaches.mono_pre (Entails.of_eq (sepExists_sepConj_left _ _)) (Reaches.exists_left fun rb2 => ?_)
      refine Reaches.mono_pre (Entails.of_eq (sepConj_assoc _ _ _)) (Reaches.pure_left fun hpres12 => ?_)
      -- 3. Transition from `keyDrop` return to `valDropPc`, framing `ctx ∗ pool`
      have h2 := Reaches.frame (R := ctx ∗ pool) (hBetween vp k v rest rb1 rb2 hpres12)
      refine Reaches.mono_pre ?_ (Reaches.bind h2 fun pc3 => ?_)
      · rw [hx0k]
        refine Entails.trans (by sep_perm : _ ⊢ (ctx ∗ _)) ?_
        refine Entails.trans (sepConj_mono_left _ (Entails.of_eq (pers_dup ctx))) ?_
        sep_perm
      · refine Reaches.mono_pre (Entails.of_eq (sepConj_assoc _ _ _)) (Reaches.pure_left fun hpc3 => ?_)
        subst hpc3
        refine Reaches.mono_pre (Entails.of_eq (sepExists_sepConj_left _ _)) (Reaches.exists_left fun rb3 => ?_)
        refine Reaches.mono_pre (Entails.of_eq (sepConj_assoc _ _ _)) (Reaches.pure_left fun ⟨hx0v, hsp3⟩ => ?_)
        -- 4. Invoke `hValDrop` at `valDropPc`
        have hvCall := (AbiCallOk.def_iff.mp (hValDrop.call_ok vp v)) rb3 cap hsp3 hvCap
        dsimp only at hvCall
        have hvFramed := Reaches.frame (R := ctx ∗ midAfterVal rest rb3) hvCall
        refine Reaches.mono_pre ?_ (Reaches.bind hvFramed fun pc4 => ?_)
        · refine Entails.trans (by sep_perm : _ ⊢ (ctx ∗ _)) ?_
          refine Entails.trans (sepConj_mono_left _ (Entails.of_eq (pers_dup ctx))) ?_
          exact Entails.trans (pure_sepConj_intro_left hx0v Entails.rfl) (by sep_perm)
        · refine Reaches.mono_pre (Entails.of_eq (sepConj_assoc _ _ _)) (Reaches.pure_left fun hpc4 => ?_)
          subst hpc4
          refine Reaches.mono_pre (Entails.of_eq (sepExists_sepConj_left _ _)) (Reaches.exists_left fun rb4 => ?_)
          refine Reaches.mono_pre (Entails.of_eq (sepConj_assoc _ _ _)) (Reaches.pure_left fun hpres34 => ?_)
          -- 5. Latch back to `loopPc`, framing `pool`
          have h3 := Reaches.frame (R := pool) (hLatch rest rb3 rb4 hpres34)
          refine Reaches.mono_pre (by rw [hx0v]; sep_perm)
            (Reaches.mono_post (fun pc5 => ?_) h3)
          refine Entails.trans (by sep_perm : _ ⊢
            (⌜pc5 = loopPc⌝ ∗ (∃ₛ rb', regsOwn rb' ∗ inv rest rb') ∗ pool)) ?_
          refine sepConj_mono_right _ ?_
          refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) (sepExists_elim fun rb' => ?_)
          refine Entails.trans ?_ (sepExists_intro _ rb')
          sep_perm

end VerifiedLibraries.RustStd.Collections

end
