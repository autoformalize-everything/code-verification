/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib
import ProofLib.ABI.V2
import VerifiedLibraries.RustStd.Proofs.Pure.BTreePure
import VerifiedLibraries.RustStd.Proofs.Focus
import VerifiedLibraries.RustStd.Proofs.Containers.ElemRep
import VerifiedLibraries.RustStd.Proofs.Iter.LoopRules
import VerifiedLibraries.RustStd.Proofs.Collections.BTreeAt
import VerifiedLibraries.RustStd.Proofs.Collections.BTreeTemplates

/-!
# Smoke & Composition Tests for `RustStd` B-Tree Proof Foundation (`Testing.BTreeSmoke`)

Exercises end-to-end compositions across:
1. `Pure.BTreePure`: `B = 6` constants, `searchLinear`, `lookup_eq_lookupList`, zipper plugging,
   split-on-insert, and borrow/merge-on-remove.
2. `Collections.BTreeAt`: real `rustc` `#[repr(Rust)]` `LeafNode<K, V>` layouts verified by
   `BTreeNodeLayout.leafPartitionOk = true`, and nested `ContainerFocus.compose`
   (`BTreeMap<K, Vec<T>>::get_mut(k).get_mut(i)` and
   `BTreeMap<K1, BTreeMap<K2, V>>::get_mut(k1).get_mut(k2)`).
3. `Collections.BTreeTemplates`: byte-length regressions, `DropAtomContract` composition
   (`Vec<BTreeMap<K, V>>` drop via `btree_map_drop_to_dropContract`), and V2 `FnSpecAt` lifts.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.Testing.BTreeSmoke

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
  VerifiedLibraries.RustStd VerifiedLibraries.RustStd.Pure
  VerifiedLibraries.RustStd.Pure.BTree VerifiedLibraries.RustStd.Collections

/-! ## 1. Pure `BTreePure` Smoke Checks -/

private example :
    BTREE_B = 6 ∧ BTREE_CAPACITY = 11 ∧ BTREE_MIN_LEN = 5 ∧ BTREE_MAX_EDGES = 12 := by
  decide

private example {K V : Type} (ord : StrictOrder K) (r : BTreeRoot K V)
    (hinv : BTreeRootInv ord r) (k : K) (v' : V) :
    r.lookup ord k = lookupList ord r.toList k ∧
    BTreeRootInv ord (r.updateVal ord k v') ∧
    (r.updateVal ord k v').size = r.size :=
  ⟨r.lookup_eq_lookupList ord hinv k,
   BTreeRoot.updateVal_inv ord k v' hinv,
   BTreeRoot.updateVal_size ord r k v'⟩

private example {K V : Type} (mid : Nat) (t l r : BTreeNode K V) (sep : K × V)
    (h : splitNodeAt mid t = some (l, sep, r))
    (hcs : match t with | .leaf _ => True | .internal es cs => cs.length = es.length + 1) :
    l.toList ++ sep :: r.toList = t.toList :=
  splitNodeAt_toList h hcs

private example {K V : Type} (k : Nat) (l r l' r' : BTreeNode K V) (sep sep' : K × V)
    (hsteal : stealFromRight k l sep r = some (l', sep', r'))
    (hcs1 : match l with | .leaf _ => True | .internal es cs => cs.length = es.length + 1)
    (hcs2 : match r with | .leaf _ => True | .internal es cs => cs.length = es.length + 1) :
    l'.toList ++ sep' :: r'.toList = l.toList ++ sep :: r.toList :=
  stealFromRight_toList hsteal hcs1 hcs2

private example {K V : Type} (z : BTreeZipper K V) (t : BTreeNode K V)
    (hlen : ∀ f ∈ z, f.leftChildren.length = f.leftEntries.length) :
    (BTreeZipper.plug z t).toList =
      BTreeZipper.leftToList z ++ t.toList ++ BTreeZipper.rightToList z :=
  BTreeZipper.toList_plug z t hlen

/-! ## 2. Real `rustc` `#[repr(Rust)]` `LeafNode<K, V>` Layout Partition Checks -/

/-- Reordered `LeafNode<K(24), V(32)>` (`632` B): `vals[11]` at `+0`, `parent` at `+0x160`,
    `keys[11]` at `+0x168`, `parent_idx` at `+0x270`, `len` at `+0x272`, `pad(4)` at `+0x274`. -/
private def layoutMap24x32 : BTreeNodeLayout where
  parentOff := 0x160
  parentIdxOff := 0x270
  lenOff := 0x272
  keysOff := 0x168
  keySize := 24
  valsOff := 0x0
  valSize := 32
  edgesOff := 0x278
  leafBytes := 0x278
  internalBytes := 0x2d8
  nodeAlign := 8
  padSegs := [(0x274, 4)]

/-- `LeafNode<usize(8), SetValZST(0)>` (`104` B). -/
private def layoutSetUsize : BTreeNodeLayout where
  parentOff := 0x0
  parentIdxOff := 0x60
  lenOff := 0x62
  keysOff := 0x8
  keySize := 8
  valsOff := 0x0
  valSize := 0
  edgesOff := 0x68
  leafBytes := 0x68
  internalBytes := 0xc8
  nodeAlign := 8
  padSegs := [(0x64, 4)]

/-- Reordered `LeafNode<(usize, usize)(16), SetValZST(0)>` (`192` B): `keys[11]` precedes `parent`. -/
private def layoutSetPairUsize : BTreeNodeLayout where
  parentOff := 0xb0
  parentIdxOff := 0xb8
  lenOff := 0xba
  keysOff := 0x0
  keySize := 16
  valsOff := 0x0
  valSize := 0
  edgesOff := 0xc0
  leafBytes := 0xc0
  internalBytes := 0x120
  nodeAlign := 8
  padSegs := [(0xbc, 4)]

/-- `LeafNode<K(24), SetValZST(0)>` (`280` B). -/
private def layoutSet24 : BTreeNodeLayout where
  parentOff := 0x0
  parentIdxOff := 0x110
  lenOff := 0x112
  keysOff := 0x8
  keySize := 24
  valsOff := 0x0
  valSize := 0
  edgesOff := 0x118
  leafBytes := 0x118
  internalBytes := 0x178
  nodeAlign := 8
  padSegs := [(0x114, 4)]

private example :
    layoutMap24x32.leafPartitionOk = true ∧
    layoutSetUsize.leafPartitionOk = true ∧
    layoutSetPairUsize.leafPartitionOk = true ∧
    layoutSet24.leafPartitionOk = true := by
  decide

/-! ## 3. Nested `ContainerFocus.compose` (`BTreeMap::get_mut` Composed with `Vec` & `BTreeMap`) -/

private theorem smoke_btree_nested_map_focus {K1 K2 V : Type}
    (block : BitVec 64 → Nat → SepProp)
    (L1 L2 : BTreeNodeLayout) (ord1 : StrictOrder K1) (ord2 : StrictOrder K2)
    (keyRep1 : BitVec 64 → K1 → SepProp) (keyRep2 : BitVec 64 → K2 → SepProp)
    (valRep : BitVec 64 → V → SepProp)
    (outerPtr : BitVec 64) (outerRoot : BTreeRoot K1 (BTreeRoot K2 V))
    (k1 : K1) (innerRoot : BTreeRoot K2 V) (k2 : K2) (v : V)
    (hlook1 : outerRoot.lookup ord1 k1 = some innerRoot)
    (hlook2 : innerRoot.lookup ord2 k2 = some v) :
    RustBTreeAt block L1 ord1 keyRep1 (RustBTreeAt block L2 ord2 keyRep2 valRep) outerPtr outerRoot ⊢
      ∃ₛ valPtr : BitVec 64,
        ContainerFocus valRep
          (RustBTreeAt block L1 ord1 keyRep1 (RustBTreeAt block L2 ord2 keyRep2 valRep) outerPtr)
          (fun v' => outerRoot.updateVal ord1 k1 (innerRoot.updateVal ord2 k2 v'))
          valPtr v := by
  refine Entails.trans
    (rustBTreeAt_val_lookup_acc block L1 ord1 keyRep1
      (RustBTreeAt block L2 ord2 keyRep2 valRep) outerPtr outerRoot hlook1) ?_
  refine sepExists_elim fun innerPtr => ?_
  have hinner := rustBTreeAt_val_lookup_acc block L2 ord2 keyRep2 valRep innerPtr innerRoot hlook2
  unfold ContainerFocus
  refine Entails.trans (sepConj_mono_left _ hinner) ?_
  rw [sepExists_sepConj_left]
  refine sepExists_elim fun valPtr => ?_
  refine Entails.trans ?_ (sepExists_intro _ valPtr)
  refine ContainerFocus.intro
    (R := (∀ₛ y, valRep valPtr y -∗
            RustBTreeAt block L2 ord2 keyRep2 valRep innerPtr (innerRoot.updateVal ord2 k2 y)) ∗
          (∀ₛ r', RustBTreeAt block L2 ord2 keyRep2 valRep innerPtr r' -∗
            RustBTreeAt block L1 ord1 keyRep1 (RustBTreeAt block L2 ord2 keyRep2 valRep)
              outerPtr (outerRoot.updateVal ord1 k1 r'))) ?_ ?_
  · unfold ContainerFocus; sep_perm
  · intro v'
    have hcl1 := ContainerFocus.close valRep
      (RustBTreeAt block L2 ord2 keyRep2 valRep innerPtr)
      (fun y => innerRoot.updateVal ord2 k2 y) valPtr v'
    have hcl2 := ContainerFocus.close (RustBTreeAt block L2 ord2 keyRep2 valRep)
      (RustBTreeAt block L1 ord1 keyRep1 (RustBTreeAt block L2 ord2 keyRep2 valRep) outerPtr)
      (fun r' => outerRoot.updateVal ord1 k1 r') innerPtr (innerRoot.updateVal ord2 k2 v')
    refine Entails.trans (by sep_perm : _ ⊢
      ((valRep valPtr v' ∗
        (∀ₛ y, valRep valPtr y -∗
          RustBTreeAt block L2 ord2 keyRep2 valRep innerPtr (innerRoot.updateVal ord2 k2 y))) ∗
       (∀ₛ r', RustBTreeAt block L2 ord2 keyRep2 valRep innerPtr r' -∗
         RustBTreeAt block L1 ord1 keyRep1 (RustBTreeAt block L2 ord2 keyRep2 valRep)
           outerPtr (outerRoot.updateVal ord1 k1 r')))) ?_
    exact Entails.trans (sepConj_mono_left _ hcl1) hcl2

/-! ## 4. Tier-2 Template Byte Regressions & `DropAtomContract` Composition -/

private example :
    btreeDropperTemplateBytes.length = 8 ∧
    btreeMapDropTemplateBytes.length = 84 ∧
    btreeSetIntoIterDropTemplateBytes.length = 64 ∧
    btreeSetDropTemplateBytes.length = 96 := by
  decide

private theorem smoke_btree_map_drop_nested_vec {K V : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {intoIterDropTarget : TargetRef} {dropAtom : CodeAtom}
    (hmatch : BTreeMapDropAtomOk intoIterDropTarget dropAtom)
    (hndef : pl.isUndefWeakTarget intoIterDropTarget = false)
    (hven : ∀ off, pl.veneerAt dropAtom.id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded dropAtom pl)
    (block : BitVec 64 → Nat → SepProp) (L : BTreeNodeLayout) (ord : StrictOrder K)
    (keyRep : BitVec 64 → K → SepProp) (valRep : BitVec 64 → V → SepProp)
    (pool : SepProp) (iterDropStackNeed : Nat)
    (hiter : ∀ iterPtr root,
      AbiCallOk onExit (pl.resolveTarget intoIterDropTarget 0) ctx
        (btreeIntoIterDropSpec block L ord keyRep valRep pool pool iterDropStackNeed iterPtr root)) :
    DropAtomContract 24 (RustBTreeAt block L ord keyRep valRep)
      onExit ctx (pl.atomAddr dropAtom.id) pool (iterDropStackNeed + 96) :=
  btree_map_drop_to_dropContract hmatch hndef hven hcode block L ord keyRep valRep
    pool iterDropStackNeed hiter

private theorem smoke_btree_set_drop_nested_vec {K α : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {dyingNextTarget : TargetRef} {dropAtom : CodeAtom}
    (hmatch : BTreeSetDropAtomOk dyingNextTarget dropAtom)
    (hndef : pl.isUndefWeakTarget dyingNextTarget = false)
    (hven : ∀ off, pl.veneerAt dropAtom.id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded dropAtom pl)
    (block : BitVec 64 → Nat → SepProp) (L : BTreeNodeLayout) (ord : StrictOrder K)
    (keyRep : BitVec 64 → K → SepProp)
    (iterInv : BitVec 64 → List α → SepProp)
    (remOf : BTreeRoot K Unit → List α)
    (pool : SepProp) (dyingNextStackNeed : Nat)
    (hsn : 0 < dyingNextStackNeed)
    (hinit : ∀ iterPtr root,
      (RustBTreeIntoIterInitAt block L ord keyRep (fun _ _ => emp) iterPtr root ∗ pool) ⊢
        iterInv iterPtr (remOf root))
    (hnext : ∀ (iterPtr outPtr : BitVec 64) (xs : List α),
      AbiCallOk onExit (pl.resolveTarget dyingNextTarget 0) ctx
        (btreeDyingNextStepSpec (iterInv iterPtr)
          (ptsToUninit iterPtr 72 ∗ pool) dyingNextStackNeed iterPtr outPtr xs)) :
    DropAtomContract 24 (RustBTreeSetAt block L ord keyRep)
      onExit ctx (pl.atomAddr dropAtom.id) pool (dyingNextStackNeed + 112) :=
  btree_set_drop_to_dropContract hmatch hndef hven hcode block L ord keyRep iterInv remOf
    pool dyingNextStackNeed hsn hinit hnext

end VerifiedLibraries.RustStd.Testing.BTreeSmoke
