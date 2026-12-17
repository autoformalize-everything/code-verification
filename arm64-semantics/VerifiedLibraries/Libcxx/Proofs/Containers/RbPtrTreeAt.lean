/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Logic
public import VerifiedLibraries.Libcxx.Proofs.Pure.RbPtrTree
public import VerifiedLibraries.Libcxx.Proofs.Containers.RbTreeAt
import ProofLib.Sep.Tactics

/-!
# Pointer-Labeled `std::__tree` Spatial Predicates & `CxxRbSubtreeAt` Bridge (`VerifiedLibraries.Libcxx.Proofs.Containers.RbPtrTreeAt`)

Parametric separation-logic ownership predicates for pointer-labeled red-black trees and upward
zippers over arbitrary node payload predicates `pay : BitVec 64 → α → SepProp`, bridged to
`VerifiedLibraries.Libcxx.CxxRbSubtreeAt`:
- `RbNodePay`, `RbNodeFieldsOwn`, `RbPtrTreeOwn`, `RbPtrStepOwn`, `RbPtrZipperOwn`.
- Rebalancing and removal postconditions (`RbBalPost`, `RbUnlinkedNodeOwn`, `RbRemTreePost`,
  `RbRemPost`).
- Zipper/tree unfolding, plugging, reparenting, and exclusive `.full` `ptsTo` non-aliasing lemmas.
- Bidirectional bridge `cxxRbNodePay`, `rbPtrTreeOwn_to_cxxRbSubtreeAt`,
  `cxxRbSubtreeAt_to_rbPtrTreeOwn`, `rbBalPost_to_cxxRbSubtreeAt`, and
  `rbRemTreePost_to_cxxRbSubtreeAt`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Libcxx

open Arm64 AtomSep
open VerifiedLibraries.Libcxx.Pure

/-! ## 1. Node, Subtree, & Upward-Zipper Spatial Predicates -/

/-- Node address well-formedness bundled with opaque payload ownership `pay n a`. -/
@[expose] def RbNodePay {α : Type} (pay : BitVec 64 → α → SepProp) (n : BitVec 64) (a : α) :
    SepProp :=
  ⌜RbNodeAddrWf n⌝ ∗ pay n a

/-- Exclusive ownership of a single `__tree_node_base<void*>` link header (`+0` left, `+8` right,
    `+16` parent, `+24` `is_black` byte) together with `RbNodePay pay n data`. -/
@[expose] def RbNodeFieldsOwn {α : Type} (pay : BitVec 64 → α → SepProp)
    (n lPtr rPtr parPtr : BitVec 64) (isBlack : Bool) (data : α) : SepProp :=
  ptsTo n .full (leBytes64 lPtr) ∗
  ptsTo (n + 8#64) .full (leBytes64 rPtr) ∗
  ptsTo (n + 16#64) .full (leBytes64 parPtr) ∗
  ptsTo (n + 24#64) .full [if isBlack then 1#8 else 0#8] ∗
  RbNodePay pay n data

/-- Spatial ownership of a `libc++` red-black subtree `t` whose root parent pointer is `parentPtr`. -/
@[expose] def RbPtrTreeOwn {α : Type} (pay : BitVec 64 → α → SepProp)
    (parentPtr : BitVec 64) : RbPtrTree α → SepProp
  | .empty => emp
  | .node n isBlack a l r =>
      RbNodeFieldsOwn pay n l.rootPtr r.rootPtr parentPtr isBlack a ∗
      RbPtrTreeOwn pay n l ∗
      RbPtrTreeOwn pay n r

/-- Spatial ownership of a single upward zipper step whose focused child slot holds `holePtr`. -/
@[expose] def RbPtrStepOwn {α : Type} (pay : BitVec 64 → α → SepProp)
    (parentPtr holePtr : BitVec 64) : RbPtrStep α → SepProp
  | .left p pBlack pData rSib =>
      RbNodeFieldsOwn pay p holePtr rSib.rootPtr parentPtr pBlack pData ∗
      RbPtrTreeOwn pay p rSib
  | .right p pBlack pData lSib =>
      RbNodeFieldsOwn pay p lSib.rootPtr holePtr parentPtr pBlack pData ∗
      RbPtrTreeOwn pay p lSib

/-- Spatial ownership of an entire upward zipper `zctx` from the focused hole up to `endNode`. -/
@[expose] def RbPtrZipperOwn {α : Type} (pay : BitVec 64 → α → SepProp)
    (endNode holePtr : BitVec 64) : List (RbPtrStep α) → SepProp
  | [] => emp
  | s :: rest =>
      RbPtrStepOwn pay (rbZipperPar endNode rest) holePtr s ∗
      RbPtrZipperOwn pay endNode s.nodePtr rest

/-! ## 2. Rebalancing & Removal Postconditions -/

/-- Postcondition of `__tree_balance_after_insert`: the tree has the same in-order entries as
    `refTree`, satisfies `RbInv` and `AllPtrsNe endNode`, and `[endNode] = newTree.rootPtr`. -/
@[expose] def RbBalPost {α : Type} (pay : BitVec 64 → α → SepProp)
    (endNode : BitVec 64) (refTree : RbPtrTree α) : SepProp :=
  ∃ₛ newTree : RbPtrTree α,
    ⌜newTree.toEntries = refTree.toEntries ∧
      newTree.RbInv ∧
      newTree.AllPtrsNe endNode⌝ ∗
    ptsTo endNode .full (leBytes64 newTree.rootPtr) ∗
    RbPtrTreeOwn pay endNode newTree

/-- Ownership of a single unlinked `__tree_node_base` header (with arbitrary link/color bytes)
    together with its intact `RbNodePay pay z zData`. -/
@[expose] def RbUnlinkedNodeOwn {α : Type} (pay : BitVec 64 → α → SepProp)
    (z : BitVec 64) (zData : α) : SepProp :=
  ∃ₛ (lOut rOut parOut : BitVec 64) (bOut : Bool),
    RbNodeFieldsOwn pay z lOut rOut parOut bOut zData

/-- Remaining-tree postcondition of `__tree_remove` (framed separately from the unlinked node `z`). -/
@[expose] def RbRemTreePost {α : Type} (pay : BitVec 64 → α → SepProp)
    (endNode : BitVec 64) (remEntries : List (BitVec 64 × α)) : SepProp :=
  ∃ₛ newTree : RbPtrTree α,
    ⌜newTree.toEntries = remEntries ∧
      newTree.RbInv ∧
      newTree.AllPtrsNe endNode⌝ ∗
    ptsTo endNode .full (leBytes64 newTree.rootPtr) ∗
    RbPtrTreeOwn pay endNode newTree

/-- Full postcondition of `__tree_remove(root, z)`: unlinked node `z` plus rebalanced remaining tree. -/
@[expose] def RbRemPost {α : Type} (pay : BitVec 64 → α → SepProp)
    (endNode z : BitVec 64) (zData : α) (remEntries : List (BitVec 64 × α)) : SepProp :=
  RbUnlinkedNodeOwn pay z zData ∗ RbRemTreePost pay endNode remEntries

theorem rbUnlinkedNodeOwn_intro {α : Type} (pay : BitVec 64 → α → SepProp)
    (z lOut rOut parOut : BitVec 64) (bOut : Bool) (zData : α) :
    RbNodeFieldsOwn pay z lOut rOut parOut bOut zData ⊢ RbUnlinkedNodeOwn pay z zData :=
  Entails.trans
    (sepExists_intro (fun (b : Bool) => RbNodeFieldsOwn pay z lOut rOut parOut b zData) bOut)
    (Entails.trans
      (sepExists_intro (fun (par : BitVec 64) =>
        ∃ₛ (b : Bool), RbNodeFieldsOwn pay z lOut rOut par b zData) parOut)
      (Entails.trans
        (sepExists_intro (fun (r : BitVec 64) =>
          ∃ₛ (par : BitVec 64) (b : Bool), RbNodeFieldsOwn pay z lOut r par b zData) rOut)
        (sepExists_intro (fun (l : BitVec 64) =>
          ∃ₛ (r par : BitVec 64) (b : Bool), RbNodeFieldsOwn pay z l r par b zData) lOut)))

/-! ## 3. Structural Unfolding, Plugging, & Reparenting Lemmas -/

theorem rbPtrTreeOwn_node_eq {α : Type} (pay : BitVec 64 → α → SepProp)
    (par n : BitVec 64) (b : Bool) (a : α) (l r : RbPtrTree α) :
    RbPtrTreeOwn pay par (.node n b a l r) =
      (RbNodeFieldsOwn pay n l.rootPtr r.rootPtr par b a ∗
        RbPtrTreeOwn pay n l ∗ RbPtrTreeOwn pay n r) :=
  rfl

theorem rbPtrStepOwn_left_eq {α : Type} (pay : BitVec 64 → α → SepProp)
    (pPar holePtr p : BitVec 64) (b : Bool) (a : α) (r : RbPtrTree α) :
    RbPtrStepOwn pay pPar holePtr (.left p b a r) =
      (RbNodeFieldsOwn pay p holePtr r.rootPtr pPar b a ∗ RbPtrTreeOwn pay p r) :=
  rfl

theorem rbPtrStepOwn_right_eq {α : Type} (pay : BitVec 64 → α → SepProp)
    (pPar holePtr p : BitVec 64) (b : Bool) (a : α) (l : RbPtrTree α) :
    RbPtrStepOwn pay pPar holePtr (.right p b a l) =
      (RbNodeFieldsOwn pay p l.rootPtr holePtr pPar b a ∗ RbPtrTreeOwn pay p l) :=
  rfl

theorem rbPtrStepOwn_eq_fields {α : Type} (pay : BitVec 64 → α → SepProp)
    (pPar holePtr : BitVec 64) (s : RbPtrStep α) :
    RbPtrStepOwn pay pPar holePtr s =
      (RbNodeFieldsOwn pay s.nodePtr (s.lPtr holePtr) (s.rPtr holePtr) pPar s.isBlack s.data ∗
        RbPtrTreeOwn pay s.nodePtr s.sib) := by
  cases s <;> rfl

theorem rbPtrStepOwn_plug_eq {α : Type} (pay : BitVec 64 → α → SepProp)
    (pPar : BitVec 64) (s : RbPtrStep α) (sub : RbPtrTree α) :
    RbPtrTreeOwn pay pPar (s.plug sub) =
      (RbPtrStepOwn pay pPar sub.rootPtr s ∗ RbPtrTreeOwn pay s.nodePtr sub) := by
  cases s with
  | left p b a r =>
    dsimp only [RbPtrStep.plug, RbPtrStep.nodePtr, RbPtrTreeOwn, RbPtrStepOwn]
    apply Entails.antisymm <;> sep_perm
  | right p b a l =>
    dsimp only [RbPtrStep.plug, RbPtrStep.nodePtr, RbPtrTreeOwn, RbPtrStepOwn]
    apply Entails.antisymm <;> sep_perm

theorem rbPtrZipperOwn_plug_eq {α : Type} (pay : BitVec 64 → α → SepProp)
    (endNode : BitVec 64) :
    ∀ (zctx : List (RbPtrStep α)) (sub : RbPtrTree α),
      RbPtrTreeOwn pay endNode (rbPlugZipper zctx sub) =
        (RbPtrZipperOwn pay endNode sub.rootPtr zctx ∗
          RbPtrTreeOwn pay (rbZipperPar endNode zctx) sub)
  | [], sub => by
    dsimp only [rbPlugZipper, RbPtrZipperOwn, rbZipperPar]
    apply Entails.antisymm <;> sep_perm
  | s :: rest, sub => by
    dsimp only [rbPlugZipper, RbPtrZipperOwn, rbZipperPar]
    rw [rbPtrZipperOwn_plug_eq pay endNode rest (s.plug sub)]
    have hsRoot : (s.plug sub).rootPtr = s.nodePtr := by cases s <;> rfl
    rw [hsRoot, rbPtrStepOwn_plug_eq pay (rbZipperPar endNode rest) s sub]
    apply Entails.antisymm <;> sep_perm

theorem rbPtrTreeOwn_reparent_empty {α : Type} (pay : BitVec 64 → α → SepProp)
    (p1 p2 : BitVec 64) :
    RbPtrTreeOwn pay p1 (RbPtrTree.empty : RbPtrTree α) = RbPtrTreeOwn pay p2 .empty :=
  rfl

/-! ## 4. Exclusive `.full` `ptsTo` Non-Aliasing & Address Well-Formedness Lemmas -/

/-- Two exclusive `.full` `ptsTo` slices of positive byte length cannot share the same base address. -/
theorem entails_ptsTo_full_ne {p1 p2 : BitVec 64} {bs1 bs2 : List (BitVec 8)} {P Q : SepProp}
    (h1 : 0 < bs1.length) (h2 : 0 < bs2.length)
    (hcarve : P ⊢ ptsTo p1 .full bs1 ∗ ptsTo p2 .full bs2)
    (hk : p1 ≠ p2 → P ⊢ Q) :
    P ⊢ Q := by
  by_cases hne : p1 = p2
  · subst hne
    exact Entails.trans (Entails.trans hcarve (ptsTo_disjoint_full h1 h2)) (pure_elim False.elim)
  · exact hk hne

/-- Extract `RbNodeAddrWf n` (including `n ≠ 0#64`) from `RbNodePay pay n a` inside any `Entails` goal. -/
theorem entails_rbNodeAddrWf {α : Type} {pay : BitVec 64 → α → SepProp}
    {n : BitVec 64} {a : α} {R Q : SepProp}
    (hk : RbNodeAddrWf n → (RbNodePay pay n a ∗ R) ⊢ Q) :
    (RbNodePay pay n a ∗ R) ⊢ Q := by
  refine Entails.trans (Q := (⌜RbNodeAddrWf n⌝ ∗ (RbNodePay pay n a ∗ R))) ?_
    (pure_sepConj_elim_left hk)
  unfold RbNodePay
  refine Entails.trans (Q := ⌜RbNodeAddrWf n⌝ ∗ (pay n a ∗ R)) (by sep_perm) ?_
  refine pure_sepConj_elim_left fun hwf => ?_
  exact pure_sepConj_intro_left hwf
    (Entails.trans (pure_sepConj_intro_left hwf (Entails.refl _)) (by sep_perm))

theorem rbNodeFieldsOwn_ptsTo8 {α : Type} {pay : BitVec 64 → α → SepProp}
    {n lPtr rPtr parPtr : BitVec 64} {isBlack : Bool} {a : α} :
    RbNodeFieldsOwn pay n lPtr rPtr parPtr isBlack a ⊢
      ptsTo n .full (leBytes64 lPtr) := by
  unfold RbNodeFieldsOwn
  exact sepConj_elim_left _ _

theorem rbNodeFieldsOwn_addrWf {α : Type} {pay : BitVec 64 → α → SepProp}
    {n lPtr rPtr parPtr : BitVec 64} {isBlack : Bool} {a : α} {R Q : SepProp}
    (hk : RbNodeAddrWf n → (RbNodeFieldsOwn pay n lPtr rPtr parPtr isBlack a ∗ R) ⊢ Q) :
    (RbNodeFieldsOwn pay n lPtr rPtr parPtr isBlack a ∗ R) ⊢ Q := by
  refine Entails.trans (Q := RbNodePay pay n a ∗
      (ptsTo n .full (leBytes64 lPtr) ∗ ptsTo (n + 8#64) .full (leBytes64 rPtr) ∗
       ptsTo (n + 16#64) .full (leBytes64 parPtr) ∗
       ptsTo (n + 24#64) .full [if isBlack then 1#8 else 0#8] ∗ R))
    (by unfold RbNodeFieldsOwn; sep_perm) ?_
  refine entails_rbNodeAddrWf fun hwf => ?_
  exact Entails.trans (by unfold RbNodeFieldsOwn; sep_perm) (hk hwf)

theorem rbPtrStepOwn_ptsTo8 {α : Type} {pay : BitVec 64 → α → SepProp}
    {pPar holePtr : BitVec 64} {s : RbPtrStep α} :
    RbPtrStepOwn pay pPar holePtr s ⊢
      ∃ₛ w : BitVec 64, ptsTo s.nodePtr .full (leBytes64 w) := by
  cases s with
  | left p pBlack pData rSib =>
    dsimp only [RbPtrStep.nodePtr, RbPtrStepOwn]
    exact Entails.trans (sepConj_elim_left _ _)
      (Entails.trans rbNodeFieldsOwn_ptsTo8
        (sepExists_intro (fun w => ptsTo p .full (leBytes64 w)) holePtr))
  | right p pBlack pData lSib =>
    dsimp only [RbPtrStep.nodePtr, RbPtrStepOwn]
    exact Entails.trans (sepConj_elim_left _ _)
      (Entails.trans rbNodeFieldsOwn_ptsTo8
        (sepExists_intro (fun w => ptsTo p .full (leBytes64 w)) lSib.rootPtr))

theorem rbPtrZipper_cons_root_ptsTo8 {α : Type} (pay : BitVec 64 → α → SepProp)
    (endNode : BitVec 64) :
    ∀ (holePtr : BitVec 64) (s1 : RbPtrStep α) (rest : List (RbPtrStep α)),
      RbPtrZipperOwn pay endNode holePtr (s1 :: rest) ⊢
        ∃ₛ w : BitVec 64, ptsTo (rbZipperRootPtr holePtr (s1 :: rest)) .full (leBytes64 w)
  | holePtr, s1, [] => by
    dsimp only [RbPtrZipperOwn, rbZipperRootPtr]
    exact Entails.trans (sepConj_elim_left _ _) rbPtrStepOwn_ptsTo8
  | holePtr, s1, s2 :: rest => by
    dsimp only [RbPtrZipperOwn, rbZipperRootPtr]
    exact Entails.trans (sepConj_elim_right _ _)
      (rbPtrZipper_cons_root_ptsTo8 pay endNode s1.nodePtr s2 rest)

/-- Extract `p ≠ n` when `P` separates `ptsTo p .full (leBytes64 w)` from a non-empty subtree
    `RbPtrTreeOwn pay par (.node n b a l r)`. -/
theorem entails_ne_node_root {α : Type} {pay : BitVec 64 → α → SepProp}
    {p par w n : BitVec 64} {b : Bool} {a : α} {l r : RbPtrTree α} {P Q : SepProp}
    (hcarve : P ⊢ ptsTo p .full (leBytes64 w) ∗ RbPtrTreeOwn pay par (.node n b a l r))
    (hk : p ≠ n → P ⊢ Q) :
    P ⊢ Q := by
  refine entails_ptsTo_full_ne (p1 := p) (p2 := n)
    (bs1 := leBytes64 w) (bs2 := leBytes64 l.rootPtr) (by simp) (by simp) ?_ hk
  refine Entails.trans hcarve (sepConj_mono (Entails.refl _) ?_)
  dsimp only [RbPtrTreeOwn]
  exact Entails.trans (sepConj_elim_left _ _) rbNodeFieldsOwn_ptsTo8

/-- Any pointer `p` with exclusive 8-byte ownership is distinct from the root of any disjoint
    non-empty upward zipper `s1 :: rest`. -/
theorem entails_ne_zipper_rootPtr {α : Type} {pay : BitVec 64 → α → SepProp}
    {p endNode holePtr w : BitVec 64} {s1 : RbPtrStep α} {rest : List (RbPtrStep α)}
    {P Q : SepProp}
    (hcarve : P ⊢ ptsTo p .full (leBytes64 w) ∗ RbPtrZipperOwn pay endNode holePtr (s1 :: rest))
    (hk : ∀ h' : BitVec 64, p ≠ rbZipperRootPtr h' (s1 :: rest) → P ⊢ Q) :
    P ⊢ Q := by
  by_cases heq : p = rbZipperRootPtr holePtr (s1 :: rest)
  · have hfalse : P ⊢ ⌜False⌝ := by
      refine Entails.trans hcarve ?_
      refine Entails.trans (sepConj_mono (Entails.refl _)
        (rbPtrZipper_cons_root_ptsTo8 pay endNode holePtr s1 rest)) ?_
      rw [sepExists_sepConj_right]
      refine sepExists_elim fun wRoot => ?_
      rw [← heq]
      exact ptsTo_disjoint_full (by simp) (by simp)
    exact Entails.trans hfalse (pure_elim False.elim)
  · exact hk holePtr heq

/-! ## 5. Bidirectional Bridge to `VerifiedLibraries.Libcxx.CxxRbSubtreeAt` -/

/-- Payload predicate instantiating `RbPtrTreeOwn` to match `VerifiedLibraries.Libcxx.CxxRbSubtreeAt`. -/
@[expose] def cxxRbNodePay {K V : Type} (valOff : Nat) (nodeBlock : BitVec 64 → SepProp)
    (kvRep : BitVec 64 → K → V → SepProp) (nodePtr : BitVec 64) (kv : K × V) : SepProp :=
  (∃ₛ pad : List (BitVec 8), ⌜pad.length = 7⌝ ∗ ptsTo (nodePtr + 25#64) .full pad) ∗
  kvRep (nodePtr + BitVec.ofNat 64 valOff) kv.1 kv.2 ∗
  nodeBlock nodePtr

/-- Any pointer-labeled tree `RbPtrTreeOwn` with `cxxRbNodePay` entails `CxxRbSubtreeAt` on
    `t.toPureTree`. -/
theorem rbPtrTreeOwn_to_cxxRbSubtreeAt {K V : Type} (valOff : Nat)
    (nodeBlock : BitVec 64 → SepProp) (kvRep : BitVec 64 → K → V → SepProp) :
    ∀ (parentPtr : BitVec 64) (t : RbPtrTree (K × V)),
      RbPtrTreeOwn (cxxRbNodePay valOff nodeBlock kvRep) parentPtr t ⊢
        CxxRbSubtreeAt valOff nodeBlock kvRep parentPtr t.rootPtr t.toPureTree
  | parentPtr, .empty => by
    dsimp only [RbPtrTreeOwn, RbPtrTree.rootPtr, RbPtrTree.toPureTree, CxxRbSubtreeAt]
    exact pure_intro rfl
  | parentPtr, .node n isBlack kv l r => by
    dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbNodePay, cxxRbNodePay, RbPtrTree.rootPtr,
      RbPtrTree.toPureTree, CxxRbSubtreeAt, CxxRbNodeHdrAt, ptsToU64, ptsToU8]
    have hbyte : Pure.isBlackByte (if isBlack then .black else .red) =
        if isBlack then 1#8 else 0#8 := by cases isBlack <;> simp
    rw [hbyte]
    have hpull :
        ((ptsTo n .full (leBytes64 l.rootPtr) ∗
          ptsTo (n + 8#64) .full (leBytes64 r.rootPtr) ∗
          ptsTo (n + 16#64) .full (leBytes64 parentPtr) ∗
          ptsTo (n + 24#64) .full [if isBlack then 1#8 else 0#8] ∗
          (⌜RbNodeAddrWf n⌝ ∗
            (∃ₛ pad : List (BitVec 8), ⌜pad.length = 7⌝ ∗ ptsTo (n + 25#64) .full pad) ∗
            kvRep (n + BitVec.ofNat 64 valOff) kv.1 kv.2 ∗
            nodeBlock n)) ∗
          RbPtrTreeOwn (cxxRbNodePay valOff nodeBlock kvRep) n l ∗
          RbPtrTreeOwn (cxxRbNodePay valOff nodeBlock kvRep) n r) ⊢
        (⌜RbNodeAddrWf n⌝ ∗
          (ptsTo n .full (leBytes64 l.rootPtr) ∗
            ptsTo (n + 8#64) .full (leBytes64 r.rootPtr) ∗
            ptsTo (n + 16#64) .full (leBytes64 parentPtr) ∗
            ptsTo (n + 24#64) .full [if isBlack then 1#8 else 0#8] ∗
            (∃ₛ pad : List (BitVec 8), ⌜pad.length = 7⌝ ∗ ptsTo (n + 25#64) .full pad) ∗
            kvRep (n + BitVec.ofNat 64 valOff) kv.1 kv.2 ∗
            nodeBlock n ∗
            RbPtrTreeOwn (cxxRbNodePay valOff nodeBlock kvRep) n l ∗
            RbPtrTreeOwn (cxxRbNodePay valOff nodeBlock kvRep) n r)) := by
      sep_perm
    refine Entails.trans hpull (pure_sepConj_elim_left fun hwf => ?_)
    refine pure_sepConj_intro_left hwf.1 ?_
    refine Entails.trans ?_ (sepExists_intro _ l.rootPtr)
    refine Entails.trans ?_ (sepExists_intro _ r.rootPtr)
    have hl := rbPtrTreeOwn_to_cxxRbSubtreeAt valOff nodeBlock kvRep n l
    have hr := rbPtrTreeOwn_to_cxxRbSubtreeAt valOff nodeBlock kvRep n r
    refine Entails.trans ?_
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono hl hr))))
    have hwf' : n ≠ 0#64 ∧ n.toNat % 8 = 0 ∧ n.toNat + NODE_HEADER_SIZE ≤ 2 ^ 64 := hwf
    refine Entails.trans (pure_sepConj_intro_left hwf' Entails.rfl) ?_
    sep_perm

/-- Unpack `VerifiedLibraries.Libcxx.CxxRbSubtreeAt` into an existential pointer-labeled tree
    `RbPtrTreeOwn (cxxRbNodePay ...)` with matching `rootPtr` and `toPureTree`. -/
theorem cxxRbSubtreeAt_to_rbPtrTreeOwn {K V : Type} (valOff : Nat)
    (nodeBlock : BitVec 64 → SepProp) (kvRep : BitVec 64 → K → V → SepProp) :
    ∀ (parentPtr rootPtr : BitVec 64) (pt : Pure.RbTree K V),
      CxxRbSubtreeAt valOff nodeBlock kvRep parentPtr rootPtr pt ⊢
        ∃ₛ t : RbPtrTree (K × V),
          ⌜t.rootPtr = rootPtr ∧ t.toPureTree = pt⌝ ∗
          RbPtrTreeOwn (cxxRbNodePay valOff nodeBlock kvRep) parentPtr t
  | parentPtr, rootPtr, .nil => by
    dsimp only [CxxRbSubtreeAt]
    refine pure_elim fun hr => ?_
    refine Entails.trans ?_ (sepExists_intro _ RbPtrTree.empty)
    exact pure_sepConj_intro_left ⟨hr.symm, rfl⟩ Entails.rfl
  | parentPtr, rootPtr, .node c l k v r => by
    dsimp only [CxxRbSubtreeAt]
    refine pure_sepConj_elim_left fun _ => ?_
    refine sepExists_elim fun lPtr => sepExists_elim fun rPtr => ?_
    have ihl := cxxRbSubtreeAt_to_rbPtrTreeOwn valOff nodeBlock kvRep rootPtr lPtr l
    have ihr := cxxRbSubtreeAt_to_rbPtrTreeOwn valOff nodeBlock kvRep rootPtr rPtr r
    refine Entails.trans
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono ihl ihr)))) ?_
    rw [sepExists_sepConj_left, sepExists_sepConj_right, sepExists_sepConj_right,
        sepExists_sepConj_right]
    refine sepExists_elim fun tl => ?_
    rw [sepExists_sepConj_right, sepExists_sepConj_right, sepExists_sepConj_right,
        sepExists_sepConj_right]
    refine sepExists_elim fun tr => ?_
    dsimp only [CxxRbNodeHdrAt, ptsToU64, ptsToU8]
    have hpull :
        ((⌜rootPtr ≠ 0#64 ∧ rootPtr.toNat % 8 = 0 ∧
            rootPtr.toNat + NODE_HEADER_SIZE ≤ 2 ^ 64⌝ ∗
          ptsTo rootPtr .full (leBytes64 lPtr) ∗
          ptsTo (rootPtr + 8#64) .full (leBytes64 rPtr) ∗
          ptsTo (rootPtr + 16#64) .full (leBytes64 parentPtr) ∗
          ptsTo (rootPtr + 24#64) .full [Pure.isBlackByte c] ∗
          (∃ₛ pad : List (BitVec 8), ⌜pad.length = 7⌝ ∗ ptsTo (rootPtr + 25#64) .full pad)) ∗
          kvRep (rootPtr + BitVec.ofNat 64 valOff) k v ∗
          nodeBlock rootPtr ∗
          ((⌜tl.rootPtr = lPtr ∧ tl.toPureTree = l⌝ ∗
            RbPtrTreeOwn (cxxRbNodePay valOff nodeBlock kvRep) rootPtr tl) ∗
           (⌜tr.rootPtr = rPtr ∧ tr.toPureTree = r⌝ ∗
            RbPtrTreeOwn (cxxRbNodePay valOff nodeBlock kvRep) rootPtr tr))) ⊢
        (⌜(rootPtr ≠ 0#64 ∧ rootPtr.toNat % 8 = 0 ∧
            rootPtr.toNat + NODE_HEADER_SIZE ≤ 2 ^ 64)⌝ ∗
          ⌜tl.rootPtr = lPtr ∧ tl.toPureTree = l⌝ ∗
          ⌜tr.rootPtr = rPtr ∧ tr.toPureTree = r⌝ ∗
          (ptsTo rootPtr .full (leBytes64 lPtr) ∗
            ptsTo (rootPtr + 8#64) .full (leBytes64 rPtr) ∗
            ptsTo (rootPtr + 16#64) .full (leBytes64 parentPtr) ∗
            ptsTo (rootPtr + 24#64) .full [Pure.isBlackByte c] ∗
            (∃ₛ pad : List (BitVec 8), ⌜pad.length = 7⌝ ∗ ptsTo (rootPtr + 25#64) .full pad) ∗
            kvRep (rootPtr + BitVec.ofNat 64 valOff) k v ∗
            nodeBlock rootPtr ∗
            RbPtrTreeOwn (cxxRbNodePay valOff nodeBlock kvRep) rootPtr tl ∗
            RbPtrTreeOwn (cxxRbNodePay valOff nodeBlock kvRep) rootPtr tr)) := by
      sep_perm
    refine Entails.trans hpull ?_
    refine pure_sepConj_elim_left fun hwf =>
      pure_sepConj_elim_left fun ⟨hlp, hlt⟩ =>
      pure_sepConj_elim_left fun ⟨hrp, hrt⟩ => ?_
    let isB : Bool := match c with | .black => true | .red => false
    let t := RbPtrTree.node rootPtr isB (k, v) tl tr
    have hc : (if isB then RBColor.black else .red) = c := by
      cases c <;> rfl
    have hbyte : Pure.isBlackByte c = if isB then 1#8 else 0#8 := by
      cases c <;> simp [isB]
    refine Entails.trans ?_ (sepExists_intro _ t)
    refine pure_sepConj_intro_left ⟨rfl, by simp [t, RbPtrTree.toPureTree, hc, hlt, hrt]⟩ ?_
    dsimp only [t, RbPtrTreeOwn, RbNodeFieldsOwn, RbNodePay, cxxRbNodePay]
    rw [hlp, hrp, ← hbyte]
    refine Entails.trans (pure_sepConj_intro_left hwf Entails.rfl) ?_
    sep_perm

/-- Convert `RbBalPost` instantiated with `cxxRbNodePay` directly into a `CxxRbSubtreeAt` witness
    preserving `RbTree.RbInv` and `toList`. -/
theorem rbBalPost_to_cxxRbSubtreeAt {K V : Type} (valOff : Nat)
    (nodeBlock : BitVec 64 → SepProp) (kvRep : BitVec 64 → K → V → SepProp)
    (endNode : BitVec 64) (refTree : RbPtrTree (K × V)) :
    RbBalPost (cxxRbNodePay valOff nodeBlock kvRep) endNode refTree ⊢
      ∃ₛ (rootPtr : BitVec 64) (pt : Pure.RbTree K V),
        ⌜pt.toList = refTree.toEntries.map Prod.snd ∧ Pure.RbTree.RbInv pt⌝ ∗
        ptsTo endNode .full (leBytes64 rootPtr) ∗
        CxxRbSubtreeAt valOff nodeBlock kvRep endNode rootPtr pt := by
  unfold RbBalPost
  refine sepExists_elim fun newTree => pure_sepConj_elim_left fun ⟨hent, hrb, _⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro _ newTree.rootPtr)
  refine Entails.trans ?_ (sepExists_intro _ newTree.toPureTree)
  refine pure_sepConj_intro_left
    ⟨by rw [RbPtrTree.toPureTree_toList, hent], RbPtrTree.toPureTree_rbInv hrb⟩ ?_
  exact sepConj_mono (Entails.refl _) (rbPtrTreeOwn_to_cxxRbSubtreeAt valOff nodeBlock kvRep endNode newTree)

/-- Convert `RbRemTreePost` instantiated with `cxxRbNodePay` directly into a `CxxRbSubtreeAt`
    witness preserving `RbTree.RbInv` and `toList`. -/
theorem rbRemTreePost_to_cxxRbSubtreeAt {K V : Type} (valOff : Nat)
    (nodeBlock : BitVec 64 → SepProp) (kvRep : BitVec 64 → K → V → SepProp)
    (endNode : BitVec 64) (remEntries : List (BitVec 64 × (K × V))) :
    RbRemTreePost (cxxRbNodePay valOff nodeBlock kvRep) endNode remEntries ⊢
      ∃ₛ (rootPtr : BitVec 64) (pt : Pure.RbTree K V),
        ⌜pt.toList = remEntries.map Prod.snd ∧ Pure.RbTree.RbInv pt⌝ ∗
        ptsTo endNode .full (leBytes64 rootPtr) ∗
        CxxRbSubtreeAt valOff nodeBlock kvRep endNode rootPtr pt := by
  unfold RbRemTreePost
  refine sepExists_elim fun newTree => pure_sepConj_elim_left fun ⟨hent, hrb, _⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro _ newTree.rootPtr)
  refine Entails.trans ?_ (sepExists_intro _ newTree.toPureTree)
  refine pure_sepConj_intro_left
    ⟨by rw [RbPtrTree.toPureTree_toList, hent], RbPtrTree.toPureTree_rbInv hrb⟩ ?_
  exact sepConj_mono (Entails.refl _) (rbPtrTreeOwn_to_cxxRbSubtreeAt valOff nodeBlock kvRep endNode newTree)

end VerifiedLibraries.Libcxx

end
