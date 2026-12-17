/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Pure
public import VerifiedLibraries.Libcxx.Proofs.Pure.RbTree

/-!
# Pure Pointer-Labeled Red-Black Tree & Zipper Model (`VerifiedLibraries.Libcxx.Proofs.Pure.RbPtrTree`)

ISA-free pointer-labeled red-black tree `RbPtrTree α` and upward zipper `List (RbPtrStep α)`
for verifying LLVM `libc++` `std::__1::__tree_balance_after_insert` and `std::__1::__tree_remove`,
parameterized over opaque per-node payload data `α` and bridged to `VerifiedLibraries.Libcxx.Pure.RbTree`:
- Address well-formedness (`RbNodeAddrWf`, `RbEndNodeWf`).
- Pointer-labeled tree `RbPtrTree α` (`rootPtr`, `isBlackRoot`, `size`, `toEntries`, `ColorWf`,
  `blackHeight?`, `RbInv`, `AllPtrsNe`, `leftmostPtr`, `toPureTree`).
- Upward zipper `RbPtrStep α` (`rbPlugZipper`, `rbZipperPar`, `rbZipperRootPtr`, `rbPlugEntries`,
  `RbZipperColorWf`, `RbZipperBh`, `RbZipperCompat`, `RbZipperAllLeft`).
- Pure invariant preservation lemmas for insertion rebalancing, arbitrary-node removal, and
  leftmost-node removal, plus `toPureTree` correspondence lemmas (`toPureTree_toList`,
  `toPureTree_size`, `toPureTree_isBlackRoot`, `toPureTree_rbInv`).

Imports **only** `ProofLib.Pure` and `VerifiedLibraries.Libcxx.Proofs.Pure.RbTree`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Libcxx.Pure

/-! ## 1. Address Well-Formedness & Pointer-Labeled Tree Definitions -/

/-- Well-formedness of a 32-byte `libc++` `__tree_node_base<void*>` header address. -/
@[expose] def RbNodeAddrWf (n : BitVec 64) : Prop :=
  n ≠ 0#64 ∧ n.toNat % 8 = 0 ∧ n.toNat + NODE_HEADER_SIZE ≤ 2 ^ 64

/-- Well-formedness of the 8-byte `__end_node_.__left_` root-pointer slot. -/
@[expose] def RbEndNodeWf (endNode : BitVec 64) : Prop :=
  endNode ≠ 0#64 ∧ endNode.toNat % 8 = 0 ∧ endNode.toNat + 8 ≤ 2 ^ 64

/-- Pointer-labeled red-black tree carrying opaque per-node payload `α`. -/
inductive RbPtrTree (α : Type) where
  | empty
  | node (addr : BitVec 64) (isBlack : Bool) (data : α)
      (left : RbPtrTree α) (right : RbPtrTree α)

/-- Single upward zipper step focusing on either the left or right child of a node. -/
inductive RbPtrStep (α : Type) where
  | left (p : BitVec 64) (pBlack : Bool) (pData : α) (rSib : RbPtrTree α)
  | right (p : BitVec 64) (pBlack : Bool) (pData : α) (lSib : RbPtrTree α)

namespace RbPtrTree

@[expose] def rootPtr {α : Type} : RbPtrTree α → BitVec 64
  | .empty => 0#64
  | .node n _ _ _ _ => n

@[expose] def isBlackRoot {α : Type} : RbPtrTree α → Bool
  | .empty => true
  | .node _ b _ _ _ => b

@[expose] def size {α : Type} : RbPtrTree α → Nat
  | .empty => 0
  | .node _ _ _ l r => l.size + 1 + r.size

@[expose] def toEntries {α : Type} : RbPtrTree α → List (BitVec 64 × α)
  | .empty => []
  | .node n _ a l r => l.toEntries ++ [(n, a)] ++ r.toEntries

@[expose] def ColorWf {α : Type} : RbPtrTree α → Prop
  | .empty => True
  | .node _ isBlack _ l r =>
      (isBlack = false → l.isBlackRoot = true ∧ r.isBlackRoot = true) ∧
      l.ColorWf ∧ r.ColorWf

@[expose] def blackHeight? {α : Type} : RbPtrTree α → Option Nat
  | .empty => some 0
  | .node _ isBlack _ l r =>
      match l.blackHeight?, r.blackHeight? with
      | some bl, some br =>
          if bl == br then some (bl + if isBlack then 1 else 0) else none
      | _, _ => none

@[expose] def RbInv {α : Type} (t : RbPtrTree α) : Prop :=
  t.isBlackRoot = true ∧ t.ColorWf ∧ t.blackHeight?.isSome = true

theorem rbInv_init {α : Type} : (RbPtrTree.empty : RbPtrTree α).RbInv :=
  ⟨rfl, trivial, rfl⟩

@[expose] def AllPtrsNe {α : Type} (addr : BitVec 64) : RbPtrTree α → Prop
  | .empty => True
  | .node n _ _ l r => n ≠ addr ∧ l.AllPtrsNe addr ∧ r.AllPtrsNe addr

/-- Leftmost node pointer in `t`, or `endNode` when `t` is empty (matching `std::__tree::__begin_node_`). -/
@[expose] def leftmostPtr {α : Type} (endNode : BitVec 64) : RbPtrTree α → BitVec 64
  | .empty => endNode
  | .node n _ _ .empty _ => n
  | .node _ _ _ l _ => l.leftmostPtr endNode

/-- Forget node pointers to obtain `VerifiedLibraries.Libcxx.Pure.RbTree K V`. -/
@[expose] def toPureTree {K V : Type} : RbPtrTree (K × V) → RbTree K V
  | .empty => .nil
  | .node _ isBlack kv l r =>
      .node (if isBlack then .black else .red) l.toPureTree kv.1 kv.2 r.toPureTree

@[simp] theorem rootPtr_empty {α : Type} : (RbPtrTree.empty : RbPtrTree α).rootPtr = 0#64 := rfl
@[simp] theorem rootPtr_node {α : Type} (n : BitVec 64) (b : Bool) (a : α) (l r : RbPtrTree α) :
    (RbPtrTree.node n b a l r).rootPtr = n := rfl
@[simp] theorem isBlackRoot_empty {α : Type} : (RbPtrTree.empty : RbPtrTree α).isBlackRoot = true := rfl
@[simp] theorem isBlackRoot_node {α : Type} (n : BitVec 64) (b : Bool) (a : α) (l r : RbPtrTree α) :
    (RbPtrTree.node n b a l r).isBlackRoot = b := rfl
@[simp] theorem toEntries_empty {α : Type} : (RbPtrTree.empty : RbPtrTree α).toEntries = [] := rfl
@[simp] theorem toEntries_node {α : Type} (n : BitVec 64) (b : Bool) (a : α) (l r : RbPtrTree α) :
    (RbPtrTree.node n b a l r).toEntries = l.toEntries ++ [(n, a)] ++ r.toEntries := rfl
@[simp] theorem blackHeight?_empty {α : Type} : (RbPtrTree.empty : RbPtrTree α).blackHeight? = some 0 := rfl

theorem size_eq_toEntries_length {α : Type} :
    ∀ (t : RbPtrTree α), t.size = t.toEntries.length
  | .empty => rfl
  | .node _ _ _ l r => by
    simp only [size, toEntries, List.length_append, List.length_singleton,
      size_eq_toEntries_length l, size_eq_toEntries_length r]

theorem blackHeight?_node_of_eq {α : Type} {n : BitVec 64} (isBlack : Bool) {a : α}
    {l r : RbPtrTree α} {bh : Nat}
    (hl : l.blackHeight? = some bh) (hr : r.blackHeight? = some bh) :
    (RbPtrTree.node n isBlack a l r).blackHeight? = some (bh + if isBlack then 1 else 0) := by
  simp [blackHeight?, hl, hr]

theorem allPtrsNe_iff_toEntries {α : Type} (addr : BitVec 64) :
    ∀ (t : RbPtrTree α), t.AllPtrsNe addr ↔ ∀ e ∈ t.toEntries, e.1 ≠ addr
  | .empty => by simp [AllPtrsNe, toEntries]
  | .node n b a l r => by
    simp only [AllPtrsNe, toEntries, List.mem_append, List.mem_singleton,
      allPtrsNe_iff_toEntries addr l, allPtrsNe_iff_toEntries addr r]
    constructor
    · rintro ⟨hn, hl, hr⟩ e ((he | rfl) | he)
      · exact hl e he
      · exact hn
      · exact hr e he
    · intro hall
      exact ⟨hall (n, a) (Or.inl (Or.inr rfl)),
        fun e he => hall e (Or.inl (Or.inl he)),
        fun e he => hall e (Or.inr he)⟩

theorem allPtrsNe_of_toEntries_eq {α : Type} {addr : BitVec 64} {t1 t2 : RbPtrTree α}
    (heq : t1.toEntries = t2.toEntries) (h1 : t1.AllPtrsNe addr) :
    t2.AllPtrsNe addr := by
  rw [allPtrsNe_iff_toEntries] at h1 ⊢
  rwa [← heq]

theorem allPtrsNe_of_subset {α : Type} {addr : BitVec 64} {t : RbPtrTree α}
    {es : List (BitVec 64 × α)} (heq : t.toEntries = es)
    (hall : ∀ e ∈ es, e.1 ≠ addr) :
    t.AllPtrsNe addr := by
  rw [allPtrsNe_iff_toEntries, heq]
  exact hall

theorem leftmostPtr_eq_head? {α : Type} (endNode : BitVec 64) :
    ∀ (t : RbPtrTree α), t.leftmostPtr endNode = (t.toEntries.head?.map Prod.fst).getD endNode
  | .empty => rfl
  | .node n _ a .empty r => by simp [leftmostPtr, toEntries]
  | .node n _ a (.node ln lb la ll lr) r => by
    have ih := leftmostPtr_eq_head? endNode (.node ln lb la ll lr)
    simp only [leftmostPtr, toEntries, List.append_assoc, List.singleton_append] at ih ⊢
    rw [ih]
    cases hll : ll.toEntries <;> simp

theorem toPureTree_toList {K V : Type} :
    ∀ (t : RbPtrTree (K × V)), t.toPureTree.toList = t.toEntries.map Prod.snd
  | .empty => by simp [toPureTree]
  | .node _ _ kv l r => by
    simp [toPureTree, toEntries, toPureTree_toList l, toPureTree_toList r]

theorem toPureTree_size {K V : Type} :
    ∀ (t : RbPtrTree (K × V)), t.toPureTree.size = t.size
  | .empty => by simp [toPureTree, size]
  | .node _ _ _ l r => by simp [toPureTree, size, toPureTree_size l, toPureTree_size r]

theorem toPureTree_isBlackRoot {K V : Type} :
    ∀ (t : RbPtrTree (K × V)), t.toPureTree.isBlackRoot = t.isBlackRoot
  | .empty => by simp [toPureTree]
  | .node _ false _ _ _ => by simp [toPureTree]
  | .node _ true _ _ _ => by simp [toPureTree]

theorem toPureTree_redInv {K V : Type} :
    ∀ {t : RbPtrTree (K × V)}, t.ColorWf → RbTree.RedInv t.toPureTree
  | .empty, _ => by simp [toPureTree]
  | .node _ false _ l r, ⟨hred, hl, hr⟩ => by
    have ⟨hlb, hrb⟩ := hred rfl
    simp only [toPureTree, Bool.false_eq_true, ↓reduceIte, RbTree.redInv_node_red]
    exact ⟨by simpa [toPureTree_isBlackRoot] using hlb,
      by simpa [toPureTree_isBlackRoot] using hrb,
      toPureTree_redInv hl, toPureTree_redInv hr⟩
  | .node _ true _ l r, ⟨_, hl, hr⟩ => by
    simp only [toPureTree, ↓reduceIte, RbTree.redInv_node_black]
    exact ⟨toPureTree_redInv hl, toPureTree_redInv hr⟩

theorem toPureTree_bhInv_and_blackHeight {K V : Type} :
    ∀ {t : RbPtrTree (K × V)} {bh : Nat},
      t.blackHeight? = some bh → RbTree.BhInv t.toPureTree ∧ t.toPureTree.blackHeight = bh
  | .empty, bh, h => by
    simp only [blackHeight?, Option.some.injEq] at h
    subst h
    simp [toPureTree]
  | .node _ b _ l r, bh, h => by
    dsimp only [blackHeight?] at h
    cases hl : l.blackHeight? with
    | none => simp [hl] at h
    | some bl =>
      cases hr : r.blackHeight? with
      | none => simp [hl, hr] at h
      | some br =>
        simp only [hl, hr] at h
        by_cases heq : bl = br
        · subst heq
          simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
          have ⟨hlInv, hlBh⟩ := toPureTree_bhInv_and_blackHeight hl
          have ⟨hrInv, hrBh⟩ := toPureTree_bhInv_and_blackHeight hr
          cases b with
          | true =>
            simp only [↓reduceIte] at h
            simp only [toPureTree, ↓reduceIte, RbTree.bhInv_node, RbTree.blackHeight_node_black]
            exact ⟨⟨by omega, hlInv, hrInv⟩, by omega⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            simp only [toPureTree, Bool.false_eq_true, ↓reduceIte, RbTree.bhInv_node,
              RbTree.blackHeight_node_red]
            exact ⟨⟨by omega, hlInv, hrInv⟩, by omega⟩
        · have hne : (bl == br) = false := beq_false_of_ne heq
          simp [hne] at h

theorem toPureTree_rbInv {K V : Type} {t : RbPtrTree (K × V)} (hrb : t.RbInv) :
    RbTree.RbInv t.toPureTree := by
  obtain ⟨hroot, hcwf, hbhSome⟩ := hrb
  obtain ⟨bh, hbh⟩ := Option.isSome_iff_exists.mp hbhSome
  exact ⟨by simpa [toPureTree_isBlackRoot] using hroot,
    toPureTree_redInv hcwf,
    (toPureTree_bhInv_and_blackHeight hbh).1⟩

end RbPtrTree

/-! ## 2. Upward Zipper Operations & Invariants -/

namespace RbPtrStep

@[expose] def nodePtr {α : Type} : RbPtrStep α → BitVec 64
  | .left p _ _ _ => p
  | .right p _ _ _ => p

@[expose] def isBlack {α : Type} : RbPtrStep α → Bool
  | .left _ b _ _ => b
  | .right _ b _ _ => b

@[expose] def sib {α : Type} : RbPtrStep α → RbPtrTree α
  | .left _ _ _ r => r
  | .right _ _ _ l => l

@[expose] def data {α : Type} : RbPtrStep α → α
  | .left _ _ a _ => a
  | .right _ _ a _ => a

@[expose] def lPtr {α : Type} (holePtr : BitVec 64) : RbPtrStep α → BitVec 64
  | .left _ _ _ _ => holePtr
  | .right _ _ _ l => l.rootPtr

@[expose] def rPtr {α : Type} (holePtr : BitVec 64) : RbPtrStep α → BitVec 64
  | .left _ _ _ r => r.rootPtr
  | .right _ _ _ _ => holePtr

@[expose] def plug {α : Type} (s : RbPtrStep α) (sub : RbPtrTree α) : RbPtrTree α :=
  match s with
  | .left p b a r => .node p b a sub r
  | .right p b a l => .node p b a l sub

theorem plug_toEntries_congr {α : Type} (s : RbPtrStep α) {t1 t2 : RbPtrTree α}
    (h : t1.toEntries = t2.toEntries) :
    (s.plug t1).toEntries = (s.plug t2).toEntries := by
  cases s <;> simp [plug, h]

end RbPtrStep

/-- Plug subtree `sub` into an upward zipper `zctx` (head = immediate parent). -/
@[expose] def rbPlugZipper {α : Type} : List (RbPtrStep α) → RbPtrTree α → RbPtrTree α
  | [], sub => sub
  | s :: rest, sub => rbPlugZipper rest (s.plug sub)

/-- Parent pointer stored inside the focused hole of zipper `zctx`. -/
@[expose] def rbZipperPar {α : Type} (endNode : BitVec 64) : List (RbPtrStep α) → BitVec 64
  | [] => endNode
  | s :: _ => s.nodePtr

/-- Root pointer of the whole tree obtained by plugging a tree with root `holePtr` into `zctx`. -/
@[expose] def rbZipperRootPtr {α : Type} (holePtr : BitVec 64) : List (RbPtrStep α) → BitVec 64
  | [] => holePtr
  | s :: rest => rbZipperRootPtr s.nodePtr rest

/-- Plug a middle entry list into an upward zipper `zctx` (preserving exact in-order sequence). -/
@[expose] def rbPlugEntries {α : Type} :
    List (RbPtrStep α) → List (BitVec 64 × α) → List (BitVec 64 × α)
  | [], mid => mid
  | .left p _ pD r :: rest, mid => rbPlugEntries rest (mid ++ [(p, pD)] ++ r.toEntries)
  | .right p _ pD l :: rest, mid => rbPlugEntries rest (l.toEntries ++ [(p, pD)] ++ mid)

theorem rbPlugZipper_rootPtr {α : Type} :
    ∀ (zctx : List (RbPtrStep α)) (sub : RbPtrTree α),
      (rbPlugZipper zctx sub).rootPtr = rbZipperRootPtr sub.rootPtr zctx
  | [], _ => rfl
  | s :: rest, sub => by
    have hs : (s.plug sub).rootPtr = s.nodePtr := by cases s <;> rfl
    simp only [rbPlugZipper, rbZipperRootPtr, rbPlugZipper_rootPtr rest, hs]

theorem rbZipperRootPtr_cons_eq {α : Type} (h1 h2 : BitVec 64) (s : RbPtrStep α)
    (rest : List (RbPtrStep α)) :
    rbZipperRootPtr h1 (s :: rest) = rbZipperRootPtr h2 (s :: rest) := rfl

theorem rbPlugZipper_toEntries_congr {α : Type} :
    ∀ (zctx : List (RbPtrStep α)) {t1 t2 : RbPtrTree α},
      t1.toEntries = t2.toEntries →
      (rbPlugZipper zctx t1).toEntries = (rbPlugZipper zctx t2).toEntries
  | [], _, _, h => h
  | s :: rest, _, _, h =>
      rbPlugZipper_toEntries_congr rest (s.plug_toEntries_congr h)

theorem rbPlugZipper_toEntries_eq {α : Type} :
    ∀ (zctx : List (RbPtrStep α)) (sub : RbPtrTree α),
      (rbPlugZipper zctx sub).toEntries = rbPlugEntries zctx sub.toEntries
  | [], _ => rfl
  | .left _ _ _ _ :: rest, _ => rbPlugZipper_toEntries_eq rest _
  | .right _ _ _ _ :: rest, _ => rbPlugZipper_toEntries_eq rest _

theorem rbPlugEntries_append {α : Type} :
    ∀ (z1 z2 : List (RbPtrStep α)) (mid : List (BitVec 64 × α)),
      rbPlugEntries (z1 ++ z2) mid = rbPlugEntries z2 (rbPlugEntries z1 mid)
  | [], _, _ => rfl
  | .left _ _ _ _ :: rest, z2, _ => rbPlugEntries_append rest z2 _
  | .right _ _ _ _ :: rest, z2, _ => rbPlugEntries_append rest z2 _

theorem rbPlugZipper_append {α : Type} :
    ∀ (z1 z2 : List (RbPtrStep α)) (sub : RbPtrTree α),
      rbPlugZipper (z1 ++ z2) sub = rbPlugZipper z2 (rbPlugZipper z1 sub)
  | [], _, _ => rfl
  | _ :: rest, z2, _ => rbPlugZipper_append rest z2 _

/-- Color invariant on an upward red-black zipper: every sibling is `ColorWf`, the top root step
    (if any) is black, and no red step has a red parent or red sibling. -/
@[expose] def RbZipperColorWf {α : Type} : List (RbPtrStep α) → Prop
  | [] => True
  | [s] => s.isBlack = true ∧ s.sib.ColorWf
  | s :: s2 :: rest =>
      s.sib.ColorWf ∧
      (s.isBlack = false → s.sib.isBlackRoot = true ∧ s2.isBlack = true) ∧
      RbZipperColorWf (s2 :: rest)

/-- Black-height invariant on an upward red-black zipper expecting a focused hole of black-height `bh`. -/
@[expose] def RbZipperBh {α : Type} : List (RbPtrStep α) → Nat → Prop
  | [], _ => True
  | s :: rest, bh =>
      s.sib.blackHeight? = some bh ∧
      RbZipperBh rest (bh + if s.isBlack then 1 else 0)

/-- Color compatibility of a child color `pB` plugged into upward zipper `rest`. -/
@[expose] def RbZipperCompat {α : Type} : List (RbPtrStep α) → Bool → Prop
  | [], pB => pB = true
  | s2 :: _, pB => s2.isBlack = false → pB = true

/-- Every step in `zctx` is a `.left` step (holds for the leftmost node of a tree). -/
@[expose] def RbZipperAllLeft {α : Type} : List (RbPtrStep α) → Prop
  | [] => True
  | .left _ _ _ _ :: rest => RbZipperAllLeft rest
  | .right _ _ _ _ :: _ => False

theorem rbPlugEntries_allLeft_cons {α : Type} :
    ∀ (zctx : List (RbPtrStep α)), RbZipperAllLeft zctx →
      ∀ (hd : BitVec 64 × α) (tl : List (BitVec 64 × α)),
        rbPlugEntries zctx (hd :: tl) = hd :: rbPlugEntries zctx tl
  | [], _, _, _ => rfl
  | .left p b d r :: rest, hall, hd, tl => by
    dsimp only [rbPlugEntries]
    have h1 : (hd :: tl) ++ [(p, d)] ++ r.toEntries = hd :: (tl ++ [(p, d)] ++ r.toEntries) := rfl
    rw [h1]
    exact rbPlugEntries_allLeft_cons rest hall hd _
  | .right _ _ _ _ :: _, hall, _, _ => False.elim hall

theorem rbPlugZipper_blackHeight?_isSome {α : Type} :
    ∀ (zctx : List (RbPtrStep α)) {t : RbPtrTree α} {bh : Nat},
      t.blackHeight? = some bh → RbZipperBh zctx bh →
      (rbPlugZipper zctx t).blackHeight?.isSome = true
  | [], t, bh, ht, _ => by simp [rbPlugZipper, ht]
  | s :: rest, t, bh, ht, ⟨hsib, hrest⟩ => by
    have hplug : (s.plug t).blackHeight? = some (bh + if s.isBlack then 1 else 0) := by
      cases s with
      | left p b a r => exact RbPtrTree.blackHeight?_node_of_eq b ht hsib
      | right p b a l => exact RbPtrTree.blackHeight?_node_of_eq b hsib ht
    exact rbPlugZipper_blackHeight?_isSome rest hplug hrest

theorem rbPlugZipper_colorWf_and_root {α : Type} :
    ∀ (zctx : List (RbPtrStep α)) {t : RbPtrTree α},
      t.ColorWf → RbZipperColorWf zctx →
      RbZipperCompat zctx t.isBlackRoot →
      (rbPlugZipper zctx t).isBlackRoot = true ∧ (rbPlugZipper zctx t).ColorWf
  | [], t, hcwf, _, hb => ⟨hb, hcwf⟩
  | [s], t, hcwf, ⟨hsb, hsibCwf⟩, _ => by
    cases s with
    | left p b a r =>
      dsimp only [RbPtrStep.isBlack, RbPtrStep.sib] at hsb hsibCwf
      subst hsb
      exact ⟨rfl, ⟨fun h => absurd h (by decide), hcwf, hsibCwf⟩⟩
    | right p b a l =>
      dsimp only [RbPtrStep.isBlack, RbPtrStep.sib] at hsb hsibCwf
      subst hsb
      exact ⟨rfl, ⟨fun h => absurd h (by decide), hsibCwf, hcwf⟩⟩
  | s :: s2 :: rest, t, hcwf, ⟨hsibCwf, hsRed, hrestCwf⟩, hcompat => by
    have hplugCwf : (s.plug t).ColorWf := by
      cases s with
      | left p b a r =>
        dsimp only [RbPtrStep.isBlack, RbPtrStep.sib] at hsibCwf hsRed hcompat
        exact ⟨fun hb => ⟨hcompat hb, (hsRed hb).1⟩, hcwf, hsibCwf⟩
      | right p b a l =>
        dsimp only [RbPtrStep.isBlack, RbPtrStep.sib] at hsibCwf hsRed hcompat
        exact ⟨fun hb => ⟨(hsRed hb).1, hcompat hb⟩, hsibCwf, hcwf⟩
    have hplugCompat : RbZipperCompat (s2 :: rest) (s.plug t).isBlackRoot := by
      intro hs2r
      have hsB : s.isBlack = true := by
        cases hsb : s.isBlack with
        | true => rfl
        | false =>
          have hcontra := (hsRed hsb).2
          rw [hs2r] at hcontra; exact absurd hcontra (by decide)
      cases s <;> simpa [RbPtrStep.plug, RbPtrStep.isBlack] using hsB
    exact rbPlugZipper_colorWf_and_root (s2 :: rest) hplugCwf hrestCwf hplugCompat

theorem rbPlugZipper_rbInv {α : Type} {zctx : List (RbPtrStep α)} {t : RbPtrTree α} {bh : Nat}
    (hcwf : t.ColorWf) (hbh : t.blackHeight? = some bh)
    (hz_cwf : RbZipperColorWf zctx) (hz_bh : RbZipperBh zctx bh)
    (hcompat : RbZipperCompat zctx t.isBlackRoot) :
    (rbPlugZipper zctx t).RbInv :=
  let ⟨hroot, htreeCwf⟩ := rbPlugZipper_colorWf_and_root zctx hcwf hz_cwf hcompat
  ⟨hroot, htreeCwf, rbPlugZipper_blackHeight?_isSome zctx hbh hz_bh⟩

theorem rbZipperColorWf_tail {α : Type} {s : RbPtrStep α} {rest : List (RbPtrStep α)}
    (h : RbZipperColorWf (s :: rest)) : RbZipperColorWf rest := by
  cases rest with
  | nil => trivial
  | cons _ _ => exact h.2.2

theorem rbZipperColorWf_head_sib {α : Type} {s : RbPtrStep α} {rest : List (RbPtrStep α)}
    (h : RbZipperColorWf (s :: rest)) : s.sib.ColorWf := by
  cases rest with
  | nil => exact h.2
  | cons _ _ => exact h.1

theorem rbZipperColorWf_head_root_black {α : Type} {s : RbPtrStep α}
    (h : RbZipperColorWf [s]) : s.isBlack = true := h.1

theorem rbZipperColorWf_head_red_parent_black {α : Type} {s s2 : RbPtrStep α}
    {rest : List (RbPtrStep α)} (h : RbZipperColorWf (s :: s2 :: rest)) (hs : s.isBlack = false) :
    s.sib.isBlackRoot = true ∧ s2.isBlack = true := h.2.1 hs

theorem rbZipperCompat_of_cons {α : Type} {s : RbPtrStep α} {rest : List (RbPtrStep α)}
    (h : RbZipperColorWf (s :: rest)) : RbZipperCompat rest s.isBlack := by
  cases rest with
  | nil => exact h.1
  | cons s2 rest2 =>
    intro hs2r
    cases hsb : s.isBlack with
    | true => rfl
    | false =>
      have hcontra := (h.2.1 hsb).2
      rw [hs2r] at hcontra
      exact absurd hcontra (by decide)

/-! ## 3. Black-Height Inversion & Base-Case Lemmas -/

/-- A subtree with `blackHeight? = some (bh + 1)` cannot be `.empty`. -/
theorem rbPtrTree_ne_empty_of_bh_succ {α : Type} {t : RbPtrTree α} {bh : Nat}
    (hbh : t.blackHeight? = some (bh + 1)) : t ≠ .empty := by
  intro h; subst h; simp at hbh

/-- Extract equal child black-heights from `(RbPtrTree.node ...).blackHeight? = some bh`. -/
theorem rbPtrTree_blackHeight?_node_inv {α : Type} {n : BitVec 64} {isBlack : Bool} {a : α}
    {l r : RbPtrTree α} {bh : Nat}
    (h : (RbPtrTree.node n isBlack a l r).blackHeight? = some bh) :
    ∃ bc, l.blackHeight? = some bc ∧ r.blackHeight? = some bc ∧
      bh = bc + if isBlack then 1 else 0 := by
  dsimp only [RbPtrTree.blackHeight?] at h
  cases hl : l.blackHeight? with
  | none => simp [hl] at h
  | some bl =>
    cases hr : r.blackHeight? with
    | none => simp [hl, hr] at h
    | some br =>
      simp only [hl, hr] at h
      by_cases heq : bl = br
      · subst heq
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
        exact ⟨bl, rfl, rfl, h.symm⟩
      · have hne : (bl == br) = false := beq_false_of_ne heq
        simp [hne] at h

/-- A `ColorWf` tree with `blackHeight? = some 0` is either `.empty` or a red leaf. -/
theorem rbPtrTree_of_bh_zero {α : Type} {t : RbPtrTree α}
    (hcwf : t.ColorWf) (hbh : t.blackHeight? = some 0) :
    t = .empty ∨ ∃ n d, t = .node n false d .empty .empty := by
  cases t with
  | empty => exact Or.inl rfl
  | node n b d l r =>
    obtain ⟨bc, hl, hr, hsum⟩ := rbPtrTree_blackHeight?_node_inv hbh
    cases b with
    | true => simp at hsum
    | false =>
      simp at hsum; subst hsum
      have ⟨hlb, hrb⟩ := hcwf.1 rfl
      cases l with
      | node ln lb ld ll lr =>
        dsimp only [RbPtrTree.isBlackRoot] at hlb; subst hlb
        obtain ⟨_, _, _, hls⟩ := rbPtrTree_blackHeight?_node_inv hl
        simp at hls
      | empty =>
        cases r with
        | node rn rb rd rl rr =>
          dsimp only [RbPtrTree.isBlackRoot] at hrb; subst hrb
          obtain ⟨_, _, _, hrs⟩ := rbPtrTree_blackHeight?_node_inv hr
          simp at hrs
        | empty => exact Or.inr ⟨n, d, rfl⟩

end VerifiedLibraries.Libcxx.Pure

end
