/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
import ProofLib.Solvers

/-!
# Closure-Free `PTree` Polynomial Arithmetic, Encoding, Compression, and CBD Sampling

Defines the depth-8 complete binary tree polynomial representation (`PTree`, 256 leaves) with
strict `forceNat` continuation-forcing combinators so zero call-by-name thunks accumulate in Lean's
kernel (`rfl_kernel`). Covers every non-NTT polynomial primitive used by Round-3 CRYSTALS-Kyber-1024
and FIPS 203 ML-KEM-768, with exact equivalence theorems to `CryptoGames.MLKEM`.
-/

namespace Symbolic.BugInjection.Proofs.CliExec.FastCrypto.FastNtt

open CryptoGames.MLKEM (
  Poly bitsToBytes byteDecodeMod byteDecodeRaw byteEncode bytesToBits compressAndEncode
  compressCoeff decodeAndDecompress decompressCoeff mlkemQ polyAdd polySub
  polyToCenteredI16Bytes samplePolyCbd2 zeroPoly
)

public section
set_option autoImplicit false
set_option maxRecDepth 200000

/-! ## 1. Strict Continuation-Forcing Combinators -/

/-- Force a `Nat` to weak-head normal form (`0` or `Nat.succ m`) before passing it to `k`. -/
@[expose, inline] def forceNat {α : Type} (n : Nat) (k : Nat → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (Nat.succ m)

theorem forceNat_eq {α : Type} (n : Nat) (k : Nat → α) : forceNat n k = k n := by
  cases n <;> rfl

/-- Force a `BitVec 8` via its underlying `Nat`. -/
@[expose, inline] def forceBV8 {α : Type} (b : BitVec 8) (k : BitVec 8 → α) : α :=
  forceNat b.toNat fun n => k (BitVec.ofNat 8 n)

theorem forceBV8_eq {α : Type} (b : BitVec 8) (k : BitVec 8 → α) : forceBV8 b k = k b := by
  unfold forceBV8; rw [forceNat_eq]
  rw [show BitVec.ofNat 8 b.toNat = b from
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt b.isLt])]

@[expose] def forceListBV8Aux {α : Type} :
    List (BitVec 8) → List (BitVec 8) → (List (BitVec 8) → α) → α
  | [], acc, k => k acc.reverse
  | b :: bs, acc, k => forceBV8 b fun b' => forceListBV8Aux bs (b' :: acc) k

/-- Force every byte of a `List (BitVec 8)` before passing it to `k`. -/
@[expose] def forceListBV8 {α : Type} (bs : List (BitVec 8)) (k : List (BitVec 8) → α) : α :=
  forceListBV8Aux bs [] k

private theorem forceListBV8Aux_eq {α : Type} :
    ∀ (bs acc : List (BitVec 8)) (k : List (BitVec 8) → α),
      forceListBV8Aux bs acc k = k (acc.reverse ++ bs)
  | [], _, _ => by simp [forceListBV8Aux]
  | b :: bs, acc, k => by
    simp only [forceListBV8Aux, forceBV8_eq, forceListBV8Aux_eq bs (b :: acc) k,
      List.reverse_cons, List.append_assoc, List.singleton_append]

theorem forceListBV8_eq {α : Type} (bs : List (BitVec 8)) (k : List (BitVec 8) → α) :
    forceListBV8 bs k = k bs :=
  forceListBV8Aux_eq bs [] k

/-! ## 2. Complete Binary Tree Polynomial (`PTree`) & Conversions -/

/-- Complete binary tree representing a power-of-2 slice of polynomial coefficients
(depth `8` = `256` leaves). -/
inductive PTree where
  | leaf (v : Nat)
  | node (l r : PTree)
  deriving DecidableEq, Repr

/-- Depth invariant: `t.IsDepth d` holds iff `t` is a complete binary tree of depth `d`
(`2 ^ d` leaves). -/
inductive PTree.IsDepth : Nat → PTree → Prop where
  | leaf (v : Nat) : PTree.IsDepth 0 (.leaf v)
  | node {d : Nat} {l r : PTree} (hl : l.IsDepth d) (hr : r.IsDepth d) :
      PTree.IsDepth (d + 1) (.node l r)

/-- Force every leaf `Nat` in a `PTree` before passing it to `k`. -/
@[expose] def forcePTree {α : Type} : PTree → (PTree → α) → α
  | .leaf v, k => forceNat v fun v' => k (.leaf v')
  | .node l r, k => forcePTree l fun l' => forcePTree r fun r' => k (.node l' r')

theorem forcePTree_eq {α : Type} : ∀ (t : PTree) (k : PTree → α), forcePTree t k = k t
  | .leaf v, k => forceNat_eq v (fun v' => k (.leaf v'))
  | .node l r, k => by unfold forcePTree; rw [forcePTree_eq l, forcePTree_eq r]

/-- DAG-shared zero `PTree` of depth `8` (`256` zero leaves). -/
@[expose] def zeroPTree : PTree :=
  let t1 := PTree.node (.leaf 0) (.leaf 0)
  let t2 := PTree.node t1 t1
  let t3 := PTree.node t2 t2
  let t4 := PTree.node t3 t3
  let t5 := PTree.node t4 t4
  let t6 := PTree.node t5 t5
  let t7 := PTree.node t6 t6
  PTree.node t7 t7

/-- Flatten `t` in left-to-right order onto `acc` in `O(size)` time without `++`. -/
@[expose] def PTree.toListAux : PTree → List Nat → List Nat
  | .leaf v, acc => v :: acc
  | .node l r, acc => l.toListAux (r.toListAux acc)

/-- Flatten `t` to its left-to-right list of leaf coefficients. -/
@[expose] def PTree.toList (t : PTree) : List Nat :=
  t.toListAux []

/-- Convert a `PTree` to `CryptoGames.MLKEM.Poly` (`Array Nat`). -/
@[expose] def PTree.toPoly (t : PTree) : Poly :=
  Array.mk t.toList

/-- Linear-time `O(2 ^ d)` depth-`d` `PTree` builder from a `List Nat`, forcing every leaf via
`forceNat` and zero-padding if the input list ends early. -/
@[expose] def PTree.ofListAux : Nat → List Nat → PTree × List Nat
  | 0, [] => (.leaf 0, [])
  | 0, x :: xs => forceNat x fun x' => (.leaf x', xs)
  | d + 1, xs =>
    match ofListAux d xs with
    | (l, xs1) =>
      match ofListAux d xs1 with
      | (r, xs2) => (.node l r, xs2)

/-- Build a forced depth-`8` `PTree` (`256` leaves) from a `List Nat`. -/
@[expose] def PTree.ofList (xs : List Nat) : PTree :=
  (PTree.ofListAux 8 xs).1

/-- Build a forced depth-`8` `PTree` from `CryptoGames.MLKEM.Poly`. -/
@[expose] def PTree.ofPoly (p : Poly) : PTree :=
  PTree.ofList p.toList

theorem PTree.toListAux_eq (t : PTree) (acc : List Nat) :
    t.toListAux acc = t.toList ++ acc := by
  induction t generalizing acc with
  | leaf _ => rfl
  | node l r ihl ihr =>
    unfold PTree.toList PTree.toListAux
    rw [ihl (r.toListAux acc), ihr acc, ihl (r.toListAux []), ihr [], List.append_nil,
      List.append_assoc]

theorem PTree.toList_leaf (v : Nat) : (PTree.leaf v).toList = [v] := rfl

theorem PTree.toList_node (l r : PTree) :
    (PTree.node l r).toList = l.toList ++ r.toList := by
  change l.toListAux (r.toListAux []) = l.toList ++ r.toList
  rw [PTree.toListAux_eq l (r.toListAux []), PTree.toListAux_eq r [], List.append_nil]

theorem PTree.toList_length : ∀ {d : Nat} {t : PTree}, t.IsDepth d → t.toList.length = 2 ^ d
  | 0, .leaf _, .leaf _ => rfl
  | d + 1, .node _ _, .node hl hr => by
    rw [PTree.toList_node, List.length_append, PTree.toList_length hl, PTree.toList_length hr,
      Nat.pow_succ]; omega

theorem PTree.eq_of_toList_eq :
    ∀ {d : Nat} {t1 t2 : PTree}, t1.IsDepth d → t2.IsDepth d → t1.toList = t2.toList → t1 = t2
  | 0, .leaf _, .leaf _, .leaf _, .leaf _, heq => by
    simp only [PTree.toList_leaf, List.cons.injEq, and_true] at heq; rw [heq]
  | _ + 1, .node _ _, .node _ _, .node hl1 hr1, .node hl2 hr2, heq => by
    rw [PTree.toList_node, PTree.toList_node] at heq
    rcases List.append_inj heq ((PTree.toList_length hl1).trans (PTree.toList_length hl2).symm) with
      ⟨hl, hr⟩
    rw [PTree.eq_of_toList_eq hl1 hl2 hl, PTree.eq_of_toList_eq hr1 hr2 hr]

theorem zeroPTree_isDepth : zeroPTree.IsDepth 8 := by
  let h0 : PTree.IsDepth 0 (.leaf 0) := .leaf 0
  let h1 := h0.node h0; let h2 := h1.node h1; let h3 := h2.node h2; let h4 := h3.node h3
  let h5 := h4.node h4; let h6 := h5.node h5; let h7 := h6.node h6
  exact h7.node h7

theorem zeroPTree_toList : zeroPTree.toList = List.replicate 256 0 := by decide

theorem zeroPTree_toPoly : zeroPTree.toPoly = zeroPoly := by
  unfold PTree.toPoly zeroPoly; rw [zeroPTree_toList]; rfl

theorem PTree.ofListAux_isDepth :
    ∀ (d : Nat) (xs : List Nat), (PTree.ofListAux d xs).1.IsDepth d
  | 0, [] => .leaf 0
  | 0, x :: _ => by unfold PTree.ofListAux; rw [forceNat_eq]; exact .leaf x
  | d + 1, xs => by
    unfold PTree.ofListAux
    have h1 := PTree.ofListAux_isDepth d xs
    rcases heq1 : PTree.ofListAux d xs with ⟨l, xs1⟩; rw [heq1] at h1; dsimp only at h1 ⊢
    have h2 := PTree.ofListAux_isDepth d xs1
    rcases heq2 : PTree.ofListAux d xs1 with ⟨r, xs2⟩; rw [heq2] at h2; dsimp only at h2 ⊢
    exact .node h1 h2

theorem PTree.ofListAux_spec :
    ∀ (d : Nat) (xs : List Nat),
      (PTree.ofListAux d xs).1.toList = xs.take (2 ^ d) ++ List.replicate (2 ^ d - xs.length) 0 ∧
      (PTree.ofListAux d xs).2 = xs.drop (2 ^ d)
  | 0, [] => by simp [PTree.ofListAux, PTree.toList_leaf]
  | 0, _ :: _ => by simp [PTree.ofListAux, forceNat_eq, PTree.toList_leaf]
  | d + 1, xs => by
    unfold PTree.ofListAux
    have ih1 := PTree.ofListAux_spec d xs
    rcases h1 : PTree.ofListAux d xs with ⟨l, xs1⟩; rw [h1] at ih1; dsimp only at ih1 ⊢
    have ih2 := PTree.ofListAux_spec d xs1
    rcases h2 : PTree.ofListAux d xs1 with ⟨r, xs2⟩; rw [h2] at ih2; dsimp only at ih2 ⊢
    rcases ih1 with ⟨hl, hxs1⟩; rcases ih2 with ⟨hr, hxs2⟩
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
    refine ⟨?_, by rw [hxs2, hxs1, List.drop_drop, hpow]⟩
    rw [PTree.toList_node, hl, hr, hxs1]
    by_cases hle : 2 ^ d ≤ xs.length
    · rw [show 2 ^ d - xs.length = 0 by omega, List.replicate_zero, List.append_nil,
        ← List.append_assoc, ← List.take_add, ← hpow, List.length_drop,
        show 2 ^ d - (xs.length - 2 ^ d) = 2 ^ (d + 1) - xs.length by omega]
    · rw [hpow, List.drop_eq_nil_of_le (by omega),
        List.take_of_length_le (show xs.length ≤ 2 ^ d by omega),
        List.take_of_length_le (show xs.length ≤ 2 ^ d + 2 ^ d by omega)]
      simp only [List.take_nil, List.length_nil, Nat.sub_zero, List.nil_append, List.append_assoc]
      congr 1; apply List.ext_getElem
      · simp; omega
      · intro i _ _; by_cases hi : i < 2 ^ d - xs.length
        · rw [List.getElem_append_left (by simp; exact hi)]; simp
        · rw [List.getElem_append_right (by simp; omega)]; simp

theorem PTree.ofList_isDepth (xs : List Nat) : (PTree.ofList xs).IsDepth 8 :=
  PTree.ofListAux_isDepth 8 xs

theorem PTree.ofPoly_isDepth (p : Poly) : (PTree.ofPoly p).IsDepth 8 :=
  PTree.ofList_isDepth p.toList

theorem PTree.toList_ofList (xs : List Nat) :
    (PTree.ofList xs).toList = xs.take 256 ++ List.replicate (256 - xs.length) 0 :=
  (PTree.ofListAux_spec 8 xs).1

theorem PTree.toList_ofList_of_length {xs : List Nat} (h : xs.length = 256) :
    (PTree.ofList xs).toList = xs := by
  rw [PTree.toList_ofList, h, Nat.sub_self, List.replicate_zero, List.append_nil,
    List.take_of_length_le (by omega)]

theorem PTree.toList_ofList_getElem (xs : List Nat) {i : Nat} (hi : i < 256) :
    (PTree.ofList xs).toList[i]'(by rw [PTree.toList_length (PTree.ofList_isDepth xs)]; exact hi) =
      xs.getD i 0 := by
  have hget : (PTree.ofList xs).toList[i]'(by
        rw [PTree.toList_length (PTree.ofList_isDepth xs)]; exact hi) =
      (xs.take 256 ++ List.replicate (256 - xs.length) 0)[i]'(by list_solve) := by
    simp only [PTree.toList_ofList]
  rw [hget]
  by_cases h : i < xs.length
  · rw [List.getElem_append_left (by list_solve), List.getElem_take]
    simp [List.getD_eq_getElem?_getD, h]
  · rw [List.getElem_append_right (by list_solve), List.getElem_replicate]
    simp [List.getD_eq_getElem?_getD, h]

theorem PTree.toPoly_size {t : PTree} (ht : t.IsDepth 8) : t.toPoly.size = 256 :=
  PTree.toList_length ht

theorem PTree.toPoly_getD {t : PTree} (ht : t.IsDepth 8) {i : Nat} (hi : i < 256) :
    t.toPoly.getD i 0 = t.toList[i]'(by rw [PTree.toList_length ht]; exact hi) := by
  have hsz : i < t.toList.length := by rw [PTree.toList_length ht]; exact hi
  simp [Array.getD, PTree.toPoly, hsz]

theorem PTree.toPoly_ofPoly {p : Poly} (h : p.size = 256) : (PTree.ofPoly p).toPoly = p := by
  rcases p with ⟨xs⟩; unfold PTree.toPoly PTree.ofPoly; rw [PTree.toList_ofList_of_length h]

theorem PTree.ofList_toList {t : PTree} (ht : t.IsDepth 8) : PTree.ofList t.toList = t :=
  PTree.eq_of_toList_eq (PTree.ofList_isDepth t.toList) ht
    (PTree.toList_ofList_of_length (PTree.toList_length ht))

/-! ## 3. Pointwise Polynomial Arithmetic, Compression, and Decompression -/

/-- Closure-free pointwise addition mod `3329` on equal-shape `PTree`s. -/
@[expose] def fastPolyAdd : PTree → PTree → PTree
  | .leaf a, .leaf b => forceNat ((a + b) % 3329) fun c => .leaf c
  | .node l1 r1, .node l2 r2 => .node (fastPolyAdd l1 l2) (fastPolyAdd r1 r2)
  | t, _ => t

/-- Closure-free pointwise subtraction mod `3329` on equal-shape `PTree`s. -/
@[expose] def fastPolySub : PTree → PTree → PTree
  | .leaf a, .leaf b => forceNat ((a + 3329 - (b % 3329)) % 3329) fun c => .leaf c
  | .node l1 r1, .node l2 r2 => .node (fastPolySub l1 l2) (fastPolySub r1 r2)
  | t, _ => t

/-- Closure-free pointwise reduction mod `3329` on a `PTree`. -/
@[expose] def fastPolyModQ : PTree → PTree
  | .leaf v => forceNat (v % 3329) fun c => .leaf c
  | .node l r => .node (fastPolyModQ l) (fastPolyModQ r)

@[expose] def fastPolyCompressAux (p : Nat) : PTree → PTree
  | .leaf x => forceNat ((((x % 3329) * p + 1664) / 3329) % p) fun c => .leaf c
  | .node l r => .node (fastPolyCompressAux p l) (fastPolyCompressAux p r)

/-- Closure-free FIPS 203 `Compress_d` on a `PTree` (precomputes `2 ^ d` once). -/
@[expose] def fastPolyCompress (d : Nat) (t : PTree) : PTree :=
  forceNat (1 <<< d) fun p => fastPolyCompressAux p t

@[expose] def fastPolyDecompressAux (half p : Nat) : PTree → PTree
  | .leaf y => forceNat ((y * 3329 + half) / p) fun c => .leaf c
  | .node l r => .node (fastPolyDecompressAux half p l) (fastPolyDecompressAux half p r)

/-- Closure-free FIPS 203 `Decompress_d` on a `PTree`. -/
@[expose] def fastPolyDecompress (d : Nat) (t : PTree) : PTree :=
  match d with
  | 0 => zeroPTree
  | d' + 1 =>
    forceNat (1 <<< d') fun half =>
    forceNat (half + half) fun p =>
    fastPolyDecompressAux half p t

private theorem treeZip_spec (f : PTree → PTree → PTree) (op : Nat → Nat → Nat)
    (hleaf : ∀ a b, f (.leaf a) (.leaf b) = .leaf (op a b))
    (hnode : ∀ l1 r1 l2 r2, f (.node l1 r1) (.node l2 r2) = .node (f l1 l2) (f r1 r2)) :
    ∀ {d : Nat} {a b : PTree}, a.IsDepth d → b.IsDepth d →
      (f a b).IsDepth d ∧ (f a b).toList = List.zipWith op a.toList b.toList
  | 0, .leaf _, .leaf _, .leaf _, .leaf _ => by rw [hleaf]; exact ⟨.leaf _, rfl⟩
  | _ + 1, .node _ _, .node _ _, .node hl1 hr1, .node hl2 hr2 => by
    obtain ⟨hdl, hll⟩ := treeZip_spec f op hleaf hnode hl1 hl2
    obtain ⟨hdr, hlr⟩ := treeZip_spec f op hleaf hnode hr1 hr2
    rw [hnode]
    refine ⟨.node hdl hdr, ?_⟩
    rw [PTree.toList_node, hll, hlr, PTree.toList_node, PTree.toList_node,
      List.zipWith_append (h := (PTree.toList_length hl1).trans (PTree.toList_length hl2).symm)]

private theorem treeMap_spec (f : PTree → PTree) (op : Nat → Nat)
    (hleaf : ∀ v, f (.leaf v) = .leaf (op v))
    (hnode : ∀ l r, f (.node l r) = .node (f l) (f r)) :
    (∀ {d : Nat} {t : PTree}, t.IsDepth d → (f t).IsDepth d) ∧
    (∀ (t : PTree), (f t).toList = t.toList.map op) := by
  refine ⟨?_, ?_⟩
  · intro d t ht; induction ht with
    | leaf _ => rw [hleaf]; exact .leaf _
    | node _ _ ihl ihr => rw [hnode]; exact .node ihl ihr
  · intro t; induction t with
    | leaf _ => rw [hleaf]; rfl
    | node l r ihl ihr => simp [hnode, PTree.toList_node, ihl, ihr]

private theorem treeZip_toPoly_eq (f : PTree → PTree → PTree) (op : Nat → Nat → Nat)
    {a b : PTree} (ha : a.IsDepth 8) (hb : b.IsDepth 8)
    (hlist : (f a b).toList = List.zipWith op a.toList b.toList) :
    (f a b).toPoly = Array.ofFn (n := 256) fun ⟨i, _⟩ => op (a.toPoly.getD i 0) (b.toPoly.getD i 0) := by
  apply Array.ext
  · simp [PTree.toPoly, hlist, PTree.toList_length ha, PTree.toList_length hb]
  · intro i _ h2; have hi : i < 256 := by simpa using h2
    simp only [Array.getElem_ofFn]
    rw [PTree.toPoly_getD ha hi, PTree.toPoly_getD hb hi]
    simp only [PTree.toPoly, List.getElem_toArray, hlist, List.getElem_zipWith]

private theorem ofPoly_getD_eq (p : Poly) {i : Nat} (hi : i < 256) :
    (PTree.ofPoly p).toPoly.getD i 0 = p.getD i 0 := by
  rw [PTree.toPoly_getD (PTree.ofPoly_isDepth p) hi]
  unfold PTree.ofPoly; rw [PTree.toList_ofList_getElem p.toList hi]
  rcases p with ⟨xs⟩
  by_cases h : i < xs.length <;> simp [Array.getD, List.getD_eq_getElem?_getD, h]

private theorem treeZip_ofPoly_eq (f : PTree → PTree → PTree) (op : Nat → Nat → Nat)
    (a b : Poly) (h : ∀ {x y : PTree}, x.IsDepth 8 → y.IsDepth 8 →
      (f x y).toPoly = Array.ofFn (n := 256) fun ⟨i, _⟩ => op (x.toPoly.getD i 0) (y.toPoly.getD i 0)) :
    (f (PTree.ofPoly a) (PTree.ofPoly b)).toPoly =
      Array.ofFn (n := 256) fun ⟨i, _⟩ => op (a.getD i 0) (b.getD i 0) := by
  rw [h (PTree.ofPoly_isDepth a) (PTree.ofPoly_isDepth b)]
  apply Array.ext; · simp
  · intro i _ h2; have hi : i < 256 := by simpa using h2
    simp only [Array.getElem_ofFn, ofPoly_getD_eq a hi, ofPoly_getD_eq b hi]

private theorem array_map_mk {α β : Type} (f : α → β) (xs : List α) :
    Array.mk (xs.map f) = (Array.mk xs).map f := by
  apply Array.ext <;> simp

private theorem fastPolyAdd_spec {d : Nat} {a b : PTree} (ha : a.IsDepth d) (hb : b.IsDepth d) :
    (fastPolyAdd a b).IsDepth d ∧
    (fastPolyAdd a b).toList = List.zipWith (fun x y => (x + y) % mlkemQ) a.toList b.toList :=
  treeZip_spec fastPolyAdd _ (fun _ _ => by simp [fastPolyAdd, forceNat_eq, mlkemQ])
    (fun _ _ _ _ => rfl) ha hb

theorem fastPolyAdd_isDepth {d : Nat} {a b : PTree} (ha : a.IsDepth d) (hb : b.IsDepth d) :
    (fastPolyAdd a b).IsDepth d := (fastPolyAdd_spec ha hb).1

theorem fastPolyAdd_eq {a b : PTree} (ha : a.IsDepth 8) (hb : b.IsDepth 8) :
    (fastPolyAdd a b).toPoly = polyAdd a.toPoly b.toPoly := by
  unfold polyAdd
  exact treeZip_toPoly_eq fastPolyAdd (fun x y => (x + y) % mlkemQ) ha hb (fastPolyAdd_spec ha hb).2

theorem fastPolyAddPoly_eq (a b : Poly) :
    (fastPolyAdd (PTree.ofPoly a) (PTree.ofPoly b)).toPoly = polyAdd a b := by
  unfold polyAdd
  exact treeZip_ofPoly_eq fastPolyAdd (fun x y => (x + y) % mlkemQ) a b
    (fun ha hb => fastPolyAdd_eq ha hb)

private theorem fastPolySub_spec {d : Nat} {a b : PTree} (ha : a.IsDepth d) (hb : b.IsDepth d) :
    (fastPolySub a b).IsDepth d ∧
    (fastPolySub a b).toList =
      List.zipWith (fun x y => (x + mlkemQ - (y % mlkemQ)) % mlkemQ) a.toList b.toList :=
  treeZip_spec fastPolySub _ (fun _ _ => by simp [fastPolySub, forceNat_eq, mlkemQ])
    (fun _ _ _ _ => rfl) ha hb

theorem fastPolySub_isDepth {d : Nat} {a b : PTree} (ha : a.IsDepth d) (hb : b.IsDepth d) :
    (fastPolySub a b).IsDepth d := (fastPolySub_spec ha hb).1

theorem fastPolySub_eq {a b : PTree} (ha : a.IsDepth 8) (hb : b.IsDepth 8) :
    (fastPolySub a b).toPoly = polySub a.toPoly b.toPoly := by
  unfold polySub
  exact treeZip_toPoly_eq fastPolySub (fun x y => (x + mlkemQ - (y % mlkemQ)) % mlkemQ) ha hb
    (fastPolySub_spec ha hb).2

theorem fastPolySubPoly_eq (a b : Poly) :
    (fastPolySub (PTree.ofPoly a) (PTree.ofPoly b)).toPoly = polySub a b := by
  unfold polySub
  exact treeZip_ofPoly_eq fastPolySub (fun x y => (x + mlkemQ - (y % mlkemQ)) % mlkemQ) a b
    (fun ha hb => fastPolySub_eq ha hb)

private theorem fastPolyModQ_spec :
    (∀ {d : Nat} {t : PTree}, t.IsDepth d → (fastPolyModQ t).IsDepth d) ∧
    (∀ (t : PTree), (fastPolyModQ t).toList = t.toList.map (· % mlkemQ)) :=
  treeMap_spec fastPolyModQ (· % mlkemQ)
    (fun _ => by simp [fastPolyModQ, forceNat_eq, mlkemQ]) (fun _ _ => rfl)

theorem fastPolyModQ_isDepth {d : Nat} {t : PTree} (ht : t.IsDepth d) :
    (fastPolyModQ t).IsDepth d := fastPolyModQ_spec.1 ht

theorem fastPolyModQ_eq (t : PTree) : (fastPolyModQ t).toPoly = t.toPoly.map (· % mlkemQ) := by
  unfold PTree.toPoly; rw [fastPolyModQ_spec.2, array_map_mk]

private theorem fastPolyCompressAux_spec (d : Nat) :
    (∀ {depth : Nat} {t : PTree}, t.IsDepth depth → (fastPolyCompressAux (1 <<< d) t).IsDepth depth) ∧
    (∀ (t : PTree), (fastPolyCompressAux (1 <<< d) t).toList = t.toList.map (compressCoeff d)) :=
  treeMap_spec (fastPolyCompressAux (1 <<< d)) (compressCoeff d)
    (fun _ => by simp [fastPolyCompressAux, forceNat_eq, compressCoeff, mlkemQ, Nat.shiftLeft_eq])
    (fun _ _ => rfl)

theorem fastPolyCompress_isDepth (d : Nat) {depth : Nat} {t : PTree} (ht : t.IsDepth depth) :
    (fastPolyCompress d t).IsDepth depth := by
  unfold fastPolyCompress; rw [forceNat_eq]; exact (fastPolyCompressAux_spec d).1 ht

theorem fastPolyCompress_eq (d : Nat) (t : PTree) :
    (fastPolyCompress d t).toPoly = t.toPoly.map (compressCoeff d) := by
  unfold fastPolyCompress PTree.toPoly
  rw [forceNat_eq, (fastPolyCompressAux_spec d).2 t, array_map_mk]

private theorem fastPolyDecompressAux_spec (d' : Nat) :
    (∀ {depth : Nat} {t : PTree}, t.IsDepth depth →
      (fastPolyDecompressAux (1 <<< d') ((1 <<< d') + (1 <<< d')) t).IsDepth depth) ∧
    (∀ (t : PTree),
      (fastPolyDecompressAux (1 <<< d') ((1 <<< d') + (1 <<< d')) t).toList =
        t.toList.map (decompressCoeff (d' + 1))) :=
  treeMap_spec (fastPolyDecompressAux (1 <<< d') ((1 <<< d') + (1 <<< d'))) (decompressCoeff (d' + 1))
    (fun _ => by
      simp only [fastPolyDecompressAux, forceNat_eq, decompressCoeff, mlkemQ, Nat.add_one_ne_zero,
        beq_iff_eq, ↓reduceIte, Nat.add_sub_cancel, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
        Nat.one_mul, PTree.leaf.injEq]
      congr 1; rw [Nat.pow_succ]; omega)
    (fun _ _ => rfl)

theorem fastPolyDecompress_isDepth (d : Nat) {t : PTree} (ht : t.IsDepth 8) :
    (fastPolyDecompress d t).IsDepth 8 := by
  cases d with
  | zero => exact zeroPTree_isDepth
  | succ d' =>
    unfold fastPolyDecompress; dsimp only; rw [forceNat_eq, forceNat_eq]
    exact (fastPolyDecompressAux_spec d').1 ht

theorem fastPolyDecompress_eq (d : Nat) {t : PTree} (ht : t.IsDepth 8) :
    (fastPolyDecompress d t).toPoly = t.toPoly.map (decompressCoeff d) := by
  cases d with
  | zero =>
    unfold fastPolyDecompress PTree.toPoly; dsimp only
    rw [zeroPTree_toList, ← array_map_mk]
    congr 1; apply List.ext_getElem
    · simp [PTree.toList_length ht]
    · intro _ _ _; rw [List.getElem_replicate, List.getElem_map]; rfl
  | succ d' =>
    unfold fastPolyDecompress PTree.toPoly; dsimp only
    rw [forceNat_eq, forceNat_eq, (fastPolyDecompressAux_spec d').2 t, array_map_mk]

/-! ## 4. Bit/Byte Helpers and Generic `ByteEncode` / `ByteDecode` Infrastructure -/

private theorem list_getD_drop {α : Type} (xs : List α) (d i : Nat) (v : α) :
    (xs.drop d).getD i v = xs.getD (d + i) v := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

private theorem or_shiftLeft_eq_add {acc b k : Nat} (hacc : acc < 2 ^ k) (hb : b < 2) :
    acc ||| (b <<< k) = acc + b * 2 ^ k := by
  rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
  · simp [Nat.shiftLeft_eq]
  · rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.add_comm acc (2 ^ k)]
    apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_or]
    rcases Nat.lt_trichotomy i k with hlt | rfl | hgt
    · rw [Nat.testBit_two_pow_add_gt hlt, Nat.testBit_two_pow_of_ne (by omega), Bool.or_false]
    · rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hacc, Nat.testBit_two_pow_self]; rfl
    · have hle : 2 ^ (k + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
      have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
      have hlt2 : 2 ^ k + acc < 2 ^ i := by omega
      rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_two_pow_of_ne (by omega),
        Nat.testBit_lt_two_pow hlt2]; rfl

@[expose] def byteBits8 (b : BitVec 8) : List Nat :=
  forceNat b.toNat fun v =>
    let v1 := v / 2; let v2 := v1 / 2; let v3 := v2 / 2
    let v4 := v3 / 2; let v5 := v4 / 2; let v6 := v5 / 2; let v7 := v6 / 2
    [v % 2, v1 % 2, v2 % 2, v3 % 2, v4 % 2, v5 % 2, v6 % 2, v7 % 2]

@[expose] def bytesToBitsList (bs : List (BitVec 8)) : List Nat :=
  bs.flatMap byteBits8

@[expose] def packBits8 : List Nat → List (BitVec 8)
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    forceNat
      (b0 + 2 * (b1 + 2 * (b2 + 2 * (b3 + 2 * (b4 + 2 * (b5 + 2 * (b6 + 2 * b7)))))))
      fun v => BitVec.ofNat 8 v :: packBits8 rest
  | _ => []

@[expose] def coeffBits : Nat → Nat → List Nat
  | 0, _ => []
  | d + 1, coeff => (coeff % 2) :: coeffBits d (coeff / 2)

@[expose] def bitsValLE : Nat → List Nat → Nat
  | 0, _ => 0
  | d + 1, b :: bs => (b % 2) + 2 * bitsValLE d bs
  | _ + 1, [] => 0

@[expose] def withDrop {α β : Type} : Nat → List α → (List α → β) → β
  | 0, xs, k => k xs
  | d + 1, _ :: xs, k => withDrop d xs k
  | _ + 1, [], k => k []

private theorem withDrop_eq {α β : Type} :
    ∀ (d : Nat) (xs : List α) (k : List α → β), withDrop d xs k = k (xs.drop d)
  | 0, _, _ | _ + 1, [], _ => rfl
  | d + 1, _ :: xs, k => withDrop_eq d xs k

@[expose] def decodeChunks (d : Nat) : Nat → List Nat → List Nat
  | 0, _ => []
  | n + 1, bits =>
    forceNat (bitsValLE d bits) fun v =>
    withDrop d bits fun rest =>
      v :: decodeChunks d n rest

private theorem byteBits8_length (b : BitVec 8) : (byteBits8 b).length = 8 := by
  unfold byteBits8; rw [forceNat_eq]; rfl

private theorem bytesToBitsList_length (bs : List (BitVec 8)) :
    (bytesToBitsList bs).length = 8 * bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [bytesToBitsList, List.flatMap_cons, List.length_append, List.length_cons,
      byteBits8_length] at ih ⊢; omega

private theorem bytesToBitsList_drop (k : Nat) (bs : List (BitVec 8)) :
    bytesToBitsList (bs.drop k) = (bytesToBitsList bs).drop (8 * k) := by
  induction k generalizing bs with
  | zero => simp
  | succ k ih =>
    cases bs with
    | nil => simp [bytesToBitsList]
    | cons b bs =>
      simp only [List.drop_succ_cons, bytesToBitsList, List.flatMap_cons]
      rw [show 8 * (k + 1) = 8 + 8 * k by omega, List.drop_append]
      have hdrop : (byteBits8 b).drop (8 + 8 * k) = [] :=
        List.drop_eq_nil_of_le (by rw [byteBits8_length]; omega)
      rw [hdrop, byteBits8_length, List.nil_append, Nat.add_sub_cancel_left]
      exact ih bs

private theorem byteBits8_getElem (b : BitVec 8) {r : Nat} (hr : r < 8) :
    (byteBits8 b)[r]'(by rw [byteBits8_length]; exact hr) = (b.toNat >>> r) &&& 1 := by
  unfold byteBits8
  simp only [forceNat_eq, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
  rcases r with _ | _ | _ | _ | _ | _ | _ | _ | r <;> first | omega | simp [Nat.div_div_eq_div_mul]

private theorem bytesToBitsList_getElem (bs : List (BitVec 8)) {idx : Nat}
    (hidx : idx < 8 * bs.length) :
    (bytesToBitsList bs)[idx]'(by rw [bytesToBitsList_length]; exact hidx) =
      ((bs.getD (idx / 8) 0#8).toNat >>> (idx % 8)) &&& 1 := by
  induction bs generalizing idx with
  | nil => simp at hidx
  | cons b bs ih =>
    have hcons : bytesToBitsList (b :: bs) = byteBits8 b ++ bytesToBitsList bs := List.flatMap_cons
    simp only [hcons]
    by_cases h8 : idx < 8
    · rw [List.getElem_append_left (by rw [byteBits8_length]; exact h8), byteBits8_getElem b h8,
        show idx / 8 = 0 by omega, show idx % 8 = idx by omega]; rfl
    · rw [List.getElem_append_right (by rw [byteBits8_length]; omega)]
      simp only [byteBits8_length]
      have hidx' : idx - 8 < 8 * bs.length := by simp at hidx; omega
      rw [ih hidx', show idx / 8 = (idx - 8) / 8 + 1 by omega,
        show idx % 8 = (idx - 8) % 8 by omega]; rfl

private theorem bytesToBitsList_getD_eq_div (bs : List (BitVec 8)) (idx : Nat) :
    (bytesToBitsList bs).getD idx 0 =
      ((bs.getD (idx / 8) 0#8).toNat / 2 ^ (idx % 8)) % 2 := by
  by_cases h : idx < 8 * bs.length
  · have h1 : idx < (bytesToBitsList bs).length := by rw [bytesToBitsList_length]; exact h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some,
      bytesToBitsList_getElem bs h, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [bytesToBitsList_length]; omega),
      Option.getD_none, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; simp

private theorem bytesToBitsList_getD (bs : List (BitVec 8)) (idx : Nat) :
    (bytesToBitsList bs).getD idx 0 = (bytesToBits bs).getD idx 0 := by
  by_cases h : idx < 8 * bs.length
  · have h1 : idx < (bytesToBitsList bs).length := by rw [bytesToBitsList_length]; exact h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some,
      bytesToBitsList_getElem bs h]
    unfold bytesToBits; rw [Array.getD]; split_ifs with hlt
    · change _ = (Array.ofFn (n := 8 * bs.length) _)[idx]'hlt
      simp only [Array.getElem_ofFn]
      have hg : bs.toArray.getD (idx / 8) 0#8 = bs.getD (idx / 8) 0#8 := by
        by_cases hb : idx / 8 < bs.length <;> simp [Array.getD, List.getD_eq_getElem?_getD, hb]
      rw [hg]
    · simp at hlt; omega
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [bytesToBitsList_length]; omega),
      Option.getD_none]
    simp [Array.getD, show ¬ idx < (bytesToBits bs).size by simp [bytesToBits]; omega]

private theorem bytesToBitsList_getD_lt_two (bs : List (BitVec 8)) (idx : Nat) :
    (bytesToBitsList bs).getD idx 0 < 2 := by
  rw [bytesToBitsList_getD_eq_div]; omega

private theorem packBits8_append :
    ∀ (xs ys : List Nat), xs.length % 8 = 0 → packBits8 (xs ++ ys) = packBits8 xs ++ packBits8 ys
  | [], _, _ => rfl
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest, ys, hmod => by
    simp only [List.cons_append, packBits8, forceNat_eq, List.cons.injEq, true_and]
    exact packBits8_append rest ys (by simp at hmod; omega)
  | [_], _, hmod | [_, _], _, hmod | [_, _, _], _, hmod | [_, _, _, _], _, hmod
  | [_, _, _, _, _], _, hmod | [_, _, _, _, _, _], _, hmod | [_, _, _, _, _, _, _], _, hmod => by
    simp at hmod

private theorem pack8_or_eq_horner {b0 b1 b2 b3 b4 b5 b6 b7 : Nat}
    (h0 : b0 < 2) (h1 : b1 < 2) (h2 : b2 < 2) (h3 : b3 < 2)
    (h4 : b4 < 2) (h5 : b5 < 2) (h6 : b6 < 2) (h7 : b7 < 2) :
    b0 + 2 * (b1 + 2 * (b2 + 2 * (b3 + 2 * (b4 + 2 * (b5 + 2 * (b6 + 2 * b7)))))) =
      (b0 <<< 0) ||| (b1 <<< 1) ||| (b2 <<< 2) ||| (b3 <<< 3) |||
      (b4 <<< 4) ||| (b5 <<< 5) ||| (b6 <<< 6) ||| (b7 <<< 7) := by
  simp only [Nat.shiftLeft_zero]
  rw [or_shiftLeft_eq_add (k := 1) (by omega) h1, or_shiftLeft_eq_add (k := 2) (by omega) h2,
    or_shiftLeft_eq_add (k := 3) (by omega) h3, or_shiftLeft_eq_add (k := 4) (by omega) h4,
    or_shiftLeft_eq_add (k := 5) (by omega) h5, or_shiftLeft_eq_add (k := 6) (by omega) h6,
    or_shiftLeft_eq_add (k := 7) (by omega) h7]
  omega

private theorem packBits8_eq (bits : List Nat) (hbits : ∀ b ∈ bits, b < 2) :
    packBits8 bits = bitsToBytes (Array.mk bits) := by
  unfold bitsToBytes
  have hgetD (xs : List Nat) (i : Nat) : (Array.mk xs).getD i 0 = xs.getD i 0 := by
    by_cases h : i < xs.length <;> simp [Array.getD, List.getD_eq_getElem?_getD, h]
  simp only [hgetD]
  suffices ∀ n (xs : List Nat), xs.length = n → (∀ b ∈ xs, b < 2) →
      packBits8 xs =
        (List.range (xs.length / 8)).map fun byteIdx =>
          BitVec.ofNat 8
            ((xs.getD (8 * byteIdx + 0) 0 <<< 0) ||| (xs.getD (8 * byteIdx + 1) 0 <<< 1) |||
             (xs.getD (8 * byteIdx + 2) 0 <<< 2) ||| (xs.getD (8 * byteIdx + 3) 0 <<< 3) |||
             (xs.getD (8 * byteIdx + 4) 0 <<< 4) ||| (xs.getD (8 * byteIdx + 5) 0 <<< 5) |||
             (xs.getD (8 * byteIdx + 6) 0 <<< 6) ||| (xs.getD (8 * byteIdx + 7) 0 <<< 7)) from
    this bits.length bits rfl hbits
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro xs hlen hxs
    rcases xs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, rest⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals try (simp [packBits8]; done)
    have hdiv : (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest).length / 8 =
        rest.length / 8 + 1 := by simp; omega
    simp only [packBits8, forceNat_eq, hdiv, List.range_succ_eq_map, List.map_cons,
      List.map_map, List.cons.injEq]
    refine ⟨congrArg (BitVec.ofNat 8) (pack8_or_eq_horner (hxs _ (by simp)) (hxs _ (by simp))
      (hxs _ (by simp)) (hxs _ (by simp)) (hxs _ (by simp)) (hxs _ (by simp))
      (hxs _ (by simp)) (hxs _ (by simp))), ?_⟩
    rw [ih rest.length (by simp at hlen; omega) rest rfl (fun b hb => hxs b (by simp [hb]))]
    apply List.map_congr_left; intro byteIdx _
    have g8 : ∀ k, (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest).getD (8 * (byteIdx + 1) + k) 0 =
        rest.getD (8 * byteIdx + k) 0 := fun k => by
      rw [show 8 * (byteIdx + 1) + k = (8 * byteIdx + k) + 8 by omega]; rfl
    simp only [Function.comp, Nat.add_zero, g8 7, g8 6, g8 5, g8 4, g8 3, g8 2, g8 1,
      show (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest).getD (8 * (byteIdx + 1)) 0 =
        rest.getD (8 * byteIdx) 0 from by simpa using g8 0]

private theorem coeffBits_length : ∀ (d coeff : Nat), (coeffBits d coeff).length = d
  | 0, _ => rfl
  | d + 1, _ => by simp [coeffBits, coeffBits_length d]

private theorem coeffBits_getElem :
    ∀ (d coeff : Nat) {k : Nat} (hk : k < d),
      (coeffBits d coeff)[k]'(by rw [coeffBits_length]; exact hk) = (coeff >>> k) &&& 1
  | 0, _, _, hk => absurd hk (by omega)
  | _ + 1, _, 0, _ => by simp [coeffBits, Nat.and_one_is_mod]
  | d + 1, coeff, k + 1, hk => by
    simp only [coeffBits, List.getElem_cons_succ]
    rw [coeffBits_getElem d (coeff / 2) (by omega)]
    simp only [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.pow_succ']

private theorem coeffBits_mem_lt_two :
    ∀ (d coeff b : Nat), b ∈ coeffBits d coeff → b < 2
  | 0, _, _, hb => nomatch hb
  | d + 1, coeff, b, hb =>
    (List.mem_cons.mp hb).elim (fun h => by omega) (coeffBits_mem_lt_two d (coeff / 2) b)

private theorem flatMap_coeffBits_length (d : Nat) (xs : List Nat) :
    (xs.flatMap (coeffBits d)).length = xs.length * d := by
  induction xs with
  | nil => simp
  | cons _ _ ih =>
    simp only [List.flatMap_cons, List.length_append, coeffBits_length, List.length_cons, ih,
      Nat.succ_mul, Nat.add_comm]

private theorem flatMap_coeffBits_getElem (d : Nat) (xs : List Nat) {idx : Nat}
    (hidx : idx < xs.length * d) :
    (xs.flatMap (coeffBits d))[idx]'(by rw [flatMap_coeffBits_length]; exact hidx) =
      ((xs[idx / d]'(by
          have hd : 0 < d := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at hidx
          exact (Nat.div_lt_iff_lt_mul hd).mpr hidx)) >>> (idx % d)) &&& 1 := by
  have hd : 0 < d := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at hidx
  induction xs generalizing idx with
  | nil => simp at hidx
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    by_cases hlt : idx < d
    · rw [List.getElem_append_left (by rw [coeffBits_length]; exact hlt), coeffBits_getElem d x hlt]
      simp [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
    · have hge : d ≤ idx := Nat.le_of_not_lt hlt
      rw [List.getElem_append_right (by rw [coeffBits_length]; exact hge)]
      simp only [coeffBits_length]
      have hidx' : idx - d < xs.length * d := by
        simp only [List.length_cons, Nat.succ_mul] at hidx; omega
      rw [ih hidx']
      simp [Nat.div_eq_sub_div hd hge, Nat.mod_eq_sub_mod hge]

private theorem packBits8_flatMap_coeffBits_eq (d : Nat) {xs : List Nat} (hlen : xs.length = 256) :
    packBits8 (xs.flatMap (coeffBits d)) = byteEncode d (Array.mk xs) := by
  unfold byteEncode
  rw [packBits8_eq _ (fun b hb => by
    rcases List.mem_flatMap.mp hb with ⟨x, _, hbx⟩; exact coeffBits_mem_lt_two d x b hbx)]
  congr 1; apply Array.ext
  · rw [Array.size_ofFn]; change (xs.flatMap (coeffBits d)).length = 256 * d
    rw [flatMap_coeffBits_length, hlen]
  · intro idx h1 h2
    have hidx : idx < xs.length * d := by rw [hlen]; simpa using h2
    have hd : 0 < d := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at hidx
    simp only [Array.getElem_ofFn]
    change (xs.flatMap (coeffBits d))[idx]'h1 = _
    rw [flatMap_coeffBits_getElem d xs hidx]
    simp [Array.getD, (Nat.div_lt_iff_lt_mul hd).mpr hidx]

private theorem bitsValLE_lt_two_pow : ∀ (d : Nat) (bits : List Nat), bitsValLE d bits < 2 ^ d
  | 0, _ => by simp [bitsValLE]
  | d + 1, [] => by simp [bitsValLE]; exact Nat.two_pow_pos _
  | d + 1, _ :: bs => by have := bitsValLE_lt_two_pow d bs; simp only [bitsValLE, Nat.pow_succ]; omega

private theorem bitsValLE_succ :
    ∀ (d : Nat) (bits : List Nat),
      bitsValLE (d + 1) bits = bitsValLE d bits + (bits.getD d 0 % 2) * 2 ^ d
  | 0, [] | 0, _ :: _ | _ + 1, [] => by simp [bitsValLE]
  | d + 1, b :: bs => by
    simp only [bitsValLE, bitsValLE_succ d bs, List.getD_cons_succ]
    rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 2]; omega

private theorem bitsValLE_eq_foldl (bits : List Nat) (hbits : ∀ j, bits.getD j 0 < 2) :
    ∀ (d : Nat),
      bitsValLE d bits = (List.range d).foldl (fun acc k => acc ||| (bits.getD k 0 <<< k)) 0
  | 0 => rfl
  | d + 1 => by
    rw [bitsValLE_succ d bits, List.range_succ, List.foldl_append, List.foldl_cons,
      List.foldl_nil, ← bitsValLE_eq_foldl bits hbits d, Nat.mod_eq_of_lt (hbits d),
      or_shiftLeft_eq_add (bitsValLE_lt_two_pow d bits) (hbits d)]

private theorem decodeChunks_length (d : Nat) :
    ∀ (n : Nat) (bits : List Nat), (decodeChunks d n bits).length = n
  | 0, _ => rfl
  | n + 1, _ => by simp [decodeChunks, forceNat_eq, withDrop_eq, decodeChunks_length d n]

private theorem decodeChunks_add (d : Nat) :
    ∀ (m n : Nat) (bits : List Nat),
      decodeChunks d (m + n) bits =
        decodeChunks d m bits ++ decodeChunks d n (bits.drop (m * d))
  | 0, _, _ => by simp [decodeChunks]
  | m + 1, n, bits => by
    rw [Nat.succ_add]
    simp only [decodeChunks, forceNat_eq, withDrop_eq, List.cons_append, List.cons.injEq, true_and]
    rw [decodeChunks_add d m n (bits.drop d), List.drop_drop, Nat.succ_mul, Nat.add_comm]

private theorem decodeChunks_getElem (d : Nat) :
    ∀ (n : Nat) (bits : List Nat) (_hbits : ∀ j, bits.getD j 0 < 2) {i : Nat} (hi : i < n),
      (decodeChunks d n bits)[i]'(by rw [decodeChunks_length]; exact hi) =
        (List.range d).foldl (fun acc k => acc ||| (bits.getD (i * d + k) 0 <<< k)) 0
  | 0, _, _, _, hi => absurd hi (by omega)
  | _ + 1, bits, hbits, 0, _ => by
    simp [decodeChunks, forceNat_eq, withDrop_eq, bitsValLE_eq_foldl bits hbits d]
  | n + 1, bits, hbits, i + 1, hi => by
    simp only [decodeChunks, forceNat_eq, withDrop_eq, List.getElem_cons_succ]
    rw [decodeChunks_getElem d n (bits.drop d) (fun j => by rw [list_getD_drop]; exact hbits _)
      (by omega)]
    congr 1; funext acc k; rw [list_getD_drop, show d + (i * d + k) = (i + 1) * d + k by nat_ring]

private theorem decodeChunks_eq_byteDecodeRaw (d : Nat) (bs : List (BitVec 8)) :
    Array.mk (decodeChunks d 256 (bytesToBitsList bs)) = byteDecodeRaw d bs := by
  unfold byteDecodeRaw; apply Array.ext
  · simp [decodeChunks_length]
  · intro i h1 h2
    simp only [Array.getElem_ofFn]
    change (decodeChunks d 256 (bytesToBitsList bs))[i]'h1 = _
    rw [decodeChunks_getElem d 256 (bytesToBitsList bs) (bytesToBitsList_getD_lt_two bs)
      (by simpa using h2)]
    congr 1; funext acc k; rw [bytesToBitsList_getD]

/-! ## 5. Direct Byte-Chunk `fastByteEncode` (`d ∈ {1, 4, 5, 10, 11, 12}` + Fallback) -/

@[expose] def fastByteEncode1Aux : Nat → PTree → List (BitVec 8) → List (BitVec 8)
  | 0, .node (.node (.node (.leaf c0) (.leaf c1)) (.node (.leaf c2) (.leaf c3)))
             (.node (.node (.leaf c4) (.leaf c5)) (.node (.leaf c6) (.leaf c7))), acc =>
    forceNat
      ((c0 % 2) + 2 * ((c1 % 2) + 2 * ((c2 % 2) + 2 * ((c3 % 2) +
        2 * ((c4 % 2) + 2 * ((c5 % 2) + 2 * ((c6 % 2) + 2 * (c7 % 2))))))))
      fun b => BitVec.ofNat 8 b :: acc
  | d + 1, .node l r, acc => fastByteEncode1Aux d l (fastByteEncode1Aux d r acc)
  | _, _, acc => acc

@[expose] def fastByteEncode4Aux : Nat → PTree → List (BitVec 8) → List (BitVec 8)
  | 0, .node (.leaf a0) (.leaf a1), acc =>
    forceNat ((a0 % 16) + 16 * (a1 % 16)) fun b => BitVec.ofNat 8 b :: acc
  | d + 1, .node l r, acc => fastByteEncode4Aux d l (fastByteEncode4Aux d r acc)
  | _, _, acc => acc

@[expose] def fastByteEncode5Aux : Nat → PTree → List (BitVec 8) → List (BitVec 8)
  | 0, .node (.node (.node (.leaf c0) (.leaf c1)) (.node (.leaf c2) (.leaf c3)))
             (.node (.node (.leaf c4) (.leaf c5)) (.node (.leaf c6) (.leaf c7))), acc =>
    forceNat ((c0 % 32) + 32 * (c1 % 8)) fun b0 =>
    forceNat (((c1 % 32) / 8) + 4 * (c2 % 32) + 128 * (c3 % 2)) fun b1 =>
    forceNat (((c3 % 32) / 2) + 16 * (c4 % 16)) fun b2 =>
    forceNat (((c4 % 32) / 16) + 2 * (c5 % 32) + 64 * (c6 % 4)) fun b3 =>
    forceNat (((c6 % 32) / 4) + 8 * (c7 % 32)) fun b4 =>
    BitVec.ofNat 8 b0 :: BitVec.ofNat 8 b1 :: BitVec.ofNat 8 b2 ::
      BitVec.ofNat 8 b3 :: BitVec.ofNat 8 b4 :: acc
  | d + 1, .node l r, acc => fastByteEncode5Aux d l (fastByteEncode5Aux d r acc)
  | _, _, acc => acc

@[expose] def fastByteEncode10Aux : Nat → PTree → List (BitVec 8) → List (BitVec 8)
  | 0, .node (.node (.leaf c0) (.leaf c1)) (.node (.leaf c2) (.leaf c3)), acc =>
    forceNat (c0 % 256) fun b0 =>
    forceNat (((c0 / 256) % 4) + 4 * (c1 % 64)) fun b1 =>
    forceNat (((c1 / 64) % 16) + 16 * (c2 % 16)) fun b2 =>
    forceNat (((c2 / 16) % 64) + 64 * (c3 % 4)) fun b3 =>
    forceNat ((c3 / 4) % 256) fun b4 =>
    BitVec.ofNat 8 b0 :: BitVec.ofNat 8 b1 :: BitVec.ofNat 8 b2 ::
      BitVec.ofNat 8 b3 :: BitVec.ofNat 8 b4 :: acc
  | d + 1, .node l r, acc => fastByteEncode10Aux d l (fastByteEncode10Aux d r acc)
  | _, _, acc => acc

@[expose] def fastByteEncode11Aux : Nat → PTree → List (BitVec 8) → List (BitVec 8)
  | 0, .node (.node (.node (.leaf c0) (.leaf c1)) (.node (.leaf c2) (.leaf c3)))
             (.node (.node (.leaf c4) (.leaf c5)) (.node (.leaf c6) (.leaf c7))), acc =>
    forceNat (c0 % 256) fun b0 =>
    forceNat (((c0 / 256) % 8) + 8 * (c1 % 32)) fun b1 =>
    forceNat (((c1 / 32) % 64) + 64 * (c2 % 4)) fun b2 =>
    forceNat ((c2 / 4) % 256) fun b3 =>
    forceNat (((c2 / 1024) % 2) + 2 * (c3 % 128)) fun b4 =>
    forceNat (((c3 / 128) % 16) + 16 * (c4 % 16)) fun b5 =>
    forceNat (((c4 / 16) % 128) + 128 * (c5 % 2)) fun b6 =>
    forceNat ((c5 / 2) % 256) fun b7 =>
    forceNat (((c5 / 512) % 4) + 4 * (c6 % 64)) fun b8 =>
    forceNat (((c6 / 64) % 32) + 32 * (c7 % 8)) fun b9 =>
    forceNat ((c7 / 8) % 256) fun b10 =>
    BitVec.ofNat 8 b0 :: BitVec.ofNat 8 b1 :: BitVec.ofNat 8 b2 :: BitVec.ofNat 8 b3 ::
      BitVec.ofNat 8 b4 :: BitVec.ofNat 8 b5 :: BitVec.ofNat 8 b6 :: BitVec.ofNat 8 b7 ::
      BitVec.ofNat 8 b8 :: BitVec.ofNat 8 b9 :: BitVec.ofNat 8 b10 :: acc
  | d + 1, .node l r, acc => fastByteEncode11Aux d l (fastByteEncode11Aux d r acc)
  | _, _, acc => acc

@[expose] def fastByteEncode12Aux : Nat → PTree → List (BitVec 8) → List (BitVec 8)
  | 0, .node (.leaf a0) (.leaf a1), acc =>
    forceNat (a0 % 256) fun b0 =>
    forceNat (((a0 / 256) % 16) + 16 * (a1 % 16)) fun b1 =>
    forceNat ((a1 / 16) % 256) fun b2 =>
    BitVec.ofNat 8 b0 :: BitVec.ofNat 8 b1 :: BitVec.ofNat 8 b2 :: acc
  | d + 1, .node l r, acc => fastByteEncode12Aux d l (fastByteEncode12Aux d r acc)
  | _, _, acc => acc

/-- Closure-free FIPS 203 `ByteEncode_d` on a depth-`8` `PTree`. -/
@[expose] def fastByteEncode (d : Nat) (t : PTree) : List (BitVec 8) :=
  match d with
  | 1 => fastByteEncode1Aux 5 t []
  | 4 => fastByteEncode4Aux 7 t []
  | 5 => fastByteEncode5Aux 5 t []
  | 10 => fastByteEncode10Aux 6 t []
  | 11 => fastByteEncode11Aux 5 t []
  | 12 => fastByteEncode12Aux 7 t []
  | _ => forceListBV8 (packBits8 (t.toList.flatMap (coeffBits d))) id

private theorem fastByteEncodeAux_eq_gen (aux : Nat → PTree → List (BitVec 8) → List (BitVec 8))
    (d shift : Nat) (hdiv : (2 ^ shift * d) % 8 = 0)
    (hstep : ∀ depth l r acc, aux (depth + 1) (.node l r) acc = aux depth l (aux depth r acc))
    (hbase : ∀ t acc, t.IsDepth shift → aux 0 t acc = packBits8 (t.toList.flatMap (coeffBits d)) ++ acc) :
    ∀ (depth : Nat) (t : PTree) (acc : List (BitVec 8)), t.IsDepth (depth + shift) →
      aux depth t acc = packBits8 (t.toList.flatMap (coeffBits d)) ++ acc
  | 0, t, acc, ht => hbase t acc (by simpa using ht)
  | depth + 1, t, acc, ht => by
    have ht' : t.IsDepth ((depth + shift) + 1) := Nat.add_right_comm depth 1 shift ▸ ht
    cases ht' with
    | @node _ l r hl hr =>
      rw [hstep, fastByteEncodeAux_eq_gen aux d shift hdiv hstep hbase depth _ acc hr,
        fastByteEncodeAux_eq_gen aux d shift hdiv hstep hbase depth _ _ hl,
        PTree.toList_node, List.flatMap_append]
      have hmod : (l.toList.flatMap (coeffBits d)).length % 8 = 0 := by
        rw [flatMap_coeffBits_length, PTree.toList_length hl, Nat.pow_add, Nat.mul_assoc,
          Nat.mul_mod, hdiv]; simp
      rw [packBits8_append _ _ hmod, List.append_assoc]

private theorem coeffBits_11 (c : Nat) :
    coeffBits 11 c =
      [c % 2, (c / 2) % 2, (c / 4) % 2, (c / 8) % 2, (c / 16) % 2, (c / 32) % 2,
       (c / 64) % 2, (c / 128) % 2, (c / 256) % 2, (c / 512) % 2, (c / 1024) % 2] := by
  simp only [coeffBits, Nat.div_div_eq_div_mul, Nat.reduceMul]

private theorem packBits8_cons8 (b0 b1 b2 b3 b4 b5 b6 b7 : Nat) (rest : List Nat) :
    packBits8 (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest) =
      BitVec.ofNat 8 (b0 + 2 * (b1 + 2 * (b2 + 2 * (b3 + 2 * (b4 + 2 * (b5 + 2 * (b6 + 2 * b7))))))) ::
        packBits8 rest := by
  simp only [packBits8, forceNat_eq]

private theorem bits8_0 (x : Nat) :
    x % 256 = x % 2 + 2 * (x / 2 % 2 + 2 * (x / 4 % 2 + 2 * (x / 8 % 2 +
      2 * (x / 16 % 2 + 2 * (x / 32 % 2 + 2 * (x / 64 % 2 + 2 * (x / 128 % 2))))))) := by omega
private theorem bits8_1 (a b : Nat) :
    a % 2 + 2 * (b % 128) = a % 2 + 2 * (b % 2 + 2 * (b / 2 % 2 + 2 * (b / 4 % 2 +
      2 * (b / 8 % 2 + 2 * (b / 16 % 2 + 2 * (b / 32 % 2 + 2 * (b / 64 % 2))))))) := by omega
private theorem bits8_2 (a b : Nat) :
    a % 4 + 4 * (b % 64) = a % 2 + 2 * (a / 2 % 2 + 2 * (b % 2 + 2 * (b / 2 % 2 +
      2 * (b / 4 % 2 + 2 * (b / 8 % 2 + 2 * (b / 16 % 2 + 2 * (b / 32 % 2))))))) := by omega
private theorem bits8_3 (a b : Nat) :
    a % 8 + 8 * (b % 32) = a % 2 + 2 * (a / 2 % 2 + 2 * (a / 4 % 2 + 2 * (b % 2 +
      2 * (b / 2 % 2 + 2 * (b / 4 % 2 + 2 * (b / 8 % 2 + 2 * (b / 16 % 2))))))) := by omega
private theorem bits8_4 (a b : Nat) :
    a % 16 + 16 * (b % 16) = a % 2 + 2 * (a / 2 % 2 + 2 * (a / 4 % 2 + 2 * (a / 8 % 2 +
      2 * (b % 2 + 2 * (b / 2 % 2 + 2 * (b / 4 % 2 + 2 * (b / 8 % 2))))))) := by omega
private theorem bits8_5 (a b : Nat) :
    a % 32 + 32 * (b % 8) = a % 2 + 2 * (a / 2 % 2 + 2 * (a / 4 % 2 + 2 * (a / 8 % 2 +
      2 * (a / 16 % 2 + 2 * (b % 2 + 2 * (b / 2 % 2 + 2 * (b / 4 % 2))))))) := by omega
private theorem bits8_6 (a b : Nat) :
    a % 64 + 64 * (b % 4) = a % 2 + 2 * (a / 2 % 2 + 2 * (a / 4 % 2 + 2 * (a / 8 % 2 +
      2 * (a / 16 % 2 + 2 * (a / 32 % 2 + 2 * (b % 2 + 2 * (b / 2 % 2))))))) := by omega
private theorem bits8_7 (a b : Nat) :
    a % 128 + 128 * (b % 2) = a % 2 + 2 * (a / 2 % 2 + 2 * (a / 4 % 2 + 2 * (a / 8 % 2 +
      2 * (a / 16 % 2 + 2 * (a / 32 % 2 + 2 * (a / 64 % 2 + 2 * (b % 2))))))) := by omega

private theorem encode11_base (c0 c1 c2 c3 c4 c5 c6 c7 : Nat) (acc : List (BitVec 8)) :
    fastByteEncode11Aux 0
      (.node (.node (.node (.leaf c0) (.leaf c1)) (.node (.leaf c2) (.leaf c3)))
             (.node (.node (.leaf c4) (.leaf c5)) (.node (.leaf c6) (.leaf c7)))) acc =
    packBits8 ([c0, c1, c2, c3, c4, c5, c6, c7].flatMap (coeffBits 11)) ++ acc := by
  simp only [fastByteEncode11Aux, forceNat_eq, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, coeffBits_11, List.cons_append, List.nil_append, packBits8_cons8,
    packBits8, List.cons.injEq, and_true]
  refine ⟨congrArg _ (bits8_0 c0), ?_, ?_, ?_, congrArg _ (bits8_1 (c2 / 1024) c3), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [Nat.div_div_eq_div_mul, Nat.reduceMul] using congrArg (BitVec.ofNat 8) (bits8_3 (c0 / 256) c1)
  · simpa only [Nat.div_div_eq_div_mul, Nat.reduceMul] using congrArg (BitVec.ofNat 8) (bits8_6 (c1 / 32) c2)
  · simpa only [Nat.div_div_eq_div_mul, Nat.reduceMul] using congrArg (BitVec.ofNat 8) (bits8_0 (c2 / 4))
  · simpa only [Nat.div_div_eq_div_mul, Nat.reduceMul] using congrArg (BitVec.ofNat 8) (bits8_4 (c3 / 128) c4)
  · simpa only [Nat.div_div_eq_div_mul, Nat.reduceMul] using congrArg (BitVec.ofNat 8) (bits8_7 (c4 / 16) c5)
  · simpa only [Nat.div_div_eq_div_mul, Nat.reduceMul] using congrArg (BitVec.ofNat 8) (bits8_0 (c5 / 2))
  · simpa only [Nat.div_div_eq_div_mul, Nat.reduceMul] using congrArg (BitVec.ofNat 8) (bits8_2 (c5 / 512) c6)
  · simpa only [Nat.div_div_eq_div_mul, Nat.reduceMul] using congrArg (BitVec.ofNat 8) (bits8_5 (c6 / 64) c7)
  · simpa only [Nat.div_div_eq_div_mul, Nat.reduceMul] using congrArg (BitVec.ofNat 8) (bits8_0 (c7 / 8))

theorem fastByteEncode_eq (d : Nat) {t : PTree} (ht : t.IsDepth 8) :
    fastByteEncode d t = byteEncode d t.toPoly := by
  have hlen : t.toList.length = 256 := PTree.toList_length ht
  have finish : ∀ {k : Nat} {aux : Nat → PTree → List (BitVec 8) → List (BitVec 8)},
      aux k t [] = packBits8 (t.toList.flatMap (coeffBits d)) ++ [] →
      aux k t [] = byteEncode d t.toPoly := fun h => by
    rw [h, List.append_nil]; exact packBits8_flatMap_coeffBits_eq d hlen
  unfold fastByteEncode; split
  · exact finish (fastByteEncodeAux_eq_gen fastByteEncode1Aux 1 3 rfl (fun _ _ _ _ => rfl) (fun
      | _, _, .node (.node (.node (.leaf _) (.leaf _)) (.node (.leaf _) (.leaf _)))
                    (.node (.node (.leaf _) (.leaf _)) (.node (.leaf _) (.leaf _))) => by
        simp [fastByteEncode1Aux, forceNat_eq, PTree.toList_node, PTree.toList_leaf, coeffBits, packBits8])
      5 t [] ht)
  · exact finish (fastByteEncodeAux_eq_gen fastByteEncode4Aux 4 1 rfl (fun _ _ _ _ => rfl) (fun
      | _, _, .node (.leaf _) (.leaf _) => by
        simp only [fastByteEncode4Aux, forceNat_eq, PTree.toList_node, PTree.toList_leaf,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, coeffBits, List.cons_append,
          List.nil_append, packBits8, List.cons.injEq, and_true, Nat.div_div_eq_div_mul, Nat.reduceMul]
        congr 1; omega) 7 t [] ht)
  · exact finish (fastByteEncodeAux_eq_gen fastByteEncode5Aux 5 3 rfl (fun _ _ _ _ => rfl) (fun
      | _, _, .node (.node (.node (.leaf _) (.leaf _)) (.node (.leaf _) (.leaf _)))
                    (.node (.node (.leaf _) (.leaf _)) (.node (.leaf _) (.leaf _))) => by
        simp only [fastByteEncode5Aux, forceNat_eq, PTree.toList_node, PTree.toList_leaf,
          List.cons_append, List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          coeffBits, packBits8, List.cons.injEq, and_true, Nat.div_div_eq_div_mul, Nat.reduceMul]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (congr 1; omega)) 5 t [] ht)
  · exact finish (fastByteEncodeAux_eq_gen fastByteEncode10Aux 10 2 rfl (fun _ _ _ _ => rfl) (fun
      | _, _, .node (.node (.leaf _) (.leaf _)) (.node (.leaf _) (.leaf _)) => by
        simp only [fastByteEncode10Aux, forceNat_eq, PTree.toList_node, PTree.toList_leaf,
          List.cons_append, List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          coeffBits, packBits8, List.cons.injEq, and_true, Nat.div_div_eq_div_mul, Nat.reduceMul]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (congr 1; omega)) 6 t [] ht)
  · exact finish (fastByteEncodeAux_eq_gen fastByteEncode11Aux 11 3 rfl (fun _ _ _ _ => rfl) (fun
      | _, acc, .node (.node (.node (.leaf c0) (.leaf c1)) (.node (.leaf c2) (.leaf c3)))
                      (.node (.node (.leaf c4) (.leaf c5)) (.node (.leaf c6) (.leaf c7))) => by
        simpa only [PTree.toList_node, PTree.toList_leaf, List.cons_append, List.nil_append]
          using encode11_base c0 c1 c2 c3 c4 c5 c6 c7 acc) 5 t [] ht)
  · exact finish (fastByteEncodeAux_eq_gen fastByteEncode12Aux 12 1 rfl (fun _ _ _ _ => rfl) (fun
      | _, _, .node (.leaf _) (.leaf _) => by
        simp only [fastByteEncode12Aux, forceNat_eq, PTree.toList_node, PTree.toList_leaf,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, coeffBits, List.cons_append,
          List.nil_append, packBits8, List.cons.injEq, and_true, Nat.div_div_eq_div_mul, Nat.reduceMul]
        refine ⟨?_, ?_, ?_⟩ <;> (congr 1; omega)) 7 t [] ht)
  · rw [forceListBV8_eq, id_eq]; exact packBits8_flatMap_coeffBits_eq d hlen

theorem fastByteEncodePoly_eq (d : Nat) (f : Poly) :
    fastByteEncode d (PTree.ofPoly f) = byteEncode d f := by
  rw [fastByteEncode_eq d (PTree.ofPoly_isDepth f)]; unfold byteEncode; apply congrArg bitsToBytes
  apply Array.ext
  · rw [Array.size_ofFn, Array.size_ofFn]
  · intro idx _ h2; simp only [Array.getElem_ofFn]
    have hidx : idx < 256 * d := by rw [Array.size_ofFn] at h2; exact h2
    have hd : 0 < d := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at hidx
    rw [ofPoly_getD_eq f ((Nat.div_lt_iff_lt_mul hd).mpr hidx)]

/-- Fused `Compress_d` + `ByteEncode_d` on a depth-`8` `PTree`. -/
@[expose] def fastCompressAndEncode (d : Nat) (t : PTree) : List (BitVec 8) :=
  fastByteEncode d (fastPolyCompress d t)

theorem fastCompressAndEncode_eq (d : Nat) {t : PTree} (ht : t.IsDepth 8) :
    fastCompressAndEncode d t = compressAndEncode d t.toPoly := by
  unfold fastCompressAndEncode compressAndEncode
  rw [fastByteEncode_eq d (fastPolyCompress_isDepth d ht), fastPolyCompress_eq d t]

theorem fastCompressAndEncodePoly_eq (d : Nat) (f : Poly) :
    fastCompressAndEncode d (PTree.ofPoly f) = compressAndEncode d f := by
  rw [fastCompressAndEncode_eq d (PTree.ofPoly_isDepth f)]
  unfold compressAndEncode byteEncode; apply congrArg bitsToBytes
  apply Array.ext
  · rw [Array.size_ofFn, Array.size_ofFn]
  · intro idx _ h2; simp only [Array.getElem_ofFn]
    have hidx : idx < 256 * d := by rw [Array.size_ofFn] at h2; exact h2
    have hd : 0 < d := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at hidx
    have hj : idx / d < 256 := (Nat.div_lt_iff_lt_mul hd).mpr hidx
    have hsz : (PTree.ofPoly f).toPoly.size = 256 := PTree.toPoly_size (PTree.ofPoly_isDepth f)
    have hl : ((PTree.ofPoly f).toPoly.map (compressCoeff d)).getD (idx / d) 0 =
        compressCoeff d (f.getD (idx / d) 0) := by
      have : ((PTree.ofPoly f).toPoly.map (compressCoeff d)).getD (idx / d) 0 =
          compressCoeff d ((PTree.ofPoly f).toPoly.getD (idx / d) 0) := by
        simp [Array.getD, hsz, hj]
      rw [this, ofPoly_getD_eq f hj]
    have hr : (f.map (compressCoeff d)).getD (idx / d) 0 =
        compressCoeff d (f.getD (idx / d) 0) := by
      by_cases hf : idx / d < f.size
      · simp [Array.getD, hf]
      · simp [Array.getD, hf, compressCoeff, mlkemQ]
    rw [hl, hr]

/-! ## 6. Direct Byte-Chunk `fastByteDecodeRaw` / `fastByteDecode` (`d ∈ {1, 4, 5, 10, 11, 12}` + Fallback) -/

@[expose, inline] def nextByte : List (BitVec 8) → Nat × List (BitVec 8)
  | [] => (0, [])
  | b :: bs => forceNat b.toNat fun v => (v, bs)

private theorem nextByte_eq (bs : List (BitVec 8)) :
    nextByte bs = ((bs.getD 0 0#8).toNat, bs.drop 1) := by
  cases bs <;> simp [nextByte, forceNat_eq]

@[expose] def fastByteDecode1Aux : Nat → List (BitVec 8) → PTree × List (BitVec 8)
  | 0, bs =>
    match nextByte bs with
    | (b, rest) =>
      forceNat (b % 2) fun c0 => forceNat ((b / 2) % 2) fun c1 =>
      forceNat ((b / 4) % 2) fun c2 => forceNat ((b / 8) % 2) fun c3 =>
      forceNat ((b / 16) % 2) fun c4 => forceNat ((b / 32) % 2) fun c5 =>
      forceNat ((b / 64) % 2) fun c6 => forceNat ((b / 128) % 2) fun c7 =>
      (.node (.node (.node (.leaf c0) (.leaf c1)) (.node (.leaf c2) (.leaf c3)))
             (.node (.node (.leaf c4) (.leaf c5)) (.node (.leaf c6) (.leaf c7))), rest)
  | d + 1, bs =>
    match fastByteDecode1Aux d bs with
    | (l, bs1) => match fastByteDecode1Aux d bs1 with | (r, bs2) => (.node l r, bs2)

@[expose] def fastByteDecode4Aux : Nat → List (BitVec 8) → PTree × List (BitVec 8)
  | 0, bs =>
    match nextByte bs with
    | (b, rest) => forceNat (b % 16) fun c0 => forceNat (b / 16) fun c1 => (.node (.leaf c0) (.leaf c1), rest)
  | d + 1, bs =>
    match fastByteDecode4Aux d bs with
    | (l, bs1) => match fastByteDecode4Aux d bs1 with | (r, bs2) => (.node l r, bs2)

@[expose] def fastByteDecode5Aux : Nat → List (BitVec 8) → PTree × List (BitVec 8)
  | 0, bs =>
    let (b0, bs1) := nextByte bs; let (b1, bs2) := nextByte bs1
    let (b2, bs3) := nextByte bs2; let (b3, bs4) := nextByte bs3
    let (b4, rest) := nextByte bs4
    forceNat (b0 % 32) fun c0 => forceNat ((b0 / 32) + 8 * (b1 % 4)) fun c1 =>
    forceNat ((b1 / 4) % 32) fun c2 => forceNat ((b1 / 128) + 2 * (b2 % 16)) fun c3 =>
    forceNat ((b2 / 16) + 16 * (b3 % 2)) fun c4 => forceNat ((b3 / 2) % 32) fun c5 =>
    forceNat ((b3 / 64) + 4 * (b4 % 8)) fun c6 => forceNat (b4 / 8) fun c7 =>
    (.node (.node (.node (.leaf c0) (.leaf c1)) (.node (.leaf c2) (.leaf c3)))
           (.node (.node (.leaf c4) (.leaf c5)) (.node (.leaf c6) (.leaf c7))), rest)
  | d + 1, bs =>
    match fastByteDecode5Aux d bs with
    | (l, bs1) => match fastByteDecode5Aux d bs1 with | (r, bs2) => (.node l r, bs2)

@[expose] def fastByteDecode10Aux : Nat → List (BitVec 8) → PTree × List (BitVec 8)
  | 0, bs =>
    let (b0, bs1) := nextByte bs; let (b1, bs2) := nextByte bs1
    let (b2, bs3) := nextByte bs2; let (b3, bs4) := nextByte bs3
    let (b4, rest) := nextByte bs4
    forceNat (b0 + 256 * (b1 % 4)) fun c0 => forceNat ((b1 / 4) + 64 * (b2 % 16)) fun c1 =>
    forceNat ((b2 / 16) + 16 * (b3 % 64)) fun c2 => forceNat ((b3 / 64) + 4 * b4) fun c3 =>
    (.node (.node (.leaf c0) (.leaf c1)) (.node (.leaf c2) (.leaf c3)), rest)
  | d + 1, bs =>
    match fastByteDecode10Aux d bs with
    | (l, bs1) => match fastByteDecode10Aux d bs1 with | (r, bs2) => (.node l r, bs2)

@[expose] def fastByteDecode11Aux : Nat → List (BitVec 8) → PTree × List (BitVec 8)
  | 0, bs =>
    let (b0, bs1) := nextByte bs; let (b1, bs2) := nextByte bs1
    let (b2, bs3) := nextByte bs2; let (b3, bs4) := nextByte bs3
    let (b4, bs5) := nextByte bs4; let (b5, bs6) := nextByte bs5
    let (b6, bs7) := nextByte bs6; let (b7, bs8) := nextByte bs7
    let (b8, bs9) := nextByte bs8; let (b9, bs10) := nextByte bs9
    let (b10, rest) := nextByte bs10
    forceNat (b0 + 256 * (b1 % 8)) fun c0 =>
    forceNat ((b1 / 8) + 32 * (b2 % 64)) fun c1 =>
    forceNat ((b2 / 64) + 4 * b3 + 1024 * (b4 % 2)) fun c2 =>
    forceNat ((b4 / 2) + 128 * (b5 % 16)) fun c3 =>
    forceNat ((b5 / 16) + 16 * (b6 % 128)) fun c4 =>
    forceNat ((b6 / 128) + 2 * b7 + 512 * (b8 % 4)) fun c5 =>
    forceNat ((b8 / 4) + 64 * (b9 % 32)) fun c6 =>
    forceNat ((b9 / 32) + 8 * b10) fun c7 =>
    (.node (.node (.node (.leaf c0) (.leaf c1)) (.node (.leaf c2) (.leaf c3)))
           (.node (.node (.leaf c4) (.leaf c5)) (.node (.leaf c6) (.leaf c7))), rest)
  | d + 1, bs =>
    match fastByteDecode11Aux d bs with
    | (l, bs1) => match fastByteDecode11Aux d bs1 with | (r, bs2) => (.node l r, bs2)

@[expose] def fastByteDecode12Aux : Nat → List (BitVec 8) → PTree × List (BitVec 8)
  | 0, bs =>
    let (b0, bs1) := nextByte bs; let (b1, bs2) := nextByte bs1
    let (b2, rest) := nextByte bs2
    forceNat (b0 + 256 * (b1 % 16)) fun c0 => forceNat ((b1 / 16) + 16 * b2) fun c1 =>
    (.node (.leaf c0) (.leaf c1), rest)
  | d + 1, bs =>
    match fastByteDecode12Aux d bs with
    | (l, bs1) => match fastByteDecode12Aux d bs1 with | (r, bs2) => (.node l r, bs2)

/-- Closure-free unreduced `ByteDecode_d` directly into a depth-`8` `PTree`. -/
@[expose] def fastByteDecodeRaw (d : Nat) (bs : List (BitVec 8)) : PTree :=
  match d with
  | 1 => (fastByteDecode1Aux 5 bs).1
  | 4 => (fastByteDecode4Aux 7 bs).1
  | 5 => (fastByteDecode5Aux 5 bs).1
  | 10 => (fastByteDecode10Aux 6 bs).1
  | 11 => (fastByteDecode11Aux 5 bs).1
  | 12 => (fastByteDecode12Aux 7 bs).1
  | _ => PTree.ofList (decodeChunks d 256 (bytesToBitsList bs))

/-- Closure-free FIPS 203 `ByteDecode_d` reduced mod `3329` directly into a depth-`8` `PTree`. -/
@[expose] def fastByteDecode (d : Nat) (bs : List (BitVec 8)) : PTree :=
  fastPolyModQ (fastByteDecodeRaw d bs)

/-- Alias for `fastByteDecode` matching `CryptoGames.MLKEM.byteDecodeMod`. -/
abbrev fastByteDecodeMod (d : Nat) (bs : List (BitVec 8)) : PTree :=
  fastByteDecode d bs

private theorem bitsValLE_drop_eq_sum (bs : List (BitVec 8)) (off : Nat) :
    ∀ (d : Nat),
      bitsValLE d ((bytesToBitsList bs).drop off) =
        match d with
        | 0 => 0
        | d' + 1 =>
          bitsValLE d' ((bytesToBitsList bs).drop off) +
            (((bs.getD ((off + d') / 8) 0#8).toNat / 2 ^ ((off + d') % 8)) % 2) * 2 ^ d'
  | 0 => rfl
  | d' + 1 => by
    have hlt : ((bytesToBitsList bs).drop off).getD d' 0 < 2 := by
      rw [list_getD_drop]; exact bytesToBitsList_getD_lt_two bs (off + d')
    rw [bitsValLE_succ d' _, Nat.mod_eq_of_lt hlt, list_getD_drop, bytesToBitsList_getD_eq_div]

private theorem decodeChunks_step (d n : Nat) (bs : List (BitVec 8)) (off : Nat) :
    decodeChunks d (n + 1) ((bytesToBitsList bs).drop off) =
      bitsValLE d ((bytesToBitsList bs).drop off) ::
        decodeChunks d n ((bytesToBitsList bs).drop (off + d)) := by
  simp [decodeChunks, forceNat_eq, withDrop_eq, List.drop_drop, Nat.add_comm]

private theorem getD_drop_zero (bs : List (BitVec 8)) (k : Nat) :
    (bs.drop k).getD 0 0#8 = bs.getD k 0#8 := by
  rw [list_getD_drop, Nat.add_zero]

private theorem fastByteDecodeAux_spec_gen (aux : Nat → List (BitVec 8) → PTree × List (BitVec 8))
    (d shift stride : Nat) (hbits : 8 * stride = 2 ^ shift * d)
    (hstep : ∀ depth bs, aux (depth + 1) bs =
      match aux depth bs with
      | (l, bs1) => match aux depth bs1 with | (r, bs2) => (.node l r, bs2))
    (hbase : ∀ bs,
      (aux 0 bs).1.IsDepth shift ∧
      (aux 0 bs).1.toList = decodeChunks d (2 ^ shift) (bytesToBitsList bs) ∧
      (aux 0 bs).2 = bs.drop stride) :
    ∀ (depth : Nat) (bs : List (BitVec 8)),
      (aux depth bs).1.IsDepth (depth + shift) ∧
      (aux depth bs).1.toList = decodeChunks d (2 ^ (depth + shift)) (bytesToBitsList bs) ∧
      (aux depth bs).2 = bs.drop (stride * 2 ^ depth)
  | 0, bs => by simpa using hbase bs
  | depth + 1, bs => by
    rw [hstep]
    have ih1 := fastByteDecodeAux_spec_gen aux d shift stride hbits hstep hbase depth bs
    rcases h1 : aux depth bs with ⟨l, bs1⟩; rw [h1] at ih1; dsimp only at ih1 ⊢
    have ih2 := fastByteDecodeAux_spec_gen aux d shift stride hbits hstep hbase depth bs1
    rcases h2 : aux depth bs1 with ⟨r, bs2⟩; rw [h2] at ih2; dsimp only at ih2 ⊢
    rcases ih1 with ⟨hd1, hl, hbs1⟩; rcases ih2 with ⟨hd2, hr, hbs2⟩
    refine ⟨Nat.add_right_comm depth shift 1 ▸ .node hd1 hd2, ?_,
      by rw [hbs2, hbs1, List.drop_drop, Nat.pow_succ, Nat.mul_two, Nat.mul_add]⟩
    rw [PTree.toList_node, hl, hr, hbs1, bytesToBitsList_drop]
    have hpow : 2 ^ (depth + 1 + shift) = 2 ^ (depth + shift) + 2 ^ (depth + shift) := by
      rw [Nat.add_right_comm, Nat.pow_succ]; omega
    have hmul : 8 * (stride * 2 ^ depth) = 2 ^ (depth + shift) * d := by
      rw [Nat.pow_add, ← Nat.mul_assoc 8 stride, hbits]; ac_rfl
    rw [hpow, hmul, ← decodeChunks_add]

local macro "decode_base_simp" bs:ident : tactic =>
  `(tactic| (
    simp only [nextByte_eq, List.drop_drop, getD_drop_zero, forceNat_eq]
    have hb0 := (($bs).getD 0 0#8).isLt; have hb1 := (($bs).getD 1 0#8).isLt
    have hb2 := (($bs).getD 2 0#8).isLt; have hb3 := (($bs).getD 3 0#8).isLt
    have hb4 := (($bs).getD 4 0#8).isLt; have hb5 := (($bs).getD 5 0#8).isLt
    have hb6 := (($bs).getD 6 0#8).isLt; have hb7 := (($bs).getD 7 0#8).isLt
    have hb8 := (($bs).getD 8 0#8).isLt; have hb9 := (($bs).getD 9 0#8).isLt
    have hb10 := (($bs).getD 10 0#8).isLt))

local macro "decode_base_list" bs:ident : tactic =>
  `(tactic| (
    rw [show bytesToBitsList $bs = (bytesToBitsList $bs).drop 0 from rfl]
    simp only [PTree.toList_node, PTree.toList_leaf, List.cons_append, List.nil_append,
      show 2 ^ 1 = 2 from rfl, show 2 ^ 2 = 4 from rfl, show 2 ^ 3 = 8 from rfl,
      decodeChunks_step, show ∀ d xs, decodeChunks d 0 xs = [] from fun _ _ => rfl,
      bitsValLE_drop_eq_sum]
    simp only [Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reducePow, Nat.zero_add,
      Nat.add_zero, Nat.pow_zero, Nat.div_one, Nat.mul_one, List.cons.injEq, and_true]))

private theorem fastByteDecodeRaw_spec (d : Nat) (bs : List (BitVec 8)) :
    (fastByteDecodeRaw d bs).IsDepth 8 ∧
    (fastByteDecodeRaw d bs).toList = decodeChunks d 256 (bytesToBitsList bs) := by
  have fin : ∀ {t : PTree} {r}, t.IsDepth 8 ∧ t.toList = decodeChunks d 256 (bytesToBitsList bs) ∧ r →
      t.IsDepth 8 ∧ t.toList = decodeChunks d 256 (bytesToBitsList bs) := fun h => ⟨h.1, h.2.1⟩
  unfold fastByteDecodeRaw; split
  · exact fin (fastByteDecodeAux_spec_gen fastByteDecode1Aux 1 3 1 rfl (fun _ _ => rfl) (fun bs => by
      unfold fastByteDecode1Aux; decode_base_simp bs
      refine ⟨by repeat (first | exact .leaf _ | apply PTree.IsDepth.node), ?_, trivial⟩
      decode_base_list bs) 5 bs)
  · exact fin (fastByteDecodeAux_spec_gen fastByteDecode4Aux 4 1 1 rfl (fun _ _ => rfl) (fun bs => by
      unfold fastByteDecode4Aux; decode_base_simp bs
      refine ⟨.node (.leaf _) (.leaf _), ?_, trivial⟩; decode_base_list bs; exact ⟨by omega, by omega⟩) 7 bs)
  · exact fin (fastByteDecodeAux_spec_gen fastByteDecode5Aux 5 3 5 rfl (fun _ _ => rfl) (fun bs => by
      unfold fastByteDecode5Aux; decode_base_simp bs
      refine ⟨by repeat (first | exact .leaf _ | apply PTree.IsDepth.node), ?_, trivial⟩
      decode_base_list bs; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega) 5 bs)
  · exact fin (fastByteDecodeAux_spec_gen fastByteDecode10Aux 10 2 5 rfl (fun _ _ => rfl) (fun bs => by
      unfold fastByteDecode10Aux; decode_base_simp bs
      refine ⟨.node (.node (.leaf _) (.leaf _)) (.node (.leaf _) (.leaf _)), ?_, trivial⟩
      decode_base_list bs; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega) 6 bs)
  · exact fin (fastByteDecodeAux_spec_gen fastByteDecode11Aux 11 3 11 rfl (fun _ _ => rfl) (fun bs => by
      unfold fastByteDecode11Aux; decode_base_simp bs
      refine ⟨by repeat (first | exact .leaf _ | apply PTree.IsDepth.node), ?_, trivial⟩
      decode_base_list bs; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega) 5 bs)
  · exact fin (fastByteDecodeAux_spec_gen fastByteDecode12Aux 12 1 3 rfl (fun _ _ => rfl) (fun bs => by
      unfold fastByteDecode12Aux; decode_base_simp bs
      refine ⟨.node (.leaf _) (.leaf _), ?_, trivial⟩; decode_base_list bs; exact ⟨by omega, by omega⟩) 7 bs)
  · exact ⟨PTree.ofList_isDepth _, PTree.toList_ofList_of_length (decodeChunks_length d 256 _)⟩

theorem fastByteDecodeRaw_isDepth (d : Nat) (bs : List (BitVec 8)) :
    (fastByteDecodeRaw d bs).IsDepth 8 := (fastByteDecodeRaw_spec d bs).1

theorem fastByteDecodeRaw_eq (d : Nat) (bs : List (BitVec 8)) :
    (fastByteDecodeRaw d bs).toPoly = byteDecodeRaw d bs := by
  unfold PTree.toPoly; rw [(fastByteDecodeRaw_spec d bs).2]; exact decodeChunks_eq_byteDecodeRaw d bs

theorem fastByteDecode_isDepth (d : Nat) (bs : List (BitVec 8)) :
    (fastByteDecode d bs).IsDepth 8 :=
  fastPolyModQ_isDepth (fastByteDecodeRaw_isDepth d bs)

theorem fastByteDecode_eq (d : Nat) (bs : List (BitVec 8)) :
    (fastByteDecode d bs).toPoly = byteDecodeMod d bs := by
  unfold fastByteDecode byteDecodeMod; rw [fastPolyModQ_eq, fastByteDecodeRaw_eq]

/-- Fused `ByteDecode_d` + `Decompress_d` into a depth-`8` `PTree`. -/
@[expose] def fastDecodeAndDecompress (d : Nat) (bs : List (BitVec 8)) : PTree :=
  fastPolyDecompress d (fastByteDecodeRaw d bs)

theorem fastDecodeAndDecompress_isDepth (d : Nat) (bs : List (BitVec 8)) :
    (fastDecodeAndDecompress d bs).IsDepth 8 :=
  fastPolyDecompress_isDepth d (fastByteDecodeRaw_isDepth d bs)

theorem fastDecodeAndDecompress_eq (d : Nat) (bs : List (BitVec 8)) :
    (fastDecodeAndDecompress d bs).toPoly = decodeAndDecompress d bs := by
  unfold fastDecodeAndDecompress decodeAndDecompress
  rw [fastPolyDecompress_eq d (fastByteDecodeRaw_isDepth d bs), fastByteDecodeRaw_eq]

/-! ## 7. Closure-Free `SamplePolyCBD_2` -/

/-- 4-bit nibble lookup for `CBD_2` using a 4-level `Nat.blt` binary decision tree. -/
@[expose] def cbd2Nibble (n : Nat) : Nat :=
  if Nat.blt n 8 then
    if Nat.blt n 4 then
      if Nat.blt n 2 then (if Nat.blt n 1 then 0 else 1)
      else (if Nat.blt n 3 then 1 else 2)
    else
      if Nat.blt n 6 then (if Nat.blt n 5 then 3328 else 0)
      else (if Nat.blt n 7 then 0 else 1)
  else
    if Nat.blt n 12 then
      if Nat.blt n 10 then (if Nat.blt n 9 then 3328 else 0)
      else (if Nat.blt n 11 then 0 else 1)
    else
      if Nat.blt n 14 then (if Nat.blt n 13 then 3327 else 3328)
      else (if Nat.blt n 15 then 3328 else 0)

private theorem cbd2Nibble_table :
    ((List.range 16).all fun n =>
      decide (cbd2Nibble n =
        (((n % 2) + ((n / 2) % 2)) + 3329 - (((n / 4) % 2) + ((n / 8) % 2))) % 3329)) = true := by
  decide +kernel

private theorem cbd2Nibble_eq {n : Nat} (hn : n < 16) :
    cbd2Nibble n =
      (((n % 2) + ((n / 2) % 2)) + mlkemQ - (((n / 4) % 2) + ((n / 8) % 2))) % mlkemQ :=
  of_decide_eq_true (List.all_eq_true.mp cbd2Nibble_table n (List.mem_range.mpr hn))

@[expose] def fastSamplePolyCbd2Aux : Nat → List (BitVec 8) → PTree × List (BitVec 8)
  | 0, bs =>
    match nextByte bs with
    | (b, rest) =>
      forceNat (cbd2Nibble (b % 16)) fun c0 =>
      forceNat (cbd2Nibble (b / 16)) fun c1 =>
      (.node (.leaf c0) (.leaf c1), rest)
  | d + 1, bs =>
    match fastSamplePolyCbd2Aux d bs with
    | (l, bs1) => match fastSamplePolyCbd2Aux d bs1 with | (r, bs2) => (.node l r, bs2)

/-- Closure-free FIPS 203 `SamplePolyCBD_2` (`128` bytes → depth-`8` `PTree`). -/
@[expose] def fastSamplePolyCbd2 (bs : List (BitVec 8)) : PTree :=
  (fastSamplePolyCbd2Aux 7 bs).1

private theorem bytesToBits_drop_getD (bs : List (BitVec 8)) (d k : Nat) :
    (bytesToBits (bs.drop d)).getD k 0 = (bytesToBits bs).getD (8 * d + k) 0 := by
  rw [← bytesToBitsList_getD, ← bytesToBitsList_getD, bytesToBitsList_drop, list_getD_drop]

private theorem fastSamplePolyCbd2Aux_full :
    ∀ (depth : Nat) (bs : List (BitVec 8)),
      (fastSamplePolyCbd2Aux depth bs).1.IsDepth (depth + 1) ∧
      (∀ i, i < 2 ^ (depth + 1) → (fastSamplePolyCbd2Aux depth bs).1.toList.getD i 0 =
        let bits := bytesToBits bs
        ((bits.getD (4 * i) 0 + bits.getD (4 * i + 1) 0) + mlkemQ -
          (bits.getD (4 * i + 2) 0 + bits.getD (4 * i + 3) 0)) % mlkemQ) ∧
      (fastSamplePolyCbd2Aux depth bs).2 = bs.drop (2 ^ depth)
  | 0, bs => by
    unfold fastSamplePolyCbd2Aux; simp only [nextByte_eq, forceNat_eq, Nat.pow_zero]
    have hb := (bs.getD 0 0#8).isLt
    refine ⟨.node (.leaf _) (.leaf _), fun i hi => ?_, trivial⟩
    have hget : ∀ k, (bytesToBits bs).getD k 0 = ((bs.getD (k / 8) 0#8).toNat / 2 ^ (k % 8)) % 2 :=
      fun k => by rw [← bytesToBitsList_getD, bytesToBitsList_getD_eq_div]
    rcases i with _ | _ | i <;> try omega
    all_goals
      simp only [PTree.toList_node, PTree.toList_leaf, List.cons_append, List.nil_append,
        List.getD_cons_zero, List.getD_cons_succ, hget]
      rw [cbd2Nibble_eq (by omega)]
      simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reducePow, Nat.div_one]
      congr 2 <;> omega
  | depth + 1, bs => by
    unfold fastSamplePolyCbd2Aux
    have ih1 := fastSamplePolyCbd2Aux_full depth bs
    rcases h1 : fastSamplePolyCbd2Aux depth bs with ⟨l, bs1⟩; rw [h1] at ih1; dsimp only at ih1 ⊢
    have ih2 := fastSamplePolyCbd2Aux_full depth bs1
    rcases h2 : fastSamplePolyCbd2Aux depth bs1 with ⟨r, bs2⟩; rw [h2] at ih2; dsimp only at ih2 ⊢
    rcases ih1 with ⟨hd1, hl, hbs1⟩; rcases ih2 with ⟨hd2, hr, hbs2⟩
    refine ⟨.node hd1 hd2, ?_, by rw [hbs2, hbs1, List.drop_drop, Nat.pow_succ, Nat.mul_two]⟩
    intro i hi; simp only [PTree.toList_node]
    have hllen := PTree.toList_length hd1; have hrlen := PTree.toList_length hd2
    have hpow : 2 ^ (depth + 2) = 2 ^ (depth + 1) + 2 ^ (depth + 1) := by rw [Nat.pow_succ]; omega
    by_cases hlt : i < 2 ^ (depth + 1)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
        ← List.getD_eq_getElem?_getD]; exact hl i hlt
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
        ← List.getD_eq_getElem?_getD, hllen, hr _ (by omega), hbs1]
      simp only [bytesToBits_drop_getD]
      have h0 : 8 * 2 ^ depth + 4 * (i - 2 ^ (depth + 1)) = 4 * i := by rw [Nat.pow_succ]; omega
      rw [h0, show 8 * 2 ^ depth + (4 * (i - 2 ^ (depth + 1)) + 1) = 4 * i + 1 by omega,
        show 8 * 2 ^ depth + (4 * (i - 2 ^ (depth + 1)) + 2) = 4 * i + 2 by omega,
        show 8 * 2 ^ depth + (4 * (i - 2 ^ (depth + 1)) + 3) = 4 * i + 3 by omega]

theorem fastSamplePolyCbd2_isDepth (bs : List (BitVec 8)) : (fastSamplePolyCbd2 bs).IsDepth 8 :=
  (fastSamplePolyCbd2Aux_full 7 bs).1

theorem fastSamplePolyCbd2_eq (bs : List (BitVec 8)) :
    (fastSamplePolyCbd2 bs).toPoly = samplePolyCbd2 bs := by
  have hd : (fastSamplePolyCbd2 bs).IsDepth 8 := fastSamplePolyCbd2_isDepth bs
  have hspec := (fastSamplePolyCbd2Aux_full 7 bs).2.1
  change ∀ i < 256, (fastSamplePolyCbd2 bs).toList.getD i 0 = _ at hspec
  generalize fastSamplePolyCbd2 bs = t at hd hspec ⊢
  unfold PTree.toPoly samplePolyCbd2; apply Array.ext
  · simp [PTree.toList_length hd]
  · intro i h1 h2; have hi : i < 256 := by rw [Array.size_ofFn] at h2; exact h2
    simp only [Array.getElem_ofFn, List.getElem_toArray]
    have hget : t.toList[i]'h1 = t.toList.getD i 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some]
    rw [hget]; exact hspec i hi

/-! ## 8. Centered `i16` Serialization (`encapsulate1`) -/

@[expose] def fastPolyToCenteredI16BytesAux : PTree → List (BitVec 8) → List (BitVec 8)
  | .leaf v, acc =>
    forceNat (v % 3329) fun c =>
    forceNat (if Nat.ble c 1664 then c else 62207 + c) fun u =>
    forceNat (u % 256) fun lo => forceNat (u / 256) fun hi =>
    BitVec.ofNat 8 lo :: BitVec.ofNat 8 hi :: acc
  | .node l r, acc => fastPolyToCenteredI16BytesAux l (fastPolyToCenteredI16BytesAux r acc)

/-- Closure-free centered signed `i16` little-endian serialization (`512` bytes). -/
@[expose] def fastPolyToCenteredI16Bytes (t : PTree) : List (BitVec 8) :=
  fastPolyToCenteredI16BytesAux t []

private theorem centeredI16Pair_eq (v : Nat) :
    (let c := v % 3329; let u := if Nat.ble c 1664 then c else 62207 + c
     [BitVec.ofNat 8 (u % 256), BitVec.ofNat 8 (u / 256)]) =
    (let c := v % mlkemQ; let s : Int := if c ≤ 1664 then (c : Int) else (c : Int) - 3329
     let w : BitVec 16 := BitVec.ofInt 16 s
     [w.truncate 8, (w >>> 8).truncate 8]) := by
  dsimp only [mlkemQ]; set c := v % 3329; have hc : c < 3329 := Nat.mod_lt v (by decide)
  by_cases hle : c ≤ 1664
  · simp only [Nat.ble_eq.mpr hle, hle, ↓reduceIte, List.cons.injEq, and_true]
    exact ⟨BitVec.eq_of_toNat_eq (by simp [BitVec.truncate]),
      BitVec.eq_of_toNat_eq (by simp [BitVec.truncate, BitVec.toNat_ushiftRight,
        Nat.shiftRight_eq_div_pow]; omega)⟩
  · have hble : Nat.ble c 1664 = false := Bool.eq_false_iff.mpr fun h => hle (Nat.ble_eq.mp h)
    simp only [hble, hle, Bool.false_eq_true, ↓reduceIte, List.cons.injEq, and_true]
    have hw : (BitVec.ofInt 16 ((c : Int) - 3329)).toNat = 62207 + c := by
      rw [BitVec.toNat_ofInt]; omega
    exact ⟨BitVec.eq_of_toNat_eq (by simp [BitVec.truncate, hw]),
      BitVec.eq_of_toNat_eq (by simp [BitVec.truncate, BitVec.toNat_ushiftRight, hw,
        Nat.shiftRight_eq_div_pow])⟩

private theorem fastPolyToCenteredI16BytesAux_eq :
    ∀ (t : PTree) (acc : List (BitVec 8)),
      fastPolyToCenteredI16BytesAux t acc =
        (t.toList.map fun v =>
          let c := v % mlkemQ; let s : Int := if c ≤ 1664 then (c : Int) else (c : Int) - 3329
          let w : BitVec 16 := BitVec.ofInt 16 s
          [w.truncate 8, (w >>> 8).truncate 8]).flatten ++ acc
  | .leaf v, acc => by
    simp only [fastPolyToCenteredI16BytesAux, forceNat_eq, PTree.toList_leaf, List.map_cons,
      List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
    simpa [List.cons_append, List.nil_append] using congrArg (· ++ acc) (centeredI16Pair_eq v)
  | .node l r, acc => by
    simp only [fastPolyToCenteredI16BytesAux, fastPolyToCenteredI16BytesAux_eq r acc,
      fastPolyToCenteredI16BytesAux_eq l _, PTree.toList_node, List.map_append,
      List.flatten_append, List.append_assoc]

theorem fastPolyToCenteredI16Bytes_eq {t : PTree} (ht : t.IsDepth 8) :
    fastPolyToCenteredI16Bytes t = polyToCenteredI16Bytes t.toPoly := by
  unfold fastPolyToCenteredI16Bytes polyToCenteredI16Bytes
  rw [fastPolyToCenteredI16BytesAux_eq t [], List.append_nil]
  congr 1; apply List.ext_getElem
  · simp [PTree.toList_length ht]
  · intro i _ h2; simp only [List.getElem_map, List.getElem_range]
    rw [PTree.toPoly_getD ht (by simpa using h2)]

end

end Symbolic.BugInjection.Proofs.CliExec.FastCrypto.FastNtt
