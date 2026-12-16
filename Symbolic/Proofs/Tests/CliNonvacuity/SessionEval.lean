/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import DY.ALaCarte.Basic
import DyLeanLemmas.DY.Bytes.Basic
public import Mathlib.Data.Subtype
public import Symbolic.Specifications.Refinement.Concretization

/-!
# Computable Kernel Evaluators for `gamma` and `DY.Bytes` Equality

Provides transparent fuel-bounded `DY.Bytes` equality (`beqBareOptFast`, `decEqBytesFast`) and
`Nat`-keyed binary trie structures (`Trie`, `buildDagTrie`, `evalGammaFast`) so `decide +kernel`
reduces concrete symbolic-refinement `Bool` checks directly in the Lean kernel.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Tests.CliNonvacuity.SessionEval

open scoped DY.Libsignal.Composed
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement
  (Ghost OpaqueSymbolSemantics concretizeAll gamma)

unseal DY.Bytes

/-! ## Term Children -/

@[expose] def children (x : DY.BytesF DY.Bytes) : List DY.Bytes :=
  match x with
  | ⟨⟨0, _⟩, _⟩ | ⟨⟨1, _⟩, _⟩ => []
  | ⟨⟨2, _⟩, ⟨⟨0, _⟩, v⟩⟩ => [v.lhs, v.rhs]
  | ⟨⟨3, _⟩, ⟨⟨0, _⟩, v⟩⟩ => [v.sk]
  | ⟨⟨3, _⟩, ⟨⟨1, _⟩, v⟩⟩ => [v.pk, v.sk]
  | ⟨⟨4, _⟩, ⟨⟨0, _⟩, v⟩⟩ => [v.salt, v.ikm]
  | ⟨⟨5, _⟩, ⟨⟨0, _⟩, v⟩⟩ => [v.key, v.iv, v.msg]
  | ⟨⟨6, _⟩, ⟨⟨0, _⟩, v⟩⟩ => [v.input]
  | ⟨⟨7, _⟩, ⟨⟨0, _⟩, v⟩⟩ => [v.key]
  | ⟨⟨8, _⟩, ⟨⟨0, _⟩, v⟩⟩ => [v.sk]
  | ⟨⟨8, _⟩, ⟨⟨1, _⟩, v⟩⟩ => [v.pk, v.entropy]
  | ⟨⟨8, _⟩, ⟨⟨2, _⟩, v⟩⟩ => [v.pk, v.entropy]
  | ⟨⟨8, _⟩, ⟨⟨3, _⟩, v⟩⟩ => [v.sk, v.cipher]
  | ⟨⟨9, _⟩, ⟨⟨0, _⟩, v⟩⟩ => [v.sk]
  | ⟨⟨9, _⟩, ⟨⟨1, _⟩, v⟩⟩ => [v.sk, v.nonce, v.msg]
  | ⟨⟨10, _⟩, ⟨⟨0, _⟩, v⟩⟩ => [v.authKey, v.params]
  | ⟨⟨10, _⟩, ⟨⟨1, _⟩, v⟩⟩ => [v.st, v.coins]
  | ⟨⟨10, _⟩, ⟨⟨2, _⟩, v⟩⟩ => [v.st, v.coins]
  | ⟨⟨10, _⟩, ⟨⟨3, _⟩, v⟩⟩ => [v.st, v.coins]
  | ⟨⟨10, _⟩, ⟨⟨4, _⟩, v⟩⟩ => [v.st, v.msg]
  | ⟨⟨10, _⟩, ⟨⟨5, _⟩, v⟩⟩ => [v.st, v.msg]
  | ⟨⟨10, _⟩, ⟨⟨6, _⟩, v⟩⟩ => [v.authKey, v.params, v.idx]
  | ⟨⟨11, _⟩, ⟨⟨0, _⟩, v⟩⟩ => [v.senderRatchetKey, v.ciphertext, v.pqRatchet]

/-! ## Transparent `beqBareOptFast` and Kernel `DecidableEq` for `DY.Bytes` -/

abbrev ComposedBare := DY.ALaCarte.BareContainer (DY.ALaCarte.Representable.ctors (f := DY.BytesF))

local instance : DecidableEq (DY.ALaCarte.Representable.CtorId DY.BytesF) :=
  DY.ALaCarte.RepresentableDecidableEq.ctorid_deq (f := DY.BytesF)

local instance (id : DY.ALaCarte.Representable.CtorId DY.BytesF) :
    DecidableEq (DY.ALaCarte.Representable.ctors (f := DY.BytesF) id).Data :=
  DY.ALaCarte.RepresentableDecidableEq.ctor_data_deq (f := DY.BytesF) id

@[expose] def beqListOpt {α : Type} (eq : α → α → Option Bool) : List α → List α → Option Bool
  | [], [] => some true
  | a :: as, b :: bs =>
    match eq a b with
    | some true => beqListOpt eq as bs
    | some false => some false
    | none => none
  | _, _ => some false

@[expose] def beqBareOptFast : Nat → ComposedBare → ComposedBare → Option Bool
  | 0, _, _ => none
  | fuel + 1, ⟨id1, d1, as1⟩, ⟨id2, d2, as2⟩ =>
    if hid : id1 = id2 then
      if hid ▸ d1 = d2 then beqListOpt (beqBareOptFast fuel) as1.toList as2.toList
      else some false
    else some false

private theorem beqListOpt_true {α : Type} {eq : α → α → Option Bool} :
    ∀ {l1 l2 : List α}, (∀ a ∈ l1, ∀ b, eq a b = some true → a = b) →
      beqListOpt eq l1 l2 = some true → l1 = l2
  | [], [], _, _ => rfl
  | [], _ :: _, _, h | _ :: _, [], _, h => nomatch h
  | a :: as, b :: bs, ih, h => by
    dsimp only [beqListOpt] at h
    cases heq : eq a b with
    | none => rw [heq] at h; nomatch h
    | some v =>
      cases v with
      | false => rw [heq] at h; nomatch h
      | true =>
        rw [heq] at h
        rw [ih a List.mem_cons_self b heq,
          beqListOpt_true (fun x hx y => ih x (List.mem_cons_of_mem a hx) y) h]

private theorem beqListOpt_false {α : Type} {eq : α → α → Option Bool} :
    ∀ {l1 l2 : List α}, (∀ a ∈ l1, ∀ b, eq a b = some false → a ≠ b) →
      beqListOpt eq l1 l2 = some false → l1 ≠ l2
  | [], [], _, h => nomatch h
  | [], _ :: _, _, _ | _ :: _, [], _, _ => fun h => nomatch h
  | a :: as, b :: bs, ih, h => by
    dsimp only [beqListOpt] at h
    cases heq : eq a b with
    | none => rw [heq] at h; nomatch h
    | some v =>
      cases v with
      | false => intro hl; injection hl with hab _; exact ih a List.mem_cons_self b heq hab
      | true =>
        rw [heq] at h; intro hl; injection hl with _ htail
        exact beqListOpt_false (fun x hx y => ih x (List.mem_cons_of_mem a hx) y) h htail

theorem beqBareOptFast_true :
    ∀ (fuel : Nat) (x y : ComposedBare), beqBareOptFast fuel x y = some true → x = y
  | 0, _, _, h => nomatch h
  | fuel + 1, ⟨id1, d1, ⟨l1⟩⟩, ⟨id2, d2, ⟨l2⟩⟩, h => by
    dsimp only [beqBareOptFast] at h
    split at h
    · next hid =>
      subst hid; split at h
      · next hd =>
        subst hd; congr 2
        exact beqListOpt_true (fun a _ b => beqBareOptFast_true fuel a b) h
      · nomatch h
    · nomatch h

theorem beqBareOptFast_false :
    ∀ (fuel : Nat) (x y : ComposedBare), beqBareOptFast fuel x y = some false → x ≠ y
  | 0, _, _, h => nomatch h
  | fuel + 1, ⟨id1, d1, ⟨l1⟩⟩, ⟨id2, d2, ⟨l2⟩⟩, h => by
    dsimp only [beqBareOptFast] at h
    split at h
    · next hid =>
      subst hid; split at h
      · next hd =>
        subst hd; intro heq; injection heq with _ _ hl; injection hl with hl'
        exact beqListOpt_false (fun a _ b => beqBareOptFast_false fuel a b) h hl'
      · next hd => intro heq; cases heq; exact hd rfl
    · next hid => intro heq; cases heq; exact hid rfl

@[expose] def decEqBytesFast : DecidableEq DY.Bytes := fun a b =>
  match h : beqBareOptFast 256 a.val b.val with
  | some true => isTrue (Subtype.ext (beqBareOptFast_true 256 a.val b.val h))
  | some false =>
    isFalse (fun heq => beqBareOptFast_false 256 a.val b.val h (congrArg Subtype.val heq))
  | none => DY.instDecidableEqBytes a b

theorem instDecidableEqBytes_eq_fast :
    (@DY.instDecidableEqBytes DY.Libsignal.TripleRatchet.HasExecBytes.bytesFunc) = decEqBytesFast := by
  funext a b; exact Subsingleton.elim _ _

theorem instDecidableEqBytes_pq :
    (@DY.instDecidableEqBytes DY.Libsignal.PQXDH.HasExecBytes.bytesFunc) = decEqBytesFast := by
  funext a b; exact Subsingleton.elim _ _

theorem instDecidableEqBytes_composed :
    (@DY.instDecidableEqBytes DY.Libsignal.Composed.instBytesFunctor_symbolic) = decEqBytesFast := by
  funext a b; exact Subsingleton.elim _ _

/-! ## `Nat`-Keyed Binary `Trie` and `buildDagTrie` -/

inductive Trie (α : Type) where
  | leaf (bucket : List α)
  | branch (lo hi : Trie α)

@[expose] def emptyTrie {α : Type} : Nat → Trie α
  | 0 => .leaf []
  | d + 1 => .branch (emptyTrie d) (emptyTrie d)

@[expose] def trieBucket {α : Type} : Trie α → Nat → List α
  | .leaf bs, _ => bs
  | .branch lo hi, h =>
    if Nat.beq (h % 2) 0 then trieBucket lo (h / 2) else trieBucket hi (h / 2)

@[expose] def trieInsert {α : Type} : Trie α → Nat → α → Trie α
  | .leaf bs, _, x => .leaf (x :: bs)
  | .branch lo hi, h, x =>
    if Nat.beq (h % 2) 0 then .branch (trieInsert lo (h / 2) x) hi
    else .branch lo (trieInsert hi (h / 2) x)

@[expose] def trieToList {α : Type} : Trie α → List α
  | .leaf bs => bs
  | .branch lo hi => trieToList lo ++ trieToList hi

theorem trieBucket_mem_toList {α : Type} :
    ∀ (t : Trie α) (h : Nat) {x : α}, x ∈ trieBucket t h → x ∈ trieToList t
  | .leaf _, _, _, hx => hx
  | .branch lo hi, h, _, hx => by
    dsimp only [trieBucket, trieToList] at hx ⊢
    split at hx
    · exact List.mem_append_left _ (trieBucket_mem_toList lo (h / 2) hx)
    · exact List.mem_append_right _ (trieBucket_mem_toList hi (h / 2) hx)

theorem mem_trieToList_insert {α : Type} : ∀ (t : Trie α) (h : Nat) (x y : α),
      y ∈ trieToList (trieInsert t h x) ↔ y = x ∨ y ∈ trieToList t
  | .leaf bs, _, x, y => by simp [trieInsert, trieToList]
  | .branch lo hi, h, x, y => by
    cases hbit : Nat.beq (h % 2) 0 <;>
      simp [trieInsert, trieToList, hbit, mem_trieToList_insert, or_left_comm, or_assoc]

private theorem mem_trieBucket_insert_eq {α : Type} :
    ∀ (t : Trie α) (h : Nat) (x : α), x ∈ trieBucket (trieInsert t h x) h
  | .leaf _, _, _ => List.mem_cons_self
  | .branch lo hi, h, x => by
    cases hbit : Nat.beq (h % 2) 0 <;>
      simp [trieInsert, trieBucket, hbit, mem_trieBucket_insert_eq]

private theorem mem_trieBucket_insert_of_mem {α : Type} : ∀ (t : Trie α) (h k : Nat) (x y : α),
      y ∈ trieBucket t k → y ∈ trieBucket (trieInsert t h x) k
  | .leaf _, _, _, _, _, hy => List.mem_cons_of_mem _ hy
  | .branch lo hi, h, k, x, y, hy => by
    cases hbit : Nat.beq (h % 2) 0 <;> cases kbit : Nat.beq (k % 2) 0 <;>
      simp only [trieInsert, trieBucket, hbit, kbit, ↓reduceIte, Bool.false_eq_true] at hy ⊢
    · exact mem_trieBucket_insert_of_mem hi _ _ x y hy
    · exact hy
    · exact hy
    · exact mem_trieBucket_insert_of_mem lo _ _ x y hy

theorem foldl_memoTrie_mem {α : Type} (f : α → Nat) : ∀ (xs : List α) (mt : Trie α),
      ∀ m, (m ∈ xs ∨ m ∈ trieBucket mt (f m)) →
        m ∈ trieBucket (xs.foldl (fun acc x => trieInsert acc (f x) x) mt) (f m)
  | [], _, _, hm => hm.elim (fun h => nomatch h) id
  | x :: xs, mt, m, hm =>
    foldl_memoTrie_mem f xs (trieInsert mt (f x) x) m <| by
      rcases hm with hmem | hbuck
      · rcases List.mem_cons.mp hmem with rfl | hrest
        · exact Or.inr (mem_trieBucket_insert_eq mt (f m) m)
        · exact Or.inl hrest
      · exact Or.inr (mem_trieBucket_insert_of_mem mt (f x) (f m) x m hbuck)

@[expose] def forceTrieOnce {α β : Type} : Trie α → (Trie α → β) → β
  | .leaf bs, k => k (.leaf bs)
  | .branch lo hi, k => k (.branch lo hi)

theorem forceTrieOnce_eq {α β : Type} (t : Trie α) (k : Trie α → β) : forceTrieOnce t k = k t := by
  cases t <;> rfl

@[expose] def withForcedList {α β : Type} : List α → List α → (List α → β) → β
  | [], acc, k => k acc.reverse
  | x :: xs, acc, k => withForcedList xs (x :: acc) k

theorem withForcedList_eq {α β : Type} (k : List α → β) :
    ∀ (xs acc : List α), withForcedList xs acc k = k (acc.reverse ++ xs)
  | [], acc => by simp [withForcedList]
  | x :: xs, acc => by
    simp [withForcedList, withForcedList_eq k xs (x :: acc), List.reverse_cons, List.append_assoc]

@[expose] def hashTermNat : Nat → DY.Bytes → Nat
  | 0, _ => 7
  | fuel + 1, b =>
    match b.view? DY.BytesF with
    | none => 0
    | some x =>
      match x with
      | ⟨⟨0, _⟩, v⟩ => (v.timestamp * 257 + v.size + 3) % 65521
      | ⟨⟨1, _⟩, ⟨⟨0, _⟩, v⟩⟩ =>
        let b0 := if h0 : 0 < v.lit.size then v.lit[0].toNat else 0
        (v.lit.size * 131 + b0 + 5) % 65521
      | _ =>
        (children x).foldl (fun h y => (h * 131 + hashTermNat fuel y) % 65521)
          ((if x.1.val ≥ 7 then x.1.val + 1 else x.1.val) * 17 + 100)

structure DagEntry where
  hash : Nat
  rank : Nat := 0
  term : DY.Bytes
  bytes : HwBytes
  shape : DY.Bytes
  selfMemo : List (DY.Bytes × DY.Bytes × HwBytes)

def bucketLookup (bs : List DagEntry) (h : Nat) (b : DY.Bytes) : Option DagEntry :=
  match bs with
  | [] => none
  | e :: rest =>
    if Nat.beq e.hash h && beqBareOptFast 256 b.val e.term.val == some true then some e
    else bucketLookup rest h b

def dagTrieLookupH (t : Trie DagEntry) (h : Nat) (b : DY.Bytes) : Option DagEntry :=
  bucketLookup (trieBucket t h) h b

def dagTrieLookup (t : Trie DagEntry) (b : DY.Bytes) : Option DagEntry :=
  dagTrieLookupH t (hashTermNat 8 b) b

def buildDagTrie : Nat → ExternInterpretation → OpaqueSymbolSemantics → Ghost →
    Trie DagEntry → DY.Bytes → Trie DagEntry
  | 0, _, _, _, dag, _ => dag
  | fuel + 1, i, S, g, dag, b =>
    let hb := hashTermNat 8 b
    match dagTrieLookupH dag hb b with
    | some _ => dag
    | none =>
      match b.view? DY.BytesF with
      | none => dag
      | some x =>
        forceTrieOnce ((children x).foldl (buildDagTrie fuel i S g) dag) fun dag' =>
          if (children x).all (fun y => (dagTrieLookup dag' y).isSome) then
            match concretizeAll i S g x (fun y _ =>
              match dagTrieLookup dag' y with
              | some e => { bytes := e.bytes, shape := e.shape, memo := [] }
              | none => { bytes := [], shape := y, memo := [] }) with
            | { bytes := bs, shape := sh, memo := ms } =>
              withForcedList bs [] fun bsLit =>
                withForcedList ms [] fun memoLit =>
                  let rk := (children x).foldl (fun m y =>
                    match dagTrieLookup dag' y with
                    | some ey => Nat.max m (ey.rank + 1)
                    | none => m) 0
                  trieInsert dag' hb
                    { hash := hb, rank := rk, term := b, bytes := bsLit, shape := sh,
                      selfMemo := memoLit }
          else dag'

def dagTrieGamma (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (dag : Trie DagEntry) (b : DY.Bytes) : HwBytes :=
  match dagTrieLookup dag b with
  | some e => e.bytes
  | none => gamma i S g b

def evalGammaFast (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (b : DY.Bytes) : HwBytes :=
  forceTrieOnce (buildDagTrie 256 i S g (emptyTrie 6) b) fun dag => dagTrieGamma i S g dag b

end Symbolic.Proofs.Tests.CliNonvacuity.SessionEval
