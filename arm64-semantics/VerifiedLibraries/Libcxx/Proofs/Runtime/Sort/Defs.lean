/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Logic
public import ProofLib.ABI.V2
public import VerifiedLibraries.Libcxx.Proofs.Pure.Introsort
import ProofLib.IPM

/-!
# Shared Models & `CallSpec` Contracts for LLVM 22 `libc++` `uint16_t*` Sort & Find

Defines the little-endian `uint16_t` array byte encoding (`u16ListBytes`), linear search model
(`firstMatchIdx`), all 6 placement-generic `CallSpec` contracts:
- `stdFindVecU16Spec` (`std::__1::__find_vectorized<[const] uint16_t, uint16_t>`)
- `stdInsertionSortIncompleteU16Spec` (`std::__1::__insertion_sort_incomplete<uint16_t*>`)
- `stdBitsetPartitionU16Spec` (`std::__1::__bitset_partition<uint16_t*>`)
- `stdPartialSortImplU16Spec` (`std::__1::__partial_sort_impl<uint16_t*>`)
- `stdIntrosortU16Spec` (`std::__1::__introsort<uint16_t*>`)
- `stdSortU16Spec` (`std::__1::__sort<uint16_t*>`)

Also provides array focus/splitting separation-logic helpers (`u16Array_focus_elem`,
`u16Array_split_at`, `u16Array_split3`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Libcxx.Sort

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open VerifiedLibraries.Libcxx.Pure.Introsort

/-! ## 1. Pure `uint16_t` Array & Linear Search Models -/

/-- Little-endian byte encoding of a `List (BitVec 16)`. -/
@[expose] def u16ListBytes (xs : List (BitVec 16)) : List (BitVec 8) :=
  xs.flatMap Arm64.leBytes16

/-- Index of the first element in `xs` equal to `needle`, or `xs.length` if absent. -/
@[expose] def firstMatchIdx : List (BitVec 16) → BitVec 16 → Nat
  | [], _ => 0
  | x :: xs, needle => if x == needle then 0 else 1 + firstMatchIdx xs needle

theorem u16ListBytes_nil : u16ListBytes [] = [] := rfl

theorem u16ListBytes_cons (x : BitVec 16) (xs : List (BitVec 16)) :
    u16ListBytes (x :: xs) = Arm64.leBytes16 x ++ u16ListBytes xs := rfl

theorem u16ListBytes_append (xs ys : List (BitVec 16)) :
    u16ListBytes (xs ++ ys) = u16ListBytes xs ++ u16ListBytes ys := by
  simp [u16ListBytes, List.flatMap_append]

theorem u16ListBytes_length (xs : List (BitVec 16)) :
    (u16ListBytes xs).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [u16ListBytes_cons, Arm64.leBytes16, ih]
    omega

theorem leBytes16_length (v : BitVec 16) : (Arm64.leBytes16 v).length = 2 := rfl

theorem firstMatchIdx_le_length (xs : List (BitVec 16)) (needle : BitVec 16) :
    firstMatchIdx xs needle ≤ xs.length := by
  induction xs with
  | nil => simp [firstMatchIdx]
  | cons x xs ih =>
    simp only [firstMatchIdx, List.length_cons]
    split <;> omega

theorem firstMatchIdx_eq_length_iff (xs : List (BitVec 16)) (needle : BitVec 16) :
    firstMatchIdx xs needle = xs.length ↔ xs.contains needle = false := by
  induction xs with
  | nil => simp [firstMatchIdx]
  | cons x xs ih =>
    simp only [firstMatchIdx, List.length_cons, List.contains_cons]
    cases h : (x == needle) with
    | true =>
      have h' : (needle == x) = true := by
        simp only [beq_iff_eq] at h ⊢; exact h.symm
      simp [h']
    | false =>
      have h' : (needle == x) = false := by
        simp only [beq_eq_false_iff_ne] at h ⊢; exact Ne.symm h
      simp only [Bool.false_eq_true, ↓reduceIte, h', Bool.false_or]
      constructor
      · intro heq; exact ih.mp (by omega)
      · intro hni; have := ih.mpr hni; omega

theorem firstMatchIdx_append (xs ys : List (BitVec 16)) (needle : BitVec 16) :
    firstMatchIdx (xs ++ ys) needle =
      if xs.contains needle then firstMatchIdx xs needle else xs.length + firstMatchIdx ys needle := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, firstMatchIdx, List.contains_cons, List.length_cons]
    cases h : (x == needle) with
    | true =>
      have h' : (needle == x) = true := by
        simp only [beq_iff_eq] at h ⊢; exact h.symm
      simp [h']
    | false =>
      have h' : (needle == x) = false := by
        simp only [beq_eq_false_iff_ne] at h ⊢; exact Ne.symm h
      simp only [Bool.false_eq_true, ↓reduceIte, h', Bool.false_or, ih]
      split <;> omega

theorem firstMatchIdx_getElem {xs : List (BitVec 16)} {needle : BitVec 16}
    (hlt : firstMatchIdx xs needle < xs.length) :
    xs[firstMatchIdx xs needle]'hlt = needle := by
  induction xs with
  | nil => simp at hlt
  | cons x xs ih =>
    simp only [firstMatchIdx] at hlt ⊢
    split at hlt
    · rename_i h
      simp only [h, ↓reduceIte, List.getElem_cons_zero]
      exact beq_iff_eq.mp h
    · rename_i h
      have hf : (x == needle) = false := Bool.eq_false_iff.mpr h
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      have hlt' : firstMatchIdx xs needle < xs.length := by simp at hlt; omega
      have hidx : 1 + firstMatchIdx xs needle = firstMatchIdx xs needle + 1 := by omega
      simp only [hidx, List.getElem_cons_succ]
      exact ih hlt'

theorem firstMatchIdx_ne_before {xs : List (BitVec 16)} {needle : BitVec 16}
    {i : Nat} (hi : i < firstMatchIdx xs needle) (hlt : i < xs.length) :
    xs[i]'hlt ≠ needle := by
  induction xs generalizing i with
  | nil => simp at hlt
  | cons x xs ih =>
    simp only [firstMatchIdx] at hi
    split at hi
    · omega
    · rename_i h
      cases i with
      | zero => exact beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr h)
      | succ k => exact ih (by omega) (by simpa using hlt)

/-! ## 2. Public `CallSpec` Contracts -/

/-- `CallSpec` for `std::__1::__find_vectorized<[const] uint16_t, uint16_t>(first, last, val)`. -/
@[expose, reducible] def stdFindVecU16Spec (dq : Dfrac) (xs : List (BitVec 16))
    (mcs : Nat := 0) : CallSpec :=
  .fn3 (stackNeed := mcs)
    (pre := fun first last _ =>
      ptsTo first dq (u16ListBytes xs) ∗
      ⌜last = first + BitVec.ofNat 64 (2 * xs.length)⌝)
    (post := fun first last val64 r0 =>
      let val := BitVec.truncate 16 val64
      ptsTo first dq (u16ListBytes xs) ∗
      ⌜r0 = first + BitVec.ofNat 64 (2 * firstMatchIdx xs val) ∧
        (r0 == last) = !(xs.contains val)⌝)

/-- `CallSpec` for `std::__1::__insertion_sort_incomplete<uint16_t*>(first, last)`. -/
@[expose, reducible] def stdInsertionSortIncompleteU16Spec
    (xs : List (BitVec 16)) (mcs : Nat := 0) : CallSpec :=
  .fn2 (stackNeed := mcs)
    (pre := fun first last =>
      ⌜last = first + BitVec.ofNat 64 (2 * xs.length)⌝ ∗
      ptsTo first .full (u16ListBytes xs))
    (post := fun first _ ret =>
      ∃ₛ ys : List (BitVec 16),
        ⌜ys.Perm xs ∧ (ret.getLsbD 0 = true → ys.Pairwise (· ≤ ·))⌝ ∗
        ptsTo first .full (u16ListBytes ys))

/-- `CallSpec` for `std::__1::__bitset_partition<uint16_t*>(first, last)`. -/
@[expose, reducible] def stdBitsetPartitionU16Spec
    (xs : List (BitVec 16)) (mcs : Nat := 0) : CallSpec :=
  .fn2_pair (stackNeed := mcs)
    (pre := fun first last =>
      ⌜last = first + BitVec.ofNat 64 (2 * xs.length) ∧ 2 ≤ xs.length⌝ ∗
      ptsTo first .full (u16ListBytes xs))
    (post := fun first _ r0 _ =>
      ∃ₛ ys : List (BitVec 16), ∃ₛ k : Nat,
        ⌜ys.Perm xs ∧ k < ys.length ∧
          r0 = first + BitVec.ofNat 64 (2 * k) ∧
          (∀ i, i < k → ys[i]! ≤ ys[k]!) ∧
          (∀ j, k < j → j < ys.length → ys[k]! ≤ ys[j]!)⌝ ∗
        ptsTo first .full (u16ListBytes ys))

/-- `CallSpec` for `std::__1::__partial_sort_impl<uint16_t*>(first, last, last)` (full heapsort). -/
@[expose, reducible] def stdPartialSortImplU16Spec
    (xs : List (BitVec 16)) (mcs : Nat := 0) : CallSpec :=
  .fn3 (stackNeed := mcs)
    (pre := fun first middle last =>
      ⌜middle = last ∧ last = first + BitVec.ofNat 64 (2 * xs.length)⌝ ∗
      ptsTo first .full (u16ListBytes xs))
    (post := fun first _ _ r0 =>
      ∃ₛ sorted : List (BitVec 16),
        ⌜sorted.Perm xs ∧ sorted.Pairwise (· ≤ ·) ∧
          r0 = first + BitVec.ofNat 64 (2 * xs.length)⌝ ∗
        ptsTo first .full (u16ListBytes sorted))

/-- `CallSpec` for `std::__1::__introsort<uint16_t*>(first, last, comp, depth, leftmost)`. -/
@[expose, reducible] def stdIntrosortU16Spec
    (xs : List (BitVec 16)) (depth : Nat) (leftmost : Bool)
    (dqSent : Dfrac) (sentVal : BitVec 16) (stackNeed : Nat) : CallSpec :=
  .fn5_void (stackNeed := stackNeed)
    (pre := fun first last _ aDepth aLeftmost =>
      ⌜last = first + BitVec.ofNat 64 (2 * xs.length) ∧
        aDepth = BitVec.ofNat 64 depth ∧
        aLeftmost.getLsbD 0 = leftmost ∧
        (leftmost = false → ∀ x ∈ xs, sentVal ≤ x)⌝ ∗
      ptsTo first .full (u16ListBytes xs) ∗
      (if leftmost then emp else ptsTo (first - 2#64) dqSent (Arm64.leBytes16 sentVal)))
    (post := fun first _ _ _ _ =>
      ∃ₛ sorted : List (BitVec 16),
        ⌜sorted.Perm xs ∧ sorted.Pairwise (· ≤ ·)⌝ ∗
        ptsTo first .full (u16ListBytes sorted) ∗
        (if leftmost then emp else ptsTo (first - 2#64) dqSent (Arm64.leBytes16 sentVal)))

/-- `CallSpec` for `std::__1::__sort<uint16_t*>(first, last)`. -/
@[expose, reducible] def stdSortU16Spec (xs : List (BitVec 16)) (stackNeed : Nat) : CallSpec :=
  .fn2_void (stackNeed := stackNeed)
    (pre := fun first last =>
      ⌜last = first + BitVec.ofNat 64 (2 * xs.length)⌝ ∗
      ptsTo first .full (u16ListBytes xs))
    (post := fun first _ =>
      ∃ₛ sorted : List (BitVec 16),
        ⌜sorted.Perm xs ∧ sorted.Pairwise (· ≤ ·)⌝ ∗
        ptsTo first .full (u16ListBytes sorted))

/-! ## 3. `uint16_t` Array Focus & Split Separation-Logic Helpers -/

theorem u16List_decompose (xs : List (BitVec 16)) (i : Nat) (hi : i < xs.length) :
    xs = xs.take i ++ [xs[i]] ++ xs.drop (i + 1) := by
  have h1 := List.take_append_drop i xs
  have h2 : xs.drop i = xs[i] :: xs.drop (i + 1) := List.drop_eq_getElem_cons hi
  rw [h2] at h1
  have h3 : xs.take i ++ [xs[i]] ++ xs.drop (i + 1) = xs := by
    rw [List.append_assoc]; exact h1
  exact h3.symm

theorem u16List_set_decompose (xs : List (BitVec 16)) (i : Nat) (v : BitVec 16)
    (hi : i < xs.length) :
    xs.set i v = xs.take i ++ [v] ++ xs.drop (i + 1) := by
  rw [List.set_eq_take_append_cons_drop]
  simp [hi, List.append_assoc]

theorem u16Array_focus_elem (base : BitVec 64) (dq : Dfrac) (xs : List (BitVec 16))
    (i : Nat) (hi : i < xs.length) (hBound : 2 * xs.length ≤ 2 ^ 64) :
    ptsTo base dq (u16ListBytes xs) ⊢
      ptsTo (base + BitVec.ofNat 64 (2 * i)) dq (Arm64.leBytes16 xs[i]) ∗
      (∀ₛ v : BitVec 16,
        ptsTo (base + BitVec.ofNat 64 (2 * i)) dq (Arm64.leBytes16 v) -∗
          ptsTo base dq (u16ListBytes (xs.set i v))) := by
  have hdecomp := u16List_decompose xs i hi
  have hlenTake : (u16ListBytes (xs.take i)).length = 2 * i := by
    rw [u16ListBytes_length, List.length_take]; omega
  have hlenDrop : (u16ListBytes (xs.drop (i + 1))).length = 2 * (xs.length - (i + 1)) := by
    rw [u16ListBytes_length, List.length_drop]
  have hbytes : u16ListBytes xs =
      u16ListBytes (xs.take i) ++ (Arm64.leBytes16 xs[i] ++ u16ListBytes (xs.drop (i + 1))) := by
    have h1 : u16ListBytes xs = u16ListBytes (xs.take i ++ [xs[i]] ++ xs.drop (i + 1)) :=
      congrArg u16ListBytes hdecomp
    rw [h1, u16ListBytes_append, u16ListBytes_append, u16ListBytes_cons, u16ListBytes_nil,
      List.append_nil, List.append_assoc]
  rw [hbytes, AtomSep.ptsTo_append (by rw [hlenTake, List.length_append, leBytes16_length, hlenDrop]; omega)]
  rw [hlenTake, AtomSep.ptsTo_append (by rw [leBytes16_length, hlenDrop]; omega)]
  ipm enter as [hPre, [hElem, hPost]]
  ipm goal split left [hElem]
  · ipm goal exact hElem
  · ipm intro pure v, hElem'
    have hbytes' : u16ListBytes (xs.set i v) =
        u16ListBytes (xs.take i) ++ (Arm64.leBytes16 v ++ u16ListBytes (xs.drop (i + 1))) := by
      rw [u16List_set_decompose xs i v hi, u16ListBytes_append, u16ListBytes_append,
        u16ListBytes_cons, u16ListBytes_nil, List.append_nil, List.append_assoc]
    rw [hbytes', AtomSep.ptsTo_append (by rw [hlenTake, List.length_append, leBytes16_length, hlenDrop]; omega)]
    rw [hlenTake, AtomSep.ptsTo_append (by rw [leBytes16_length, hlenDrop]; omega)]
    have hLenV : (Arm64.leBytes16 v).length = (Arm64.leBytes16 xs[i]).length := rfl
    rw [hLenV]
    ipm frame!

theorem u16Array_split_at (base : BitVec 64) (dq : Dfrac) (xs : List (BitVec 16))
    (k : Nat) (hk : k ≤ xs.length) (hBound : 2 * xs.length ≤ 2 ^ 64) :
    ptsTo base dq (u16ListBytes xs) =
      ptsTo base dq (u16ListBytes (xs.take k)) ∗
      ptsTo (base + BitVec.ofNat 64 (2 * k)) dq (u16ListBytes (xs.drop k)) := by
  have h1 : u16ListBytes xs = u16ListBytes (xs.take k) ++ u16ListBytes (xs.drop k) := by
    rw [← u16ListBytes_append, List.take_append_drop]
  have hlenTake : (u16ListBytes (xs.take k)).length = 2 * k := by
    rw [u16ListBytes_length, List.length_take]; omega
  rw [h1, AtomSep.ptsTo_append (by rw [u16ListBytes_length, u16ListBytes_length, List.length_take, List.length_drop]; omega),
    hlenTake]

theorem u16Array_split3 (base : BitVec 64) (dq : Dfrac) (xs : List (BitVec 16))
    (k : Nat) (hk : k < xs.length) (hBound : 2 * xs.length ≤ 2 ^ 64) :
    ptsTo base dq (u16ListBytes xs) =
      ptsTo base dq (u16ListBytes (xs.take k)) ∗
      ptsTo (base + BitVec.ofNat 64 (2 * k)) dq (Arm64.leBytes16 xs[k]) ∗
      ptsTo (base + BitVec.ofNat 64 (2 * (k + 1))) dq (u16ListBytes (xs.drop (k + 1))) := by
  rw [u16Array_split_at base dq xs k (Nat.le_of_lt hk) hBound]
  have hdrop : xs.drop k = xs[k] :: xs.drop (k + 1) := List.drop_eq_getElem_cons hk
  rw [hdrop, u16ListBytes_cons]
  rw [AtomSep.ptsTo_append (by rw [leBytes16_length, u16ListBytes_length, List.length_drop]; omega)]
  rw [leBytes16_length, BitVec.add_assoc, ← BitVec.ofNat_add]
  have h2 : 2 * k + 2 = 2 * (k + 1) := by omega
  rw [h2]

end VerifiedLibraries.Libcxx.Sort

end
