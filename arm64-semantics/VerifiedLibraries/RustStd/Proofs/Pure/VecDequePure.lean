/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Pure

/-!
# Pure Ring-Buffer Algebra for `alloc::collections::VecDeque<T>` (`VerifiedLibraries.RustStd.Proofs.Pure.VecDequePure`)

ISA-free ring-buffer geometry, linearization, `handle_capacity_increase` head/wrap preservation,
disjointness under doubling (`2 * oldCap ≤ newCap`), and bitvector index/stride identities for
both power-of-two (`elemSize = 2^s`) and shift-add (`elemSize = (1 + 2^a) * 2^b`) element layouts.

Imports **only** `ProofLib.Pure` (`pure-import-boundary`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.Pure

/-! ## 1. Ring-Buffer Invariants & Segment Lengths -/

/-- Well-formedness of `VecDeque` ring-buffer indices `(cap, head, len)`. -/
@[expose] def VecDequeRingInv (cap head len : Nat) : Prop :=
  len ≤ cap ∧ (cap = 0 → head = 0 ∧ len = 0) ∧ (0 < cap → head < cap)

/-- Whether all `len` logical elements occupy a single contiguous slice `[head, head + len)`. -/
@[expose] def vecDequeIsContiguous (cap head len : Nat) : Prop :=
  head + len ≤ cap

/-- Length of the front physical segment `[head, cap)` when wrapped (`head + len > cap`). -/
@[expose] def vecDequeFrontLen (cap head : Nat) : Nat :=
  cap - head

/-- Length of the wrapped back physical segment `[0, head + len - cap)` when `head + len > cap`. -/
@[expose] def vecDequeBackLen (cap head len : Nat) : Nat :=
  head + len - cap

/-- Physical ring slot index for logical element `i < len`. -/
@[expose] def vecDequePhysIdx (cap head i : Nat) : Nat :=
  if cap = 0 then 0 else (head + i) % cap

/-- New `head` computed by `VecDeque::handle_capacity_increase(oldCap)` when growing to `newCap`.

Matches rustc's three-way split:
1. Contiguous (`head + len ≤ oldCap`): no move, `head` unchanged.
2. Wrapped, short-tail (`frontLen > backLen ∧ backLen ≤ newCap - oldCap`):
   copies `[0, backLen)` to `[oldCap, oldCap + backLen)` via `memcpy`; `head` unchanged.
3. Wrapped, short-head (else):
   moves `[head, oldCap)` to `[newCap - frontLen, newCap)` via `memmove`; `head' = newCap - frontLen`. -/
@[expose] def vecDequeGrowNewHead (oldCap newCap head len : Nat) : Nat :=
  if head + len ≤ oldCap then head
  else
    let frontLen := vecDequeFrontLen oldCap head
    let backLen := vecDequeBackLen oldCap head len
    if frontLen > backLen ∧ backLen ≤ newCap - oldCap then head
    else newCap - frontLen

theorem vecDequeRingInv_zero : VecDequeRingInv 0 0 0 := by
  simp [VecDequeRingInv]

theorem vecDequePhysIdx_contiguous {cap head len i : Nat}
    (hcontig : head + len ≤ cap) (hi : i < len) :
    vecDequePhysIdx cap head i = head + i := by
  have hcap : cap ≠ 0 := by omega
  simp [vecDequePhysIdx, hcap, Nat.mod_eq_of_lt (by omega : head + i < cap)]

theorem vecDequePhysIdx_wrapped_front {cap head len i : Nat}
    (hinv : VecDequeRingInv cap head len) (hwrap : cap < head + len)
    (hi : i < vecDequeFrontLen cap head) :
    vecDequePhysIdx cap head i = head + i := by
  rcases hinv with ⟨_, _, hhead⟩
  have hcap : 0 < cap := by omega
  have hne : cap ≠ 0 := by omega
  simp only [vecDequePhysIdx, vecDequeFrontLen] at *
  simp [hne, Nat.mod_eq_of_lt (by omega : head + i < cap)]

theorem vecDequePhysIdx_wrapped_back {cap head len i : Nat}
    (hinv : VecDequeRingInv cap head len) (hwrap : cap < head + len)
    (hge : vecDequeFrontLen cap head ≤ i) (hi : i < len) :
    vecDequePhysIdx cap head i = i - vecDequeFrontLen cap head := by
  rcases hinv with ⟨hlen, _, hhead⟩
  have hcap : 0 < cap := by omega
  have hne : cap ≠ 0 := by omega
  simp only [vecDequePhysIdx, vecDequeFrontLen] at *
  simp only [hne, ↓reduceIte]
  have hlt : i - (cap - head) < cap := by omega
  have heq : head + i = cap + (i - (cap - head)) := by omega
  rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt hlt]

/-! ## 2. `handle_capacity_increase` Geometry & Disjointness -/

theorem vecDeque_wrapped_pos_head {oldCap head len : Nat}
    (hinv : VecDequeRingInv oldCap head len) (hwrap : oldCap < head + len) :
    0 < oldCap ∧ 0 < head ∧ 0 < vecDequeFrontLen oldCap head ∧ 0 < vecDequeBackLen oldCap head len := by
  rcases hinv with ⟨hlen, hzero, hhead⟩
  have hcap : 0 < oldCap := by
    cases oldCap with
    | zero => obtain ⟨hh0, hl0⟩ := hzero rfl; omega
    | succ _ => exact Nat.succ_pos _
  have hh := hhead hcap
  simp only [vecDequeFrontLen, vecDequeBackLen]
  omega

theorem vecDeque_wrapped_sum {oldCap head len : Nat}
    (hinv : VecDequeRingInv oldCap head len) (hwrap : oldCap < head + len) :
    vecDequeFrontLen oldCap head + vecDequeBackLen oldCap head len = len := by
  rcases hinv with ⟨hlen, _, hhead⟩
  have hcap : 0 < oldCap := by omega
  have := hhead hcap
  simp only [vecDequeFrontLen, vecDequeBackLen]
  omega

theorem vecDequeGrowNewHead_ringInv {oldCap newCap head len : Nat}
    (hinv : VecDequeRingInv oldCap head len) (hgrow : oldCap < newCap) :
    VecDequeRingInv newCap (vecDequeGrowNewHead oldCap newCap head len) len := by
  rcases hinv with ⟨hlen, hzero, hhead⟩
  unfold vecDequeGrowNewHead vecDequeFrontLen vecDequeBackLen
  by_cases hc : head + len ≤ oldCap
  · simp only [hc, ↓reduceIte]
    refine ⟨by omega, fun h0 => by omega, fun _ => ?_⟩
    by_cases ho : oldCap = 0
    · obtain ⟨hh0, _⟩ := hzero ho; omega
    · have := hhead (by omega); omega
  · simp only [hc, ↓reduceIte]
    have hcap : 0 < oldCap := by
      cases oldCap with
      | zero => obtain ⟨hh0, hl0⟩ := hzero rfl; omega
      | succ _ => exact Nat.succ_pos _
    have hh := hhead hcap
    split
    · exact ⟨by omega, fun h0 => by omega, fun _ => by omega⟩
    · exact ⟨by omega, fun h0 => by omega, fun _ => by omega⟩

/-- Under doubling (`2 * oldCap ≤ newCap`), the short-tail branch is always feasible whenever
    `frontLen > backLen`, and the short-head `memmove` source `[head, oldCap)` and destination
    `[newCap - frontLen, newCap)` are strictly disjoint (`oldCap ≤ newCap - frontLen`). -/
theorem vecDeque_grow_doubling_bounds {oldCap newCap head len : Nat}
    (hinv : VecDequeRingInv oldCap head len) (hwrap : oldCap < head + len)
    (hdbl : 2 * oldCap ≤ newCap) :
    vecDequeBackLen oldCap head len ≤ newCap - oldCap ∧
    oldCap ≤ newCap - vecDequeFrontLen oldCap head ∧
    newCap - vecDequeFrontLen oldCap head + vecDequeFrontLen oldCap head = newCap := by
  rcases hinv with ⟨hlen, _, hhead⟩
  have hcap : 0 < oldCap := by omega
  have := hhead hcap
  simp only [vecDequeFrontLen, vecDequeBackLen]
  omega

/-- In the contiguous or short-tail branch, the post-grow ring is contiguous. -/
theorem vecDequeGrow_shortTail_contiguous {oldCap newCap head len : Nat}
    (hinv : VecDequeRingInv oldCap head len) (hwrap : oldCap < head + len)
    (hfit : vecDequeBackLen oldCap head len ≤ newCap - oldCap) :
    head + len ≤ newCap := by
  rcases hinv with ⟨hlen, _, hhead⟩
  have hcap : 0 < oldCap := by omega
  have := hhead hcap
  simp only [vecDequeBackLen] at hfit
  omega

/-- In the short-head branch, the post-grow ring remains wrapped with identical front/back lengths
    and `head' = newCap - frontLen`. -/
theorem vecDequeGrow_shortHead_wrapped {oldCap newCap head len : Nat}
    (hinv : VecDequeRingInv oldCap head len) (hwrap : oldCap < head + len)
    (hgrow : oldCap < newCap) :
    let newHead := newCap - vecDequeFrontLen oldCap head
    newCap < newHead + len ∧
    vecDequeFrontLen newCap newHead = vecDequeFrontLen oldCap head ∧
    vecDequeBackLen newCap newHead len = vecDequeBackLen oldCap head len := by
  rcases hinv with ⟨hlen, _, hhead⟩
  have hcap : 0 < oldCap := by omega
  have := hhead hcap
  simp only [vecDequeFrontLen, vecDequeBackLen]
  omega

/-! ## 3. Pure Linearization & List Reassembly -/

/-- Split a wrapped list `xs` into `(front, back)` at `frontLen = cap - head`. -/
theorem list_take_append_drop_front {α : Type} (cap head : Nat) (xs : List α) :
    xs.take (vecDequeFrontLen cap head) ++ xs.drop (vecDequeFrontLen cap head) = xs :=
  List.take_append_drop _ xs

/-- Byte-level split identity for `eltsBs` of length `elemSize * len`. -/
theorem bytes_take_append_drop_front (elemSize cap head : Nat) (eltsBs : List (BitVec 8)) :
    eltsBs.take (elemSize * vecDequeFrontLen cap head) ++
      eltsBs.drop (elemSize * vecDequeFrontLen cap head) = eltsBs :=
  List.take_append_drop _ eltsBs

/-- Exact lengths of front/back byte slices in a wrapped ring buffer. -/
theorem bytes_wrapped_slice_lengths {elemSize cap head len : Nat} {eltsBs : List (BitVec 8)}
    (hinv : VecDequeRingInv cap head len) (hwrap : cap < head + len)
    (hlen : eltsBs.length = elemSize * len) :
    (eltsBs.take (elemSize * vecDequeFrontLen cap head)).length =
      elemSize * vecDequeFrontLen cap head ∧
    (eltsBs.drop (elemSize * vecDequeFrontLen cap head)).length =
      elemSize * vecDequeBackLen cap head len := by
  have hsum := vecDeque_wrapped_sum hinv hwrap
  have hle : elemSize * vecDequeFrontLen cap head ≤ elemSize * len :=
    Nat.mul_le_mul_left elemSize (by omega)
  constructor
  · rw [List.length_take, hlen, Nat.min_eq_left hle]
  · rw [List.length_drop, hlen]
    have hmul : elemSize * len =
        elemSize * vecDequeFrontLen cap head + elemSize * vecDequeBackLen cap head len := by
      rw [← Nat.mul_add, hsum]
    omega

/-! ## 4. AArch64 BitVec Index & Stride Identities -/

/-- `n <<< s = 2^s * n` in 64-bit unsigned arithmetic when `s < 64`. -/
theorem bv64_shiftLeft_eq_mul_pow2 (n s : Nat) :
    BitVec.ofNat 64 n <<< s = BitVec.ofNat 64 (2 ^ s * n) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm, Nat.mul_mod_mod]

/-- `(n + (n <<< a)) <<< b = ((1 + 2^a) * 2^b) * n` in 64-bit unsigned arithmetic. -/
theorem bv64_shiftAdd_shift_eq_mul (n a b : Nat) :
    (BitVec.ofNat 64 n + (BitVec.ofNat 64 n <<< a)) <<< b =
      BitVec.ofNat 64 (((1 + 2 ^ a) * 2 ^ b) * n) := by
  rw [bv64_shiftLeft_eq_mul_pow2 n a]
  have hadd : BitVec.ofNat 64 n + BitVec.ofNat 64 (2 ^ a * n) =
      BitVec.ofNat 64 ((1 + 2 ^ a) * n) := by
    apply BitVec.eq_of_toNat_eq
    have h1 : (1 + 2 ^ a) * n = n + 2 ^ a * n := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [h1]
    simp [BitVec.toNat_add]
  rw [hadd, bv64_shiftLeft_eq_mul_pow2 _ b]
  congr 1
  have hcomm : 2 ^ b * ((1 + 2 ^ a) * n) = (1 + 2 ^ a) * 2 ^ b * n := by
    rw [Nat.mul_comm (2 ^ b), Nat.mul_assoc, Nat.mul_comm n (2 ^ b), ← Nat.mul_assoc]
  exact hcomm

/-- `base + (idx <<< s) = base + ofNat 64 (2^s * idx)` for `add xD, base, idx, lsl #s`. -/
theorem bv64_add_shiftLeft_eq_offset (base : BitVec 64) (idx s : Nat) :
    base + (BitVec.ofNat 64 idx <<< s) = base + BitVec.ofNat 64 (2 ^ s * idx) := by
  rw [bv64_shiftLeft_eq_mul_pow2 idx s]

/-- `base + idx * elemSize = base + ofNat 64 (elemSize * idx)` for `madd xD, idx, elemSize, base`. -/
theorem bv64_madd_eq_offset (base : BitVec 64) (idx elemSize : Nat) :
    BitVec.ofNat 64 idx * BitVec.ofNat 64 elemSize + base =
      base + BitVec.ofNat 64 (elemSize * idx) := by
  rw [BitVec.add_comm]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_mul, Nat.mul_comm]

/-- Unsigned subtraction identity for `oldCap - len` when `len ≤ oldCap < 2^64`. -/
theorem bv64_sub_ofNat_of_le {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  have hb : b < 2 ^ 64 := by omega
  simp [BitVec.toNat_sub, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  omega

/-- Unsigned `cmp x8, x9; b.ls` (`head ≤ oldCap - len`) equivalence with `head + len ≤ oldCap`. -/
theorem bv64_ule_sub_iff_add_le {oldCap head len : Nat}
    (hlen : len ≤ oldCap) (hcap : oldCap < 2 ^ 64) (hhead : head < 2 ^ 64) :
    (BitVec.ofNat 64 head ≤ BitVec.ofNat 64 (oldCap - len)) ↔ head + len ≤ oldCap := by
  simp only [BitVec.le_def, BitVec.toNat_ofNat]
  have h1 : head % 2 ^ 64 = head := Nat.mod_eq_of_lt hhead
  have h2 : (oldCap - len) % 2 ^ 64 = oldCap - len := Nat.mod_eq_of_lt (by omega)
  rw [h1, h2]
  omega

end VerifiedLibraries.RustStd.Pure

end
