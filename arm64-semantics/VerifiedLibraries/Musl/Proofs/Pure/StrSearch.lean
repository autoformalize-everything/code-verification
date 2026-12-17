/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Pure
public import VerifiedLibraries.Musl.Proofs.Pure.MemScan

/-!
# Pure String-Search Models (`VerifiedLibraries.Musl.Proofs.Pure.StrSearch`)

ISA-free pure specification models and lemmas for Zig/musl `strrchr` and `strstr`:
- `strrchrIdx c bs` / `strrchrPtr ptr c bs`: last occurrence of `c` in `bs ++ [0#8]` (returning
  `some bs.length` / `ptr + bs.length` when `c = 0#8`, the largest `i < bs.length` with `bs[i] = c`
  when present, and `none` / `0#64` otherwise)
- `findSubsliceIdx? needle hay` / `strstrPtr hayPtr needle hay`: first index `i` with
  `i + needle.length ≤ hay.length` and `(hay.drop i).take needle.length = needle`, mapped to
  `hayPtr + i` on hit or `0#64` on miss (returning `some 0` / `hayPtr` when `needle = []`).

Imports **only** `ProofLib.Pure` and `VerifiedLibraries.Musl.Proofs.Pure.MemScan` (`pure-import-boundary`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Pure

open AtomSep.Pure

public section

/-! ## 1. `strrchr` Pure Model -/

/-- Last index in `bs` (0-based) equal to `c`, or `none` if `c ∉ bs`. -/
@[expose] def lastByteIdx? (c : BitVec 8) : List (BitVec 8) → Option Nat
  | [] => none
  | b :: rest =>
    match lastByteIdx? c rest with
    | some j => some (j + 1)
    | none => if b == c then some 0 else none

/-- POSIX `strrchr` match index in NUL-terminated `bs ++ [0#8]` (for NUL-free `bs`):
    `some bs.length` when `c = 0#8`, otherwise the last index of `c` in `bs`. -/
@[expose] def strrchrIdx (c : BitVec 8) (bs : List (BitVec 8)) : Option Nat :=
  if c == 0#8 then some bs.length else lastByteIdx? c bs

/-- Pointer returned by `strrchr(ptr, c)` on NUL-terminated `bs ++ [0#8]`. -/
@[expose] def strrchrPtr (ptr : BitVec 64) (c : BitVec 8) (bs : List (BitVec 8)) : BitVec 64 :=
  match strrchrIdx c bs with
  | some idx => ptr + BitVec.ofNat 64 idx
  | none => 0#64

theorem lastByteIdx?_of_miss (c : BitVec 8) :
    ∀ (bs : List (BitVec 8)),
      (∀ j (hj : j < bs.length), bs[j]'hj ≠ c) →
      lastByteIdx? c bs = none
  | [], _ => rfl
  | b :: rest, hmiss => by
    have hrest := lastByteIdx?_of_miss c rest (fun j hj => hmiss (j + 1) (Nat.succ_lt_succ hj))
    have hb : b ≠ c := hmiss 0 (Nat.zero_lt_succ _)
    simp [lastByteIdx?, hrest, beq_eq_false_iff_ne.mpr hb]

theorem lastByteIdx?_of_last_hit (c : BitVec 8) :
    ∀ (bs : List (BitVec 8)) (idx : Nat) (hidx : idx < bs.length),
      bs[idx]'hidx = c →
      (∀ j (hj : j < bs.length), idx < j → bs[j]'hj ≠ c) →
      lastByteIdx? c bs = some idx
  | [], _, hidx, _, _ => nomatch hidx
  | b :: rest, 0, _, hhit, hpost => by
    simp only [List.getElem_cons_zero] at hhit
    have hrest := lastByteIdx?_of_miss c rest
      (fun j hj => hpost (j + 1) (Nat.succ_lt_succ hj) (Nat.zero_lt_succ j))
    simp [lastByteIdx?, hrest, hhit]
  | b :: rest, idx + 1, hidx, hhit, hpost => by
    have hrest := lastByteIdx?_of_last_hit c rest idx (Nat.lt_of_succ_lt_succ hidx) hhit
      (fun j hj hlt => hpost (j + 1) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hlt))
    simp [lastByteIdx?, hrest]

theorem strrchrIdx_zero (bs : List (BitVec 8)) :
    strrchrIdx 0#8 bs = some bs.length := by
  simp [strrchrIdx]

theorem strrchrPtr_zero (ptr : BitVec 64) (bs : List (BitVec 8)) :
    strrchrPtr ptr 0#8 bs = ptr + BitVec.ofNat 64 bs.length := by
  simp [strrchrPtr, strrchrIdx]

theorem strrchrIdx_of_last_hit {c : BitVec 8} {bs : List (BitVec 8)} {idx : Nat}
    (hno : 0#8 ∉ bs) (hidx : idx < bs.length)
    (hhit : bs[idx]'hidx = c)
    (hpost : ∀ j (hj : j < bs.length), idx < j → bs[j]'hj ≠ c) :
    strrchrIdx c bs = some idx := by
  have hcne : c ≠ 0#8 := fun h => hno (h ▸ hhit ▸ List.getElem_mem hidx)
  simp only [strrchrIdx, beq_eq_false_iff_ne.mpr hcne, Bool.false_eq_true, ↓reduceIte]
  exact lastByteIdx?_of_last_hit c bs idx hidx hhit hpost

theorem strrchrIdx_of_miss {c : BitVec 8} {bs : List (BitVec 8)}
    (hcne : c ≠ 0#8)
    (hmiss : ∀ j (hj : j < bs.length), bs[j]'hj ≠ c) :
    strrchrIdx c bs = none := by
  simp only [strrchrIdx, beq_eq_false_iff_ne.mpr hcne, Bool.false_eq_true, ↓reduceIte]
  exact lastByteIdx?_of_miss c bs hmiss

/-! ## 2. `strstr` / `mem.find` Pure Model -/

/-- First byte index `i` where `needle` occurs as a contiguous subslice of `hay`,
    or `none` if no such index exists. Returns `some 0` when `needle = []`. -/
@[expose] def findSubsliceIdx? (needle hay : List (BitVec 8)) : Option Nat :=
  if needle.length ≤ hay.length then
    (List.range (hay.length - needle.length + 1)).find? fun i =>
      (hay.drop i).take needle.length == needle
  else
    none

/-- Pointer returned by `strstr(hayPtr, needlePtr)` on NUL-terminated `hay` and `needle`. -/
@[expose] def strstrPtr (hayPtr : BitVec 64) (needle hay : List (BitVec 8)) : BitVec 64 :=
  match findSubsliceIdx? needle hay with
  | some idx => hayPtr + BitVec.ofNat 64 idx
  | none => 0#64

theorem findSubsliceIdx?_nil (hay : List (BitVec 8)) :
    findSubsliceIdx? [] hay = some 0 := by
  unfold findSubsliceIdx?
  simp only [List.length_nil, Nat.zero_le, ↓reduceIte, Nat.sub_zero, List.take_zero,
    beq_self_eq_true]
  cases hay with
  | nil => rfl
  | cons _ _ =>
    rw [List.range_succ_eq_map]
    rfl

theorem strstrPtr_nil (hayPtr : BitVec 64) (hay : List (BitVec 8)) :
    strstrPtr hayPtr [] hay = hayPtr := by
  simp [strstrPtr, findSubsliceIdx?_nil]

theorem findSubsliceIdx?_of_lt {needle hay : List (BitVec 8)}
    (hlt : hay.length < needle.length) :
    findSubsliceIdx? needle hay = none := by
  unfold findSubsliceIdx?
  have hnot : ¬(needle.length ≤ hay.length) := by omega
  simp [hnot]

theorem findSubsliceIdx?_eq_some_iff {needle hay : List (BitVec 8)} {idx : Nat} :
    findSubsliceIdx? needle hay = some idx ↔
      idx + needle.length ≤ hay.length ∧
      (hay.drop idx).take needle.length = needle ∧
      ∀ j < idx, (hay.drop j).take needle.length ≠ needle := by
  unfold findSubsliceIdx?
  split
  · rename_i hle
    rw [List.find?_eq_some_iff_getElem]
    constructor
    · rintro ⟨hpred, i, hi, hget, hfirst⟩
      simp only [List.length_range] at hi
      simp only [List.getElem_range] at hget
      subst hget
      refine ⟨by omega, beq_iff_eq.mp hpred, fun j hj hEq => ?_⟩
      have hbad := hfirst j hj
      simp only [List.getElem_range, Bool.not_eq_true', beq_eq_false_iff_ne] at hbad
      exact hbad hEq
    · rintro ⟨hbound, hmatch, hmin⟩
      refine ⟨beq_iff_eq.mpr hmatch, idx, by simp only [List.length_range]; omega,
        by simp only [List.getElem_range], fun j hj => ?_⟩
      simp only [List.getElem_range, Bool.not_eq_true', beq_eq_false_iff_ne]
      exact hmin j hj
  · rename_i hnot
    constructor
    · intro h; cases h
    · rintro ⟨hbound, _, _⟩; omega

theorem findSubsliceIdx?_eq_none_iff {needle hay : List (BitVec 8)} :
    findSubsliceIdx? needle hay = none ↔
      ∀ i, i + needle.length ≤ hay.length → (hay.drop i).take needle.length ≠ needle := by
  unfold findSubsliceIdx?
  split
  · rename_i hle
    rw [List.find?_eq_none]
    constructor
    · intro hall i hi hEq
      have hmem : i ∈ List.range (hay.length - needle.length + 1) := by
        rw [List.mem_range]; omega
      exact hall i hmem (beq_iff_eq.mpr hEq)
    · intro hall i hmem hpred
      rw [List.mem_range] at hmem
      exact hall i (by omega) (beq_iff_eq.mp hpred)
  · rename_i hnot
    simp only [true_iff]
    intro i hi; omega

theorem strstrPtr_eq_zero_iff {hayPtr : BitVec 64} {needle hay : List (BitVec 8)}
    (hbound : hayPtr.toNat + hay.length ≤ 2 ^ 64)
    (hne : hayPtr ≠ 0#64) :
    strstrPtr hayPtr needle hay = 0#64 ↔ findSubsliceIdx? needle hay = none := by
  unfold strstrPtr
  cases hf : findSubsliceIdx? needle hay with
  | none => simp
  | some idx =>
    have ⟨hidx, _, _⟩ := findSubsliceIdx?_eq_some_iff.mp hf
    simp only [reduceCtorEq, iff_false]
    intro hzero
    have hpos : 0 < hayPtr.toNat := by
      rcases Nat.eq_zero_or_pos hayPtr.toNat with hz | hp
      · exact absurd (BitVec.eq_of_toNat_eq hz) hne
      · exact hp
    have htoNat := congrArg BitVec.toNat hzero
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at htoNat
    have hlt : hayPtr.toNat + idx % 2 ^ 64 < 2 ^ 64 := by
      have hptrLt := hayPtr.isLt
      cases needle with
      | nil =>
        rw [findSubsliceIdx?_nil] at hf
        cases hf
        simp [hptrLt]
      | cons _ _ =>
        simp only [List.length_cons] at hidx
        have : idx % 2 ^ 64 = idx := Nat.mod_eq_of_lt (by omega)
        omega
    rw [Nat.mod_eq_of_lt hlt] at htoNat
    change hayPtr.toNat + idx % 2 ^ 64 = 0 at htoNat
    omega

end

end VerifiedLibraries.Musl.Pure
