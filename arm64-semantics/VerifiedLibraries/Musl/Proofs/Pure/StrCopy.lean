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
# Pure String-Copy Models (`VerifiedLibraries.Musl.Proofs.Pure.StrCopy`)

ISA-free pure specification models and lemmas for Zig/musl `strcpy` and `strncpy`:
- `cStrncpyBytes s n`: `n`-byte result of `strncpy(dst, s ++ [0], n)` (`s.take n` followed by
  `n - s.length` zero bytes)
- `cStrncpyBufBytes srcBs n`: `n`-byte result of `strncpy(dst, srcBs, n)` on an arbitrary byte
  buffer `srcBs` (copies up to the first `0#8` or `n` bytes, then NUL-pads to `n`)
- `cStrncpyCopyLen srcBs n`: number of non-NUL prefix bytes copied before NUL-padding
- Exact equivalence `cStrncpyBufBytes_nulTerm_eq` linking `cStrncpyBufBytes (s ++ 0#8 :: tail) n`
  to `cStrncpyBytes s n`, plus length and byte-level characterizations.

Imports **only** `ProofLib.Pure` and `VerifiedLibraries.Musl.Proofs.Pure.MemScan` (`pure-import-boundary`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Pure

open AtomSep.Pure

public section

/-- `n`-byte output written by `strncpy(dst, src, n)` for a NUL-free byte string `s`:
    `s.take n` followed by `n - s.length` NUL padding bytes. -/
@[expose] def cStrncpyBytes (s : List (BitVec 8)) (n : Nat) : List (BitVec 8) :=
  s.take n ++ List.replicate (n - s.length) 0#8

/-- Number of non-NUL prefix bytes of `srcBs` before `n` bytes or the first `0#8`. -/
@[expose] def cStrncpyCopyLen : Nat → List (BitVec 8) → Nat
  | 0, _ => 0
  | _, [] => 0
  | n + 1, b :: rest => if b == 0#8 then 0 else 1 + cStrncpyCopyLen n rest

/-- `n`-byte output written by `strncpy(dst, src, n)` for an arbitrary byte buffer `srcBs`:
    copies the non-NUL prefix up to `n` bytes (`cStrncpyCopyLen n srcBs`) and pads the remaining
    bytes up to `n` with `0#8`. -/
@[expose] def cStrncpyBufBytes (srcBs : List (BitVec 8)) (n : Nat) : List (BitVec 8) :=
  let k := cStrncpyCopyLen n srcBs
  srcBs.take k ++ List.replicate (n - k) 0#8

/-- Readable-source precondition for `strncpy(dst, srcBs, n)`: either `srcBs` has at least `n`
    bytes, or a NUL terminator appears strictly within the first `n` bytes of `srcBs`. -/
@[expose] def strncpySrcOk (srcBs : List (BitVec 8)) (n : Nat) : Prop :=
  n ≤ srcBs.length ∨ ∃ (k : Nat) (hk : k < srcBs.length), k < n ∧ srcBs[k]'hk = 0#8

theorem cStrncpyCopyLen_le (n : Nat) (srcBs : List (BitVec 8)) :
    cStrncpyCopyLen n srcBs ≤ n ∧ cStrncpyCopyLen n srcBs ≤ srcBs.length := by
  induction n generalizing srcBs with
  | zero => simp [cStrncpyCopyLen]
  | succ n ih =>
    cases srcBs with
    | nil => simp [cStrncpyCopyLen]
    | cons b rest =>
      unfold cStrncpyCopyLen
      split
      · simp
      · have ⟨h1, h2⟩ := ih rest
        simp; omega

theorem cStrncpyBytes_length (s : List (BitVec 8)) (n : Nat) :
    (cStrncpyBytes s n).length = n := by
  simp only [cStrncpyBytes, List.length_append, List.length_take, List.length_replicate]
  omega

theorem cStrncpyBufBytes_length (srcBs : List (BitVec 8)) (n : Nat) :
    (cStrncpyBufBytes srcBs n).length = n := by
  have ⟨h1, h2⟩ := cStrncpyCopyLen_le n srcBs
  simp only [cStrncpyBufBytes, List.length_append, List.length_take, List.length_replicate]
  omega

theorem cStrncpyBytes_zero (s : List (BitVec 8)) :
    cStrncpyBytes s 0 = [] := by
  simp [cStrncpyBytes]

theorem cStrncpyBufBytes_zero (srcBs : List (BitVec 8)) :
    cStrncpyBufBytes srcBs 0 = [] := by
  simp [cStrncpyBufBytes, cStrncpyCopyLen]

theorem cStrncpyBytes_of_le {s : List (BitVec 8)} {n : Nat} (h : n ≤ s.length) :
    cStrncpyBytes s n = s.take n := by
  simp [cStrncpyBytes, Nat.sub_eq_zero_of_le h]

theorem cStrncpyBytes_of_ge {s : List (BitVec 8)} {n : Nat} (h : s.length ≤ n) :
    cStrncpyBytes s n = s ++ List.replicate (n - s.length) 0#8 := by
  simp [cStrncpyBytes, List.take_of_length_le h]

theorem cStrncpyCopyLen_of_no_nul :
    ∀ (n : Nat) (srcBs : List (BitVec 8)) (hle : n ≤ srcBs.length),
      (∀ j (hj : j < n), srcBs[j]'(Nat.lt_of_lt_of_le hj hle) ≠ 0#8) →
      cStrncpyCopyLen n srcBs = n
  | 0, _, _, _ => rfl
  | _ + 1, [], hle, _ => by simp at hle
  | n + 1, b :: rest, hle, hnz => by
    have hb : b ≠ 0#8 := hnz 0 (Nat.zero_lt_succ n)
    have hbeq : (b == 0#8) = false := beq_eq_false_iff_ne.mpr hb
    simp only [cStrncpyCopyLen, hbeq, Bool.false_eq_true, ↓reduceIte]
    have ih := cStrncpyCopyLen_of_no_nul n rest (by simp at hle; omega)
      (fun j hj => hnz (j + 1) (Nat.succ_lt_succ hj))
    omega

theorem cStrncpyCopyLen_of_first_nul :
    ∀ (n : Nat) (srcBs : List (BitVec 8)) (k : Nat) (hk : k < srcBs.length),
      k < n →
      (∀ j (hj : j < k), srcBs[j]'(Nat.lt_trans hj hk) ≠ 0#8) →
      srcBs[k]'hk = 0#8 →
      cStrncpyCopyLen n srcBs = k
  | 0, _, _, _, hkn, _, _ => by omega
  | _ + 1, [], _, hk, _, _, _ => nomatch hk
  | n + 1, b :: rest, 0, _, _, _, hzero => by
    simp only [List.getElem_cons_zero] at hzero
    subst hzero
    simp [cStrncpyCopyLen]
  | n + 1, b :: rest, k + 1, hk, hkn, hnz, hzero => by
    have hb : b ≠ 0#8 := hnz 0 (Nat.zero_lt_succ k)
    have hbeq : (b == 0#8) = false := beq_eq_false_iff_ne.mpr hb
    simp only [cStrncpyCopyLen, hbeq, Bool.false_eq_true, ↓reduceIte]
    have ih := cStrncpyCopyLen_of_first_nul n rest k (by simp at hk; omega) (by omega)
      (fun j hj => hnz (j + 1) (Nat.succ_lt_succ hj)) hzero
    omega

theorem cStrncpyBufBytes_of_no_nul {srcBs : List (BitVec 8)} {n : Nat}
    (hle : n ≤ srcBs.length)
    (hnz : ∀ j (hj : j < n), srcBs[j]'(Nat.lt_of_lt_of_le hj hle) ≠ 0#8) :
    cStrncpyBufBytes srcBs n = srcBs.take n := by
  have hk := cStrncpyCopyLen_of_no_nul n srcBs hle hnz
  simp [cStrncpyBufBytes, hk]

theorem cStrncpyBufBytes_of_first_nul {srcBs : List (BitVec 8)} {n k : Nat}
    (hk : k < srcBs.length) (hkn : k < n)
    (hnz : ∀ j (hj : j < k), srcBs[j]'(Nat.lt_trans hj hk) ≠ 0#8)
    (hzero : srcBs[k]'hk = 0#8) :
    cStrncpyBufBytes srcBs n = srcBs.take k ++ List.replicate (n - k) 0#8 := by
  have hlen := cStrncpyCopyLen_of_first_nul n srcBs k hk hkn hnz hzero
  simp [cStrncpyBufBytes, hlen]

theorem cStrncpyBufBytes_nulTerm_eq (s tail : List (BitVec 8)) (n : Nat)
    (hno : 0#8 ∉ s) :
    cStrncpyBufBytes (s ++ 0#8 :: tail) n = cStrncpyBytes s n := by
  by_cases hle : n ≤ s.length
  · have hbuf := cStrncpyBufBytes_of_no_nul (srcBs := s ++ 0#8 :: tail) (n := n)
      (by simp; omega) (fun j hj => by
        rw [List.getElem_append_left (by omega)]
        exact fun h => hno (h ▸ List.getElem_mem (by omega)))
    rw [hbuf, List.take_append_of_le_length hle, cStrncpyBytes_of_le hle]
  · have hlt : s.length < n := by omega
    have hk : s.length < (s ++ 0#8 :: tail).length := by simp
    have hbuf := cStrncpyBufBytes_of_first_nul (srcBs := s ++ 0#8 :: tail) (n := n)
      (k := s.length) hk hlt
      (fun j hj => by
        rw [List.getElem_append_left hj]
        exact fun h => hno (h ▸ List.getElem_mem hj))
      (by rw [List.getElem_append_right (Nat.le_refl _)]; simp)
    rw [hbuf, List.take_append_of_le_length (Nat.le_refl _), List.take_of_length_le (Nat.le_refl _),
      cStrncpyBytes_of_ge (by omega)]

theorem strncpySrcOk_of_nulTerm (s tail : List (BitVec 8)) (n : Nat) :
    strncpySrcOk (s ++ 0#8 :: tail) n := by
  by_cases h : n ≤ s.length
  · exact Or.inl (by simp; omega)
  · refine Or.inr ⟨s.length, by simp, by omega, ?_⟩
    simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]

end

end VerifiedLibraries.Musl.Pure
