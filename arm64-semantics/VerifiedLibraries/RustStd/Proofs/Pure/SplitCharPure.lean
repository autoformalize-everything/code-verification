/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Pure
public import VerifiedLibraries.RustStd.Proofs.Pure.MemchrPure

/-!
# Pure 1-Byte ASCII `SplitInternal<char>::next` Model (`VerifiedLibraries.RustStd.Proofs.Pure.SplitCharPure`)

- **Layer / Role**: Untrusted pure proof module (`Proofs/Pure`, importing only `ProofLib.Pure` and
  `VerifiedLibraries.RustStd.Proofs.Pure.MemchrPure`).
- **Purpose**: Characterizes `findFirstByte` via complete `some`/`none` equivalences and defines
  the generic 1-byte ASCII step model `splitCharNextResult` (parameterized by `delim : BitVec 8`
  with `delim.toNat < 128` and `allowTrailingEmpty : Bool`) for
  `<core::str::iter::SplitInternal<char>>::next`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.Pure

/-! ## 1. Complete `findFirstByte` Equational Characterizations -/

theorem findFirstByte_eq_none_iff {bs : List (BitVec 8)} {needle : BitVec 8} :
    findFirstByte bs needle = none ↔ ∀ j (hj : j < bs.length), bs[j]'hj ≠ needle := by
  constructor
  · exact findFirstByte_none_props
  · intro hno
    unfold findFirstByte
    rw [findFirstByteFrom_step_block (start := 0) (n := bs.length) (by omega)
      (fun j hj _ _ => hno j hj)]
    simp

theorem findFirstByte_eq_some_iff {bs : List (BitVec 8)} {needle : BitVec 8} {idx : Nat} :
    findFirstByte bs needle = some idx ↔
      ∃ hlt : idx < bs.length,
        bs[idx]'hlt = needle ∧
        ∀ j (hj : j < idx), bs[j]'(by omega) ≠ needle := by
  constructor
  · intro h
    obtain ⟨hlt, heq, hpre⟩ := findFirstByte_some_props h
    exact ⟨hlt, heq, fun j hj => hpre j (by omega) hj⟩
  · rintro ⟨hlt, heq, hpre⟩
    unfold findFirstByte
    rw [findFirstByteFrom_step_block (start := 0) (n := idx) (by omega)
      (fun j hj _ hltj => hpre j (by omega))]
    simp only [Nat.zero_add]
    exact findFirstByteFrom_step_eq hlt heq

theorem findFirstByte_nil (needle : BitVec 8) :
    findFirstByte [] needle = none := rfl

/-! ## 2. Generic 1-Byte ASCII `SplitInternal<char>::next` Transition -/

/-- Pure result of one `<core::str::iter::SplitInternal<char>>::next` call on `hay` from byte
    offset `start`, for a 1-byte ASCII delimiter `delim` (`delim.toNat < 128`) and
    `allowTrailingEmpty : Bool`.

    Returns `(retPtr, retLen, nextStart, nextFinished)`:
    - If `finished = true`, yields `(0, 0, start, true)` (`Option::None`).
    - If `finished = false` and `findFirstByte (hay.drop start) delim = some k`, yields
      `(hayPtr + start, k, start + k + 1, false)` (`Some(&hay[start .. start + k])`).
    - If `finished = false` and `findFirstByte (hay.drop start) delim = none`, marks
      `finished = true` with `start` unchanged and yields
      `(hayPtr + start, hay.length - start, start, true)` when `allowTrailingEmpty ∨ start ≠ hay.length`,
      or `(0, 0, start, true)` (`Option::None`) when `allowTrailingEmpty = false ∧ start = hay.length`. -/
@[expose] def splitCharNextResult (hayPtr : BitVec 64) (hay : List (BitVec 8))
    (delim : BitVec 8) (allowTrailingEmpty : Bool) (start : Nat) (finished : Bool) :
    BitVec 64 × BitVec 64 × Nat × Bool :=
  if finished then
    (0#64, 0#64, start, true)
  else
    (findFirstByte (hay.drop start) delim).elim
      (if allowTrailingEmpty || decide (start ≠ hay.length) then
        (hayPtr + BitVec.ofNat 64 start, BitVec.ofNat 64 (hay.length - start), start, true)
       else
        (0#64, 0#64, start, true))
      (fun k => (hayPtr + BitVec.ofNat 64 start, BitVec.ofNat 64 k, start + k + 1, false))

@[simp] theorem splitCharNextResult_finished (hayPtr : BitVec 64) (hay : List (BitVec 8))
    (delim : BitVec 8) (allowTrailingEmpty : Bool) (start : Nat) :
    splitCharNextResult hayPtr hay delim allowTrailingEmpty start true =
      (0#64, 0#64, start, true) := rfl

theorem splitCharNextResult_some {hayPtr : BitVec 64} {hay : List (BitVec 8)}
    {delim : BitVec 8} {allowTrailingEmpty : Bool} {start k : Nat}
    (hfind : findFirstByte (hay.drop start) delim = some k) :
    splitCharNextResult hayPtr hay delim allowTrailingEmpty start false =
      (hayPtr + BitVec.ofNat 64 start, BitVec.ofNat 64 k, start + k + 1, false) := by
  simp [splitCharNextResult, hfind]

theorem splitCharNextResult_none_emit {hayPtr : BitVec 64} {hay : List (BitVec 8)}
    {delim : BitVec 8} {allowTrailingEmpty : Bool} {start : Nat}
    (hfind : findFirstByte (hay.drop start) delim = none)
    (hemit : allowTrailingEmpty = true ∨ start ≠ hay.length) :
    splitCharNextResult hayPtr hay delim allowTrailingEmpty start false =
      (hayPtr + BitVec.ofNat 64 start, BitVec.ofNat 64 (hay.length - start), start, true) := by
  rcases hemit with h | h <;> simp [splitCharNextResult, hfind, h]

theorem splitCharNextResult_none_empty {hayPtr : BitVec 64} {hay : List (BitVec 8)}
    {delim : BitVec 8} {start : Nat}
    (hend : start = hay.length) :
    splitCharNextResult hayPtr hay delim false start false =
      (0#64, 0#64, start, true) := by
  simp [splitCharNextResult, hend, findFirstByte_nil]

theorem splitCharNextResult_allowTrailingEmpty_true (hayPtr : BitVec 64) (hay : List (BitVec 8))
    (delim : BitVec 8) (start : Nat) (finished : Bool) :
    splitCharNextResult hayPtr hay delim true start finished =
      if finished then
        (0#64, 0#64, start, true)
      else
        (findFirstByte (hay.drop start) delim).elim
          (hayPtr + BitVec.ofNat 64 start, BitVec.ofNat 64 (hay.length - start), start, true)
          (fun k => (hayPtr + BitVec.ofNat 64 start, BitVec.ofNat 64 k, start + k + 1, false)) := by
  cases finished <;> simp [splitCharNextResult]

theorem splitCharNextResult_nextStart_le {hayPtr : BitVec 64} {hay : List (BitVec 8)}
    {delim : BitVec 8} {allowTrailingEmpty : Bool} {start : Nat} {finished : Bool}
    (hst : start ≤ hay.length) :
    (splitCharNextResult hayPtr hay delim allowTrailingEmpty start finished).2.2.1 ≤ hay.length := by
  cases finished
  · cases hfind : findFirstByte (hay.drop start) delim with
    | none =>
      simp only [splitCharNextResult, Bool.false_eq_true, ↓reduceIte, hfind, Option.elim]
      split <;> exact hst
    | some k =>
      have ⟨hlt, _, _⟩ := findFirstByte_some_props hfind
      simp only [List.length_drop] at hlt
      simp only [splitCharNextResult, Bool.false_eq_true, ↓reduceIte, hfind, Option.elim]
      omega
  · simp [splitCharNextResult, hst]

end VerifiedLibraries.RustStd.Pure

end
