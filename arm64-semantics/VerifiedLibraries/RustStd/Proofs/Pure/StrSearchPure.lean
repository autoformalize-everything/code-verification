/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Pure

/-!
# Pure UTF-8 Character Counting & Two-Way String Search Models (`Pure.StrSearchPure`)

Pure models and lemmas backing `core::str::count::char_count_general_case`,
`<core::str::iter::Chars as core::iter::Iterator>::count`, `core::str::pattern::StrSearcher::new`,
and `<core::str::pattern::StrSearcher as core::str::pattern::Searcher>::next`:
1. `isUtf8LeadByte` and `countUtf8Chars` — non-continuation UTF-8 byte counting.
2. `TwoWaySearcherState`, `TwoWaySearcherWf`, and `SearchStep` — pure representation of Rust's
   `StrSearcher::TwoWay` state and `SearchStep` return value.
3. `ceilUtf8Boundary`, `twoWayFindRightMismatch`, `twoWayFindLeftMismatch`, and `twoWayNextPure`
   — pure step semantics of Two-Way substring search with UTF-8 boundary alignment.
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.RustStd.Pure

/-! ## 1. UTF-8 Leading-Byte Counting -/

/-- Predicate holding on non-continuation UTF-8 bytes (`(b &&& 0xc0) ≠ 0x80`, i.e., `b.toInt ≥ -64`). -/
def isUtf8LeadByte (b : BitVec 8) : Bool :=
  (b &&& 0xc0#8) != 0x80#8

/-- Number of UTF-8 leading (non-continuation) bytes in `bs`, matching `str::chars().count()`. -/
def countUtf8Chars (bs : List (BitVec 8)) : Nat :=
  (bs.filter isUtf8LeadByte).length

theorem countUtf8Chars_nil : countUtf8Chars [] = 0 := rfl

theorem countUtf8Chars_cons (b : BitVec 8) (bs : List (BitVec 8)) :
    countUtf8Chars (b :: bs) = (if isUtf8LeadByte b then 1 else 0) + countUtf8Chars bs := by
  unfold countUtf8Chars
  cases hb : isUtf8LeadByte b <;> simp [List.filter, hb]
  omega

theorem countUtf8Chars_append (bs1 bs2 : List (BitVec 8)) :
    countUtf8Chars (bs1 ++ bs2) = countUtf8Chars bs1 + countUtf8Chars bs2 := by
  unfold countUtf8Chars
  rw [List.filter_append, List.length_append]

theorem countUtf8Chars_le_length (bs : List (BitVec 8)) :
    countUtf8Chars bs ≤ bs.length := by
  unfold countUtf8Chars
  exact List.length_filter_le _ _

/-! ## 2. `StrSearcher::TwoWay` Pure State & `SearchStep` -/

/-- Pure 104-byte (`0x68`) `core::str::pattern::StrSearcher::TwoWay` state (`tag = 1`). -/
structure TwoWaySearcherState where
  critPos     : Nat
  critPosBack : Nat
  period      : Nat
  byteset     : BitVec 64
  position    : Nat
  end_        : Nat
  memory      : BitVec 64
  memoryBack  : BitVec 64
  hayPtr      : BitVec 64
  hayLen      : Nat
  needlePtr   : BitVec 64
  needleLen   : Nat

/-- `core::str::pattern::SearchStep` result returned via 24-byte `sret`. -/
inductive SearchStep where
  | match_ (start end_ : Nat)
  | reject (start end_ : Nat)
  | done
  deriving DecidableEq, Repr

/-- Smallest UTF-8 character boundary index `j ≥ i` (bounded by `bs.length`),
    matching Rust's `str::ceil_char_boundary`. -/
def ceilUtf8Boundary (bs : List (BitVec 8)) (i : Nat) : Nat :=
  if h : i < bs.length then
    if isUtf8LeadByte (bs[i]'h) then i
    else ceilUtf8Boundary bs (i + 1)
  else bs.length
termination_by bs.length - i

theorem ceilUtf8Boundary_ge {bs : List (BitVec 8)} {i : Nat} (hi : i ≤ bs.length) :
    i ≤ ceilUtf8Boundary bs i := by
  unfold ceilUtf8Boundary
  split
  · rename_i hlt
    split
    · omega
    · have := ceilUtf8Boundary_ge (bs := bs) (i := i + 1) (by omega)
      omega
  · omega
termination_by bs.length - i

theorem ceilUtf8Boundary_le {bs : List (BitVec 8)} {i : Nat} :
    ceilUtf8Boundary bs i ≤ bs.length := by
  unfold ceilUtf8Boundary
  split
  · split
    · omega
    · exact ceilUtf8Boundary_le (bs := bs) (i := i + 1)
  · omega
termination_by bs.length - i

theorem ceilUtf8Boundary_ascii {bs : List (BitVec 8)} {i : Nat} (hi : i ≤ bs.length)
    (hascii : ∀ b ∈ bs, b.toNat < 0x80) :
    ceilUtf8Boundary bs i = i := by
  unfold ceilUtf8Boundary
  split
  · rename_i hlt
    have hb : (bs[i]'hlt).toNat < 0x80 := hascii _ (List.getElem_mem hlt)
    have hlead : isUtf8LeadByte (bs[i]'hlt) = true := by
      have hall : ∀ b : BitVec 8, b.toNat < 128 → isUtf8LeadByte b = true := by decide +kernel
      exact hall _ hb
    simp [hlead]
  · omega

/-- First index `k ∈ [i, needleBs.length)` where `hayBs[pos + k] ≠ needleBs[k]`. -/
def twoWayFindRightMismatch (hayBs needleBs : List (BitVec 8)) (pos i : Nat) : Option Nat :=
  if h : i < needleBs.length then
    if hayBs.getD (pos + i) 0#8 = needleBs[i]'h then
      twoWayFindRightMismatch hayBs needleBs pos (i + 1)
    else some i
  else none
termination_by needleBs.length - i

/-- Largest index `k ∈ [stop, hi)` where `hayBs[pos + k] ≠ needleBs[k]`. -/
def twoWayFindLeftMismatch (hayBs needleBs : List (BitVec 8)) (pos stop hi : Nat) : Option Nat :=
  if _ : stop < hi then
    let k := hi - 1
    if hayBs.getD (pos + k) 0#8 = needleBs.getD k 0#8 then
      twoWayFindLeftMismatch hayBs needleBs pos stop k
    else some k
  else none
termination_by hi - stop

/-- Well-formedness invariant of a `TwoWaySearcherState` over `hayBs` and `needleBs`. -/
def TwoWaySearcherWf (hayBs needleBs : List (BitVec 8)) (st : TwoWaySearcherState) : Prop :=
  st.hayLen = hayBs.length ∧
  st.needleLen = needleBs.length ∧
  1 ≤ needleBs.length ∧
  st.critPos ≤ needleBs.length ∧
  1 ≤ st.period ∧
  st.period ≤ needleBs.length ∧
  st.position ≤ hayBs.length ∧
  (st.memory = 0xffffffffffffffff#64 ∨ st.memory.toNat ≤ needleBs.length) ∧
  st.hayPtr.toNat + hayBs.length ≤ 2 ^ 64 ∧
  st.needlePtr.toNat + needleBs.length ≤ 2 ^ 64 ∧
  hayBs.length + needleBs.length < 2 ^ 64

/-- Pure step function matching `<StrSearcher as Searcher>::next` in the `TwoWay` variant. -/
def twoWayNextPure (hayBs needleBs : List (BitVec 8)) (st : TwoWaySearcherState) :
    SearchStep × TwoWaySearcherState :=
  if st.position = hayBs.length then
    (.done, st)
  else if st.position + needleBs.length > hayBs.length then
    (.reject st.position hayBs.length, { st with position := hayBs.length })
  else
    let lastByte := hayBs.getD (st.position + needleBs.length - 1) 0#8
    let inByteset := (st.byteset >>> (lastByte.toNat % 64)).getLsbD 0
    let isLong := decide (st.memory = 0xffffffffffffffff#64)
    if !inByteset then
      let pos1 := st.position + needleBs.length
      let mem1 := if isLong then st.memory else 0#64
      let shifted := if pos1 + needleBs.length > hayBs.length then hayBs.length else pos1
      let rejectEnd := ceilUtf8Boundary hayBs shifted
      (.reject st.position rejectEnd, { st with position := rejectEnd, memory := mem1 })
    else
      let startI := if isLong then st.critPos else max st.critPos st.memory.toNat
      match twoWayFindRightMismatch hayBs needleBs st.position startI with
      | some misI =>
        let pos1 := st.position + (misI - st.critPos) + 1
        let mem1 := if isLong then st.memory else 0#64
        let shifted := if pos1 + needleBs.length > hayBs.length then hayBs.length else pos1
        let rejectEnd := ceilUtf8Boundary hayBs shifted
        (.reject st.position rejectEnd, { st with position := rejectEnd, memory := mem1 })
      | none =>
        let stopJ := if isLong then 0 else st.memory.toNat
        match twoWayFindLeftMismatch hayBs needleBs st.position stopJ st.critPos with
        | some _ =>
          let pos1 := st.position + st.period
          let mem1 := if isLong then st.memory else BitVec.ofNat 64 (needleBs.length - st.period)
          let shifted := if pos1 + needleBs.length > hayBs.length then hayBs.length else pos1
          let rejectEnd := ceilUtf8Boundary hayBs shifted
          (.reject st.position rejectEnd, { st with position := rejectEnd, memory := mem1 })
        | none =>
          let mem1 := if isLong then st.memory else 0#64
          (.match_ st.position (st.position + needleBs.length),
           { st with position := st.position + needleBs.length, memory := mem1 })

theorem twoWayFindRightMismatch_eq (hayBs needleBs : List (BitVec 8)) (pos i : Nat) :
    twoWayFindRightMismatch hayBs needleBs pos i =
      if h : i < needleBs.length then
        if hayBs.getD (pos + i) 0#8 = needleBs[i]'h then
          twoWayFindRightMismatch hayBs needleBs pos (i + 1)
        else some i
      else none := by
  rw [twoWayFindRightMismatch]

theorem twoWayFindLeftMismatch_eq (hayBs needleBs : List (BitVec 8)) (pos stop hi : Nat) :
    twoWayFindLeftMismatch hayBs needleBs pos stop hi =
      if _ : stop < hi then
        let k := hi - 1
        if hayBs.getD (pos + k) 0#8 = needleBs.getD k 0#8 then
          twoWayFindLeftMismatch hayBs needleBs pos stop k
        else some k
      else none := by
  rw [twoWayFindLeftMismatch]

theorem twoWayNextPure_eq (hayBs needleBs : List (BitVec 8)) (st : TwoWaySearcherState) :
    twoWayNextPure hayBs needleBs st =
      if st.position = hayBs.length then
        (.done, st)
      else if st.position + needleBs.length > hayBs.length then
        (.reject st.position hayBs.length, { st with position := hayBs.length })
      else
        let lastByte := hayBs.getD (st.position + needleBs.length - 1) 0#8
        let inByteset := (st.byteset >>> (lastByte.toNat % 64)).getLsbD 0
        let isLong := decide (st.memory = 0xffffffffffffffff#64)
        if !inByteset then
          let pos1 := st.position + needleBs.length
          let mem1 := if isLong then st.memory else 0#64
          let shifted := if pos1 + needleBs.length > hayBs.length then hayBs.length else pos1
          let rejectEnd := ceilUtf8Boundary hayBs shifted
          (.reject st.position rejectEnd, { st with position := rejectEnd, memory := mem1 })
        else
          let startI := if isLong then st.critPos else max st.critPos st.memory.toNat
          match twoWayFindRightMismatch hayBs needleBs st.position startI with
          | some misI =>
            let pos1 := st.position + (misI - st.critPos) + 1
            let mem1 := if isLong then st.memory else 0#64
            let shifted := if pos1 + needleBs.length > hayBs.length then hayBs.length else pos1
            let rejectEnd := ceilUtf8Boundary hayBs shifted
            (.reject st.position rejectEnd, { st with position := rejectEnd, memory := mem1 })
          | none =>
            let stopJ := if isLong then 0 else st.memory.toNat
            match twoWayFindLeftMismatch hayBs needleBs st.position stopJ st.critPos with
            | some _ =>
              let pos1 := st.position + st.period
              let mem1 := if isLong then st.memory else BitVec.ofNat 64 (needleBs.length - st.period)
              let shifted := if pos1 + needleBs.length > hayBs.length then hayBs.length else pos1
              let rejectEnd := ceilUtf8Boundary hayBs shifted
              (.reject st.position rejectEnd, { st with position := rejectEnd, memory := mem1 })
            | none =>
              let mem1 := if isLong then st.memory else 0#64
              (.match_ st.position (st.position + needleBs.length),
               { st with position := st.position + needleBs.length, memory := mem1 }) := by
  rfl

end VerifiedLibraries.RustStd.Pure

end
