/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Pure.Utf8Pure

/-!
# Pure RFC 3629 Lossy UTF-8 Chunking & Replacement Model (`VerifiedLibraries.RustStd.Proofs.Pure.Utf8LossyPure`)

- **Layer / Role**: Untrusted pure proof module (`Proofs/Pure`, importing `Utf8Pure` only).
- **Purpose**: Exact pure specification of `core::str::lossy::Utf8Chunks::next` (`utf8StepPrefix`,
  `utf8ChunkScan`, `utf8ChunkNext`) and `alloc::string::String::from_utf8_lossy`
  (`fromUtf8LossyBytes`, replacing each maximal invalid prefix of length `1..3` with UTF-8 `U+FFFD`
  `[0xef#8, 0xbf#8, 0xbd#8]`), together with:
  - exact byte-table definition `utf8WidthTabBytes` (`256` bytes = `UTF8_CHAR_WIDTH`),
  - strict length decrease (`utf8ChunkNext_rest_length_lt`) and chunk reconstruction
    (`utf8ChunkNext_concat`),
  - valid-UTF-8 and pure-ASCII identity laws (`utf8ChunkNext_of_isUtf8`, `utf8ChunkNext_of_ascii`,
    `fromUtf8LossyBytes_of_isUtf8`, `fromUtf8LossyBytes_of_ascii`),
  - unconditional output validity (`isUtf8_fromUtf8LossyBytes`, `validUtf8_fromUtf8LossyBytes`),
    idempotence (`fromUtf8LossyBytes_idempotent`), and the `3 * bs.length` output-length bound
    (`fromUtf8LossyBytes_length_le`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.Pure

/-! ## 1. Replacement Character (`U+FFFD`) & `UTF8_CHAR_WIDTH` Table -/

/-- UTF-8 byte sequence of Unicode replacement character `U+FFFD` (`[0xef, 0xbf, 0xbd]`). -/
@[expose] def utf8ReplacementBytes : List (BitVec 8) :=
  [0xef#8, 0xbf#8, 0xbd#8]

theorem utf8ReplacementBytes_length : utf8ReplacementBytes.length = 3 := rfl

theorem isUtf8_utf8ReplacementBytes : isUtf8 utf8ReplacementBytes = true := by decide

theorem validUtf8_utf8ReplacementBytes : ValidUtf8 utf8ReplacementBytes :=
  (validUtf8_iff_isUtf8 utf8ReplacementBytes).mpr isUtf8_utf8ReplacementBytes

theorem utf8Char_replacement : utf8Char '\ufffd' = utf8ReplacementBytes := by decide

/-- Canonical 256-byte `UTF8_CHAR_WIDTH` lookup table matching `expectedUtf8Width`. -/
@[expose] def utf8WidthTabBytes : List (BitVec 8) :=
  (List.range 256).map (fun i => BitVec.ofNat 8 (expectedUtf8Width i))

theorem utf8WidthTabBytes_length : utf8WidthTabBytes.length = 256 := by
  simp [utf8WidthTabBytes]

theorem utf8WidthTabBytes_getElem (b : BitVec 8) :
    (utf8WidthTabBytes[b.toNat]'(by rw [utf8WidthTabBytes_length]; exact b.isLt)).toNat =
      expectedUtf8Width b.toNat := by
  simp only [utf8WidthTabBytes, List.getElem_map, List.getElem_range]
  have hle : expectedUtf8Width b.toNat < 256 := by
    revert b
    exact ofAllByte8Forall (by decide)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hle]

/-! ## 2. Single-Step Prefix Classification (`utf8StepPrefix`) -/

local macro "utf8_byte8_decide " b:term : tactic =>
  `(tactic| (generalize ($b : BitVec 8) = b_tmp; revert b_tmp; exact ofAllByte8Forall (by decide)))

/-- Second-byte validity check for a 3-byte UTF-8 lead byte `b0 ∈ 0xE0..0xEF`. -/
@[expose] def utf8Width3SecondOk (b0 b1 : BitVec 8) : Bool :=
  if b0 == 0xe0#8 then 0xa0#8 ≤ b1 && isCont b1
  else if b0 == 0xed#8 then isCont b1 && b1 ≤ 0x9f#8
  else isCont b1

/-- Second-byte validity check for a 4-byte UTF-8 lead byte `b0 ∈ 0xF0..0xF4`. -/
@[expose] def utf8Width4SecondOk (b0 b1 : BitVec 8) : Bool :=
  if b0 == 0xf0#8 then 0x90#8 ≤ b1 && isCont b1
  else if b0 == 0xf4#8 then isCont b1 && b1 ≤ 0x8f#8
  else isCont b1

theorem isCont_zero : isCont 0#8 = false := by decide

theorem utf8Width3SecondOk_zero (b0 : BitVec 8) : utf8Width3SecondOk b0 0#8 = false := by
  utf8_byte8_decide b0

theorem utf8Width4SecondOk_zero (b0 : BitVec 8) : utf8Width4SecondOk b0 0#8 = false := by
  utf8_byte8_decide b0

/-- Classify the leading bytes of `bs`:
    - `Sum.inl k` (`1 ≤ k ≤ 4`): a valid `k`-byte RFC 3629 UTF-8 scalar sequence;
    - `Sum.inr e` (`1 ≤ e ≤ 3` when `bs ≠ []`): the maximal valid prefix of an ill-formed sequence
      (matching `core::str::lossy::Utf8Chunks::next` and the Unicode/WHATWG maximal-subpart rule). -/
@[expose] def utf8StepPrefix : List (BitVec 8) → Sum Nat Nat
  | [] => .inr 0
  | b0 :: r1 =>
    if b0 ≤ 0x7f#8 then
      .inl 1
    else
      match expectedUtf8Width b0.toNat with
      | 2 =>
        match r1 with
        | b1 :: _ => if isCont b1 then .inl 2 else .inr 1
        | [] => .inr 1
      | 3 =>
        match r1 with
        | b1 :: r2 =>
          if utf8Width3SecondOk b0 b1 then
            match r2 with
            | b2 :: _ => if isCont b2 then .inl 3 else .inr 2
            | [] => .inr 2
          else .inr 1
        | [] => .inr 1
      | 4 =>
        match r1 with
        | b1 :: r2 =>
          if utf8Width4SecondOk b0 b1 then
            match r2 with
            | b2 :: r3 =>
              if isCont b2 then
                match r3 with
                | b3 :: _ => if isCont b3 then .inl 4 else .inr 3
                | [] => .inr 3
              else .inr 2
            | [] => .inr 2
          else .inr 1
        | [] => .inr 1
      | _ => .inr 1

theorem utf8StepPrefix_ascii {b0 : BitVec 8} (hb : b0 ≤ 0x7f#8) (r1 : List (BitVec 8)) :
    utf8StepPrefix (b0 :: r1) = .inl 1 := by
  unfold utf8StepPrefix; simp [hb]

theorem utf8StepPrefix_width0 {b0 : BitVec 8}
    (h0 : ¬ (b0 ≤ 0x7f#8)) (hw : expectedUtf8Width b0.toNat = 0) (r1 : List (BitVec 8)) :
    utf8StepPrefix (b0 :: r1) = .inr 1 := by
  unfold utf8StepPrefix; simp [h0, hw]

theorem utf8StepPrefix_width2_valid {b0 b1 : BitVec 8}
    (hw : expectedUtf8Width b0.toNat = 2) (hc1 : isCont b1 = true) (r2 : List (BitVec 8)) :
    utf8StepPrefix (b0 :: b1 :: r2) = .inl 2 := by
  have h0 : ¬ (b0 ≤ 0x7f#8) := by revert hw; utf8_byte8_decide b0
  unfold utf8StepPrefix; simp [h0, hw, hc1]

theorem utf8StepPrefix_width2_err1 {b0 : BitVec 8}
    (hw : expectedUtf8Width b0.toNat = 2) (r1 : List (BitVec 8))
    (hbad : match r1 with | b1 :: _ => isCont b1 = false | [] => True) :
    utf8StepPrefix (b0 :: r1) = .inr 1 := by
  have h0 : ¬ (b0 ≤ 0x7f#8) := by revert hw; utf8_byte8_decide b0
  unfold utf8StepPrefix
  cases r1 with
  | nil => simp [h0, hw]
  | cons b1 r2 => simp [h0, hw, hbad]

theorem utf8StepPrefix_width3_valid {b0 b1 b2 : BitVec 8}
    (hw : expectedUtf8Width b0.toNat = 3)
    (hok1 : utf8Width3SecondOk b0 b1 = true) (hc2 : isCont b2 = true) (r3 : List (BitVec 8)) :
    utf8StepPrefix (b0 :: b1 :: b2 :: r3) = .inl 3 := by
  have h0 : ¬ (b0 ≤ 0x7f#8) := by revert hw; utf8_byte8_decide b0
  unfold utf8StepPrefix; simp [h0, hw, hok1, hc2]

theorem utf8StepPrefix_width3_err1 {b0 : BitVec 8}
    (hw : expectedUtf8Width b0.toNat = 3) (r1 : List (BitVec 8))
    (hbad : match r1 with | b1 :: _ => utf8Width3SecondOk b0 b1 = false | [] => True) :
    utf8StepPrefix (b0 :: r1) = .inr 1 := by
  have h0 : ¬ (b0 ≤ 0x7f#8) := by revert hw; utf8_byte8_decide b0
  unfold utf8StepPrefix
  cases r1 with
  | nil => simp [h0, hw]
  | cons b1 r2 => simp [h0, hw, hbad]

theorem utf8StepPrefix_width3_err2 {b0 b1 : BitVec 8}
    (hw : expectedUtf8Width b0.toNat = 3)
    (hok1 : utf8Width3SecondOk b0 b1 = true) (r2 : List (BitVec 8))
    (hbad : match r2 with | b2 :: _ => isCont b2 = false | [] => True) :
    utf8StepPrefix (b0 :: b1 :: r2) = .inr 2 := by
  have h0 : ¬ (b0 ≤ 0x7f#8) := by revert hw; utf8_byte8_decide b0
  unfold utf8StepPrefix
  cases r2 with
  | nil => simp [h0, hw, hok1]
  | cons b2 r3 => simp [h0, hw, hok1, hbad]

theorem utf8StepPrefix_width4_valid {b0 b1 b2 b3 : BitVec 8}
    (hw : expectedUtf8Width b0.toNat = 4)
    (hok1 : utf8Width4SecondOk b0 b1 = true)
    (hc2 : isCont b2 = true) (hc3 : isCont b3 = true) (r4 : List (BitVec 8)) :
    utf8StepPrefix (b0 :: b1 :: b2 :: b3 :: r4) = .inl 4 := by
  have h0 : ¬ (b0 ≤ 0x7f#8) := by revert hw; utf8_byte8_decide b0
  unfold utf8StepPrefix; simp [h0, hw, hok1, hc2, hc3]

theorem utf8StepPrefix_width4_err1 {b0 : BitVec 8}
    (hw : expectedUtf8Width b0.toNat = 4) (r1 : List (BitVec 8))
    (hbad : match r1 with | b1 :: _ => utf8Width4SecondOk b0 b1 = false | [] => True) :
    utf8StepPrefix (b0 :: r1) = .inr 1 := by
  have h0 : ¬ (b0 ≤ 0x7f#8) := by revert hw; utf8_byte8_decide b0
  unfold utf8StepPrefix
  cases r1 with
  | nil => simp [h0, hw]
  | cons b1 r2 => simp [h0, hw, hbad]

theorem utf8StepPrefix_width4_err2 {b0 b1 : BitVec 8}
    (hw : expectedUtf8Width b0.toNat = 4)
    (hok1 : utf8Width4SecondOk b0 b1 = true) (r2 : List (BitVec 8))
    (hbad : match r2 with | b2 :: _ => isCont b2 = false | [] => True) :
    utf8StepPrefix (b0 :: b1 :: r2) = .inr 2 := by
  have h0 : ¬ (b0 ≤ 0x7f#8) := by revert hw; utf8_byte8_decide b0
  unfold utf8StepPrefix
  cases r2 with
  | nil => simp [h0, hw, hok1]
  | cons b2 r3 => simp [h0, hw, hok1, hbad]

theorem utf8StepPrefix_width4_err3 {b0 b1 b2 : BitVec 8}
    (hw : expectedUtf8Width b0.toNat = 4)
    (hok1 : utf8Width4SecondOk b0 b1 = true)
    (hc2 : isCont b2 = true) (r3 : List (BitVec 8))
    (hbad : match r3 with | b3 :: _ => isCont b3 = false | [] => True) :
    utf8StepPrefix (b0 :: b1 :: b2 :: r3) = .inr 3 := by
  have h0 : ¬ (b0 ≤ 0x7f#8) := by revert hw; utf8_byte8_decide b0
  unfold utf8StepPrefix
  cases r3 with
  | nil => simp [h0, hw, hok1, hc2]
  | cons b3 r4 => simp [h0, hw, hok1, hc2, hbad]

private theorem expectedUtf8Width_cases (b0 : BitVec 8) :
    expectedUtf8Width b0.toNat = 0 ∨
    expectedUtf8Width b0.toNat = 1 ∨
    expectedUtf8Width b0.toNat = 2 ∨
    expectedUtf8Width b0.toNat = 3 ∨
    expectedUtf8Width b0.toNat = 4 := by
  utf8_byte8_decide b0

private theorem expectedUtf8Width_eq_one_iff (b0 : BitVec 8) :
    expectedUtf8Width b0.toNat = 1 ↔ b0 ≤ 0x7f#8 := by
  utf8_byte8_decide b0

/-- Soundness and bounds of `utf8StepPrefix bs = .inl k`: `1 ≤ k ≤ 4`, `k ≤ bs.length`,
    `bs.take k` is valid UTF-8, and `isUtf8 bs = isUtf8 (bs.drop k)`. -/
theorem utf8StepPrefix_inl_spec {bs : List (BitVec 8)} {k : Nat}
    (h : utf8StepPrefix bs = .inl k) :
    1 ≤ k ∧ k ≤ 4 ∧ k ≤ bs.length ∧ isUtf8 (bs.take k) = true ∧ isUtf8 bs = isUtf8 (bs.drop k) := by
  cases bs with
  | nil => simp [utf8StepPrefix] at h
  | cons b0 r1 =>
    by_cases h7f : b0 ≤ 0x7f#8
    · rw [utf8StepPrefix_ascii h7f] at h; cases h
      have hb_lt : b0.toNat < 128 := by
        have := BitVec.le_def.mp h7f
        have h7 : (0x7f#8 : BitVec 8).toNat = 127 := rfl
        omega
      refine ⟨by omega, by omega, by simp, ?_, ?_⟩
      · simp [isUtf8_cons_ascii hb_lt, isUtf8]
      · simpa using isUtf8_cons_ascii hb_lt
    · rcases expectedUtf8Width_cases b0 with hw0 | hw1 | hw2 | hw3 | hw4
      · rw [utf8StepPrefix_width0 h7f hw0] at h; cases h
      · exact absurd ((expectedUtf8Width_eq_one_iff b0).mp hw1) h7f
      · simp only [utf8StepPrefix, h7f, ↓reduceIte, hw2] at h
        cases r1 with
        | nil => cases h
        | cons b1 r2 =>
          by_cases hc1 : isCont b1 = true
          · simp only [hc1, ↓reduceIte] at h; cases h
            refine ⟨by omega, by omega, by simp, ?_, ?_⟩
            · simp only [List.take_succ_cons, List.take_zero]
              rw [isUtf8_width2_eq hw2 []]; simp [hc1, isUtf8]
            · simp only [List.drop_succ_cons, List.drop_zero]
              rw [isUtf8_width2_eq hw2 r2]; simp [hc1]
          · simp only [Bool.eq_false_iff.mpr hc1, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [utf8StepPrefix, h7f, ↓reduceIte, hw3] at h
        cases r1 with
        | nil => cases h
        | cons b1 r2 =>
          by_cases hok1 : utf8Width3SecondOk b0 b1 = true
          · simp only [hok1, ↓reduceIte] at h
            cases r2 with
            | nil => cases h
            | cons b2 r3 =>
              by_cases hc2 : isCont b2 = true
              · simp only [hc2, ↓reduceIte] at h; cases h
                refine ⟨by omega, by omega, by simp, ?_, ?_⟩
                · simp only [List.take_succ_cons, List.take_zero]
                  rw [isUtf8_width3_eq hw3 [b2]]
                  change (utf8Width3SecondOk b0 b1 && isCont b2 && isUtf8 []) = true
                  simp [hok1, hc2, isUtf8]
                · simp only [List.drop_succ_cons, List.drop_zero]
                  rw [isUtf8_width3_eq hw3 (b2 :: r3)]
                  change (utf8Width3SecondOk b0 b1 && isCont b2 && isUtf8 r3) = isUtf8 r3
                  simp [hok1, hc2]
              · simp only [Bool.eq_false_iff.mpr hc2, Bool.false_eq_true, ↓reduceIte] at h; cases h
          · simp only [Bool.eq_false_iff.mpr hok1, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [utf8StepPrefix, h7f, ↓reduceIte, hw4] at h
        cases r1 with
        | nil => cases h
        | cons b1 r2 =>
          by_cases hok1 : utf8Width4SecondOk b0 b1 = true
          · simp only [hok1, ↓reduceIte] at h
            cases r2 with
            | nil => cases h
            | cons b2 r3 =>
              by_cases hc2 : isCont b2 = true
              · simp only [hc2, ↓reduceIte] at h
                cases r3 with
                | nil => cases h
                | cons b3 r4 =>
                  by_cases hc3 : isCont b3 = true
                  · simp only [hc3, ↓reduceIte] at h; cases h
                    refine ⟨by omega, by omega, by simp, ?_, ?_⟩
                    · simp only [List.take_succ_cons, List.take_zero]
                      rw [isUtf8_width4_eq hw4 [b2, b3]]
                      change (utf8Width4SecondOk b0 b1 && isCont b2 && isCont b3 && isUtf8 []) = true
                      simp [hok1, hc2, hc3, isUtf8]
                    · simp only [List.drop_succ_cons, List.drop_zero]
                      rw [isUtf8_width4_eq hw4 (b2 :: b3 :: r4)]
                      change (utf8Width4SecondOk b0 b1 && isCont b2 && isCont b3 && isUtf8 r4) = isUtf8 r4
                      simp [hok1, hc2, hc3]
                  · simp only [Bool.eq_false_iff.mpr hc3, Bool.false_eq_true, ↓reduceIte] at h; cases h
              · simp only [Bool.eq_false_iff.mpr hc2, Bool.false_eq_true, ↓reduceIte] at h; cases h
          · simp only [Bool.eq_false_iff.mpr hok1, Bool.false_eq_true, ↓reduceIte] at h; cases h

/-- Soundness and bounds of `utf8StepPrefix bs = .inr e` on non-empty `bs`: `1 ≤ e ≤ 3`,
    `e ≤ bs.length`, and `isUtf8 bs = false`. -/
theorem utf8StepPrefix_inr_spec {bs : List (BitVec 8)} {e : Nat}
    (hne : bs ≠ []) (h : utf8StepPrefix bs = .inr e) :
    1 ≤ e ∧ e ≤ 3 ∧ e ≤ bs.length ∧ isUtf8 bs = false := by
  cases bs with
  | nil => exact absurd rfl hne
  | cons b0 r1 =>
    by_cases h7f : b0 ≤ 0x7f#8
    · rw [utf8StepPrefix_ascii h7f] at h; cases h
    · rcases expectedUtf8Width_cases b0 with hw0 | hw1 | hw2 | hw3 | hw4
      · rw [utf8StepPrefix_width0 h7f hw0] at h; cases h
        exact ⟨by omega, by omega, by simp, isUtf8_width0_false h7f hw0 r1⟩
      · exact absurd ((expectedUtf8Width_eq_one_iff b0).mp hw1) h7f
      · simp only [utf8StepPrefix, h7f, ↓reduceIte, hw2] at h
        cases r1 with
        | nil =>
          cases h
          exact ⟨by omega, by omega, by simp, isUtf8_singleton_non_ascii h7f⟩
        | cons b1 r2 =>
          by_cases hc1 : isCont b1 = true
          · simp only [hc1, ↓reduceIte] at h; cases h
          · have hcf : isCont b1 = false := Bool.eq_false_iff.mpr hc1
            simp only [hcf, Bool.false_eq_true, ↓reduceIte] at h; cases h
            refine ⟨by omega, by omega, by simp, ?_⟩
            rw [isUtf8_width2_eq hw2 r2, hcf]; rfl
      · simp only [utf8StepPrefix, h7f, ↓reduceIte, hw3] at h
        cases r1 with
        | nil =>
          cases h
          exact ⟨by omega, by omega, by simp, isUtf8_singleton_non_ascii h7f⟩
        | cons b1 r2 =>
          by_cases hok1 : utf8Width3SecondOk b0 b1 = true
          · simp only [hok1, ↓reduceIte] at h
            cases r2 with
            | nil =>
              cases h
              refine ⟨by omega, by omega, by simp, ?_⟩
              rw [isUtf8_width3_eq hw3 []]
            | cons b2 r3 =>
              by_cases hc2 : isCont b2 = true
              · simp only [hc2, ↓reduceIte] at h; cases h
              · have hcf : isCont b2 = false := Bool.eq_false_iff.mpr hc2
                simp only [hcf, Bool.false_eq_true, ↓reduceIte] at h; cases h
                refine ⟨by omega, by omega, by simp, ?_⟩
                rw [isUtf8_width3_eq hw3 (b2 :: r3)]
                change (utf8Width3SecondOk b0 b1 && isCont b2 && isUtf8 r3) = false
                simp [hcf]
          · have hokf : utf8Width3SecondOk b0 b1 = false := Bool.eq_false_iff.mpr hok1
            simp only [hokf, Bool.false_eq_true, ↓reduceIte] at h; cases h
            refine ⟨by omega, by omega, by simp, ?_⟩
            rw [isUtf8_width3_eq hw3 r2]
            cases r2 with
            | nil => rfl
            | cons b2 r3 =>
              change (utf8Width3SecondOk b0 b1 && isCont b2 && isUtf8 r3) = false
              simp [hokf]
      · simp only [utf8StepPrefix, h7f, ↓reduceIte, hw4] at h
        cases r1 with
        | nil =>
          cases h
          exact ⟨by omega, by omega, by simp, isUtf8_singleton_non_ascii h7f⟩
        | cons b1 r2 =>
          by_cases hok1 : utf8Width4SecondOk b0 b1 = true
          · simp only [hok1, ↓reduceIte] at h
            cases r2 with
            | nil =>
              cases h
              refine ⟨by omega, by omega, by simp, ?_⟩
              rw [isUtf8_width4_eq hw4 []]
            | cons b2 r3 =>
              by_cases hc2 : isCont b2 = true
              · simp only [hc2, ↓reduceIte] at h
                cases r3 with
                | nil =>
                  cases h
                  refine ⟨by omega, by omega, by simp, ?_⟩
                  rw [isUtf8_width4_eq hw4 [b2]]
                | cons b3 r4 =>
                  by_cases hc3 : isCont b3 = true
                  · simp only [hc3, ↓reduceIte] at h; cases h
                  · have hcf : isCont b3 = false := Bool.eq_false_iff.mpr hc3
                    simp only [hcf, Bool.false_eq_true, ↓reduceIte] at h; cases h
                    refine ⟨by omega, by omega, by simp, ?_⟩
                    rw [isUtf8_width4_eq hw4 (b2 :: b3 :: r4)]
                    change (utf8Width4SecondOk b0 b1 && isCont b2 && isCont b3 && isUtf8 r4) = false
                    simp [hcf]
              · have hcf : isCont b2 = false := Bool.eq_false_iff.mpr hc2
                simp only [hcf, Bool.false_eq_true, ↓reduceIte] at h; cases h
                refine ⟨by omega, by omega, by simp, ?_⟩
                rw [isUtf8_width4_eq hw4 (b2 :: r3)]
                cases r3 with
                | nil => rfl
                | cons b3 r4 =>
                  change (utf8Width4SecondOk b0 b1 && isCont b2 && isCont b3 && isUtf8 r4) = false
                  simp [hcf]
          · have hokf : utf8Width4SecondOk b0 b1 = false := Bool.eq_false_iff.mpr hok1
            simp only [hokf, Bool.false_eq_true, ↓reduceIte] at h; cases h
            refine ⟨by omega, by omega, by simp, ?_⟩
            rw [isUtf8_width4_eq hw4 r2]
            rcases r2 with _ | ⟨b2, _ | ⟨b3, r4⟩⟩
            · rfl
            · rfl
            · change (utf8Width4SecondOk b0 b1 && isCont b2 && isCont b3 && isUtf8 r4) = false
              simp [hokf]

/-! ## 3. Chunk Scanner (`utf8ChunkScan`) & `Utf8Chunks::next` Model (`utf8ChunkNext`) -/

/-- Scan `bs` to find `(validLen, invalidLen)` for the next `Utf8Chunk`:
    advances over valid RFC 3629 scalars until either end-of-slice (`invalidLen = 0`) or the
    first maximal ill-formed prefix (`1 ≤ invalidLen ≤ 3`). -/
@[expose] def utf8ChunkScan (bs : List (BitVec 8)) : Nat × Nat :=
  match bs with
  | [] => (0, 0)
  | b0 :: r1 =>
    match h : utf8StepPrefix (b0 :: r1) with
    | .inl k =>
      have hk : 1 ≤ k := (utf8StepPrefix_inl_spec h).1
      have _ : ((b0 :: r1).drop k).length < (b0 :: r1).length := by
        simp only [List.length_drop, List.length_cons]; omega
      let res := utf8ChunkScan ((b0 :: r1).drop k)
      (k + res.1, res.2)
    | .inr e => (0, e)
termination_by bs.length

theorem utf8ChunkScan_nil : utf8ChunkScan [] = (0, 0) := by
  rw [utf8ChunkScan]

theorem utf8ChunkScan_step_valid {bs : List (BitVec 8)} {k : Nat}
    (hne : bs ≠ []) (h : utf8StepPrefix bs = .inl k) :
    utf8ChunkScan bs = (k + (utf8ChunkScan (bs.drop k)).1, (utf8ChunkScan (bs.drop k)).2) := by
  cases bs with
  | nil => exact absurd rfl hne
  | cons b0 r1 =>
    conv => lhs; unfold utf8ChunkScan
    split <;> rename_i heq
    · rw [h] at heq; cases heq; rfl
    · rw [h] at heq; cases heq

theorem utf8ChunkScan_step_invalid {bs : List (BitVec 8)} {e : Nat}
    (hne : bs ≠ []) (h : utf8StepPrefix bs = .inr e) :
    utf8ChunkScan bs = (0, e) := by
  cases bs with
  | nil => exact absurd rfl hne
  | cons b0 r1 =>
    conv => lhs; unfold utf8ChunkScan
    split <;> rename_i heq
    · rw [h] at heq; cases heq
    · rw [h] at heq; cases heq; rfl

/-- Master structural invariant of `utf8ChunkScan bs = (v, e)`. -/
theorem utf8ChunkScan_spec (bs : List (BitVec 8)) :
    let (v, e) := utf8ChunkScan bs
    v + e ≤ bs.length ∧
    e ≤ 3 ∧
    isUtf8 (bs.take v) = true ∧
    (bs ≠ [] → 0 < v + e) ∧
    (e = 0 ↔ isUtf8 bs = true) ∧
    (e = 0 → v = bs.length) := by
  cases bs with
  | nil =>
    simp [utf8ChunkScan_nil, isUtf8]
  | cons b0 r1 =>
    have hne : b0 :: r1 ≠ [] := List.cons_ne_nil _ _
    cases hst : utf8StepPrefix (b0 :: r1) with
    | inl k =>
      obtain ⟨hk1, _hk4, hkle, htk_k, his_drop⟩ := utf8StepPrefix_inl_spec hst
      have _ : ((b0 :: r1).drop k).length < (b0 :: r1).length := by
        simp only [List.length_drop, List.length_cons]; omega
      have hih := utf8ChunkScan_spec ((b0 :: r1).drop k)
      rw [utf8ChunkScan_step_valid hne hst]
      dsimp only [] at hih ⊢
      rcases hih with ⟨hbnd', he3', htk', _hpos', he0', hvlen'⟩
      rw [List.length_drop] at hbnd' hvlen'
      have htk_full : isUtf8 ((b0 :: r1).take (k + (utf8ChunkScan ((b0 :: r1).drop k)).1)) = true := by
        rw [List.take_add, isUtf8_append_of_valid_left htk_k, htk']
      refine ⟨by omega, he3', htk_full, fun _ => by omega, ?_, ?_⟩
      · rw [he0', ← his_drop]
      · intro he0; have := hvlen' he0; omega
    | inr e =>
      obtain ⟨he1, he3, hele, his_false⟩ := utf8StepPrefix_inr_spec hne hst
      rw [utf8ChunkScan_step_invalid hne hst]
      dsimp only []
      refine ⟨by omega, he3, rfl, fun _ => by omega, ?_, fun h0 => absurd h0 (by omega)⟩
      simp [his_false, show e ≠ 0 by omega]
termination_by bs.length

theorem utf8ChunkScan_of_isUtf8 {bs : List (BitVec 8)} (h : isUtf8 bs = true) :
    utf8ChunkScan bs = (bs.length, 0) := by
  have hs := utf8ChunkScan_spec bs
  dsimp only [] at hs
  have he0 : (utf8ChunkScan bs).2 = 0 := hs.2.2.2.2.1.mpr h
  have hv : (utf8ChunkScan bs).1 = bs.length := hs.2.2.2.2.2 he0
  exact Prod.ext hv he0

theorem utf8ChunkScan_of_ascii {bs : List (BitVec 8)} (h : ∀ b ∈ bs, b.toNat < 0x80) :
    utf8ChunkScan bs = (bs.length, 0) := by
  apply utf8ChunkScan_of_isUtf8
  have := isUtf8_append_ascii (a := bs) (r := []) h
  simpa [isUtf8] using this

/-- Pure specification of `core::str::lossy::Utf8Chunks::next`:
    returns `none` on `[]`, and `some (valid, invalid, rest)` on non-empty input. -/
@[expose] def utf8ChunkNext (bs : List (BitVec 8)) :
    Option (List (BitVec 8) × List (BitVec 8) × List (BitVec 8)) :=
  match bs with
  | [] => none
  | _ :: _ =>
    let (v, e) := utf8ChunkScan bs
    some (bs.take v, (bs.drop v).take e, bs.drop (v + e))

theorem utf8ChunkNext_nil : utf8ChunkNext [] = none := rfl

theorem utf8ChunkNext_eq_none_iff {bs : List (BitVec 8)} :
    utf8ChunkNext bs = none ↔ bs = [] := by
  cases bs <;> simp [utf8ChunkNext]

theorem utf8ChunkNext_concat {bs valid invalid rest : List (BitVec 8)}
    (h : utf8ChunkNext bs = some (valid, invalid, rest)) :
    valid ++ invalid ++ rest = bs := by
  cases bs with
  | nil => simp [utf8ChunkNext] at h
  | cons b0 r1 =>
    simp only [utf8ChunkNext, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]

theorem utf8ChunkNext_valid_utf8 {bs valid invalid rest : List (BitVec 8)}
    (h : utf8ChunkNext bs = some (valid, invalid, rest)) :
    isUtf8 valid = true ∧ ValidUtf8 valid := by
  cases bs with
  | nil => simp [utf8ChunkNext] at h
  | cons b0 r1 =>
    simp only [utf8ChunkNext, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _, _⟩
    have hok := (utf8ChunkScan_spec (b0 :: r1)).2.2.1
    exact ⟨hok, (validUtf8_iff_isUtf8 _).mpr hok⟩

theorem utf8ChunkNext_invalid_len_le {bs valid invalid rest : List (BitVec 8)}
    (h : utf8ChunkNext bs = some (valid, invalid, rest)) :
    invalid.length ≤ 3 := by
  cases bs with
  | nil => simp [utf8ChunkNext] at h
  | cons b0 r1 =>
    simp only [utf8ChunkNext, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl, _⟩
    have he3 := (utf8ChunkScan_spec (b0 :: r1)).2.1
    rw [List.length_take, List.length_drop]
    omega

theorem utf8ChunkNext_rest_length_lt {bs valid invalid rest : List (BitVec 8)}
    (h : utf8ChunkNext bs = some (valid, invalid, rest)) :
    rest.length < bs.length := by
  cases bs with
  | nil => simp [utf8ChunkNext] at h
  | cons b0 r1 =>
    simp only [utf8ChunkNext, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, _, rfl⟩
    have hpos := (utf8ChunkScan_spec (b0 :: r1)).2.2.2.1 (List.cons_ne_nil _ _)
    rw [List.length_drop]
    simp only [List.length_cons] at hpos ⊢
    omega

theorem utf8ChunkNext_lengths {bs valid invalid rest : List (BitVec 8)}
    (h : utf8ChunkNext bs = some (valid, invalid, rest)) :
    valid.length = (utf8ChunkScan bs).1 ∧
    invalid.length = (utf8ChunkScan bs).2 ∧
    rest.length = bs.length - ((utf8ChunkScan bs).1 + (utf8ChunkScan bs).2) := by
  cases bs with
  | nil => simp [utf8ChunkNext] at h
  | cons b0 r1 =>
    have hbnd := (utf8ChunkScan_spec (b0 :: r1)).1
    simp only [utf8ChunkNext, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    simp only [List.length_take, List.length_drop]
    exact ⟨Nat.min_eq_left (by omega), Nat.min_eq_left (by omega), trivial⟩

theorem utf8ChunkNext_invalid_nil_iff {bs valid invalid rest : List (BitVec 8)}
    (h : utf8ChunkNext bs = some (valid, invalid, rest)) :
    invalid = [] ↔ isUtf8 bs = true := by
  have hl := (utf8ChunkNext_lengths h).2.1
  have hs := (utf8ChunkScan_spec bs).2.2.2.2.1
  rw [← List.length_eq_zero_iff, hl, hs]

theorem utf8ChunkNext_of_isUtf8 {bs : List (BitVec 8)}
    (hne : bs ≠ []) (h : isUtf8 bs = true) :
    utf8ChunkNext bs = some (bs, [], []) := by
  cases bs with
  | nil => exact absurd rfl hne
  | cons b0 r1 =>
    simp only [utf8ChunkNext, utf8ChunkScan_of_isUtf8 h, List.take_length,
      List.take_zero, Nat.add_zero, List.drop_length]

theorem utf8ChunkNext_of_ascii {bs : List (BitVec 8)}
    (hne : bs ≠ []) (h : ∀ b ∈ bs, b.toNat < 0x80) :
    utf8ChunkNext bs = some (bs, [], []) := by
  apply utf8ChunkNext_of_isUtf8 hne
  have := isUtf8_append_ascii (a := bs) (r := []) h
  simpa [isUtf8] using this

/-! ## 4. Lossy UTF-8 Conversion (`fromUtf8LossyBytes`) & Pure Laws -/

/-- Exact pure specification of `alloc::string::String::from_utf8_lossy(bs)`:
    iteratively consumes `utf8ChunkNext bs`, keeping every valid chunk and replacing every
    non-empty maximal invalid prefix with `U+FFFD` (`[0xef#8, 0xbf#8, 0xbd#8]`). -/
@[expose] def fromUtf8LossyBytes (bs : List (BitVec 8)) : List (BitVec 8) :=
  match h : utf8ChunkNext bs with
  | none => []
  | some (valid, invalid, rest) =>
    have _ : rest.length < bs.length := utf8ChunkNext_rest_length_lt h
    if invalid.isEmpty then
      valid ++ fromUtf8LossyBytes rest
    else
      valid ++ utf8ReplacementBytes ++ fromUtf8LossyBytes rest
termination_by bs.length

theorem fromUtf8LossyBytes_nil : fromUtf8LossyBytes [] = [] := by
  rw [fromUtf8LossyBytes]; rfl

theorem fromUtf8LossyBytes_step {bs valid invalid rest : List (BitVec 8)}
    (h : utf8ChunkNext bs = some (valid, invalid, rest)) :
    fromUtf8LossyBytes bs =
      if invalid.isEmpty then
        valid ++ fromUtf8LossyBytes rest
      else
        valid ++ utf8ReplacementBytes ++ fromUtf8LossyBytes rest := by
  conv => lhs; unfold fromUtf8LossyBytes
  split <;> rename_i heq
  · rw [h] at heq; cases heq
  · rw [h] at heq; cases heq; rfl

theorem fromUtf8LossyBytes_of_isUtf8 {bs : List (BitVec 8)} (h : isUtf8 bs = true) :
    fromUtf8LossyBytes bs = bs := by
  cases bs with
  | nil => exact fromUtf8LossyBytes_nil
  | cons b0 r1 =>
    rw [fromUtf8LossyBytes_step (utf8ChunkNext_of_isUtf8 (List.cons_ne_nil _ _) h)]
    simp [fromUtf8LossyBytes_nil]

theorem fromUtf8LossyBytes_of_ascii {bs : List (BitVec 8)} (h : ∀ b ∈ bs, b.toNat < 0x80) :
    fromUtf8LossyBytes bs = bs := by
  apply fromUtf8LossyBytes_of_isUtf8
  have := isUtf8_append_ascii (a := bs) (r := []) h
  simpa [isUtf8] using this

/-- Output of `fromUtf8LossyBytes` is unconditionally valid RFC 3629 UTF-8. -/
theorem isUtf8_fromUtf8LossyBytes (bs : List (BitVec 8)) :
    isUtf8 (fromUtf8LossyBytes bs) = true := by
  cases h : utf8ChunkNext bs with
  | none =>
    have hbs : bs = [] := utf8ChunkNext_eq_none_iff.mp h
    subst hbs; rw [fromUtf8LossyBytes_nil]; rfl
  | some chunk =>
    rcases chunk with ⟨valid, invalid, rest⟩
    have _ : rest.length < bs.length := utf8ChunkNext_rest_length_lt h
    have hih := isUtf8_fromUtf8LossyBytes rest
    have hv : isUtf8 valid = true := (utf8ChunkNext_valid_utf8 h).1
    rw [fromUtf8LossyBytes_step h]
    split
    · exact isUtf8_append hv hih
    · exact isUtf8_append (isUtf8_append hv isUtf8_utf8ReplacementBytes) hih
termination_by bs.length

/-- Output of `fromUtf8LossyBytes` always satisfies `Pure.ValidUtf8`. -/
theorem validUtf8_fromUtf8LossyBytes (bs : List (BitVec 8)) :
    ValidUtf8 (fromUtf8LossyBytes bs) :=
  (validUtf8_iff_isUtf8 _).mpr (isUtf8_fromUtf8LossyBytes bs)

/-- `fromUtf8LossyBytes` is idempotent. -/
theorem fromUtf8LossyBytes_idempotent (bs : List (BitVec 8)) :
    fromUtf8LossyBytes (fromUtf8LossyBytes bs) = fromUtf8LossyBytes bs :=
  fromUtf8LossyBytes_of_isUtf8 (isUtf8_fromUtf8LossyBytes bs)

/-- Worst-case byte expansion bound: every invalid prefix of `1..3` bytes emits `3` bytes,
    so `(fromUtf8LossyBytes bs).length ≤ 3 * bs.length`. -/
theorem fromUtf8LossyBytes_length_le (bs : List (BitVec 8)) :
    (fromUtf8LossyBytes bs).length ≤ 3 * bs.length := by
  cases h : utf8ChunkNext bs with
  | none =>
    have hbs : bs = [] := utf8ChunkNext_eq_none_iff.mp h
    subst hbs; simp [fromUtf8LossyBytes_nil]
  | some chunk =>
    rcases chunk with ⟨valid, invalid, rest⟩
    have _ : rest.length < bs.length := utf8ChunkNext_rest_length_lt h
    have hih := fromUtf8LossyBytes_length_le rest
    have hcat := congrArg List.length (utf8ChunkNext_concat h)
    simp only [List.length_append] at hcat
    rw [fromUtf8LossyBytes_step h]
    split
    · simp only [List.length_append]; omega
    · rename_i hne
      have hpos : 1 ≤ invalid.length := by
        cases invalid with
        | nil => simp at hne
        | cons _ _ => simp
      simp only [List.length_append, utf8ReplacementBytes_length]
      omega
termination_by bs.length

end VerifiedLibraries.RustStd.Pure

end
