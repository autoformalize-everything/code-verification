/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Object.TypesCore

/-!
# Linear-Time Kernel `String` Byte & Comparison Lemmas (`ProofLib.Object.FastString`)

- **Layer / Role**: Untrusted proof infrastructure (`ProofLib.Object`, pure Lean — zero `Lean`
  metaprogramming imports so `*Atoms.lean` and `*BasePlacement.lean` `.olean` cones stay minimal).
- **Purpose & Key Exports**:
  In Lean 4.35, projecting `s.toByteArray` or evaluating `s == t` / `s < t` directly on a `String`
  literal in the kernel reduces via `String.ofList → List.utf8Encode → List.toByteArray →
  ByteArray.push → List.concat`, which is `O(L²)` (~1–23 s per 250-char symbol).
  By contrast, proving `s = String.ofList cs` via `rfl` compares the kernel's `String.ofList`
  constructor expansion head-to-head in `O(L)` (~3 ms) without ever unfolding `List.toByteArray`.
  This module provides `O(L)` bridges from `s = String.ofList …` to `s.toByteArray.data.toList`,
  `String` equality/inequality/ordering, `AtomId` / `TargetRef` equality, and `List String`
  membership (`noDeadSymTarget` / `noDeadSymRelocs`).
-/

set_option autoImplicit false

namespace AtomSep.ObjLink

public section

/-- Convert a list of ASCII byte values (`< 128`) into a `List Char`. -/
@[expose] def asciiNatsToChars : List Nat → List Char
  | [] => []
  | n :: ns => Char.ofNat n :: asciiNatsToChars ns

/-- Convert a list of byte values into a `List UInt8`. -/
@[expose] def asciiNatsToUInt8 : List Nat → List UInt8
  | [] => []
  | n :: ns => UInt8.ofNat n :: asciiNatsToUInt8 ns

/-- Computable check that every byte in `ns` is 7-bit ASCII (`< 128`). -/
@[expose] def allAsciiNats : List Nat → Bool
  | [] => true
  | n :: ns => Nat.blt n 128 && allAsciiNats ns

/-- Kernel-fast `List UInt8` boolean equality using `Nat.beq` directly on byte values. -/
@[expose] def u8ListBeq : List UInt8 → List UInt8 → Bool
  | [], [] => true
  | a :: as, b :: bs => bif Nat.beq a.toBitVec.toFin.val b.toBitVec.toFin.val then u8ListBeq as bs else false
  | _, _ => false

theorem u8ListBeq_eq_beq : ∀ (xs ys : List UInt8), u8ListBeq xs ys = (xs == ys)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by
    have hab : Nat.beq a.toBitVec.toFin.val b.toBitVec.toFin.val = (a == b) := by
      cases hab' : (a == b)
      · have hne : a ≠ b := by
          intro heq; subst heq; simp at hab'
        have hval : a.toBitVec.toFin.val ≠ b.toBitVec.toFin.val := by
          intro h
          apply hne
          cases a with | ofBitVec ab =>
          cases b with | ofBitVec bb =>
          cases ab with | ofFin af =>
          cases bb with | ofFin bf =>
          cases af; cases bf
          simp at h; subst h; rfl
        exact beq_false_of_ne hval
      · have heq : a = b := beq_iff_eq.mp hab'
        subst heq
        exact Nat.beq_refl _
    change (bif Nat.beq a.toBitVec.toFin.val b.toBitVec.toFin.val then u8ListBeq as bs else false) =
      ((a == b) && (as == bs))
    rw [hab]
    cases (a == b)
    · rfl
    · simp only [Bool.cond_true, Bool.true_and, u8ListBeq_eq_beq as bs]

theorem ofList_toByteArray_toList (cs : List Char) :
    (String.ofList cs).toByteArray.data.toList = cs.flatMap String.utf8EncodeChar := by
  change (cs.flatMap String.utf8EncodeChar).toByteArray.data.toList = _
  simp

private theorem utf8EncodeChar_ascii (n : Nat) (hn : n < 128) :
    String.utf8EncodeChar (Char.ofNat n) = [UInt8.ofNat n] := by
  have hv : n.isValidChar := Or.inl (by omega)
  have hval : (Char.ofNat n).toNat = n := by
    simp [Char.ofNat, Char.ofNatAux, hv]
  unfold String.utf8EncodeChar
  simp [hval, show ¬(127 < n) by omega]

theorem ofList_asciiNats_toByteArray_toList (ns : List Nat) (h : allAsciiNats ns = true) :
    (String.ofList (asciiNatsToChars ns)).toByteArray.data.toList = asciiNatsToUInt8 ns := by
  rw [ofList_toByteArray_toList]
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    simp only [allAsciiNats, Bool.and_eq_true] at h
    have hn : n < 128 := by simpa [Nat.blt_eq] using h.1
    simp only [asciiNatsToChars, List.flatMap_cons, utf8EncodeChar_ascii n hn,
      List.singleton_append, asciiNatsToUInt8, ih h.2]

/-- Extract `s.toByteArray.data.toList` in `O(L)` kernel time for any ASCII string literal `s`
    by matching `s = String.ofList (asciiNatsToChars ns)` head-to-head without unfolding
    `List.toByteArray`. -/
theorem str_toByteArray_toList_of_asciiNats (s : String) (ns : List Nat)
    (hAscii : allAsciiNats ns = true)
    (hEq : s = String.ofList (asciiNatsToChars ns)) :
    s.toByteArray.data.toList = asciiNatsToUInt8 ns := by
  rw [hEq]
  exact ofList_asciiNats_toByteArray_toList ns hAscii

/-- General UTF-8 `O(L)` byte-list extraction for any `String` literal `s` via `String.ofList`. -/
theorem str_toByteArray_toList_of_chars (s : String) (cs : List Char)
    (hEq : s = String.ofList cs) :
    s.toByteArray.data.toList = cs.flatMap String.utf8EncodeChar := by
  rw [hEq]
  exact ofList_toByteArray_toList cs

/-- `O(L)` `String` boolean equality from pre-extracted byte lists. -/
theorem str_beq_of_bytes {s₁ s₂ : String} {bs₁ bs₂ : List UInt8}
    (h₁ : s₁.toByteArray.data.toList = bs₁)
    (h₂ : s₂.toByteArray.data.toList = bs₂) :
    (s₁ == s₂) = u8ListBeq bs₁ bs₂ := by
  rw [u8ListBeq_eq_beq]
  cases h : (bs₁ == bs₂)
  · have hne : s₁ ≠ s₂ := by
      intro heq
      subst heq
      rw [h₁] at h₂
      subst h₂
      simp at h
    exact beq_false_of_ne hne
  · have hbeq : bs₁ = bs₂ := beq_iff_eq.mp h
    have hba : s₁.toByteArray = s₂.toByteArray := by
      cases hb1 : s₁.toByteArray with | mk d1 =>
      cases hb2 : s₂.toByteArray with | mk d2 =>
      cases d1 with | mk l1 =>
      cases d2 with | mk l2 =>
      simp [hb1] at h₁
      simp [hb2] at h₂
      subst h₁; subst h₂; subst hbeq; rfl
    have heq : s₁ = s₂ := by
      cases s₁; cases s₂
      simp only at hba
      subst hba; rfl
    subst heq
    exact beq_self_eq_true s₁

/-- `O(L)` `String` disequality from pre-extracted byte lists. -/
theorem str_ne_of_bytes {s₁ s₂ : String} {bs₁ bs₂ : List UInt8}
    (h₁ : s₁.toByteArray.data.toList = bs₁)
    (h₂ : s₂.toByteArray.data.toList = bs₂)
    (hne : u8ListBeq bs₁ bs₂ = false) :
    s₁ ≠ s₂ := by
  intro heq
  have hbeq : (s₁ == s₂) = true := beq_iff_eq.mpr heq
  rw [str_beq_of_bytes h₁ h₂, hne] at hbeq
  cases hbeq

/-- `O(L)` `String` strict ordering equivalence via `String.ofList` (`String.toList_ofList`). -/
theorem str_lt_iff_ofList {s₁ s₂ : String} {cs₁ cs₂ : List Char}
    (h₁ : s₁ = String.ofList cs₁)
    (h₂ : s₂ = String.ofList cs₂) :
    (s₁ < s₂) ↔ (cs₁ < cs₂) := by
  rw [h₁, h₂]
  rw [← String.toList_lt_toList_iff]
  rw [String.toList_ofList, String.toList_ofList]

/-- `O(L)` `String` strict ordering witness via `String.ofList`. -/
theorem str_lt_of_ofList {s₁ s₂ : String} {cs₁ cs₂ : List Char}
    (h₁ : s₁ = String.ofList cs₁)
    (h₂ : s₂ = String.ofList cs₂)
    (hlt : decide (cs₁ < cs₂) = true) :
    s₁ < s₂ :=
  (str_lt_iff_ofList h₁ h₂).mpr (of_decide_eq_true hlt)

/-- `O(L)` `String` non-strict ordering witness via `String.ofList`. -/
theorem str_le_of_ofList {s₁ s₂ : String} {cs₁ cs₂ : List Char}
    (h₁ : s₁ = String.ofList cs₁)
    (h₂ : s₂ = String.ofList cs₂)
    (hle : decide (cs₂ < cs₁) = false) :
    s₁ ≤ s₂ := by
  change ¬(s₂ < s₁)
  rw [str_lt_iff_ofList h₂ h₁]
  exact of_decide_eq_false hle

/-- `O(L)` `AtomId` boolean equality from pre-extracted unit byte lists. -/
theorem atomId_beq_of_bytes {u₁ u₂ : String} {i₁ i₂ : Nat} {bs₁ bs₂ : List UInt8}
    (h₁ : u₁.toByteArray.data.toList = bs₁)
    (h₂ : u₂.toByteArray.data.toList = bs₂) :
    ((AtomId.mk u₁ i₁) == (AtomId.mk u₂ i₂)) = (u8ListBeq bs₁ bs₂ && Nat.beq i₁ i₂) := by
  change ((u₁ == u₂) && (i₁ == i₂)) = _
  rw [str_beq_of_bytes h₁ h₂]
  rfl

/-- `O(L)` `TargetRef.sym` boolean equality from pre-extracted symbol byte lists. -/
theorem targetRef_beq_sym_of_bytes {s₁ s₂ : String} {w₁ w₂ : Bool} {bs₁ bs₂ : List UInt8}
    (h₁ : s₁.toByteArray.data.toList = bs₁)
    (h₂ : s₂.toByteArray.data.toList = bs₂) :
    ((TargetRef.sym s₁ w₁) == (TargetRef.sym s₂ w₂)) = (u8ListBeq bs₁ bs₂ && (w₁ == w₂)) := by
  change ((s₁ == s₂) && (w₁ == w₂)) = _
  rw [str_beq_of_bytes h₁ h₂]

/-- `O(L)` `TargetRef.atom` boolean equality from pre-extracted unit byte lists. -/
theorem targetRef_beq_atom_of_bytes {u₁ u₂ : String} {i₁ i₂ o₁ o₂ : Nat} {bs₁ bs₂ : List UInt8}
    (h₁ : u₁.toByteArray.data.toList = bs₁)
    (h₂ : u₂.toByteArray.data.toList = bs₂) :
    ((TargetRef.atom ⟨u₁, i₁⟩ o₁) == (TargetRef.atom ⟨u₂, i₂⟩ o₂)) =
      ((u8ListBeq bs₁ bs₂ && Nat.beq i₁ i₂) && Nat.beq o₁ o₂) := by
  change ((AtomId.mk u₁ i₁ == AtomId.mk u₂ i₂) && (o₁ == o₂)) = _
  rw [atomId_beq_of_bytes h₁ h₂]
  rfl

/-- Check whether `bs` appears in a list of pre-extracted byte lists via `u8ListBeq`. -/
@[expose] def u8BytesListContains (bs : List UInt8) : List (List UInt8) → Bool
  | [] => false
  | x :: xs => u8ListBeq bs x || u8BytesListContains bs xs

/-- Witness that every string in `ss` has byte list matching the corresponding entry in `bss`. -/
@[expose] def StrBytesListEq : List String → List (List UInt8) → Prop
  | [], [] => True
  | s :: ss, bs :: bss => s.toByteArray.data.toList = bs ∧ StrBytesListEq ss bss
  | _, _ => False

/-- `O(L)` `List.contains` for `List String` using pre-extracted byte lists. -/
theorem list_contains_str_of_bytes {s : String} {bs : List UInt8}
    (hs : s.toByteArray.data.toList = bs) :
    ∀ {ss : List String} {bss : List (List UInt8)},
      StrBytesListEq ss bss →
      ss.contains s = u8BytesListContains bs bss
  | [], [], _ => rfl
  | x :: xs, b :: bss, ⟨hx, hxs⟩ => by
    simp only [List.contains_cons, u8BytesListContains, str_beq_of_bytes hs hx,
      list_contains_str_of_bytes hs hxs]

end

end AtomSep.ObjLink
