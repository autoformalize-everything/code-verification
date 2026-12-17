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
# Pure String-Comparison Models (`VerifiedLibraries.Musl.Proofs.Pure.StrCmp`)

ISA-free pure specification models and lemmas for Zig/musl `strcmp` and `strncmp`:
- `pureStrcmpVal`: exact 32-bit sign result (`0#32`, `1#32`, `0xffffffff#32`) on NUL-free byte lists
- `pureStrncmpVal`: exact 32-bit sign result (`0#32`, `1#32`, `0xffffffff#32`) stopping at `n`,
  first NUL byte, or first differing byte
- Equivalence `pureStrncmpVal_nulTerm_eq` linking `pureStrncmpVal n (s1 ++ 0#8 :: t1) (s2 ++ 0#8 :: t2)`
  to `pureStrcmpVal (s1.take n) (s2.take n)`
- Sign/equality characterizations (`pureStrcmpVal_sign`, `pureStrncmpVal_sign`)

Imports **only** `ProofLib.Pure` and `VerifiedLibraries.Musl.Proofs.Pure.MemScan` (`pure-import-boundary`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Pure

open AtomSep.Pure

public section

/-- Exact 32-bit sign result (`0#32`, `1#32`, or `0xffffffff#32`) returned by Zig/musl `strcmp`
    on NUL-free byte lists `s1` and `s2`. -/
@[expose] def pureStrcmpVal : List (BitVec 8) → List (BitVec 8) → BitVec 32
  | [], [] => 0#32
  | [], _ :: _ => 0xffffffff#32
  | _ :: _, [] => 1#32
  | a :: xs, b :: ys =>
    if a == b then pureStrcmpVal xs ys
    else if a.toNat < b.toNat then 0xffffffff#32
    else 1#32

/-- Exact 32-bit sign result (`0#32`, `1#32`, or `0xffffffff#32`) returned by Zig/musl `strncmp`
    on arbitrary byte buffers `bs1`, `bs2` with bound `n`, stopping at `n` bytes, the first NUL
    byte, or the first differing byte. -/
@[expose] def pureStrncmpVal : Nat → List (BitVec 8) → List (BitVec 8) → BitVec 32
  | 0, _, _ => 0#32
  | _, [], _ => 0#32
  | _, _, [] => 0#32
  | n + 1, a :: xs, b :: ys =>
    if a == b then
      if a == 0#8 then 0#32 else pureStrncmpVal n xs ys
    else if a.toNat < b.toNat then 0xffffffff#32
    else 1#32

/-- 32-bit sign comparison helper matching `cmp w9, w8; mov w8, #-1; cneg w8, w8, hs`. -/
@[expose] def byteCmpSign32 (a b : BitVec 8) : BitVec 32 :=
  if a.toNat < b.toNat then 0xffffffff#32 else 1#32

theorem pureStrcmpVal_self : ∀ (s : List (BitVec 8)), pureStrcmpVal s s = 0#32
  | [] => rfl
  | _ :: xs => by simp [pureStrcmpVal, pureStrcmpVal_self xs]

theorem pureStrncmpVal_self : ∀ (n : Nat) (bs : List (BitVec 8)), pureStrncmpVal n bs bs = 0#32
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, a :: xs => by
    simp only [pureStrncmpVal, beq_self_eq_true, ↓reduceIte]
    split
    · rfl
    · exact pureStrncmpVal_self n xs

theorem pureStrncmpVal_zero (bs1 bs2 : List (BitVec 8)) :
    pureStrncmpVal 0 bs1 bs2 = 0#32 := rfl

theorem pureStrcmpVal_sign :
    ∀ (s1 s2 : List (BitVec 8)),
      (pureStrcmpVal s1 s2 = 0#32 ↔ s1 = s2) ∧
      ((pureStrcmpVal s1 s2).toInt < 0 ↔ bytesLt s1 s2 = true) ∧
      (0 < (pureStrcmpVal s1 s2).toInt ↔ bytesLt s2 s1 = true)
  | [], [] => by simp [pureStrcmpVal, bytesLt]
  | [], _ :: _ => by
    simp only [pureStrcmpVal, bytesLt, reduceCtorEq, iff_false]
    refine ⟨by decide, by decide, by decide⟩
  | _ :: _, [] => by
    simp only [pureStrcmpVal, bytesLt, reduceCtorEq, iff_false]
    refine ⟨by decide, by decide, by decide⟩
  | a :: xs, b :: ys => by
    unfold pureStrcmpVal bytesLt
    by_cases hab : (a == b) = true
    · have hEq : a = b := beq_iff_eq.mp hab
      subst hEq
      simp only [beq_self_eq_true, ↓reduceIte, List.cons.injEq, true_and]
      exact pureStrcmpVal_sign xs ys
    · have hNe : a ≠ b := fun h => hab (beq_iff_eq.mpr h)
      have hba : (b == a) = false := beq_eq_false_iff_ne.mpr (Ne.symm hNe)
      have hNatNe : a.toNat ≠ b.toNat := fun h => hNe (BitVec.eq_of_toNat_eq h)
      simp only [hab, hba, Bool.false_eq_true, ↓reduceIte, List.cons.injEq, hNe, false_and,
        decide_eq_true_eq]
      by_cases hlt : a.toNat < b.toNat
      · have hnot : ¬(b.toNat < a.toNat) := by omega
        simp only [hlt, ↓reduceIte, hnot]
        refine ⟨by decide, by decide, by decide⟩
      · have hgt : b.toNat < a.toNat := by omega
        simp only [hlt, ↓reduceIte, hgt]
        refine ⟨by decide, by decide, by decide⟩

theorem pureStrcmpVal_eq_zero_iff (s1 s2 : List (BitVec 8)) :
    pureStrcmpVal s1 s2 = 0#32 ↔ s1 = s2 :=
  (pureStrcmpVal_sign s1 s2).1

theorem pureStrncmpVal_nulTerm_eq :
    ∀ (n : Nat) (s1 s2 t1 t2 : List (BitVec 8)),
      0#8 ∉ s1 → 0#8 ∉ s2 →
      pureStrncmpVal n (s1 ++ 0#8 :: t1) (s2 ++ 0#8 :: t2) =
        pureStrcmpVal (s1.take n) (s2.take n)
  | 0, _, _, _, _, _, _ => rfl
  | _ + 1, [], [], _, _, _, _ => by
    simp [pureStrncmpVal, pureStrcmpVal]
  | _ + 1, [], b :: ys, _, _, _, h2 => by
    have hb : b ≠ 0#8 := fun h => h2 (h ▸ List.Mem.head ys)
    have h0b : (0#8 == b) = false := beq_eq_false_iff_ne.mpr (Ne.symm hb)
    have hbnz : b.toNat ≠ 0 := fun h => hb (BitVec.eq_of_toNat_eq (y := 0#8) h)
    have hlt : (0#8 : BitVec 8).toNat < b.toNat := by change 0 < b.toNat; omega
    simp [pureStrncmpVal, pureStrcmpVal, h0b, show 0 < b.toNat from hlt]
  | _ + 1, a :: xs, [], _, _, h1, _ => by
    have ha : a ≠ 0#8 := fun h => h1 (h ▸ List.Mem.head xs)
    have ha0 : (a == 0#8) = false := beq_eq_false_iff_ne.mpr ha
    simp [pureStrncmpVal, pureStrcmpVal, ha0]
  | n + 1, a :: xs, b :: ys, t1, t2, h1, h2 => by
    have ha : a ≠ 0#8 := fun h => h1 (h ▸ List.Mem.head xs)
    have h1' : 0#8 ∉ xs := fun h => h1 (List.Mem.tail a h)
    have h2' : 0#8 ∉ ys := fun h => h2 (List.Mem.tail b h)
    have ha0 : (a == 0#8) = false := beq_eq_false_iff_ne.mpr ha
    simp only [List.cons_append, List.take_succ_cons, pureStrncmpVal, pureStrcmpVal, ha0,
      Bool.false_eq_true, ↓reduceIte]
    split
    · exact pureStrncmpVal_nulTerm_eq n xs ys t1 t2 h1' h2'
    · rfl

theorem pureStrncmpVal_eq_take :
    ∀ (n : Nat) (bs1 bs2 : List (BitVec 8)),
      pureStrncmpVal n bs1 bs2 = pureStrncmpVal n (bs1.take n) (bs2.take n)
  | 0, _, _ => rfl
  | _ + 1, [], _ => rfl
  | _ + 1, _ :: _, [] => rfl
  | n + 1, a :: xs, b :: ys => by
    simp only [List.take_succ_cons, pureStrncmpVal]
    split
    · split
      · rfl
      · exact pureStrncmpVal_eq_take n xs ys
    · rfl

theorem pureStrncmpVal_of_prefix_eq :
    ∀ (n : Nat) (bs1 bs2 : List (BitVec 8)),
      bs1.take n = bs2.take n →
      pureStrncmpVal n bs1 bs2 = 0#32 := by
  intro n bs1 bs2 h
  rw [pureStrncmpVal_eq_take, h, pureStrncmpVal_self]

theorem pureStrncmpVal_noNul_eq_pureStrcmpVal :
    ∀ (n : Nat) (bs1 bs2 : List (BitVec 8)),
      n ≤ bs1.length → n ≤ bs2.length →
      (0#8 ∉ bs1.take n ∨ 0#8 ∉ bs2.take n) →
      pureStrncmpVal n bs1 bs2 = pureStrcmpVal (bs1.take n) (bs2.take n)
  | 0, _, _, _, _, _ => rfl
  | _ + 1, [], _, h1, _, _ => by simp at h1
  | _ + 1, _ :: _, [], _, h2, _ => by simp at h2
  | n + 1, a :: xs, b :: ys, h1, h2, hno => by
    simp only [List.length_cons, Nat.succ_le_succ_iff] at h1 h2
    simp only [List.take_succ_cons, pureStrncmpVal, pureStrcmpVal]
    by_cases hab : (a == b) = true
    · have hEq : a = b := beq_iff_eq.mp hab
      subst hEq
      have ha : a ≠ 0#8 := by
        rcases hno with h | h
        · exact fun hz => h (hz ▸ List.Mem.head _)
        · exact fun hz => h (hz ▸ List.Mem.head _)
      have ha0 : (a == 0#8) = false := beq_eq_false_iff_ne.mpr ha
      have hno' : 0#8 ∉ xs.take n ∨ 0#8 ∉ ys.take n := by
        rcases hno with h | h
        · exact Or.inl (fun hm => h (List.Mem.tail _ hm))
        · exact Or.inr (fun hm => h (List.Mem.tail _ hm))
      simp only [beq_self_eq_true, ↓reduceIte, ha0, Bool.false_eq_true]
      exact pureStrncmpVal_noNul_eq_pureStrcmpVal n xs ys h1 h2 hno'
    · simp only [hab, Bool.false_eq_true, ↓reduceIte]

theorem pureStrcmpVal_of_prefix_eq_nul :
    ∀ (s1 s2 t1 t2 : List (BitVec 8)) (idx : Nat)
      (h1 : idx < (s1 ++ 0#8 :: t1).length) (h2 : idx < (s2 ++ 0#8 :: t2).length),
      0#8 ∉ s1 → 0#8 ∉ s2 →
      (∀ j (_ : j < idx),
        (s1 ++ 0#8 :: t1)[j]'(by omega) = (s2 ++ 0#8 :: t2)[j]'(by omega) ∧
        (s1 ++ 0#8 :: t1)[j]'(by omega) ≠ 0#8) →
      (s1 ++ 0#8 :: t1)[idx]'h1 = 0#8 →
      (s2 ++ 0#8 :: t2)[idx]'h2 = 0#8 →
      pureStrcmpVal s1 s2 = 0#32
  | [], [], _, _, 0, _, _, _, _, _, _, _ => rfl
  | [], b :: ys, _, _, 0, _, _, _, h2, _, _, hget2 => by
    simp only [List.cons_append, List.getElem_cons_zero] at hget2
    exact absurd (hget2 ▸ List.Mem.head ys) h2
  | a :: xs, [], _, _, 0, _, _, h1, _, _, hget1, _ => by
    simp only [List.cons_append, List.getElem_cons_zero] at hget1
    exact absurd (hget1 ▸ List.Mem.head xs) h1
  | a :: xs, _, _, _, 0, _, _, h1, _, _, hget1, _ => by
    simp only [List.cons_append, List.getElem_cons_zero] at hget1
    exact absurd (hget1 ▸ List.Mem.head xs) h1
  | [], _, _, _, _ + 1, _, _, _, _, hpre, _, _ => by
    have h0 := (hpre 0 (Nat.zero_lt_succ _)).2
    simp at h0
  | _, [], _, _, _ + 1, _, _, _, _, hpre, _, _ => by
    have h0 := hpre 0 (Nat.zero_lt_succ _)
    simp at h0
  | a :: xs, b :: ys, t1, t2, k + 1, h1, h2, hno1, hno2, hpre, hget1, hget2 => by
    have h0 := (hpre 0 (Nat.zero_lt_succ k)).1
    simp only [List.cons_append, List.getElem_cons_zero] at h0
    subst h0
    simp only [pureStrcmpVal, beq_self_eq_true, ↓reduceIte]
    exact pureStrcmpVal_of_prefix_eq_nul xs ys t1 t2 k
      (by simp only [List.cons_append, List.length_cons] at h1; omega)
      (by simp only [List.cons_append, List.length_cons] at h2; omega)
      (fun hm => hno1 (List.Mem.tail _ hm)) (fun hm => hno2 (List.Mem.tail _ hm))
      (fun j hj => by
        have hp := hpre (j + 1) (Nat.succ_lt_succ hj)
        simpa [List.cons_append] using hp)
      (by simpa [List.cons_append] using hget1)
      (by simpa [List.cons_append] using hget2)

theorem pureStrcmpVal_of_prefix_diff :
    ∀ (s1 s2 t1 t2 : List (BitVec 8)) (idx : Nat)
      (h1 : idx < (s1 ++ 0#8 :: t1).length) (h2 : idx < (s2 ++ 0#8 :: t2).length),
      0#8 ∉ s1 → 0#8 ∉ s2 →
      (∀ j (_ : j < idx),
        (s1 ++ 0#8 :: t1)[j]'(by omega) = (s2 ++ 0#8 :: t2)[j]'(by omega) ∧
        (s1 ++ 0#8 :: t1)[j]'(by omega) ≠ 0#8) →
      (s1 ++ 0#8 :: t1)[idx]'h1 ≠ (s2 ++ 0#8 :: t2)[idx]'h2 →
      pureStrcmpVal s1 s2 =
        byteCmpSign32 ((s1 ++ 0#8 :: t1)[idx]'h1) ((s2 ++ 0#8 :: t2)[idx]'h2)
  | [], [], _, _, 0, _, _, _, _, _, hne => by simp at hne
  | [], b :: ys, _, _, 0, _, _, _, hno2, _, _ => by
    have hb : b ≠ 0#8 := fun h => hno2 (h ▸ List.Mem.head ys)
    have hbnz : b.toNat ≠ 0 := fun h => hb (BitVec.eq_of_toNat_eq (y := 0#8) h)
    have hlt : 0 < b.toNat := Nat.pos_of_ne_zero hbnz
    simp [pureStrcmpVal, byteCmpSign32, hlt]
  | a :: xs, [], _, _, 0, _, _, _, _, _, _ => by
    simp [pureStrcmpVal, byteCmpSign32]
  | a :: xs, b :: ys, _, _, 0, _, _, _, _, _, hne => by
    simp only [List.cons_append, List.getElem_cons_zero] at hne ⊢
    have hab : (a == b) = false := beq_eq_false_iff_ne.mpr hne
    simp [pureStrcmpVal, byteCmpSign32, hab]
  | [], _, _, _, _ + 1, _, _, _, _, hpre, _ => by
    have h0 := (hpre 0 (Nat.zero_lt_succ _)).2
    simp at h0
  | _, [], _, _, _ + 1, _, _, _, _, hpre, _ => by
    have h0 := hpre 0 (Nat.zero_lt_succ _)
    simp at h0
  | a :: xs, b :: ys, t1, t2, k + 1, h1, h2, hno1, hno2, hpre, hne => by
    have h0 := (hpre 0 (Nat.zero_lt_succ k)).1
    simp only [List.cons_append, List.getElem_cons_zero] at h0
    subst h0
    simp only [pureStrcmpVal, beq_self_eq_true, ↓reduceIte]
    exact pureStrcmpVal_of_prefix_diff xs ys t1 t2 k
      (by simp only [List.cons_append, List.length_cons] at h1; omega)
      (by simp only [List.cons_append, List.length_cons] at h2; omega)
      (fun hm => hno1 (List.Mem.tail _ hm)) (fun hm => hno2 (List.Mem.tail _ hm))
      (fun j hj => by
        have hp := hpre (j + 1) (Nat.succ_lt_succ hj)
        simpa [List.cons_append] using hp)
      (by simpa [List.cons_append] using hne)

theorem pureStrncmpVal_of_prefix_eq_nul :
    ∀ (n : Nat) (bs1 bs2 : List (BitVec 8)) (idx : Nat)
      (h1 : idx < bs1.length) (h2 : idx < bs2.length),
      (∀ j (_ : j < idx), bs1[j]'(by omega) = bs2[j]'(by omega) ∧ bs1[j]'(by omega) ≠ 0#8) →
      bs1[idx]'h1 = 0#8 → bs2[idx]'h2 = 0#8 →
      pureStrncmpVal n bs1 bs2 = 0#32
  | 0, _, _, _, _, _, _, _, _ => rfl
  | _ + 1, [], _, _, h1, _, _, _, _ => nomatch h1
  | _ + 1, _, [], _, _, h2, _, _, _ => nomatch h2
  | _ + 1, a :: _, b :: _, 0, _, _, _, ha, hb => by
    simp only [List.getElem_cons_zero] at ha hb
    subst ha; subst hb
    rfl
  | n + 1, a :: xs, b :: ys, k + 1, h1, h2, hpre, ha, hb => by
    have h0 := hpre 0 (Nat.zero_lt_succ k)
    simp only [List.getElem_cons_zero] at h0
    rcases h0 with ⟨hab, hanz⟩
    subst hab
    have ha0 : (a == 0#8) = false := beq_eq_false_iff_ne.mpr hanz
    simp only [pureStrncmpVal, beq_self_eq_true, ↓reduceIte, ha0, Bool.false_eq_true]
    exact pureStrncmpVal_of_prefix_eq_nul n xs ys k
      (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)
      (fun j hj => hpre (j + 1) (Nat.succ_lt_succ hj)) ha hb

theorem pureStrncmpVal_of_prefix_eq_bound :
    ∀ (n : Nat) (bs1 bs2 : List (BitVec 8)) (idx : Nat)
      (h1 : idx ≤ bs1.length) (h2 : idx ≤ bs2.length),
      n ≤ idx →
      (∀ j (_ : j < idx), bs1[j]'(by omega) = bs2[j]'(by omega)) →
      pureStrncmpVal n bs1 bs2 = 0#32
  | 0, _, _, _, _, _, _, _ => rfl
  | _ + 1, [], _, _, h1, _, hle, _ => by simp at h1; omega
  | _ + 1, _, [], _, _, h2, hle, _ => by simp at h2; omega
  | n + 1, a :: xs, b :: ys, idx, h1, h2, hle, hpre => by
    have hidx : 0 < idx := by omega
    have h0 := hpre 0 hidx
    simp only [List.getElem_cons_zero] at h0
    subst h0
    simp only [pureStrncmpVal, beq_self_eq_true, ↓reduceIte]
    split
    · rfl
    · exact pureStrncmpVal_of_prefix_eq_bound n xs ys (idx - 1)
        (by simp only [List.length_cons] at h1; omega)
        (by simp only [List.length_cons] at h2; omega)
        (by omega)
        (fun j hj => by
          have := hpre (j + 1) (by omega)
          simpa using this)

theorem pureStrncmpVal_of_prefix_diff :
    ∀ (n : Nat) (bs1 bs2 : List (BitVec 8)) (idx : Nat)
      (h1 : idx < bs1.length) (h2 : idx < bs2.length),
      idx < n →
      (∀ j (_ : j < idx), bs1[j]'(by omega) = bs2[j]'(by omega) ∧ bs1[j]'(by omega) ≠ 0#8) →
      bs1[idx]'h1 ≠ bs2[idx]'h2 →
      pureStrncmpVal n bs1 bs2 = byteCmpSign32 (bs1[idx]'h1) (bs2[idx]'h2)
  | 0, _, _, _, _, _, hlt, _, _ => by omega
  | _ + 1, [], _, _, h1, _, _, _, _ => nomatch h1
  | _ + 1, _, [], _, _, h2, _, _, _ => nomatch h2
  | _ + 1, a :: _, b :: _, 0, _, _, _, _, hne => by
    simp only [List.getElem_cons_zero] at hne ⊢
    have hab : (a == b) = false := beq_eq_false_iff_ne.mpr hne
    simp [pureStrncmpVal, byteCmpSign32, hab]
  | n + 1, a :: xs, b :: ys, k + 1, h1, h2, hlt, hpre, hne => by
    have h0 := hpre 0 (Nat.zero_lt_succ k)
    simp only [List.getElem_cons_zero] at h0
    rcases h0 with ⟨hab, hanz⟩
    subst hab
    have ha0 : (a == 0#8) = false := beq_eq_false_iff_ne.mpr hanz
    simp only [pureStrncmpVal, beq_self_eq_true, ↓reduceIte, ha0, Bool.false_eq_true]
    exact pureStrncmpVal_of_prefix_diff n xs ys k
      (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2) (Nat.lt_of_succ_lt_succ hlt)
      (fun j hj => hpre (j + 1) (Nat.succ_lt_succ hj)) hne

/-- If two NUL-terminated strings agree on their common prefix `min (s1.length + 1) (s2.length + 1)`,
    their NUL-free prefixes are identical. -/
theorem eq_of_nulTerm_prefix_agree {s1 s2 t1 t2 : List (BitVec 8)}
    (h1 : 0#8 ∉ s1) (h2 : 0#8 ∉ s2)
    (hagree : (s1 ++ 0#8 :: t1).take (min (s1 ++ 0#8 :: t1).length (s2 ++ 0#8 :: t2).length) =
              (s2 ++ 0#8 :: t2).take (min (s1 ++ 0#8 :: t1).length (s2 ++ 0#8 :: t2).length)) :
    s1 = s2 := by
  have hget : ∀ j (hj1 : j < (s1 ++ 0#8 :: t1).length) (hj2 : j < (s2 ++ 0#8 :: t2).length),
      (s1 ++ 0#8 :: t1)[j]'hj1 = (s2 ++ 0#8 :: t2)[j]'hj2 := by
    intro j hj1 hj2
    have hmin : j < min (s1 ++ 0#8 :: t1).length (s2 ++ 0#8 :: t2).length := Nat.lt_min.mpr ⟨hj1, hj2⟩
    have := congrArg (fun l => l[j]?) hagree
    rw [List.getElem?_take_of_lt hmin, List.getElem?_take_of_lt hmin,
        List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hj2] at this
    exact Option.some.inj this
  have hlen : s1.length = s2.length := Classical.byContradiction fun hne => by
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hEq := hget s1.length (by simp) (by simp; omega)
      rw [List.getElem_append_right (Nat.le_refl _)] at hEq
      simp only [Nat.sub_self, List.getElem_cons_zero] at hEq
      rw [List.getElem_append_left hlt] at hEq
      exact h2 (hEq ▸ List.getElem_mem hlt)
    · have hEq := hget s2.length (by simp; omega) (by simp)
      rw [List.getElem_append_left hgt, List.getElem_append_right (Nat.le_refl _)] at hEq
      simp only [Nat.sub_self, List.getElem_cons_zero] at hEq
      exact h1 (hEq.symm ▸ List.getElem_mem hgt)
  apply List.ext_getElem hlen
  intro i hi1 hi2
  have hEq := hget i (by simp; omega) (by simp; omega)
  rwa [List.getElem_append_left hi1, List.getElem_append_left hi2] at hEq

end

end VerifiedLibraries.Musl.Pure
