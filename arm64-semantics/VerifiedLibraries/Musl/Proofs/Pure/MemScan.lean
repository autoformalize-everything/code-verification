/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Pure

/-!
# Pure Byte-Comparison & Scan Models (`VerifiedLibraries.Musl.Proofs.Pure.MemScan`)

ISA-free pure specification models and lemmas for `bcmp`, `memcmp`, `strlen`, `strnlen`, and
`memchr`:
- `bytesLt`: unsigned lexicographic strict ordering on byte lists
- `pureMemcmpVal`: exact signed 32-bit difference at the first differing byte
- `memchrIdx` / `memchrPtr`: first matching byte index and pointer result

Imports **only** `ProofLib.Pure` (`pure-import-boundary`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Pure

open AtomSep.Pure

public section

/-- Lexicographic unsigned byte-list strict ordering. -/
@[expose] def bytesLt : List (BitVec 8) → List (BitVec 8) → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: xs, b :: ys => if a == b then bytesLt xs ys else a.toNat < b.toNat

/-- Exact 32-bit signed difference returned by `memcmp` at the first differing byte. -/
@[expose] def pureMemcmpVal : List (BitVec 8) → List (BitVec 8) → BitVec 32
  | [], _ => 0#32
  | _, [] => 0#32
  | a :: xs, b :: ys =>
    if a == b then pureMemcmpVal xs ys
    else BitVec.ofNat 32 a.toNat - BitVec.ofNat 32 b.toNat

/-- First index of byte `c` in `bs`, if present. -/
@[expose] def memchrIdx (c : BitVec 8) (bs : List (BitVec 8)) : Option Nat :=
  bs.findIdx? (· == c)

/-- Pointer returned by `memchr(ptr, c, bs.length)`: `ptr + idx` on first hit, `0` on miss. -/
@[expose] def memchrPtr (ptr : BitVec 64) (c : BitVec 8) (bs : List (BitVec 8)) : BitVec 64 :=
  (memchrIdx c bs).casesOn 0#64 (fun idx => ptr + BitVec.ofNat 64 idx)

theorem readSlice_one_eq_singleton {bs : List (BitVec 8)} {i : Nat} (hi : i < bs.length) :
    readSlice bs i 1 = [bs[i]'hi] := by
  unfold readSlice
  rw [List.drop_eq_getElem_cons hi]
  rfl

theorem extract_add_eq_readSlice (buf : List (BitVec 8)) (off len : Nat) :
    buf.extract off (off + len) = readSlice buf off len := by
  simp [List.extract_eq_take_drop, readSlice]

theorem zext32_eq_iff (a b : BitVec 8) :
    a.zeroExtend 32 = b.zeroExtend 32 ↔ a = b := by
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    have ht := congrArg BitVec.toNat h
    simp only [BitVec.toNat_setWidth] at ht
    have ha := a.isLt; have hb := b.isLt
    omega
  · rintro rfl; rfl

theorem zext64_eq_iff (a b : BitVec 8) :
    a.zeroExtend 64 = b.zeroExtend 64 ↔ a = b := by
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    have ht := congrArg BitVec.toNat h
    simp only [BitVec.toNat_setWidth] at ht
    have ha := a.isLt; have hb := b.isLt
    omega
  · rintro rfl; rfl

theorem ofNat64_add (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) :=
  (BitVec.ofNat_add a b).symm

theorem pureMemcmpVal_of_prefix_diff :
    ∀ (bs1 bs2 : List (BitVec 8)) (idx : Nat)
      (h1 : idx < bs1.length) (h2 : idx < bs2.length)
      (_hpre : bs1.take idx = bs2.take idx)
      (_hne : bs1[idx]'h1 ≠ bs2[idx]'h2),
      pureMemcmpVal bs1 bs2 =
        (bs1[idx]'h1).zeroExtend 32 - (bs2[idx]'h2).zeroExtend 32
  | [], _, _, h1, _, _, _ => nomatch h1
  | _, [], _, _, h2, _, _ => nomatch h2
  | a :: _, b :: _, 0, _, _, _, hne => by
    have hab : (a == b) = false := beq_eq_false_iff_ne.mpr hne
    simp only [pureMemcmpVal, hab, Bool.false_eq_true, ↓reduceIte, List.getElem_cons_zero]
    rw [BitVec.ofNat_toNat, BitVec.ofNat_toNat]
  | a :: xs, b :: ys, k + 1, h1, h2, hpre, hne => by
    simp only [List.take_succ_cons, List.cons.injEq] at hpre
    rcases hpre with ⟨rfl, hpre'⟩
    simp only [pureMemcmpVal, beq_self_eq_true, ↓reduceIte, List.getElem_cons_succ]
    exact pureMemcmpVal_of_prefix_diff xs ys k (Nat.lt_of_succ_lt_succ h1)
      (Nat.lt_of_succ_lt_succ h2) hpre' hne

theorem pureMemcmpVal_self : ∀ (bs : List (BitVec 8)), pureMemcmpVal bs bs = 0#32
  | [] => rfl
  | x :: xs => by simp [pureMemcmpVal, pureMemcmpVal_self xs]

theorem pureMemcmpVal_sign :
    ∀ {s1 s2 : List (BitVec 8)}, s1.length = s2.length →
      (pureMemcmpVal s1 s2 = 0#32 ↔ s1 = s2) ∧
      ((pureMemcmpVal s1 s2).toInt < 0 ↔ bytesLt s1 s2 = true) ∧
      (0 < (pureMemcmpVal s1 s2).toInt ↔ bytesLt s2 s1 = true)
  | [], [], _ => by simp [pureMemcmpVal, bytesLt]
  | a :: xs, b :: ys, hlen => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    unfold pureMemcmpVal bytesLt
    by_cases hab : (a == b) = true
    · have hEq : a = b := beq_iff_eq.mp hab
      subst hEq
      simp only [beq_self_eq_true, ↓reduceIte, List.cons.injEq, true_and]
      exact pureMemcmpVal_sign hlen
    · have hNe : a ≠ b := fun h => hab (beq_iff_eq.mpr h)
      have hba : (b == a) = false := beq_eq_false_iff_ne.mpr (Ne.symm hNe)
      have ha : a.toNat < 256 := a.isLt
      have hb : b.toNat < 256 := b.isLt
      have hNatNe : a.toNat ≠ b.toNat := fun h => hNe (BitVec.eq_of_toNat_eq h)
      simp only [hab, hba, Bool.false_eq_true, ↓reduceIte, List.cons.injEq, hNe, false_and,
        decide_eq_true_eq]
      rw [BitVec.toInt_eq_toNat_cond]
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      refine ⟨?_, ?_, ?_⟩
      · constructor
        · intro hsub
          have ht := congrArg BitVec.toNat hsub
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at ht
          omega
        · intro hf; cases hf
      · split <;> omega
      · split <;> omega

theorem pureMemcmpVal_eq_zero_iff {s1 s2 : List (BitVec 8)} (hlen : s1.length = s2.length) :
    pureMemcmpVal s1 s2 = 0#32 ↔ s1 = s2 :=
  (pureMemcmpVal_sign hlen).1

theorem memchrIdx_of_hit {c : BitVec 8} {bs : List (BitVec 8)}
    {idx : Nat} (hlt : idx < bs.length)
    (hmiss : ∀ j (_ : j < idx), bs[j]'(by omega) ≠ c)
    (hhit : bs[idx]'hlt = c) :
    memchrIdx c bs = some idx := by
  unfold memchrIdx
  rw [List.findIdx?_eq_some_iff_findIdx_eq]
  refine ⟨hlt, ?_⟩
  rw [List.findIdx_eq hlt]
  exact ⟨beq_iff_eq.mpr hhit, fun j hj => beq_eq_false_iff_ne.mpr (hmiss j hj)⟩

theorem memchrIdx_of_miss {c : BitVec 8} {bs : List (BitVec 8)}
    (hmiss : ∀ j (hj : j < bs.length), bs[j]'hj ≠ c) :
    memchrIdx c bs = none := by
  unfold memchrIdx
  rw [List.findIdx?_eq_none_iff]
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  exact beq_eq_false_iff_ne.mpr (hmiss j hj)

theorem memchrPtr_of_hit {ptr : BitVec 64} {c : BitVec 8} {bs : List (BitVec 8)}
    {idx : Nat} (hlt : idx < bs.length)
    (hmiss : ∀ j (_ : j < idx), bs[j]'(by omega) ≠ c)
    (hhit : bs[idx]'hlt = c) :
    memchrPtr ptr c bs = ptr + BitVec.ofNat 64 idx := by
  simp [memchrPtr, memchrIdx_of_hit hlt hmiss hhit]

theorem memchrPtr_of_miss {ptr : BitVec 64} {c : BitVec 8} {bs : List (BitVec 8)}
    (hmiss : ∀ j (hj : j < bs.length), bs[j]'hj ≠ c) :
    memchrPtr ptr c bs = 0#64 := by
  simp [memchrPtr, memchrIdx_of_miss hmiss]

theorem memchrPtr_eq_zero_iff {ptr : BitVec 64} {c : BitVec 8} {bs : List (BitVec 8)}
    (hptr_nz : ptr ≠ 0#64) (hbnd : ptr.toNat + bs.length ≤ 2 ^ 64) :
    (memchrPtr ptr c bs == 0#64) = decide (c ∉ bs) := by
  have _ : 0 < ptr.toNat :=
    Nat.pos_of_ne_zero (fun h => hptr_nz (BitVec.eq_of_toNat_eq (y := 0#64) h))
  unfold memchrPtr memchrIdx
  cases hfi : bs.findIdx? (· == c) with
  | none =>
    have hnot : c ∉ bs := by
      intro hmem
      have hf := List.findIdx?_eq_none_iff.mp hfi c hmem
      simp at hf
    simp [hnot]
  | some idx =>
    obtain ⟨hlt, hpred⟩ := List.findIdx?_eq_some_iff_findIdx_eq.mp hfi
    have hhit : bs[idx]'hlt = c := by
      have := (List.findIdx_eq hlt).mp hpred
      exact beq_iff_eq.mp this.1
    have hmem : c ∈ bs := hhit ▸ List.getElem_mem hlt
    have hnz : ptr + BitVec.ofNat 64 idx ≠ 0#64 := by
      intro hz
      have ht := congrArg BitVec.toNat hz
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : ptr.toNat + idx < 2 ^ 64)] at ht
      change _ = 0 at ht; omega
    simp [hmem, beq_eq_false_iff_ne.mpr hnz]

end

end VerifiedLibraries.Musl.Pure
