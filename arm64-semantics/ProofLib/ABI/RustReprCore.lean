/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Pure.Bytes
public import ProofLib.IPM.Core
public import ProofLib.ABI.V2.CAbiArch
import ProofLib.Pure.Bytes
import ProofLib.Logic.SepPropCore

/-!
# Architecture-Neutral Rust ABI Layouts, Niche Representations, & Drop Contracts (`ProofLib.ABI.RustReprCore`)

- **Layer / Role**: Untrusted verification infrastructure (`Role::Proof`, zero ISA-specific imports).
- **Purpose**: Extracts all ISA-neutral Rust ABI representations, niche discrimination lemmas,
  `sret` slot ownership, and `CAbiArch` `drop_in_place` contracts over any `[IpmLogic Prop_]`
  carrier:
  0. **Canonical User-Pointer & Signed Niche Arithmetic**: `va_lt_two_pow_63`, `ptr_sgt_zero`,
     `ptr_sle_zero_eq_false`, `cap_word_ne_usize_max`, `cap_word_add_one_ne_zero`, `negNicheTag`,
     and bounded-index splitting helpers (`bv64_lt_succ_iff`, `canon_atomAddr_add_*`).
  1. **Slices (`&[u8]` / `&mut [u8]`)**: `rustFatPtrBytes`, `RustSliceOwnG`, and `RustSliceAtG`
     with persistence, empty/dangling (`1#64`), split, join, and subslice lemmas.
  2. **Owned `Vec<u8>` & `String` (`24`-byte `[cap, ptr, len]`)**: `rustVecBytes`, `RustVecBufOwnG`,
     `RustVecOwnG`, `RustVecAtPtrG`, `RustVecAtG`, `RustVecAnyCapAtG`, `IsValidUtf8Bytes`,
     `stringUtf8Bytes`, `RustRefinedVecBufOwnG`, `RustRefinedVecAtG`, `RustStringBufOwnG`,
     `RustStringOwnG`, and `RustStringAtG`.
  3. **Niche `Option<T>`**: `NicheNoneSlotAtG`, `NicheOptionOwnG`, `NicheOptionTagAtG`,
     `NicheOptionPtrAtG`, `NicheOptionVecPtrAtG`, and `NicheOptionVecCapMaxAtG` with unified
     niche-word extraction and branch discrimination lemmas.
  4. **Cascading Signed-Tag `Result<T, E>`**: `NicheTagEntryG`, `uninitAroundTagG`, `nicheErrUnitG`,
     `NicheResultAtG`, `NicheResultRestG`, `RegPairSlot`, and `NicheResultRegG` with
     `extract_tag_u64G`, `is_ok_of_tag_not_in_errsG`, and `is_err_of_tag_eqG`.
  5. **`SretSlotOwnG` (`SretOwnG`) & `CAbiArch` `drop_in_place` Contracts**: `dropInPlaceCallSpecG`,
     `drop_noop_callSpecG`, and `drop_option_vec_callSpecG`.
-/

set_option autoImplicit false

public section

namespace AtomSep.ABI.Rust

open AtomSep AtomSep.IPM AtomSep.ABI.V2

private theorem sepExistsT_elim_leftG {Prop_ : Type} [L : IpmLogic Prop_]
    {α : Type} {Φ : α → Prop_} {Q R : Prop_}
    (h : ∀ x, L.Entails (L.sepConj (Φ x) Q) R) :
    L.Entails (L.sepConj (L.sepExistsT Φ) Q) R := by
  rw [L.sepExistsT_sepConj_left]
  exact L.sepExistsT_elim h

/-! ## 0. Canonical User-Pointer & Signed Niche Arithmetic Lemmas -/

/-- Any canonical user virtual address (`≤ vaLimit` with `vaLimit < 2 ^ 63`) strictly precedes `2 ^ 63`. -/
theorem va_lt_two_pow_63 {vaLimit : Nat} {ptr : BitVec 64} {n : Nat}
    (hlim : vaLimit < 2 ^ 63) (hva : ptr.toNat + n ≤ vaLimit) :
    ptr.toNat < 2 ^ 63 := by
  omega

/-- Any buffer length or capacity fitting within `vaLimit < 2 ^ 63` strictly precedes `2 ^ 63`. -/
theorem len_of_va_lt_two_pow_63 {vaLimit : Nat} {ptr : BitVec 64} {n : Nat}
    (hlim : vaLimit < 2 ^ 63) (hva : ptr.toNat + n ≤ vaLimit) :
    n < 2 ^ 63 := by
  omega

theorem ptr_ne_zero_of_pos {ptr : BitVec 64} (hpos : 0 < ptr.toNat) : ptr ≠ 0#64 := by
  intro h0
  rw [h0] at hpos
  exact Nat.lt_irrefl 0 hpos

theorem ptr_pos_of_ne_zero {ptr : BitVec 64} (hne : ptr ≠ 0#64) : 0 < ptr.toNat := by
  by_cases h0 : ptr.toNat = 0
  · exfalso
    apply hne
    exact BitVec.eq_of_toNat_eq h0
  · omega

theorem ptr_msb_eq_false {ptr : BitVec 64} (hlt : ptr.toNat < 2 ^ 63) : ptr.msb = false := by
  rw [BitVec.msb_eq_decide]
  have hpow : (2 ^ (64 - 1) : Nat) = 2 ^ 63 := rfl
  rw [hpow, decide_eq_false_iff_not]
  omega

theorem ptr_getLsbD_63_eq_false {ptr : BitVec 64} (hlt : ptr.toNat < 2 ^ 63) :
    ptr.getLsbD 63 = false := by
  have h := ptr_msb_eq_false hlt
  rwa [BitVec.msb_eq_getLsbD_last] at h

theorem ptr_toInt_eq_toNat {ptr : BitVec 64} (hlt : ptr.toNat < 2 ^ 63) :
    ptr.toInt = (ptr.toNat : Int) :=
  BitVec.toInt_eq_toNat_of_msb (ptr_msb_eq_false hlt)

/-- **Critical signed niche invariant**: any non-null pointer with `ptr.toNat < 2 ^ 63` (including
    all canonical user pointers and dangling alignments such as `1#64`) is strictly positive as a
    signed 64-bit integer (`(0#64).slt ptr = true`), so signed `<= 0` niche checks never
    misclassify a live pointer as `None`. -/
theorem ptr_sgt_zero {ptr : BitVec 64} (hpos : 0 < ptr.toNat) (hlt : ptr.toNat < 2 ^ 63) :
    (0#64).slt ptr = true := by
  rw [BitVec.slt_eq_decide, decide_eq_true_iff, ptr_toInt_eq_toNat hlt]
  have hz : (0#64).toInt = 0 := rfl
  rw [hz]
  omega

theorem ptr_sle_zero_eq_false {ptr : BitVec 64} (hpos : 0 < ptr.toNat) (hlt : ptr.toNat < 2 ^ 63) :
    ptr.sle 0#64 = false := by
  rw [BitVec.sle_eq_decide, decide_eq_false_iff_not, ptr_toInt_eq_toNat hlt]
  have hz : (0#64).toInt = 0 := rfl
  rw [hz]
  omega

theorem ptr_slt_zero_eq_false {ptr : BitVec 64} (hlt : ptr.toNat < 2 ^ 63) :
    ptr.slt 0#64 = false := by
  rw [BitVec.slt_zero_eq_msb]
  exact ptr_msb_eq_false hlt

theorem ptr_slt_one_eq_false {ptr : BitVec 64} (hpos : 0 < ptr.toNat) (hlt : ptr.toNat < 2 ^ 63) :
    ptr.slt 1#64 = false := by
  rw [BitVec.slt_eq_decide, decide_eq_false_iff_not, ptr_toInt_eq_toNat hlt]
  have h1 : (1#64).toInt = 1 := rfl
  rw [h1]
  omega

theorem ptr_sge_one {ptr : BitVec 64} (hpos : 0 < ptr.toNat) (hlt : ptr.toNat < 2 ^ 63) :
    (1#64).sle ptr = true := by
  rw [BitVec.sle_eq_decide, decide_eq_true_iff, ptr_toInt_eq_toNat hlt]
  have h1 : (1#64).toInt = 1 := rfl
  rw [h1]
  omega

/-- Any `Vec` / `String` capacity `< 2 ^ 63` (`isize::MAX + 1`) avoids `usize::MAX`
    (`0xffff_ffff_ffff_ffff#64`), enabling the `cap == usize::MAX` niche. -/
theorem cap_word_ne_usize_max {cap : Nat} (hcap : cap < 2 ^ 63) :
    BitVec.ofNat 64 cap ≠ 0xffff_ffff_ffff_ffff#64 := by
  intro heq
  have hto := congrArg BitVec.toNat heq
  have h64 : (2 ^ 63 : Nat) < 2 ^ 64 := by decide
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hto
  have hmax : (0xffff_ffff_ffff_ffff#64).toNat = 2 ^ 64 - 1 := by decide
  rw [hmax] at hto
  omega

/-- Discharges `(capWord + 1#64) == 0#64` as `false` when `cap < 2 ^ 63`. -/
theorem cap_word_add_one_ne_zero {cap : Nat} (hcap : cap < 2 ^ 63) :
    ((BitVec.ofNat 64 cap + 1#64) == 0#64) = false := by
  rw [beq_eq_false_iff_ne]
  intro heq
  have hmax : BitVec.ofNat 64 cap = 0xffff_ffff_ffff_ffff#64 := by
    calc
      BitVec.ofNat 64 cap = (BitVec.ofNat 64 cap + 1#64) - 1#64 :=
        (BitVec.add_sub_cancel _ 1#64).symm
      _ = 0#64 - 1#64 := by rw [heq]
      _ = 0xffff_ffff_ffff_ffff#64 := rfl
  exact cap_word_ne_usize_max hcap hmax

theorem cap_word_beq_zero_iff {cap : Nat} (hcap : cap < 2 ^ 63) :
    (BitVec.ofNat 64 cap == 0#64) = decide (cap = 0) := by
  have h64 : (2 ^ 63 : Nat) < 2 ^ 64 := by decide
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h
    have hto := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hto
    exact hto
  · intro h
    subst h
    rfl

/-- Split a bounded 64-bit jump-table index `x.toNat < n + 1` into `< n` vs `= n`. -/
theorem bv64_lt_succ_iff {x : BitVec 64} {n : Nat} (hn : n < 2 ^ 64) :
    x.toNat < n + 1 ↔ x.toNat < n ∨ x = BitVec.ofNat 64 n := by
  constructor
  · intro hlt
    by_cases h : x.toNat < n
    · exact Or.inl h
    · right
      have heq : x.toNat = n := by omega
      apply BitVec.eq_of_toNat_eq
      rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  · rintro (h | rfl)
    · omega
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
      omega

theorem bv64_lt_zero_false {x : BitVec 64} (h : x.toNat < 0) : False :=
  Nat.not_lt_zero x.toNat h

theorem canon_atomAddr_add_add (base c1 c2 : BitVec 64) (off : Nat)
    (h : ((c1 + c2) == BitVec.ofNat 64 off) = true) :
    (base + c1) + c2 = base + BitVec.ofNat 64 off := by
  have hc : c1 + c2 = BitVec.ofNat 64 off := eq_of_beq h
  rw [BitVec.add_assoc, hc]

theorem canon_atomAddr_add_sub (base c1 c2 : BitVec 64) (off : Nat)
    (h : ((c1 - c2) == BitVec.ofNat 64 off) = true) :
    (base + c1) - c2 = base + BitVec.ofNat 64 off := by
  have hc : c1 - c2 = BitVec.ofNat 64 off := eq_of_beq h
  have hsub : (base + c1) - c2 = base + (c1 - c2) := by
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rw [hsub, hc]

/-! ## 1. `RustSliceOwnG` & `RustSliceAtG` (`&[u8]` / `&mut [u8]`) -/

/-- 16-byte little-endian layout `[ptr : u64, len : u64]` of a Rust slice fat pointer in memory. -/
@[expose] def rustFatPtrBytes (ptr len : BitVec 64) : List (BitVec 8) :=
  AsmCore.leBytes64 ptr ++ AsmCore.leBytes64 len

@[simp]
theorem rustFatPtrBytes_length (ptr len : BitVec 64) :
    (rustFatPtrBytes ptr len).length = 16 := rfl

/-- Architecture-neutral in-register Rust byte-slice ownership (`&[u8]` for `dq = .discarded` /
    `.own q`, `&mut [u8]` for `dq = .full`) over fat-pointer pair `(ptr, len)` in any `[IpmLogic Prop_]`. -/
@[expose, reducible] def RustSliceOwnG {Prop_ : Type} [L : IpmLogic Prop_]
    (dq : Dfrac) (ptr len : BitVec 64) (bs : List (BitVec 8)) : Prop_ :=
  L.sepConj
    (L.pure (ptr ≠ 0#64 ∧ ptr.toNat + bs.length ≤ L.vaLimit ∧ bs.length = len.toNat))
    (L.ptsTo ptr dq bs)

/-- Architecture-neutral in-memory 16-byte `[ptr, len]` Rust byte-slice fat-pointer slot at `slotAddr`. -/
@[expose, reducible] def RustSliceAtG {Prop_ : Type} [L : IpmLogic Prop_]
    (dq : Dfrac) (slotAddr : BitVec 64) (bs : List (BitVec 8))
    (slotDq : Dfrac := .full) : Prop_ :=
  L.sepExistsT fun ptr =>
    L.sepConj
      (L.ptsTo slotAddr slotDq (rustFatPtrBytes ptr (BitVec.ofNat 64 bs.length)))
      (RustSliceOwnG dq ptr (BitVec.ofNat 64 bs.length) bs)

theorem rustSliceOwnG_discarded_pers {Prop_ : Type} [L : IpmLogic Prop_]
    (ptr len : BitVec 64) (bs : List (BitVec 8)) :
    L.Persistent (RustSliceOwnG (Prop_ := Prop_) .discarded ptr len bs) :=
  L.persistent_of_pers_eq _ (by
    unfold RustSliceOwnG
    rw [L.pers_sepConj, L.pers_pure, L.pers_eq_self _ (L.ptsTo_discarded_pers ptr bs)])

instance instIsPersistentRustSliceOwnGDiscarded {Prop_ : Type} [L : IpmLogic Prop_]
    (ptr len : BitVec 64) (bs : List (BitVec 8)) :
    IsPersistent (L := L) (RustSliceOwnG (Prop_ := Prop_) .discarded ptr len bs) :=
  ⟨rustSliceOwnG_discarded_pers ptr len bs⟩

theorem rustSliceAtG_discarded_pers {Prop_ : Type} [L : IpmLogic Prop_]
    (slotAddr : BitVec 64) (bs : List (BitVec 8)) :
    L.Persistent (RustSliceAtG (Prop_ := Prop_) .discarded slotAddr bs .discarded) := by
  refine L.persistent_of_pers_eq _ ?_
  refine L.entails_antisymm (L.pers_elim _) ?_
  unfold RustSliceAtG
  refine L.sepExistsT_elim fun ptr => ?_
  have hpers : L.Persistent (L.sepConj
      (L.ptsTo slotAddr .discarded (rustFatPtrBytes ptr (BitVec.ofNat 64 bs.length)))
      (RustSliceOwnG (Prop_ := Prop_) .discarded ptr (BitVec.ofNat 64 bs.length) bs)) :=
    L.persistent_of_pers_eq _ (by
      rw [L.pers_sepConj, L.pers_eq_self _ (L.ptsTo_discarded_pers _ _),
          L.pers_eq_self _ (rustSliceOwnG_discarded_pers _ _ _)])
  rw [← L.pers_eq_self _ hpers]
  exact L.pers_mono (L.sepExistsT_intro
    (fun p => L.sepConj
      (L.ptsTo slotAddr .discarded (rustFatPtrBytes p (BitVec.ofNat 64 bs.length)))
      (RustSliceOwnG (Prop_ := Prop_) .discarded p (BitVec.ofNat 64 bs.length) bs)) ptr)

instance instIsPersistentRustSliceAtGDiscarded {Prop_ : Type} [L : IpmLogic Prop_]
    (slotAddr : BitVec 64) (bs : List (BitVec 8)) :
    IsPersistent (L := L) (RustSliceAtG (Prop_ := Prop_) .discarded slotAddr bs .discarded) :=
  ⟨rustSliceAtG_discarded_pers slotAddr bs⟩

theorem RustSliceOwnG.pure_facts {Prop_ : Type} [L : IpmLogic Prop_]
    {dq : Dfrac} {ptr len : BitVec 64} {bs : List (BitVec 8)}
    (hlim63 : L.vaLimit < 2 ^ 63) :
    L.Entails (RustSliceOwnG dq ptr len bs)
      (L.pure (ptr ≠ 0#64 ∧ 0 < ptr.toNat ∧ ptr.toNat + bs.length ≤ L.vaLimit ∧
        ptr.toNat < 2 ^ 63 ∧ bs.length = len.toNat ∧
        (0#64).slt ptr = true ∧ ptr.sle 0#64 = false)) := by
  unfold RustSliceOwnG
  apply L.pure_sepConj_elim_left
  rintro ⟨hne, hva, hlen⟩
  have hpos := ptr_pos_of_ne_zero hne
  have hlt := va_lt_two_pow_63 hlim63 hva
  exact L.pure_intro ⟨hne, hpos, hva, hlt, hlen, ptr_sgt_zero hpos hlt, ptr_sle_zero_eq_false hpos hlt⟩

/-- Empty slice at any canonical non-null pointer (`e.g. ptr = 1#64` for `&[][..]`). -/
theorem RustSliceOwnG.empty_intro {Prop_ : Type} [L : IpmLogic Prop_]
    {ptr : BitVec 64} (dq : Dfrac)
    (hne : ptr ≠ 0#64) (hva : ptr.toNat ≤ L.vaLimit) :
    L.Entails L.emp (RustSliceOwnG dq ptr 0#64 []) := by
  unfold RustSliceOwnG
  rw [L.ptsTo_nil]
  exact L.pure_sepConj_intro_left ⟨hne, by simpa using hva, rfl⟩ (L.entails_refl _)

theorem RustSliceOwnG.dangling_one_eq {Prop_ : Type} [L : IpmLogic Prop_]
    (dq : Dfrac) (hva1 : 1 ≤ L.vaLimit) :
    RustSliceOwnG (Prop_ := Prop_) dq 1#64 0#64 [] = L.emp := by
  unfold RustSliceOwnG
  have htrue : (1#64 ≠ 0#64 ∧ (1#64).toNat + ([] : List (BitVec 8)).length ≤ L.vaLimit ∧
      ([] : List (BitVec 8)).length = (0#64).toNat) := by
    refine ⟨by decide, ?_, rfl⟩
    simpa using hva1
  rw [L.ptsTo_nil, eq_true htrue, L.pure_true, L.emp_sepConj]

/-- Split `RustSliceOwnG` at byte index `k ≤ bs.length` (`split_at` / subslice prefix + suffix). -/
theorem RustSliceOwnG.split {Prop_ : Type} [L : IpmLogic Prop_]
    {dq : Dfrac} {ptr len : BitVec 64} {bs : List (BitVec 8)}
    (k : Nat) (hk : k ≤ bs.length) :
    L.Entails (RustSliceOwnG dq ptr len bs)
      (L.sepConj
        (RustSliceOwnG dq ptr (BitVec.ofNat 64 k) (bs.take k))
        (RustSliceOwnG dq (ptr + BitVec.ofNat 64 k) (BitVec.ofNat 64 (bs.length - k)) (bs.drop k))) := by
  unfold RustSliceOwnG
  apply L.pure_sepConj_elim_left
  rintro ⟨hne, hva, _hlen⟩
  have hpos := ptr_pos_of_ne_zero hne
  have hlim64 : L.vaLimit < 2 ^ 64 := L.vaLimit_lt
  have hlen_take : (bs.take k).length = k := List.length_take_of_le hk
  have hlen_drop : (bs.drop k).length = bs.length - k := List.length_drop
  have hsum64 : (bs.take k).length + (bs.drop k).length ≤ 2 ^ 64 := by omega
  have hbs_eq : bs = bs.take k ++ bs.drop k := (List.take_append_drop k bs).symm
  have hsplit : L.ptsTo ptr dq bs =
      L.sepConj (L.ptsTo ptr dq (bs.take k))
        (L.ptsTo (ptr + BitVec.ofNat 64 k) dq (bs.drop k)) := by
    conv => lhs; rw [hbs_eq, L.ptsTo_append hsum64, hlen_take]
  rw [hsplit]
  have hptr2_toNat : (ptr + BitVec.ofNat 64 k).toNat = ptr.toNat + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
  have hne2 : ptr + BitVec.ofNat 64 k ≠ 0#64 :=
    ptr_ne_zero_of_pos (by omega)
  have hp1 : ptr ≠ 0#64 ∧ ptr.toNat + (bs.take k).length ≤ L.vaLimit ∧
      (bs.take k).length = (BitVec.ofNat 64 k).toNat := by
    rw [hlen_take, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact ⟨hne, by omega, rfl⟩
  have hp2 : ptr + BitVec.ofNat 64 k ≠ 0#64 ∧
      (ptr + BitVec.ofNat 64 k).toNat + (bs.drop k).length ≤ L.vaLimit ∧
      (bs.drop k).length = (BitVec.ofNat 64 (bs.length - k)).toNat := by
    rw [hptr2_toNat, hlen_drop, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact ⟨hne2, by omega, rfl⟩
  exact L.sepConj_mono
    (L.pure_sepConj_intro_left hp1 (L.entails_refl _))
    (L.pure_sepConj_intro_left hp2 (L.entails_refl _))

/-- Join two adjacent `RustSliceOwnG` halves back into a single contiguous slice. -/
theorem RustSliceOwnG.join {Prop_ : Type} [L : IpmLogic Prop_]
    {dq : Dfrac} {ptr len1 len2 : BitVec 64} {bs1 bs2 : List (BitVec 8)} :
    L.Entails (L.sepConj (RustSliceOwnG dq ptr len1 bs1) (RustSliceOwnG dq (ptr + len1) len2 bs2))
      (RustSliceOwnG dq ptr (len1 + len2) (bs1 ++ bs2)) := by
  unfold RustSliceOwnG
  rw [L.sepConj_assoc]
  apply L.pure_sepConj_elim_left
  rintro ⟨hne1, hva1, hlen1⟩
  rw [IpmLogic.sepConj_left_comm]
  apply L.pure_sepConj_elim_left
  rintro ⟨_hne2, hva2, hlen2⟩
  have hlim64 : L.vaLimit < 2 ^ 64 := L.vaLimit_lt
  have hlen1_eq : BitVec.ofNat 64 bs1.length = len1 := by
    rw [hlen1, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hptr2_toNat : (ptr + len1).toNat = ptr.toNat + len1.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hsum_va : ptr.toNat + (bs1 ++ bs2).length ≤ L.vaLimit := by
    rw [List.length_append]
    omega
  have hlen_sum : (bs1 ++ bs2).length = (len1 + len2).toNat := by
    rw [List.length_append, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
    omega
  have hpts : L.sepConj (L.ptsTo ptr dq bs1) (L.ptsTo (ptr + len1) dq bs2) =
      L.ptsTo ptr dq (bs1 ++ bs2) := by
    rw [← hlen1_eq, ← L.ptsTo_append (by rw [List.length_append] at hsum_va; omega)]
  rw [hpts]
  exact L.pure_sepConj_intro_left ⟨hne1, hsum_va, hlen_sum⟩ (L.entails_refl _)

/-- Extract an arbitrary read-only subslice `&bs[off .. off + subLen]` from a `.discarded`
    `RustSliceOwnG`. -/
theorem RustSliceOwnG.subslice_discarded {Prop_ : Type} [L : IpmLogic Prop_]
    {ptr len : BitVec 64} {bs : List (BitVec 8)}
    (off subLen : Nat) (hsub : off + subLen ≤ bs.length) :
    L.Entails (RustSliceOwnG .discarded ptr len bs)
      (RustSliceOwnG .discarded (ptr + BitVec.ofNat 64 off) (BitVec.ofNat 64 subLen)
        ((bs.drop off).take subLen)) := by
  refine L.entails_trans (RustSliceOwnG.split off (by omega)) ?_
  refine L.entails_trans (IpmLogic.sepConj_elim_right _ _) ?_
  refine L.entails_trans (RustSliceOwnG.split subLen (by rw [List.length_drop]; omega)) ?_
  exact L.sepConj_elim_left _ _

theorem RustSliceAtG.intro {Prop_ : Type} [L : IpmLogic Prop_]
    {dq slotDq : Dfrac} {slotAddr ptr : BitVec 64} {bs : List (BitVec 8)} :
    L.Entails
      (L.sepConj (L.ptsTo slotAddr slotDq (rustFatPtrBytes ptr (BitVec.ofNat 64 bs.length)))
        (RustSliceOwnG dq ptr (BitVec.ofNat 64 bs.length) bs))
      (RustSliceAtG dq slotAddr bs slotDq) :=
  L.sepExistsT_intro
    (fun p => L.sepConj (L.ptsTo slotAddr slotDq (rustFatPtrBytes p (BitVec.ofNat 64 bs.length)))
      (RustSliceOwnG dq p (BitVec.ofNat 64 bs.length) bs))
    ptr

theorem RustSliceAtG.elim {Prop_ : Type} [L : IpmLogic Prop_]
    {dq slotDq : Dfrac} {slotAddr : BitVec 64} {bs : List (BitVec 8)} {Q : Prop_}
    (h : ∀ ptr,
      L.Entails
        (L.sepConj (L.ptsTo slotAddr slotDq (rustFatPtrBytes ptr (BitVec.ofNat 64 bs.length)))
          (RustSliceOwnG dq ptr (BitVec.ofNat 64 bs.length) bs))
        Q) :
    L.Entails (RustSliceAtG dq slotAddr bs slotDq) Q :=
  L.sepExistsT_elim h

/-! ## 2. `RustVecOwnG` & `RustStringOwnG` (`24`-Byte `[cap, ptr, len]` Layout) -/

/-- 24-byte Rust `Vec<u8>` / `String` struct byte representation `[cap : u64, ptr : u64, len : u64]`. -/
@[expose] def rustVecBytes (cap : Nat) (ptr : BitVec 64) (len : Nat) : List (BitVec 8) :=
  AsmCore.leBytes64 (BitVec.ofNat 64 cap) ++ AsmCore.leBytes64 ptr ++
    AsmCore.leBytes64 (BitVec.ofNat 64 len)

@[simp]
theorem rustVecBytes_length (cap : Nat) (ptr : BitVec 64) (len : Nat) :
    (rustVecBytes cap ptr len).length = 24 := rfl

/-- Architecture-neutral heap-buffer ownership for a Rust `Vec<u8>` with capacity `cap`,
    pointer `ptr`, and logical bytes `bs`, parameterized over allocator deallocation token
    `block : BitVec 64 → Nat → Prop_`. -/
@[expose, reducible] def RustVecBufOwnG {Prop_ : Type} [L : IpmLogic Prop_]
    (block : BitVec 64 → Nat → Prop_) (cap : Nat) (ptr : BitVec 64)
    (bs : List (BitVec 8)) : Prop_ :=
  if cap = 0 then
    L.pure (bs = [] ∧ ptr ≠ 0#64 ∧ ptr.toNat < 2 ^ 63)
  else
    L.sepConj
      (L.pure (bs.length ≤ cap ∧ 0 < ptr.toNat ∧ ptr.toNat + cap ≤ L.vaLimit ∧
        ptr.toNat < 2 ^ 63 ∧ cap < 2 ^ 63))
      (L.sepConj (L.ptsTo ptr .full bs)
        (L.sepConj (L.ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length))
          (block ptr cap)))

/-- Architecture-neutral register-level `Vec<u8>` ownership `(capWord, ptr, lenWord)`. -/
@[expose, reducible] def RustVecOwnG {Prop_ : Type} [L : IpmLogic Prop_]
    (block : BitVec 64 → Nat → Prop_)
    (capWord ptr lenWord : BitVec 64) (bs : List (BitVec 8)) (cap : Nat) : Prop_ :=
  L.sepConj (L.pure (capWord = BitVec.ofNat 64 cap ∧ lenWord = BitVec.ofNat 64 bs.length))
    (RustVecBufOwnG block cap ptr bs)

/-- Architecture-neutral in-memory `24`-byte `[cap, ptr, len]` `Vec<u8>` at `slotAddr` with exposed `ptr`. -/
@[expose, reducible] def RustVecAtPtrG {Prop_ : Type} [L : IpmLogic Prop_]
    (block : BitVec 64 → Nat → Prop_) (slotAddr : BitVec 64)
    (cap : Nat) (ptr : BitVec 64) (bs : List (BitVec 8)) : Prop_ :=
  L.sepConj (L.ptsTo slotAddr .full (rustVecBytes cap ptr bs.length))
    (RustVecBufOwnG block cap ptr bs)

/-- Architecture-neutral in-memory `24`-byte `[cap, ptr, len]` `Vec<u8>` at `slotAddr`. -/
@[expose, reducible] def RustVecAtG {Prop_ : Type} [L : IpmLogic Prop_]
    (block : BitVec 64 → Nat → Prop_) (slotAddr : BitVec 64)
    (bs : List (BitVec 8)) (cap : Nat) : Prop_ :=
  L.sepExistsT fun ptr => RustVecAtPtrG block slotAddr cap ptr bs

/-- Architecture-neutral existential-capacity `Vec<u8>` at `slotAddr`. -/
@[expose, reducible] def RustVecAnyCapAtG {Prop_ : Type} [L : IpmLogic Prop_]
    (block : BitVec 64 → Nat → Prop_) (slotAddr : BitVec 64)
    (bs : List (BitVec 8)) : Prop_ :=
  L.sepExistsT fun cap => RustVecAtG block slotAddr bs cap

@[simp]
theorem RustVecBufOwnG.zero_eq {Prop_ : Type} [L : IpmLogic Prop_]
    (block : BitVec 64 → Nat → Prop_) (ptr : BitVec 64) (bs : List (BitVec 8)) :
    RustVecBufOwnG block 0 ptr bs = L.pure (bs = [] ∧ ptr ≠ 0#64 ∧ ptr.toNat < 2 ^ 63) := rfl

theorem RustVecBufOwnG.pos_eq {Prop_ : Type} [L : IpmLogic Prop_]
    {block : BitVec 64 → Nat → Prop_} {cap : Nat} (hpos : 0 < cap)
    (ptr : BitVec 64) (bs : List (BitVec 8)) :
    RustVecBufOwnG block cap ptr bs =
      L.sepConj
        (L.pure (bs.length ≤ cap ∧ 0 < ptr.toNat ∧ ptr.toNat + cap ≤ L.vaLimit ∧
          ptr.toNat < 2 ^ 63 ∧ cap < 2 ^ 63))
        (L.sepConj (L.ptsTo ptr .full bs)
          (L.sepConj (L.ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length))
            (block ptr cap))) := by
  unfold RustVecBufOwnG
  have hne : cap ≠ 0 := by omega
  simp [hne]

/-- `Vec::new()` empty dangling buffer (`cap = 0`, `ptr = 1#64`, `bs = []`). -/
theorem RustVecBufOwnG.new_dangling {Prop_ : Type} [L : IpmLogic Prop_]
    (block : BitVec 64 → Nat → Prop_) :
    L.Entails L.emp (RustVecBufOwnG block 0 1#64 []) := by
  rw [RustVecBufOwnG.zero_eq]
  exact L.pure_intro ⟨rfl, by decide, by decide⟩

/-- Construct `RustVecBufOwnG` for a freshly allocated buffer (`0 < cap`, `bs = []`) from
    `ptsToUninit ptr cap ∗ block ptr cap`. -/
theorem RustVecBufOwnG.of_alloc {Prop_ : Type} [L : IpmLogic Prop_]
    (block : BitVec 64 → Nat → Prop_) {cap : Nat} {ptr : BitVec 64}
    (hlim63 : L.vaLimit < 2 ^ 63)
    (hcap : 0 < cap) (hne : ptr ≠ 0#64) (hva : ptr.toNat + cap ≤ L.vaLimit) :
    L.Entails (L.sepConj (L.ptsToUninit ptr cap) (block ptr cap))
      (RustVecBufOwnG block cap ptr []) := by
  rw [RustVecBufOwnG.pos_eq hcap]
  simp only [List.length_nil, BitVec.add_zero, Nat.sub_zero, L.ptsTo_nil, L.emp_sepConj]
  exact L.pure_sepConj_intro_left
    ⟨by omega, ptr_pos_of_ne_zero hne, hva,
      va_lt_two_pow_63 hlim63 hva, len_of_va_lt_two_pow_63 hlim63 hva⟩
    (L.entails_refl _)

/-- Extract all signed pointer and capacity niche invariants directly from `RustVecBufOwnG`,
    regardless of whether `cap = 0` or `0 < cap`. -/
theorem RustVecBufOwnG.pure_facts {Prop_ : Type} [L : IpmLogic Prop_]
    {block : BitVec 64 → Nat → Prop_} {cap : Nat} {ptr : BitVec 64} {bs : List (BitVec 8)} :
    L.Entails (RustVecBufOwnG block cap ptr bs)
      (L.pure (bs.length ≤ cap ∧ ptr ≠ 0#64 ∧ 0 < ptr.toNat ∧ ptr.toNat < 2 ^ 63 ∧
        cap < 2 ^ 63 ∧ (0#64).slt ptr = true ∧ ptr.sle 0#64 = false ∧
        ptr.slt 1#64 = false ∧ BitVec.ofNat 64 cap ≠ 0xffff_ffff_ffff_ffff#64)) := by
  by_cases h0 : cap = 0
  · subst h0
    rw [RustVecBufOwnG.zero_eq]
    apply L.pure_elim
    rintro ⟨rfl, hne, hlt⟩
    have hpos := ptr_pos_of_ne_zero hne
    have hc63 : (0 : Nat) < 2 ^ 63 := by decide
    exact L.pure_intro ⟨Nat.le_refl 0, hne, hpos, hlt, hc63,
      ptr_sgt_zero hpos hlt, ptr_sle_zero_eq_false hpos hlt,
      ptr_slt_one_eq_false hpos hlt, cap_word_ne_usize_max hc63⟩
  · have hcap : 0 < cap := by omega
    rw [RustVecBufOwnG.pos_eq hcap]
    apply L.pure_sepConj_elim_left
    rintro ⟨hle, hpos, _hva, hlt, hc63⟩
    have hne := ptr_ne_zero_of_pos hpos
    exact L.pure_intro ⟨hle, hne, hpos, hlt, hc63,
      ptr_sgt_zero hpos hlt, ptr_sle_zero_eq_false hpos hlt,
      ptr_slt_one_eq_false hpos hlt, cap_word_ne_usize_max hc63⟩

/-- Reclaim a live `RustVecBufOwnG` with `0 < cap` back into `ptsToUninit ptr cap ∗ block ptr cap`
    via basic update `L.bupd` prior to calling `__rust_dealloc` / `free`. -/
theorem RustVecBufOwnG.reclaim_uninit {Prop_ : Type} [L : IpmLogic Prop_]
    {block : BitVec 64 → Nat → Prop_} {cap : Nat} {ptr : BitVec 64} {bs : List (BitVec 8)}
    (hcap : 0 < cap) :
    L.Entails (RustVecBufOwnG block cap ptr bs)
      (L.bupd (L.sepConj
        (L.pure (ptr ≠ 0#64 ∧ 0 < ptr.toNat ∧ ptr.toNat < 2 ^ 63 ∧ cap < 2 ^ 63))
        (L.sepConj (L.ptsToUninit ptr cap) (block ptr cap)))) := by
  rw [RustVecBufOwnG.pos_eq hcap]
  apply L.pure_sepConj_elim_left
  rintro ⟨hle, hpos, _hva, hlt, hc63⟩
  have hc64 : cap ≤ 2 ^ 64 := by
    have h63 : (2 ^ 63 : Nat) ≤ 2 ^ 64 := by decide
    omega
  have h1 :
      L.Entails
        (L.sepConj (L.ptsTo ptr .full bs)
          (L.sepConj (L.ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length))
            (block ptr cap)))
        (L.bupd (L.sepConj (L.ptsToUninit ptr bs.length)
          (L.sepConj (L.ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length))
            (block ptr cap)))) :=
    L.entails_trans
      (IpmLogic.sepConj_mono_left _ (L.ptsTo_uninit_of_full ptr bs))
      (L.bupd_frame_r (L.ptsToUninit ptr bs.length) _)
  refine L.entails_trans h1 (L.bupd_mono ?_)
  rw [← L.sepConj_assoc]
  have hadd_le : bs.length + (cap - bs.length) ≤ 2 ^ 64 := by omega
  rw [← L.ptsToUninit_add hadd_le]
  have heq : bs.length + (cap - bs.length) = cap := by omega
  rw [heq]
  exact L.pure_sepConj_intro_left ⟨ptr_ne_zero_of_pos hpos, hpos, hlt, hc63⟩ (L.entails_refl _)

/-- Borrow `&mut [u8]` (`RustSliceOwnG .full`) from `RustVecBufOwnG` with a magic wand restoring
    `RustVecBufOwnG` after in-place mutation of `bs'` (`bs'.length = bs.length`). -/
theorem RustVecBufOwnG.borrow_slice_mut {Prop_ : Type} [L : IpmLogic Prop_]
    {block : BitVec 64 → Nat → Prop_} {cap : Nat} {ptr : BitVec 64} {bs : List (BitVec 8)}
    (hva0 : cap = 0 → ptr.toNat ≤ L.vaLimit) :
    L.Entails (RustVecBufOwnG block cap ptr bs)
      (L.sepConj
        (RustSliceOwnG .full ptr (BitVec.ofNat 64 bs.length) bs)
        (L.sepForallT fun bs' =>
          L.sepImp
            (L.sepConj (L.pure (bs'.length = bs.length))
              (RustSliceOwnG .full ptr (BitVec.ofNat 64 bs.length) bs'))
            (RustVecBufOwnG block cap ptr bs'))) := by
  by_cases h0 : cap = 0
  · subst h0
    rw [RustVecBufOwnG.zero_eq]
    apply L.pure_elim
    rintro ⟨rfl, hne, hlt⟩
    have hsl : L.Entails L.emp (RustSliceOwnG .full ptr 0#64 []) :=
      RustSliceOwnG.empty_intro .full hne (hva0 rfl)
    refine L.entails_trans (IpmLogic.entails_of_eq (IpmLogic.sepConj_emp L.emp).symm)
      (L.sepConj_mono hsl ?_)
    apply L.sepForallT_intro
    intro bs'
    apply L.sepImp_intro
    rw [L.emp_sepConj]
    apply L.pure_sepConj_elim_left
    intro hlen'
    have hbs' : bs' = [] := List.eq_nil_of_length_eq_zero hlen'
    subst hbs'
    unfold RustSliceOwnG
    rw [L.ptsTo_nil, IpmLogic.sepConj_emp]
    apply L.pure_elim
    intro _
    exact L.pure_intro ⟨rfl, hne, hlt⟩
  · have hcap : 0 < cap := by omega
    rw [RustVecBufOwnG.pos_eq hcap]
    apply L.pure_sepConj_elim_left
    rintro ⟨hle, hpos, hva, hlt, hc63⟩
    have hlim64 : L.vaLimit < 2 ^ 64 := L.vaLimit_lt
    have hlen_mod : bs.length = (BitVec.ofNat 64 bs.length).toNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hne := ptr_ne_zero_of_pos hpos
    unfold RustSliceOwnG
    refine L.sepConj_mono
      (L.pure_sepConj_intro_left ⟨hne, by omega, hlen_mod⟩ (L.entails_refl _))
      ?_
    apply L.sepForallT_intro
    intro bs'
    apply L.sepImp_intro
    rw [RustVecBufOwnG.pos_eq hcap]
    rw [IpmLogic.sepConj_left_comm (L.sepConj (L.ptsToUninit _ _) (block ptr cap))]
    apply L.pure_sepConj_elim_left
    intro hlen_eq
    rw [IpmLogic.sepConj_left_comm (L.sepConj (L.ptsToUninit _ _) (block ptr cap))]
    apply L.pure_sepConj_elim_left
    intro _hsl_pure
    rw [hlen_eq]
    rw [L.sepConj_comm (L.sepConj (L.ptsToUninit _ _) (block ptr cap)) (L.ptsTo ptr .full bs')]
    exact L.pure_sepConj_intro_left ⟨by omega, hpos, hva, hlt, hc63⟩ (L.entails_refl _)

/-- UTF-8 validity of a raw `List (BitVec 8)` byte list via Lean's `ByteArray.IsValidUTF8`. -/
@[expose] def IsValidUtf8Bytes (bs : List (BitVec 8)) : Prop :=
  (ByteArray.mk (bs.map UInt8.ofBitVec).toArray).IsValidUTF8

/-- UTF-8 byte list of a Lean `String`. -/
@[expose] def stringUtf8Bytes (s : String) : List (BitVec 8) :=
  s.toByteArray.data.toList.map UInt8.toBitVec

theorem isValidUtf8Bytes_nil : IsValidUtf8Bytes [] :=
  ByteArray.isValidUTF8_empty

theorem isValidUtf8Bytes_stringUtf8Bytes (s : String) :
    IsValidUtf8Bytes (stringUtf8Bytes s) := by
  unfold IsValidUtf8Bytes stringUtf8Bytes
  have hmap : (s.toByteArray.data.toList.map UInt8.toBitVec).map UInt8.ofBitVec = s.toByteArray.data.toList := by
    rw [List.map_map]
    have hid : (UInt8.ofBitVec ∘ UInt8.toBitVec) = id := by
      funext b; cases b; rfl
    rw [hid, List.map_id]
  rw [hmap, Array.toArray_toList]
  have hba : ByteArray.mk s.toByteArray.data = s.toByteArray := by
    cases s.toByteArray
    rfl
  rw [hba]
  exact s.isValidUTF8

/-- Generic byte-invariant refinement of `RustVecBufOwnG`. -/
@[expose, reducible] def RustRefinedVecBufOwnG {Prop_ : Type} [L : IpmLogic Prop_]
    (inv : List (BitVec 8) → Prop) (block : BitVec 64 → Nat → Prop_)
    (cap : Nat) (ptr : BitVec 64) (bs : List (BitVec 8)) : Prop_ :=
  L.sepConj (L.pure (inv bs)) (RustVecBufOwnG block cap ptr bs)

/-- Generic byte-invariant refinement of `RustVecAtG`. -/
@[expose, reducible] def RustRefinedVecAtG {Prop_ : Type} [L : IpmLogic Prop_]
    (inv : List (BitVec 8) → Prop) (block : BitVec 64 → Nat → Prop_)
    (slotAddr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat) : Prop_ :=
  L.sepConj (L.pure (inv bs)) (RustVecAtG block slotAddr bs cap)

/-- Heap-buffer ownership for a Rust `String` (`Vec<u8>` + `IsValidUtf8Bytes bs`). -/
@[expose, reducible] def RustStringBufOwnG {Prop_ : Type} [L : IpmLogic Prop_]
    (block : BitVec 64 → Nat → Prop_) (cap : Nat) (ptr : BitVec 64)
    (bs : List (BitVec 8)) : Prop_ :=
  RustRefinedVecBufOwnG IsValidUtf8Bytes block cap ptr bs

/-- Register-level `String` ownership `(capWord, ptr, lenWord)`. -/
@[expose, reducible] def RustStringOwnG {Prop_ : Type} [L : IpmLogic Prop_]
    (block : BitVec 64 → Nat → Prop_)
    (capWord ptr lenWord : BitVec 64) (bs : List (BitVec 8)) (cap : Nat) : Prop_ :=
  L.sepConj (L.pure (IsValidUtf8Bytes bs)) (RustVecOwnG block capWord ptr lenWord bs cap)

/-- In-memory `24`-byte `[cap, ptr, len]` `String` at `slotAddr`. -/
@[expose, reducible] def RustStringAtG {Prop_ : Type} [L : IpmLogic Prop_]
    (block : BitVec 64 → Nat → Prop_) (slotAddr : BitVec 64)
    (bs : List (BitVec 8)) (cap : Nat) : Prop_ :=
  RustRefinedVecAtG IsValidUtf8Bytes block slotAddr bs cap

theorem RustStringBufOwnG.to_vec {Prop_ : Type} [L : IpmLogic Prop_]
    {block : BitVec 64 → Nat → Prop_} {cap : Nat} {ptr : BitVec 64} {bs : List (BitVec 8)} :
    L.Entails (RustStringBufOwnG block cap ptr bs) (RustVecBufOwnG block cap ptr bs) :=
  L.pure_sepConj_elim_left fun _ => L.entails_refl _

theorem RustStringAtG.to_vec {Prop_ : Type} [L : IpmLogic Prop_]
    {block : BitVec 64 → Nat → Prop_} {slotAddr : BitVec 64} {bs : List (BitVec 8)} {cap : Nat} :
    L.Entails (RustStringAtG block slotAddr bs cap) (RustVecAtG block slotAddr bs cap) :=
  L.pure_sepConj_elim_left fun _ => L.entails_refl _

theorem RustStringBufOwnG.new_dangling {Prop_ : Type} [L : IpmLogic Prop_]
    (block : BitVec 64 → Nat → Prop_) :
    L.Entails L.emp (RustStringBufOwnG block 0 1#64 []) :=
  L.pure_sepConj_intro_left isValidUtf8Bytes_nil (RustVecBufOwnG.new_dangling block)

/-! ## 3. `NicheOptionOwnG`, `NicheOptionPtrAtG`, `NicheOptionVecPtrAtG`, & `NicheOptionVecCapMaxAtG` -/

/-- `totalSize`-byte slot holding a 64-bit `noneTag` discriminant at `slotAddr + nicheOff` and
    uninitialized padding on `[0, nicheOff)` and `[nicheOff + 8, totalSize)`. -/
@[expose, reducible] def NicheNoneSlotAtG {Prop_ : Type} [L : IpmLogic Prop_]
    (totalSize nicheOff : Nat) (noneTag : BitVec 64) (slotAddr : BitVec 64) : Prop_ :=
  L.sepConj (L.pure (nicheOff + 8 ≤ totalSize))
    (L.sepConj (L.ptsToUninit slotAddr nicheOff)
      (L.sepConj (L.ptsTo (slotAddr + BitVec.ofNat 64 nicheOff) .full (AsmCore.leBytes64 noneTag))
        (L.ptsToUninit (slotAddr + BitVec.ofNat 64 (nicheOff + 8)) (totalSize - (nicheOff + 8)))))

/-- Reclaim a `NicheNoneSlotAtG` back into a contiguous `ptsToUninit slotAddr totalSize`. -/
theorem NicheNoneSlotAtG.reclaim_uninit {Prop_ : Type} [L : IpmLogic Prop_]
    {totalSize nicheOff : Nat} {noneTag slotAddr : BitVec 64}
    (htotal : totalSize ≤ 2 ^ 64) :
    L.Entails (NicheNoneSlotAtG totalSize nicheOff noneTag slotAddr)
      (L.bupd (L.ptsToUninit slotAddr totalSize)) := by
  unfold NicheNoneSlotAtG
  apply L.pure_sepConj_elim_left
  intro hbnd
  have h1 :
      L.Entails
        (L.sepConj (L.ptsTo (slotAddr + BitVec.ofNat 64 nicheOff) .full (AsmCore.leBytes64 noneTag))
          (L.ptsToUninit (slotAddr + BitVec.ofNat 64 (nicheOff + 8)) (totalSize - (nicheOff + 8))))
        (L.bupd (L.sepConj (L.ptsToUninit (slotAddr + BitVec.ofNat 64 nicheOff) 8)
          (L.ptsToUninit (slotAddr + BitVec.ofNat 64 (nicheOff + 8)) (totalSize - (nicheOff + 8))))) :=
    L.entails_trans
      (IpmLogic.sepConj_mono_left _ (L.ptsTo_uninit_of_full _ (AsmCore.leBytes64 noneTag)))
      (L.bupd_frame_r _ _)
  have h2 :
      L.Entails
        (L.sepConj (L.ptsToUninit slotAddr nicheOff)
          (L.sepConj (L.ptsTo (slotAddr + BitVec.ofNat 64 nicheOff) .full (AsmCore.leBytes64 noneTag))
            (L.ptsToUninit (slotAddr + BitVec.ofNat 64 (nicheOff + 8)) (totalSize - (nicheOff + 8)))))
        (L.bupd (L.sepConj (L.ptsToUninit slotAddr nicheOff)
          (L.sepConj (L.ptsToUninit (slotAddr + BitVec.ofNat 64 nicheOff) 8)
            (L.ptsToUninit (slotAddr + BitVec.ofNat 64 (nicheOff + 8)) (totalSize - (nicheOff + 8)))))) :=
    L.entails_trans (IpmLogic.sepConj_mono_right _ h1) (IpmLogic.bupd_frame_l _ _)
  refine L.entails_trans h2 (L.bupd_mono ?_)
  rw [← L.sepConj_assoc, ← L.ptsToUninit_add (by omega : nicheOff + 8 ≤ 2 ^ 64),
      ← L.ptsToUninit_add (by omega : (nicheOff + 8) + (totalSize - (nicheOff + 8)) ≤ 2 ^ 64)]
  have heq : (nicheOff + 8) + (totalSize - (nicheOff + 8)) = totalSize := by omega
  rw [heq]
  exact L.entails_refl _

/-- In-register single-word `Option<T>` using `0#64` for `None` and `0 < regVal.toNat < 2 ^ 63`
    for `Some x`. -/
@[expose, reducible] def NicheOptionOwnG {Prop_ α : Type} [L : IpmLogic Prop_]
    (regVal : BitVec 64) (someRep : BitVec 64 → α → Prop_) : Option α → Prop_
  | none => L.pure (regVal = 0#64)
  | some x => L.sepConj (L.pure (0 < regVal.toNat ∧ regVal.toNat < 2 ^ 63)) (someRep regVal x)

theorem NicheOptionOwnG.is_none_of_sle_zero {Prop_ α : Type} [L : IpmLogic Prop_]
    {regVal : BitVec 64} {someRep : BitVec 64 → α → Prop_} {opt : Option α}
    (hsle : regVal.sle 0#64 = true) :
    L.Entails (NicheOptionOwnG regVal someRep opt) (L.pure (opt = none ∧ regVal = 0#64)) := by
  cases opt with
  | none =>
    unfold NicheOptionOwnG
    apply L.pure_elim
    intro h0
    exact L.pure_intro ⟨rfl, h0⟩
  | some x =>
    unfold NicheOptionOwnG
    apply L.pure_sepConj_elim_left
    rintro ⟨hpos, hlt⟩
    have hf := ptr_sle_zero_eq_false hpos hlt
    rw [hf] at hsle
    cases hsle

theorem NicheOptionOwnG.is_some_of_sgt_zero {Prop_ α : Type} [L : IpmLogic Prop_]
    {regVal : BitVec 64} {someRep : BitVec 64 → α → Prop_} {opt : Option α}
    (hsgt : (0#64).slt regVal = true) :
    L.Entails (NicheOptionOwnG regVal someRep opt)
      (L.sepExistsT fun x => L.sepConj (L.pure (opt = some x)) (someRep regVal x)) := by
  cases opt with
  | none =>
    unfold NicheOptionOwnG
    apply L.pure_elim
    intro h0
    rw [h0] at hsgt
    cases hsgt
  | some x =>
    unfold NicheOptionOwnG
    apply L.pure_sepConj_elim_left
    intro _
    exact L.entails_trans
      (L.pure_sepConj_intro_left rfl (L.entails_refl _))
      (L.sepExistsT_intro (fun y => L.sepConj (L.pure (some x = some y)) (someRep regVal y)) x)

/-- Generic in-memory 64-bit niche `Option<T>` at `slotAddr` with `noneTag` at `slotAddr + nicheOff`. -/
@[expose, reducible] def NicheOptionTagAtG {Prop_ α : Type} [L : IpmLogic Prop_]
    (totalSize nicheOff : Nat) (noneTag : BitVec 64)
    (someRep : BitVec 64 → α → Prop_) (slotAddr : BitVec 64) : Option α → Prop_
  | none => NicheNoneSlotAtG totalSize nicheOff noneTag slotAddr
  | some x => someRep slotAddr x

/-- In-memory `Option<T>` using non-null pointer niche (`0#64` for `None` at `slotAddr + nicheOff`). -/
@[expose, reducible] def NicheOptionPtrAtG {Prop_ α : Type} [L : IpmLogic Prop_]
    (totalSize nicheOff : Nat) (someRep : BitVec 64 → α → Prop_)
    (slotAddr : BitVec 64) (opt : Option α) : Prop_ :=
  NicheOptionTagAtG totalSize nicheOff 0#64 someRep slotAddr opt

@[simp]
theorem NicheOptionPtrAtG_none {Prop_ α : Type} [L : IpmLogic Prop_]
    (totalSize nicheOff : Nat) (someRep : BitVec 64 → α → Prop_) (slotAddr : BitVec 64) :
    NicheOptionPtrAtG totalSize nicheOff someRep slotAddr none =
      NicheNoneSlotAtG totalSize nicheOff 0#64 slotAddr := rfl

@[simp]
theorem NicheOptionPtrAtG_some {Prop_ α : Type} [L : IpmLogic Prop_]
    (totalSize nicheOff : Nat) (someRep : BitVec 64 → α → Prop_)
    (slotAddr : BitVec 64) (x : α) :
    NicheOptionPtrAtG totalSize nicheOff someRep slotAddr (some x) =
      someRep slotAddr x := rfl

/-- Split `ptsTo slotAddr .full (rustVecBytes cap ptr len)` into its three 8-byte fields
    `[cap @ +0, ptr @ +8, len @ +16]`. -/
theorem ptsTo_rustVecBytes_splitG {Prop_ : Type} [L : IpmLogic Prop_]
    (slotAddr : BitVec 64) (cap : Nat) (ptr : BitVec 64) (len : Nat) :
    L.ptsTo slotAddr .full (rustVecBytes cap ptr len) =
      L.sepConj (L.ptsTo slotAddr .full (AsmCore.leBytes64 (BitVec.ofNat 64 cap)))
        (L.sepConj (L.ptsTo (slotAddr + 8#64) .full (AsmCore.leBytes64 ptr))
          (L.ptsTo (slotAddr + 16#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 len)))) := by
  unfold rustVecBytes
  have h1 : (AsmCore.leBytes64 (BitVec.ofNat 64 cap) ++ AsmCore.leBytes64 ptr).length +
      (AsmCore.leBytes64 (BitVec.ofNat 64 len)).length ≤ 2 ^ 64 := by
    simp only [List.length_append, AtomSep.Pure.leBytes64_length]; decide
  have h2 : (AsmCore.leBytes64 (BitVec.ofNat 64 cap)).length +
      (AsmCore.leBytes64 ptr).length ≤ 2 ^ 64 := by
    simp only [AtomSep.Pure.leBytes64_length]; decide
  rw [L.ptsTo_append h1, L.ptsTo_append h2]
  change L.sepConj
      (L.sepConj (L.ptsTo slotAddr .full (AsmCore.leBytes64 (BitVec.ofNat 64 cap)))
        (L.ptsTo (slotAddr + 8#64) .full (AsmCore.leBytes64 ptr)))
      (L.ptsTo (slotAddr + 16#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 len))) = _
  rw [L.sepConj_assoc]

/-- Reclaim a `24`-byte `RustVecAtPtrG` struct slot into `ptsToUninit slotAddr 24`. -/
theorem rustVecSlot_reclaim_uninitG {Prop_ : Type} [L : IpmLogic Prop_]
    (slotAddr : BitVec 64) (cap : Nat) (ptr : BitVec 64) (len : Nat) :
    L.Entails (L.ptsTo slotAddr .full (rustVecBytes cap ptr len))
      (L.bupd (L.ptsToUninit slotAddr 24)) :=
  L.ptsTo_uninit_of_full slotAddr (rustVecBytes cap ptr len)

/-- `Option<Vec<u8>>` (`24` bytes) using `ptr == 0#64` at offset `+8` for `None`. -/
@[expose, reducible] def NicheOptionVecPtrAtG {Prop_ : Type} [L : IpmLogic Prop_]
    (block : BitVec 64 → Nat → Prop_) (slotAddr : BitVec 64)
    (opt : Option (List (BitVec 8))) : Prop_ :=
  NicheOptionPtrAtG 24 8 (RustVecAnyCapAtG block) slotAddr opt

/-- Remainder of `NicheOptionVecPtrAtG` after focusing the 8-byte `ptrWord` at `slotAddr + 8#64`. -/
@[expose, reducible] def NicheOptionVecPtrRestG {Prop_ : Type} [L : IpmLogic Prop_]
    (block : BitVec 64 → Nat → Prop_) (slotAddr : BitVec 64)
    (opt : Option (List (BitVec 8))) (ptrWord : BitVec 64) : Prop_ :=
  match opt with
  | none =>
    L.sepConj (L.pure (ptrWord = 0#64))
      (L.sepConj (L.ptsToUninit slotAddr 8) (L.ptsToUninit (slotAddr + 16#64) 8))
  | some bs =>
    L.sepExistsT fun cap =>
      L.sepConj (L.ptsTo slotAddr .full (AsmCore.leBytes64 (BitVec.ofNat 64 cap)))
        (L.sepConj (L.ptsTo (slotAddr + 16#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 bs.length)))
          (RustVecBufOwnG block cap ptrWord bs))

/-- Unified extraction of the 64-bit `ptrWord` at `slotAddr + 8#64` from `NicheOptionVecPtrAtG`. -/
theorem NicheOptionVecPtrAtG.extract_ptr_word {Prop_ : Type} [L : IpmLogic Prop_]
    {block : BitVec 64 → Nat → Prop_} {slotAddr : BitVec 64} {opt : Option (List (BitVec 8))} :
    L.Entails (NicheOptionVecPtrAtG block slotAddr opt)
      (L.sepExistsT fun ptrWord =>
        L.sepConj (L.ptsTo (slotAddr + 8#64) .full (AsmCore.leBytes64 ptrWord))
          (NicheOptionVecPtrRestG block slotAddr opt ptrWord)) := by
  cases opt with
  | none =>
    change L.Entails (NicheNoneSlotAtG 24 8 0#64 slotAddr) _
    unfold NicheNoneSlotAtG NicheOptionVecPtrRestG
    apply L.pure_sepConj_elim_left
    intro _hbnd
    change L.Entails
      (L.sepConj (L.ptsToUninit slotAddr 8)
        (L.sepConj (L.ptsTo (slotAddr + 8#64) .full (AsmCore.leBytes64 0#64))
          (L.ptsToUninit (slotAddr + 16#64) 8))) _
    refine L.entails_trans ?_
      (L.sepExistsT_intro
        (fun pw => L.sepConj (L.ptsTo (slotAddr + 8#64) .full (AsmCore.leBytes64 pw))
          (L.sepConj (L.pure (pw = 0#64))
            (L.sepConj (L.ptsToUninit slotAddr 8) (L.ptsToUninit (slotAddr + 16#64) 8))))
        0#64)
    rw [IpmLogic.sepConj_left_comm (L.ptsToUninit slotAddr 8)]
    exact IpmLogic.sepConj_mono_right _ (L.pure_sepConj_intro_left rfl (L.entails_refl _))
  | some bs =>
    change L.Entails (RustVecAnyCapAtG block slotAddr bs) _
    unfold RustVecAnyCapAtG RustVecAtG RustVecAtPtrG NicheOptionVecPtrRestG
    apply L.sepExistsT_elim; intro cap
    apply L.sepExistsT_elim; intro ptr
    rw [ptsTo_rustVecBytes_splitG]
    refine L.entails_trans ?_
      (L.sepExistsT_intro
        (fun pw => L.sepConj (L.ptsTo (slotAddr + 8#64) .full (AsmCore.leBytes64 pw))
          (L.sepExistsT fun c =>
            L.sepConj (L.ptsTo slotAddr .full (AsmCore.leBytes64 (BitVec.ofNat 64 c)))
              (L.sepConj (L.ptsTo (slotAddr + 16#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 bs.length)))
                (RustVecBufOwnG block c pw bs))))
        ptr)
    rw [L.sepConj_assoc, L.sepConj_assoc,
        IpmLogic.sepConj_left_comm (L.ptsTo slotAddr .full (AsmCore.leBytes64 (BitVec.ofNat 64 cap)))]
    exact IpmLogic.sepConj_mono_right _
      (L.sepExistsT_intro
        (fun c =>
          L.sepConj (L.ptsTo slotAddr .full (AsmCore.leBytes64 (BitVec.ofNat 64 c)))
            (L.sepConj (L.ptsTo (slotAddr + 16#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 bs.length)))
              (RustVecBufOwnG block c ptr bs)))
        cap)

/-- Signed `<= 0` discrimination (`None` branch) for `NicheOptionVecPtrAtG`. -/
theorem NicheOptionVecPtrAtG.is_none_of_sle_zero {Prop_ : Type} [L : IpmLogic Prop_]
    {block : BitVec 64 → Nat → Prop_} {slotAddr ptrWord : BitVec 64}
    {opt : Option (List (BitVec 8))} (hsle : ptrWord.sle 0#64 = true) :
    L.Entails
      (L.sepConj (L.ptsTo (slotAddr + 8#64) .full (AsmCore.leBytes64 ptrWord))
        (NicheOptionVecPtrRestG block slotAddr opt ptrWord))
      (L.sepConj (L.pure (opt = none ∧ ptrWord = 0#64))
        (NicheNoneSlotAtG 24 8 0#64 slotAddr)) := by
  cases opt with
  | none =>
    unfold NicheOptionVecPtrRestG NicheNoneSlotAtG
    rw [IpmLogic.sepConj_left_comm _ (L.pure (ptrWord = 0#64))]
    apply L.pure_sepConj_elim_left
    rintro rfl
    have hbnd : 8 + 8 ≤ 24 := by decide
    refine L.pure_sepConj_intro_left ⟨rfl, rfl⟩ ?_
    refine L.pure_sepConj_intro_left hbnd ?_
    change L.Entails
      (L.sepConj (L.ptsTo (slotAddr + 8#64) .full (AsmCore.leBytes64 0#64))
        (L.sepConj (L.ptsToUninit slotAddr 8) (L.ptsToUninit (slotAddr + 16#64) 8)))
      (L.sepConj (L.ptsToUninit slotAddr 8)
        (L.sepConj (L.ptsTo (slotAddr + 8#64) .full (AsmCore.leBytes64 0#64))
          (L.ptsToUninit (slotAddr + 16#64) 8)))
    rw [IpmLogic.sepConj_left_comm]
    exact L.entails_refl _
  | some bs =>
    unfold NicheOptionVecPtrRestG
    rw [L.sepConj_comm]
    apply sepExistsT_elim_leftG; intro cap
    have hpure :
        L.Entails
          (L.sepConj
            (L.sepConj (L.ptsTo slotAddr .full (AsmCore.leBytes64 (BitVec.ofNat 64 cap)))
              (L.sepConj (L.ptsTo (slotAddr + 16#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 bs.length)))
                (RustVecBufOwnG block cap ptrWord bs)))
            (L.ptsTo (slotAddr + 8#64) .full (AsmCore.leBytes64 ptrWord)))
          (L.pure False) := by
      refine L.entails_trans (L.sepConj_elim_left _ _) ?_
      refine L.entails_trans (IpmLogic.sepConj_elim_right _ _) ?_
      refine L.entails_trans (IpmLogic.sepConj_elim_right _ _) ?_
      refine L.entails_trans RustVecBufOwnG.pure_facts ?_
      apply L.pure_elim
      intro hfacts
      have hf := hfacts.2.2.2.2.2.2.1
      rw [hf] at hsle
      cases hsle
    exact L.entails_trans hpure (L.pure_elim False.elim)

/-- Signed `<= 0` fallthrough (`Some` branch) for `NicheOptionVecPtrAtG`. -/
theorem NicheOptionVecPtrAtG.is_some_of_sle_zero_false {Prop_ : Type} [L : IpmLogic Prop_]
    {block : BitVec 64 → Nat → Prop_} {slotAddr ptrWord : BitVec 64}
    {opt : Option (List (BitVec 8))} (hnsle : ptrWord.sle 0#64 = false) :
    L.Entails
      (L.sepConj (L.ptsTo (slotAddr + 8#64) .full (AsmCore.leBytes64 ptrWord))
        (NicheOptionVecPtrRestG block slotAddr opt ptrWord))
      (L.sepExistsT fun bs => L.sepExistsT fun cap =>
        L.sepConj (L.pure (opt = some bs)) (RustVecAtPtrG block slotAddr cap ptrWord bs)) := by
  cases opt with
  | none =>
    unfold NicheOptionVecPtrRestG
    rw [IpmLogic.sepConj_left_comm _ (L.pure (ptrWord = 0#64))]
    apply L.pure_sepConj_elim_left
    rintro rfl
    have ht : (0#64).sle 0#64 = true := rfl
    rw [ht] at hnsle
    cases hnsle
  | some bs =>
    unfold NicheOptionVecPtrRestG
    rw [L.sepConj_comm]
    apply sepExistsT_elim_leftG; intro cap
    refine L.entails_trans ?_
      (L.sepExistsT_intro
        (fun b => L.sepExistsT fun c =>
          L.sepConj (L.pure (some bs = some b)) (RustVecAtPtrG block slotAddr c ptrWord b)) bs)
    refine L.entails_trans ?_
      (L.sepExistsT_intro
        (fun c => L.sepConj (L.pure (some bs = some bs)) (RustVecAtPtrG block slotAddr c ptrWord bs)) cap)
    refine L.pure_sepConj_intro_left rfl ?_
    unfold RustVecAtPtrG
    rw [ptsTo_rustVecBytes_splitG]
    rw [L.sepConj_comm _ (L.ptsTo (slotAddr + 8#64) .full (AsmCore.leBytes64 ptrWord)),
        IpmLogic.sepConj_left_comm (L.ptsTo (slotAddr + 8#64) .full (AsmCore.leBytes64 ptrWord)),
        L.sepConj_assoc, L.sepConj_assoc]
    exact L.entails_refl _

theorem NicheOptionVecPtrAtG.is_some_of_sgt_zero {Prop_ : Type} [L : IpmLogic Prop_]
    {block : BitVec 64 → Nat → Prop_} {slotAddr ptrWord : BitVec 64}
    {opt : Option (List (BitVec 8))} (hsgt : (0#64).slt ptrWord = true) :
    L.Entails
      (L.sepConj (L.ptsTo (slotAddr + 8#64) .full (AsmCore.leBytes64 ptrWord))
        (NicheOptionVecPtrRestG block slotAddr opt ptrWord))
      (L.sepExistsT fun bs => L.sepExistsT fun cap =>
        L.sepConj (L.pure (opt = some bs)) (RustVecAtPtrG block slotAddr cap ptrWord bs)) := by
  have hnsle : ptrWord.sle 0#64 = false := by
    rw [BitVec.slt_eq_decide, decide_eq_true_iff] at hsgt
    rw [BitVec.sle_eq_decide, decide_eq_false_iff_not]
    omega
  exact NicheOptionVecPtrAtG.is_some_of_sle_zero_false hnsle

/-- `Option<Vec<u8>>` (`24` bytes) using `cap == 0xffff_ffff_ffff_ffff#64` (`usize::MAX`) at
    offset `+0` for `None`. -/
@[expose, reducible] def NicheOptionVecCapMaxAtG {Prop_ : Type} [L : IpmLogic Prop_]
    (block : BitVec 64 → Nat → Prop_) (slotAddr : BitVec 64)
    (opt : Option (List (BitVec 8))) : Prop_ :=
  NicheOptionTagAtG 24 0 0xffff_ffff_ffff_ffff#64 (RustVecAnyCapAtG block) slotAddr opt

/-- Remainder of `NicheOptionVecCapMaxAtG` after focusing the 8-byte `capWord` at `slotAddr`. -/
@[expose, reducible] def NicheOptionVecCapMaxRestG {Prop_ : Type} [L : IpmLogic Prop_]
    (block : BitVec 64 → Nat → Prop_) (slotAddr : BitVec 64)
    (opt : Option (List (BitVec 8))) (capWord : BitVec 64) : Prop_ :=
  match opt with
  | none =>
    L.sepConj (L.pure (capWord = 0xffff_ffff_ffff_ffff#64)) (L.ptsToUninit (slotAddr + 8#64) 16)
  | some bs =>
    L.sepExistsT fun cap => L.sepExistsT fun ptr =>
      L.sepConj (L.pure (capWord = BitVec.ofNat 64 cap))
        (L.sepConj (L.ptsTo (slotAddr + 8#64) .full (AsmCore.leBytes64 ptr))
          (L.sepConj (L.ptsTo (slotAddr + 16#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 bs.length)))
            (RustVecBufOwnG block cap ptr bs)))

/-- Unified extraction of `capWord` at `slotAddr` from `NicheOptionVecCapMaxAtG`. -/
theorem NicheOptionVecCapMaxAtG.extract_cap_word {Prop_ : Type} [L : IpmLogic Prop_]
    {block : BitVec 64 → Nat → Prop_} {slotAddr : BitVec 64} {opt : Option (List (BitVec 8))} :
    L.Entails (NicheOptionVecCapMaxAtG block slotAddr opt)
      (L.sepExistsT fun capWord =>
        L.sepConj (L.ptsTo slotAddr .full (AsmCore.leBytes64 capWord))
          (NicheOptionVecCapMaxRestG block slotAddr opt capWord)) := by
  cases opt with
  | none =>
    change L.Entails (NicheNoneSlotAtG 24 0 0xffff_ffff_ffff_ffff#64 slotAddr) _
    unfold NicheNoneSlotAtG NicheOptionVecCapMaxRestG
    apply L.pure_sepConj_elim_left
    intro _hbnd
    rw [L.ptsToUninit_zero, L.emp_sepConj, BitVec.add_zero]
    change L.Entails
      (L.sepConj (L.ptsTo slotAddr .full (AsmCore.leBytes64 0xffff_ffff_ffff_ffff#64))
        (L.ptsToUninit (slotAddr + 8#64) 16)) _
    refine L.entails_trans ?_
      (L.sepExistsT_intro
        (fun cw => L.sepConj (L.ptsTo slotAddr .full (AsmCore.leBytes64 cw))
          (L.sepConj (L.pure (cw = 0xffff_ffff_ffff_ffff#64)) (L.ptsToUninit (slotAddr + 8#64) 16)))
        0xffff_ffff_ffff_ffff#64)
    exact IpmLogic.sepConj_mono_right _ (L.pure_sepConj_intro_left rfl (L.entails_refl _))
  | some bs =>
    change L.Entails (RustVecAnyCapAtG block slotAddr bs) _
    unfold RustVecAnyCapAtG RustVecAtG RustVecAtPtrG NicheOptionVecCapMaxRestG
    apply L.sepExistsT_elim; intro cap
    apply L.sepExistsT_elim; intro ptr
    rw [ptsTo_rustVecBytes_splitG, L.sepConj_assoc, L.sepConj_assoc]
    refine L.entails_trans ?_
      (L.sepExistsT_intro
        (fun cw => L.sepConj (L.ptsTo slotAddr .full (AsmCore.leBytes64 cw))
          (L.sepExistsT fun c => L.sepExistsT fun p =>
            L.sepConj (L.pure (cw = BitVec.ofNat 64 c))
              (L.sepConj (L.ptsTo (slotAddr + 8#64) .full (AsmCore.leBytes64 p))
                (L.sepConj (L.ptsTo (slotAddr + 16#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 bs.length)))
                  (RustVecBufOwnG block c p bs)))))
        (BitVec.ofNat 64 cap))
    refine IpmLogic.sepConj_mono_right _ ?_
    refine L.entails_trans ?_
      (L.sepExistsT_intro
        (fun c => L.sepExistsT fun p =>
          L.sepConj (L.pure (BitVec.ofNat 64 cap = BitVec.ofNat 64 c))
            (L.sepConj (L.ptsTo (slotAddr + 8#64) .full (AsmCore.leBytes64 p))
              (L.sepConj (L.ptsTo (slotAddr + 16#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 bs.length)))
                (RustVecBufOwnG block c p bs))))
        cap)
    refine L.entails_trans ?_
      (L.sepExistsT_intro
        (fun p =>
          L.sepConj (L.pure (BitVec.ofNat 64 cap = BitVec.ofNat 64 cap))
            (L.sepConj (L.ptsTo (slotAddr + 8#64) .full (AsmCore.leBytes64 p))
              (L.sepConj (L.ptsTo (slotAddr + 16#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 bs.length)))
                (RustVecBufOwnG block cap p bs))))
        ptr)
    exact L.pure_sepConj_intro_left rfl (L.entails_refl _)

/-- `(capWord + 1#64) == 0#64` discrimination (`None` branch) for `NicheOptionVecCapMaxAtG`. -/
theorem NicheOptionVecCapMaxAtG.is_none_of_cmn_one_eq {Prop_ : Type} [L : IpmLogic Prop_]
    {block : BitVec 64 → Nat → Prop_} {slotAddr capWord : BitVec 64}
    {opt : Option (List (BitVec 8))} (hcmn : ((capWord + 1#64) == 0#64) = true) :
    L.Entails
      (L.sepConj (L.ptsTo slotAddr .full (AsmCore.leBytes64 capWord))
        (NicheOptionVecCapMaxRestG block slotAddr opt capWord))
      (L.sepConj (L.pure (opt = none ∧ capWord = 0xffff_ffff_ffff_ffff#64))
        (NicheNoneSlotAtG 24 0 0xffff_ffff_ffff_ffff#64 slotAddr)) := by
  cases opt with
  | none =>
    unfold NicheOptionVecCapMaxRestG NicheNoneSlotAtG
    rw [IpmLogic.sepConj_left_comm _ (L.pure (capWord = 0xffff_ffff_ffff_ffff#64))]
    apply L.pure_sepConj_elim_left
    rintro rfl
    rw [L.ptsToUninit_zero, L.emp_sepConj, BitVec.add_zero]
    have hbnd : 0 + 8 ≤ 24 := by decide
    exact L.pure_sepConj_intro_left ⟨rfl, rfl⟩
      (L.pure_sepConj_intro_left hbnd (L.entails_refl _))
  | some bs =>
    unfold NicheOptionVecCapMaxRestG
    rw [L.sepConj_comm]
    apply sepExistsT_elim_leftG; intro cap
    apply sepExistsT_elim_leftG; intro ptr
    rw [L.sepConj_assoc]
    apply L.pure_sepConj_elim_left
    rintro rfl
    have hpure :
        L.Entails
          (L.sepConj
            (L.sepConj (L.ptsTo (slotAddr + 8#64) .full (AsmCore.leBytes64 ptr))
              (L.sepConj (L.ptsTo (slotAddr + 16#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 bs.length)))
                (RustVecBufOwnG block cap ptr bs)))
            (L.ptsTo slotAddr .full (AsmCore.leBytes64 (BitVec.ofNat 64 cap))))
          (L.pure False) := by
      refine L.entails_trans (L.sepConj_elim_left _ _) ?_
      refine L.entails_trans (IpmLogic.sepConj_elim_right _ _) ?_
      refine L.entails_trans (IpmLogic.sepConj_elim_right _ _) ?_
      refine L.entails_trans RustVecBufOwnG.pure_facts ?_
      apply L.pure_elim
      intro hfacts
      have hf := cap_word_add_one_ne_zero hfacts.2.2.2.2.1
      rw [hf] at hcmn
      cases hcmn
    exact L.entails_trans hpure (L.pure_elim False.elim)

/-- `((capWord + 1#64) == 0#64) = false` fallthrough (`Some` branch) for `NicheOptionVecCapMaxAtG`. -/
theorem NicheOptionVecCapMaxAtG.is_some_of_cmn_one_ne {Prop_ : Type} [L : IpmLogic Prop_]
    {block : BitVec 64 → Nat → Prop_} {slotAddr capWord : BitVec 64}
    {opt : Option (List (BitVec 8))} (hncmn : ((capWord + 1#64) == 0#64) = false) :
    L.Entails
      (L.sepConj (L.ptsTo slotAddr .full (AsmCore.leBytes64 capWord))
        (NicheOptionVecCapMaxRestG block slotAddr opt capWord))
      (L.sepExistsT fun bs => L.sepExistsT fun cap => L.sepExistsT fun ptr =>
        L.sepConj (L.pure (opt = some bs ∧ capWord = BitVec.ofNat 64 cap))
          (RustVecAtPtrG block slotAddr cap ptr bs)) := by
  cases opt with
  | none =>
    unfold NicheOptionVecCapMaxRestG
    rw [IpmLogic.sepConj_left_comm _ (L.pure (capWord = 0xffff_ffff_ffff_ffff#64))]
    apply L.pure_sepConj_elim_left
    rintro rfl
    have ht : ((0xffff_ffff_ffff_ffff#64 + 1#64) == 0#64) = true := rfl
    rw [ht] at hncmn
    cases hncmn
  | some bs =>
    unfold NicheOptionVecCapMaxRestG
    rw [L.sepConj_comm]
    apply sepExistsT_elim_leftG; intro cap
    apply sepExistsT_elim_leftG; intro ptr
    rw [L.sepConj_assoc]
    apply L.pure_sepConj_elim_left
    intro hcw
    refine L.entails_trans ?_
      (L.sepExistsT_intro
        (fun b => L.sepExistsT fun c => L.sepExistsT fun p =>
          L.sepConj (L.pure (some bs = some b ∧ capWord = BitVec.ofNat 64 c))
            (RustVecAtPtrG block slotAddr c p b)) bs)
    refine L.entails_trans ?_
      (L.sepExistsT_intro
        (fun c => L.sepExistsT fun p =>
          L.sepConj (L.pure (some bs = some bs ∧ capWord = BitVec.ofNat 64 c))
            (RustVecAtPtrG block slotAddr c p bs)) cap)
    refine L.entails_trans ?_
      (L.sepExistsT_intro
        (fun p =>
          L.sepConj (L.pure (some bs = some bs ∧ capWord = BitVec.ofNat 64 cap))
            (RustVecAtPtrG block slotAddr cap p bs)) ptr)
    refine L.pure_sepConj_intro_left ⟨rfl, hcw⟩ ?_
    unfold RustVecAtPtrG
    subst hcw
    rw [ptsTo_rustVecBytes_splitG]
    rw [L.sepConj_comm _ (L.ptsTo slotAddr .full (AsmCore.leBytes64 (BitVec.ofNat 64 cap))),
        L.sepConj_assoc, L.sepConj_assoc]
    exact L.entails_refl _

/-! ## 4. Table-Driven Cascading Signed-Tag `NicheResultAtG` & `NicheResultRegG` -/

/-- Negative niche tag `-k` in 64-bit two's complement (`negNicheTag 1 = 0xffff_ffff_ffff_ffff#64`,
    `negNicheTag 2 = 0xffff_ffff_ffff_fffe#64`, `negNicheTag 3 = 0xffff_ffff_ffff_fffd#64`, ...). -/
@[expose] def negNicheTag (k : Nat) : BitVec 64 :=
  0#64 - BitVec.ofNat 64 k

/-- `(tag + k) == 0#64` tests `tag == negNicheTag k`. -/
theorem cmn_eq_iff_eq_negNicheTag (tag : BitVec 64) (k : Nat) :
    ((tag + BitVec.ofNat 64 k) == 0#64) = (tag == negNicheTag k) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, negNicheTag]
  constructor
  · intro h
    calc
      tag = (tag + BitVec.ofNat 64 k) - BitVec.ofNat 64 k :=
        (BitVec.add_sub_cancel tag (BitVec.ofNat 64 k)).symm
      _ = 0#64 - BitVec.ofNat 64 k := by rw [h]
  · intro h
    subst h
    exact BitVec.sub_add_cancel 0#64 (BitVec.ofNat 64 k)

/-- Every negative niche tag `-k` (`1 ≤ k ≤ 2 ^ 63`) has sign bit `msb = true`. -/
theorem negNicheTag_msb {k : Nat} (hk1 : 1 ≤ k) (hk2 : k ≤ 2 ^ 63) :
    (negNicheTag k).msb = true := by
  unfold negNicheTag
  have h64 : (2 ^ 63 : Nat) < 2 ^ 64 := by decide
  rw [BitVec.msb_eq_decide, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have hmodk : k % 2 ^ 64 = k := Nat.mod_eq_of_lt (by omega)
  have hpow : (2 ^ (64 - 1) : Nat) = 2 ^ 63 := rfl
  rw [hmodk, hpow, decide_eq_true_iff]
  have hsub : (2 ^ 64 - k + 0 % 2 ^ 64) % 2 ^ 64 = 2 ^ 64 - k := by
    have hz : 0 % 2 ^ 64 = 0 := rfl
    rw [hz, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
  rw [hsub]
  omega

/-- Any pointer or capacity with `val.toNat < 2 ^ 63` automatically avoids all negative niche tags
    `negNicheTag k` (`1 ≤ k ≤ 2 ^ 63`). -/
theorem val_ne_negNicheTag_of_lt_two_pow_63 {val : BitVec 64} {k : Nat}
    (hlt : val.toNat < 2 ^ 63) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 ^ 63) :
    val ≠ negNicheTag k := by
  intro heq
  have hm1 := ptr_msb_eq_false hlt
  have hm2 := negNicheTag_msb hk1 hk2
  rw [heq, hm2] at hm1
  cases hm1

/-- Table entry `(errVal, nicheTagVal, payloadAtSlot)` for `NicheResultAtG` / `NicheResultRegG`. -/
abbrev NicheTagEntryG (Prop_ E : Type) : Type :=
  E × BitVec 64 × (BitVec 64 → Prop_)

/-- Uninitialized padding around an 8-byte discriminant at `tagOff` inside a `totalSize`-byte slot. -/
@[expose, reducible] def uninitAroundTagG {Prop_ : Type} [L : IpmLogic Prop_]
    (totalSize tagOff : Nat) (slotAddr : BitVec 64) : Prop_ :=
  L.sepConj (L.ptsToUninit slotAddr tagOff)
    (L.ptsToUninit (slotAddr + BitVec.ofNat 64 (tagOff + 8)) (totalSize - (tagOff + 8)))

/-- Unit (payload-free) error variant entry storing `tagVal` at `slotAddr + tagOff` with
    uninitialized padding on the remaining bytes of `totalSize`. -/
@[expose, reducible] def nicheErrUnitG {Prop_ E : Type} [L : IpmLogic Prop_]
    (totalSize tagOff : Nat) (e : E) (tagVal : BitVec 64) : NicheTagEntryG Prop_ E :=
  (e, tagVal, uninitAroundTagG totalSize tagOff)

/-- Reclaim a `ptsTo (slotAddr + tagOff) .full (leBytes64 tag) ∗ uninitAroundTagG totalSize tagOff slotAddr`
    error slot back into `ptsToUninit slotAddr totalSize`. -/
theorem uninitAroundTagG_reclaim_uninit {Prop_ : Type} [L : IpmLogic Prop_]
    {totalSize tagOff : Nat} {tag slotAddr : BitVec 64}
    (hbnd : tagOff + 8 ≤ totalSize) (htotal : totalSize ≤ 2 ^ 64) :
    L.Entails
      (L.sepConj (L.ptsTo (slotAddr + BitVec.ofNat 64 tagOff) .full (AsmCore.leBytes64 tag))
        (uninitAroundTagG totalSize tagOff slotAddr))
      (L.bupd (L.ptsToUninit slotAddr totalSize)) := by
  refine L.entails_trans ?_
    (NicheNoneSlotAtG.reclaim_uninit (nicheOff := tagOff) (noneTag := tag) htotal)
  unfold NicheNoneSlotAtG uninitAroundTagG
  refine L.pure_sepConj_intro_left hbnd ?_
  rw [IpmLogic.sepConj_left_comm]
  exact L.entails_refl _

/-- Table-driven niche `Result<T, E>` in a `totalSize`-byte slot at `slotAddr` with 64-bit
    discriminant/niche at `slotAddr + tagOff`. -/
@[expose, reducible] def NicheResultAtG {Prop_ E T : Type} [L : IpmLogic Prop_]
    (totalSize tagOff : Nat) (okRep : BitVec 64 → T → Prop_)
    (errEntries : List (NicheTagEntryG Prop_ E)) (slotAddr : BitVec 64) : Except E T → Prop_
  | .ok v =>
    L.sepExistsT fun tag => L.sepExistsT fun rest =>
      L.sepConj
        (L.pure (tagOff + 8 ≤ totalSize ∧ (errEntries.map (·.2.1)).Nodup ∧
          tag ∉ errEntries.map (·.2.1)))
        (L.sepConj (L.ptsTo (slotAddr + BitVec.ofNat 64 tagOff) .full (AsmCore.leBytes64 tag))
          (L.sepConj rest
            (L.sepImp
              (L.sepConj (L.ptsTo (slotAddr + BitVec.ofNat 64 tagOff) .full (AsmCore.leBytes64 tag)) rest)
              (okRep slotAddr v))))
  | .error e =>
    L.sepExistsT fun (idx : Fin errEntries.length) =>
      let entry := errEntries[idx]
      L.sepConj
        (L.pure (tagOff + 8 ≤ totalSize ∧ (errEntries.map (·.2.1)).Nodup ∧ entry.1 = e))
        (L.sepConj (L.ptsTo (slotAddr + BitVec.ofNat 64 tagOff) .full (AsmCore.leBytes64 entry.2.1))
          (entry.2.2 slotAddr))

/-- Remainder of `NicheResultAtG` after focusing the 64-bit `tag` word at `slotAddr + tagOff`. -/
@[expose, reducible] def NicheResultRestG {Prop_ E T : Type} [L : IpmLogic Prop_]
    (totalSize tagOff : Nat) (okRep : BitVec 64 → T → Prop_)
    (errEntries : List (NicheTagEntryG Prop_ E))
    (slotAddr : BitVec 64) (res : Except E T) (tag : BitVec 64) : Prop_ :=
  match res with
  | .ok v =>
    L.sepExistsT fun rest =>
      L.sepConj
        (L.pure (tagOff + 8 ≤ totalSize ∧ (errEntries.map (·.2.1)).Nodup ∧
          tag ∉ errEntries.map (·.2.1)))
        (L.sepConj rest
          (L.sepImp
            (L.sepConj (L.ptsTo (slotAddr + BitVec.ofNat 64 tagOff) .full (AsmCore.leBytes64 tag)) rest)
            (okRep slotAddr v)))
  | .error e =>
    L.sepExistsT fun (idx : Fin errEntries.length) =>
      let entry := errEntries[idx]
      L.sepConj
        (L.pure (tagOff + 8 ≤ totalSize ∧ (errEntries.map (·.2.1)).Nodup ∧
          entry.1 = e ∧ entry.2.1 = tag))
        (entry.2.2 slotAddr)

/-- Construct `NicheResultAtG ... (.ok v)` from a decomposition of `okRep slotAddr v` exposing
    its 64-bit word `tag` at `slotAddr + tagOff` avoiding all error tags. -/
theorem NicheResultAtG.intro_ok {Prop_ E T : Type} [L : IpmLogic Prop_]
    {totalSize tagOff : Nat} {okRep : BitVec 64 → T → Prop_}
    {errEntries : List (NicheTagEntryG Prop_ E)}
    {slotAddr tag : BitVec 64} {rest : Prop_} {v : T}
    (hbnd : tagOff + 8 ≤ totalSize)
    (hnodup : (errEntries.map (·.2.1)).Nodup)
    (havoid : tag ∉ errEntries.map (·.2.1))
    (hpack : L.Entails
      (L.sepConj (L.ptsTo (slotAddr + BitVec.ofNat 64 tagOff) .full (AsmCore.leBytes64 tag)) rest)
      (okRep slotAddr v)) :
    L.Entails
      (L.sepConj (L.ptsTo (slotAddr + BitVec.ofNat 64 tagOff) .full (AsmCore.leBytes64 tag)) rest)
      (NicheResultAtG totalSize tagOff okRep errEntries slotAddr (.ok v)) := by
  unfold NicheResultAtG
  refine L.entails_trans ?_
    (L.sepExistsT_intro
      (fun t => L.sepExistsT fun r =>
        L.sepConj
          (L.pure (tagOff + 8 ≤ totalSize ∧ (errEntries.map (·.2.1)).Nodup ∧
            t ∉ errEntries.map (·.2.1)))
          (L.sepConj (L.ptsTo (slotAddr + BitVec.ofNat 64 tagOff) .full (AsmCore.leBytes64 t))
            (L.sepConj r
              (L.sepImp
                (L.sepConj (L.ptsTo (slotAddr + BitVec.ofNat 64 tagOff) .full (AsmCore.leBytes64 t)) r)
                (okRep slotAddr v)))))
      tag)
  refine L.entails_trans ?_
    (L.sepExistsT_intro
      (fun r =>
        L.sepConj
          (L.pure (tagOff + 8 ≤ totalSize ∧ (errEntries.map (·.2.1)).Nodup ∧
            tag ∉ errEntries.map (·.2.1)))
          (L.sepConj (L.ptsTo (slotAddr + BitVec.ofNat 64 tagOff) .full (AsmCore.leBytes64 tag))
            (L.sepConj r
              (L.sepImp
                (L.sepConj (L.ptsTo (slotAddr + BitVec.ofNat 64 tagOff) .full (AsmCore.leBytes64 tag)) r)
                (okRep slotAddr v)))))
      rest)
  refine L.pure_sepConj_intro_left ⟨hbnd, hnodup, havoid⟩ ?_
  rw [← L.sepConj_assoc]
  refine L.entails_trans (IpmLogic.entails_of_eq (IpmLogic.sepConj_emp _).symm) ?_
  refine IpmLogic.sepConj_mono_right _ ?_
  apply L.sepImp_intro
  rw [L.emp_sepConj]
  exact hpack

/-- Specialized `NicheResultAtG.intro_ok` for `Result<Vec<u8>, E>` (`totalSize = 24`, `tagOff = 8`). -/
theorem NicheResultAtG.intro_ok_vec_ptr {Prop_ E : Type} [L : IpmLogic Prop_]
    {block : BitVec 64 → Nat → Prop_}
    {errEntries : List (NicheTagEntryG Prop_ E)}
    {slotAddr : BitVec 64} {bs : List (BitVec 8)} {cap : Nat}
    (hnodup : (errEntries.map (·.2.1)).Nodup)
    (herrs_nonpos : ∀ t ∈ errEntries.map (·.2.1), t = 0#64 ∨ t.msb = true) :
    L.Entails (RustVecAtG block slotAddr bs cap)
      (NicheResultAtG 24 8 (RustVecAnyCapAtG block) errEntries slotAddr (.ok bs)) := by
  unfold RustVecAtG RustVecAtPtrG
  apply L.sepExistsT_elim; intro ptr
  refine L.entails_trans
    (IpmLogic.sepConj_mono_right _ (L.assert_pure_left RustVecBufOwnG.pure_facts)) ?_
  rw [IpmLogic.sepConj_left_comm _ (L.pure _)]
  apply L.pure_sepConj_elim_left
  intro hfacts
  have hne0 : ptr ≠ 0#64 := hfacts.2.1
  have hlt63 : ptr.toNat < 2 ^ 63 := hfacts.2.2.2.1
  have havoid : ptr ∉ errEntries.map (·.2.1) := by
    intro hmem
    rcases herrs_nonpos ptr hmem with rfl | hmsb
    · exact hne0 rfl
    · rw [ptr_msb_eq_false hlt63] at hmsb
      cases hmsb
  rw [ptsTo_rustVecBytes_splitG]
  let rest : Prop_ :=
    L.sepConj (L.ptsTo slotAddr .full (AsmCore.leBytes64 (BitVec.ofNat 64 cap)))
      (L.sepConj (L.ptsTo (slotAddr + 16#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 bs.length)))
        (RustVecBufOwnG block cap ptr bs))
  have hperm :
      L.sepConj
        (L.sepConj (L.ptsTo slotAddr .full (AsmCore.leBytes64 (BitVec.ofNat 64 cap)))
          (L.sepConj (L.ptsTo (slotAddr + 8#64) .full (AsmCore.leBytes64 ptr))
            (L.ptsTo (slotAddr + 16#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 bs.length)))))
        (RustVecBufOwnG block cap ptr bs) =
      L.sepConj (L.ptsTo (slotAddr + 8#64) .full (AsmCore.leBytes64 ptr)) rest := by
    dsimp only [rest]
    rw [L.sepConj_assoc, L.sepConj_assoc,
        IpmLogic.sepConj_left_comm (L.ptsTo slotAddr .full (AsmCore.leBytes64 (BitVec.ofNat 64 cap)))]
  rw [hperm]
  refine NicheResultAtG.intro_ok (by decide) hnodup havoid ?_
  rw [← hperm]
  unfold RustVecAnyCapAtG RustVecAtG RustVecAtPtrG
  rw [← ptsTo_rustVecBytes_splitG]
  exact L.entails_trans
    (L.sepExistsT_intro (fun p =>
      L.sepConj (L.ptsTo slotAddr .full (rustVecBytes cap p bs.length))
        (RustVecBufOwnG block cap p bs)) ptr)
    (L.sepExistsT_intro (fun c => L.sepExistsT fun p =>
      L.sepConj (L.ptsTo slotAddr .full (rustVecBytes c p bs.length))
        (RustVecBufOwnG block c p bs)) cap)

/-- Construct `NicheResultAtG ... (.error e)` from entry `idx` in `errEntries`. -/
theorem NicheResultAtG.intro_err {Prop_ E T : Type} [L : IpmLogic Prop_]
    {totalSize tagOff : Nat} {okRep : BitVec 64 → T → Prop_}
    {errEntries : List (NicheTagEntryG Prop_ E)}
    {slotAddr : BitVec 64} (idx : Fin errEntries.length)
    (hbnd : tagOff + 8 ≤ totalSize)
    (hnodup : (errEntries.map (·.2.1)).Nodup) :
    L.Entails
      (L.sepConj (L.ptsTo (slotAddr + BitVec.ofNat 64 tagOff) .full (AsmCore.leBytes64 errEntries[idx].2.1))
        (errEntries[idx].2.2 slotAddr))
      (NicheResultAtG totalSize tagOff okRep errEntries slotAddr (.error errEntries[idx].1)) := by
  unfold NicheResultAtG
  refine L.entails_trans ?_
    (L.sepExistsT_intro
      (fun i : Fin errEntries.length =>
        let entry := errEntries[i]
        L.sepConj
          (L.pure (tagOff + 8 ≤ totalSize ∧ (errEntries.map (·.2.1)).Nodup ∧
            entry.1 = errEntries[idx].1))
          (L.sepConj (L.ptsTo (slotAddr + BitVec.ofNat 64 tagOff) .full (AsmCore.leBytes64 entry.2.1))
            (entry.2.2 slotAddr)))
      idx)
  exact L.pure_sepConj_intro_left ⟨hbnd, hnodup, rfl⟩ (L.entails_refl _)

/-- Extract the 64-bit discriminant/niche word `tag` at `slotAddr + tagOff` from `NicheResultAtG`. -/
theorem extract_tag_u64G {Prop_ E T : Type} [L : IpmLogic Prop_]
    {totalSize tagOff : Nat} {okRep : BitVec 64 → T → Prop_}
    {errEntries : List (NicheTagEntryG Prop_ E)}
    {slotAddr : BitVec 64} {res : Except E T} :
    L.Entails (NicheResultAtG totalSize tagOff okRep errEntries slotAddr res)
      (L.sepExistsT fun tag =>
        L.sepConj (L.ptsTo (slotAddr + BitVec.ofNat 64 tagOff) .full (AsmCore.leBytes64 tag))
          (NicheResultRestG totalSize tagOff okRep errEntries slotAddr res tag)) := by
  cases res with
  | ok v =>
    unfold NicheResultAtG NicheResultRestG
    apply L.sepExistsT_elim; intro tag
    apply L.sepExistsT_elim; intro rest
    apply L.pure_sepConj_elim_left; intro hpure
    refine L.entails_trans ?_
      (L.sepExistsT_intro
        (fun t =>
          L.sepConj (L.ptsTo (slotAddr + BitVec.ofNat 64 tagOff) .full (AsmCore.leBytes64 t))
            (L.sepExistsT fun r =>
              L.sepConj
                (L.pure (tagOff + 8 ≤ totalSize ∧ (errEntries.map (·.2.1)).Nodup ∧
                  t ∉ errEntries.map (·.2.1)))
                (L.sepConj r
                  (L.sepImp
                    (L.sepConj (L.ptsTo (slotAddr + BitVec.ofNat 64 tagOff) .full (AsmCore.leBytes64 t)) r)
                    (okRep slotAddr v)))))
        tag)
    refine IpmLogic.sepConj_mono_right _ ?_
    exact L.entails_trans
      (L.pure_sepConj_intro_left hpure (L.entails_refl _))
      (L.sepExistsT_intro
        (fun r =>
          L.sepConj
            (L.pure (tagOff + 8 ≤ totalSize ∧ (errEntries.map (·.2.1)).Nodup ∧
              tag ∉ errEntries.map (·.2.1)))
            (L.sepConj r
              (L.sepImp
                (L.sepConj (L.ptsTo (slotAddr + BitVec.ofNat 64 tagOff) .full (AsmCore.leBytes64 tag)) r)
                (okRep slotAddr v))))
        rest)
  | error e =>
    unfold NicheResultAtG NicheResultRestG
    apply L.sepExistsT_elim; intro idx
    apply L.pure_sepConj_elim_left; rintro ⟨hbnd, hnodup, he⟩
    refine L.entails_trans ?_
      (L.sepExistsT_intro
        (fun t =>
          L.sepConj (L.ptsTo (slotAddr + BitVec.ofNat 64 tagOff) .full (AsmCore.leBytes64 t))
            (L.sepExistsT fun (i : Fin errEntries.length) =>
              let entry := errEntries[i]
              L.sepConj
                (L.pure (tagOff + 8 ≤ totalSize ∧ (errEntries.map (·.2.1)).Nodup ∧
                  entry.1 = e ∧ entry.2.1 = t))
                (entry.2.2 slotAddr)))
        errEntries[idx].2.1)
    refine IpmLogic.sepConj_mono_right _ ?_
    exact L.entails_trans
      (L.pure_sepConj_intro_left ⟨hbnd, hnodup, he, rfl⟩ (L.entails_refl _))
      (L.sepExistsT_intro
        (fun i : Fin errEntries.length =>
          let entry := errEntries[i]
          L.sepConj
            (L.pure (tagOff + 8 ≤ totalSize ∧ (errEntries.map (·.2.1)).Nodup ∧
              entry.1 = e ∧ entry.2.1 = errEntries[idx].2.1))
            (entry.2.2 slotAddr))
        idx)

/-- `?`-operator `Ok` dispatch for `NicheResultAtG`. -/
theorem is_ok_of_tag_not_in_errsG {Prop_ E T : Type} [L : IpmLogic Prop_]
    {totalSize tagOff : Nat} {okRep : BitVec 64 → T → Prop_}
    {errEntries : List (NicheTagEntryG Prop_ E)}
    {slotAddr tag : BitVec 64} {res : Except E T}
    (hnot_err : tag ∉ errEntries.map (·.2.1)) :
    L.Entails
      (L.sepConj (L.ptsTo (slotAddr + BitVec.ofNat 64 tagOff) .full (AsmCore.leBytes64 tag))
        (NicheResultRestG totalSize tagOff okRep errEntries slotAddr res tag))
      (L.sepExistsT fun v => L.sepConj (L.pure (res = .ok v)) (okRep slotAddr v)) := by
  cases res with
  | ok v =>
    unfold NicheResultRestG
    rw [L.sepConj_comm]
    apply sepExistsT_elim_leftG; intro rest
    rw [L.sepConj_assoc]
    apply L.pure_sepConj_elim_left; intro _hpure
    have hperm :
        L.sepConj
          (L.sepConj rest
            (L.sepImp
              (L.sepConj (L.ptsTo (slotAddr + BitVec.ofNat 64 tagOff) .full (AsmCore.leBytes64 tag)) rest)
              (okRep slotAddr v)))
          (L.ptsTo (slotAddr + BitVec.ofNat 64 tagOff) .full (AsmCore.leBytes64 tag)) =
        L.sepConj
          (L.sepConj (L.ptsTo (slotAddr + BitVec.ofNat 64 tagOff) .full (AsmCore.leBytes64 tag)) rest)
          (L.sepImp
            (L.sepConj (L.ptsTo (slotAddr + BitVec.ofNat 64 tagOff) .full (AsmCore.leBytes64 tag)) rest)
            (okRep slotAddr v)) := by
      rw [L.sepConj_comm _ (L.ptsTo (slotAddr + BitVec.ofNat 64 tagOff) .full (AsmCore.leBytes64 tag)),
          ← L.sepConj_assoc]
    rw [hperm]
    refine L.entails_trans (IpmLogic.sepImp_mp_symm _ (okRep slotAddr v)) ?_
    exact L.entails_trans
      (L.pure_sepConj_intro_left rfl (L.entails_refl _))
      (L.sepExistsT_intro (fun u => L.sepConj (L.pure (Except.ok v = Except.ok u)) (okRep slotAddr u)) v)
  | error e =>
    dsimp only [NicheResultRestG]
    rw [L.sepConj_comm]
    apply sepExistsT_elim_leftG; intro idx
    rw [L.sepConj_assoc]
    apply L.pure_sepConj_elim_left
    rintro ⟨_hbnd, _hnodup, _he, htag_eq⟩
    exfalso
    apply hnot_err
    rw [← htag_eq]
    exact List.mem_map.mpr ⟨errEntries[idx], List.getElem_mem idx.isLt, rfl⟩

private theorem nodup_map_fin_eq {α β : Type} :
    ∀ {xs : List α} {f : α → β},
      (xs.map f).Nodup → ∀ (i j : Fin xs.length), f xs[i] = f xs[j] → i = j
  | [], _, _, i, _, _ => Fin.elim0 i
  | _ :: _, _, _, ⟨0, _⟩, ⟨0, _⟩, _ => rfl
  | _ :: rest, f, hnodup, ⟨0, _⟩, ⟨j + 1, hj⟩, heq => by
    cases hnodup with
    | cons hnotmem _ =>
      have hj' : j < rest.length := Nat.lt_of_succ_lt_succ hj
      have hmem : f (rest[j]'hj') ∈ rest.map f :=
        List.mem_map.mpr ⟨rest[j]'hj', List.getElem_mem hj', rfl⟩
      exact absurd heq (hnotmem (f (rest[j]'hj')) hmem)
  | _ :: rest, f, hnodup, ⟨i + 1, hi⟩, ⟨0, _⟩, heq => by
    cases hnodup with
    | cons hnotmem _ =>
      have hi' : i < rest.length := Nat.lt_of_succ_lt_succ hi
      have hmem : f (rest[i]'hi') ∈ rest.map f :=
        List.mem_map.mpr ⟨rest[i]'hi', List.getElem_mem hi', rfl⟩
      exact absurd heq.symm (hnotmem (f (rest[i]'hi')) hmem)
  | _ :: rest, f, hnodup, ⟨i + 1, hi⟩, ⟨j + 1, hj⟩, heq => by
    cases hnodup with
    | cons _ htail =>
      have hi' : i < rest.length := Nat.lt_of_succ_lt_succ hi
      have hj' : j < rest.length := Nat.lt_of_succ_lt_succ hj
      have hij : (⟨i, hi'⟩ : Fin rest.length) = ⟨j, hj'⟩ :=
        nodup_map_fin_eq htail ⟨i, hi'⟩ ⟨j, hj'⟩ heq
      have hval : i = j := congrArg Fin.val hij
      exact Fin.ext (congrArg Nat.succ hval)

/-- `?`-operator `Err` dispatch for `NicheResultAtG`. -/
theorem is_err_of_tag_eqG {Prop_ E T : Type} [L : IpmLogic Prop_]
    {totalSize tagOff : Nat} {okRep : BitVec 64 → T → Prop_}
    {errEntries : List (NicheTagEntryG Prop_ E)}
    {slotAddr tag : BitVec 64} {res : Except E T}
    (idx : Fin errEntries.length) (htag : tag = errEntries[idx].2.1) :
    L.Entails
      (L.sepConj (L.ptsTo (slotAddr + BitVec.ofNat 64 tagOff) .full (AsmCore.leBytes64 tag))
        (NicheResultRestG totalSize tagOff okRep errEntries slotAddr res tag))
      (L.sepConj (L.pure (res = .error errEntries[idx].1))
        (L.sepConj
          (L.ptsTo (slotAddr + BitVec.ofNat 64 tagOff) .full (AsmCore.leBytes64 errEntries[idx].2.1))
          (errEntries[idx].2.2 slotAddr))) := by
  cases res with
  | ok v =>
    unfold NicheResultRestG
    rw [L.sepConj_comm]
    apply sepExistsT_elim_leftG; intro rest
    rw [L.sepConj_assoc]
    apply L.pure_sepConj_elim_left
    rintro ⟨_hbnd, _hnodup, havoid⟩
    exfalso
    apply havoid
    rw [htag]
    exact List.mem_map.mpr ⟨errEntries[idx], List.getElem_mem idx.isLt, rfl⟩
  | error e =>
    dsimp only [NicheResultRestG]
    rw [L.sepConj_comm]
    apply sepExistsT_elim_leftG; intro idx'
    rw [L.sepConj_assoc]
    apply L.pure_sepConj_elim_left
    rintro ⟨_hbnd, hnodup, he, htag'⟩
    have hidx_eq : idx' = idx :=
      nodup_map_fin_eq hnodup idx' idx (htag'.trans htag)
    subst hidx_eq
    subst htag
    subst he
    rw [L.sepConj_comm]
    exact L.pure_sepConj_intro_left rfl (L.entails_refl _)

/-- Which register of a 2-word return pair `(r0, r1)` carries the niche discriminant. -/
inductive RegPairSlot where
  | x0
  | x1
  deriving DecidableEq, Repr

/-- Select the niche discriminant word from `(x0, x1)` according to `s`. -/
@[expose] def RegPairSlot.getTag (s : RegPairSlot) (x0 x1 : BitVec 64) : BitVec 64 :=
  match s with
  | .x0 => x0
  | .x1 => x1

/-- Select the payload word opposite the niche discriminant from `(x0, x1)` according to `s`. -/
@[expose] def RegPairSlot.getOther (s : RegPairSlot) (x0 x1 : BitVec 64) : BitVec 64 :=
  match s with
  | .x0 => x1
  | .x1 => x0

/-- Register-returned 2-word `Result<T, E>` in `(x0, x1)` with niche discriminant in `tagSlot`. -/
@[expose, reducible] def NicheResultRegG {Prop_ E T : Type} [L : IpmLogic Prop_]
    (okRegRep : BitVec 64 → BitVec 64 → T → Prop_)
    (errEntries : List (NicheTagEntryG Prop_ E))
    (x0 x1 : BitVec 64) (res : Except E T)
    (tagSlot : RegPairSlot := .x0) : Prop_ :=
  let tag := tagSlot.getTag x0 x1
  let other := tagSlot.getOther x0 x1
  match res with
  | .ok v =>
    L.sepConj (L.pure ((errEntries.map (·.2.1)).Nodup ∧ tag ∉ errEntries.map (·.2.1)))
      (okRegRep x0 x1 v)
  | .error e =>
    L.sepExistsT fun (idx : Fin errEntries.length) =>
      let entry := errEntries[idx]
      L.sepConj (L.pure ((errEntries.map (·.2.1)).Nodup ∧ entry.1 = e ∧ entry.2.1 = tag))
        (entry.2.2 other)

theorem NicheResultRegG.intro_ok {Prop_ E T : Type} [L : IpmLogic Prop_]
    {okRegRep : BitVec 64 → BitVec 64 → T → Prop_}
    {errEntries : List (NicheTagEntryG Prop_ E)}
    {x0 x1 : BitVec 64} {v : T} {tagSlot : RegPairSlot}
    (hnodup : (errEntries.map (·.2.1)).Nodup)
    (havoid : tagSlot.getTag x0 x1 ∉ errEntries.map (·.2.1)) :
    L.Entails (okRegRep x0 x1 v)
      (NicheResultRegG okRegRep errEntries x0 x1 (.ok v) tagSlot) :=
  L.pure_sepConj_intro_left ⟨hnodup, havoid⟩ (L.entails_refl _)

theorem NicheResultRegG.intro_err {Prop_ E T : Type} [L : IpmLogic Prop_]
    {okRegRep : BitVec 64 → BitVec 64 → T → Prop_}
    {errEntries : List (NicheTagEntryG Prop_ E)}
    {x0 x1 : BitVec 64} {tagSlot : RegPairSlot}
    (idx : Fin errEntries.length)
    (hnodup : (errEntries.map (·.2.1)).Nodup)
    (htag : errEntries[idx].2.1 = tagSlot.getTag x0 x1) :
    L.Entails (errEntries[idx].2.2 (tagSlot.getOther x0 x1))
      (NicheResultRegG okRegRep errEntries x0 x1 (.error errEntries[idx].1) tagSlot) := by
  unfold NicheResultRegG
  exact L.entails_trans
    (L.pure_sepConj_intro_left ⟨hnodup, rfl, htag⟩ (L.entails_refl _))
    (L.sepExistsT_intro
      (fun i : Fin errEntries.length =>
        let entry := errEntries[i]
        L.sepConj
          (L.pure ((errEntries.map (·.2.1)).Nodup ∧ entry.1 = errEntries[idx].1 ∧
            entry.2.1 = tagSlot.getTag x0 x1))
          (entry.2.2 (tagSlot.getOther x0 x1)))
      idx)

theorem NicheResultRegG.is_ok_of_tag_not_in_errs {Prop_ E T : Type} [L : IpmLogic Prop_]
    {okRegRep : BitVec 64 → BitVec 64 → T → Prop_}
    {errEntries : List (NicheTagEntryG Prop_ E)}
    {x0 x1 : BitVec 64} {res : Except E T} {tagSlot : RegPairSlot}
    (hnot_err : tagSlot.getTag x0 x1 ∉ errEntries.map (·.2.1)) :
    L.Entails (NicheResultRegG okRegRep errEntries x0 x1 res tagSlot)
      (L.sepExistsT fun v => L.sepConj (L.pure (res = .ok v)) (okRegRep x0 x1 v)) := by
  cases res with
  | ok v =>
    unfold NicheResultRegG
    apply L.pure_sepConj_elim_left; intro _
    exact L.entails_trans
      (L.pure_sepConj_intro_left rfl (L.entails_refl _))
      (L.sepExistsT_intro (fun u => L.sepConj (L.pure (Except.ok v = Except.ok u)) (okRegRep x0 x1 u)) v)
  | error e =>
    unfold NicheResultRegG
    apply L.sepExistsT_elim; intro idx
    apply L.pure_sepConj_elim_left; rintro ⟨_, _, htag⟩
    exfalso
    apply hnot_err
    rw [← htag]
    exact List.mem_map.mpr ⟨errEntries[idx], List.getElem_mem idx.isLt, rfl⟩

theorem NicheResultRegG.is_err_of_tag_eq {Prop_ E T : Type} [L : IpmLogic Prop_]
    {okRegRep : BitVec 64 → BitVec 64 → T → Prop_}
    {errEntries : List (NicheTagEntryG Prop_ E)}
    {x0 x1 : BitVec 64} {res : Except E T} {tagSlot : RegPairSlot}
    (idx : Fin errEntries.length)
    (htag : tagSlot.getTag x0 x1 = errEntries[idx].2.1) :
    L.Entails (NicheResultRegG okRegRep errEntries x0 x1 res tagSlot)
      (L.sepConj (L.pure (res = .error errEntries[idx].1))
        (errEntries[idx].2.2 (tagSlot.getOther x0 x1))) := by
  cases res with
  | ok v =>
    unfold NicheResultRegG
    apply L.pure_sepConj_elim_left; rintro ⟨_, havoid⟩
    exfalso
    apply havoid
    rw [htag]
    exact List.mem_map.mpr ⟨errEntries[idx], List.getElem_mem idx.isLt, rfl⟩
  | error e =>
    unfold NicheResultRegG
    apply L.sepExistsT_elim; intro idx'
    apply L.pure_sepConj_elim_left; rintro ⟨hnodup, he, htag'⟩
    have hidx_eq : idx' = idx :=
      nodup_map_fin_eq hnodup idx' idx (htag'.trans htag)
    subst hidx_eq
    subst he
    exact L.pure_sepConj_intro_left rfl (L.entails_refl _)

/-! ## 5. `SretSlotOwnG` (`SretOwnG`) & Generic `CAbiArch` `drop_in_place` Contracts -/

/-- Architecture-neutral ownership of a `size`-byte indirect-result (`sret`) or stack-local Rust
    slot at `addr`: `none` is `ptsToUninit addr size`, `some x` is `rep addr x`. -/
@[expose, reducible] def SretSlotOwnG {Prop_ α : Type} [L : IpmLogic Prop_]
    (addr : BitVec 64) (size : Nat) (rep : BitVec 64 → α → Prop_) : Option α → Prop_
  | none => L.ptsToUninit addr size
  | some x => rep addr x

/-- Alias for `SretSlotOwnG`. -/
abbrev SretOwnG := @SretSlotOwnG

@[simp]
theorem SretSlotOwnG_none {Prop_ α : Type} [L : IpmLogic Prop_]
    (addr : BitVec 64) (size : Nat) (rep : BitVec 64 → α → Prop_) :
    SretSlotOwnG addr size rep none = L.ptsToUninit addr size := rfl

@[simp]
theorem SretSlotOwnG_some {Prop_ α : Type} [L : IpmLogic Prop_]
    (addr : BitVec 64) (size : Nat) (rep : BitVec 64 → α → Prop_) (x : α) :
    SretSlotOwnG addr size rep (some x) = rep addr x := rfl

/-- Architecture-neutral `CAbiArch` contract for `core::ptr::drop_in_place<T>` (`a0 = slotAddr`):
    consumes `liveRep slotAddr ∗ heapPre` and returns `ptsToUninit slotAddr size ∗ heapPost`. -/
@[expose, reducible] def dropInPlaceCallSpecG {Prop_ : Type} (A : CAbiArch Prop_)
    (size : Nat) (liveRep : BitVec 64 → Prop_) (heapPre heapPost : Prop_)
    (stackNeed : Nat := 0) : GenericCallSpec A.CallSig Prop_ :=
  let L := A.logic
  A.fn1_void stackNeed
    (fun slotAddr => L.sepConj (liveRep slotAddr) heapPre)
    (fun slotAddr => L.sepConj (L.ptsToUninit slotAddr size) heapPost)

/-- Architecture-neutral `CAbiArch` contract for trivial no-drop types (`heapPre = emp`, `heapPost = emp`). -/
@[expose, reducible] def drop_noop_callSpecG {Prop_ : Type} (A : CAbiArch Prop_)
    (size : Nat) (liveRep : BitVec 64 → Prop_) (stackNeed : Nat := 0) :
    GenericCallSpec A.CallSig Prop_ :=
  dropInPlaceCallSpecG A size liveRep A.logic.emp A.logic.emp stackNeed

/-- Architecture-neutral `CAbiArch` contract for `drop_in_place<Option<Vec<u8>>>` over
    `NicheOptionVecPtrAtG`. -/
@[expose, reducible] def drop_option_vec_callSpecG {Prop_ : Type} (A : CAbiArch Prop_)
    (heapInv : Prop_) (block : BitVec 64 → Nat → Prop_)
    (opt : Option (List (BitVec 8))) (stackNeed : Nat := 0) :
    GenericCallSpec A.CallSig Prop_ :=
  dropInPlaceCallSpecG A 24
    (fun addr => @NicheOptionVecPtrAtG Prop_ A.logic block addr opt)
    heapInv heapInv stackNeed

end AtomSep.ABI.Rust
