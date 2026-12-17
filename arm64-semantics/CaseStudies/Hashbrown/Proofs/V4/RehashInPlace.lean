/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.V4.WithCapacity
public import CaseStudies.Hashbrown.Proofs.Pure.ControlGroup
public import CaseStudies.Hashbrown.Proofs.Pure.SwissTable

/-!
# Shared Bucket-Slot Focus Helpers & `reserve_rehash` Contract (`CaseStudies.Hashbrown.Proofs.V4.RehashInPlace`)

Provides reusable bucket-slot focus/unfocus spatial lemmas (`TableBucketsHole`, `TableBucketsHole2`,
`TableOptSlotsOwn`, `tableBucketsOwn_focus`, `tableOptSlotsOwn_focus`, `tableOptSlotsOwn_focus2`),
bit-reversal/CLZ bridges, and the shared `reserveRehashOneSpec` AAPCS64 contract consumed by
`CaseStudies.Hashbrown.Proofs.V4.Insert` and `CaseStudies.Hashbrown.Proofs.V4.ReserveRehashTop`.
-/

set_option autoImplicit false

public section

namespace CaseStudies.Hashbrown.Proofs.V4

open CaseStudies.Hashbrown

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries VerifiedLibraries.Mallocng
open VerifiedLibraries.RustStd

/-! ## 1. Bit-Reversal & Count-Leading-Zeros Bridges -/

@[simp] theorem reverseBits64_eq_rbit64 (bv : BitVec 64) :
    Arm64.reverseBits bv = Pure.rbit64 bv := rfl

private theorem countLeadingZeros_loop_eq_clz64 (bv : BitVec 64) (k : Nat) :
    Arm64.countLeadingZeros.loop bv k = Pure.clz64.loop bv k := by
  induction k with
  | zero => rfl
  | succ k' ih =>
    unfold Arm64.countLeadingZeros.loop Pure.clz64.loop
    split
    · rfl
    · exact ih

@[simp] theorem countLeadingZeros64_eq_clz64 (bv : BitVec 64) :
    Arm64.countLeadingZeros bv = Pure.clz64 bv :=
  countLeadingZeros_loop_eq_clz64 bv 64

/-! ## 2. Bucket-Slot Single-Hole & Two-Hole Focus Helpers -/

/-- Single-bucket context hole in `TableBucketsPrefixOwn ctrl entries n`. -/
@[expose] def TableBucketsHole (ctrl : BitVec 64) (entries : List Pure.BucketEntry) (idx : Nat) :
    Nat → SepProp
  | 0 => emp
  | n + 1 =>
    if n = idx then
      TableBucketsPrefixOwn ctrl entries n
    else
      TableBucketsHole ctrl entries idx n ∗
      BucketSlotOwn (bucketSlotAddr ctrl n) (entries[n]?.getD .empty)

private theorem tableBucketsPrefixOwn_congr (ctrl : BitVec 64)
    {e₁ e₂ : List Pure.BucketEntry} (n : Nat)
    (h : ∀ i : Nat, i < n → e₁[i]? = e₂[i]?) :
    TableBucketsPrefixOwn ctrl e₁ n = TableBucketsPrefixOwn ctrl e₂ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold TableBucketsPrefixOwn
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

private theorem getElem?_set_eq_local {α : Type}
    (xs : List α) (idx j : Nat) (v : α) (h : idx < xs.length) :
    (xs.set idx v)[j]? = if idx = j then some v else xs[j]? := by
  induction xs generalizing idx j with
  | nil => simp at h
  | cons x xs ih =>
    cases idx with
    | zero =>
      cases j with
      | zero => rfl
      | succ j => simp
    | succ idx =>
      cases j with
      | zero => simp
      | succ j =>
        simp only [List.length_cons] at h
        have hrec := ih idx j (by omega)
        simp only [List.set_cons_succ, List.getElem?_cons_succ, hrec]
        by_cases heq : idx = j <;> simp [heq]

private theorem tableBucketsPrefixOwn_focus_set (ctrl : BitVec 64)
    (entries : List Pure.BucketEntry) {idx : Nat} (hidx_len : idx < entries.length)
    (e' : Pure.BucketEntry) (n : Nat) (h : idx < n) :
    TableBucketsPrefixOwn ctrl entries n =
      (BucketSlotOwn (bucketSlotAddr ctrl idx) (entries[idx]'hidx_len) ∗
        TableBucketsHole ctrl entries idx n) ∧
    (BucketSlotOwn (bucketSlotAddr ctrl idx) e' ∗
      TableBucketsHole ctrl entries idx n) =
      TableBucketsPrefixOwn ctrl (entries.set idx e') n := by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold TableBucketsPrefixOwn TableBucketsHole
    by_cases heq : n = idx
    · subst heq
      have hget : entries[n]? = some (entries[n]'hidx_len) := List.getElem?_eq_getElem hidx_len
      have hset_n : (entries.set n e')[n]? = some e' := by
        rw [getElem?_set_eq_local entries n n e' hidx_len]; simp
      have hpref :
          TableBucketsPrefixOwn ctrl entries n =
            TableBucketsPrefixOwn ctrl (entries.set n e') n :=
        tableBucketsPrefixOwn_congr ctrl n fun i hi => by
          rw [getElem?_set_eq_local entries n i e' hidx_len]
          have hne : n ≠ i := by omega
          simp [hne]
      simp only [↓reduceIte, hget, hset_n, Option.getD]
      exact ⟨by sep_perm, by rw [hpref]; sep_perm⟩
    · have hrec := ih (by omega)
      have hset_n : (entries.set idx e')[n]? = entries[n]? := by
        rw [getElem?_set_eq_local entries idx n e' hidx_len]
        have hne : idx ≠ n := fun h' => heq h'.symm
        simp [hne]
      simp only [heq, ↓reduceIte, hset_n]
      exact ⟨by rw [hrec.1]; sep_perm, by rw [← hrec.2]; sep_perm⟩

theorem tableBucketsOwn_focus (ctrl : BitVec 64) (entries : List Pure.BucketEntry)
    {idx : Nat} (hidx : idx < entries.length) :
    TableBucketsOwn ctrl entries =
      (BucketSlotOwn (bucketSlotAddr ctrl idx) (entries[idx]'hidx) ∗
        TableBucketsHole ctrl entries idx entries.length) :=
  (tableBucketsPrefixOwn_focus_set ctrl entries hidx .empty entries.length hidx).1

theorem tableBucketsOwn_unfocus (ctrl : BitVec 64) (entries : List Pure.BucketEntry)
    {idx : Nat} (hidx : idx < entries.length) (e' : Pure.BucketEntry) :
    (BucketSlotOwn (bucketSlotAddr ctrl idx) e' ∗
      TableBucketsHole ctrl entries idx entries.length) =
      TableBucketsOwn ctrl (entries.set idx e') := by
  unfold TableBucketsOwn
  rw [List.length_set]
  exact (tableBucketsPrefixOwn_focus_set ctrl entries hidx e' entries.length hidx).2

/-- Two-bucket context hole in `TableBucketsPrefixOwn ctrl entries n` (`i ≠ j`). -/
@[expose] def TableBucketsHole2 (ctrl : BitVec 64) (entries : List Pure.BucketEntry) (i j : Nat) :
    Nat → SepProp
  | 0 => emp
  | n + 1 =>
    if n = i ∨ n = j then
      TableBucketsHole2 ctrl entries i j n
    else
      TableBucketsHole2 ctrl entries i j n ∗
      BucketSlotOwn (bucketSlotAddr ctrl n) (entries[n]?.getD .empty)

private theorem tableBucketsPrefixOwn_focus2_aux (ctrl : BitVec 64)
    (entries : List Pure.BucketEntry) {i j : Nat}
    (hi : i < entries.length) (hj : j < entries.length) (hne : i ≠ j)
    (ei' ej' : Pure.BucketEntry) (n : Nat) :
    TableBucketsPrefixOwn ctrl entries n =
      ((if i < n then BucketSlotOwn (bucketSlotAddr ctrl i) (entries[i]'hi) else emp) ∗
        (if j < n then BucketSlotOwn (bucketSlotAddr ctrl j) (entries[j]'hj) else emp) ∗
        TableBucketsHole2 ctrl entries i j n) ∧
    ((if i < n then BucketSlotOwn (bucketSlotAddr ctrl i) ei' else emp) ∗
      (if j < n then BucketSlotOwn (bucketSlotAddr ctrl j) ej' else emp) ∗
      TableBucketsHole2 ctrl entries i j n) =
      TableBucketsPrefixOwn ctrl ((entries.set i ei').set j ej') n := by
  induction n with
  | zero =>
    simp [TableBucketsPrefixOwn, TableBucketsHole2]
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    unfold TableBucketsPrefixOwn TableBucketsHole2
    by_cases hni : n = i
    · subst hni
      have hnj : n ≠ j := hne
      have hlt_n : ¬ (n < n) := Nat.lt_irrefl n
      have hlt_n1 : n < n + 1 := Nat.lt_succ_self n
      have hj_iff : (j < n + 1) ↔ (j < n) := ⟨fun h => by omega, fun h => by omega⟩
      have hget_i : entries[n]? = some (entries[n]'hi) := List.getElem?_eq_getElem hi
      have hset_i : ((entries.set n ei').set j ej')[n]? = some ei' := by
        rw [getElem?_set_eq_local (entries.set n ei') j n ej' (by simp [hj]),
            getElem?_set_eq_local entries n n ei' hi]
        have hjn : j ≠ n := fun h => hnj h.symm
        simp [hjn]
      simp only [true_or, ↓reduceIte, hget_i, hset_i, Option.getD, hlt_n1, hj_iff]
      simp only [hlt_n, ↓reduceIte] at ih1 ih2
      exact ⟨by rw [ih1]; simp only [emp_sepConj]; sep_perm,
             by rw [← ih2]; simp only [emp_sepConj]; sep_perm⟩
    · by_cases hnj : n = j
      · subst hnj
        have hlt_n : ¬ (n < n) := Nat.lt_irrefl n
        have hlt_n1 : n < n + 1 := Nat.lt_succ_self n
        have hi_iff : (i < n + 1) ↔ (i < n) := ⟨fun h => by omega, fun h => by omega⟩
        have hget_j : entries[n]? = some (entries[n]'hj) := List.getElem?_eq_getElem hj
        have hset_j : ((entries.set i ei').set n ej')[n]? = some ej' := by
          rw [getElem?_set_eq_local (entries.set i ei') n n ej' (by simp [hj])]
          simp
        simp only [or_true, ↓reduceIte, hget_j, hset_j, Option.getD, hlt_n1, hi_iff]
        simp only [hlt_n, ↓reduceIte] at ih1 ih2
        exact ⟨by rw [ih1]; simp only [emp_sepConj]; sep_perm,
               by rw [← ih2]; simp only [emp_sepConj]; sep_perm⟩
      · have h_or : ¬ (n = i ∨ n = j) := by rintro (h | h); exact hni h; exact hnj h
        have hi_iff : (i < n + 1) ↔ (i < n) := ⟨fun h => by omega, fun h => by omega⟩
        have hj_iff : (j < n + 1) ↔ (j < n) := ⟨fun h => by omega, fun h => by omega⟩
        have hset_n : ((entries.set i ei').set j ej')[n]? = entries[n]? := by
          rw [getElem?_set_eq_local (entries.set i ei') j n ej' (by simp [hj]),
              getElem?_set_eq_local entries i n ei' hi]
          have hjn : j ≠ n := fun h => hnj h.symm
          have hin : i ≠ n := fun h => hni h.symm
          simp [hjn, hin]
        simp only [h_or, ↓reduceIte, hset_n, hi_iff, hj_iff]
        exact ⟨by rw [ih1]; sep_perm, by rw [← ih2]; sep_perm⟩

theorem tableBucketsOwn_focus2 (ctrl : BitVec 64) (entries : List Pure.BucketEntry)
    {i j : Nat} (hi : i < entries.length) (hj : j < entries.length) (hne : i ≠ j) :
    TableBucketsOwn ctrl entries =
      (BucketSlotOwn (bucketSlotAddr ctrl i) (entries[i]'hi) ∗
        BucketSlotOwn (bucketSlotAddr ctrl j) (entries[j]'hj) ∗
        TableBucketsHole2 ctrl entries i j entries.length) := by
  have h := (tableBucketsPrefixOwn_focus2_aux ctrl entries hi hj hne .empty .empty entries.length).1
  simp only [hi, hj, ↓reduceIte] at h
  exact h

theorem tableBucketsOwn_unfocus2 (ctrl : BitVec 64) (entries : List Pure.BucketEntry)
    {i j : Nat} (hi : i < entries.length) (hj : j < entries.length) (hne : i ≠ j)
    (ei' ej' : Pure.BucketEntry) :
    (BucketSlotOwn (bucketSlotAddr ctrl i) ei' ∗
      BucketSlotOwn (bucketSlotAddr ctrl j) ej' ∗
      TableBucketsHole2 ctrl entries i j entries.length) =
      TableBucketsOwn ctrl ((entries.set i ei').set j ej') := by
  unfold TableBucketsOwn
  simp only [List.length_set]
  have h := (tableBucketsPrefixOwn_focus2_aux ctrl entries hi hj hne ei' ej' entries.length).2
  simp only [hi, hj, ↓reduceIte] at h
  exact h

/-! ## 3. Physical Optional-Slot Ownership (`TableOptSlotsOwn`) -/

/-- Map physical `Option (key, val)` slot state (`RehashInPlaceInv`'s `slots`) to `BucketEntry`. -/
@[expose] def optToBucketEntry : Option (BitVec 64 × BitVec 64) → Pure.BucketEntry
  | some (k, v) => .full k v
  | none => .empty

/-- Physical bucket-array ownership parameterized directly by `slots : List (Option (k, v))`. -/
@[expose] def TableOptSlotsOwn (ctrl : BitVec 64) (slots : List (Option (BitVec 64 × BitVec 64))) :
    SepProp :=
  TableBucketsOwn ctrl (slots.map optToBucketEntry)

private theorem bucketSlotOwn_optToBucketEntry_kv (addr : BitVec 64) (e : Pure.BucketEntry) :
    BucketSlotOwn addr (optToBucketEntry e.kv?) = BucketSlotOwn addr e := by
  cases e <;> rfl

theorem tableBucketsOwn_eq_optSlotsOwn (ctrl : BitVec 64) (entries : List Pure.BucketEntry) :
    TableBucketsOwn ctrl entries = TableOptSlotsOwn ctrl (entries.map Pure.BucketEntry.kv?) := by
  unfold TableOptSlotsOwn TableBucketsOwn
  rw [List.length_map, List.length_map]
  suffices ∀ n : Nat, n ≤ entries.length →
      TableBucketsPrefixOwn ctrl entries n =
        TableBucketsPrefixOwn ctrl ((entries.map Pure.BucketEntry.kv?).map optToBucketEntry) n from
    this entries.length (Nat.le_refl _)
  intro n hn
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold TableBucketsPrefixOwn
    rw [ih (by omega)]
    have hm : m < entries.length := by omega
    have hget_rhs :
        ((entries.map Pure.BucketEntry.kv?).map optToBucketEntry)[m]? =
          some (optToBucketEntry (entries[m]'hm).kv?) := by
      simp only [List.getElem?_map, List.getElem?_eq_getElem hm, Option.map]
    simp only [List.getElem?_eq_getElem hm, hget_rhs, Option.getD]
    rw [bucketSlotOwn_optToBucketEntry_kv]

private theorem map_optToBucketEntry_kv_of_no_deleted
    (entries : List Pure.BucketEntry)
    (h : entries.countP Pure.BucketEntry.isDeleted = 0) :
    (entries.map Pure.BucketEntry.kv?).map optToBucketEntry = entries := by
  induction entries with
  | nil => rfl
  | cons e es ih =>
    simp only [List.countP_cons] at h
    cases e with
    | empty =>
      simp only [Pure.BucketEntry.isDeleted, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
      simp [Pure.BucketEntry.kv?, optToBucketEntry, ih h]
    | deleted =>
      simp [Pure.BucketEntry.isDeleted] at h
    | full k v =>
      simp only [Pure.BucketEntry.isDeleted, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
      simp [Pure.BucketEntry.kv?, optToBucketEntry, ih h]

theorem optSlotsOwn_eq_tableBucketsOwn_of_no_deleted (ctrl : BitVec 64)
    {ctrlEntries : List Pure.BucketEntry} {slots : List (Option (BitVec 64 × BitVec 64))}
    (hslots : slots = ctrlEntries.map Pure.BucketEntry.kv?)
    (hdel0 : ctrlEntries.countP Pure.BucketEntry.isDeleted = 0) :
    TableOptSlotsOwn ctrl slots = TableBucketsOwn ctrl ctrlEntries := by
  subst hslots
  unfold TableOptSlotsOwn
  rw [map_optToBucketEntry_kv_of_no_deleted ctrlEntries hdel0]

theorem tableOptSlotsOwn_focus (ctrl : BitVec 64)
    (slots : List (Option (BitVec 64 × BitVec 64))) {idx : Nat} (hidx : idx < slots.length) :
    TableOptSlotsOwn ctrl slots =
      (BucketSlotOwn (bucketSlotAddr ctrl idx) (optToBucketEntry (slots[idx]'hidx)) ∗
        TableBucketsHole ctrl (slots.map optToBucketEntry) idx slots.length) := by
  unfold TableOptSlotsOwn
  have hidx_m : idx < (slots.map optToBucketEntry).length := by simp [hidx]
  have h := tableBucketsOwn_focus ctrl (slots.map optToBucketEntry) hidx_m
  simp only [List.length_map, List.getElem_map] at h
  exact h

theorem tableOptSlotsOwn_unfocus (ctrl : BitVec 64)
    (slots : List (Option (BitVec 64 × BitVec 64))) {idx : Nat} (hidx : idx < slots.length)
    (s' : Option (BitVec 64 × BitVec 64)) :
    (BucketSlotOwn (bucketSlotAddr ctrl idx) (optToBucketEntry s') ∗
      TableBucketsHole ctrl (slots.map optToBucketEntry) idx slots.length) =
      TableOptSlotsOwn ctrl (slots.set idx s') := by
  unfold TableOptSlotsOwn
  have hidx_m : idx < (slots.map optToBucketEntry).length := by simp [hidx]
  have h := tableBucketsOwn_unfocus ctrl (slots.map optToBucketEntry) hidx_m (optToBucketEntry s')
  simp only [List.length_map] at h
  rw [h, List.map_set]

theorem tableOptSlotsOwn_focus2 (ctrl : BitVec 64)
    (slots : List (Option (BitVec 64 × BitVec 64))) {i j : Nat}
    (hi : i < slots.length) (hj : j < slots.length) (hne : i ≠ j) :
    TableOptSlotsOwn ctrl slots =
      (BucketSlotOwn (bucketSlotAddr ctrl i) (optToBucketEntry (slots[i]'hi)) ∗
        BucketSlotOwn (bucketSlotAddr ctrl j) (optToBucketEntry (slots[j]'hj)) ∗
        TableBucketsHole2 ctrl (slots.map optToBucketEntry) i j slots.length) := by
  unfold TableOptSlotsOwn
  have hi_m : i < (slots.map optToBucketEntry).length := by simp [hi]
  have hj_m : j < (slots.map optToBucketEntry).length := by simp [hj]
  have h := tableBucketsOwn_focus2 ctrl (slots.map optToBucketEntry) hi_m hj_m hne
  simp only [List.length_map, List.getElem_map] at h
  exact h

theorem tableOptSlotsOwn_unfocus2 (ctrl : BitVec 64)
    (slots : List (Option (BitVec 64 × BitVec 64))) {i j : Nat}
    (hi : i < slots.length) (hj : j < slots.length) (hne : i ≠ j)
    (si' sj' : Option (BitVec 64 × BitVec 64)) :
    (BucketSlotOwn (bucketSlotAddr ctrl i) (optToBucketEntry si') ∗
      BucketSlotOwn (bucketSlotAddr ctrl j) (optToBucketEntry sj') ∗
      TableBucketsHole2 ctrl (slots.map optToBucketEntry) i j slots.length) =
      TableOptSlotsOwn ctrl ((slots.set i si').set j sj') := by
  unfold TableOptSlotsOwn
  have hi_m : i < (slots.map optToBucketEntry).length := by simp [hi]
  have hj_m : j < (slots.map optToBucketEntry).length := by simp [hj]
  have h := tableBucketsOwn_unfocus2 ctrl (slots.map optToBucketEntry) hi_m hj_m hne
    (optToBucketEntry si') (optToBucketEntry sj')
  simp only [List.length_map] at h
  rw [h, List.map_set, List.map_set]

/-! ## 4. Shared `reserve_rehash(mapPtr, 1, _, 1)` ABI Specification (`reserveRehashOneSpec`) -/

/-- AAPCS64 contract for `RawTable::reserve_rehash(mapPtr, additional=1, _, Fallibility::Infallible=1)`
    called by `hashbrown_insert` when `growthLeft = 0` (`0x225e48`):
    transitions `U64MapOwn` (`entries = []` or `countP isFull + countP isDeleted = fullCapacity`)
    to an allocated, tombstone-free table `(entries₁, h₁)` refining `m` with `entries₁ ≠ []` and
    `0 < h₁.growthLeft.toNat`, updating `pool`'s `liveUsed` and `liveTableCount`. -/
@[expose] def reserveRehashOneSpec (pool : Nat → Nat → Nat → Bool → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (mapPtr k : BitVec 64) (entries : List Pure.BucketEntry) (m : CliMap)
    (netBudget liveUsed : Nat) (sc : Bool) (mallocStackNeed freeStackNeed : Nat) : AbiSpec where
  stackNeed := 192 + Nat.max mallocStackNeed freeStackNeed
  pre := fun rb =>
    ⌜rb.x0 = mapPtr ∧
      rb.x1 = 1#64 ∧
      rb.x3 = 1#64 ∧
      (entries = [] ∨
        entries.countP Pure.BucketEntry.isFull + entries.countP Pure.BucketEntry.isDeleted =
          Pure.fullCapacity entries.length) ∧
      InsertBudgetOk entries k m netBudget liveUsed⌝ ∗
    U64MapOwn block mapPtr entries m ∗
    pool netBudget liveUsed (liveTableCount entries) sc
  post := fun _ _ =>
    ∃ₛ (entries₁ : List Pure.BucketEntry) (h₁ : RawMapHdr),
      ⌜entries₁ ≠ [] ∧
        0 < h₁.growthLeft.toNat ∧
        entries₁.countP Pure.BucketEntry.isDeleted = 0 ∧
        liveUsed - liveTableCost entries + liveTableCost entries₁ ≤ netBudget ∧
        mapPtr ≠ 0#64 ∧
        mapPtr.toNat % 8 = 0 ∧
        mapPtr.toNat + 32 ≤ 2 ^ 64 ∧
        Pure.SwissTableInv entries₁ h₁.growthLeft.toNat h₁.items.toNat ∧
        Pure.RefinesAssocMap entries₁ m⌝ ∗
      rawMapHdrOwn mapPtr .full h₁ ∗
      TableBackingOwn block h₁ entries₁ ∗
      pool netBudget (liveUsed - liveTableCost entries + liveTableCost entries₁)
        (liveTableCount entries₁) sc

#derive_abi_frames reserveRehashOneSpec

end CaseStudies.Hashbrown.Proofs.V4

end
