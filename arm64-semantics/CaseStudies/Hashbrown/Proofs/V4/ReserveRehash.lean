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
public import CaseStudies.Hashbrown.Proofs.V4.RehashInPlace

/-!
# Pure Invariants, Hardware Arithmetic, & Spatial Helpers for `RawTable::reserve_rehash`

Provides the pure `ResizeScanInv` migration invariant, hardware capacity/mask arithmetic,
mirror-control and SIMD byte-mask helpers, and spatial table-backing/bucket helpers consumed by
the ProofLib V4 machine-code proof in `CaseStudies.Hashbrown.Proofs.V4.ReserveRehashTop`.
-/

set_option autoImplicit false

public section

namespace CaseStudies.Hashbrown.Proofs.V4

open CaseStudies.Hashbrown

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries VerifiedLibraries.Mallocng
open VerifiedLibraries.RustStd

/-! ## 1. Pure Group Masks & `ResizeScanInv` Partition / Step Lemmas -/

/-- 8-bit mask of special (`TAG_EMPTY` or `TAG_DELETED`, bit 7 = 1) lanes in the 8-byte control
    group starting at `pos`. -/
@[expose] def rrGroupSpecialMask (ctrlEntries : List Pure.BucketEntry) (pos : Nat) : BitVec 8 :=
  Pure.packMask8 (fun l => (Pure.groupLaneByte ctrlEntries pos l).getLsbD 7)

/-- 8-bit mask of `.full` (bit 7 = 0) lanes in the 8-byte control group starting at `pos`. -/
@[expose] def rrGroupFullMask (ctrlEntries : List Pure.BucketEntry) (pos : Nat) : BitVec 8 :=
  Pure.packMask8 (fun l => !(Pure.groupLaneByte ctrlEntries pos l).getLsbD 7)

/-- Whether bucket `i` of old `entries` is a `.full` bucket not yet copied at scan position
    `(base, m8)`. -/
@[expose] def resizePending (entries : List Pure.BucketEntry) (base : Nat) (m8 : BitVec 8)
    (i : Nat) : Bool :=
  if i < base then false
  else if i < base + 8 then m8.getLsbD (i - base)
  else (entries[i]?.map Pure.BucketEntry.isFull).getD false

/-- Count of remaining `.full` buckets in `entries` yet to be migrated at `(base, m8)`. -/
@[expose] def resizePendingCount (entries : List Pure.BucketEntry) (base : Nat)
    (m8 : BitVec 8) : Nat :=
  (List.range entries.length).countP (resizePending entries base m8)

private theorem countP_range_isFull_aux (entries : List Pure.BucketEntry) :
    ∀ n : Nat, n ≤ entries.length →
      (List.range n).countP (fun i => (entries[i]?.map Pure.BucketEntry.isFull).getD false) =
        (entries.take n).countP Pure.BucketEntry.isFull
  | 0, _ => rfl
  | n + 1, hn => by
    have hlt : n < entries.length := by omega
    rw [List.range_succ, List.countP_append, countP_range_isFull_aux entries n (by omega),
        List.take_succ_eq_append_getElem hlt, List.countP_append]
    simp [List.getElem?_eq_getElem hlt]

private theorem countP_range_isFull_eq (entries : List Pure.BucketEntry) :
    (List.range entries.length).countP
      (fun i => (entries[i]?.map Pure.BucketEntry.isFull).getD false) =
      entries.countP Pure.BucketEntry.isFull := by
  rw [countP_range_isFull_aux entries entries.length (Nat.le_refl _), List.take_length]

private theorem countP_congr_mem {α : Type _} {xs : List α} {p q : α → Bool}
    (h : ∀ x ∈ xs, p x = q x) : xs.countP p = xs.countP q := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.countP_cons, h hd (by simp),
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem countP_range_clear_one :
    ∀ (n idx : Nat) (p q : Nat → Bool),
      idx < n →
      p idx = true →
      q idx = false →
      (∀ i < n, i ≠ idx → q i = p i) →
      (List.range n).countP q + 1 = (List.range n).countP p
  | 0, _, _, _, hlt, _, _, _ => by omega
  | n + 1, idx, p, q, hlt, hp, hq, hother => by
    rw [List.range_succ, List.countP_append, List.countP_append]
    by_cases heq : idx = n
    · subst heq
      have hsame : (List.range idx).countP q = (List.range idx).countP p :=
        countP_congr_mem fun i hi => by
          rw [List.mem_range] at hi
          exact hother i (by omega) (by omega)
      simp [hsame, hp, hq]
    · have hlt' : idx < n := by omega
      have hih := countP_range_clear_one n idx p q hlt' hp hq
        (fun i hi hne => hother i (by omega) hne)
      have hn_eq : q n = p n := hother n (by omega) (fun h => heq h.symm)
      simp only [List.countP_cons, List.countP_nil, hn_eq]
      omega

/-- Loop invariant for `reserve_rehash`'s `resize` copy loop. -/
@[expose] def ResizeScanInv (k0 newK : Nat) (entries : List Pure.BucketEntry)
    (mapM : Pure.AssocMap) (base : Nat) (m8 : BitVec 8) (remItems : Nat)
    (accEntries : List Pure.BucketEntry) (mAcc : Pure.AssocMap) : Prop :=
  2 ≤ k0 ∧ k0 ≤ 29 ∧
  newK = k0 + 1 ∧
  entries.length = 2 ^ k0 ∧
  (entries.filterMap Pure.BucketEntry.key?).Nodup ∧
  Pure.RefinesAssocMap entries mapM ∧
  mapM.length ≤ Pure.fullCapacity (2 ^ k0) ∧
  base % 8 = 0 ∧
  base < 2 ^ k0 ∧
  (k0 = 2 → base = 0) ∧
  (3 ≤ k0 → base + 8 ≤ 2 ^ k0) ∧
  (∀ l : Nat, l < 8 → m8.getLsbD l = true →
    ∃ hlt : base + l < entries.length, (entries[base + l]'hlt).isFull = true) ∧
  1 ≤ remItems ∧
  remItems = resizePendingCount entries base m8 ∧
  mAcc.length + remItems = mapM.length ∧
  accEntries.length = 2 ^ newK ∧
  accEntries.countP Pure.BucketEntry.isDeleted = 0 ∧
  Pure.SwissTableInv accEntries (Pure.fullCapacity (2 ^ newK) - mAcc.length) mAcc.length ∧
  Pure.RefinesAssocMap accEntries mAcc ∧
  (∀ k v : BitVec 64,
    Pure.assocLookup k mAcc = some v ↔
      ∃ idx : Nat, ∃ hlt : idx < entries.length,
        entries[idx]'hlt = .full k v ∧ resizePending entries base m8 idx = false)

/-- Initializer establishing `ResizeScanInv` at `base = 0`, `mAcc = []`,
    `accEntries = List.replicate (2 ^ (k0 + 1)) .empty`. -/
theorem ResizeScanInv_of_init {k0 : Nat} {entries : List Pure.BucketEntry} {mapM : Pure.AssocMap}
    {gl items : Nat}
    (hk2 : 2 ≤ k0) (hk29 : k0 ≤ 29)
    (hlen : entries.length = 2 ^ k0)
    (hinv : Pure.SwissTableInv entries gl items)
    (href : Pure.RefinesAssocMap entries mapM)
    (hpos : 1 ≤ mapM.length) :
    ResizeScanInv k0 (k0 + 1) entries mapM 0 (rrGroupFullMask entries 0) mapM.length
      (List.replicate (2 ^ (k0 + 1)) Pure.BucketEntry.empty) [] := by
  have ⟨hb4, _⟩ := pow2_bounds_of_inv hk2 (by omega)
  have hb_or : entries.length = 4 ∨ 8 ≤ entries.length := hlen ▸ pow2_ge4_cases hk2
  have h8_0 : 8 ≤ entries.length → 0 + 8 ≤ entries.length := fun h => by omega
  have hnd : (entries.filterMap Pure.BucketEntry.key?).Nodup :=
    Pure.nodup_filterMap_key?_of_RefinesAssocMap href
  have hmap_len : mapM.length = entries.countP Pure.BucketEntry.isFull := href.2.1.symm
  have hfc_le : mapM.length ≤ Pure.fullCapacity (2 ^ k0) := by
    rcases hinv with ⟨hnil, _⟩ | ⟨k', _, _, hlen', hitems', hcap', _⟩
    · rw [hnil] at hlen; simp at hlen; omega
    · rw [← hlen, hmap_len]
      have : entries.length = 2 ^ k' := hlen'
      rw [← this] at hcap'
      omega
  have hsubmask :
      ∀ l : Nat, l < 8 → (rrGroupFullMask entries 0).getLsbD l = true →
        ∃ hlt : 0 + l < entries.length, (entries[0 + l]'hlt).isFull = true := by
    intro l hl hbit
    unfold rrGroupFullMask at hbit
    rw [Pure.packMask8_getLsbD _ hl] at hbit
    have hbit' : (!decide ((Pure.groupLaneByte entries 0 l).getLsbD 7 = true)) = true := by
      revert hbit; cases (Pure.groupLaneByte entries 0 l).getLsbD 7 <;> decide
    exact (Pure.cmge_group_full_lane_iff hb_or (fun _ => rfl) h8_0 hl).mp hbit'
  have hpend_eq :
      ∀ i : Nat, i < entries.length →
        resizePending entries 0 (rrGroupFullMask entries 0) i =
          (entries[i]?.map Pure.BucketEntry.isFull).getD false := by
    intro i hi
    unfold resizePending
    have hnlt0 : ¬ i < 0 := by omega
    simp only [hnlt0, ↓reduceIte, Nat.zero_add, Nat.sub_zero]
    by_cases hi8 : i < 8
    · simp only [hi8, ↓reduceIte, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
      unfold rrGroupFullMask
      rw [Pure.packMask8_getLsbD _ hi8]
      have hiff := Pure.cmge_group_full_lane_iff hb_or (fun _ => rfl) h8_0 hi8
      simp only [Nat.zero_add] at hiff
      cases hb : (Pure.groupLaneByte entries 0 i).getLsbD 7
      · simp only [hb, Bool.not_false] at hiff ⊢
        obtain ⟨_, hf⟩ := hiff.mp rfl
        exact hf.symm
      · simp only [hb, Bool.not_true] at hiff ⊢
        cases hf : (entries[i]'hi).isFull
        · rfl
        · exfalso
          exact Bool.noConfusion (hiff.mpr ⟨hi, hf⟩)
    · simp [hi8]
  have hcnt : mapM.length = resizePendingCount entries 0 (rrGroupFullMask entries 0) := by
    unfold resizePendingCount
    rw [countP_congr_mem (fun i hi => hpend_eq i (List.mem_range.mp hi)),
        countP_range_isFull_eq, hmap_len]
  refine ⟨hk2, hk29, rfl, hlen, hnd, href, hfc_le, by omega, by omega, fun _ => rfl, ?_,
    hsubmask, hpos, hcnt, Nat.zero_add _, List.length_replicate, ?_, ?_,
    refinesAssocMap_replicate_empty _, ?_⟩
  · intro hk3
    exact Nat.pow_le_pow_right (by decide : 0 < 2) hk3
  · simp [List.countP_replicate, Pure.BucketEntry.isDeleted]
  · simpa using swissTableInv_replicate_empty (k := k0 + 1) (by omega) (by omega)
  · intro k v
    simp only [Pure.assocLookup, reduceCtorEq, false_iff]
    rintro ⟨idx, hlt, hfull, hpend_f⟩
    rw [hpend_eq idx hlt, List.getElem?_eq_getElem hlt, hfull] at hpend_f
    simp [Pure.BucketEntry.isFull] at hpend_f

/-- Witness theorem for `repo-lints inv-audit` confirming `ResizeScanInv` is non-vacuous. -/
theorem ResizeScanInv_init :
    ResizeScanInv 2 3 [.full 0#64 0#64, .empty, .empty, .empty] [(0#64, 0#64)] 0
      (rrGroupFullMask [.full 0#64 0#64, .empty, .empty, .empty] 0) 1
      (List.replicate 8 Pure.BucketEntry.empty) [] := by
  let e0 : List Pure.BucketEntry := [.full 0#64 0#64, .empty, .empty, .empty]
  have hinv0 : Pure.SwissTableInv e0 2 1 := by
    right
    refine ⟨2, by decide, by decide, rfl, rfl, by decide, by decide, ?_⟩
    intro idx key val hget
    match idx with
    | 0 =>
      injection hget with heq; injection heq with hk hv; subst hk hv
      exact ⟨0, 0, by decide, by decide, by decide, by decide, fun s _ hs => by omega⟩
    | 1 | 2 | 3 | _ + 4 => simp [e0] at hget
  have href0 : Pure.RefinesAssocMap e0 [(0#64, 0#64)] := by
    refine ⟨by decide, rfl, fun k v => ?_⟩
    simp only [Pure.assocLookup]
    constructor
    · intro h
      by_cases hk : (0#64 == k) = true
      · have hk0 : 0#64 = k := beq_iff_eq.mp hk
        subst hk0
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact ⟨0, rfl⟩
      · simp [hk] at h
    · rintro ⟨idx, hget⟩
      match idx with
      | 0 =>
        injection hget with heq; injection heq with hk hv; subst hk hv
        simp
      | 1 | 2 | 3 | _ + 4 => simp [e0] at hget
  exact ResizeScanInv_of_init (by decide) (by decide) rfl hinv0 href0 (by decide)

theorem fullCapacity_double_gt {k0 : Nat} (hk2 : 2 ≤ k0) (_hk29 : k0 ≤ 29) :
    Pure.fullCapacity (2 ^ k0) < Pure.fullCapacity (2 ^ (k0 + 1)) := by
  by_cases hk4 : k0 ≤ 4
  · have hc : k0 = 2 ∨ k0 = 3 ∨ k0 = 4 := by omega
    rcases hc with rfl | rfl | rfl <;> decide
  · have hk5 : 5 ≤ k0 := by omega
    have hb32 : 32 ≤ 2 ^ k0 := Nat.pow_le_pow_right (by decide : 0 < 2) hk5
    have hpow : 2 ^ (k0 + 1) = 2 * 2 ^ k0 := by rw [Nat.pow_succ]; omega
    unfold Pure.fullCapacity
    rw [hpow]
    have h1 : 2 ^ k0 ≠ 0 := by omega
    have h2 : ¬ 2 ^ k0 ≤ 8 := by omega
    have h3 : 2 * 2 ^ k0 ≠ 0 := by omega
    have h4 : ¬ 2 * 2 ^ k0 ≤ 8 := by omega
    simp only [h1, h2, h3, h4, ↓reduceIte]
    omega

/-- When `m8 = 0#8`, `remItems ≥ 1` guarantees `3 ≤ k0`, `(base + 8) + 8 ≤ 2 ^ k0`,
    and preserves `ResizeScanInv` across advancing `base ↦ base + 8`. -/
theorem ResizeScanInv_advance_group {k0 newK : Nat} {entries : List Pure.BucketEntry}
    {mapM : Pure.AssocMap} {base remItems : Nat}
    {accEntries : List Pure.BucketEntry} {mAcc : Pure.AssocMap}
    (hinv : ResizeScanInv k0 newK entries mapM base 0#8 remItems accEntries mAcc) :
    3 ≤ k0 ∧
    base + 16 ≤ 2 ^ k0 ∧
    ResizeScanInv k0 newK entries mapM (base + 8) (rrGroupFullMask entries (base + 8))
      remItems accEntries mAcc := by
  rcases hinv with ⟨hk2, hk29, hnewK, hlen, hnd, href, hfc_le, hmod8, hbase_lt,
    _, _, _, hrem1, hrem_eq, hsum, hacc_len, hdel0, hacc_inv, hacc_ref, hlook⟩
  have hgt_base8 : entries.length > base + 8 := by
    apply Classical.byContradiction
    intro hle
    have hall_false : ∀ i ∈ List.range entries.length, resizePending entries base 0#8 i = false := by
      intro i hi
      rw [List.mem_range] at hi
      unfold resizePending
      by_cases hib : i < base
      · simp [hib]
      · have hib8 : i < base + 8 := by omega
        simp [hib, hib8]
    have hzero : resizePendingCount entries base 0#8 = 0 := by
      unfold resizePendingCount
      rw [countP_congr_mem hall_false]
      simp
    omega
  have hk3 : 3 ≤ k0 := by
    apply Classical.byContradiction
    intro hlt3
    have hk_eq2 : k0 = 2 := by omega
    have hb4 : entries.length = 4 := by rw [hlen, hk_eq2]
    omega
  have hdiv : 2 ^ k0 % 8 = 0 := by
    have hsub : k0 = 3 + (k0 - 3) := by omega
    rw [hsub, Nat.pow_add]
    change (8 * 2 ^ (k0 - 3)) % 8 = 0
    omega
  have hb16 : base + 16 ≤ 2 ^ k0 := by omega
  have hb8_entries : 8 ≤ entries.length := by rw [hlen]; omega
  have hbase8_end : 8 ≤ entries.length → (base + 8) + 8 ≤ entries.length := fun _ => by omega
  have hsubmask' :
      ∀ l : Nat, l < 8 → (rrGroupFullMask entries (base + 8)).getLsbD l = true →
        ∃ hlt : (base + 8) + l < entries.length, (entries[(base + 8) + l]'hlt).isFull = true := by
    intro l hl hbit
    unfold rrGroupFullMask at hbit
    rw [Pure.packMask8_getLsbD _ hl] at hbit
    have hbit' : (!decide ((Pure.groupLaneByte entries (base + 8) l).getLsbD 7 = true)) = true := by
      revert hbit; cases (Pure.groupLaneByte entries (base + 8) l).getLsbD 7 <;> decide
    exact (Pure.cmge_group_full_lane_iff (Or.inr hb8_entries) (by omega) hbase8_end hl).mp hbit'
  have hpend_eq :
      ∀ i : Nat, i < entries.length →
        resizePending entries (base + 8) (rrGroupFullMask entries (base + 8)) i =
          resizePending entries base 0#8 i := by
    intro i hi
    unfold resizePending
    by_cases hib : i < base
    · have hib8 : i < base + 8 := by omega
      simp [hib, hib8]
    · by_cases hib8 : i < base + 8
      · simp [hib, hib8]
      · by_cases hib16 : i < (base + 8) + 8
        · simp only [hib, hib8, hib16, ↓reduceIte, List.getElem?_eq_getElem hi,
            Option.map_some, Option.getD_some]
          have hl : i - (base + 8) < 8 := by omega
          unfold rrGroupFullMask
          rw [Pure.packMask8_getLsbD _ hl]
          have hiff := Pure.cmge_group_full_lane_iff (Or.inr hb8_entries) (by omega) hbase8_end hl
          cases hb : (Pure.groupLaneByte entries (base + 8) (i - (base + 8))).getLsbD 7
          · simp only [hb, Bool.not_false] at hiff ⊢
            obtain ⟨hlt', hf'⟩ := hiff.mp rfl
            have heq_e : entries[(base + 8) + (i - (base + 8))]'hlt' = entries[i]'hi := by
              congr 1; omega
            rw [heq_e] at hf'; exact hf'.symm
          · simp only [hb, Bool.not_true] at hiff ⊢
            cases hf : (entries[i]'hi).isFull
            · rfl
            · exfalso
              have hlt' : (base + 8) + (i - (base + 8)) < entries.length := by omega
              have hf' : (entries[(base + 8) + (i - (base + 8))]'hlt').isFull = true := by
                have heq_e : entries[(base + 8) + (i - (base + 8))]'hlt' = entries[i]'hi := by
                  congr 1; omega
                rw [heq_e]; exact hf
              exact Bool.noConfusion (hiff.mpr ⟨hlt', hf'⟩)
        · simp [hib, hib8, hib16]
  have hcnt_eq :
      resizePendingCount entries (base + 8) (rrGroupFullMask entries (base + 8)) =
        resizePendingCount entries base 0#8 :=
    countP_congr_mem fun i hi => hpend_eq i (List.mem_range.mp hi)
  refine ⟨hk3, hb16, hk2, hk29, hnewK, hlen, hnd, href, hfc_le, by omega, by omega,
    by omega, fun _ => hb16, hsubmask', hrem1, hrem_eq.trans hcnt_eq.symm, hsum,
    hacc_len, hdel0, hacc_inv, hacc_ref, ?_⟩
  intro k v
  rw [hlook k v]
  constructor
  · rintro ⟨idx, hlt, hfull, hpf⟩
    exact ⟨idx, hlt, hfull, by rw [hpend_eq idx hlt]; exact hpf⟩
  · rintro ⟨idx, hlt, hfull, hpf⟩
    exact ⟨idx, hlt, hfull, by rw [← hpend_eq idx hlt]; exact hpf⟩

theorem ResizeScanInv_acc_len {k0 newK : Nat} {entries : List Pure.BucketEntry}
    {mapM : Pure.AssocMap} {base remItems : Nat} {m8 : BitVec 8}
    {accEntries : List Pure.BucketEntry} {mAcc : Pure.AssocMap}
    (hinv : ResizeScanInv k0 newK entries mapM base m8 remItems accEntries mAcc) :
    accEntries.length = 2 ^ newK := by
  rcases hinv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hacc_len, _⟩
  exact hacc_len

/-- When `m8 ≠ 0#8`, `srcIdx = base + lowestSetBit8 m8` holds a `.full key val` bucket
    whose `key` is fresh in `mAcc`, with strictly positive room remaining in `accEntries`. -/
theorem ResizeScanInv_current_item {k0 newK : Nat} {entries : List Pure.BucketEntry}
    {mapM : Pure.AssocMap} {base remItems : Nat} {m8 : BitVec 8}
    {accEntries : List Pure.BucketEntry} {mAcc : Pure.AssocMap}
    (hinv : ResizeScanInv k0 newK entries mapM base m8 remItems accEntries mAcc)
    (hm8 : m8 ≠ 0#8) :
    let lane := Pure.lowestSetBit8 m8
    let srcIdx := base + lane
    lane < 8 ∧
    srcIdx < 2 ^ k0 ∧
    ∃ (key val : BitVec 64) (hlt : srcIdx < entries.length),
      entries[srcIdx]'hlt = .full key val ∧
      Pure.assocLookup key mAcc = none ∧
      mAcc.length < Pure.fullCapacity (2 ^ newK) := by
  rcases hinv with ⟨hk2, hk29, hnewK, hlen, hnd, _, hfc_le, _, _, _, _,
    hsubmask, hrem1, _, hsum, _, _, _, _, hlook⟩
  obtain ⟨hlane_lt, hlane_bit, _⟩ := Pure.lowestSetBit8_spec hm8
  let lane := Pure.lowestSetBit8 m8
  obtain ⟨hlt_src, hfull_src⟩ := hsubmask lane hlane_lt hlane_bit
  have hsrc_pow : base + lane < 2 ^ k0 := by omega
  cases hent : entries[base + lane]'hlt_src with
  | empty => rw [hent] at hfull_src; exact Bool.noConfusion hfull_src
  | deleted => rw [hent] at hfull_src; exact Bool.noConfusion hfull_src
  | full key val =>
    have hpend_src : resizePending entries base m8 (base + lane) = true := by
      unfold resizePending
      have hnlt : ¬ base + lane < base := by omega
      have hlt8 : base + lane < base + 8 := by omega
      have hsub : base + lane - base = lane := by omega
      simp only [hnlt, hlt8, ↓reduceIte, hsub]
      exact hlane_bit
    have hmiss : Pure.assocLookup key mAcc = none := by
      cases hlk : Pure.assocLookup key mAcc with
      | none => rfl
      | some v' =>
        exfalso
        obtain ⟨idx, hlt_idx, hent_idx, hpend_idx⟩ := (hlook key v').mp hlk
        have ⟨heq_idx, _⟩ := Pure.nodup_filterMap_key?_unique hnd
          ((List.getElem?_eq_getElem hlt_idx).trans (congrArg some hent_idx))
          ((List.getElem?_eq_getElem hlt_src).trans (congrArg some hent))
        subst heq_idx
        rw [hpend_src] at hpend_idx
        exact Bool.noConfusion hpend_idx
    have hfc_gt := fullCapacity_double_gt hk2 hk29
    have hroom : mAcc.length < Pure.fullCapacity (2 ^ newK) := by
      subst hnewK; omega
    exact ⟨hlane_lt, hsrc_pow, key, val, hlt_src, hent, hmiss, hroom⟩

/-- Single-item migration step in `resize`: inserts `(key, val)` at `dstIdx`, clears the lowest set
    bit of `m8`, and either finishes (`remItems = 1`) with `RefinesAssocMap accEntries' mapM` or
    re-establishes `ResizeScanInv` for `remItems - 1`. -/
theorem ResizeScanInv_copy_step {k0 newK : Nat} {entries : List Pure.BucketEntry}
    {mapM : Pure.AssocMap} {base remItems dstIdx : Nat} {m8 : BitVec 8}
    {accEntries : List Pure.BucketEntry} {mAcc : Pure.AssocMap}
    {key val : BitVec 64}
    (hinv : ResizeScanInv k0 newK entries mapM base m8 remItems accEntries mAcc)
    (hm8 : m8 ≠ 0#8)
    (hent_src : ∃ hlt : base + Pure.lowestSetBit8 m8 < entries.length,
      entries[base + Pure.lowestSetBit8 m8]'hlt = .full key val)
    (hdst : dstIdx < 2 ^ newK)
    (hspec : (accEntries[dstIdx]'(by have := ResizeScanInv_acc_len hinv; omega)).isSpecial = true)
    (hreach :
      ∃ step lane : Nat,
        step < 2 ^ newK ∧
        lane < 8 ∧
        (Pure.probeGroupPos (Pure.fxHash key) (2 ^ newK) step + lane) % 2 ^ newK = dstIdx ∧
        (∀ s l : Nat, s < step → l < 8 →
          Pure.groupLaneByte accEntries (Pure.probeGroupPos (Pure.fxHash key) (2 ^ newK) s) l ≠
            Pure.TAG_EMPTY)) :
    let accEntries' := accEntries.set dstIdx (.full key val)
    let mAcc' := Pure.assocInsert key val mAcc
    let m8' := (m8 - 1#8) &&& m8
    accEntries[dstIdx]'(by have := ResizeScanInv_acc_len hinv; omega) = .empty ∧
    accEntries'.length = 2 ^ newK ∧
    accEntries'.countP Pure.BucketEntry.isDeleted = 0 ∧
    Pure.mirrorCtrlBytes (2 ^ newK) (accEntries'.map Pure.BucketEntry.ctrlByte) =
      ((Pure.mirrorCtrlBytes (2 ^ newK) (accEntries.map Pure.BucketEntry.ctrlByte)).set dstIdx
        (Pure.h2Tag key)).set (Pure.mirrorWriteOffset (2 ^ newK) dstIdx) (Pure.h2Tag key) ∧
    ((remItems = 1 →
        Pure.SwissTableInv accEntries' (Pure.fullCapacity (2 ^ newK) - mapM.length) mapM.length ∧
        Pure.RefinesAssocMap accEntries' mapM) ∧
     (2 ≤ remItems →
        ResizeScanInv k0 newK entries mapM base m8' (remItems - 1) accEntries' mAcc')) := by
  obtain ⟨hlane_lt, _, key0, val0, hlt_src, hent0, hmiss0, hroom⟩ :=
    ResizeScanInv_current_item hinv hm8
  obtain ⟨hlt_src', hent_src'⟩ := hent_src
  have heq_kv : Pure.BucketEntry.full key0 val0 = Pure.BucketEntry.full key val :=
    hent0.symm.trans hent_src'
  injection heq_kv with hk_eq hv_eq
  subst hk_eq hv_eq
  rcases hinv with ⟨hk2, hk29, hnewK, hlen, hnd, href, hfc_le, hmod8, hbase_lt,
    hk2_base, hk3_base, hsubmask, hrem1, hrem_eq, hsum, hacc_len, hdel0, hacc_inv, hacc_ref, hlook⟩
  have hdst_acc : dstIdx < accEntries.length := by omega
  have hreach_acc :
      accEntries.length = 4 ∨
      ∃ step lane : Nat,
        step < accEntries.length ∧
        lane < 8 ∧
        (Pure.probeGroupPos (Pure.fxHash key0) accEntries.length step + lane) % accEntries.length =
          dstIdx ∧
        (∀ s l : Nat, s < step → l < 8 →
          Pure.groupLaneByte accEntries (Pure.probeGroupPos (Pure.fxHash key0) accEntries.length s) l ≠
            Pure.TAG_EMPTY) := by
    right; rw [hacc_len]; exact hreach
  obtain ⟨hold_emp, hmlen, hinv', href', hlen', hdel', hmir'⟩ :=
    Pure.SwissTableInv_resize_insert_step hacc_inv hacc_ref hacc_len hdel0 hroom hmiss0
      hdst_acc hspec hreach_acc
  rw [hacc_len] at hmir'
  let lane := Pure.lowestSetBit8 m8
  let srcIdx := base + lane
  let m8' := (m8 - 1#8) &&& m8
  obtain ⟨_, hclr_spec⟩ := Pure.clearLowest8_spec hm8
  have hclr_self : m8'.getLsbD lane = false := by
    dsimp only [m8', lane]
    rw [hclr_spec _ hlane_lt]
    simp
  have hclr_other : ∀ j : Nat, j < 8 → j ≠ lane → m8'.getLsbD j = m8.getLsbD j := by
    intro j hj hne
    dsimp only [m8', lane] at hne ⊢
    rw [hclr_spec j hj]
    simp [hne]
  have hpend_src_t : resizePending entries base m8 srcIdx = true := by
    unfold resizePending srcIdx
    obtain ⟨_, hbit, _⟩ := Pure.lowestSetBit8_spec hm8
    have hnlt : ¬ base + lane < base := by omega
    have hlt8 : base + lane < base + 8 := by omega
    have hsub : base + lane - base = lane := by omega
    simp only [hnlt, hlt8, ↓reduceIte, hsub]
    exact hbit
  have hpend_src_f : resizePending entries base m8' srcIdx = false := by
    unfold resizePending srcIdx
    have hnlt : ¬ base + lane < base := by omega
    have hlt8 : base + lane < base + 8 := by omega
    have hsub : base + lane - base = lane := by omega
    simp only [hnlt, hlt8, ↓reduceIte, hsub]
    exact hclr_self
  have hpend_other :
      ∀ i : Nat, i < entries.length → i ≠ srcIdx →
        resizePending entries base m8' i = resizePending entries base m8 i := by
    intro i _ hne
    unfold resizePending
    by_cases hib : i < base
    · simp [hib]
    · by_cases hib8 : i < base + 8
      · simp only [hib, hib8, ↓reduceIte]
        exact hclr_other (i - base) (by omega) (by dsimp only [srcIdx] at hne; omega)
      · simp [hib, hib8]
  have hcnt_step :
      resizePendingCount entries base m8' + 1 = resizePendingCount entries base m8 :=
    countP_range_clear_one entries.length srcIdx
      (resizePending entries base m8) (resizePending entries base m8')
      hlt_src hpend_src_t hpend_src_f hpend_other
  have hlook' :
      ∀ k v : BitVec 64,
        Pure.assocLookup k (Pure.assocInsert key0 val0 mAcc) = some v ↔
          ∃ idx : Nat, ∃ hlt : idx < entries.length,
            entries[idx]'hlt = .full k v ∧ resizePending entries base m8' idx = false := by
    intro k v
    by_cases hkk : k = key0
    · subst hkk
      rw [Pure.assocLookup_assocInsert_self]
      constructor
      · intro hv; injection hv with hv_eq; subst hv_eq
        exact ⟨srcIdx, hlt_src, hent0, hpend_src_f⟩
      · rintro ⟨idx, hlt_i, hent_i, _⟩
        have ⟨_, hv_eq⟩ := Pure.nodup_filterMap_key?_unique hnd
          ((List.getElem?_eq_getElem hlt_src).trans (congrArg some hent0))
          ((List.getElem?_eq_getElem hlt_i).trans (congrArg some hent_i))
        rw [hv_eq]
    · rw [Pure.assocLookup_assocInsert_ne hkk, hlook k v]
      constructor <;> (
        rintro ⟨idx, hlt_i, hent_i, hpf⟩
        have hne_i : idx ≠ srcIdx := fun heq => by
          subst heq; injection (hent_i.symm.trans hent0) with hk'; exact hkk hk'
        refine ⟨idx, hlt_i, hent_i, ?_⟩)
      · rw [hpend_other idx hlt_i hne_i]; exact hpf
      · rw [← hpend_other idx hlt_i hne_i]; exact hpf
  refine ⟨hold_emp, hlen', hdel', hmir', ?_, ?_⟩
  · intro hrem_one
    have hcnt0 : resizePendingCount entries base m8' = 0 := by omega
    have hall_f : ∀ idx : Nat, idx < entries.length → resizePending entries base m8' idx = false := by
      intro idx hlt_i
      unfold resizePendingCount at hcnt0
      rw [List.countP_eq_zero] at hcnt0
      cases hp : resizePending entries base m8' idx
      · rfl
      · exfalso; exact hcnt0 idx (List.mem_range.mpr hlt_i) hp
    have hlook_eq :
        ∀ k : BitVec 64,
          Pure.assocLookup k (Pure.assocInsert key0 val0 mAcc) = Pure.assocLookup k mapM := by
      intro k
      have hiff :
          ∀ v : BitVec 64,
            Pure.assocLookup k (Pure.assocInsert key0 val0 mAcc) = some v ↔
              Pure.assocLookup k mapM = some v := by
        intro v
        rw [hlook' k v, href.2.2 k v]
        constructor
        · rintro ⟨idx, hlt_i, hent_i, _⟩
          exact ⟨idx, (List.getElem?_eq_getElem hlt_i).trans (congrArg some hent_i)⟩
        · rintro ⟨idx, hget_i⟩
          obtain ⟨hlt_i, hent_i⟩ := List.getElem?_eq_some_iff.mp hget_i
          exact ⟨idx, hlt_i, hent_i, hall_f idx hlt_i⟩
      cases h1 : Pure.assocLookup k (Pure.assocInsert key0 val0 mAcc) with
      | some v1 => exact ((hiff v1).mp h1).symm
      | none =>
        cases h2 : Pure.assocLookup k mapM with
        | none => rfl
        | some v2 =>
          have hs := (hiff v2).mpr h2
          rw [h1] at hs
          cases hs
    obtain ⟨hlen_eq, href_final⟩ := Pure.RefinesAssocMap_congr_lookup href' href.1 hlook_eq
    rw [hlen_eq] at hinv'
    exact ⟨hinv', href_final⟩
  · intro hrem_ge2
    have hsubmask' :
        ∀ l : Nat, l < 8 → m8'.getLsbD l = true →
          ∃ hlt : base + l < entries.length, (entries[base + l]'hlt).isFull = true := by
      intro l hl hbit'
      by_cases hll : l = lane
      · subst hll; rw [hclr_self] at hbit'; exact Bool.noConfusion hbit'
      · rw [hclr_other l hl hll] at hbit'; exact hsubmask l hl hbit'
    exact ⟨hk2, hk29, hnewK, hlen, hnd, href, hfc_le, hmod8, hbase_lt,
      hk2_base, hk3_base, hsubmask', by omega, by dsimp only [m8'] at hcnt_step ⊢; omega,
      by omega, hlen', hdel', hinv', href', hlook'⟩

/-! ## 2. Hardware Arithmetic, BitVec, Mirror-Control, & SIMD Mask Helpers -/

theorem rr_pow2_inj {a b : Nat} (h : 2 ^ a = 2 ^ b) : a = b := by
  by_cases hlt : a < b
  · have := Nat.pow_lt_pow_right (by decide : 1 < 2) hlt; omega
  · by_cases hgt : b < a
    · have := Nat.pow_lt_pow_right (by decide : 1 < 2) hgt; omega
    · omega

theorem rr_fullCapacity_pow2_lt_u64 {k : Nat} (hk2 : 2 ≤ k) (hk30 : k ≤ 30) :
    Pure.fullCapacity (2 ^ k) < 2 ^ 64 := by
  have ⟨_, _⟩ := pow2_bounds_of_inv hk2 hk30
  have hlt := Pure.fullCapacity_lt_pow2 hk2
  omega

private theorem rr_fullCapacity_mask_hw_fin31 :
    ∀ k : Fin 31, 2 ≤ k.val →
      let mask := BitVec.ofNat 64 (2 ^ k.val - 1)
      let b := mask + 1#64
      b = BitVec.ofNat 64 (2 ^ k.val) ∧
      (if mask < 8#64 then mask
       else (((b >>> 3) <<< 3) - (b >>> 3))) =
        BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k.val)) := by
  decide

theorem rr_fullCapacity_mask_hw {k0 : Nat} (hk2 : 2 ≤ k0) (hk30 : k0 ≤ 30) :
    let mask := BitVec.ofNat 64 (2 ^ k0 - 1)
    let b := mask + 1#64
    b = BitVec.ofNat 64 (2 ^ k0) ∧
    (if mask < 8#64 then mask
     else (((b >>> 3) <<< 3) - (b >>> 3))) =
      BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k0)) :=
  rr_fullCapacity_mask_hw_fin31 ⟨k0, by omega⟩ hk2

theorem rr_csinc_max_fullCapacity {a fc : Nat} (hle : a ≤ fc) (hfc : fc + 1 < 2 ^ 64) :
    let x20 := BitVec.ofNat 64 fc
    let x8 := x20 + 1#64
    let x9 := BitVec.ofNat 64 a + 1#64
    (if x8 ≤ x9 then x9 else x20 + 1#64) = BitVec.ofNat 64 (fc + 1) := by
  intro x20 x8 x9
  have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
  have hx20_nat : x20.toNat = fc := by
    dsimp only [x20]; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hx8_eq : x8 = BitVec.ofNat 64 (fc + 1) := by
    apply BitVec.eq_of_toNat_eq
    dsimp only [x8]
    rw [BitVec.toNat_add, hx20_nat, h1, BitVec.toNat_ofNat]
  have ha_nat : (BitVec.ofNat 64 a).toNat = a := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hx9_eq : x9 = BitVec.ofNat 64 (a + 1) := by
    apply BitVec.eq_of_toNat_eq
    dsimp only [x9]
    rw [BitVec.toNat_add, ha_nat, h1, BitVec.toNat_ofNat]
  by_cases hcond : x8 ≤ x9
  · simp only [hcond, ↓reduceIte]
    rw [hx8_eq, hx9_eq, BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hfc, Nat.mod_eq_of_lt (by omega)] at hcond
    have heq : a = fc := by omega
    rw [hx9_eq, heq]
  · simp only [hcond, ↓reduceIte]
    exact hx8_eq

private theorem rr_hw_double_large_mask_fin30 :
    ∀ k : Fin 30, 4 ≤ k.val →
      let cap := BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k.val) + 1)
      0xffffffffffffffff#64 >>>
        ((BitVec.ofNat 64
          (countLeadingZeros
            (((((((cap <<< 3).zeroExtend 128 * (0x2492492492492493#64).zeroExtend 128) >>> 64).truncate 64) +
              (((cap <<< 3) -
                ((((cap <<< 3).zeroExtend 128 * (0x2492492492492493#64).zeroExtend 128) >>> 64).truncate 64)) >>> 1)) >>> 2) -
              1#64))).toNat % 64) =
        BitVec.ofNat 64 (2 ^ (k.val + 1) - 1) := by
  decide

theorem rr_hw_double_large_mask {k0 : Nat} (hk4 : 4 ≤ k0) (hk29 : k0 ≤ 29) :
    let cap := BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k0) + 1)
    0xffffffffffffffff#64 >>>
      ((BitVec.ofNat 64
        (countLeadingZeros
          (((((((cap <<< 3).zeroExtend 128 * (0x2492492492492493#64).zeroExtend 128) >>> 64).truncate 64) +
            (((cap <<< 3) -
              ((((cap <<< 3).zeroExtend 128 * (0x2492492492492493#64).zeroExtend 128) >>> 64).truncate 64)) >>> 1)) >>> 2) -
            1#64))).toNat % 64) =
      BitVec.ofNat 64 (2 ^ (k0 + 1) - 1) :=
  rr_hw_double_large_mask_fin30 ⟨k0, by omega⟩ hk4

theorem rr_and_mask_eq (x : BitVec 64) {k : Nat} (hk : k ≤ 30) :
    x &&& BitVec.ofNat 64 (2 ^ k - 1) = BitVec.ofNat 64 (x.toNat % 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [Pure.and_bucketMask_toNat x (by omega), BitVec.toNat_ofNat]
  have hpow : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk
  have hlt : x.toNat % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
  omega

theorem rr_slot_addr_sub_eq (ctrl : BitVec 64) {idx : Nat} (hidx : idx < 2 ^ 30) :
    (ctrl - (BitVec.ofNat 64 idx <<< 4)) + 0xfffffffffffffff0#64 = bucketSlotAddr ctrl idx := by
  have _ := hidx
  unfold bucketSlotAddr
  have h16 : (BitVec.ofNat 64 idx <<< 4) + 16#64 = BitVec.ofNat 64 (16 * (idx + 1)) := by
    apply BitVec.eq_of_toNat_eq
    have c16 : (16#64 : BitVec 64).toNat = 16 := rfl
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, c16, Nat.shiftLeft_eq]
    omega
  rw [← h16, show (0xfffffffffffffff0#64 : BitVec 64) = -16#64 from rfl,
      BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.add_assoc,
      BitVec.sub_eq_add_neg]

theorem rr_slot_addr_sub16_eq (ctrl : BitVec 64) {idx : Nat} (hidx : idx < 2 ^ 30) :
    (ctrl - (BitVec.ofNat 64 idx <<< 4)) - 16#64 = bucketSlotAddr ctrl idx := by
  rw [BitVec.sub_eq_add_neg, show -(16#64 : BitVec 64) = 0xfffffffffffffff0#64 from rfl]
  exact rr_slot_addr_sub_eq ctrl hidx

theorem rr_slot_addr_orn_eq (ctrl : BitVec 64) {idx : Nat} (hidx : idx < 2 ^ 30) :
    ctrl + ((0#64 ||| ~~~BitVec.ofNat 64 idx) <<< 4) = bucketSlotAddr ctrl idx := by
  unfold bucketSlotAddr
  have hnot : (0#64 ||| ~~~BitVec.ofNat 64 idx) = -(BitVec.ofNat 64 (idx + 1)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.zero_or, BitVec.toNat_not, BitVec.toNat_neg, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have hlt1 : idx < 2 ^ 64 := by omega
    have hlt2 : idx + 1 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt (by omega)]
    omega
  have hshl : (-(BitVec.ofNat 64 (idx + 1))) <<< 4 = -(BitVec.ofNat 64 (16 * (idx + 1))) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_neg, BitVec.toNat_neg,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    have h1 : idx + 1 < 2 ^ 64 := by omega
    have h2 : 16 * (idx + 1) < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
    have h3 : 2 ^ 64 - (idx + 1) < 2 ^ 64 := by omega
    have h4 : 2 ^ 64 - 16 * (idx + 1) < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt h3, Nat.mod_eq_of_lt h4]
    have hmul : (2 ^ 64 - (idx + 1)) * 16 = 15 * 2 ^ 64 + (2 ^ 64 - 16 * (idx + 1)) := by omega
    rw [show (2 ^ 64 - (idx + 1)) * 2 ^ 4 = 15 * 2 ^ 64 + (2 ^ 64 - 16 * (idx + 1)) from hmul,
        Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt h4]
  rw [hnot, hshl, ← BitVec.sub_eq_add_neg]

theorem rr_mirror_write_addr_eq (ctrl : BitVec 64) {k idx : Nat} (_hk30 : k ≤ 30) :
    (ctrl + ((BitVec.ofNat 64 idx - 8#64) &&& BitVec.ofNat 64 (2 ^ k - 1))) + 8#64 =
      ctrl + BitVec.ofNat 64 (Pure.mirrorWriteOffset (2 ^ k) idx) := by
  rw [BitVec.add_assoc]
  congr 1

theorem rr_mirrorCtrlBytes_getElem_primary {k idx : Nat}
    {ctrlEntries : List Pure.BucketEntry}
    (hk2 : 2 ≤ k) (hlen : ctrlEntries.length = 2 ^ k) (hidx : idx < 2 ^ k) :
    (Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntries.map Pure.BucketEntry.ctrlByte))[idx]'(by
      rw [mirrorCtrlBytes_length (by simp [hlen]) (pow2_ge4_cases hk2)]; omega) =
      (ctrlEntries[idx]'(by omega)).ctrlByte := by
  have h0 := Pure.mirrorCtrlBytes_getElem_groupLaneByte
    (entries := ctrlEntries) (pos := idx) (lane := 0)
    (hlen ▸ pow2_ge4_cases hk2) (by omega) (by decide)
  have hidx_eq : idx + 0 = idx := Nat.add_zero idx
  have h1 :
      (Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntries.map Pure.BucketEntry.ctrlByte))[idx]'(by
        rw [mirrorCtrlBytes_length (by simp [hlen]) (pow2_ge4_cases hk2)]; omega) =
        Pure.groupLaneByte ctrlEntries idx 0 := by
    simpa [hlen] using h0
  rw [h1]
  rcases pow2_ge4_cases hk2 with h4 | h8
  · rw [Pure.groupLaneByte_of_four_bucket (by omega) (by omega)]
    simp [Nat.mod_eq_of_lt (show idx < 4 by omega)]
  · rw [Pure.groupLaneByte_of_ge_eight (by omega)]
    simp [hlen, Nat.mod_eq_of_lt hidx]

theorem rr_mirrorCtrlBytes_set_entry {k idx : Nat}
    {ctrlEntries : List Pure.BucketEntry} (e : Pure.BucketEntry)
    (hk2 : 2 ≤ k) (hk30 : k ≤ 30)
    (hlen : ctrlEntries.length = 2 ^ k) (hidx : idx < 2 ^ k) :
    ((Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntries.map Pure.BucketEntry.ctrlByte)).set idx e.ctrlByte).set
      (Pure.mirrorWriteOffset (2 ^ k) idx) e.ctrlByte =
      Pure.mirrorCtrlBytes (2 ^ k) ((ctrlEntries.set idx e).map Pure.BucketEntry.ctrlByte) := by
  rw [Pure.setCtrl_mirrorCtrlBytes e.ctrlByte hk2 hk30 (by simp [hlen]) hidx, List.map_set]

theorem rr_word64OfBytesLE_take_drop {bs : List (BitVec 8)} {off : Nat}
    (hbnd : off + 8 ≤ bs.length) :
    Arm64.word64OfBytesLE ((bs.drop off).take 8) 0 = Pure.leWord64 bs off := by
  change Arm64.word64OfBytesLE (AtomSep.Pure.readSlice bs off 8) 0 = Pure.leWord64 bs off
  rw [show AtomSep.Pure.readSlice bs off 8 = leBytes64 (Pure.leWord64 bs off) from
    (AtomSep.Pure.leBytes64_word64OfBytesLE hbnd).symm]
  exact AtomSep.Pure.word64OfBytesLE_leBytes64 (Pure.leWord64 bs off)

theorem rr_cmlt_mirrorCtrlBytes_eq {k pos : Nat}
    {ctrlEntries : List Pure.BucketEntry}
    (hk2 : 2 ≤ k) (hlen : ctrlEntries.length = 2 ^ k) (hpos : pos < 2 ^ k) :
    (Pure.pureCmltZero8b
      ((Pure.leWord64 (Pure.mirrorCtrlBytes (2 ^ k)
        (ctrlEntries.map Pure.BucketEntry.ctrlByte)) pos).zeroExtend 128)).truncate 64 =
      Pure.expandByteMask (rrGroupSpecialMask ctrlEntries pos) := by
  rw [Pure.pureCmltZero8b_eq_expandByteMask, Pure.truncate64_zeroExtend128]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro l hl
  unfold rrGroupSpecialMask
  rw [Pure.packMask8_getLsbD _ hl, Pure.packMask8_getLsbD _ hl, Pure.truncate64_zeroExtend128,
      ← hlen, Pure.byteLane64_leWord64_mirrorCtrlBytes (hlen ▸ pow2_ge4_cases hk2) (by omega) hl]

theorem rr_cmge_mirrorCtrlBytes_eq {k pos : Nat}
    {ctrlEntries : List Pure.BucketEntry}
    (hk2 : 2 ≤ k) (hlen : ctrlEntries.length = 2 ^ k) (hpos : pos < 2 ^ k) :
    ((Pure.pureCmgeZero8b
      ((Pure.leWord64 (Pure.mirrorCtrlBytes (2 ^ k)
        (ctrlEntries.map Pure.BucketEntry.ctrlByte)) pos).zeroExtend 128)).truncate 64) &&&
      Pure.BITMASK_MASK =
      Pure.expandHighBitMask (rrGroupFullMask ctrlEntries pos) := by
  rw [Pure.pureCmgeZero8b_eq_expandByteMask, Pure.truncate64_zeroExtend128]
  have hmask : ∀ m : BitVec 8, Pure.expandByteMask m &&& Pure.BITMASK_MASK =
      Pure.expandHighBitMask m := by decide +kernel
  rw [hmask]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro l hl
  unfold rrGroupFullMask
  rw [Pure.packMask8_getLsbD _ hl, Pure.packMask8_getLsbD _ hl, Pure.truncate64_zeroExtend128,
      ← hlen, Pure.byteLane64_leWord64_mirrorCtrlBytes (hlen ▸ pow2_ge4_cases hk2) (by omega) hl]

theorem rr_rehashSameGroupTest_hw {k scanIdx h1Pos newIdx : Nat} :
    ((((BitVec.ofNat 64 scanIdx - BitVec.ofNat 64 h1Pos) ^^^
       (BitVec.ofNat 64 newIdx - BitVec.ofNat 64 h1Pos)) &&&
      BitVec.ofNat 64 (2 ^ k - 1)) < 8#64) ↔
      Pure.rehashSameGroupTest (2 ^ k) scanIdx h1Pos newIdx = true := by
  unfold Pure.rehashSameGroupTest
  rw [BitVec.lt_def, BitVec.xor_comm]
  simp only [decide_eq_true_eq]
  rfl

theorem rr_countLeadingZeros_eq_clz64 (bv : BitVec 64) :
    Arm64.countLeadingZeros bv = Pure.clz64 bv := by
  have aux : ∀ n : Nat, Arm64.countLeadingZeros.loop bv n = Pure.clz64.loop bv n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      unfold Arm64.countLeadingZeros.loop Pure.clz64.loop
      split
      · rfl
      · exact ih
  exact aux 64

theorem rr_reverseBits_eq_rbit64 (bv : BitVec 64) :
    Arm64.reverseBits bv = Pure.rbit64 bv := rfl

theorem rr_fxHash_eq (key : BitVec 64) :
    ((key * Pure.FX_SEED) >>> 32) ^^^ (key * Pure.FX_SEED) = Pure.fxHash key := by
  unfold Pure.fxHash Pure.fxState
  exact BitVec.xor_comm _ _

theorem rr_rehash_dealloc_addr_eq (oldCtrl : BitVec 64) {k0 : Nat}
    (hk2 : 2 ≤ k0) (hk30 : k0 ≤ 30) :
    let oldMask := BitVec.ofNat 64 (2 ^ k0 - 1)
    let oldBuckets := BitVec.ofNat 64 (2 ^ k0)
    oldCtrl - (oldBuckets <<< 4) = oldCtrl - BitVec.ofNat 64 (16 * 2 ^ k0) ∧
    (oldMask + (oldBuckets <<< 4)) + 9#64 = BitVec.ofNat 64 (Pure.tableAllocBytes (2 ^ k0)) := by
  have ⟨hb4, hb30⟩ := pow2_bounds_of_inv hk2 hk30
  have hlsl : BitVec.ofNat 64 (2 ^ k0) <<< 4 = BitVec.ofNat 64 (16 * 2 ^ k0) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  constructor
  · rw [hlsl]
  · rw [hlsl]
    apply BitVec.eq_of_toNat_eq
    unfold Pure.tableAllocBytes
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega

/-! ## 3. Spatial Table-Header, Backing, & Bucket-Slot Helpers -/

theorem rr_u64MapOwn_open (block : BitVec 64 → Nat → SepProp) (mapPtr : BitVec 64)
    (entries : List Pure.BucketEntry) (m : CliMap) :
    U64MapOwn block mapPtr entries m ⊢
      ∃ₛ h : RawMapHdr,
        ⌜mapPtr ≠ 0#64 ∧
          mapPtr.toNat % 8 = 0 ∧
          mapPtr.toNat + 32 ≤ 2 ^ 64 ∧
          Pure.SwissTableInv entries h.growthLeft.toNat h.items.toNat ∧
          Pure.RefinesAssocMap entries m⌝ ∗
        rawMapHdrOwn mapPtr .full h ∗
        TableBackingOwn block h entries :=
  Entails.rfl

theorem rr_tableBackingOwn_nil_facts (block : BitVec 64 → Nat → SepProp) (h : RawMapHdr) :
    TableBackingOwn block h [] ⊢
      ⌜h.bucketMask = 0#64 ∧ h.growthLeft = 0#64 ∧ h.items = 0#64⌝ ∗
      TableBackingOwn block h [] := by
  unfold TableBackingOwn
  simp only [List.isEmpty_nil, ↓reduceIte]
  apply pure_sepConj_elim_left
  intro ⟨_, hm, hg, hi, hc1, hc2, hc3⟩
  exact pure_sepConj_intro_left ⟨hm, hg, hi⟩
    (pure_sepConj_intro_left ⟨trivial, hm, hg, hi, hc1, hc2, hc3⟩ Entails.rfl)

theorem rr_tableBackingOwn_nonempty_facts (block : BitVec 64 → Nat → SepProp) (h : RawMapHdr)
    (entries : List Pure.BucketEntry) {k0 : Nat}
    (hne : entries ≠ []) (hlen : entries.length = 2 ^ k0) :
    TableBackingOwn block h entries ⊢
      ⌜h.bucketMask = BitVec.ofNat 64 (2 ^ k0 - 1) ∧
        h.items = BitVec.ofNat 64 (h.items.toNat)⌝ ∗
      TableBackingOwn block h entries := by
  have hempty_f : entries.isEmpty = false := List.isEmpty_eq_false_iff.mpr hne
  unfold TableBackingOwn
  rw [hempty_f]
  simp only [↓reduceIte, Bool.false_eq_true, hlen]
  apply pure_sepConj_elim_left
  intro hp
  exact pure_sepConj_intro_left ⟨hp.1, hp.2.2.1⟩
    (pure_sepConj_intro_left hp Entails.rfl)

theorem rr_tableBackingOwn_open_nonempty (block : BitVec 64 → Nat → SepProp) (h : RawMapHdr)
    (entries : List Pure.BucketEntry) (hne : entries ≠ []) :
    TableBackingOwn block h entries ⊢
      ⌜h.bucketMask = BitVec.ofNat 64 (entries.length - 1) ∧
        h.growthLeft = BitVec.ofNat 64 h.growthLeft.toNat ∧
        h.items = BitVec.ofNat 64 h.items.toNat ∧
        (h.ctrl - BitVec.ofNat 64 (16 * entries.length)) ≠ 0#64 ∧
        (h.ctrl - BitVec.ofNat 64 (16 * entries.length)).toNat % 16 = 0 ∧
        h.ctrl.toNat =
          (h.ctrl - BitVec.ofNat 64 (16 * entries.length)).toNat + 16 * entries.length ∧
        (h.ctrl - BitVec.ofNat 64 (16 * entries.length)).toNat +
            Pure.tableAllocBytes entries.length ≤ USER_VA_LIMIT ∧
        (h.ctrl - BitVec.ofNat 64 (16 * entries.length)).toNat +
            Pure.tableAllocBytes entries.length ≤ 2 ^ 64⌝ ∗
      block (h.ctrl - BitVec.ofNat 64 (16 * entries.length))
        (Pure.tableAllocBytes entries.length) ∗
      TableBucketsOwn h.ctrl entries ∗
      ptsTo h.ctrl .full
        (Pure.mirrorCtrlBytes entries.length (entries.map Pure.BucketEntry.ctrlByte)) := by
  have hempty_f : entries.isEmpty = false := List.isEmpty_eq_false_iff.mpr hne
  unfold TableBackingOwn
  rw [hempty_f]
  simp only [↓reduceIte, Bool.false_eq_true]
  exact Entails.rfl

theorem rr_tableBackingOwn_close_nonempty (block : BitVec 64 → Nat → SepProp) (h : RawMapHdr)
    (entries : List Pure.BucketEntry) (hne : entries ≠ []) :
    (⌜h.bucketMask = BitVec.ofNat 64 (entries.length - 1) ∧
        h.growthLeft = BitVec.ofNat 64 h.growthLeft.toNat ∧
        h.items = BitVec.ofNat 64 h.items.toNat ∧
        (h.ctrl - BitVec.ofNat 64 (16 * entries.length)) ≠ 0#64 ∧
        (h.ctrl - BitVec.ofNat 64 (16 * entries.length)).toNat % 16 = 0 ∧
        h.ctrl.toNat =
          (h.ctrl - BitVec.ofNat 64 (16 * entries.length)).toNat + 16 * entries.length ∧
        (h.ctrl - BitVec.ofNat 64 (16 * entries.length)).toNat +
            Pure.tableAllocBytes entries.length ≤ USER_VA_LIMIT ∧
        (h.ctrl - BitVec.ofNat 64 (16 * entries.length)).toNat +
            Pure.tableAllocBytes entries.length ≤ 2 ^ 64⌝ ∗
      block (h.ctrl - BitVec.ofNat 64 (16 * entries.length))
        (Pure.tableAllocBytes entries.length) ∗
      TableBucketsOwn h.ctrl entries ∗
      ptsTo h.ctrl .full
        (Pure.mirrorCtrlBytes entries.length (entries.map Pure.BucketEntry.ctrlByte))) ⊢
      TableBackingOwn block h entries := by
  have hempty_f : entries.isEmpty = false := List.isEmpty_eq_false_iff.mpr hne
  unfold TableBackingOwn
  rw [hempty_f]
  simp only [↓reduceIte, Bool.false_eq_true]
  exact Entails.rfl

theorem rr_ptsTo16_split_u64_pair (addr k v : BitVec 64) :
    ptsTo addr .full (leBytes64 k ++ leBytes64 v) =
      (ptsTo addr .full (leBytes64 k) ∗ ptsTo (addr + 8#64) .full (leBytes64 v)) := by
  have hl : (leBytes64 k).length = 8 := by simp
  rw [ptsTo_append (by simp), hl]

theorem rr_leBytes128_pair (k v : BitVec 64) :
    Arm64.leBytes128 (Arm64.word128OfBytesLE (leBytes64 k ++ leBytes64 v) 0) =
      leBytes64 k ++ leBytes64 v := by
  have h := AtomSep.Pure.leBytes128_word128OfBytesLE (xs := leBytes64 k ++ leBytes64 v) (off := 0) (by simp)
  rw [List.drop_zero, List.take_of_length_le (by simp)] at h
  exact h

end CaseStudies.Hashbrown.Proofs.V4

end
