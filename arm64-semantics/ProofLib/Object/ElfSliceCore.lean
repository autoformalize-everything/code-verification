/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Process.Elf64
public import ProofLib.Object.TypesCore

/-!
# ISA-Agnostic ELF64 Slice, `PT_LOAD`, & Interval-Disjointness Soundness (`ProofLib.Object.ElfSliceCore`)

- **Layer / Role**: Untrusted, pure, ISA-agnostic object-linking soundness infrastructure
  (`ProofLib.Object`, depending only on `AsmCore.Process.Elf64` and `ProofLib.Object.TypesCore` —
  zero ISA-specific and zero `Iris` imports).
- **Purpose & Key Exports**:
  1. Interval disjointness & bounds soundness (`IntervalDisjoint`, `sortedIntervalsOk_sound`,
     `rangesDisjointIn_sound`, `rangesDisjointIn_addr_ne`).
  2. Generic ELF64 `PT_LOAD` parsing & initial-memory soundness over any
     `cfg : AsmCore.Process.ElfArchConfig` (`ElfMemLoadedFor`, `readBytes_eq_of_read8`,
     `read32_eq_word32OfBytesLE`, `read64_eq_word64OfBytesLE`,
     `phdrMapsFileSlice_slice_length_for`, `phdrMapsFileSlice_sound_for`,
     `phdrMapsFileSlice_rx_sound_for`, `phdrMapsFileSlice_ro_strict_sound_for`,
     `phdrMapsFileSlice_rw_sound_for`, `phdrBssRange_sound_for`).
-/

public section

namespace AtomSep.ObjLink

/-! ## 1. Interval Disjointness & Bounds (`rangesDisjointIn_sound`) -/

/-- Propositional non-overlap of two `(base, len)` intervals in `Nat` address order. -/
@[expose] def IntervalDisjoint (x y : BitVec 64 × Nat) : Prop :=
  x.1.toNat + x.2 ≤ y.1.toNat ∨ y.1.toNat + y.2 ≤ x.1.toNat

private theorem intervalDisjoint_symm {x y : BitVec 64 × Nat} (h : IntervalDisjoint x y) :
    IntervalDisjoint y x :=
  h.symm

private theorem mergeIntervals_perm (xs ys : List (BitVec 64 × Nat)) :
    (mergeIntervals xs ys).Perm (xs ++ ys) := by
  induction xs generalizing ys with
  | nil => simp [mergeIntervals]
  | cons x xs' ih_xs =>
    induction ys with
    | nil =>
      simp [mergeIntervals, mergeIntervalsRight]
    | cons y ys' ih_ys =>
      simp only [mergeIntervals, mergeIntervalsRight]
      split
      · exact List.Perm.cons x (ih_xs (y :: ys'))
      · have hstep :
            (y :: mergeIntervalsRight x xs' (mergeIntervals xs') ys').Perm
              (y :: ((x :: xs') ++ ys')) := by
          apply List.Perm.cons y
          simpa [mergeIntervals] using ih_ys
        exact hstep.trans List.perm_middle.symm

private theorem mergeAdjacentPairs_flatten_perm :
    ∀ (runs : List (List (BitVec 64 × Nat))),
      (mergeAdjacentPairs runs).flatten.Perm runs.flatten
  | [] => List.Perm.nil
  | [r] => by simp [mergeAdjacentPairs]
  | r1 :: r2 :: rest => by
    simp only [mergeAdjacentPairs, List.flatten_cons]
    have h12 := mergeIntervals_perm r1 r2
    have hrest := mergeAdjacentPairs_flatten_perm rest
    simpa [List.append_assoc] using h12.append hrest

private theorem mergeAllRuns_perm :
    ∀ (fuel : Nat) (runs : List (List (BitVec 64 × Nat))),
      (mergeAllRuns fuel runs).Perm runs.flatten
  | _, [] => by simp [mergeAllRuns]
  | _, [r] => by simp [mergeAllRuns]
  | 0, _ :: _ :: _ => by simp [mergeAllRuns]
  | fuel + 1, r1 :: r2 :: rest => by
    simp only [mergeAllRuns]
    exact (mergeAllRuns_perm fuel (mergeAdjacentPairs (r1 :: r2 :: rest))).trans
      (mergeAdjacentPairs_flatten_perm (r1 :: r2 :: rest))

private theorem flatten_map_singleton :
    ∀ (ivs : List (BitVec 64 × Nat)), (ivs.map (fun x => [x])).flatten = ivs
  | [] => rfl
  | x :: xs => by simp [flatten_map_singleton xs]

private theorem sortIntervals_perm (ivs : List (BitVec 64 × Nat)) :
    (sortIntervals ivs).Perm ivs := by
  unfold sortIntervals
  simpa [flatten_map_singleton] using mergeAllRuns_perm ivs.length (ivs.map (fun x => [x]))

private theorem sortedIntervalsOk_tail {bound : Nat} :
    ∀ (x : BitVec 64 × Nat) (rest : List (BitVec 64 × Nat)),
      sortedIntervalsOk bound (x :: rest) = true → sortedIntervalsOk bound rest = true
  | (_, _), [], _ => rfl
  | (_, _), (_, _) :: _, h => by
    simp only [sortedIntervalsOk, Bool.and_eq_true] at h
    exact h.2

private theorem sortedIntervalsOk_head {bound : Nat} :
    ∀ (x : BitVec 64 × Nat) (rest : List (BitVec 64 × Nat)),
      sortedIntervalsOk bound (x :: rest) = true →
        x.1.toNat + x.2 ≤ bound ∧ ∀ y ∈ rest, x.1.toNat + x.2 ≤ y.1.toNat
  | (a, len₁), [], h => by
    simp only [sortedIntervalsOk, decide_eq_true_eq] at h
    exact ⟨h, by intro _ hy; cases hy⟩
  | (a, len₁), (b, len₂) :: rest', h => by
    simp only [sortedIntervalsOk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hab, htail⟩ := h
    obtain ⟨hb_bound, hb_all⟩ := sortedIntervalsOk_head (b, len₂) rest' htail
    refine ⟨by dsimp at hb_bound ⊢; omega, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact hab
    · have hby := hb_all y hy'
      dsimp at hby ⊢
      omega

private theorem sortedIntervalsOk_all_and_pairwise {bound : Nat} :
    ∀ (xs : List (BitVec 64 × Nat)),
      sortedIntervalsOk bound xs = true →
        (∀ x ∈ xs, x.1.toNat + x.2 ≤ bound) ∧ xs.Pairwise IntervalDisjoint
  | [], _ => ⟨(by intro _ hx; cases hx), List.Pairwise.nil⟩
  | x :: rest, h => by
    obtain ⟨hx_bound, hx_le⟩ := sortedIntervalsOk_head x rest h
    obtain ⟨hrest_bound, hrest_pw⟩ :=
      sortedIntervalsOk_all_and_pairwise rest (sortedIntervalsOk_tail x rest h)
    refine ⟨?_, List.Pairwise.cons ?_ hrest_pw⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hx_bound
      · exact hrest_bound y hy'
    · intro y hy
      exact Or.inl (hx_le y hy)

/-- Linear `O(n)` soundness of `sortedIntervalsOk` on pre-sorted interval lists (avoiding sorting). -/
theorem sortedIntervalsOk_sound {ivs : List (BitVec 64 × Nat)} {bound : Nat}
    (h : sortedIntervalsOk bound ivs = true) :
    (∀ x ∈ ivs, x.1.toNat + x.2 ≤ bound) ∧
    (∀ (i j : Nat) (hi : i < ivs.length) (hj : j < ivs.length),
      i ≠ j → IntervalDisjoint ivs[i] ivs[j]) := by
  obtain ⟨hall, hpw⟩ := sortedIntervalsOk_all_and_pairwise ivs h
  refine ⟨hall, ?_⟩
  intro i j hi hj hne
  rcases Nat.lt_or_gt_of_ne hne with hij | hji
  · exact List.pairwise_iff_getElem.mp hpw i j hi hj hij
  · exact intervalDisjoint_symm (List.pairwise_iff_getElem.mp hpw j i hj hi hji)

/-- Soundness of `rangesDisjointIn`: every interval fits below `bound` and distinct list entries
    have non-overlapping `Nat` ranges. -/
theorem rangesDisjointIn_sound {ivs : List (BitVec 64 × Nat)} {bound : Nat}
    (h : rangesDisjointIn ivs bound = true) :
    (∀ x ∈ ivs, x.1.toNat + x.2 ≤ bound) ∧
    (∀ (i j : Nat) (hi : i < ivs.length) (hj : j < ivs.length),
      i ≠ j → IntervalDisjoint ivs[i] ivs[j]) := by
  unfold rangesDisjointIn at h
  obtain ⟨hall_sorted, hpw_sorted⟩ := sortedIntervalsOk_all_and_pairwise (sortIntervals ivs) h
  have hperm := sortIntervals_perm ivs
  have hall : ∀ x ∈ ivs, x.1.toNat + x.2 ≤ bound := by
    intro x hx
    exact hall_sorted x (hperm.mem_iff.mpr hx)
  have hpw : ivs.Pairwise IntervalDisjoint :=
    (hperm.pairwise_iff (fun hxy => intervalDisjoint_symm hxy)).mp hpw_sorted
  refine ⟨hall, ?_⟩
  intro i j hi hj hne
  rcases Nat.lt_or_gt_of_ne hne with hij | hji
  · exact List.pairwise_iff_getElem.mp hpw i j hi hj hij
  · exact intervalDisjoint_symm (List.pairwise_iff_getElem.mp hpw j i hj hi hji)

/-- Pointwise 64-bit address disjointness for distinct intervals when `bound ≤ 2 ^ 64`. -/
theorem rangesDisjointIn_addr_ne {ivs : List (BitVec 64 × Nat)} {bound : Nat}
    (h : rangesDisjointIn ivs bound = true) (hbound : bound ≤ 2 ^ 64)
    {i j : Nat} (hi : i < ivs.length) (hj : j < ivs.length) (hne : i ≠ j)
    {k₁ k₂ : Nat} (hk₁ : k₁ < ivs[i].2) (hk₂ : k₂ < ivs[j].2) :
    ivs[i].1 + BitVec.ofNat 64 k₁ ≠ ivs[j].1 + BitVec.ofNat 64 k₂ := by
  obtain ⟨hall, hdisj⟩ := rangesDisjointIn_sound h
  have hbi : ivs[i].1.toNat + ivs[i].2 ≤ bound := hall ivs[i] (List.getElem_mem hi)
  have hbj : ivs[j].1.toNat + ivs[j].2 ≤ bound := hall ivs[j] (List.getElem_mem hj)
  have hrel := hdisj i j hi hj hne
  intro heq
  have hnat := congrArg BitVec.toNat heq
  have hm1 : (ivs[i].1 + BitVec.ofNat 64 k₁).toNat = ivs[i].1.toNat + k₁ := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have : k₁ < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt (by omega)]
  have hm2 : (ivs[j].1 + BitVec.ofNat 64 k₂).toNat = ivs[j].1.toNat + k₂ := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have : k₂ < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt (by omega)]
  rw [hm1, hm2] at hnat
  unfold IntervalDisjoint at hrel
  rcases hrel with hle | hle <;> omega

/-! ## 2. Generic ELF64 `PT_LOAD` & `ElfImage.parseFor` / Memory-Loading Soundness -/

private theorem except_ite_error_ok {ε α : Type} {P : Prop} [Decidable P]
    {msg : ε} {k : Except ε α} {v : α}
    (h : (if P then Except.error msg else k) = Except.ok v) :
    ¬P ∧ k = Except.ok v := by
  by_cases hp : P
  · simp [hp] at h
  · simp [hp] at h
    exact ⟨hp, h⟩

private theorem except_bind_ok {ε α β : Type} {m : Except ε α} {f : α → Except ε β} {v : β}
    (h : (m >>= f) = Except.ok v) :
    ∃ x, m = Except.ok x ∧ f x = Except.ok v := by
  cases m with
  | error e => simp [Bind.bind, Except.bind] at h
  | ok x => exact ⟨x, rfl, h⟩

private theorem listReadU16LE_drop (bs : List (BitVec 8)) (off : Nat) :
    AsmCore.Process.listReadU16LE bs off = AsmCore.Process.listReadU16LE (bs.drop off) 0 := by
  simp [AsmCore.Process.listReadU16LE]

private theorem listReadU32LE_drop (bs : List (BitVec 8)) (off : Nat) :
    AsmCore.Process.listReadU32LE bs off = AsmCore.Process.listReadU32LE (bs.drop off) 0 := by
  simp [AsmCore.Process.listReadU32LE, AsmCore.Process.listReadU16LE, List.drop_drop]

private theorem listReadU64LE_drop (bs : List (BitVec 8)) (off : Nat) :
    AsmCore.Process.listReadU64LE bs off = AsmCore.Process.listReadU64LE (bs.drop off) 0 := by
  simp [AsmCore.Process.listReadU64LE, AsmCore.Process.listReadU32LE,
    AsmCore.Process.listReadU16LE, List.drop_drop, Nat.add_comm, Nat.add_left_comm]

private theorem listReadU16LE_take_zero (xs : List (BitVec 8)) {k : Nat} (hk : 2 ≤ k) :
    AsmCore.Process.listReadU16LE (xs.take k) 0 = AsmCore.Process.listReadU16LE xs 0 := by
  rcases xs with _ | ⟨b0, _ | ⟨b1, rest⟩⟩
  · simp [AsmCore.Process.listReadU16LE]
  · rw [List.take_of_length_le (by simp; omega)]
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    simp [AsmCore.Process.listReadU16LE]

private theorem listReadU32LE_take_zero (xs : List (BitVec 8)) {k : Nat} (hk : 4 ≤ k) :
    AsmCore.Process.listReadU32LE (xs.take k) 0 = AsmCore.Process.listReadU32LE xs 0 := by
  rcases xs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩
  · simp [AsmCore.Process.listReadU32LE]
  · rw [List.take_of_length_le (by simp; omega)]
  · rw [List.take_of_length_le (by simp; omega)]
  · rw [List.take_of_length_le (by simp; omega)]
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩
    simp [AsmCore.Process.listReadU32LE]

private theorem listReadU64LE_take_zero (xs : List (BitVec 8)) {k : Nat} (hk : 8 ≤ k) :
    AsmCore.Process.listReadU64LE (xs.take k) 0 = AsmCore.Process.listReadU64LE xs 0 := by
  rcases xs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, rest⟩⟩⟩⟩⟩⟩⟩⟩
  · simp [AsmCore.Process.listReadU64LE]
  · rw [List.take_of_length_le (by simp; omega)]
  · rw [List.take_of_length_le (by simp; omega)]
  · rw [List.take_of_length_le (by simp; omega)]
  · rw [List.take_of_length_le (by simp; omega)]
  · rw [List.take_of_length_le (by simp; omega)]
  · rw [List.take_of_length_le (by simp; omega)]
  · rw [List.take_of_length_le (by simp; omega)]
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 8 := ⟨k - 8, by omega⟩
    simp [AsmCore.Process.listReadU64LE]

theorem listReadU16LE_take (bs : List (BitVec 8)) {off n : Nat} (h : off + 2 ≤ n) :
    AsmCore.Process.listReadU16LE (bs.take n) off = AsmCore.Process.listReadU16LE bs off := by
  rw [listReadU16LE_drop, List.drop_take, listReadU16LE_take_zero (bs.drop off) (by omega),
    ← listReadU16LE_drop]

theorem listReadU32LE_take (bs : List (BitVec 8)) {off n : Nat} (h : off + 4 ≤ n) :
    AsmCore.Process.listReadU32LE (bs.take n) off = AsmCore.Process.listReadU32LE bs off := by
  rw [listReadU32LE_drop, List.drop_take, listReadU32LE_take_zero (bs.drop off) (by omega),
    ← listReadU32LE_drop]

theorem listReadU64LE_take (bs : List (BitVec 8)) {off n : Nat} (h : off + 8 ≤ n) :
    AsmCore.Process.listReadU64LE (bs.take n) off = AsmCore.Process.listReadU64LE bs off := by
  rw [listReadU64LE_drop, List.drop_take, listReadU64LE_take_zero (bs.drop off) (by omega),
    ← listReadU64LE_drop]

private theorem mem_insertRegionSorted (r x : AsmCore.Snapshot.Region)
    (rs : List AsmCore.Snapshot.Region) :
    x ∈ AsmCore.Process.insertRegionSorted r rs ↔ x = r ∨ x ∈ rs := by
  induction rs with
  | nil => simp [AsmCore.Process.insertRegionSorted]
  | cons q qs ih =>
    simp only [AsmCore.Process.insertRegionSorted]
    split
    · simp
    · simp [ih, or_left_comm]

private theorem parseProgramHeader_subset {cfg : AsmCore.Process.ElfArchConfig}
    {bytes : List (BitVec 8)} {fileSize : Nat}
    {ph : List (BitVec 8)} {ePhoff ePhBytes : Nat}
    {accRegs regs' : List AsmCore.Snapshot.Region}
    {accPhdr phdr' : BitVec 64} {accMax mx' : Nat}
    (h : AsmCore.Process.parseProgramHeaderFor cfg bytes fileSize ph
        ePhoff ePhBytes accRegs accPhdr accMax = Except.ok (regs', phdr', mx')) :
    ∀ r ∈ accRegs, r ∈ regs' := by
  unfold AsmCore.Process.parseProgramHeaderFor at h
  cases h0 : (AsmCore.Process.listReadU32LE ph 0 == 0)
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
    cases h2 : (AsmCore.Process.listReadU32LE ph 0 == 2)
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
      cases h3 : (AsmCore.Process.listReadU32LE ph 0 == 3)
      · simp only [h3, Bool.false_eq_true, ↓reduceIte] at h
        cases h6 : (AsmCore.Process.listReadU32LE ph 0 == 6)
        · simp only [h6, Bool.false_eq_true, ↓reduceIte] at h
          cases hgs : (AsmCore.Process.listReadU32LE ph 0 == 0x6474e551)
          · simp only [hgs, Bool.false_eq_true, ↓reduceIte] at h
            cases hign : (AsmCore.Process.listReadU32LE ph 0 == 4 ||
                AsmCore.Process.listReadU32LE ph 0 == 7 ||
                AsmCore.Process.listReadU32LE ph 0 == 0x6474e550 ||
                AsmCore.Process.listReadU32LE ph 0 == 0x6474e552 ||
                AsmCore.Process.listReadU32LE ph 0 == 0x6474e553 ||
                (cfg.acceptArmExidx && AsmCore.Process.listReadU32LE ph 0 == 0x70000002))
            · simp only [hign, Bool.false_eq_true, ↓reduceIte] at h
              cases h1 : (AsmCore.Process.listReadU32LE ph 0 == 1)
              · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
                cases h
              · simp only [h1, ↓reduceIte] at h
                cases hm0 : (AsmCore.Process.listReadU64LE ph 40 == 0)
                · simp only [hm0, Bool.false_eq_true, ↓reduceIte] at h
                  obtain ⟨_, h⟩ := except_ite_error_ok h
                  obtain ⟨_, h⟩ := except_ite_error_ok h
                  obtain ⟨_, h⟩ := except_ite_error_ok h
                  obtain ⟨_, h⟩ := except_ite_error_ok h
                  obtain ⟨_, h⟩ := except_ite_error_ok h
                  obtain ⟨_, h⟩ := except_ite_error_ok h
                  obtain ⟨_, h⟩ := except_ite_error_ok h
                  obtain ⟨_, h⟩ := except_ite_error_ok h
                  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, _, _⟩ := h
                  exact fun r hr => (mem_insertRegionSorted _ r accRegs).mpr (Or.inr hr)
                · simp only [hm0, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, _, _⟩ := h; exact fun _ hr => hr
            · simp only [hign, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, _, _⟩ := h; exact fun _ hr => hr
          · simp only [hgs, ↓reduceIte] at h
            cases hgx : ((AsmCore.Process.listReadU32LE ph 4 &&& 1) != 0)
            · simp only [hgx, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq,
                Prod.mk.injEq] at h
              obtain ⟨rfl, _, _⟩ := h; exact fun _ hr => hr
            · simp only [hgx, ↓reduceIte] at h; cases h
        · simp only [h6, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, _, _⟩ := h; exact fun _ hr => hr
      · simp only [h3, ↓reduceIte] at h; cases h
    · simp only [h2, ↓reduceIte] at h; cases h
  · simp only [h0, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _, _⟩ := h; exact fun _ hr => hr

private theorem parseProgramHeaders_subset {cfg : AsmCore.Process.ElfArchConfig}
    {bytes : List (BitVec 8)} {fileSize ePhoff ePhBytes : Nat} :
    ∀ (n : Nat) (phTable : List (BitVec 8)) (accRegs regs : List AsmCore.Snapshot.Region)
      (accPhdr phdr : BitVec 64) (accMax mx : Nat),
      AsmCore.Process.parseProgramHeadersFor cfg bytes fileSize ePhoff ePhBytes
        n phTable accRegs accPhdr accMax = Except.ok (regs, phdr, mx) →
      ∀ r ∈ accRegs, r ∈ regs
  | 0, _, accRegs, regs, _, _, _, _, h => by
    simp only [AsmCore.Process.parseProgramHeadersFor, pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, _, _⟩ := h
    exact fun _ hr => hr
  | n + 1, phTable, accRegs, regs, accPhdr, phdr, accMax, mx, h => by
    simp only [AsmCore.Process.parseProgramHeadersFor] at h
    obtain ⟨⟨regs1, phdr1, mx1⟩, h1, h2⟩ := except_bind_ok h
    have hsub1 := parseProgramHeader_subset h1
    have hsub2 := parseProgramHeaders_subset n (phTable.drop 56) regs1 regs phdr1 phdr mx1 mx h2
    exact fun r hr => hsub2 r (hsub1 r hr)

/-- Extracted segment data for a validated `PT_LOAD` program header with `p_memsz > 0`. -/
private structure ParsedPtLoadSeg (cfg : AsmCore.Process.ElfArchConfig)
    (bytes : List (BitVec 8)) (ph : List (BitVec 8))
    (reg : AsmCore.Snapshot.Region) : Prop where
  pFlags_eq : reg.perm =
    { r := (AsmCore.Process.listReadU32LE ph 4 &&& 4) != 0
      w := (AsmCore.Process.listReadU32LE ph 4 &&& 2) != 0
      x := (AsmCore.Process.listReadU32LE ph 4 &&& 1) != 0 }
  pOffset_bound :
    AsmCore.Process.listReadU64LE ph 8 + AsmCore.Process.listReadU64LE ph 32 ≤ bytes.length
  pFilesz_le_pMemsz :
    AsmCore.Process.listReadU64LE ph 32 ≤ AsmCore.Process.listReadU64LE ph 40
  pVaddr_ge_page :
    AsmCore.Obj.pageSize ≤ AsmCore.Process.listReadU64LE ph 16
  congruent :
    AsmCore.Process.listReadU64LE ph 16 % AsmCore.Obj.pageSize =
      AsmCore.Process.listReadU64LE ph 8 % AsmCore.Obj.pageSize
  pageEnd_bound :
    AsmCore.Process.pageAlignUp
      (AsmCore.Process.listReadU64LE ph 16 + AsmCore.Process.listReadU64LE ph 40) ≤
      cfg.vaLimit.toNat
  start_eq :
    reg.start = BitVec.ofNat 64 (AsmCore.Process.pageAlignDown (AsmCore.Process.listReadU64LE ph 16))
  bytes_eq :
    let pOffset := AsmCore.Process.listReadU64LE ph 8
    let pVaddr := AsmCore.Process.listReadU64LE ph 16
    let pFilesz := AsmCore.Process.listReadU64LE ph 32
    let pMemsz := AsmCore.Process.listReadU64LE ph 40
    let pageStart := AsmCore.Process.pageAlignDown pVaddr
    let lead := pVaddr - pageStart
    let pageEnd := AsmCore.Process.pageAlignUp (pVaddr + pMemsz)
    let regionSize := pageEnd - pageStart
    reg.bytes =
      if pFilesz == pMemsz then
        let fileStart := pOffset - lead
        let avail := Nat.min regionSize (bytes.length - fileStart)
        let fileBytes := (bytes.drop fileStart).take avail
        let padLen := regionSize - avail
        if padLen == 0 then fileBytes else fileBytes ++ List.replicate padLen 0#8
      else if pFilesz > 0 then
        let fileStart := pOffset - lead
        let fileLen := (pOffset + pFilesz) - fileStart
        let fileBytes := (bytes.drop fileStart).take fileLen
        let tailLen := pageEnd - (pVaddr + pFilesz)
        if tailLen == 0 then fileBytes else fileBytes ++ List.replicate tailLen 0#8
      else
        List.replicate regionSize 0#8

private theorem parseProgramHeader_ptLoad_ok {cfg : AsmCore.Process.ElfArchConfig}
    {bytes : List (BitVec 8)} {ph : List (BitVec 8)}
    {ePhoff ePhBytes : Nat} {accRegs regs' : List AsmCore.Snapshot.Region}
    {accPhdr phdr' : BitVec 64} {accMax mx' : Nat}
    (h : AsmCore.Process.parseProgramHeaderFor cfg bytes bytes.length ph
        ePhoff ePhBytes accRegs accPhdr accMax = Except.ok (regs', phdr', mx'))
    (htype : AsmCore.Process.listReadU32LE ph 0 = 1)
    (hmemsz : AsmCore.Process.listReadU64LE ph 40 > 0) :
    ∃ reg ∈ regs', ParsedPtLoadSeg cfg bytes ph reg := by
  unfold AsmCore.Process.parseProgramHeaderFor at h
  have hnot0 : (AsmCore.Process.listReadU32LE ph 0 == 0) = false := by simp [htype]
  have hnot2 : (AsmCore.Process.listReadU32LE ph 0 == 2) = false := by simp [htype]
  have hnot3 : (AsmCore.Process.listReadU32LE ph 0 == 3) = false := by simp [htype]
  have hnot6 : (AsmCore.Process.listReadU32LE ph 0 == 6) = false := by simp [htype]
  have hnotGs : (AsmCore.Process.listReadU32LE ph 0 == 0x6474e551) = false := by simp [htype]
  have hnotIgn :
      ((AsmCore.Process.listReadU32LE ph 0 == 4 || AsmCore.Process.listReadU32LE ph 0 == 7 ||
        AsmCore.Process.listReadU32LE ph 0 == 0x6474e550 ||
        AsmCore.Process.listReadU32LE ph 0 == 0x6474e552 ||
        AsmCore.Process.listReadU32LE ph 0 == 0x6474e553 ||
        (cfg.acceptArmExidx && AsmCore.Process.listReadU32LE ph 0 == 0x70000002))) = false := by
    simp [htype]
  have his1 : (AsmCore.Process.listReadU32LE ph 0 == 1) = true := by simp [htype]
  have hm0 : (AsmCore.Process.listReadU64LE ph 40 == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
  simp only [hnot0, hnot2, hnot3, hnot6, hnotGs, hnotIgn, his1, hm0, Bool.false_eq_true,
    ↓reduceIte] at h
  obtain ⟨hg1, h⟩ := except_ite_error_ok h
  obtain ⟨hg2, h⟩ := except_ite_error_ok h
  obtain ⟨hg3, h⟩ := except_ite_error_ok h
  obtain ⟨hg4, h⟩ := except_ite_error_ok h
  obtain ⟨_, h⟩ := except_ite_error_ok h
  obtain ⟨_, h⟩ := except_ite_error_ok h
  obtain ⟨_, h⟩ := except_ite_error_ok h
  obtain ⟨hg8, h⟩ := except_ite_error_ok h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨hregs, _, _⟩ := h
  subst hregs
  refine ⟨_, (mem_insertRegionSorted _ _ accRegs).mpr (Or.inl rfl), ?_⟩
  refine ⟨rfl, by omega, by omega, by omega, ?_, by omega, rfl, rfl⟩
  simp only [Bool.not_eq_true, bne_eq_false_iff_eq] at hg4
  exact hg4

private theorem parseProgramHeaders_find {cfg : AsmCore.Process.ElfArchConfig}
    {bytes : List (BitVec 8)} {ePhoff ePhBytes : Nat}
    {pred : List (BitVec 8) → Bool}
    (hpred_take : ∀ (ph : List (BitVec 8)) (m : Nat), 56 ≤ m → pred (ph.take m) = pred ph)
    (hpred_ptLoad : ∀ (ph : List (BitVec 8)), pred ph = true →
      AsmCore.Process.listReadU32LE ph 0 = 1 ∧ AsmCore.Process.listReadU64LE ph 40 > 0) :
    ∀ (n : Nat) (phElf : List (BitVec 8)) (m : Nat)
      (accRegs regs : List AsmCore.Snapshot.Region) (accPhdr phdr : BitVec 64) (accMax mx : Nat),
      56 * n ≤ m →
      anyProgramHeader pred n (phElf.take m) = true →
      AsmCore.Process.parseProgramHeadersFor cfg bytes bytes.length
        ePhoff ePhBytes n phElf accRegs accPhdr accMax = Except.ok (regs, phdr, mx) →
      ∃ ph reg, pred ph = true ∧ reg ∈ regs ∧ ParsedPtLoadSeg cfg bytes ph reg
  | 0, _, _, _, _, _, _, _, _, _, hany, _ => by
    simp [anyProgramHeader] at hany
  | n + 1, phElf, m, accRegs, regs, accPhdr, phdr, accMax, mx, hlen, hany, hparse => by
    simp only [anyProgramHeader, Bool.or_eq_true] at hany
    simp only [AsmCore.Process.parseProgramHeadersFor] at hparse
    obtain ⟨⟨regs1, phdr1, mx1⟩, h1, h2⟩ := except_bind_ok hparse
    rcases hany with hhead | htail
    · rw [hpred_take phElf m (by omega)] at hhead
      obtain ⟨htype, hmemsz⟩ := hpred_ptLoad phElf hhead
      obtain ⟨reg, hmem1, hpt⟩ := parseProgramHeader_ptLoad_ok h1 htype hmemsz
      have hmem :=
        parseProgramHeaders_subset n (phElf.drop 56) regs1 regs phdr1 phdr mx1 mx h2 reg hmem1
      exact ⟨phElf, reg, hhead, hmem, hpt⟩
    · rw [List.drop_take] at htail
      exact parseProgramHeaders_find hpred_take hpred_ptLoad n (phElf.drop 56) (m - 56)
        regs1 regs phdr1 phdr mx1 mx (by omega) htail h2

private theorem parseFor_ok_extract {cfg : AsmCore.Process.ElfArchConfig}
    {elfBytes : List (BitVec 8)} {img : AsmCore.Process.ElfImage}
    (hparse : AsmCore.Process.ElfImage.parseFor cfg elfBytes = Except.ok img) :
    ∃ phdrVaddr maxEnd,
      AsmCore.Process.parseProgramHeadersFor cfg elfBytes elfBytes.length
        (AsmCore.Process.listReadU64LE elfBytes 32)
        (AsmCore.Process.listReadU16LE elfBytes 56 * 56)
        (AsmCore.Process.listReadU16LE elfBytes 56)
        (elfBytes.drop (AsmCore.Process.listReadU64LE elfBytes 32)) [] 0#64 0 =
          Except.ok (img.segments, phdrVaddr, maxEnd) ∧
      img.WellFormedFor cfg = true := by
  unfold AsmCore.Process.ElfImage.parseFor at hparse
  dsimp only at hparse
  obtain ⟨_, hparse⟩ := except_ite_error_ok hparse
  obtain ⟨_, hparse⟩ := except_ite_error_ok hparse
  obtain ⟨_, hparse⟩ := except_ite_error_ok hparse
  obtain ⟨_, hparse⟩ := except_ite_error_ok hparse
  obtain ⟨_, hparse⟩ := except_ite_error_ok hparse
  obtain ⟨_, hparse⟩ := except_ite_error_ok hparse
  obtain ⟨_, hparse⟩ := except_ite_error_ok hparse
  obtain ⟨_, hparse⟩ := except_ite_error_ok hparse
  obtain ⟨_, hparse⟩ := except_ite_error_ok hparse
  obtain ⟨_, hparse⟩ := except_ite_error_ok hparse
  obtain ⟨_, hparse⟩ := except_ite_error_ok hparse
  obtain ⟨_, hparse⟩ := except_ite_error_ok hparse
  obtain ⟨_, hparse⟩ := except_ite_error_ok hparse
  obtain ⟨⟨regions, phdrVaddr, maxEnd⟩, hphdrs, hparse⟩ := except_bind_ok hparse
  obtain ⟨symbols, _, hparse⟩ := except_bind_ok hparse
  obtain ⟨hnwf, hparse⟩ := except_ite_error_ok hparse
  simp only [pure, Except.pure, Except.ok.injEq] at hparse
  subst hparse
  simp only [Bool.not_eq_true, Bool.not_eq_false'] at hnwf
  exact ⟨phdrVaddr, maxEnd, hphdrs, hnwf⟩

private theorem regionsDisjointAndAligned_tail {cfg : AsmCore.Process.ElfArchConfig}
    {r : AsmCore.Snapshot.Region} :
    ∀ {rs : List AsmCore.Snapshot.Region},
      AsmCore.Process.regionsDisjointAndAlignedFor cfg (r :: rs) = true →
      AsmCore.Process.regionsDisjointAndAlignedFor cfg rs = true
  | [], _ => rfl
  | _ :: _, h => by
    simp only [AsmCore.Process.regionsDisjointAndAlignedFor, Bool.and_eq_true] at h
    exact h.2

private theorem regionsDisjointAndAligned_head {cfg : AsmCore.Process.ElfArchConfig} :
    ∀ (r : AsmCore.Snapshot.Region) (rs : List AsmCore.Snapshot.Region),
      AsmCore.Process.regionsDisjointAndAlignedFor cfg (r :: rs) = true →
      AsmCore.Process.regionAlignedValidFor cfg r = true ∧
        ∀ q ∈ rs, r.start.toNat + r.bytes.length ≤ q.start.toNat
  | r, [], h => by
    simp only [AsmCore.Process.regionsDisjointAndAlignedFor] at h
    exact ⟨h, by intro _ hq; cases hq⟩
  | r, q :: qs, h => by
    simp only [AsmCore.Process.regionsDisjointAndAlignedFor, Bool.and_eq_true,
      decide_eq_true_eq] at h
    obtain ⟨⟨hval, hrq⟩, htail⟩ := h
    obtain ⟨hqval, hqall⟩ := regionsDisjointAndAligned_head q qs htail
    simp only [AsmCore.Process.regionAlignedValidFor, Bool.and_eq_true, decide_eq_true_eq] at hqval
    have hqpos : q.bytes.length > 0 := hqval.1.1.1.1.2
    refine ⟨hval, ?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact hrq
    · have hqz := hqall z hz'
      omega

private theorem bv64_sub_toNat_lt_iff {a start : BitVec 64} {len : Nat}
    (hbound : start.toNat + len ≤ 2 ^ 64) :
    (a - start).toNat < len ↔ start.toNat ≤ a.toNat ∧ a.toNat < start.toNat + len := by
  have ha : a.toNat < 2 ^ 64 := a.isLt
  have hs : start.toNat < 2 ^ 64 := start.isLt
  rw [BitVec.toNat_sub]
  omega

private theorem loadCellAt_of_mem_segments {cfg : AsmCore.Process.ElfArchConfig}
    {reg : AsmCore.Snapshot.Region} {a : BitVec 64}
    (extra : List AsmCore.Snapshot.Region) :
    ∀ (segs : List AsmCore.Snapshot.Region),
      AsmCore.Process.regionsDisjointAndAlignedFor cfg segs = true →
      reg ∈ segs →
      (hlo : reg.start.toNat ≤ a.toNat) →
      (hhi : a.toNat < reg.start.toNat + reg.bytes.length) →
      ∃ vm : AsmCore.LinuxVmMeta,
        vm.lazyFree = false ∧
        AsmCore.Snapshot.loadCellAt (segs ++ extra) a =
          some (some (reg.perm, vm), reg.bytes[a.toNat - reg.start.toNat]'(by omega))
  | [], _, hmem, _, _ => by cases hmem
  | q :: qs, hdisj, hmem, hlo, hhi => by
    obtain ⟨hqval, hqall⟩ := regionsDisjointAndAligned_head q qs hdisj
    simp only [AsmCore.Process.regionAlignedValidFor, Bool.and_eq_true, decide_eq_true_eq] at hqval
    have hva : cfg.vaLimit.toNat < 2 ^ 64 := cfg.vaLimit.isLt
    have hqbound : q.start.toNat + q.bytes.length ≤ 2 ^ 64 := by
      have h1 : q.start.toNat + q.bytes.length ≤ cfg.vaLimit.toNat := hqval.1.1.2
      omega
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · have hlt : (a - reg.start).toNat < reg.bytes.length :=
        (bv64_sub_toNat_lt_iff hqbound).mpr ⟨hlo, hhi⟩
      have hsub : (a - reg.start).toNat = a.toNat - reg.start.toNat := by
        have ha : a.toNat < 2 ^ 64 := a.isLt
        rw [BitVec.toNat_sub]; omega
      refine ⟨{ anon := if (a - reg.start).toNat < reg.nonAnonLen then false else true, lazyFree := false },
        rfl, ?_⟩
      unfold AsmCore.Snapshot.loadCellAt
      rw [List.cons_append, List.findSome?_cons]
      simp only [hlt, ↓reduceDIte]
      simp [hsub]
    · have hqle : q.start.toNat + q.bytes.length ≤ reg.start.toNat := hqall reg hmem'
      have hnlt : ¬((a - q.start).toNat < q.bytes.length) := by
        rw [bv64_sub_toNat_lt_iff hqbound]
        omega
      have hstep : AsmCore.Snapshot.loadCellAt ((q :: qs) ++ extra) a =
          AsmCore.Snapshot.loadCellAt (qs ++ extra) a := by
        unfold AsmCore.Snapshot.loadCellAt
        rw [List.cons_append, List.findSome?_cons]
        simp only [hnlt, ↓reduceDIte]
      rw [hstep]
      exact loadCellAt_of_mem_segments extra qs (regionsDisjointAndAligned_tail hdisj) hmem' hlo hhi

private theorem mapZero_cells_of_some
    {f : BitVec 64 → Option (Option (AsmCore.Perm × AsmCore.LinuxVmMeta) × BitVec 8)}
    {base : BitVec 64} {len : Nat} {a : BitVec 64}
    {pv : AsmCore.Perm × AsmCore.LinuxVmMeta} {b : BitVec 8}
    (hf : f a = some (some pv, b)) :
    (AsmCore.Mem.mapZero ⟨f⟩ base len).cells a = some (some pv, b) := by
  simp [AsmCore.Mem.mapZero, AsmCore.Mem.perm, hf]

/-- Pure ISA-agnostic memory-loading witness satisfied by ISA `loadState` implementations. -/
@[expose] def ElfMemLoadedFor (cfg : AsmCore.Process.ElfArchConfig)
    (img : AsmCore.Process.ElfImage) (_inputs : AsmCore.Process.ProcessInputs)
    (mem : AsmCore.Memory) : Prop :=
  img.WellFormedFor cfg = true ∧
  ∃ (stackRegion : AsmCore.Snapshot.Region) (stackBase : BitVec 64) (stackLen : Nat),
    mem = AsmCore.Mem.mapZero ⟨AsmCore.Snapshot.loadCellAt (img.segments ++ [stackRegion])⟩
      stackBase stackLen

private theorem memLoaded_cell_of_mem_segments {cfg : AsmCore.Process.ElfArchConfig}
    {img : AsmCore.Process.ElfImage} {inputs : AsmCore.Process.ProcessInputs}
    {mem : AsmCore.Memory} {reg : AsmCore.Snapshot.Region} {a : BitVec 64}
    (hload : ElfMemLoadedFor cfg img inputs mem)
    (hmem : reg ∈ img.segments)
    (hlo : reg.start.toNat ≤ a.toNat)
    (hhi : a.toNat < reg.start.toNat + reg.bytes.length) :
    reg.start.toNat + reg.bytes.length ≤ img.brkStart.toNat ∧
    mem.perm a = some reg.perm ∧
    mem.isLazyFree a = false ∧
    mem.read8 a = reg.bytes[a.toNat - reg.start.toNat]'(by omega) := by
  obtain ⟨hwf, stackRegion, stackBase, stackLen, hmem_eq⟩ := hload
  simp only [AsmCore.Process.ElfImage.WellFormedFor,
    Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
  have hdisj : AsmCore.Process.regionsDisjointAndAlignedFor cfg img.segments = true := hwf.1.1.1.2
  have hbrk : reg.start.toNat + reg.bytes.length ≤ img.brkStart.toNat := hwf.2 reg hmem
  obtain ⟨vm, hlazy, hcell⟩ :=
    loadCellAt_of_mem_segments [stackRegion] img.segments hdisj hmem hlo hhi
  have hm_cells := mapZero_cells_of_some (base := stackBase) (len := stackLen) hcell
  rw [hmem_eq]
  refine ⟨hbrk, ?_, ?_, ?_⟩
  · simp [AsmCore.Mem.perm, hm_cells]
  · simp [AsmCore.Mem.isLazyFree, hm_cells, hlazy]
  · simp [AsmCore.Mem.read8, hm_cells]

/-- Read a contiguous byte slice `bs` from `m` when pointwise `read8` matches `bs[i]`. -/
theorem readBytes_eq_of_read8 (m : AsmCore.Memory) (base : BitVec 64) (bs : List (BitVec 8))
    (h : ∀ (i : Nat) (hi : i < bs.length), m.read8 (base + BitVec.ofNat 64 i) = bs[i]) :
    m.readBytes base bs.length = bs := by
  induction bs generalizing base with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.length_cons, AsmCore.Mem.readBytes]
    have h0 : m.read8 base = b := by
      have := h 0 (by simp)
      simpa using this
    have hrest : m.readBytes (base + 1#64) rest.length = rest := by
      apply ih
      intro i hi
      have hstep := h (i + 1) (by simp; omega)
      have haddr : base + 1#64 + BitVec.ofNat 64 i = base + BitVec.ofNat 64 (i + 1) := by
        rw [BitVec.add_assoc]
        congr 1
        apply BitVec.eq_of_toNat_eq
        simp [Nat.add_comm]
      rw [haddr]
      simpa using hstep
    rw [h0, hrest]

/-- Pointwise `read8` agreement over `slice` lifts to 32-bit little-endian `read32` at `off`. -/
theorem read32_eq_word32OfBytesLE (m : AsmCore.Memory) (base : BitVec 64)
    (slice : List (BitVec 8)) (off : Nat)
    (hread : ∀ (i : Nat) (hi : i < slice.length), m.read8 (base + BitVec.ofNat 64 i) = slice[i])
    (hoff : off + 4 ≤ slice.length) :
    m.read32 (base + BitVec.ofNat 64 off) = AsmCore.word32OfBytesLE slice off := by
  have hbyte : ∀ (k : Nat), k < 4 →
      m.read8 (base + BitVec.ofNat 64 off + BitVec.ofNat 64 k) = slice.getD (off + k) 0#8 := by
    intro k hk
    have haddr : base + BitVec.ofNat 64 off + BitVec.ofNat 64 k =
        base + BitVec.ofNat 64 (off + k) := by
      rw [BitVec.add_assoc]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, Nat.add_mod_mod, Nat.mod_add_mod]
    rw [haddr, hread (off + k) (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega)]
    rfl
  have h0 : m.read8 (base + BitVec.ofNat 64 off + 0#64) = slice.getD (off + 0) 0#8 := hbyte 0 (by omega)
  have h1 : m.read8 (base + BitVec.ofNat 64 off + 1#64) = slice.getD (off + 1) 0#8 := hbyte 1 (by omega)
  have h2 : m.read8 (base + BitVec.ofNat 64 off + 2#64) = slice.getD (off + 2) 0#8 := hbyte 2 (by omega)
  have h3 : m.read8 (base + BitVec.ofNat 64 off + 3#64) = slice.getD (off + 3) 0#8 := hbyte 3 (by omega)
  unfold AsmCore.Mem.read32 AsmCore.word32OfBytesLE
  dsimp only
  rw [h0, h1, h2, h3]
  simp only [Nat.add_zero]

private theorem bv32_append4_bytes (hi : BitVec 32) (b3 b2 b1 b0 : BitVec 8) :
    hi ++ b3 ++ b2 ++ b1 ++ b0 = hi ++ (b3 ++ b2 ++ b1 ++ b0) := by
  ext i hlt
  simp only [BitVec.getElem_append]
  by_cases h0 : i < 8
  · have h32 : i < 32 := by omega
    simp [h0, h32]
  · by_cases h1 : i < 16
    · have h32 : i < 32 := by omega
      have h1' : i - 8 < 8 := by omega
      simp [h0, h1', h32]
    · by_cases h2 : i < 24
      · have h32 : i < 32 := by omega
        have hn1 : ¬(i - 8 < 8) := by omega
        have h2' : i - 8 - 8 < 8 := by omega
        simp [h0, hn1, h2', h32]
      · by_cases h3 : i < 32
        · have hn1 : ¬(i - 8 < 8) := by omega
          have hn2 : ¬(i - 8 - 8 < 8) := by omega
          have h3' : i - 8 - 8 - 8 < 8 := by omega
          simp [h0, hn1, hn2, h3, h3']
        · have hn1 : ¬(i - 8 < 8) := by omega
          have hn2 : ¬(i - 8 - 8 < 8) := by omega
          have hn3 : ¬(i - 8 - 8 - 8 < 8) := by omega
          have hidx : i - 8 - 8 - 8 - 8 = i - 32 := by omega
          simp [h0, hn1, hn2, hn3, h3, hidx]

/-- Pointwise `read8` agreement over `slice` lifts to 64-bit little-endian `read64` at `off`. -/
theorem read64_eq_word64OfBytesLE (m : AsmCore.Memory) (base : BitVec 64)
    (slice : List (BitVec 8)) (off : Nat)
    (hread : ∀ (i : Nat) (hi : i < slice.length), m.read8 (base + BitVec.ofNat 64 i) = slice[i])
    (hoff : off + 8 ≤ slice.length) :
    m.read64 (base + BitVec.ofNat 64 off) = AsmCore.word64OfBytesLE slice off := by
  have hbyte : ∀ (k : Nat), k < 8 →
      m.read8 (base + BitVec.ofNat 64 off + BitVec.ofNat 64 k) = slice.getD (off + k) 0#8 := by
    intro k hk
    have haddr : base + BitVec.ofNat 64 off + BitVec.ofNat 64 k =
        base + BitVec.ofNat 64 (off + k) := by
      rw [BitVec.add_assoc]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, Nat.add_mod_mod, Nat.mod_add_mod]
    rw [haddr, hread (off + k) (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega)]
    rfl
  have h0 : m.read8 (base + BitVec.ofNat 64 off + 0#64) = slice.getD (off + 0) 0#8 := hbyte 0 (by omega)
  have h1 : m.read8 (base + BitVec.ofNat 64 off + 1#64) = slice.getD (off + 1) 0#8 := hbyte 1 (by omega)
  have h2 : m.read8 (base + BitVec.ofNat 64 off + 2#64) = slice.getD (off + 2) 0#8 := hbyte 2 (by omega)
  have h3 : m.read8 (base + BitVec.ofNat 64 off + 3#64) = slice.getD (off + 3) 0#8 := hbyte 3 (by omega)
  have h4 : m.read8 (base + BitVec.ofNat 64 off + 4#64) = slice.getD (off + 4) 0#8 := hbyte 4 (by omega)
  have h5 : m.read8 (base + BitVec.ofNat 64 off + 5#64) = slice.getD (off + 5) 0#8 := hbyte 5 (by omega)
  have h6 : m.read8 (base + BitVec.ofNat 64 off + 6#64) = slice.getD (off + 6) 0#8 := hbyte 6 (by omega)
  have h7 : m.read8 (base + BitVec.ofNat 64 off + 7#64) = slice.getD (off + 7) 0#8 := hbyte 7 (by omega)
  unfold AsmCore.Mem.read64 AsmCore.word64OfBytesLE AsmCore.word32OfBytesLE
  dsimp only
  rw [h0, h1, h2, h3, h4, h5, h6, h7, bv32_append4_bytes]
  simp only [Nat.add_zero, Nat.add_assoc]

private theorem parsedPtLoad_lead_le {cfg : AsmCore.Process.ElfArchConfig}
    {elfBytes ph : List (BitVec 8)}
    {reg : AsmCore.Snapshot.Region} (hpt : ParsedPtLoadSeg cfg elfBytes ph reg) :
    AsmCore.Process.listReadU64LE ph 16 -
      AsmCore.Process.pageAlignDown (AsmCore.Process.listReadU64LE ph 16) ≤
      AsmCore.Process.listReadU64LE ph 8 := by
  have hcong := hpt.congruent
  have hlead_eq :
      AsmCore.Process.listReadU64LE ph 16 -
        AsmCore.Process.pageAlignDown (AsmCore.Process.listReadU64LE ph 16) =
      AsmCore.Process.listReadU64LE ph 16 % AsmCore.Obj.pageSize := by
    unfold AsmCore.Process.pageAlignDown AsmCore.Obj.pageSize; omega
  rw [hlead_eq, hcong]
  exact Nat.mod_le (AsmCore.Process.listReadU64LE ph 8) AsmCore.Obj.pageSize

private theorem parsedPtLoad_geom {cfg : AsmCore.Process.ElfArchConfig}
    {elfBytes ph : List (BitVec 8)}
    {reg : AsmCore.Snapshot.Region} (hpt : ParsedPtLoadSeg cfg elfBytes ph reg) :
    let pOffset := AsmCore.Process.listReadU64LE ph 8
    let pVaddr := AsmCore.Process.listReadU64LE ph 16
    let pFilesz := AsmCore.Process.listReadU64LE ph 32
    let pMemsz := AsmCore.Process.listReadU64LE ph 40
    let pageStart := AsmCore.Process.pageAlignDown pVaddr
    let lead := pVaddr - pageStart
    let pageEnd := AsmCore.Process.pageAlignUp (pVaddr + pMemsz)
    let regionSize := pageEnd - pageStart
    pageStart ≤ pVaddr ∧
    lead ≤ pOffset ∧
    pVaddr + pMemsz ≤ pageEnd ∧
    pageEnd < 2 ^ 64 ∧
    reg.start.toNat = pageStart ∧
    reg.bytes.length = regionSize ∧
    (∀ (idx : Nat), idx < lead + pFilesz → idx < reg.bytes.length → pFilesz > 0 →
      reg.bytes.getD idx 0#8 = elfBytes.getD ((pOffset - lead) + idx) 0#8) ∧
    (∀ (idx : Nat), lead + pFilesz ≤ idx → idx < reg.bytes.length → pFilesz < pMemsz →
      reg.bytes.getD idx 0#8 = 0#8) := by
  dsimp only
  have hoff_bound := hpt.pOffset_bound
  have hfsz_msz := hpt.pFilesz_le_pMemsz
  have hlead_le_off := parsedPtLoad_lead_le hpt
  have hpg_end_lim := hpt.pageEnd_bound
  have hva_lt : cfg.vaLimit.toNat < 2 ^ 64 := cfg.vaLimit.isLt
  have hpg_end_bound : AsmCore.Process.pageAlignUp
      (AsmCore.Process.listReadU64LE ph 16 + AsmCore.Process.listReadU64LE ph 40) < 2 ^ 64 := by
    omega
  have hstart_eq := hpt.start_eq
  have hbytes := hpt.bytes_eq
  dsimp only at hbytes
  generalize AsmCore.Process.listReadU64LE ph 8 = pOffset at *
  generalize AsmCore.Process.listReadU64LE ph 16 = pVaddr at *
  generalize AsmCore.Process.listReadU64LE ph 32 = pFilesz at *
  generalize AsmCore.Process.listReadU64LE ph 40 = pMemsz at *
  have hpgStart_le : AsmCore.Process.pageAlignDown pVaddr ≤ pVaddr := by
    unfold AsmCore.Process.pageAlignDown AsmCore.Obj.pageSize; omega
  have hpgEnd_ge : pVaddr + pMemsz ≤ AsmCore.Process.pageAlignUp (pVaddr + pMemsz) := by
    unfold AsmCore.Process.pageAlignUp AsmCore.Obj.pageSize; omega
  generalize AsmCore.Process.pageAlignDown pVaddr = pageStart at *
  generalize hlead_def : pVaddr - pageStart = lead at *
  generalize AsmCore.Process.pageAlignUp (pVaddr + pMemsz) = pageEnd at *
  generalize hrs_def : pageEnd - pageStart = regionSize at *
  have hreg_start_nat : reg.start.toNat = pageStart := by
    rw [hstart_eq, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hreg_len : reg.bytes.length = regionSize := by
    have hb := hbytes
    by_cases hfm : pFilesz = pMemsz
    · simp only [beq_iff_eq.mpr hfm, ↓reduceIte] at hb
      have hav1 : Nat.min regionSize (elfBytes.length - (pOffset - lead)) ≤ regionSize :=
        Nat.min_le_left _ _
      have hav2 : Nat.min regionSize (elfBytes.length - (pOffset - lead)) ≤
          elfBytes.length - (pOffset - lead) := Nat.min_le_right _ _
      generalize Nat.min regionSize (elfBytes.length - (pOffset - lead)) = avail at *
      have hfb_len : ((elfBytes.drop (pOffset - lead)).take avail).length = avail := by
        rw [List.length_take, List.length_drop]; omega
      by_cases hpad : regionSize - avail = 0
      · simp only [beq_iff_eq.mpr hpad, ↓reduceIte] at hb
        rw [hb, hfb_len]; omega
      · simp only [beq_eq_false_iff_ne.mpr hpad, Bool.false_eq_true, ↓reduceIte] at hb
        rw [hb, List.length_append, hfb_len, List.length_replicate]; omega
    · by_cases hpos : pFilesz > 0
      · simp only [beq_eq_false_iff_ne.mpr hfm, Bool.false_eq_true, hpos, ↓reduceIte] at hb
        have hfb_len : ((elfBytes.drop (pOffset - lead)).take
            ((pOffset + pFilesz) - (pOffset - lead))).length = lead + pFilesz := by
          rw [List.length_take, List.length_drop]; omega
        by_cases htail : pageEnd - (pVaddr + pFilesz) = 0
        · simp only [beq_iff_eq.mpr htail, ↓reduceIte] at hb
          rw [hb, hfb_len]; omega
        · simp only [beq_eq_false_iff_ne.mpr htail, Bool.false_eq_true, ↓reduceIte] at hb
          rw [hb, List.length_append, hfb_len, List.length_replicate]; omega
      · simp only [beq_eq_false_iff_ne.mpr hfm, hpos, Bool.false_eq_true, ↓reduceIte] at hb
        rw [hb, List.length_replicate]
  refine ⟨hpgStart_le, hlead_le_off, hpgEnd_ge, hpg_end_bound, hreg_start_nat, hreg_len, ?_, ?_⟩
  · intro idx hidx hreg hpos
    have helf_lt : (pOffset - lead) + idx < elfBytes.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hreg, Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem helf_lt, Option.getD_some]
    have hb := hbytes
    by_cases hfm : pFilesz = pMemsz
    · simp only [beq_iff_eq.mpr hfm, ↓reduceIte] at hb
      have hav_gt : idx < Nat.min regionSize (elfBytes.length - (pOffset - lead)) :=
        Nat.lt_min.mpr ⟨by omega, by omega⟩
      have hav2 : Nat.min regionSize (elfBytes.length - (pOffset - lead)) ≤
          elfBytes.length - (pOffset - lead) := Nat.min_le_right _ _
      generalize Nat.min regionSize (elfBytes.length - (pOffset - lead)) = avail at *
      have hfb_len : ((elfBytes.drop (pOffset - lead)).take avail).length = avail := by
        rw [List.length_take, List.length_drop]; omega
      by_cases hpad : regionSize - avail = 0
      · simp only [beq_iff_eq.mpr hpad, ↓reduceIte] at hb
        conv => lhs; congr; rw [hb]
        simp [List.getElem_take, List.getElem_drop]
      · simp only [beq_eq_false_iff_ne.mpr hpad, Bool.false_eq_true, ↓reduceIte] at hb
        conv => lhs; congr; rw [hb]
        rw [List.getElem_append_left (by rw [hfb_len]; exact hav_gt)]
        simp [List.getElem_take, List.getElem_drop]
    · simp only [beq_eq_false_iff_ne.mpr hfm, Bool.false_eq_true, hpos, ↓reduceIte] at hb
      have hfb_len : ((elfBytes.drop (pOffset - lead)).take
          ((pOffset + pFilesz) - (pOffset - lead))).length = lead + pFilesz := by
        rw [List.length_take, List.length_drop]; omega
      by_cases htail : pageEnd - (pVaddr + pFilesz) = 0
      · simp only [beq_iff_eq.mpr htail, ↓reduceIte] at hb
        conv => lhs; congr; rw [hb]
        simp [List.getElem_take, List.getElem_drop]
      · simp only [beq_eq_false_iff_ne.mpr htail, Bool.false_eq_true, ↓reduceIte] at hb
        conv => lhs; congr; rw [hb]
        rw [List.getElem_append_left (by rw [hfb_len]; exact hidx)]
        simp [List.getElem_take, List.getElem_drop]
  · intro idx hge hreg hlt_fm
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hreg, Option.getD_some]
    have hfm : pFilesz ≠ pMemsz := by omega
    have hb := hbytes
    by_cases hpos : pFilesz > 0
    · have htail : pageEnd - (pVaddr + pFilesz) ≠ 0 := by omega
      simp only [beq_eq_false_iff_ne.mpr hfm, Bool.false_eq_true, hpos,
        beq_eq_false_iff_ne.mpr htail, ↓reduceIte] at hb
      have hfb_len : ((elfBytes.drop (pOffset - lead)).take
          ((pOffset + pFilesz) - (pOffset - lead))).length = lead + pFilesz := by
        rw [List.length_take, List.length_drop]; omega
      conv => lhs; congr; rw [hb]
      rw [List.getElem_append_right (by rw [hfb_len]; exact hge)]
      simp
    · simp only [beq_eq_false_iff_ne.mpr hfm, hpos, Bool.false_eq_true, ↓reduceIte] at hb
      conv => lhs; congr; rw [hb]
      simp

/-- Any slice validated by `phdrMapsFileSliceFor` against a parsed `ElfImage` has exact length `len`. -/
theorem phdrMapsFileSlice_slice_length_for {cfg : AsmCore.Process.ElfArchConfig} {eMachine : Nat}
    {elfBytes : List (BitVec 8)} {img : AsmCore.Process.ElfImage}
    {hdrBytes slice : List (BitVec 8)} {ePhnum fileOff : Nat} {vaddr : BitVec 64}
    {len wantFlags forbidFlags : Nat}
    (hparse : AsmCore.Process.ElfImage.parseFor cfg elfBytes = Except.ok img)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hslice : slice = (elfBytes.drop fileOff).take len)
    (hcheck : phdrMapsFileSliceFor eMachine hdrBytes ePhnum fileOff vaddr len wantFlags forbidFlags = true) :
    slice.length = len := by
  simp only [phdrMapsFileSliceFor, elf64HeaderOkFor, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at hcheck
  obtain ⟨hhdr_ok, hany⟩ := hcheck
  have hhdr_len : hdrBytes.length ≥ 64 + 56 * ePhnum := hhdr_ok.1.1.1.1.1.1.1.1.1.1.1.1
  have helf_ge : 64 + 56 * ePhnum ≤ elfBytes.length := by
    rw [hhdr, List.length_take] at hhdr_len; omega
  have hphoff_elf : AsmCore.Process.listReadU64LE elfBytes 32 = 64 := by
    rw [← listReadU64LE_take elfBytes (n := 64 + 56 * ePhnum) (by omega), ← hhdr]
    exact hhdr_ok.1.1.2
  have hphnum_elf : AsmCore.Process.listReadU16LE elfBytes 56 = ePhnum := by
    rw [← listReadU16LE_take elfBytes (n := 64 + 56 * ePhnum) (by omega), ← hhdr]
    exact hhdr_ok.2
  obtain ⟨phdrVaddr, maxEnd, hphdrs, _⟩ := parseFor_ok_extract hparse
  rw [hphoff_elf, hphnum_elf] at hphdrs
  rw [hhdr, List.drop_take] at hany
  have hpred_take : ∀ (ph : List (BitVec 8)) (m : Nat), 56 ≤ m →
      phdrEntryMapsFileSlice fileOff vaddr len wantFlags forbidFlags (ph.take m) =
      phdrEntryMapsFileSlice fileOff vaddr len wantFlags forbidFlags ph := by
    intro ph m hm; unfold phdrEntryMapsFileSlice
    rw [listReadU32LE_take ph (by omega), listReadU32LE_take ph (by omega),
      listReadU64LE_take ph (by omega), listReadU64LE_take ph (by omega),
      listReadU64LE_take ph (by omega), listReadU64LE_take ph (by omega)]
  have hpred_pt : ∀ (ph : List (BitVec 8)),
      phdrEntryMapsFileSlice fileOff vaddr len wantFlags forbidFlags ph = true →
      AsmCore.Process.listReadU32LE ph 0 = 1 ∧ AsmCore.Process.listReadU64LE ph 40 > 0 := by
    intro ph hp; unfold phdrEntryMapsFileSlice at hp
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
    exact ⟨hp.1.1.1.1.1.1.1, hp.1.1.1.1.2⟩
  obtain ⟨ph, _, hph_ok, _, hpt⟩ :=
    parseProgramHeaders_find hpred_take hpred_pt ePhnum (elfBytes.drop 64) (56 * ePhnum)
      [] img.segments 0#64 phdrVaddr 0 maxEnd (by omega) (by simpa using hany) hphdrs
  unfold phdrEntryMapsFileSlice at hph_ok
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hph_ok
  have hoff_bound := hpt.pOffset_bound
  have hlen_fsz := hph_ok.1.1.2
  have hfoff := hph_ok.2
  rw [hslice, List.length_take, List.length_drop]
  omega

/-- General ISA-agnostic soundness of `phdrMapsFileSliceFor` against `ElfImage.parseFor` and
    `ElfMemLoadedFor`. -/
theorem phdrMapsFileSlice_sound_for {cfg : AsmCore.Process.ElfArchConfig} {eMachine : Nat}
    {elfBytes : List (BitVec 8)} {img : AsmCore.Process.ElfImage}
    {inputs : AsmCore.Process.ProcessInputs} {mem : AsmCore.Memory}
    {hdrBytes slice : List (BitVec 8)} {ePhnum fileOff : Nat} {vaddr : BitVec 64}
    {len wantFlags forbidFlags : Nat}
    (hparse : AsmCore.Process.ElfImage.parseFor cfg elfBytes = Except.ok img)
    (hload : ElfMemLoadedFor cfg img inputs mem)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hslice : slice = (elfBytes.drop fileOff).take len)
    (hcheck : phdrMapsFileSliceFor eMachine hdrBytes ePhnum fileOff vaddr len wantFlags forbidFlags = true) :
    vaddr.toNat + len ≤ img.brkStart.toNat ∧
    slice.length = len ∧
    mem.readBytes vaddr len = slice ∧
    ∃ pFlags : Nat,
      (pFlags &&& wantFlags) = wantFlags ∧
      (pFlags &&& forbidFlags) = 0 ∧
      ∀ (i : Nat) (hi : i < len),
        let a := vaddr + BitVec.ofNat 64 i
        mem.perm a = some
          { r := (pFlags &&& 4) != 0
            w := (pFlags &&& 2) != 0
            x := (pFlags &&& 1) != 0 } ∧
        mem.isLazyFree a = false ∧
        mem.read8 a = slice[i]'(by
          rw [phdrMapsFileSlice_slice_length_for hparse hhdr hslice hcheck]; exact hi) := by
  have hslice_len : slice.length = len :=
    phdrMapsFileSlice_slice_length_for hparse hhdr hslice hcheck
  simp only [phdrMapsFileSliceFor, elf64HeaderOkFor, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at hcheck
  obtain ⟨hhdr_ok, hany⟩ := hcheck
  have hhdr_len : hdrBytes.length ≥ 64 + 56 * ePhnum := hhdr_ok.1.1.1.1.1.1.1.1.1.1.1.1
  have helf_ge : 64 + 56 * ePhnum ≤ elfBytes.length := by
    rw [hhdr, List.length_take] at hhdr_len; omega
  have hphoff_elf : AsmCore.Process.listReadU64LE elfBytes 32 = 64 := by
    rw [← listReadU64LE_take elfBytes (n := 64 + 56 * ePhnum) (by omega), ← hhdr]
    exact hhdr_ok.1.1.2
  have hphnum_elf : AsmCore.Process.listReadU16LE elfBytes 56 = ePhnum := by
    rw [← listReadU16LE_take elfBytes (n := 64 + 56 * ePhnum) (by omega), ← hhdr]
    exact hhdr_ok.2
  obtain ⟨phdrVaddr, maxEnd, hphdrs, hwf⟩ := parseFor_ok_extract hparse
  rw [hphoff_elf, hphnum_elf] at hphdrs
  rw [hhdr, List.drop_take] at hany
  have hpred_take : ∀ (ph : List (BitVec 8)) (m : Nat), 56 ≤ m →
      phdrEntryMapsFileSlice fileOff vaddr len wantFlags forbidFlags (ph.take m) =
      phdrEntryMapsFileSlice fileOff vaddr len wantFlags forbidFlags ph := by
    intro ph m hm; unfold phdrEntryMapsFileSlice
    rw [listReadU32LE_take ph (by omega), listReadU32LE_take ph (by omega),
      listReadU64LE_take ph (by omega), listReadU64LE_take ph (by omega),
      listReadU64LE_take ph (by omega), listReadU64LE_take ph (by omega)]
  have hpred_pt : ∀ (ph : List (BitVec 8)),
      phdrEntryMapsFileSlice fileOff vaddr len wantFlags forbidFlags ph = true →
      AsmCore.Process.listReadU32LE ph 0 = 1 ∧ AsmCore.Process.listReadU64LE ph 40 > 0 := by
    intro ph hp; unfold phdrEntryMapsFileSlice at hp
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
    exact ⟨hp.1.1.1.1.1.1.1, hp.1.1.1.1.2⟩
  obtain ⟨ph, reg, hph_ok, hreg_mem, hpt⟩ :=
    parseProgramHeaders_find hpred_take hpred_pt ePhnum (elfBytes.drop 64) (56 * ePhnum)
      [] img.segments 0#64 phdrVaddr 0 maxEnd (by omega) (by simpa using hany) hphdrs
  unfold phdrEntryMapsFileSlice at hph_ok
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hph_ok
  obtain ⟨hpgStart_le, hlead_le_off, hpgEnd_ge, hpg_end_bound, hreg_start_nat, hreg_len,
    hreg_file_byte, _⟩ := parsedPtLoad_geom hpt
  have hflags_eq := hpt.pFlags_eq
  have hoff_bound := hpt.pOffset_bound
  have hwant := hph_ok.1.1.1.1.1.1.2
  have hforbid := hph_ok.1.1.1.1.1.2
  have hpv_le := hph_ok.1.1.1.2
  have hlen_fsz := hph_ok.1.1.2
  have hfsz_msz := hph_ok.1.2
  have hfoff := hph_ok.2
  clear hphdrs hhdr_ok hany hph_ok hpt
  generalize AsmCore.Process.listReadU32LE ph 4 = pFlags at *
  generalize AsmCore.Process.listReadU64LE ph 8 = pOffset at *
  generalize AsmCore.Process.listReadU64LE ph 16 = pVaddr at *
  generalize AsmCore.Process.listReadU64LE ph 32 = pFilesz at *
  generalize AsmCore.Process.listReadU64LE ph 40 = pMemsz at *
  generalize AsmCore.Process.pageAlignDown pVaddr = pageStart at *
  generalize hlead_def : pVaddr - pageStart = lead at *
  generalize AsmCore.Process.pageAlignUp (pVaddr + pMemsz) = pageEnd at *
  generalize hrs_def : pageEnd - pageStart = regionSize at *
  simp only [AsmCore.Process.ElfImage.WellFormedFor,
    Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
  have hreg_brk : reg.start.toNat + reg.bytes.length ≤ img.brkStart.toNat := hwf.2 reg hreg_mem
  have hvaddr_brk : vaddr.toNat + len ≤ img.brkStart.toNat := by
    rw [hreg_start_nat, hreg_len] at hreg_brk; omega
  have hpointwise : ∀ (i : Nat) (hi : i < len),
      let a := vaddr + BitVec.ofNat 64 i
      mem.perm a = some
        { r := (pFlags &&& 4) != 0
          w := (pFlags &&& 2) != 0
          x := (pFlags &&& 1) != 0 } ∧
      mem.isLazyFree a = false ∧
      mem.read8 a = slice[i]'(by rw [hslice_len]; exact hi) := by
    intro i hi
    dsimp only
    let a := vaddr + BitVec.ofNat 64 i
    have ha_nat : a.toNat = vaddr.toNat + i := by
      change (vaddr + BitVec.ofNat 64 i).toNat = vaddr.toNat + i
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hlo : reg.start.toNat ≤ a.toNat := by rw [hreg_start_nat, ha_nat]; omega
    have hhi : a.toNat < reg.start.toNat + reg.bytes.length := by
      rw [hreg_start_nat, hreg_len, ha_nat]; omega
    obtain ⟨_, hperm, hlazy, hread⟩ := memLoaded_cell_of_mem_segments hload hreg_mem hlo hhi
    rw [hflags_eq] at hperm
    refine ⟨hperm, hlazy, ?_⟩
    have hgetD_reg : reg.bytes[a.toNat - reg.start.toNat]'(by omega) =
        reg.bytes.getD (a.toNat - reg.start.toNat) 0#8 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    rw [hread, hgetD_reg, hreg_file_byte (a.toNat - reg.start.toNat)
      (by rw [ha_nat, hreg_start_nat]; omega) (by omega) (by omega)]
    have hfile_eq : (pOffset - lead) + (a.toNat - reg.start.toNat) = fileOff + i := by
      rw [ha_nat, hreg_start_nat]; omega
    rw [hfile_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    subst hslice
    simp only [Option.getD_some, List.getElem_take, List.getElem_drop]
  have hread_bytes : mem.readBytes vaddr len = slice := by
    rw [← hslice_len]
    apply readBytes_eq_of_read8
    intro i hi
    exact (hpointwise i (by omega)).2.2
  exact ⟨hvaddr_brk, hslice_len, hread_bytes, pFlags, hwant, hforbid, hpointwise⟩

theorem perm_of_flags_rx {pFlags : Nat}
    (hw : (pFlags &&& 5) = 5) (hf : (pFlags &&& 2) = 0) :
    ({ r := (pFlags &&& 4) != 0, w := (pFlags &&& 2) != 0, x := (pFlags &&& 1) != 0 } :
      AsmCore.Perm) = AsmCore.Perm.rx := by
  have hr : ((pFlags &&& 4) != 0) = true := by
    apply bne_iff_ne.mpr
    intro h0
    have := congrArg (· &&& 4) hw
    rw [Nat.and_assoc] at this
    change (pFlags &&& 4) = 4 at this
    omega
  have hx : ((pFlags &&& 1) != 0) = true := by
    apply bne_iff_ne.mpr
    intro h0
    have := congrArg (· &&& 1) hw
    rw [Nat.and_assoc] at this
    change (pFlags &&& 1) = 1 at this
    omega
  rw [hr, hx, hf]
  rfl

theorem perm_of_flags_ro {pFlags : Nat}
    (hw : (pFlags &&& 4) = 4) (hf : (pFlags &&& 2) = 0) :
    ({ r := (pFlags &&& 4) != 0, w := (pFlags &&& 2) != 0, x := (pFlags &&& 1) != 0 } :
      AsmCore.Perm).r = true ∧
    ({ r := (pFlags &&& 4) != 0, w := (pFlags &&& 2) != 0, x := (pFlags &&& 1) != 0 } :
      AsmCore.Perm).w = false := by
  simp [hw, hf]

theorem perm_of_flags_ro_strict {pFlags : Nat}
    (hw : (pFlags &&& 4) = 4) (hf : (pFlags &&& 3) = 0) :
    ({ r := (pFlags &&& 4) != 0, w := (pFlags &&& 2) != 0, x := (pFlags &&& 1) != 0 } :
      AsmCore.Perm) = AsmCore.Perm.ro := by
  have hw0 : (pFlags &&& 2) = 0 := by
    have := congrArg (· &&& 2) hf
    rw [Nat.and_assoc] at this
    exact this
  have hx0 : (pFlags &&& 1) = 0 := by
    have := congrArg (· &&& 1) hf
    rw [Nat.and_assoc] at this
    exact this
  simp [AsmCore.Perm.ro, hw, hw0, hx0]

theorem perm_of_flags_rw {pFlags : Nat}
    (hw : (pFlags &&& 6) = 6) (hf : (pFlags &&& 1) = 0) :
    ({ r := (pFlags &&& 4) != 0, w := (pFlags &&& 2) != 0, x := (pFlags &&& 1) != 0 } :
      AsmCore.Perm) = AsmCore.Perm.rw := by
  have hr : (pFlags &&& 4) ≠ 0 := by
    intro h0
    have := congrArg (· &&& 4) hw
    rw [Nat.and_assoc] at this
    change (pFlags &&& 4) = 4 at this
    omega
  have hw1 : (pFlags &&& 2) ≠ 0 := by
    intro h0
    have := congrArg (· &&& 2) hw
    rw [Nat.and_assoc] at this
    change (pFlags &&& 2) = 2 at this
    omega
  simp [AsmCore.Perm.rw, hr, hw1, hf]

/-- RX (`PF_R | PF_X`, non-`PF_W`) soundness of `phdrMapsFileSliceFor`. -/
theorem phdrMapsFileSlice_rx_sound_for {cfg : AsmCore.Process.ElfArchConfig} {eMachine : Nat}
    {elfBytes : List (BitVec 8)} {img : AsmCore.Process.ElfImage}
    {inputs : AsmCore.Process.ProcessInputs} {mem : AsmCore.Memory}
    {hdrBytes slice : List (BitVec 8)} {ePhnum fileOff : Nat} {vaddr : BitVec 64} {len : Nat}
    (hparse : AsmCore.Process.ElfImage.parseFor cfg elfBytes = Except.ok img)
    (hload : ElfMemLoadedFor cfg img inputs mem)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hslice : slice = (elfBytes.drop fileOff).take len)
    (hcheck : phdrMapsFileSliceFor eMachine hdrBytes ePhnum fileOff vaddr len 5 2 = true) :
    vaddr.toNat + len ≤ img.brkStart.toNat ∧
    slice.length = len ∧
    mem.readBytes vaddr len = slice ∧
    ∀ (i : Nat) (hi : i < len),
      let a := vaddr + BitVec.ofNat 64 i
      mem.perm a = some AsmCore.Perm.rx ∧
      mem.isLazyFree a = false ∧
      mem.read8 a = slice[i]'(by
        rw [phdrMapsFileSlice_slice_length_for hparse hhdr hslice hcheck]; exact hi) := by
  obtain ⟨hbrk, hslen, hrb, pFlags, hw, hf, hpt⟩ :=
    phdrMapsFileSlice_sound_for hparse hload hhdr hslice hcheck
  refine ⟨hbrk, hslen, hrb, ?_⟩
  intro i hi
  obtain ⟨hp, hl, hr⟩ := hpt i hi
  rw [perm_of_flags_rx hw hf] at hp
  exact ⟨hp, hl, hr⟩

/-- Strict read-only (`PF_R`, non-`PF_W`, non-`PF_X`) soundness of `phdrMapsFileSliceFor`. -/
theorem phdrMapsFileSlice_ro_strict_sound_for {cfg : AsmCore.Process.ElfArchConfig}
    {eMachine : Nat} {elfBytes : List (BitVec 8)} {img : AsmCore.Process.ElfImage}
    {inputs : AsmCore.Process.ProcessInputs} {mem : AsmCore.Memory}
    {hdrBytes slice : List (BitVec 8)} {ePhnum fileOff : Nat} {vaddr : BitVec 64} {len : Nat}
    (hparse : AsmCore.Process.ElfImage.parseFor cfg elfBytes = Except.ok img)
    (hload : ElfMemLoadedFor cfg img inputs mem)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hslice : slice = (elfBytes.drop fileOff).take len)
    (hcheck : phdrMapsFileSliceFor eMachine hdrBytes ePhnum fileOff vaddr len 4 3 = true) :
    vaddr.toNat + len ≤ img.brkStart.toNat ∧
    slice.length = len ∧
    mem.readBytes vaddr len = slice ∧
    ∀ (i : Nat) (hi : i < len),
      let a := vaddr + BitVec.ofNat 64 i
      mem.perm a = some AsmCore.Perm.ro ∧
      mem.isLazyFree a = false ∧
      mem.read8 a = slice[i]'(by
        rw [phdrMapsFileSlice_slice_length_for hparse hhdr hslice hcheck]; exact hi) := by
  obtain ⟨hbrk, hslen, hrb, pFlags, hw, hf, hpt⟩ :=
    phdrMapsFileSlice_sound_for hparse hload hhdr hslice hcheck
  refine ⟨hbrk, hslen, hrb, ?_⟩
  intro i hi
  obtain ⟨hp, hl, hr⟩ := hpt i hi
  rw [perm_of_flags_ro_strict hw hf] at hp
  exact ⟨hp, hl, hr⟩

/-- RW (`PF_R | PF_W`, non-`PF_X`) soundness of `phdrMapsFileSliceFor`. -/
theorem phdrMapsFileSlice_rw_sound_for {cfg : AsmCore.Process.ElfArchConfig} {eMachine : Nat}
    {elfBytes : List (BitVec 8)} {img : AsmCore.Process.ElfImage}
    {inputs : AsmCore.Process.ProcessInputs} {mem : AsmCore.Memory}
    {hdrBytes slice : List (BitVec 8)} {ePhnum fileOff : Nat} {vaddr : BitVec 64} {len : Nat}
    (hparse : AsmCore.Process.ElfImage.parseFor cfg elfBytes = Except.ok img)
    (hload : ElfMemLoadedFor cfg img inputs mem)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hslice : slice = (elfBytes.drop fileOff).take len)
    (hcheck : phdrMapsFileSliceFor eMachine hdrBytes ePhnum fileOff vaddr len 6 1 = true) :
    vaddr.toNat + len ≤ img.brkStart.toNat ∧
    slice.length = len ∧
    mem.readBytes vaddr len = slice ∧
    ∀ (i : Nat) (hi : i < len),
      let a := vaddr + BitVec.ofNat 64 i
      mem.perm a = some AsmCore.Perm.rw ∧
      mem.isLazyFree a = false ∧
      mem.read8 a = slice[i]'(by
        rw [phdrMapsFileSlice_slice_length_for hparse hhdr hslice hcheck]; exact hi) := by
  obtain ⟨hbrk, hslen, hrb, pFlags, hw, hf, hpt⟩ :=
    phdrMapsFileSlice_sound_for hparse hload hhdr hslice hcheck
  refine ⟨hbrk, hslen, hrb, ?_⟩
  intro i hi
  obtain ⟨hp, hl, hr⟩ := hpt i hi
  rw [perm_of_flags_rw hw hf] at hp
  exact ⟨hp, hl, hr⟩

/-- General ISA-agnostic `.bss` zero-tail soundness against `ElfImage.parseFor` and `ElfMemLoadedFor`. -/
theorem phdrBssRange_sound_for {cfg : AsmCore.Process.ElfArchConfig} {eMachine : Nat}
    {elfBytes : List (BitVec 8)} {img : AsmCore.Process.ElfImage}
    {inputs : AsmCore.Process.ProcessInputs} {mem : AsmCore.Memory}
    {hdrBytes : List (BitVec 8)} {ePhnum nHdr : Nat} {base : BitVec 64} {len : Nat}
    (hparse : AsmCore.Process.ElfImage.parseFor cfg elfBytes = Except.ok img)
    (hload : ElfMemLoadedFor cfg img inputs mem)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hhok : elf64HeaderOkFor eMachine hdrBytes nHdr = true)
    (hany : anyProgramHeader (phdrEntryMapsBssRange base len) nHdr (hdrBytes.drop 64) = true) :
    base.toNat + len ≤ img.brkStart.toNat ∧
    mem.readBytes base len = List.replicate len 0#8 ∧
    ∀ (i : Nat), i < len →
      let a := base + BitVec.ofNat 64 i
      mem.perm a = some AsmCore.Perm.rw ∧
      mem.isLazyFree a = false ∧
      mem.read8 a = 0#8 := by
  simp only [elf64HeaderOkFor, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hhok
  have hhdr_len : hdrBytes.length ≥ 64 + 56 * nHdr := hhok.1.1.1.1.1.1.1.1.1.1.1.1
  have hn_le : nHdr ≤ ePhnum ∧ 64 + 56 * nHdr ≤ elfBytes.length := by
    rw [hhdr, List.length_take] at hhdr_len
    omega
  have hphoff_elf : AsmCore.Process.listReadU64LE elfBytes 32 = 64 := by
    rw [← listReadU64LE_take elfBytes (n := 64 + 56 * ePhnum) (by omega), ← hhdr]
    exact hhok.1.1.2
  have hphnum_elf : AsmCore.Process.listReadU16LE elfBytes 56 = nHdr := by
    rw [← listReadU16LE_take elfBytes (n := 64 + 56 * ePhnum) (by omega), ← hhdr]
    exact hhok.2
  obtain ⟨phdrVaddr, maxEnd, hphdrs, hwf⟩ := parseFor_ok_extract hparse
  rw [hphoff_elf, hphnum_elf] at hphdrs
  rw [hhdr, List.drop_take] at hany
  have hpred_take : ∀ (ph : List (BitVec 8)) (m : Nat), 56 ≤ m →
      phdrEntryMapsBssRange base len (ph.take m) =
      phdrEntryMapsBssRange base len ph := by
    intro ph m hm; unfold phdrEntryMapsBssRange
    rw [listReadU32LE_take ph (by omega), listReadU32LE_take ph (by omega),
      listReadU64LE_take ph (by omega), listReadU64LE_take ph (by omega),
      listReadU64LE_take ph (by omega)]
  have hpred_pt : ∀ (ph : List (BitVec 8)),
      phdrEntryMapsBssRange base len ph = true →
      AsmCore.Process.listReadU32LE ph 0 = 1 ∧ AsmCore.Process.listReadU64LE ph 40 > 0 := by
    intro ph hp; unfold phdrEntryMapsBssRange at hp
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
    exact ⟨hp.1.1.1.1.1.1, hp.1.1.1.2⟩
  obtain ⟨ph, reg, hph_ok, hreg_mem, hpt⟩ :=
    parseProgramHeaders_find hpred_take hpred_pt nHdr (elfBytes.drop 64) (56 * ePhnum)
      [] img.segments 0#64 phdrVaddr 0 maxEnd (by omega) (by simpa using hany) hphdrs
  unfold phdrEntryMapsBssRange at hph_ok
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hph_ok
  obtain ⟨hpgStart_le, _, hpgEnd_ge, hpg_end_bound, hreg_start_nat, hreg_len,
    _, hreg_bss_byte⟩ := parsedPtLoad_geom hpt
  have hflags_eq := hpt.pFlags_eq
  have hw := hph_ok.1.1.1.1.1.2
  have hf := hph_ok.1.1.1.1.2
  have hfsz_msz := hph_ok.1.1.2
  have hbase_ge := hph_ok.1.2
  have hend_le := hph_ok.2
  clear hphdrs hhok hany hph_ok hpt
  generalize AsmCore.Process.listReadU32LE ph 4 = pFlags at *
  generalize AsmCore.Process.listReadU64LE ph 16 = pVaddr at *
  generalize AsmCore.Process.listReadU64LE ph 32 = pFilesz at *
  generalize AsmCore.Process.listReadU64LE ph 40 = pMemsz at *
  generalize AsmCore.Process.pageAlignDown pVaddr = pageStart at *
  generalize hlead_def : pVaddr - pageStart = lead at *
  generalize AsmCore.Process.pageAlignUp (pVaddr + pMemsz) = pageEnd at *
  generalize hrs_def : pageEnd - pageStart = regionSize at *
  simp only [AsmCore.Process.ElfImage.WellFormedFor,
    Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
  have hreg_brk : reg.start.toNat + reg.bytes.length ≤ img.brkStart.toNat := hwf.2 reg hreg_mem
  have hvaddr_brk : base.toNat + len ≤ img.brkStart.toNat := by
    rw [hreg_start_nat, hreg_len] at hreg_brk; omega
  have hpointwise : ∀ (i : Nat), i < len →
      let a := base + BitVec.ofNat 64 i
      mem.perm a = some AsmCore.Perm.rw ∧
      mem.isLazyFree a = false ∧
      mem.read8 a = 0#8 := by
    intro i hi
    dsimp only
    let a := base + BitVec.ofNat 64 i
    have ha_nat : a.toNat = base.toNat + i := by
      change (base + BitVec.ofNat 64 i).toNat = base.toNat + i
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hlo : reg.start.toNat ≤ a.toNat := by rw [hreg_start_nat, ha_nat]; omega
    have hhi : a.toNat < reg.start.toNat + reg.bytes.length := by
      rw [hreg_start_nat, hreg_len, ha_nat]; omega
    obtain ⟨_, hperm, hlazy, hread⟩ := memLoaded_cell_of_mem_segments hload hreg_mem hlo hhi
    rw [hflags_eq, perm_of_flags_rw hw hf] at hperm
    refine ⟨hperm, hlazy, ?_⟩
    have hgetD_reg : reg.bytes[a.toNat - reg.start.toNat]'(by omega) =
        reg.bytes.getD (a.toNat - reg.start.toNat) 0#8 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    rw [hread, hgetD_reg]
    exact hreg_bss_byte (a.toNat - reg.start.toNat)
      (by rw [ha_nat, hreg_start_nat]; omega) (by omega) (by omega)
  have hrb : mem.readBytes base len = List.replicate len 0#8 := by
    have hlen_rep : (List.replicate len 0#8).length = len := List.length_replicate
    conv => lhs; rw [← hlen_rep]
    apply readBytes_eq_of_read8
    intro i hi
    simp only [List.getElem_replicate]
    exact (hpointwise i (by omega)).2.2
  exact ⟨hvaddr_brk, hrb, hpointwise⟩

end AtomSep.ObjLink

end
