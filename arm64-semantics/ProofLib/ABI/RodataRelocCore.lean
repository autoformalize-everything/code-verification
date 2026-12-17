/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Object.ElfSliceRelocCore
public import ProofLib.Object.PlacementTransportCore
public import ProofLib.IPM.Memory
public import ProofLib.Pure.Bytes

/-!
# Architecture-Neutral Reflective `.rodata` Relocation Evaluator (`ProofLib.ABI.RodataRelocCore`)

- **Layer / Role**: Untrusted, ISA-agnostic `.rodata` / `.data.rel.ro` proof automation
  (`ProofLib.ABI`, zero ISA-specific imports).
- **Purpose & Key Exports**:
  1. Placement-independent `Bool` validator `checkRODataRelocsFor` (`O(1)` by `decide` on concrete
     `ObjDataAtomFor RK`s) and `@[expose]` byte-list evaluator `realizeRODataBytesFor` for
     read-only data atoms containing `.abs64` or `.abs32` relocations.
  2. Pure soundness and subslice-lookup theorems (`realizeRODataBytesFor_length`,
     `dataAtomRealizesBytesFor_full_eq_realizeRODataBytesFor`,
     `dataAtomRealizesBytesFor_eq_realizeRODataBytesFor`,
     `dataAtomRealizesSliceFor_eq_realizeRODataBytesFor`, `realizeRODataBytesFor_readSlice_reloc`).
  3. Generic `[IpmLogic Prop_]` separation-logic extraction theorems over `RODataAtomLoadedG` /
     `RWDataAtomInitG` (`roDataAtomLoadedG_realizes_bytes`, `rwDataAtomInitG_realizes_bytes`,
     `roDataAtomLoadedG_extract_subslice`, `roDataAtomLoadedG_extract_abs64`,
     `roDataAtomLoadedG_extract_sym_abs64`, `roDataAtomLoadedG_extract_abs32`).
-/

public section

set_option autoImplicit false

namespace AtomSep.ObjLink

open AtomSep.IPM

/-! ## 1. Placement-Independent Relocation Checker & Byte-Chunk Evaluator -/

/-- Byte width for absolute data relocations supported by `realizeRODataBytesFor`
    (`8` for `.abs64`, `4` for `.abs32`). -/
@[expose] def absDataRelocWidthFor {RK : Type} (arch : RelocArch RK) (k : RK) : Option Nat :=
  match arch.dataRelocClass k with
  | .abs64 => some 8
  | .abs32 => some 4
  | _ => none

/-- Verify that `rs` is sorted, non-overlapping starting at `≥ minOff`, bounded by `size`,
    and consists exclusively of `.abs64` or `.abs32` relocations under `arch`. -/
@[expose] def checkSortedAbsRelocsFor {RK : Type} (arch : RelocArch RK) (size : Nat) :
    Nat → List arch.RelocSite → Bool
  | _, [] => true
  | minOff, r :: rest =>
    match absDataRelocWidthFor arch (arch.relKind r) with
    | none => false
    | some w =>
      decide (minOff ≤ arch.relOffset r) &&
      decide (arch.relOffset r + w ≤ size) &&
      checkSortedAbsRelocsFor arch size (arch.relOffset r + w) rest

/-- Placement-independent check that `atom` has exact initializer length
    (`(arch.dataBytes atom).length = arch.dataSize atom`) and sorted, non-overlapping
    `.abs64`/`.abs32` relocations within `[0, arch.dataSize atom)`. -/
@[expose] def checkRODataRelocsFor {RK : Type} (arch : RelocArch RK)
    (atom : arch.ObjDataAtom) : Bool :=
  (arch.dataBytes atom).length == arch.dataSize atom &&
  checkSortedAbsRelocsFor arch (arch.dataSize atom) 0 (arch.dataRelocs atom)

/-- Relocated little-endian byte chunk emitted by `r` under `arch` and `pl`. -/
@[expose] def realizeDataRelocChunkFor {RK : Type} (arch : RelocArch RK)
    (pl : LinkPlacement) (r : arch.RelocSite) : List (BitVec 8) :=
  let t := pl.resolveTarget (arch.relTarget r) (arch.relAddend r)
  match arch.dataRelocClass (arch.relKind r) with
  | .abs64 => AsmCore.leBytes64 t
  | .abs32 => AsmCore.leBytes32 (t.truncate 32)
  | _ => []

/-- Concatenate non-empty byte chunks into a right-associated `++` spine without trailing `[]`,
    so a pure pointer table `[r0, r1]` reduces definitionally to
    `AsmCore.leBytes64 (pl.resolveTarget ...) ++ AsmCore.leBytes64 (pl.resolveTarget ...)`. -/
@[expose] def concatByteChunks : List (List (BitVec 8)) → List (BitVec 8)
  | [] => []
  | [c] => c
  | c :: rest => c ++ concatByteChunks rest

/-- Build the sequence of non-empty static slices and relocated chunks of `atom` from byte offset `pos`. -/
@[expose] def roDataChunksFor {RK : Type} (arch : RelocArch RK)
    (atom : arch.ObjDataAtom) (pl : LinkPlacement) :
    Nat → List arch.RelocSite → List (List (BitVec 8))
  | pos, [] =>
    if pos < arch.dataSize atom then
      [((arch.dataBytes atom).drop pos).take (arch.dataSize atom - pos)]
    else
      []
  | pos, r :: rest =>
    let w := (absDataRelocWidthFor arch (arch.relKind r)).getD 0
    let relChunk := realizeDataRelocChunkFor arch pl r
    let tail := relChunk :: roDataChunksFor arch atom pl (arch.relOffset r + w) rest
    if pos < arch.relOffset r then
      ((arch.dataBytes atom).drop pos).take (arch.relOffset r - pos) :: tail
    else
      tail

/-- Reflective byte realization of `atom` under `arch` and `pl`. -/
@[expose] def realizeRODataBytesFor {RK : Type} (arch : RelocArch RK)
    (atom : arch.ObjDataAtom) (pl : LinkPlacement) : List (BitVec 8) :=
  concatByteChunks (roDataChunksFor arch atom pl 0 (arch.dataRelocs atom))

/-! ## 2. Structural Lemmas on `concatByteChunks`, `checkSortedAbsRelocsFor`, & `relocSiteAtFor` -/

private theorem concatByteChunks_eq_flatten :
    ∀ cs : List (List (BitVec 8)), concatByteChunks cs = cs.flatten
  | [] => rfl
  | [c] => by simp [concatByteChunks]
  | c :: d :: rest => by
    show c ++ concatByteChunks (d :: rest) = c ++ (d :: rest).flatten
    rw [concatByteChunks_eq_flatten (d :: rest)]

private theorem absDataRelocWidthFor_pos {RK : Type} {arch : RelocArch RK} {k : RK} {w : Nat}
    (h : absDataRelocWidthFor arch k = some w) :
    (arch.dataRelocClass k = .abs64 ∧ w = 8) ∨ (arch.dataRelocClass k = .abs32 ∧ w = 4) := by
  unfold absDataRelocWidthFor at h
  cases hc : arch.dataRelocClass k <;> rw [hc] at h <;> cases h
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

private theorem realizeDataRelocChunkFor_length {RK : Type} (arch : RelocArch RK)
    (pl : LinkPlacement) {r : arch.RelocSite} {w : Nat}
    (hw : absDataRelocWidthFor arch (arch.relKind r) = some w) :
    (realizeDataRelocChunkFor arch pl r).length = w := by
  rcases absDataRelocWidthFor_pos hw with ⟨hk, rfl⟩ | ⟨hk, rfl⟩
  · simp [realizeDataRelocChunkFor, hk]
  · simp [realizeDataRelocChunkFor, hk]

private theorem checkSortedAbsRelocsFor_all_ge {RK : Type} {arch : RelocArch RK} {size : Nat} :
    ∀ {minOff : Nat} {rs : List arch.RelocSite},
      checkSortedAbsRelocsFor arch size minOff rs = true →
      ∀ r ∈ rs, minOff ≤ arch.relOffset r ∧
        ∃ w, absDataRelocWidthFor arch (arch.relKind r) = some w ∧ arch.relOffset r + w ≤ size
  | _, [], _, r, hr => nomatch hr
  | minOff, r0 :: rest, h, r, hr => by
    unfold checkSortedAbsRelocsFor at h
    cases hw : absDataRelocWidthFor arch (arch.relKind r0) with
    | none => rw [hw] at h; cases h
    | some w =>
      rw [hw] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hmin, hbnd⟩, hrest⟩ := h
      rcases List.mem_cons.mp hr with rfl | hmem
      · exact ⟨hmin, w, hw, hbnd⟩
      · obtain ⟨hge, w', hw', hbnd'⟩ := checkSortedAbsRelocsFor_all_ge hrest r hmem
        have hw_pos : 0 < w := by
          rcases absDataRelocWidthFor_pos hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
        exact ⟨by omega, w', hw', hbnd'⟩

private theorem roDataChunksFor_flatten_length {RK : Type} (arch : RelocArch RK)
    (atom : arch.ObjDataAtom) (pl : LinkPlacement)
    (hatom_len : (arch.dataBytes atom).length = arch.dataSize atom) :
    ∀ (pos : Nat) (rs : List arch.RelocSite),
      pos ≤ arch.dataSize atom →
      checkSortedAbsRelocsFor arch (arch.dataSize atom) pos rs = true →
      (roDataChunksFor arch atom pl pos rs).flatten.length = arch.dataSize atom - pos
  | pos, [], hle, _ => by
    unfold roDataChunksFor
    by_cases hlt : pos < arch.dataSize atom
    · simp [hlt, List.length_take, List.length_drop, hatom_len]
    · simp [hlt]
      omega
  | pos, r :: rest, _, hok => by
    unfold checkSortedAbsRelocsFor at hok
    cases hw : absDataRelocWidthFor arch (arch.relKind r) with
    | none => rw [hw] at hok; cases hok
    | some w =>
      rw [hw] at hok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨hpos_le, hr_bnd⟩, hrest⟩ := hok
      have hw_eq : (absDataRelocWidthFor arch (arch.relKind r)).getD 0 = w := by rw [hw]; rfl
      have hchunk_len := realizeDataRelocChunkFor_length arch pl (r := r) hw
      have hih := roDataChunksFor_flatten_length arch atom pl hatom_len (arch.relOffset r + w) rest hr_bnd hrest
      unfold roDataChunksFor
      dsimp only
      rw [hw_eq]
      by_cases hlt : pos < arch.relOffset r
      · simp only [hlt, ↓reduceIte, List.flatten_cons, List.length_append,
          List.length_take, List.length_drop, hatom_len, hchunk_len, hih]
        omega
      · simp only [hlt, ↓reduceIte, List.flatten_cons, List.length_append, hchunk_len, hih]
        omega

/-- Length of `realizeRODataBytesFor arch atom pl` equals `arch.dataSize atom` whenever
    `checkRODataRelocsFor arch atom = true`. -/
theorem realizeRODataBytesFor_length {RK : Type} {arch : RelocArch RK}
    {atom : arch.ObjDataAtom} (pl : LinkPlacement)
    (hok : checkRODataRelocsFor arch atom = true := by decide) :
    (realizeRODataBytesFor arch atom pl).length = arch.dataSize atom := by
  unfold checkRODataRelocsFor at hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  unfold realizeRODataBytesFor
  rw [concatByteChunks_eq_flatten,
      roDataChunksFor_flatten_length arch atom pl hok.1 0 (arch.dataRelocs atom) (Nat.zero_le _) hok.2,
      Nat.sub_zero]

/-! ## 3. Exact Equivalence with `dataAtomRealizesBytesFor` & `dataAtomRealizesSliceFor` -/

private theorem find_offset_eq_none_of_lt {RK : Type} (arch : RelocArch RK) :
    ∀ (pref : List arch.RelocSite) (pos k : Nat),
      (∀ r ∈ pref, arch.relOffset r < pos) →
      pos ≤ k →
      pref.find? (fun r => arch.relOffset r == k) = none
  | [], _, _, _, _ => rfl
  | r :: tl, pos, k, hall, hle => by
    have hr : arch.relOffset r < pos := hall r (.head _)
    have hne : (arch.relOffset r == k) = false := beq_eq_false_iff_ne.mpr (by omega)
    simp only [List.find?_cons, hne]
    exact find_offset_eq_none_of_lt arch tl pos k (fun r' hm => hall r' (.tail _ hm)) hle

private theorem find_offset_eq_none_of_gt {RK : Type} (arch : RelocArch RK) :
    ∀ (rs : List arch.RelocSite) (minOff k : Nat),
      (∀ r ∈ rs, minOff ≤ arch.relOffset r) →
      k < minOff →
      rs.find? (fun r => arch.relOffset r == k) = none
  | [], _, _, _, _ => rfl
  | r :: tl, minOff, k, hall, hlt => by
    have hr : minOff ≤ arch.relOffset r := hall r (.head _)
    have hne : (arch.relOffset r == k) = false := beq_eq_false_iff_ne.mpr (by omega)
    simp only [List.find?_cons, hne]
    exact find_offset_eq_none_of_gt arch tl minOff k (fun r' hm => hall r' (.tail _ hm)) hlt

private theorem dataAtomRealizesBytesFor_static_gap {RK : Type} (arch : RelocArch RK)
    (atom : arch.ObjDataAtom) (pl : LinkPlacement) (base : BitVec 64) (bs : List (BitVec 8))
    (hatom_len : (arch.dataBytes atom).length = arch.dataSize atom)
    (hbs_len : bs.length = arch.dataSize atom) :
    ∀ (d pos fuel : Nat),
      pos + d ≤ arch.dataSize atom →
      arch.dataSize atom - pos ≤ fuel →
      (∀ k, pos ≤ k → k < pos + d → relocSiteAtFor arch (arch.dataRelocs atom) k = none) →
      dataAtomRealizesBytesFor arch atom pl base fuel pos ((arch.dataBytes atom).drop pos) (bs.drop pos) = true →
      (bs.drop pos).take d = ((arch.dataBytes atom).drop pos).take d ∧
      dataAtomRealizesBytesFor arch atom pl base (fuel - d) (pos + d)
        ((arch.dataBytes atom).drop (pos + d)) (bs.drop (pos + d)) = true
  | 0, pos, fuel, _, _, _, hloop => by
    simp only [Nat.add_zero, Nat.sub_zero, List.take_zero]
    exact ⟨trivial, hloop⟩
  | d + 1, pos, fuel, hbnd, hfuel, hnone, hloop => by
    obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 := ⟨fuel - 1, by omega⟩
    unfold dataAtomRealizesBytesFor at hloop
    have hnge : ¬(pos ≥ arch.dataSize atom) := by omega
    have hrel0 : relocSiteAtFor arch (arch.dataRelocs atom) pos = none := hnone pos (Nat.le_refl _) (by omega)
    simp only [hnge, ↓reduceIte, hrel0, List.tail_drop, Bool.and_eq_true, beq_iff_eq] at hloop
    obtain ⟨hhead, hnext⟩ := hloop
    have hbs_lt : pos < bs.length := by omega
    have hat_lt : pos < (arch.dataBytes atom).length := by omega
    have hbs_cons : bs.drop pos = bs[pos] :: bs.drop (pos + 1) := List.drop_eq_getElem_cons hbs_lt
    have hat_cons : (arch.dataBytes atom).drop pos = (arch.dataBytes atom)[pos] :: (arch.dataBytes atom).drop (pos + 1) :=
      List.drop_eq_getElem_cons hat_lt
    rw [hbs_cons, hat_cons, List.headD_cons, List.headD_cons] at hhead
    obtain ⟨htake_ih, hrem_ih⟩ :=
      dataAtomRealizesBytesFor_static_gap arch atom pl base bs hatom_len hbs_len d (pos + 1) fuel'
        (by omega) (by omega)
        (fun k hk1 hk2 => hnone k (by omega) (by omega))
        hnext
    have htake_full : (bs.drop pos).take (d + 1) = ((arch.dataBytes atom).drop pos).take (d + 1) := by
      rw [hbs_cons, hat_cons, List.take_succ_cons, List.take_succ_cons, hhead, htake_ih]
    have hpos_eq : pos + 1 + d = pos + (d + 1) := by omega
    have hfuel_eq : fuel' - d = fuel' + 1 - (d + 1) := by omega
    rw [hpos_eq, hfuel_eq] at hrem_ih
    exact ⟨htake_full, hrem_ih⟩

private theorem roDataChunksFor_flatten_eq_drop {RK : Type} (arch : RelocArch RK)
    (atom : arch.ObjDataAtom) (pl : LinkPlacement) (base : BitVec 64) (bs : List (BitVec 8))
    (hatom_len : (arch.dataBytes atom).length = arch.dataSize atom)
    (hbs_len : bs.length = arch.dataSize atom) :
    ∀ (rs pref : List arch.RelocSite) (pos fuel : Nat),
      arch.dataRelocs atom = pref ++ rs →
      (∀ r ∈ pref, arch.relOffset r < pos) →
      pos ≤ arch.dataSize atom →
      arch.dataSize atom - pos ≤ fuel →
      checkSortedAbsRelocsFor arch (arch.dataSize atom) pos rs = true →
      dataAtomRealizesBytesFor arch atom pl base fuel pos ((arch.dataBytes atom).drop pos) (bs.drop pos) = true →
      bs.drop pos = (roDataChunksFor arch atom pl pos rs).flatten
  | [], pref, pos, fuel, hsplit, hpref, hpos_le, hfuel, _, hloop => by
    have hnone : ∀ k, pos ≤ k → k < pos + (arch.dataSize atom - pos) →
        relocSiteAtFor arch (arch.dataRelocs atom) k = none := by
      intro k hk1 _
      unfold relocSiteAtFor
      rw [hsplit, List.append_nil]
      exact find_offset_eq_none_of_lt arch pref pos k hpref hk1
    obtain ⟨htake, _⟩ :=
      dataAtomRealizesBytesFor_static_gap arch atom pl base bs hatom_len hbs_len
        (arch.dataSize atom - pos) pos fuel (by omega) hfuel hnone hloop
    have hbs_drop_len : (bs.drop pos).length = arch.dataSize atom - pos := by
      rw [List.length_drop, hbs_len]
    conv at htake => lhs; rw [← hbs_drop_len, List.take_length]
    unfold roDataChunksFor
    by_cases hlt : pos < arch.dataSize atom
    · simp only [hlt, ↓reduceIte, List.flatten_cons, List.flatten_nil, List.append_nil]
      exact htake
    · have heq : pos = arch.dataSize atom := by omega
      subst heq
      simp only [Nat.lt_irrefl, ↓reduceIte, List.flatten_nil, ← hbs_len, List.drop_length]
  | r :: rest, pref, pos, fuel, hsplit, hpref, _, hfuel, hok, hloop => by
    unfold checkSortedAbsRelocsFor at hok
    cases hw : absDataRelocWidthFor arch (arch.relKind r) with
    | none => rw [hw] at hok; cases hok
    | some w =>
      rw [hw] at hok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨hpos_le_r, hr_bnd⟩, hrest_ok⟩ := hok
      have hw_pos : 4 ≤ w := by
        rcases absDataRelocWidthFor_pos hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
      have hrest_ge : ∀ r' ∈ rest, arch.relOffset r + w ≤ arch.relOffset r' :=
        fun r' hm => (checkSortedAbsRelocsFor_all_ge hrest_ok r' hm).1
      have hgap_none :
          ∀ k, pos ≤ k → k < pos + (arch.relOffset r - pos) →
            relocSiteAtFor arch (arch.dataRelocs atom) k = none := by
        intro k hk1 hk2
        unfold relocSiteAtFor
        rw [hsplit, List.find?_append, find_offset_eq_none_of_lt arch pref pos k hpref hk1, Option.none_or]
        exact find_offset_eq_none_of_gt arch (r :: rest) (arch.relOffset r) k
          (fun r' hm => by
            rcases List.mem_cons.mp hm with rfl | hm'
            · omega
            · have := hrest_ge r' hm'; omega)
          (by omega)
      obtain ⟨hgap_take, hAtR⟩ :=
        dataAtomRealizesBytesFor_static_gap arch atom pl base bs hatom_len hbs_len
          (arch.relOffset r - pos) pos fuel (by omega) hfuel hgap_none hloop
      have hpos_add : pos + (arch.relOffset r - pos) = arch.relOffset r := by omega
      rw [hpos_add] at hAtR
      obtain ⟨fuelNext, hfuelAtR⟩ : ∃ fuelNext, fuel - (arch.relOffset r - pos) = fuelNext + 1 :=
        ⟨fuel - (arch.relOffset r - pos) - 1, by omega⟩
      rw [hfuelAtR] at hAtR
      have hrel_at : relocSiteAtFor arch (arch.dataRelocs atom) (arch.relOffset r) = some r := by
        unfold relocSiteAtFor
        rw [hsplit, List.find?_append,
            find_offset_eq_none_of_lt arch pref pos (arch.relOffset r) hpref hpos_le_r,
            Option.none_or, List.find?_cons]
        simp
      unfold dataAtomRealizesBytesFor at hAtR
      have hnge_r : ¬(arch.relOffset r ≥ arch.dataSize atom) := by omega
      simp only [hnge_r, ↓reduceIte, hrel_at] at hAtR
      have hrel_step :
          (bs.drop (arch.relOffset r)).take w = realizeDataRelocChunkFor arch pl r ∧
          dataAtomRealizesBytesFor arch atom pl base fuelNext (arch.relOffset r + w)
            ((arch.dataBytes atom).drop (arch.relOffset r + w)) (bs.drop (arch.relOffset r + w)) = true := by
        rcases absDataRelocWidthFor_pos hw with ⟨hk, rfl⟩ | ⟨hk, rfl⟩
        · simp only [hk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.drop_drop] at hAtR
          simp only [realizeDataRelocChunkFor, hk]
          exact ⟨hAtR.1.2, hAtR.2⟩
        · simp only [hk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.drop_drop] at hAtR
          simp only [realizeDataRelocChunkFor, hk]
          exact ⟨hAtR.1.2, hAtR.2⟩
      obtain ⟨hchunk_take, hAfterR⟩ := hrel_step
      have hpref' : ∀ r' ∈ pref ++ [r], arch.relOffset r' < arch.relOffset r + w := by
        intro r' hm
        rcases List.mem_append.mp hm with hm1 | hm2
        · have := hpref r' hm1; omega
        · rcases List.mem_singleton.mp hm2 with rfl; omega
      have hih := roDataChunksFor_flatten_eq_drop arch atom pl base bs hatom_len hbs_len
        rest (pref ++ [r]) (arch.relOffset r + w) fuelNext
        (by rw [List.append_assoc, List.singleton_append]; exact hsplit)
        hpref' hr_bnd (by omega) hrest_ok hAfterR
      have hbs_split_r : bs.drop (arch.relOffset r) =
          (bs.drop (arch.relOffset r)).take w ++ bs.drop (arch.relOffset r + w) := by
        conv => lhs; rw [← List.take_append_drop w (bs.drop (arch.relOffset r)), List.drop_drop]
      have hbs_split_pos : bs.drop pos =
          (bs.drop pos).take (arch.relOffset r - pos) ++ bs.drop (arch.relOffset r) := by
        conv => lhs; rw [← List.take_append_drop (arch.relOffset r - pos) (bs.drop pos),
          List.drop_drop, hpos_add]
      have hw_eq : (absDataRelocWidthFor arch (arch.relKind r)).getD 0 = w := by rw [hw]; rfl
      unfold roDataChunksFor
      dsimp only
      rw [hw_eq]
      by_cases hlt : pos < arch.relOffset r
      · simp only [hlt, ↓reduceIte, List.flatten_cons]
        rw [hbs_split_pos, hbs_split_r, hgap_take, hchunk_take, hih]
      · have heq : pos = arch.relOffset r := by omega
        subst heq
        simp only [Nat.lt_irrefl, ↓reduceIte, List.flatten_cons]
        rw [hbs_split_r, hchunk_take, hih]

/-- Full `dataAtomRealizesBytesFor` uniqueness: when `checkRODataRelocsFor arch atom = true` and
    `bs.length = arch.dataSize atom`, `dataAtomRealizesBytesFor` uniquely determines
    `bs = realizeRODataBytesFor arch atom pl`. -/
theorem dataAtomRealizesBytesFor_full_eq_realizeRODataBytesFor {RK : Type} {arch : RelocArch RK}
    {atom : arch.ObjDataAtom} {pl : LinkPlacement} {base : BitVec 64} {bs : List (BitVec 8)}
    (hok : checkRODataRelocsFor arch atom = true)
    (hlen : bs.length = arch.dataSize atom)
    (hbytes : dataAtomRealizesBytesFor arch atom pl base (arch.dataSize atom) 0 (arch.dataBytes atom) bs = true) :
    bs = realizeRODataBytesFor arch atom pl := by
  unfold checkRODataRelocsFor at hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  unfold realizeRODataBytesFor
  rw [concatByteChunks_eq_flatten]
  have h := roDataChunksFor_flatten_eq_drop arch atom pl base bs hok.1 hlen (arch.dataRelocs atom) [] 0 (arch.dataSize atom)
    rfl (fun _ hm => nomatch hm) (Nat.zero_le _) (Nat.le_refl _) hok.2
    (by simpa only [List.drop_zero] using hbytes)
  simpa only [List.drop_zero] using h

/-- `dataAtomRealizesSliceFor` uniqueness: when `checkRODataRelocsFor arch atom = true`, any `bs`
    satisfying `dataAtomRealizesSliceFor arch atom pl bs = true` equals
    `realizeRODataBytesFor arch atom pl`. -/
theorem dataAtomRealizesBytesFor_eq_realizeRODataBytesFor {RK : Type} {arch : RelocArch RK}
    {atom : arch.ObjDataAtom} {pl : LinkPlacement} {bs : List (BitVec 8)}
    (hok : checkRODataRelocsFor arch atom = true)
    (hreal : dataAtomRealizesSliceFor arch atom pl bs = true) :
    bs = realizeRODataBytesFor arch atom pl := by
  unfold dataAtomRealizesSliceFor at hreal
  simp only [Bool.and_eq_true, and_assoc, beq_iff_eq] at hreal
  exact dataAtomRealizesBytesFor_full_eq_realizeRODataBytesFor hok hreal.1 hreal.2.2.2

/-- Alias of `dataAtomRealizesBytesFor_eq_realizeRODataBytesFor` under `dataAtomRealizesSliceFor`. -/
theorem dataAtomRealizesSliceFor_eq_realizeRODataBytesFor {RK : Type} {arch : RelocArch RK}
    {atom : arch.ObjDataAtom} {pl : LinkPlacement} {bs : List (BitVec 8)}
    (hok : checkRODataRelocsFor arch atom = true)
    (hreal : dataAtomRealizesSliceFor arch atom pl bs = true) :
    bs = realizeRODataBytesFor arch atom pl :=
  dataAtomRealizesBytesFor_eq_realizeRODataBytesFor hok hreal

@[simp] theorem LinkPlacement.targetBase_sym (pl : LinkPlacement) (name : String) (isWeak : Bool) :
    pl.targetBase (.sym name isWeak) = pl.symAddr name :=
  rfl

private theorem roDataChunksFor_flatten_drop_reloc {RK : Type} (arch : RelocArch RK)
    (atom : arch.ObjDataAtom) (pl : LinkPlacement)
    (hatom_len : (arch.dataBytes atom).length = arch.dataSize atom) :
    ∀ (pos : Nat) (rs : List arch.RelocSite) (off w : Nat) (r : arch.RelocSite),
      checkSortedAbsRelocsFor arch (arch.dataSize atom) pos rs = true →
      rs.find? (fun r' => arch.relOffset r' == off) = some r →
      absDataRelocWidthFor arch (arch.relKind r) = some w →
      off + w ≤ arch.dataSize atom ∧
      (((roDataChunksFor arch atom pl pos rs).flatten).drop (off - pos)).take w =
        realizeDataRelocChunkFor arch pl r
  | _, [], _, _, _, _, hfind, _ => nomatch hfind
  | pos, r0 :: rest, off, w, r, hok, hfind, hw => by
    unfold checkSortedAbsRelocsFor at hok
    cases hw0 : absDataRelocWidthFor arch (arch.relKind r0) with
    | none => rw [hw0] at hok; cases hok
    | some w0 =>
      rw [hw0] at hok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨hpos_le, hr0_bnd⟩, hrest_ok⟩ := hok
      have hw0_eq : (absDataRelocWidthFor arch (arch.relKind r0)).getD 0 = w0 := by rw [hw0]; rfl
      have hc0_len : (realizeDataRelocChunkFor arch pl r0).length = w0 :=
        realizeDataRelocChunkFor_length arch pl hw0
      rw [List.find?_cons] at hfind
      cases hbeq : (arch.relOffset r0 == off) with
      | true =>
        rw [hbeq] at hfind
        injection hfind with hr_eq
        subst hr_eq
        have hoff_eq : arch.relOffset r0 = off := beq_iff_eq.mp hbeq
        subst hoff_eq
        rw [hw0] at hw
        injection hw with hw_eq
        subst hw_eq
        refine ⟨hr0_bnd, ?_⟩
        unfold roDataChunksFor
        dsimp only
        rw [hw0_eq]
        by_cases hlt : pos < arch.relOffset r0
        · have hgap_len :
              (((arch.dataBytes atom).drop pos).take (arch.relOffset r0 - pos)).length = arch.relOffset r0 - pos := by
            rw [List.length_take, List.length_drop, hatom_len]
            omega
          simp only [hlt, ↓reduceIte, List.flatten_cons]
          rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
              hgap_len, Nat.sub_self, List.drop_zero,
              List.take_append_of_le_length (by omega), ← hc0_len, List.take_length]
        · have hsub0 : arch.relOffset r0 - pos = 0 := by omega
          simp only [hlt, ↓reduceIte, List.flatten_cons, hsub0, List.drop_zero]
          rw [List.take_append_of_le_length (by omega), ← hc0_len, List.take_length]
      | false =>
        rw [hbeq] at hfind
        dsimp only at hfind
        have hmem_rest : r ∈ rest := List.mem_of_find?_eq_some hfind
        have hr_eq_off : arch.relOffset r = off := by
          have hp := List.find?_some hfind
          exact beq_iff_eq.mp hp
        have hge_next : arch.relOffset r0 + w0 ≤ off := by
          rw [← hr_eq_off]
          exact (checkSortedAbsRelocsFor_all_ge hrest_ok r hmem_rest).1
        obtain ⟨hbnd_ih, hslice_ih⟩ :=
          roDataChunksFor_flatten_drop_reloc arch atom pl hatom_len (arch.relOffset r0 + w0) rest off w r
            hrest_ok hfind hw
        refine ⟨hbnd_ih, ?_⟩
        unfold roDataChunksFor
        dsimp only
        rw [hw0_eq]
        by_cases hlt : pos < arch.relOffset r0
        · have hgap_len :
              (((arch.dataBytes atom).drop pos).take (arch.relOffset r0 - pos)).length = arch.relOffset r0 - pos := by
            rw [List.length_take, List.length_drop, hatom_len]
            omega
          simp only [hlt, ↓reduceIte, List.flatten_cons]
          rw [← List.append_assoc]
          have hpref_len :
              ((((arch.dataBytes atom).drop pos).take (arch.relOffset r0 - pos)) ++
                realizeDataRelocChunkFor arch pl r0).length = (arch.relOffset r0 + w0) - pos := by
            rw [List.length_append, hgap_len, hc0_len]
            omega
          rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hpref_len]
          have hsub_eq : off - pos - (arch.relOffset r0 + w0 - pos) = off - (arch.relOffset r0 + w0) := by omega
          rw [hsub_eq]
          exact hslice_ih
        · simp only [hlt, ↓reduceIte, List.flatten_cons]
          rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hc0_len]
          have hsub_eq : off - pos - w0 = off - (arch.relOffset r0 + w0) := by omega
          rw [hsub_eq]
          exact hslice_ih

/-- Pure subslice lookup for a relocated entry `r` in `realizeRODataBytesFor arch atom pl`. -/
theorem realizeRODataBytesFor_readSlice_reloc {RK : Type} {arch : RelocArch RK}
    {atom : arch.ObjDataAtom} (pl : LinkPlacement)
    {off w : Nat} {r : arch.RelocSite}
    (hok : checkRODataRelocsFor arch atom = true)
    (hrel : relocSiteAtFor arch (arch.dataRelocs atom) off = some r)
    (hw : absDataRelocWidthFor arch (arch.relKind r) = some w) :
    off + w ≤ arch.dataSize atom ∧
    AtomSep.Pure.readSlice (realizeRODataBytesFor arch atom pl) off w =
      realizeDataRelocChunkFor arch pl r := by
  unfold checkRODataRelocsFor at hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  unfold realizeRODataBytesFor AtomSep.Pure.readSlice
  rw [concatByteChunks_eq_flatten]
  simpa only [Nat.sub_zero] using
    roDataChunksFor_flatten_drop_reloc arch atom pl hok.1 0 (arch.dataRelocs atom) off w r hok.2 hrel hw

/-! ## 4. Generic `[IpmLogic Prop_]` Separation-Logic Extraction Theorems -/

/-- Extract the full realized persistent `L.ptsTo` byte slice from `RODataAtomLoadedG arch atom pl`. -/
theorem roDataAtomLoadedG_realizes_bytes {Prop_ RK : Type} [L : IpmLogic Prop_]
    (arch : RelocArch RK) (atom : arch.ObjDataAtom) (pl : LinkPlacement)
    (hok : checkRODataRelocsFor arch atom = true := by decide) :
    L.Entails (RODataAtomLoadedG arch atom pl)
      (L.ptsTo (pl.atomAddr (arch.dataId atom)) .discarded (realizeRODataBytesFor arch atom pl)) := by
  unfold RODataAtomLoadedG
  refine L.sepExistsT_elim fun slice => L.pure_sepConj_elim_left fun hreal => ?_
  rw [dataAtomRealizesBytesFor_eq_realizeRODataBytesFor hok hreal]
  exact L.entails_refl _

/-- Extract the full realized initial exclusive `L.ptsTo` byte slice from `RWDataAtomInitG arch atom pl`. -/
theorem rwDataAtomInitG_realizes_bytes {Prop_ RK : Type} [L : IpmLogic Prop_]
    (arch : RelocArch RK) (atom : arch.ObjDataAtom) (pl : LinkPlacement)
    (hok : checkRODataRelocsFor arch atom = true := by decide) :
    L.Entails (RWDataAtomInitG arch atom pl)
      (L.ptsTo (pl.atomAddr (arch.dataId atom)) .full (realizeRODataBytesFor arch atom pl)) := by
  unfold RWDataAtomInitG
  refine L.sepExistsT_elim fun slice => L.pure_sepConj_elim_left fun hreal => ?_
  rw [dataAtomRealizesBytesFor_eq_realizeRODataBytesFor hok hreal]
  exact L.entails_refl _

/-- Extract an arbitrary subslice `AtomSep.Pure.readSlice (realizeRODataBytesFor arch atom pl) off len`
    from `RODataAtomLoadedG arch atom pl`. -/
theorem roDataAtomLoadedG_extract_subslice {Prop_ RK : Type} [L : IpmLogic Prop_]
    (arch : RelocArch RK) (atom : arch.ObjDataAtom) (pl : LinkPlacement)
    (off len : Nat)
    (hok : checkRODataRelocsFor arch atom = true := by decide)
    (hbnd : off + len ≤ arch.dataSize atom := by decide) :
    L.Entails (RODataAtomLoadedG arch atom pl)
      (L.ptsTo (pl.atomAddr (arch.dataId atom) + BitVec.ofNat 64 off) .discarded
        (AtomSep.Pure.readSlice (realizeRODataBytesFor arch atom pl) off len)) := by
  refine L.entails_trans (roDataAtomLoadedG_realizes_bytes arch atom pl hok) ?_
  have hlen := realizeRODataBytesFor_length pl hok
  exact ptsTo_slice_ro_pers off len (by omega)

/-- Extract a single `.abs64` relocated pointer byte slice from `RODataAtomLoadedG arch atom pl`. -/
theorem roDataAtomLoadedG_extract_abs64 {Prop_ RK : Type} [L : IpmLogic Prop_]
    (arch : RelocArch RK) (atom : arch.ObjDataAtom) (pl : LinkPlacement)
    (off : Nat) (kind : RK) (tgt : TargetRef) (addend : Int)
    (hk : arch.dataRelocClass kind = .abs64)
    (hok : checkRODataRelocsFor arch atom = true := by decide)
    (hrel : relocSiteAtFor arch (arch.dataRelocs atom) off =
      some (arch.mkReloc off kind tgt addend) := by decide) :
    L.Entails (RODataAtomLoadedG arch atom pl)
      (L.ptsTo (pl.atomAddr (arch.dataId atom) + BitVec.ofNat 64 off) .discarded
        (AsmCore.leBytes64 (pl.resolveTarget tgt addend))) := by
  have hw : absDataRelocWidthFor arch (arch.relKind (arch.mkReloc off kind tgt addend)) = some 8 := by
    simp [absDataRelocWidthFor, arch.relKind_mkReloc, hk]
  obtain ⟨hbnd, hsl⟩ := realizeRODataBytesFor_readSlice_reloc pl hok hrel hw
  have hchunk : realizeDataRelocChunkFor arch pl (arch.mkReloc off kind tgt addend) =
      AsmCore.leBytes64 (pl.resolveTarget tgt addend) := by
    simp [realizeDataRelocChunkFor, arch.relKind_mkReloc, arch.relTarget_mkReloc,
      arch.relAddend_mkReloc, hk]
  rw [← hchunk, ← hsl]
  exact roDataAtomLoadedG_extract_subslice arch atom pl off 8 hok hbnd

/-- Zero-addend symbol specialization of `roDataAtomLoadedG_extract_abs64`. -/
theorem roDataAtomLoadedG_extract_sym_abs64 {Prop_ RK : Type} [L : IpmLogic Prop_]
    (arch : RelocArch RK) (atom : arch.ObjDataAtom) (pl : LinkPlacement)
    (off : Nat) (kind : RK) (sym : String) (isWeak : Bool := false)
    (hk : arch.dataRelocClass kind = .abs64)
    (hok : checkRODataRelocsFor arch atom = true := by decide)
    (hrel : relocSiteAtFor arch (arch.dataRelocs atom) off =
      some (arch.mkReloc off kind (.sym sym isWeak) 0) := by decide) :
    L.Entails (RODataAtomLoadedG arch atom pl)
      (L.ptsTo (pl.atomAddr (arch.dataId atom) + BitVec.ofNat 64 off) .discarded
        (AsmCore.leBytes64 (pl.symAddr sym))) := by
  have h := roDataAtomLoadedG_extract_abs64 (Prop_ := Prop_) arch atom pl off kind
    (.sym sym isWeak) 0 hk hok hrel
  have hres : pl.resolveTarget (.sym sym isWeak) 0 = pl.symAddr sym := by
    unfold LinkPlacement.resolveTarget
    simp [LinkPlacement.targetBase]
  rwa [hres] at h

/-- Extract a single `.abs32` relocated word byte slice from `RODataAtomLoadedG arch atom pl`. -/
theorem roDataAtomLoadedG_extract_abs32 {Prop_ RK : Type} [L : IpmLogic Prop_]
    (arch : RelocArch RK) (atom : arch.ObjDataAtom) (pl : LinkPlacement)
    (off : Nat) (kind : RK) (tgt : TargetRef) (addend : Int)
    (hk : arch.dataRelocClass kind = .abs32)
    (hok : checkRODataRelocsFor arch atom = true := by decide)
    (hrel : relocSiteAtFor arch (arch.dataRelocs atom) off =
      some (arch.mkReloc off kind tgt addend) := by decide) :
    L.Entails (RODataAtomLoadedG arch atom pl)
      (L.ptsTo (pl.atomAddr (arch.dataId atom) + BitVec.ofNat 64 off) .discarded
        (AsmCore.leBytes32 ((pl.resolveTarget tgt addend).truncate 32))) := by
  have hw : absDataRelocWidthFor arch (arch.relKind (arch.mkReloc off kind tgt addend)) = some 4 := by
    simp [absDataRelocWidthFor, arch.relKind_mkReloc, hk]
  obtain ⟨hbnd, hsl⟩ := realizeRODataBytesFor_readSlice_reloc pl hok hrel hw
  have hchunk : realizeDataRelocChunkFor arch pl (arch.mkReloc off kind tgt addend) =
      AsmCore.leBytes32 ((pl.resolveTarget tgt addend).truncate 32) := by
    simp [realizeDataRelocChunkFor, arch.relKind_mkReloc, arch.relTarget_mkReloc,
      arch.relAddend_mkReloc, hk]
  rw [← hchunk, ← hsl]
  exact roDataAtomLoadedG_extract_subslice arch atom pl off 4 hok hbnd

end AtomSep.ObjLink

end
