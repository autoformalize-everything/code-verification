/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Pure
public import CaseStudies.Hashbrown.Proofs.Pure.Defs

/-!
# Pure 8-Byte NEON Control-Group & Mirror-Slice Algebra (`CaseStudies.Hashbrown.Proofs.Pure.ControlGroup`)

Pure bitvector and list-slice lemmas for `hashbrown` v0.17.1 AArch64 NEON 8-byte control groups
(`Group::WIDTH = 8`):
1. `h2Tag`, `TAG_EMPTY`, `TAG_DELETED`, and `BucketEntry.ctrlByte` sign-bit / bit-0 properties,
2. `mirrorCtrlBytes` 8-byte window reads (`groupLaneByte` and `leWord64`),
3. Pure 8-lane NEON mask operations (`cmeq`, `cmlt #0`, `cmge #0`, `umaxv`), `0x8080808080808080`
   bitmask iteration (`rbit64`, `clz64`, `(m - 1) &&& m`), and `remove` leading/trailing empty
   counts,
4. `set_ctrl(idx, b)` dual-write mirror preservation (`buckets = 4` and `buckets = 2^k ≥ 8`) and
   `rehash_in_place` 8-byte `cmlt + orr #0x80` control conversion.

Imports **only** `ProofLib.Pure` and `CaseStudies.Hashbrown.Proofs.Pure.Defs`.
-/

set_option autoImplicit false

@[expose] public section

namespace CaseStudies.Hashbrown.Pure

/-! ## 1. Control-Tag Byte Properties (`h2Tag`, `TAG_EMPTY`, `TAG_DELETED`) -/

/-- `0x8080808080808080` (`BITMASK_MASK` on AArch64 NEON in `hashbrown` v0.17.1). -/
def BITMASK_MASK : BitVec 64 := 0x8080808080808080#64

theorem fxHash_ushiftRight_57_eq (k : BitVec 64) :
    fxHash k >>> 57 = fxState k >>> 57 := by
  unfold fxHash
  apply BitVec.eq_of_getLsbD_eq
  intro i _hi
  rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_ushiftRight]
  by_cases h7 : i < 7
  · rw [BitVec.getLsbD_of_ge (fxState k) (32 + (57 + i)) (by omega)]
    simp
  · rw [BitVec.getLsbD_of_ge (fxState k) (57 + i) (by omega),
        BitVec.getLsbD_of_ge (fxState k) (32 + (57 + i)) (by omega)]
    simp

theorem fxState_ushiftRight_57_eq_zeroExtend (k : BitVec 64) :
    fxState k >>> 57 = (h2Tag k).zeroExtend 64 := by
  unfold h2Tag
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.truncate_eq_setWidth,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  by_cases h8 : i < 8
  · simp [hi, h8]
  · rw [BitVec.getLsbD_of_ge (fxState k) (57 + i) (by omega)]
    simp [hi, h8]

@[simp] theorem fxHash_ushiftRight_57_truncate8 (k : BitVec 64) :
    (fxHash k >>> 57).truncate 8 = h2Tag k := by
  rw [fxHash_ushiftRight_57_eq]; rfl

theorem h2Tag_toNat_lt (k : BitVec 64) : (h2Tag k).toNat < 128 := by
  unfold h2Tag
  have hs := (fxState k).isLt
  rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow]
  omega

@[simp] theorem h2Tag_getLsbD_7 (k : BitVec 64) : (h2Tag k).getLsbD 7 = false := by
  unfold h2Tag
  rw [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  simp

@[simp] theorem h2Tag_getElem_7 (k : BitVec 64) : (h2Tag k)[7] = false :=
  h2Tag_getLsbD_7 k

@[simp] theorem h2Tag_msb (k : BitVec 64) : (h2Tag k).msb = false := by
  rw [BitVec.msb_eq_getLsbD_last]
  exact h2Tag_getLsbD_7 k

theorem h2Tag_ne_tagEmpty (k : BitVec 64) : h2Tag k ≠ TAG_EMPTY := by
  intro h
  have hm := congrArg (fun b => b.getLsbD 7) h
  rw [h2Tag_getLsbD_7] at hm
  exact Bool.false_ne_true hm

theorem h2Tag_ne_tagDeleted (k : BitVec 64) : h2Tag k ≠ TAG_DELETED := by
  intro h
  have hm := congrArg (fun b => b.getLsbD 7) h
  rw [h2Tag_getLsbD_7] at hm
  exact Bool.false_ne_true hm

theorem tagEmpty_ne_tagDeleted : TAG_EMPTY ≠ TAG_DELETED := by decide

@[simp] theorem tagEmpty_getLsbD_7 : TAG_EMPTY.getLsbD 7 = true := by decide
@[simp] theorem tagEmpty_msb : TAG_EMPTY.msb = true := by decide
@[simp] theorem tagEmpty_getLsbD_0 : TAG_EMPTY.getLsbD 0 = true := by decide
@[simp] theorem tagDeleted_getLsbD_7 : TAG_DELETED.getLsbD 7 = true := by decide
@[simp] theorem tagDeleted_msb : TAG_DELETED.msb = true := by decide
@[simp] theorem tagDeleted_getLsbD_0 : TAG_DELETED.getLsbD 0 = false := by decide

@[simp] theorem ctrlByte_getLsbD_7 (e : BucketEntry) :
    e.ctrlByte.getLsbD 7 = e.isSpecial := by
  cases e <;> simp [BucketEntry.ctrlByte, BucketEntry.isSpecial]

@[simp] theorem ctrlByte_msb (e : BucketEntry) :
    e.ctrlByte.msb = e.isSpecial := by
  rw [BitVec.msb_eq_getLsbD_last]
  exact ctrlByte_getLsbD_7 e

@[simp] theorem ctrlByte_eq_tagEmpty_iff (e : BucketEntry) :
    e.ctrlByte = TAG_EMPTY ↔ e = .empty := by
  cases e with
  | empty => simp [BucketEntry.ctrlByte]
  | deleted =>
    simp only [BucketEntry.ctrlByte, reduceCtorEq, iff_false]
    exact Ne.symm tagEmpty_ne_tagDeleted
  | full k v =>
    simp only [BucketEntry.ctrlByte, reduceCtorEq, iff_false]
    exact h2Tag_ne_tagEmpty k

@[simp] theorem ctrlByte_eq_tagDeleted_iff (e : BucketEntry) :
    e.ctrlByte = TAG_DELETED ↔ e = .deleted := by
  cases e with
  | empty =>
    simp only [BucketEntry.ctrlByte, reduceCtorEq, iff_false]
    exact tagEmpty_ne_tagDeleted
  | deleted => simp [BucketEntry.ctrlByte]
  | full k v =>
    simp only [BucketEntry.ctrlByte, reduceCtorEq, iff_false]
    exact h2Tag_ne_tagDeleted k

theorem isFull_of_ctrlByte_eq_h2Tag {e : BucketEntry} {q : BitVec 64}
    (h : e.ctrlByte = h2Tag q) :
    ∃ k v : BitVec 64, e = .full k v ∧ h2Tag k = h2Tag q := by
  cases e with
  | empty => exact False.elim (h2Tag_ne_tagEmpty q h.symm)
  | deleted => exact False.elim (h2Tag_ne_tagDeleted q h.symm)
  | full k v => exact ⟨k, v, rfl, h⟩

/-- `LDRSB Wt, [Xn, Xm]` followed by `TBZ Wt, #31` tests bit 7 of the loaded byte. -/
@[simp] theorem signExtend32_zeroExtend64_getLsbD_31 (b : BitVec 8) :
    ((b.signExtend 32).zeroExtend 64).getLsbD 31 = b.getLsbD 7 := by
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth]
  simp only [show (31 : Nat) < 64 by omega, decide_true, Bool.true_and]
  rw [BitVec.getLsbD_signExtend]
  simp [BitVec.msb_eq_getLsbD_last]

/-- `AND X12, X12, #1` on `LDRSB W12` yields `1` on `.empty` (`0xff`) and `0` on `.deleted` (`0x80`). -/
theorem special_signExtend_and_one {e : BucketEntry} (hs : e.isSpecial = true) :
    ((e.ctrlByte.signExtend 32).zeroExtend 64) &&& 1#64 =
      if e = .empty then 1#64 else 0#64 := by
  cases e with
  | empty => decide
  | deleted => decide
  | full _ _ => simp [BucketEntry.isSpecial] at hs

/-- `AND X12, X12, #1` on `LDRB W12` yields `1` on `.empty` (`0xff`) and `0` on `.deleted` (`0x80`). -/
theorem special_zeroExtend_and_one {e : BucketEntry} (hs : e.isSpecial = true) :
    (e.ctrlByte.zeroExtend 64) &&& 1#64 =
      if e = .empty then 1#64 else 0#64 := by
  cases e with
  | empty => decide
  | deleted => decide
  | full _ _ => simp [BucketEntry.isSpecial] at hs

/-! ## 2. 8-Byte Little-Endian Group Words & `mirrorCtrlBytes` Reads -/

/-- Extract byte lane `lane` (`0 ≤ lane < 8`) from a 64-bit group word. -/
def byteLane64 (w : BitVec 64) (lane : Nat) : BitVec 8 :=
  (w >>> (lane * 8)).truncate 8

/-- Little-endian 64-bit group word read from `bs` at offset `pos` (`LDR Dt, [ctrl, pos]`). -/
abbrev leWord64 (bs : List (BitVec 8)) (pos : Nat) : BitVec 64 :=
  Arm64.word64OfBytesLE bs pos

theorem byteLane64_eq_extractLsb' (w : BitVec 64) (lane : Nat) :
    byteLane64 w lane = w.extractLsb' (lane * 8) 8 := by
  unfold byteLane64
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_extractLsb']

private theorem extractLsb'_append_lo {m n : Nat} (hi : BitVec m) (lo : BitVec n) :
    (hi ++ lo).extractLsb' 0 n = lo := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hlt
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp only [Nat.zero_add, hlt, decide_true, Bool.true_and, ↓reduceIte]

private theorem extractLsb'_append_hi {m n : Nat} (hi : BitVec m) (lo : BitVec n) :
    (hi ++ lo).extractLsb' n m = hi := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hlt
  have hge : ¬ (n + i < n) := by omega
  have hsub : n + i - n = i := by omega
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp only [hlt, decide_true, Bool.true_and, hge, ↓reduceIte, hsub]

private theorem extractLsb'_comp {w : Nat} (v : BitVec w) (s₁ l₁ s₂ l₂ : Nat)
    (h : s₂ + l₂ ≤ l₁) :
    (v.extractLsb' s₁ l₁).extractLsb' s₂ l₂ = v.extractLsb' (s₁ + s₂) l₂ := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hl₁ : s₂ + i < l₁ := by omega
  have hassoc : s₁ + (s₂ + i) = s₁ + s₂ + i := by omega
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
  simp only [hi, hl₁, decide_true, Bool.true_and, hassoc]

private theorem extractLsb'_word32_bytes (b3 b2 b1 b0 : BitVec 8) :
    let w := b3 ++ b2 ++ b1 ++ b0
    w.extractLsb' 0 8 = b0 ∧
    w.extractLsb' 8 8 = b1 ∧
    w.extractLsb' 16 8 = b2 ∧
    w.extractLsb' 24 8 = b3 := by
  have h0 : (b3 ++ b2 ++ b1 ++ b0).extractLsb' 0 8 = b0 :=
    extractLsb'_append_lo (b3 ++ b2 ++ b1) b0
  have htop24 : (b3 ++ b2 ++ b1 ++ b0).extractLsb' 8 24 = b3 ++ b2 ++ b1 :=
    extractLsb'_append_hi (b3 ++ b2 ++ b1) b0
  have h8 : (b3 ++ b2 ++ b1 ++ b0).extractLsb' 8 8 = b1 := by
    rw [← extractLsb'_comp (b3 ++ b2 ++ b1 ++ b0) 8 24 0 8 (by omega), htop24]
    exact extractLsb'_append_lo (b3 ++ b2) b1
  have htop16 : (b3 ++ b2 ++ b1).extractLsb' 8 16 = b3 ++ b2 :=
    extractLsb'_append_hi (b3 ++ b2) b1
  have h16 : (b3 ++ b2 ++ b1 ++ b0).extractLsb' 16 8 = b2 := by
    change (b3 ++ b2 ++ b1 ++ b0).extractLsb' (8 + 8) 8 = b2
    rw [← extractLsb'_comp (b3 ++ b2 ++ b1 ++ b0) 8 24 8 8 (by omega), htop24,
        ← extractLsb'_comp (b3 ++ b2 ++ b1) 8 16 0 8 (by omega), htop16]
    exact extractLsb'_append_lo b3 b2
  have h24 : (b3 ++ b2 ++ b1 ++ b0).extractLsb' 24 8 = b3 := by
    change (b3 ++ b2 ++ b1 ++ b0).extractLsb' (8 + 16) 8 = b3
    rw [← extractLsb'_comp (b3 ++ b2 ++ b1 ++ b0) 8 24 16 8 (by omega), htop24]
    change (b3 ++ b2 ++ b1).extractLsb' (8 + 8) 8 = b3
    rw [← extractLsb'_comp (b3 ++ b2 ++ b1) 8 16 8 8 (by omega), htop16]
    exact extractLsb'_append_hi b3 b2
  exact ⟨h0, h8, h16, h24⟩

theorem byteLane64_leWord64 (bs : List (BitVec 8)) (pos : Nat) {lane : Nat} (hlane : lane < 8) :
    byteLane64 (leWord64 bs pos) lane = bs.getD (pos + lane) 0#8 := by
  rw [byteLane64_eq_extractLsb']
  unfold leWord64 Arm64.word64OfBytesLE Arm64.word32OfBytesLE
  let lo := (bs.getD (pos + 3) 0#8) ++ (bs.getD (pos + 2) 0#8) ++
            (bs.getD (pos + 1) 0#8) ++ (bs.getD pos 0#8)
  let hi := (bs.getD (pos + 4 + 3) 0#8) ++ (bs.getD (pos + 4 + 2) 0#8) ++
            (bs.getD (pos + 4 + 1) 0#8) ++ (bs.getD (pos + 4) 0#8)
  change (hi ++ lo).extractLsb' (lane * 8) 8 = bs.getD (pos + lane) 0#8
  have hlo32 : (hi ++ lo).extractLsb' 0 32 = lo := extractLsb'_append_lo hi lo
  have hhi32 : (hi ++ lo).extractLsb' 32 32 = hi := extractLsb'_append_hi hi lo
  obtain ⟨hl0, hl1, hl2, hl3⟩ := extractLsb'_word32_bytes
    (bs.getD (pos + 3) 0#8) (bs.getD (pos + 2) 0#8) (bs.getD (pos + 1) 0#8) (bs.getD pos 0#8)
  obtain ⟨hh0, hh1, hh2, hh3⟩ := extractLsb'_word32_bytes
    (bs.getD (pos + 4 + 3) 0#8) (bs.getD (pos + 4 + 2) 0#8)
    (bs.getD (pos + 4 + 1) 0#8) (bs.getD (pos + 4) 0#8)
  match lane, hlane with
  | 0, _ =>
    rw [← extractLsb'_comp (hi ++ lo) 0 32 0 8 (by omega), hlo32]
    exact hl0
  | 1, _ =>
    rw [← extractLsb'_comp (hi ++ lo) 0 32 8 8 (by omega), hlo32]
    exact hl1
  | 2, _ =>
    rw [← extractLsb'_comp (hi ++ lo) 0 32 16 8 (by omega), hlo32]
    exact hl2
  | 3, _ =>
    rw [← extractLsb'_comp (hi ++ lo) 0 32 24 8 (by omega), hlo32]
    exact hl3
  | 4, _ =>
    change (hi ++ lo).extractLsb' (32 + 0) 8 = bs.getD (pos + 4) 0#8
    rw [← extractLsb'_comp (hi ++ lo) 32 32 0 8 (by omega), hhi32]
    exact hh0
  | 5, _ =>
    change (hi ++ lo).extractLsb' (32 + 8) 8 = bs.getD (pos + 5) 0#8
    rw [← extractLsb'_comp (hi ++ lo) 32 32 8 8 (by omega), hhi32]
    have hp : pos + 4 + 1 = pos + 5 := by omega
    rwa [hp] at hh1
  | 6, _ =>
    change (hi ++ lo).extractLsb' (32 + 16) 8 = bs.getD (pos + 6) 0#8
    rw [← extractLsb'_comp (hi ++ lo) 32 32 16 8 (by omega), hhi32]
    have hp : pos + 4 + 2 = pos + 6 := by omega
    rwa [hp] at hh2
  | 7, _ =>
    change (hi ++ lo).extractLsb' (32 + 24) 8 = bs.getD (pos + 7) 0#8
    rw [← extractLsb'_comp (hi ++ lo) 32 32 24 8 (by omega), hhi32]
    have hp : pos + 4 + 3 = pos + 7 := by omega
    rwa [hp] at hh3

@[simp] theorem leWord64_replicate_tagEmpty :
    leWord64 (List.replicate 8 TAG_EMPTY) 0 = 0xffffffffffffffff#64 := by decide

theorem mirrorCtrlBytes_length {buckets : Nat} {primary : List (BitVec 8)}
    (hp : primary.length = buckets) (hb : buckets = 4 ∨ 8 ≤ buckets) :
    (mirrorCtrlBytes buckets primary).length = buckets + 8 := by
  unfold mirrorCtrlBytes
  rcases hb with rfl | hb8
  · simp [hp]
  · have hne : buckets ≠ 4 := by omega
    simp [hne, hp]; omega

theorem groupLaneByte_of_ge_eight {entries : List BucketEntry} {pos lane : Nat}
    (hb : 8 ≤ entries.length) :
    groupLaneByte entries pos lane =
      (entries[(pos + lane) % entries.length]'(Nat.mod_lt _ (by omega))).ctrlByte := by
  unfold groupLaneByte
  have hne : entries.length ≠ 4 := by omega
  have hlt : (pos + lane) % entries.length < entries.length := Nat.mod_lt _ (by omega)
  simp [hne, List.getElem?_eq_getElem hlt]

theorem groupLaneByte_of_four_pad {entries : List BucketEntry} {pos lane : Nat}
    (hb : entries.length = 4) (hlo : 4 ≤ pos + lane) (hhi : pos + lane < 8) :
    groupLaneByte entries pos lane = TAG_EMPTY := by
  unfold groupLaneByte
  simp [hb, hlo, hhi]

theorem groupLaneByte_of_four_bucket {entries : List BucketEntry} {pos lane : Nat}
    (hb : entries.length = 4) (hpad : ¬ (4 ≤ pos + lane ∧ pos + lane < 8)) :
    groupLaneByte entries pos lane =
      (entries[(pos + lane) % 4]'(by omega)).ctrlByte := by
  unfold groupLaneByte
  have hlt4 : (pos + lane) % 4 < entries.length := by omega
  simp only [hb, hpad, and_false, ↓reduceIte]
  rw [List.getElem?_eq_getElem hlt4]
  rfl

theorem mirrorCtrlBytes_getElem_groupLaneByte {entries : List BucketEntry} {pos lane : Nat}
    (hb : entries.length = 4 ∨ 8 ≤ entries.length)
    (hpos : pos < entries.length) (hlane : lane < 8) :
    (mirrorCtrlBytes entries.length (entries.map BucketEntry.ctrlByte))[pos + lane]'(by
      rw [mirrorCtrlBytes_length (by simp) hb]; omega) =
      groupLaneByte entries pos lane := by
  let primary := entries.map BucketEntry.ctrlByte
  have hp : primary.length = entries.length := List.length_map _
  rcases hb with hb4 | hb8
  · by_cases hlt4 : pos + lane < 4
    · have hn : ¬ (4 ≤ pos + lane ∧ pos + lane < 8) := by omega
      rw [groupLaneByte_of_four_bucket hb4 hn]
      unfold mirrorCtrlBytes
      simp only [hb4, ↓reduceIte]
      have h1 : pos + lane < (primary ++ List.replicate 4 TAG_EMPTY).length := by simp [hp, hb4]; omega
      have h2 : pos + lane < primary.length := by simp [hp, hb4]; omega
      rw [List.getElem_append_left h1, List.getElem_append_left h2]
      have hmod : (pos + lane) % 4 = pos + lane := Nat.mod_eq_of_lt hlt4
      simp only [primary, List.getElem_map, hmod]
    · by_cases hlt8 : pos + lane < 8
      · rw [groupLaneByte_of_four_pad hb4 (by omega) hlt8]
        unfold mirrorCtrlBytes
        simp only [hb4, ↓reduceIte]
        have h1 : pos + lane < (primary ++ List.replicate 4 TAG_EMPTY).length := by simp [hp, hb4]; omega
        have h2 : primary.length ≤ pos + lane := by simp [hp, hb4]; omega
        rw [List.getElem_append_left h1, List.getElem_append_right h2, List.getElem_replicate]
      · have hn : ¬ (4 ≤ pos + lane ∧ pos + lane < 8) := by omega
        rw [groupLaneByte_of_four_bucket hb4 hn]
        unfold mirrorCtrlBytes
        simp only [hb4, ↓reduceIte]
        have hge : (primary ++ List.replicate 4 TAG_EMPTY).length ≤ pos + lane := by simp [hp, hb4]; omega
        rw [List.getElem_append_right hge]
        simp only [primary, List.getElem_map]
        congr 2
        simp only [List.length_append, List.length_map, List.length_replicate, hb4]
        omega
  · have hne : entries.length ≠ 4 := by omega
    rw [groupLaneByte_of_ge_eight hb8]
    unfold mirrorCtrlBytes
    simp only [hne, ↓reduceIte]
    by_cases hlt : pos + lane < entries.length
    · have hmod : (pos + lane) % entries.length = pos + lane := Nat.mod_eq_of_lt hlt
      have hp_lt : pos + lane < primary.length := by omega
      rw [List.getElem_append_left hp_lt]
      simp only [primary, List.getElem_map, hmod]
    · have hge : primary.length ≤ pos + lane := by omega
      have hmod : (pos + lane) % entries.length = pos + lane - entries.length := by
        have hsplit : pos + lane = (pos + lane - entries.length) + entries.length := by omega
        conv => lhs; rw [hsplit]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [List.getElem_append_right hge]
      simp only [List.getElem_take, primary, List.getElem_map, hp, hmod]

theorem byteLane64_leWord64_mirrorCtrlBytes {entries : List BucketEntry} {pos lane : Nat}
    (hb : entries.length = 4 ∨ 8 ≤ entries.length)
    (hpos : pos < entries.length) (hlane : lane < 8) :
    byteLane64 (leWord64 (mirrorCtrlBytes entries.length (entries.map BucketEntry.ctrlByte)) pos) lane =
      groupLaneByte entries pos lane := by
  rw [byteLane64_leWord64 _ _ hlane]
  have hlen : (mirrorCtrlBytes entries.length (entries.map BucketEntry.ctrlByte)).length =
      entries.length + 8 := mirrorCtrlBytes_length (List.length_map _) hb
  have hlt : pos + lane < (mirrorCtrlBytes entries.length (entries.map BucketEntry.ctrlByte)).length := by
    omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  exact mirrorCtrlBytes_getElem_groupLaneByte hb hpos hlane

theorem readSlice_mirrorCtrlBytes_eq {entries : List BucketEntry} {pos : Nat}
    (hb : entries.length = 4 ∨ 8 ≤ entries.length) (hpos : pos < entries.length) :
    AtomSep.Pure.readSlice (mirrorCtrlBytes entries.length (entries.map BucketEntry.ctrlByte)) pos 8 =
      (List.range 8).map (groupLaneByte entries pos) := by
  have hlen : (mirrorCtrlBytes entries.length (entries.map BucketEntry.ctrlByte)).length =
      entries.length + 8 := mirrorCtrlBytes_length (List.length_map _) hb
  apply List.ext_getElem
  · rw [AtomSep.Pure.readSlice_length (by omega)]; simp
  · intro i hi1 _hi2
    rw [AtomSep.Pure.readSlice_length (by omega)] at hi1
    simp only [AtomSep.Pure.readSlice, List.getElem_take, List.getElem_drop,
               List.getElem_map, List.getElem_range]
    exact mirrorCtrlBytes_getElem_groupLaneByte hb hpos hi1

/-! ## 3. Pure 8-Lane NEON & Bitmask Evaluators (`cmeq`, `cmlt`, `cmge`, `umaxv`, `rbit`, `clz`) -/

/-- Pure 64-bit bit-reverse (`RBIT Xd, Xn`, identical loop structure to `Arm64.reverseBits`). -/
def rbit64 (bv : BitVec 64) : BitVec 64 :=
  Id.run do
    let mut acc : BitVec 64 := 0
    for i in [0:64] do
      if bv.getLsbD i then
        acc := acc ||| (BitVec.ofNat 64 1 <<< (64 - 1 - i))
    return acc

/-- Pure 64-bit count-leading-zeros (`CLZ Xd, Xn`, identical recursion to `Arm64.countLeadingZeros`). -/
def clz64 (bv : BitVec 64) : Nat :=
  let rec loop (k : Nat) : Nat :=
    match k with
    | 0 => 64
    | k' + 1 =>
      if bv.getLsbD k' then 64 - 1 - k'
      else loop k'
  loop 64

/-- Pure 8-bit count-leading-zeros (`0..8`) for 8-lane summary masks. -/
def clz8 (m8 : BitVec 8) : Nat :=
  if m8.getLsbD 7 then 0
  else if m8.getLsbD 6 then 1
  else if m8.getLsbD 5 then 2
  else if m8.getLsbD 4 then 3
  else if m8.getLsbD 3 then 4
  else if m8.getLsbD 2 then 5
  else if m8.getLsbD 1 then 6
  else if m8.getLsbD 0 then 7
  else 8

/-- Lowest set bit (`0..7`) of an 8-bit lane mask, or `8` when `m8 = 0#8`. -/
def lowestSetBit8 (m8 : BitVec 8) : Nat :=
  if m8.getLsbD 0 then 0
  else if m8.getLsbD 1 then 1
  else if m8.getLsbD 2 then 2
  else if m8.getLsbD 3 then 3
  else if m8.getLsbD 4 then 4
  else if m8.getLsbD 5 then 5
  else if m8.getLsbD 6 then 6
  else if m8.getLsbD 7 then 7
  else 8

/-- Pack 8 booleans (`b7` MSB .. `b0` LSB) into an 8-bit mask. -/
def mkByte8 (b7 b6 b5 b4 b3 b2 b1 b0 : Bool) : BitVec 8 :=
  BitVec.ofBool b7 ++ BitVec.ofBool b6 ++
  BitVec.ofBool b5 ++ BitVec.ofBool b4 ++
  BitVec.ofBool b3 ++ BitVec.ofBool b2 ++
  BitVec.ofBool b1 ++ BitVec.ofBool b0

/-- Pack a lane predicate `0..7 → Bool` into an 8-bit mask (`bit i = pred i`). -/
def packMask8 (pred : Nat → Bool) : BitVec 8 :=
  mkByte8 (pred 7) (pred 6) (pred 5) (pred 4) (pred 3) (pred 2) (pred 1) (pred 0)

/-- Expand an 8-bit lane mask to 8 bytes of `0xff` / `0x00` (`cmeq` / `cmlt` / `cmge` output). -/
def expandByteMask (m8 : BitVec 8) : BitVec 64 :=
  (if m8.getLsbD 7 then 0xff#8 else 0x00#8) ++
  (if m8.getLsbD 6 then 0xff#8 else 0x00#8) ++
  (if m8.getLsbD 5 then 0xff#8 else 0x00#8) ++
  (if m8.getLsbD 4 then 0xff#8 else 0x00#8) ++
  (if m8.getLsbD 3 then 0xff#8 else 0x00#8) ++
  (if m8.getLsbD 2 then 0xff#8 else 0x00#8) ++
  (if m8.getLsbD 1 then 0xff#8 else 0x00#8) ++
  (if m8.getLsbD 0 then 0xff#8 else 0x00#8)

/-- Expand an 8-bit lane mask to 8 bytes of `0x80` / `0x00` (`& 0x8080808080808080` `BitMask`). -/
def expandHighBitMask (m8 : BitVec 8) : BitVec 64 :=
  (if m8.getLsbD 7 then 0x80#8 else 0x00#8) ++
  (if m8.getLsbD 6 then 0x80#8 else 0x00#8) ++
  (if m8.getLsbD 5 then 0x80#8 else 0x00#8) ++
  (if m8.getLsbD 4 then 0x80#8 else 0x00#8) ++
  (if m8.getLsbD 3 then 0x80#8 else 0x00#8) ++
  (if m8.getLsbD 2 then 0x80#8 else 0x00#8) ++
  (if m8.getLsbD 1 then 0x80#8 else 0x00#8) ++
  (if m8.getLsbD 0 then 0x80#8 else 0x00#8)

/-- Pure unary SIMD lane mapper (identical body to `Arm64.mapSimdLanes`). -/
def pureMapSimdLanes (q : Bool) (esize : Nat) (v : BitVec 128) (f : BitVec 128 → BitVec 128) :
    BitVec 128 :=
  let totalBits := if q then 128 else 64
  let numLanes := totalBits / esize
  let mask : BitVec 128 := (1#128 <<< esize) - 1#128
  Id.run do
    let mut acc : BitVec 128 := 0#128
    for i in [0:numLanes] do
      let lane := (v >>> (i * esize)) &&& mask
      let outLane := (f lane) &&& mask
      acc := acc ||| (outLane <<< (i * esize))
    return acc

/-- Pure binary SIMD lane zipper (identical body to `Arm64.zipSimdLanes`). -/
def pureZipSimdLanes (q : Bool) (esize : Nat) (vn vm : BitVec 128)
    (f : BitVec 128 → BitVec 128 → BitVec 128) : BitVec 128 :=
  let totalBits := if q then 128 else 64
  let numLanes := totalBits / esize
  let mask : BitVec 128 := (1#128 <<< esize) - 1#128
  Id.run do
    let mut acc : BitVec 128 := 0#128
    for i in [0:numLanes] do
      let a := (vn >>> (i * esize)) &&& mask
      let b := (vm >>> (i * esize)) &&& mask
      let outLane := (f a b) &&& mask
      acc := acc ||| (outLane <<< (i * esize))
    return acc

/-- Pure 128-bit `CMLT Vd.8B, Vn.8B, #0` (identical body to `SimdStep.evalCmltZero8b`). -/
def pureCmltZero8b (vn : BitVec 128) : BitVec 128 :=
  pureMapSimdLanes false 8 vn (fun a => if a.getLsbD 7 then 0xff#128 else 0#128)

/-- Pure 128-bit `CMGE Vd.8B, Vn.8B, #0` (identical body to `SimdStep.evalCmgeZero8b`). -/
def pureCmgeZero8b (vn : BitVec 128) : BitVec 128 :=
  pureMapSimdLanes false 8 vn (fun a => if !a.getLsbD 7 then 0xff#128 else 0#128)

/-- Pure 128-bit `UMAXV Bd, Vn.8B` (identical body to `SimdStep.evalUmaxv8b`). -/
def pureUmaxv8b (vn : BitVec 128) : BitVec 128 :=
  Id.run do
    let mut cur : BitVec 128 := 0#128
    for i in [0:8] do
      let lane := (vn >>> (i * 8)) &&& 0xff#128
      if BitVec.ult cur lane then
        cur := lane
    return cur

private theorem getLsbD_append_ofBool {n : Nat} (hi : BitVec n) (b : Bool) (i : Nat) :
    (hi ++ BitVec.ofBool b).getLsbD i = if i = 0 then b else hi.getLsbD (i - 1) := by
  rw [BitVec.getLsbD_append]
  cases i with
  | zero => simp
  | succ k => simp

private theorem mkByte8_getLsbD_fin :
    ∀ (b7 b6 b5 b4 b3 b2 b1 b0 : Bool),
      (mkByte8 b7 b6 b5 b4 b3 b2 b1 b0).getLsbD 0 = b0 ∧
      (mkByte8 b7 b6 b5 b4 b3 b2 b1 b0).getLsbD 1 = b1 ∧
      (mkByte8 b7 b6 b5 b4 b3 b2 b1 b0).getLsbD 2 = b2 ∧
      (mkByte8 b7 b6 b5 b4 b3 b2 b1 b0).getLsbD 3 = b3 ∧
      (mkByte8 b7 b6 b5 b4 b3 b2 b1 b0).getLsbD 4 = b4 ∧
      (mkByte8 b7 b6 b5 b4 b3 b2 b1 b0).getLsbD 5 = b5 ∧
      (mkByte8 b7 b6 b5 b4 b3 b2 b1 b0).getLsbD 6 = b6 ∧
      (mkByte8 b7 b6 b5 b4 b3 b2 b1 b0).getLsbD 7 = b7 := by
  intro b7 b6 b5 b4 b3 b2 b1 b0
  simp only [mkByte8, getLsbD_append_ofBool, Nat.reduceEqDiff, Nat.reduceSub, ↓reduceIte,
             BitVec.getLsbD_ofBool, decide_true, Bool.true_and, and_self]

private theorem getLsbD_append8_lt {n : Nat} (hi : BitVec n) (lo : BitVec 8) {r : Nat} (hr : r < 8) :
    (hi ++ lo).getLsbD (0 * 8 + r) = lo.getLsbD r := by
  rw [Nat.zero_mul, Nat.zero_add, BitVec.getLsbD_append]
  simp only [hr, ↓reduceIte]

private theorem getLsbD_append8_add {n : Nat} (hi : BitVec n) (lo : BitVec 8) (k r : Nat) :
    (hi ++ lo).getLsbD ((k + 1) * 8 + r) = hi.getLsbD (k * 8 + r) := by
  have h : (k + 1) * 8 + r = 8 + (k * 8 + r) := by
    rw [Nat.succ_mul, Nat.add_comm (k * 8) 8, Nat.add_assoc]
  rw [h, BitVec.getLsbD_append]
  simp only [Nat.not_lt.mpr (Nat.le_add_right 8 _), ↓reduceIte, Nat.add_sub_cancel_left]

private theorem bytes8_getLsbD_qr (b7 b6 b5 b4 b3 b2 b1 b0 : BitVec 8) (q r : Nat)
    (hq : q < 8) (hr : r < 8) :
    (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0).getLsbD (q * 8 + r) =
      match (generalizing := false) q with
      | 0 => b0.getLsbD r | 1 => b1.getLsbD r | 2 => b2.getLsbD r | 3 => b3.getLsbD r
      | 4 => b4.getLsbD r | 5 => b5.getLsbD r | 6 => b6.getLsbD r | _ => b7.getLsbD r := by
  match q with
  | 0 => exact getLsbD_append8_lt _ b0 hr
  | 1 => rw [getLsbD_append8_add]; exact getLsbD_append8_lt _ b1 hr
  | 2 => rw [getLsbD_append8_add, getLsbD_append8_add]; exact getLsbD_append8_lt _ b2 hr
  | 3 => rw [getLsbD_append8_add, getLsbD_append8_add, getLsbD_append8_add]; exact getLsbD_append8_lt _ b3 hr
  | 4 => rw [getLsbD_append8_add, getLsbD_append8_add, getLsbD_append8_add, getLsbD_append8_add]; exact getLsbD_append8_lt _ b4 hr
  | 5 => rw [getLsbD_append8_add, getLsbD_append8_add, getLsbD_append8_add, getLsbD_append8_add, getLsbD_append8_add]; exact getLsbD_append8_lt _ b5 hr
  | 6 => rw [getLsbD_append8_add, getLsbD_append8_add, getLsbD_append8_add, getLsbD_append8_add, getLsbD_append8_add, getLsbD_append8_add]; exact getLsbD_append8_lt _ b6 hr
  | 7 => rw [getLsbD_append8_add, getLsbD_append8_add, getLsbD_append8_add, getLsbD_append8_add, getLsbD_append8_add, getLsbD_append8_add, getLsbD_append8_add, Nat.zero_mul, Nat.zero_add]; rfl
  | _ + 8 => exact absurd hq (Nat.not_lt.mpr (Nat.le_add_left 8 _))

private theorem bytes8_getLsbD (b7 b6 b5 b4 b3 b2 b1 b0 : BitVec 8) {i : Nat} (hi : i < 64) :
    (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0).getLsbD i =
      match i / 8 with
      | 0 => b0.getLsbD (i % 8) | 1 => b1.getLsbD (i % 8) | 2 => b2.getLsbD (i % 8) | 3 => b3.getLsbD (i % 8)
      | 4 => b4.getLsbD (i % 8) | 5 => b5.getLsbD (i % 8) | 6 => b6.getLsbD (i % 8) | _ => b7.getLsbD (i % 8) := by
  have hdm : i = (i / 8) * 8 + i % 8 := by rw [Nat.mul_comm, Nat.div_add_mod]
  conv => lhs; rw [hdm]
  exact bytes8_getLsbD_qr b7 b6 b5 b4 b3 b2 b1 b0 (i / 8) (i % 8)
    (Nat.div_lt_of_lt_mul hi) (Nat.mod_lt i (Nat.zero_lt_succ 7))

private theorem ite_ff_00_getLsbD (b : Bool) {r : Nat} (hr : r < 8) :
    (if b then 0xff#8 else 0x00#8).getLsbD r = b := by
  cases b
  · simp
  · have hff : (0xff#8 : BitVec 8) = BitVec.allOnes 8 := rfl
    simp only [↓reduceIte, hff, BitVec.getLsbD_allOnes, hr, decide_true]

private theorem fin8_cases {P : Nat → Prop} {n : Nat} (hn : n < 8)
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) : P n := by
  match n with
  | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3
  | 4 => exact h4 | 5 => exact h5 | 6 => exact h6 | 7 => exact h7
  | _ + 8 => exact absurd hn (Nat.not_lt.mpr (Nat.le_add_left 8 _))

private theorem ite_80_00_getLsbD (b : Bool) {r : Nat} (hr : r < 8) :
    (if b then 0x80#8 else 0x00#8).getLsbD r = (decide (r = 7) && b) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_zero, Bool.and_false]
  · simp only [↓reduceIte, Bool.and_true]
    exact fin8_cases (P := fun r => (0x80#8).getLsbD r = decide (r = 7)) hr
      rfl rfl rfl rfl rfl rfl rfl rfl

private theorem expandByteMask_getLsbD (m8 : BitVec 8) {i : Nat} (hi : i < 64) :
    (expandByteMask m8).getLsbD i = m8.getLsbD (i / 8) := by
  unfold expandByteMask
  rw [bytes8_getLsbD _ _ _ _ _ _ _ _ hi]
  have hr : i % 8 < 8 := Nat.mod_lt i (Nat.zero_lt_succ 7)
  have hq : i / 8 < 8 := Nat.div_lt_of_lt_mul hi
  exact fin8_cases (P := fun q =>
      (match q with
        | 0 => (if m8.getLsbD 0 = true then 0xff#8 else 0x00#8).getLsbD (i % 8)
        | 1 => (if m8.getLsbD 1 = true then 0xff#8 else 0x00#8).getLsbD (i % 8)
        | 2 => (if m8.getLsbD 2 = true then 0xff#8 else 0x00#8).getLsbD (i % 8)
        | 3 => (if m8.getLsbD 3 = true then 0xff#8 else 0x00#8).getLsbD (i % 8)
        | 4 => (if m8.getLsbD 4 = true then 0xff#8 else 0x00#8).getLsbD (i % 8)
        | 5 => (if m8.getLsbD 5 = true then 0xff#8 else 0x00#8).getLsbD (i % 8)
        | 6 => (if m8.getLsbD 6 = true then 0xff#8 else 0x00#8).getLsbD (i % 8)
        | _ => (if m8.getLsbD 7 = true then 0xff#8 else 0x00#8).getLsbD (i % 8)) = m8.getLsbD q) hq
    (ite_ff_00_getLsbD _ hr) (ite_ff_00_getLsbD _ hr) (ite_ff_00_getLsbD _ hr) (ite_ff_00_getLsbD _ hr)
    (ite_ff_00_getLsbD _ hr) (ite_ff_00_getLsbD _ hr) (ite_ff_00_getLsbD _ hr) (ite_ff_00_getLsbD _ hr)

private theorem expandHighBitMask_getLsbD (m8 : BitVec 8) {i : Nat} (hi : i < 64) :
    (expandHighBitMask m8).getLsbD i = (decide (i % 8 = 7) && m8.getLsbD (i / 8)) := by
  unfold expandHighBitMask
  rw [bytes8_getLsbD _ _ _ _ _ _ _ _ hi]
  have hr : i % 8 < 8 := Nat.mod_lt i (Nat.zero_lt_succ 7)
  have hq : i / 8 < 8 := Nat.div_lt_of_lt_mul hi
  exact fin8_cases (P := fun q =>
      (match q with
        | 0 => (if m8.getLsbD 0 = true then 0x80#8 else 0x00#8).getLsbD (i % 8)
        | 1 => (if m8.getLsbD 1 = true then 0x80#8 else 0x00#8).getLsbD (i % 8)
        | 2 => (if m8.getLsbD 2 = true then 0x80#8 else 0x00#8).getLsbD (i % 8)
        | 3 => (if m8.getLsbD 3 = true then 0x80#8 else 0x00#8).getLsbD (i % 8)
        | 4 => (if m8.getLsbD 4 = true then 0x80#8 else 0x00#8).getLsbD (i % 8)
        | 5 => (if m8.getLsbD 5 = true then 0x80#8 else 0x00#8).getLsbD (i % 8)
        | 6 => (if m8.getLsbD 6 = true then 0x80#8 else 0x00#8).getLsbD (i % 8)
        | _ => (if m8.getLsbD 7 = true then 0x80#8 else 0x00#8).getLsbD (i % 8)) =
        (decide (i % 8 = 7) && m8.getLsbD q)) hq
    (ite_80_00_getLsbD _ hr) (ite_80_00_getLsbD _ hr) (ite_80_00_getLsbD _ hr) (ite_80_00_getLsbD _ hr)
    (ite_80_00_getLsbD _ hr) (ite_80_00_getLsbD _ hr) (ite_80_00_getLsbD _ hr) (ite_80_00_getLsbD _ hr)

private theorem bitmask_mask_getLsbD {i : Nat} (hi : i < 64) :
    BITMASK_MASK.getLsbD i = decide (i % 8 = 7) := by
  have h : BITMASK_MASK = expandHighBitMask 0xff#8 := rfl
  rw [h, expandHighBitMask_getLsbD _ hi]
  have hff : (0xff#8 : BitVec 8) = BitVec.allOnes 8 := rfl
  have hq : i / 8 < 8 := Nat.div_lt_of_lt_mul hi
  rw [hff, BitVec.getLsbD_allOnes]
  simp only [hq, decide_true, Bool.and_true]

theorem packMask8_getLsbD (pred : Nat → Bool) {i : Nat} (hi : i < 8) :
    (packMask8 pred).getLsbD i = pred i := by
  have h := mkByte8_getLsbD_fin
    (pred 7) (pred 6) (pred 5) (pred 4) (pred 3) (pred 2) (pred 1) (pred 0)
  unfold packMask8
  exact fin8_cases (P := fun k =>
      (mkByte8 (pred 7) (pred 6) (pred 5) (pred 4) (pred 3) (pred 2) (pred 1) (pred 0)).getLsbD k = pred k)
    hi h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2

theorem packMask8_eq_zero_iff (pred : Nat → Bool) :
    packMask8 pred = 0#8 ↔ ∀ i : Nat, i < 8 → pred i = false := by
  constructor
  · intro h i hi
    have hb := congrArg (fun x => x.getLsbD i) h
    simpa [packMask8_getLsbD pred hi] using hb
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [packMask8_getLsbD pred hi, h i hi]
    simp

theorem packMask8_ne_zero_iff (pred : Nat → Bool) :
    packMask8 pred ≠ 0#8 ↔ ∃ i : Nat, i < 8 ∧ pred i = true := by
  constructor
  · intro hne
    exact Classical.byContradiction fun hall =>
      hne ((packMask8_eq_zero_iff pred).mpr fun i hi =>
        match hp : pred i with
        | false => rfl
        | true => False.elim (hall ⟨i, hi, hp⟩))
  · rintro ⟨i, hi, hp⟩ h0
    have hf := (packMask8_eq_zero_iff pred).mp h0 i hi
    rw [hp] at hf
    exact Bool.noConfusion hf

@[simp] theorem expandByteMask_and_bitmask (m8 : BitVec 8) :
    expandByteMask m8 &&& BITMASK_MASK = expandHighBitMask m8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, expandByteMask_getLsbD _ hi, bitmask_mask_getLsbD hi,
      expandHighBitMask_getLsbD _ hi, Bool.and_comm]

@[simp] theorem expandByteMask_eq_zero_iff (m8 : BitVec 8) :
    expandByteMask m8 = 0#64 ↔ m8 = 0#8 := by
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have hb := congrArg (fun x => x.getLsbD (j * 8)) h
    rw [expandByteMask_getLsbD _ (by omega)] at hb
    have hdiv : j * 8 / 8 = j := by omega
    simpa [hdiv] using hb
  · rintro rfl; rfl

@[simp] theorem expandHighBitMask_eq_zero_iff (m8 : BitVec 8) :
    expandHighBitMask m8 = 0#64 ↔ m8 = 0#8 := by
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have hb := congrArg (fun x => x.getLsbD (j * 8 + 7)) h
    rw [expandHighBitMask_getLsbD _ (by omega)] at hb
    have hdiv : (j * 8 + 7) / 8 = j := by omega
    have hmod : (j * 8 + 7) % 8 = 7 := by omega
    simpa [hdiv, hmod] using hb
  · rintro rfl; rfl

private theorem pureMapSimdLanes_false8_unroll (v : BitVec 128) (f : BitVec 128 → BitVec 128) :
    pureMapSimdLanes false 8 v f =
      let m : BitVec 128 := 0xff#128
      let laneOut (i : Nat) := ((f ((v >>> (i * 8)) &&& m)) &&& m) <<< (i * 8)
      (((((((laneOut 0 ||| laneOut 1) ||| laneOut 2) ||| laneOut 3) |||
          laneOut 4) ||| laneOut 5) ||| laneOut 6) ||| laneOut 7) := by
  have h8 : pureMapSimdLanes false 8 v f =
      Id.run (forIn (List.range' 0 8 1) 0#128 (fun i acc =>
        let lane := (v >>> (i * 8)) &&& ((1#128 <<< 8) - 1#128)
        let outLane := (f lane) &&& ((1#128 <<< 8) - 1#128)
        Pure.pure (ForInStep.yield (acc ||| (outLane <<< (i * 8)))))) := by
    unfold pureMapSimdLanes
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', bind_pure]
    rfl
  have hm : (1#128 <<< 8) - 1#128 = 0xff#128 := rfl
  rw [h8]
  simp only [hm, List.range'_succ, List.range'_zero, List.forIn_cons, List.forIn_nil,
             Id.run, pure, Pure.pure, bind, Bind.bind, BitVec.zero_or]

private theorem pureZipSimdLanes_false8_unroll (vn vm : BitVec 128)
    (f : BitVec 128 → BitVec 128 → BitVec 128) :
    pureZipSimdLanes false 8 vn vm f =
      let m : BitVec 128 := 0xff#128
      let laneOut (i : Nat) :=
        ((f ((vn >>> (i * 8)) &&& m) ((vm >>> (i * 8)) &&& m)) &&& m) <<< (i * 8)
      (((((((laneOut 0 ||| laneOut 1) ||| laneOut 2) ||| laneOut 3) |||
          laneOut 4) ||| laneOut 5) ||| laneOut 6) ||| laneOut 7) := by
  have h8 : pureZipSimdLanes false 8 vn vm f =
      Id.run (forIn (List.range' 0 8 1) 0#128 (fun i acc =>
        let a := (vn >>> (i * 8)) &&& ((1#128 <<< 8) - 1#128)
        let b := (vm >>> (i * 8)) &&& ((1#128 <<< 8) - 1#128)
        let outLane := (f a b) &&& ((1#128 <<< 8) - 1#128)
        Pure.pure (ForInStep.yield (acc ||| (outLane <<< (i * 8)))))) := by
    unfold pureZipSimdLanes
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', bind_pure]
    rfl
  have hm : (1#128 <<< 8) - 1#128 = 0xff#128 := rfl
  rw [h8]
  simp only [hm, List.range'_succ, List.range'_zero, List.forIn_cons, List.forIn_nil,
             Id.run, pure, Pure.pure, bind, Bind.bind, BitVec.zero_or]

private theorem lane128_of_zeroExtend64 (w : BitVec 64) {i : Nat} (hi : i < 8) :
    ((w.zeroExtend 128) >>> (i * 8)) &&& 0xff#128 = (byteLane64 w i).zeroExtend 128 := by
  have _ := hi
  unfold byteLane64
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
      BitVec.zeroExtend_eq_setWidth, BitVec.zeroExtend_eq_setWidth,
      BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  by_cases hj8 : j < 8
  · have h8_128 : (0xff#128).getLsbD j = true := by
      have heq : (0xff#128 : BitVec 128) = (BitVec.allOnes 8).setWidth 128 := rfl
      rw [heq, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
      simp [hj, hj8]
    have hadd : i * 8 + j < 128 := by omega
    simp only [hj, hj8, hadd, h8_128, decide_true, Bool.true_and, Bool.and_true]
  · have h8_128 : (0xff#128).getLsbD j = false := by
      have heq : (0xff#128 : BitVec 128) = (BitVec.allOnes 8).setWidth 128 := rfl
      rw [heq, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
      simp [hj, hj8]
    simp only [hj, hj8, h8_128, decide_false, Bool.false_and, Bool.and_false]

private theorem getLsbD_byteLane_shift128 (x : BitVec 128) (k : Nat) {i : Nat} (hi : i < 128) :
    (((x &&& 0xff#128) <<< (k * 8)).getLsbD i) =
      (decide (i / 8 = k) && x.getLsbD (i % 8)) := by
  rw [BitVec.getLsbD_shiftLeft]
  by_cases hqk : i / 8 = k
  · have hge : k * 8 ≤ i := by omega
    have hlt : i - k * 8 < 8 := by omega
    have hmod : i - k * 8 = i % 8 := by omega
    have hsub : i - k * 8 < 128 := by omega
    have h8 : (0xff#128).getLsbD (i - k * 8) = true := by
      have heq : (0xff#128 : BitVec 128) = (BitVec.allOnes 8).setWidth 128 := rfl
      rw [heq, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
      simp only [hsub, hlt, decide_true, Bool.and_true]
    rw [BitVec.getLsbD_and, h8, Bool.and_true, hmod]
    simp only [hi, hqk, Nat.not_lt.mpr hge, decide_true, decide_false, Bool.not_false, Bool.true_and]
  · by_cases hlt : i < k * 8
    · simp only [hi, hlt, hqk, decide_true, decide_false, Bool.not_true, Bool.and_false, Bool.false_and]
    · have hge8 : ¬ (i - k * 8 < 8) := by omega
      have h8 : (0xff#128).getLsbD (i - k * 8) = false := by
        have heq : (0xff#128 : BitVec 128) = (BitVec.allOnes 8).setWidth 128 := rfl
        rw [heq, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
        simp only [hge8, decide_false, Bool.and_false]
      rw [BitVec.getLsbD_and, h8, Bool.and_false]
      simp only [hqk, decide_false, Bool.and_false, Bool.false_and]

private theorem getLsbD_or8_byteLanes (l0 l1 l2 l3 l4 l5 l6 l7 : BitVec 128)
    {i : Nat} (hi : i < 128) :
    let s (v : BitVec 128) (k : Nat) := (v &&& 0xff#128) <<< (k * 8)
    (((((((s l0 0 ||| s l1 1) ||| s l2 2) ||| s l3 3) |||
        s l4 4) ||| s l5 5) ||| s l6 6) ||| s l7 7).getLsbD i =
      if i < 64 then
        match i / 8 with
        | 0 => l0.getLsbD (i % 8) | 1 => l1.getLsbD (i % 8)
        | 2 => l2.getLsbD (i % 8) | 3 => l3.getLsbD (i % 8)
        | 4 => l4.getLsbD (i % 8) | 5 => l5.getLsbD (i % 8)
        | 6 => l6.getLsbD (i % 8) | _ => l7.getLsbD (i % 8)
      else false := by
  simp only [BitVec.getLsbD_or, getLsbD_byteLane_shift128 _ _ hi]
  by_cases h64 : i < 64
  · simp only [h64, ↓reduceIte]
    have hq : i / 8 < 8 := Nat.div_lt_of_lt_mul h64
    refine fin8_cases (P := fun q =>
      (((((((decide (q = 0) && l0.getLsbD (i % 8) || decide (q = 1) && l1.getLsbD (i % 8)) ||
            decide (q = 2) && l2.getLsbD (i % 8)) || decide (q = 3) && l3.getLsbD (i % 8)) ||
          decide (q = 4) && l4.getLsbD (i % 8)) || decide (q = 5) && l5.getLsbD (i % 8)) ||
        decide (q = 6) && l6.getLsbD (i % 8)) || decide (q = 7) && l7.getLsbD (i % 8)) =
      match q with
      | 0 => l0.getLsbD (i % 8) | 1 => l1.getLsbD (i % 8)
      | 2 => l2.getLsbD (i % 8) | 3 => l3.getLsbD (i % 8)
      | 4 => l4.getLsbD (i % 8) | 5 => l5.getLsbD (i % 8)
      | 6 => l6.getLsbD (i % 8) | _ => l7.getLsbD (i % 8)) hq ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [Nat.reduceEqDiff, decide_true, decide_false, Bool.true_and, Bool.false_and,
               Bool.or_false, Bool.false_or]
  · have hq8 : 8 ≤ i / 8 := (Nat.le_div_iff_mul_le (Nat.zero_lt_succ 7)).mpr (Nat.not_lt.mp h64)
    have hne : ∀ k < 8, ¬ (i / 8 = k) := fun k hk h => Nat.not_lt.mpr hq8 (h ▸ hk)
    simp only [h64, ↓reduceIte,
      hne 0 (by decide), hne 1 (by decide), hne 2 (by decide), hne 3 (by decide),
      hne 4 (by decide), hne 5 (by decide), hne 6 (by decide), hne 7 (by decide),
      decide_false, Bool.false_and, Bool.or_false]

private theorem ite_ff_00_128_getLsbD (b : Bool) {r : Nat} (hr : r < 8) :
    (if b then 0xff#128 else 0#128).getLsbD r = b := by
  cases b
  · simp
  · have hff : (0xff#128 : BitVec 128) = (BitVec.allOnes 8).setWidth 128 := rfl
    simp only [↓reduceIte]
    rw [hff, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
    simp [hr, show r < 128 by omega]

private theorem or_lanes_eq_expandByteMask (p0 p1 p2 p3 p4 p5 p6 p7 : Bool) :
    let f (b : Bool) (sh : Nat) : BitVec 128 :=
      (((if b then 0xff#128 else 0#128) &&& 0xff#128) <<< sh)
    (((((((f p0 0 ||| f p1 8) ||| f p2 16) ||| f p3 24) |||
        f p4 32) ||| f p5 40) ||| f p6 48) ||| f p7 56) =
      (expandByteMask (mkByte8 p7 p6 p5 p4 p3 p2 p1 p0)).zeroExtend 128 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hmk := mkByte8_getLsbD_fin p7 p6 p5 p4 p3 p2 p1 p0
  rw [getLsbD_or8_byteLanes _ _ _ _ _ _ _ _ hi,
      BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth]
  by_cases h64 : i < 64
  · rw [expandByteMask_getLsbD _ h64]
    simp only [h64, hi, decide_true, Bool.true_and, ↓reduceIte]
    have hr : i % 8 < 8 := Nat.mod_lt i (Nat.zero_lt_succ 7)
    have hq : i / 8 < 8 := Nat.div_lt_of_lt_mul h64
    exact fin8_cases (P := fun q =>
      (match q with
        | 0 => (if p0 = true then 0xff#128 else 0#128).getLsbD (i % 8)
        | 1 => (if p1 = true then 0xff#128 else 0#128).getLsbD (i % 8)
        | 2 => (if p2 = true then 0xff#128 else 0#128).getLsbD (i % 8)
        | 3 => (if p3 = true then 0xff#128 else 0#128).getLsbD (i % 8)
        | 4 => (if p4 = true then 0xff#128 else 0#128).getLsbD (i % 8)
        | 5 => (if p5 = true then 0xff#128 else 0#128).getLsbD (i % 8)
        | 6 => (if p6 = true then 0xff#128 else 0#128).getLsbD (i % 8)
        | _ => (if p7 = true then 0xff#128 else 0#128).getLsbD (i % 8)) =
        (mkByte8 p7 p6 p5 p4 p3 p2 p1 p0).getLsbD q) hq
      ((ite_ff_00_128_getLsbD _ hr).trans hmk.1.symm)
      ((ite_ff_00_128_getLsbD _ hr).trans hmk.2.1.symm)
      ((ite_ff_00_128_getLsbD _ hr).trans hmk.2.2.1.symm)
      ((ite_ff_00_128_getLsbD _ hr).trans hmk.2.2.2.1.symm)
      ((ite_ff_00_128_getLsbD _ hr).trans hmk.2.2.2.2.1.symm)
      ((ite_ff_00_128_getLsbD _ hr).trans hmk.2.2.2.2.2.1.symm)
      ((ite_ff_00_128_getLsbD _ hr).trans hmk.2.2.2.2.2.2.1.symm)
      ((ite_ff_00_128_getLsbD _ hr).trans hmk.2.2.2.2.2.2.2.symm)
  · rw [BitVec.getLsbD_of_ge _ i (Nat.not_lt.mp h64)]
    simp only [h64, ↓reduceIte, Bool.and_false]

private theorem pureMapSimdLanes_false8_eq_expandByteMask (v : BitVec 128)
    (f : BitVec 128 → BitVec 128) (pred : Nat → Bool)
    (hlane : ∀ i, i < 8 → f ((v >>> (i * 8)) &&& 0xff#128) = if pred i then 0xff#128 else 0#128) :
    pureMapSimdLanes false 8 v f = (expandByteMask (packMask8 pred)).zeroExtend 128 := by
  simp only [pureMapSimdLanes_false8_unroll,
    hlane 0 (by decide), hlane 1 (by decide), hlane 2 (by decide), hlane 3 (by decide),
    hlane 4 (by decide), hlane 5 (by decide), hlane 6 (by decide), hlane 7 (by decide)]
  exact or_lanes_eq_expandByteMask _ _ _ _ _ _ _ _

private theorem pureZipSimdLanes_false8_eq_expandByteMask (vn vm : BitVec 128)
    (f : BitVec 128 → BitVec 128 → BitVec 128) (pred : Nat → Bool)
    (hlane : ∀ i, i < 8 →
      f ((vn >>> (i * 8)) &&& 0xff#128) ((vm >>> (i * 8)) &&& 0xff#128) =
        if pred i then 0xff#128 else 0#128) :
    pureZipSimdLanes false 8 vn vm f = (expandByteMask (packMask8 pred)).zeroExtend 128 := by
  simp only [pureZipSimdLanes_false8_unroll,
    hlane 0 (by decide), hlane 1 (by decide), hlane 2 (by decide), hlane 3 (by decide),
    hlane 4 (by decide), hlane 5 (by decide), hlane 6 (by decide), hlane 7 (by decide)]
  exact or_lanes_eq_expandByteMask _ _ _ _ _ _ _ _

private theorem beq_zeroExtend128_iff (x y : BitVec 8) :
    (x.zeroExtend 128 == y.zeroExtend 128) = (x == y) := by
  cases hxy : (x == y) with
  | true => rw [eq_of_beq hxy]; simp
  | false =>
    have hne : x ≠ y := fun he => by simp [he] at hxy
    apply beq_false_of_ne
    intro he128
    apply hne
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have hbit := congrArg (fun v => v.getLsbD j) he128
    rw [BitVec.zeroExtend_eq_setWidth, BitVec.zeroExtend_eq_setWidth,
        BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth] at hbit
    have hj128 : j < 128 := Nat.lt_trans hj (by decide)
    simpa only [hj128, decide_true, Bool.true_and] using hbit

private theorem lane128_bit7_eq (vn : BitVec 128) {i : Nat} (hi : i < 8) :
    (((vn >>> (i * 8)) &&& 0xff#128).getLsbD 7) =
      (byteLane64 (vn.truncate 64) i).getLsbD 7 := by
  unfold byteLane64
  rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
      BitVec.truncate_eq_setWidth, BitVec.truncate_eq_setWidth,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth]
  have hlt64 : i * 8 + 7 < 64 := by omega
  have h7 : (0xff#128).getLsbD 7 = true := rfl
  simp only [hlt64, h7, show (7 : Nat) < 8 by decide, decide_true, Bool.true_and, Bool.and_true]

/-- `CMEQ Vd.8B, Vn.8B, Vm.8B` against `DUP Vm.8B, tag` produces `expandByteMask` of lane equality. -/
theorem cmeq_dup8b_eq_expandByteMask (w : BitVec 64) (tag : BitVec 8) :
    let dupTag := pureMapSimdLanes false 8 0#128 (fun _ => tag.zeroExtend 128)
    pureZipSimdLanes false 8 (w.zeroExtend 128) dupTag
      (fun a b =>
        let cond := if true then a == b else (a &&& b) != 0#128
        if cond then (1#128 <<< 8) - 1#128 else 0#128) =
      (expandByteMask (packMask8 (fun i => byteLane64 w i == tag))).zeroExtend 128 := by
  have hdup_lane : ∀ i : Nat, i < 8 →
      ((pureMapSimdLanes false 8 0#128 (fun _ => tag.zeroExtend 128)) >>> (i * 8)) &&& 0xff#128 =
        tag.zeroExtend 128 := by
    intro i hi
    rw [pureMapSimdLanes_false8_unroll]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
    by_cases hj8 : j < 8
    · have hlt64 : i * 8 + j < 64 := by omega
      have h8 : (0xff#128).getLsbD j = true := by
        have heq : (0xff#128 : BitVec 128) = (BitVec.allOnes 8).setWidth 128 := rfl
        rw [heq, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
        simp only [hj, hj8, decide_true, Bool.and_true]
      rw [getLsbD_or8_byteLanes _ _ _ _ _ _ _ _ (Nat.lt_trans hlt64 (by decide)), h8, Bool.and_true]
      simp only [hlt64, ↓reduceIte]
      have hdiv : (i * 8 + j) / 8 = i := by
        rw [Nat.mul_comm, Nat.mul_add_div (Nat.zero_lt_succ 7), Nat.div_eq_of_lt hj8, Nat.add_zero]
      have hmod : (i * 8 + j) % 8 = j := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj8]
      rw [hdiv, hmod]
      exact fin8_cases (P := fun k =>
        (match k with
          | 0 => (tag.zeroExtend 128).getLsbD j | 1 => (tag.zeroExtend 128).getLsbD j
          | 2 => (tag.zeroExtend 128).getLsbD j | 3 => (tag.zeroExtend 128).getLsbD j
          | 4 => (tag.zeroExtend 128).getLsbD j | 5 => (tag.zeroExtend 128).getLsbD j
          | 6 => (tag.zeroExtend 128).getLsbD j | _ => (tag.zeroExtend 128).getLsbD j) =
          (tag.zeroExtend 128).getLsbD j) hi rfl rfl rfl rfl rfl rfl rfl rfl
    · have h8 : (0xff#128).getLsbD j = false := by
        have heq : (0xff#128 : BitVec 128) = (BitVec.allOnes 8).setWidth 128 := rfl
        rw [heq, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
        simp only [hj8, decide_false, Bool.and_false]
      have htag : (tag.zeroExtend 128).getLsbD j = false := by
        rw [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth,
            BitVec.getLsbD_of_ge tag j (Nat.not_lt.mp hj8)]
        simp only [Bool.and_false]
      rw [h8, htag, Bool.and_false]
  exact pureZipSimdLanes_false8_eq_expandByteMask _ _ _ _ fun i hi => by
    rw [lane128_of_zeroExtend64 w hi, hdup_lane i hi]
    simp only [↓reduceIte, beq_zeroExtend128_iff]
    rfl

/-- `CMEQ Vd.8B, Vn.8B, Vm.8B` against `MOVI Vm.2D, #0xffffffffffffffff` (`TAG_EMPTY = 0xff`). -/
theorem cmeq_allOnes8b_eq_expandByteMask (w : BitVec 64) (allOnes : BitVec 128)
    (hall : allOnes.truncate 64 = 0xffffffffffffffff#64) :
    pureZipSimdLanes false 8 (w.zeroExtend 128) allOnes
      (fun a b =>
        let cond := if true then a == b else (a &&& b) != 0#128
        if cond then (1#128 <<< 8) - 1#128 else 0#128) =
      (expandByteMask (packMask8 (fun i => byteLane64 w i == TAG_EMPTY))).zeroExtend 128 := by
  have hb_lane : ∀ i : Nat, i < 8 → ((allOnes >>> (i * 8)) &&& 0xff#128) = TAG_EMPTY.zeroExtend 128 := by
    intro i hi
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
        BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth]
    by_cases hj8 : j < 8
    · have hlt64 : i * 8 + j < 64 := by omega
      have hbit := congrArg (fun v => v.getLsbD (i * 8 + j)) hall
      rw [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth] at hbit
      simp only [hlt64, decide_true, Bool.true_and] at hbit
      have h1 : (0xffffffffffffffff#64).getLsbD (i * 8 + j) = true := by
        have heq : (0xffffffffffffffff#64 : BitVec 64) = BitVec.allOnes 64 := rfl
        rw [heq, BitVec.getLsbD_allOnes]; simp only [hlt64, decide_true]
      have h2 : (0xff#128).getLsbD j = true := by
        have heq : (0xff#128 : BitVec 128) = (BitVec.allOnes 8).setWidth 128 := rfl
        rw [heq, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
        simp only [hj, hj8, decide_true, Bool.and_true]
      have h3 : TAG_EMPTY.getLsbD j = true := by
        have heq : TAG_EMPTY = BitVec.allOnes 8 := rfl
        rw [heq, BitVec.getLsbD_allOnes]; simp only [hj8, decide_true]
      rw [h1] at hbit
      simp only [hj, hbit, h2, h3, decide_true, Bool.true_and]
    · have h2 : (0xff#128).getLsbD j = false := by
        have heq : (0xff#128 : BitVec 128) = (BitVec.allOnes 8).setWidth 128 := rfl
        rw [heq, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
        simp only [hj8, decide_false, Bool.and_false]
      have h3 : TAG_EMPTY.getLsbD j = false := BitVec.getLsbD_of_ge TAG_EMPTY j (Nat.not_lt.mp hj8)
      simp only [h2, h3, Bool.and_false]
  exact pureZipSimdLanes_false8_eq_expandByteMask _ _ _ _ fun i hi => by
    rw [lane128_of_zeroExtend64 w hi, hb_lane i hi]
    simp only [↓reduceIte, beq_zeroExtend128_iff]
    rfl

/-- `CMLT Vd.8B, Vn.8B, #0` produces `expandByteMask` of lane sign-bits (`isSpecial`). -/
theorem pureCmltZero8b_eq_expandByteMask (vn : BitVec 128) :
    pureCmltZero8b vn =
      (expandByteMask (packMask8 (fun i => (byteLane64 (vn.truncate 64) i).getLsbD 7))).zeroExtend 128 :=
  pureMapSimdLanes_false8_eq_expandByteMask vn _ _ fun i hi => by
    rw [lane128_bit7_eq vn hi]

/-- `CMGE Vd.8B, Vn.8B, #0` produces `expandByteMask` of clear sign-bits (`isFull`). -/
theorem pureCmgeZero8b_eq_expandByteMask (vn : BitVec 128) :
    pureCmgeZero8b vn =
      (expandByteMask (packMask8 (fun i => !(byteLane64 (vn.truncate 64) i).getLsbD 7))).zeroExtend 128 :=
  pureMapSimdLanes_false8_eq_expandByteMask vn _ _ fun i hi => by
    rw [lane128_bit7_eq vn hi]

@[simp] theorem truncate64_zeroExtend128 (v : BitVec 64) :
    (v.zeroExtend 128).truncate 64 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
  simp only [hi, show i < 128 by omega, decide_true, Bool.true_and]

private theorem pureUmaxv8b_eq_range' (vn : BitVec 128) :
    pureUmaxv8b vn =
      Id.run (forIn (List.range' 0 8 1) 0#128 (fun i cur =>
        let lane := (vn >>> (i * 8)) &&& 0xff#128
        if BitVec.ult cur lane then
          Pure.pure (ForInStep.yield lane)
        else
          Pure.pure (ForInStep.yield cur))) := by
  unfold pureUmaxv8b
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', bind_pure]
  rfl

private theorem rbit64_eq_range' (bv : BitVec 64) :
    rbit64 bv =
      Id.run (forIn (List.range' 0 64 1) 0#64 (fun i acc =>
        if bv.getLsbD i then
          Pure.pure (ForInStep.yield (acc ||| (BitVec.ofNat 64 1 <<< (64 - 1 - i))))
        else
          Pure.pure (ForInStep.yield acc))) := by
  unfold rbit64
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', bind_pure]
  rfl

private theorem id_run_forIn_cons_yield {α β : Type} (x : α) (xs : List α) (acc : β)
    (f : α → β → Id (ForInStep β)) (acc' : β) (hf : f x acc = Pure.pure (ForInStep.yield acc')) :
    Id.run (forIn (x :: xs) acc f) = Id.run (forIn xs acc' f) := by
  simp only [List.forIn_cons, hf, Id.run, pure, Pure.pure, bind, Bind.bind]

private theorem lane128_expandByteMask (m8 : BitVec 8) {i : Nat} (hi : i < 8) :
    (((expandByteMask m8).zeroExtend 128) >>> (i * 8)) &&& 0xff#128 =
      if m8.getLsbD i then 0xff#128 else 0#128 := by
  rw [lane128_of_zeroExtend64 _ hi]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, byteLane64_eq_extractLsb',
      BitVec.getLsbD_extractLsb']
  by_cases hj8 : j < 8
  · rw [expandByteMask_getLsbD _ (by omega)]
    have hdiv : (i * 8 + j) / 8 = i := by omega
    rw [hdiv]
    simp only [hj, hj8, decide_true, Bool.true_and, ite_ff_00_128_getLsbD _ hj8]
  · simp only [hj, hj8, decide_false, Bool.false_and]
    cases m8.getLsbD i
    · simp
    · have h0 : (0xff#128).getLsbD j = false := by
        have heq : (0xff#128 : BitVec 128) = (BitVec.allOnes 8).setWidth 128 := rfl
        rw [heq, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]; simp [hj, hj8]
      simp [h0]

private theorem umaxv_loop_expandByteMask (m8 : BitVec 8) (s n : Nat) (hsn : s + n ≤ 8) (a : Bool) :
    Id.run (forIn (List.range' s n 1) (if a then 0xff#128 else 0#128) (fun i cur =>
      let lane := (((expandByteMask m8).zeroExtend 128) >>> (i * 8)) &&& 0xff#128
      if BitVec.ult cur lane then
        Pure.pure (ForInStep.yield lane)
      else
        Pure.pure (ForInStep.yield cur))) =
      if (a || (List.range' s n 1).any (fun i => m8.getLsbD i)) then 0xff#128 else 0#128 := by
  induction n generalizing s a with
  | zero => simp [List.range'_zero, Id.run, pure, Pure.pure]
  | succ n ih =>
    rw [List.range'_succ]
    have hlane : (((expandByteMask m8).zeroExtend 128) >>> (s * 8)) &&& 0xff#128 =
        if m8.getLsbD s then 0xff#128 else 0#128 := lane128_expandByteMask m8 (by omega)
    have hstep : (fun i cur =>
        let lane := (((expandByteMask m8).zeroExtend 128) >>> (i * 8)) &&& 0xff#128
        if BitVec.ult cur lane then
          (Pure.pure (ForInStep.yield lane) : Id (ForInStep (BitVec 128)))
        else
          Pure.pure (ForInStep.yield cur)) s (if a then 0xff#128 else 0#128) =
        Pure.pure (ForInStep.yield (if (a || m8.getLsbD s) then 0xff#128 else 0#128)) := by
      simp only [hlane]
      cases a <;> cases m8.getLsbD s <;> rfl
    rw [id_run_forIn_cons_yield _ _ _ _ _ hstep, ih (s + 1) (by omega) (a || m8.getLsbD s)]
    simp only [List.any_cons, Bool.or_assoc]; rfl

/-- `UMAXV Bd, Vn.8B` on an `expandByteMask` returns `0xff#128` iff `m8 ≠ 0#8`, else `0#128`. -/
@[simp] theorem pureUmaxv8b_expandByteMask (m8 : BitVec 8) :
    pureUmaxv8b ((expandByteMask m8).zeroExtend 128) =
      if m8 == 0#8 then 0#128 else 0xff#128 := by
  rw [pureUmaxv8b_eq_range']
  have h := umaxv_loop_expandByteMask m8 0 8 (by omega) false
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or] at h
  rw [h]
  cases hm : (m8 == 0#8)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hne : m8 ≠ 0#8 := fun he => by simp [he] at hm
    cases hany : (List.range' 0 8 1).any (fun i => m8.getLsbD i)
    · exfalso
      apply hne
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have hmem : i ∈ List.range' 0 8 1 := by simp [List.mem_range']; omega
      have hfalse := List.any_eq_false.mp hany i hmem
      simpa using hfalse
    · rfl
  · rw [eq_of_beq hm]
    have hany : (List.range' 0 8 1).any (fun i => (0#8 : BitVec 8).getLsbD i) = false := by
      decide
    rw [hany]; rfl

/-- `TBNZ W12, #0` after `UMAXV B2, V2.8B; FMOV W12, S2` tests `m8 ≠ 0#8`. -/
theorem umaxv_expandByteMask_bit0_iff (m8 : BitVec 8) :
    (((pureUmaxv8b ((expandByteMask m8).zeroExtend 128)).truncate 32).zeroExtend 64).getLsbD 0 = true ↔
      m8 ≠ 0#8 := by
  rw [pureUmaxv8b_expandByteMask]
  cases hm : (m8 == 0#8)
  · have hne : m8 ≠ 0#8 := fun h => by simp [h] at hm
    simp [hne]
  · rw [eq_of_beq hm]
    simp

/-! ### Bitmask Iteration & Leading/Trailing Zero Identities -/

private theorem bitvec64_one_getLsbD (m : Nat) :
    (BitVec.ofNat 64 1).getLsbD m = decide (m = 0) := by
  cases m with
  | zero => rfl
  | succ d =>
    rw [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 1 < 2 ^ (d + 1) := by
      have : 2 ^ 1 ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    simp [Nat.div_eq_of_lt hpow]

private theorem rbit_range_iff {s n i : Nat} (hsi : 63 - i ≠ s) :
    (s + 1 ≤ 63 - i ∧ 63 - i < s + 1 + n) ↔ (s ≤ 63 - i ∧ 63 - i < s + (n + 1)) := by omega

private theorem rbit_sub_ne_zero {s i : Nat} (hs : s < 64) (hi : i < 64) (hsi : 63 - i ≠ s)
    (hge : ¬ i < 64 - 1 - s) : i - (64 - 1 - s) ≠ 0 := by omega

private theorem rbit64_loop_getLsbD (bv : BitVec 64) (s n : Nat) (acc : BitVec 64)
    (hsn : s + n ≤ 64) {i : Nat} (hi : i < 64) :
    (Id.run (forIn (List.range' s n 1) acc (fun k a =>
      if bv.getLsbD k then
        Pure.pure (ForInStep.yield (a ||| (BitVec.ofNat 64 1 <<< (64 - 1 - k))))
      else
        Pure.pure (ForInStep.yield a)))).getLsbD i =
      (acc.getLsbD i || (decide (s ≤ 63 - i ∧ 63 - i < s + n) && bv.getLsbD (63 - i))) := by
  induction n generalizing s acc with
  | zero =>
    have hno : ¬ (s ≤ 63 - i ∧ 63 - i < s + 0) := fun ⟨h1, h2⟩ => Nat.not_lt.mpr h1 h2
    simp only [List.range'_zero, List.forIn_nil, Id.run, pure, Pure.pure,
               hno, decide_false, Bool.false_and, Bool.or_false]
  | succ n ih =>
    have hsn' : s + 1 + n ≤ 64 := by omega
    rw [List.range'_succ]
    cases hb : bv.getLsbD s with
    | false =>
      rw [id_run_forIn_cons_yield s (List.range' (s + 1) n 1) acc _ acc (by simp only [hb, Bool.false_eq_true, ↓reduceIte]),
          ih (s + 1) acc hsn']
      by_cases hsi : 63 - i = s
      · rw [hsi, hb]
        have hno : ¬ (s + 1 ≤ s ∧ s < s + 1 + n) := fun ⟨h1, _⟩ => Nat.not_le.mpr (Nat.lt_succ_self s) h1
        simp only [hno, decide_false, Bool.and_false]
      · simp only [rbit_range_iff hsi]
    | true =>
      let acc' := acc ||| (BitVec.ofNat 64 1 <<< (64 - 1 - s))
      rw [id_run_forIn_cons_yield s (List.range' (s + 1) n 1) acc _ acc' (by simp only [hb, ↓reduceIte, acc']),
          ih (s + 1) acc' hsn']
      dsimp only [acc']
      rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, bitvec64_one_getLsbD]
      by_cases hsi : 63 - i = s
      · have hge : ¬ i < 64 - 1 - s := by omega
        have hzero : i - (64 - 1 - s) = 0 := by omega
        have hin : s ≤ s ∧ s < s + (n + 1) := ⟨Nat.le_refl s, Nat.lt_add_of_pos_right (Nat.succ_pos n)⟩
        rw [hzero, hsi, hb]
        simp only [hi, hge, hin, and_self, decide_true, decide_false, Bool.not_false,
                   Bool.and_true, Bool.or_true, Bool.true_or]
      · by_cases hlt : i < 64 - 1 - s
        · simp only [hi, hlt, rbit_range_iff hsi, decide_true, Bool.not_true,
                     Bool.and_false, Bool.false_and, Bool.or_false]
        · have hs64 : s < 64 := by omega
          simp only [hi, hlt, rbit_sub_ne_zero hs64 hi hsi hlt, rbit_range_iff hsi,
                     decide_true, decide_false, Bool.and_false, Bool.or_false]

private theorem rbit64_getLsbD (bv : BitVec 64) {i : Nat} (hi : i < 64) :
    (rbit64 bv).getLsbD i = bv.getLsbD (63 - i) := by
  rw [rbit64_eq_range', rbit64_loop_getLsbD bv 0 64 0#64 (by omega) hi]
  simp [show 0 ≤ 63 - i ∧ 63 - i < 0 + 64 by omega]

private theorem clz64_loop_zero (bv : BitVec 64) (k : Nat)
    (h0 : ∀ j, j < k → bv.getLsbD j = false) :
    clz64.loop bv k = 64 := by
  induction k with
  | zero => rfl
  | succ k' ih =>
    unfold clz64.loop
    rw [h0 k' (by omega)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ih (fun j hj => h0 j (by omega))

private theorem clz64_loop_msb (bv : BitVec 64) (k m : Nat) (hm : m < k)
    (ht : bv.getLsbD m = true) (hhi : ∀ j, m < j → j < k → bv.getLsbD j = false) :
    clz64.loop bv k = 63 - m := by
  induction k with
  | zero => omega
  | succ k' ih =>
    unfold clz64.loop
    by_cases hmk : k' = m
    · subst hmk
      simp [ht]
    · rw [hhi k' (by omega) (by omega)]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih (by omega) (fun j hj1 hj2 => hhi j hj1 (by omega))

private theorem clz64_eq_64 (bv : BitVec 64) (h0 : ∀ j, j < 64 → bv.getLsbD j = false) :
    clz64 bv = 64 :=
  clz64_loop_zero bv 64 h0

private theorem clz64_eq_of_msb (bv : BitVec 64) {m : Nat} (hm : m < 64)
    (ht : bv.getLsbD m = true) (hhi : ∀ j, m < j → j < 64 → bv.getLsbD j = false) :
    clz64 bv = 63 - m :=
  clz64_loop_msb bv 64 m hm ht hhi

private theorem forall_lt_succ {P : Nat → Prop} {k : Nat}
    (hprev : ∀ j, j < k → P j) (hk : P k) : ∀ j, j < k + 1 → P j := fun j hj =>
  match Nat.lt_succ_iff_lt_or_eq.mp hj with
  | Or.inl hlt => hprev j hlt
  | Or.inr heq => heq ▸ hk

private theorem lowestSetBit8_spec_priv {m8 : BitVec 8} (hne : m8 ≠ 0#8) :
    lowestSetBit8 m8 < 8 ∧
    m8.getLsbD (lowestSetBit8 m8) = true ∧
    (∀ j : Nat, j < lowestSetBit8 m8 → m8.getLsbD j = false) := by
  unfold lowestSetBit8
  have f0 : ∀ j, j < 0 → m8.getLsbD j = false := fun _ h => absurd h (Nat.not_lt_zero _)
  cases h0 : m8.getLsbD 0
  · simp only [Bool.false_eq_true, ↓reduceIte]; have f1 := forall_lt_succ f0 h0
    cases h1 : m8.getLsbD 1
    · simp only [Bool.false_eq_true, ↓reduceIte]; have f2 := forall_lt_succ f1 h1
      cases h2 : m8.getLsbD 2
      · simp only [Bool.false_eq_true, ↓reduceIte]; have f3 := forall_lt_succ f2 h2
        cases h3 : m8.getLsbD 3
        · simp only [Bool.false_eq_true, ↓reduceIte]; have f4 := forall_lt_succ f3 h3
          cases h4 : m8.getLsbD 4
          · simp only [Bool.false_eq_true, ↓reduceIte]; have f5 := forall_lt_succ f4 h4
            cases h5 : m8.getLsbD 5
            · simp only [Bool.false_eq_true, ↓reduceIte]; have f6 := forall_lt_succ f5 h5
              cases h6 : m8.getLsbD 6
              · simp only [Bool.false_eq_true, ↓reduceIte]; have f7 := forall_lt_succ f6 h6
                cases h7 : m8.getLsbD 7
                · have f8 := forall_lt_succ f7 h7
                  exact absurd (BitVec.eq_of_getLsbD_eq fun i hi => by
                    rw [f8 i hi, BitVec.getLsbD_zero]) hne
                · simp only [↓reduceIte]; exact ⟨by decide, h7, f7⟩
              · simp only [↓reduceIte]; exact ⟨by decide, h6, f6⟩
            · simp only [↓reduceIte]; exact ⟨by decide, h5, f5⟩
          · simp only [↓reduceIte]; exact ⟨by decide, h4, f4⟩
        · simp only [↓reduceIte]; exact ⟨by decide, h3, f3⟩
      · simp only [↓reduceIte]; exact ⟨by decide, h2, f2⟩
    · simp only [↓reduceIte]; exact ⟨by decide, h1, f1⟩
  · simp only [↓reduceIte]; exact ⟨by decide, h0, f0⟩

private theorem clz8_spec_priv {m8 : BitVec 8} (hne : m8 ≠ 0#8) :
    clz8 m8 < 8 ∧
    m8.getLsbD (7 - clz8 m8) = true ∧
    (∀ j : Nat, j < clz8 m8 → m8.getLsbD (7 - j) = false) := by
  unfold clz8
  have f0 : ∀ j, j < 0 → m8.getLsbD (7 - j) = false := fun _ h => absurd h (Nat.not_lt_zero _)
  cases h7 : m8.getLsbD 7
  · simp only [Bool.false_eq_true, ↓reduceIte]; have f1 := forall_lt_succ f0 h7
    cases h6 : m8.getLsbD 6
    · simp only [Bool.false_eq_true, ↓reduceIte]; have f2 := forall_lt_succ f1 h6
      cases h5 : m8.getLsbD 5
      · simp only [Bool.false_eq_true, ↓reduceIte]; have f3 := forall_lt_succ f2 h5
        cases h4 : m8.getLsbD 4
        · simp only [Bool.false_eq_true, ↓reduceIte]; have f4 := forall_lt_succ f3 h4
          cases h3 : m8.getLsbD 3
          · simp only [Bool.false_eq_true, ↓reduceIte]; have f5 := forall_lt_succ f4 h3
            cases h2 : m8.getLsbD 2
            · simp only [Bool.false_eq_true, ↓reduceIte]; have f6 := forall_lt_succ f5 h2
              cases h1 : m8.getLsbD 1
              · simp only [Bool.false_eq_true, ↓reduceIte]; have f7 := forall_lt_succ f6 h1
                cases h0 : m8.getLsbD 0
                · have f8 := forall_lt_succ f7 h0
                  exact absurd (BitVec.eq_of_getLsbD_eq fun i hi => by
                    have hsub : 7 - (7 - i) = i := Nat.sub_sub_self (Nat.le_of_lt_succ hi)
                    have hlt : 7 - i < 8 := Nat.lt_succ_of_le (Nat.sub_le 7 i)
                    have := f8 (7 - i) hlt
                    rw [hsub] at this; rw [this, BitVec.getLsbD_zero]) hne
                · simp only [↓reduceIte]; exact ⟨by decide, h0, f7⟩
              · simp only [↓reduceIte]; exact ⟨by decide, h1, f6⟩
            · simp only [↓reduceIte]; exact ⟨by decide, h2, f5⟩
          · simp only [↓reduceIte]; exact ⟨by decide, h3, f4⟩
        · simp only [↓reduceIte]; exact ⟨by decide, h4, f3⟩
      · simp only [↓reduceIte]; exact ⟨by decide, h5, f2⟩
    · simp only [↓reduceIte]; exact ⟨by decide, h6, f1⟩
  · simp only [↓reduceIte]; exact ⟨by decide, h7, f0⟩

private theorem ofNat64_ushiftRight_3 {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n) >>> 3 = BitVec.ofNat 64 (n / 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self n 8) hn)]

private theorem mod_sub1_add {M x : Nat} (hx1 : 1 ≤ x) (hxM : x < M) :
    (M - 1 + x) % M = x - 1 := by
  have hsplit : M - 1 + x = (x - 1) + M := by omega
  rw [hsplit, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hx1) Nat.zero_lt_one |> fun h => Nat.lt_trans h hxM)]

private theorem clearLowest_getLsbD {w : Nat} (x : BitVec w) {k : Nat} (hk : k < w)
    (ht : x.getLsbD k = true) (hlo : ∀ j, j < k → x.getLsbD j = false)
    {i : Nat} (_hi : i < w) :
    ((x - 1#w) &&& x).getLsbD i = (decide (i ≠ k) && x.getLsbD i) := by
  have hpow_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hpoww : 1 < 2 ^ w :=
    Nat.lt_of_lt_of_le Nat.one_lt_two (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le k) hk)))
  have hmodk : x.toNat % 2 ^ k = 0 := by
    have h0 : x.setWidth k = 0#k := by
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_zero, hlo j hj, Bool.and_false]
    simpa only [BitVec.toNat_setWidth, BitVec.toNat_zero] using congrArg BitVec.toNat h0
  have hbitk : (x.toNat / 2 ^ k) % 2 = 1 := by
    have htb : x.toNat.testBit k = true := by simpa only [BitVec.getLsbD] using ht
    rw [Nat.testBit_eq_decide_div_mod_eq] at htb
    exact of_decide_eq_true htb
  let r := x.toNat / 2 ^ (k + 1)
  have hpow_succ : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
  have hq : x.toNat / 2 ^ k = 2 * r + 1 := by
    have hr_eq : r = (x.toNat / 2 ^ k) / 2 := by
      change x.toNat / 2 ^ (k + 1) = (x.toNat / 2 ^ k) / 2
      rw [hpow_succ, Nat.div_div_eq_div_mul]
    rw [hr_eq, ← hbitk]; exact (Nat.div_add_mod (x.toNat / 2 ^ k) 2).symm
  have hx : x.toNat = r * 2 ^ (k + 1) + 2 ^ k := by
    have hdm := Nat.div_add_mod x.toNat (2 ^ k)
    rw [hmodk, Nat.add_zero, hq] at hdm
    rw [← hdm, hpow_succ, Nat.mul_add, Nat.mul_one, Nat.mul_comm 2 r, ← Nat.mul_assoc,
        Nat.mul_comm (2 ^ k) r, Nat.mul_assoc]
  have hsub_toNat : (x - 1#w).toNat = r * 2 ^ (k + 1) + (2 ^ k - 1) := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpoww]
    have hx1 : 1 ≤ x.toNat := by
      rw [hx]; exact Nat.le_trans hpow_pos (Nat.le_add_left _ _)
    rw [mod_sub1_add hx1 x.isLt, hx, Nat.add_sub_assoc hpow_pos]
  rw [BitVec.getLsbD_and]
  by_cases hik : i < k
  · rw [hlo i hik, Bool.and_false, Bool.and_false]
  · by_cases heq : i = k
    · subst heq
      have htb : (x - 1#w).getLsbD i = false := by
        rw [BitVec.getLsbD, hsub_toNat, Nat.testBit_eq_decide_div_mod_eq]
        have hdiv : (r * 2 ^ (i + 1) + (2 ^ i - 1)) / 2 ^ i = 2 * r := by
          have hmul2 : r * 2 ^ (i + 1) = 2 ^ i * (2 * r) := by
            rw [hpow_succ, Nat.mul_comm (2 ^ i) 2, ← Nat.mul_assoc, Nat.mul_comm r 2,
                Nat.mul_comm (2 * r) (2 ^ i)]
          rw [hmul2, Nat.mul_add_div hpow_pos,
              Nat.div_eq_of_lt (Nat.sub_lt hpow_pos Nat.zero_lt_one), Nat.add_zero]
        rw [hdiv, Nat.mul_mod_right]; rfl
      rw [htb, Bool.false_and]; simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_and]
    · have hgt : k + 1 ≤ i := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne (Nat.not_lt.mp hik) (Ne.symm heq))
      have hsame : (x - 1#w).getLsbD i = x.getLsbD i := by
        rw [BitVec.getLsbD, BitVec.getLsbD, hsub_toNat, hx]
        have hd : i = (k + 1) + (i - (k + 1)) := (Nat.add_sub_of_le hgt).symm
        have hpow_i : 2 ^ i = 2 ^ (k + 1) * 2 ^ (i - (k + 1)) := by rw [← Nat.pow_add, ← hd]
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hpow_i,
            ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
        have hpow_k1_pos : 0 < 2 ^ (k + 1) := Nat.two_pow_pos (k + 1)
        have hlt_k : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self k)
        have hdiv1 : (r * 2 ^ (k + 1) + (2 ^ k - 1)) / 2 ^ (k + 1) = r := by
          rw [Nat.mul_comm r (2 ^ (k + 1)), Nat.mul_add_div hpow_k1_pos,
              Nat.div_eq_of_lt (Nat.lt_trans (Nat.sub_lt hpow_pos Nat.zero_lt_one) hlt_k), Nat.add_zero]
        have hdiv2 : (r * 2 ^ (k + 1) + 2 ^ k) / 2 ^ (k + 1) = r := by
          rw [Nat.mul_comm r (2 ^ (k + 1)), Nat.mul_add_div hpow_k1_pos,
              Nat.div_eq_of_lt hlt_k, Nat.add_zero]
        rw [hdiv1, hdiv2]
      rw [hsame, Bool.and_self]; simp only [heq, ne_eq, not_false_eq_true, decide_true, Bool.true_and]

private theorem sub63_lt64 (j : Nat) : 63 - j < 64 := Nat.lt_succ_of_le (Nat.sub_le 63 j)
private theorem div8_mul8_add {l r : Nat} (hr : r < 8) : (l * 8 + r) / 8 = l := by
  rw [Nat.mul_comm, Nat.mul_add_div (Nat.zero_lt_succ 7), Nat.div_eq_of_lt hr, Nat.add_zero]
private theorem mod8_mul8_add {l r : Nat} (hr : r < 8) : (l * 8 + r) % 8 = r := by
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
private theorem div8_lt_of_lt_mul8_add7 {x l : Nat} (hx : x < l * 8 + 7) (hm : x % 8 = 7) :
    x / 8 < l := by
  have hdm : x = (x / 8) * 8 + 7 := by rw [← hm, Nat.mul_comm, Nat.div_add_mod]
  rw [hdm] at hx
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_add_lt_add_right hx)

private theorem sub63_sub56 {l : Nat} (hl : l < 8) : 63 - (56 - l * 8) = l * 8 + 7 :=
  fin8_cases (P := fun l => 63 - (56 - l * 8) = l * 8 + 7) hl rfl rfl rfl rfl rfl rfl rfl rfl

private theorem sub63_sub63 {l : Nat} (hl : l < 8) : 63 - (63 - l * 8) = l * 8 :=
  fin8_cases (P := fun l => 63 - (63 - l * 8) = l * 8) hl rfl rfl rfl rfl rfl rfl rfl rfl

private theorem div8_sub63_mul8 {c : Nat} (hc : c < 8) : (63 - c * 8) / 8 = 7 - c :=
  fin8_cases (P := fun c => (63 - c * 8) / 8 = 7 - c) hc rfl rfl rfl rfl rfl rfl rfl rfl

private theorem sub7_div8_lt {j c : Nat} (h1 : 63 - c * 8 < j) (h2 : j < 64) : 7 - j / 8 < c := by
  have hle : j ≤ (j / 8) * 8 + 7 := by
    conv => lhs; rw [show j = (j / 8) * 8 + j % 8 by rw [Nat.mul_comm, Nat.div_add_mod]]
    exact Nat.add_le_add_left (Nat.le_of_lt_succ (Nat.mod_lt j (Nat.zero_lt_succ 7))) _
  have h3 : 63 - c * 8 < (j / 8) * 8 + 7 := Nat.lt_of_lt_of_le h1 hle
  have hq : j / 8 < 8 := Nat.div_lt_of_lt_mul h2
  by_cases hc8 : c < 8
  · have h63 : 63 - c * 8 = (7 - c) * 8 + 7 :=
      fin8_cases (P := fun c => 63 - c * 8 = (7 - c) * 8 + 7) hc8 rfl rfl rfl rfl rfl rfl rfl rfl
    rw [h63] at h3
    have hlt : 7 - c < j / 8 := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_add_lt_add_right h3)
    have hsum : 7 < c + j / 8 := by
      have hsub := (Nat.sub_lt_iff_lt_add (Nat.le_of_lt_succ hc8)).mp hlt
      exact Nat.add_comm (j / 8) c ▸ hsub
    exact Nat.sub_lt_left_of_lt_add (Nat.le_of_lt_succ hq) (Nat.add_comm c (j / 8) ▸ hsum)
  · exact Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.sub_le 7 _)) (Nat.not_lt.mp hc8)

private theorem ne_mul8_add7_iff {i l : Nat} (hm : i % 8 = 7) : (i ≠ l * 8 + 7) ↔ (i / 8 ≠ l) := by
  have hdm : i = (i / 8) * 8 + 7 := by rw [← hm, Nat.mul_comm, Nat.div_add_mod]
  constructor
  · intro hne heq; exact hne (heq ▸ hdm)
  · intro hne heq
    rw [hdm] at heq
    exact hne (Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_succ 7) (Nat.add_right_cancel heq))

@[simp] theorem clz64_rbit64_expandHighBitMask_shr3 (m8 : BitVec 8) :
    (BitVec.ofNat 64 (clz64 (rbit64 (expandHighBitMask m8)))) >>> 3 =
      BitVec.ofNat 64 (lowestSetBit8 m8) := by
  by_cases h0 : m8 = 0#8
  · subst h0
    have hclz : clz64 (rbit64 (expandHighBitMask 0#8)) = 64 :=
      clz64_eq_64 _ fun j hj => by
        rw [rbit64_getLsbD _ hj, expandHighBitMask_getLsbD _ (sub63_lt64 j), BitVec.getLsbD_zero, Bool.and_false]
    rw [hclz]; rfl
  · obtain ⟨hlt, hset, hlo⟩ := lowestSetBit8_spec_priv h0
    let l := lowestSetBit8 m8
    have hclz : clz64 (rbit64 (expandHighBitMask m8)) = l * 8 + 7 := by
      have hm : 56 - l * 8 < 64 := Nat.lt_trans (Nat.lt_succ_of_le (Nat.sub_le 56 _)) (by decide)
      have hres := clz64_eq_of_msb (rbit64 (expandHighBitMask m8)) hm
        (by rw [rbit64_getLsbD _ hm, expandHighBitMask_getLsbD _ (sub63_lt64 _), sub63_sub56 hlt,
                mod8_mul8_add (by decide), div8_mul8_add (by decide), hset]; rfl)
        (fun j hj1 hj2 => by
          rw [rbit64_getLsbD _ hj2, expandHighBitMask_getLsbD _ (sub63_lt64 j)]
          by_cases hmod : (63 - j) % 8 = 7
          · have hlt' : 63 - j < l * 8 + 7 := by rw [← sub63_sub56 hlt]; exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hj1 (Nat.le_of_lt_succ hj2)) hj1
            rw [hlo _ (div8_lt_of_lt_mul8_add7 hlt' hmod), Bool.and_false]
          · simp only [hmod, decide_false, Bool.false_and])
      rw [hres, sub63_sub56 hlt]
    rw [hclz, ofNat64_ushiftRight_3 (Nat.lt_trans (show l * 8 + 7 < 64 by omega) (by decide)),
        div8_mul8_add (by decide)]

@[simp] theorem clz64_rbit64_expandByteMask_shr3 (m8 : BitVec 8) :
    (BitVec.ofNat 64 (clz64 (rbit64 (expandByteMask m8)))) >>> 3 =
      BitVec.ofNat 64 (lowestSetBit8 m8) := by
  by_cases h0 : m8 = 0#8
  · subst h0
    have hclz : clz64 (rbit64 (expandByteMask 0#8)) = 64 :=
      clz64_eq_64 _ fun j hj => by
        rw [rbit64_getLsbD _ hj, expandByteMask_getLsbD _ (sub63_lt64 j), BitVec.getLsbD_zero]
    rw [hclz]; rfl
  · obtain ⟨hlt, hset, hlo⟩ := lowestSetBit8_spec_priv h0
    let l := lowestSetBit8 m8
    have hclz : clz64 (rbit64 (expandByteMask m8)) = l * 8 := by
      have hm : 63 - l * 8 < 64 := sub63_lt64 _
      have hres := clz64_eq_of_msb (rbit64 (expandByteMask m8)) hm
        (by rw [rbit64_getLsbD _ hm, expandByteMask_getLsbD _ (sub63_lt64 _), sub63_sub63 hlt,
                Nat.mul_div_cancel l (Nat.zero_lt_succ 7), hset])
        (fun j hj1 hj2 => by
          rw [rbit64_getLsbD _ hj2, expandByteMask_getLsbD _ (sub63_lt64 j)]
          have hlt' : 63 - j < l * 8 := by
            rw [← sub63_sub63 hlt]
            exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hj1 (Nat.le_of_lt_succ hj2)) hj1
          exact hlo _ (Nat.div_lt_of_lt_mul (Nat.mul_comm l 8 ▸ hlt')))
      rw [hres, sub63_sub63 hlt]
    rw [hclz, ofNat64_ushiftRight_3 (Nat.lt_trans (Nat.mul_lt_mul_of_pos_right hlt (Nat.zero_lt_succ 7)) (by decide)),
        Nat.mul_div_cancel l (Nat.zero_lt_succ 7)]

@[simp] theorem clz64_expandByteMask_shr3 (m8 : BitVec 8) :
    (BitVec.ofNat 64 (clz64 (expandByteMask m8))) >>> 3 =
      BitVec.ofNat 64 (clz8 m8) := by
  by_cases h0 : m8 = 0#8
  · subst h0
    have hclz : clz64 (expandByteMask 0#8) = 64 :=
      clz64_eq_64 _ fun j hj => by rw [expandByteMask_getLsbD _ hj, BitVec.getLsbD_zero]
    rw [hclz]; rfl
  · obtain ⟨hlt, hset, hhi⟩ := clz8_spec_priv h0
    let c := clz8 m8
    have hclz : clz64 (expandByteMask m8) = c * 8 := by
      have hm : 63 - c * 8 < 64 := sub63_lt64 _
      have hres := clz64_eq_of_msb (expandByteMask m8) hm
        (by rw [expandByteMask_getLsbD _ hm, div8_sub63_mul8 hlt, hset])
        (fun j hj1 hj2 => by
          rw [expandByteMask_getLsbD _ hj2]
          have hq : 7 - (7 - j / 8) = j / 8 := Nat.sub_sub_self (Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul hj2))
          rw [← hq]
          exact hhi (7 - j / 8) (sub7_div8_lt hj1 hj2))
      rw [hres, sub63_sub63 hlt]
    rw [hclz, ofNat64_ushiftRight_3 (Nat.lt_trans (Nat.mul_lt_mul_of_pos_right hlt (Nat.zero_lt_succ 7)) (by decide)),
        Nat.mul_div_cancel c (Nat.zero_lt_succ 7)]

@[simp] theorem clearLowest_expandHighBitMask (m8 : BitVec 8) :
    (expandHighBitMask m8 - 1#64) &&& expandHighBitMask m8 =
      expandHighBitMask ((m8 - 1#8) &&& m8) := by
  by_cases h0 : m8 = 0#8
  · subst h0; rfl
  · obtain ⟨hlt, hset, hlo⟩ := lowestSetBit8_spec_priv h0
    let l := lowestSetBit8 m8
    have hl64 : l * 8 + 7 < 64 := by omega
    have hlo64 : ∀ j, j < l * 8 + 7 → (expandHighBitMask m8).getLsbD j = false := fun j hj => by
      rw [expandHighBitMask_getLsbD _ (Nat.lt_trans hj hl64)]
      by_cases hmod : j % 8 = 7
      · rw [hlo _ (div8_lt_of_lt_mul8_add7 hj hmod), Bool.and_false]
      · simp only [hmod, decide_false, Bool.false_and]
    have hset64 : (expandHighBitMask m8).getLsbD (l * 8 + 7) = true := by
      rw [expandHighBitMask_getLsbD _ hl64, mod8_mul8_add (by decide), div8_mul8_add (by decide), hset]
      rfl
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [clearLowest_getLsbD _ hl64 hset64 hlo64 hi,
        expandHighBitMask_getLsbD _ hi, expandHighBitMask_getLsbD _ hi,
        clearLowest_getLsbD m8 hlt hset hlo (Nat.div_lt_of_lt_mul hi)]
    by_cases hmod : i % 8 = 7
    · simp only [hmod, ne_mul8_add7_iff hmod, decide_true, Bool.true_and, l]
    · simp only [hmod, decide_false, Bool.false_and, Bool.and_false]

theorem lowestSetBit8_spec {m8 : BitVec 8} (hne : m8 ≠ 0#8) :
    lowestSetBit8 m8 < 8 ∧
    m8.getLsbD (lowestSetBit8 m8) = true ∧
    (∀ j : Nat, j < lowestSetBit8 m8 → m8.getLsbD j = false) :=
  lowestSetBit8_spec_priv hne

@[simp] theorem lowestSetBit8_zero : lowestSetBit8 0#8 = 8 := rfl

theorem lowestSetBit8_le_eight (m8 : BitVec 8) : lowestSetBit8 m8 ≤ 8 := by
  by_cases h : m8 = 0#8
  · subst h; exact Nat.le_refl 8
  · exact Nat.le_of_lt (lowestSetBit8_spec_priv h).1

theorem lowestSetBit8_eq_eight_iff (m8 : BitVec 8) :
    lowestSetBit8 m8 = 8 ↔ m8 = 0#8 := by
  by_cases h : m8 = 0#8
  · subst h; exact ⟨fun _ => rfl, fun _ => rfl⟩
  · exact ⟨fun heq => absurd heq (Nat.ne_of_lt (lowestSetBit8_spec_priv h).1), fun heq => absurd heq h⟩

theorem clearLowest8_spec {m8 : BitVec 8} (hne : m8 ≠ 0#8) :
    ((m8 - 1#8) &&& m8).toNat < m8.toNat ∧
    ∀ i : Nat, i < 8 →
      ((m8 - 1#8) &&& m8).getLsbD i = (decide (i ≠ lowestSetBit8 m8) && m8.getLsbD i) := by
  obtain ⟨hlt, hset, hlo⟩ := lowestSetBit8_spec_priv hne
  refine ⟨?_, fun i hi => clearLowest_getLsbD m8 hlt hset hlo hi⟩
  have hpos : 0 < m8.toNat := Nat.pos_of_ne_zero fun h0 =>
    hne (BitVec.eq_of_toNat_eq h0)
  have hle : ((m8 - 1#8) &&& m8).toNat ≤ (m8 - 1#8).toNat := by
    rw [BitVec.toNat_and]; exact Nat.and_le_left
  have hsub : (m8 - 1#8).toNat = m8.toNat - 1 := by
    rw [BitVec.toNat_sub]; exact mod_sub1_add hpos m8.isLt
  exact Nat.lt_of_le_of_lt (hsub ▸ hle) (Nat.sub_lt hpos Nat.zero_lt_one)

theorem clz8_le_eight (m8 : BitVec 8) : clz8 m8 ≤ 8 := by
  by_cases h : m8 = 0#8
  · subst h; exact Nat.le_refl 8
  · exact Nat.le_of_lt (clz8_spec_priv h).1

@[simp] theorem clz8_zero : clz8 0#8 = 8 := rfl

theorem clz8_eq_eight_iff (m8 : BitVec 8) :
    clz8 m8 = 8 ↔ m8 = 0#8 := by
  by_cases h : m8 = 0#8
  · subst h; exact ⟨fun _ => rfl, fun _ => rfl⟩
  · exact ⟨fun heq => absurd heq (Nat.ne_of_lt (clz8_spec_priv h).1), fun heq => absurd heq h⟩

theorem clz8_spec {m8 : BitVec 8} (hne : m8 ≠ 0#8) :
    clz8 m8 < 8 ∧
    m8.getLsbD (7 - clz8 m8) = true ∧
    (∀ j : Nat, j < clz8 m8 → m8.getLsbD (7 - j) = false) :=
  clz8_spec_priv hne

/-! ## 4. `set_ctrl(idx, b)` Mirror-Write & `rehash_in_place` Conversion Lemmas -/

/-- `((idx - 8) & (buckets - 1))` offset used by `hashbrown_remove` (`group_before`) and `set_ctrl`. -/
def groupBeforeOffset (buckets idx : Nat) : Nat :=
  ((BitVec.ofNat 64 idx - 8#64) &&& BitVec.ofNat 64 (buckets - 1)).toNat

/-- Mirror control byte offset `((idx - 8) & (buckets - 1)) + 8` written by `set_ctrl(idx, b)`. -/
def mirrorWriteOffset (buckets idx : Nat) : Nat :=
  groupBeforeOffset buckets idx + 8

private theorem and_two_pow_sub_one_toNat (x : BitVec 64) {k : Nat} (hk : k ≤ 30) :
    (x &&& BitVec.ofNat 64 (2 ^ k - 1)).toNat = x.toNat % 2 ^ k := by
  have hpow_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hpow_le : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk
  have hmask : BitVec.ofNat 64 (2 ^ k - 1) = (BitVec.allOnes k).setWidth 64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.toNat_allOnes]
  rw [hmask]
  have heq : x &&& (BitVec.allOnes k).setWidth 64 = (x.setWidth k).setWidth 64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes,
        BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
    by_cases hik : i < k
    · simp only [hi, hik, decide_true, Bool.true_and, Bool.and_true]
    · simp only [hi, hik, decide_false, Bool.false_and, Bool.and_false]
  rw [heq, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  have hlt : x.toNat % 2 ^ k < 2 ^ 64 := by
    have := Nat.mod_lt x.toNat hpow_pos
    omega
  exact Nat.mod_eq_of_lt hlt

theorem groupBeforeOffset_lt {k idx : Nat} (hk : k ≤ 30) :
    groupBeforeOffset (2 ^ k) idx < 2 ^ k := by
  unfold groupBeforeOffset
  rw [and_two_pow_sub_one_toNat _ hk]
  exact Nat.mod_lt _ (Nat.two_pow_pos k)

theorem groupBeforeOffset_of_four {idx : Nat} (hidx : idx < 4) :
    groupBeforeOffset 4 idx = idx := by
  match idx, hidx with
  | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl

private theorem mod_sub8_add_of_ge {M idx : Nat} (hM : 8 ≤ M) (h8 : 8 ≤ idx) (hlt : idx < M) :
    (M - 8 + idx) % M = idx - 8 := by
  have hsplit : M - 8 + idx = (idx - 8) + M := by
    rw [← Nat.sub_add_comm hM, Nat.add_sub_assoc h8, Nat.add_comm]
  rw [hsplit, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le idx 8) hlt)]

private theorem mod_add_sub8_of_ge {B idx : Nat} (h8 : 8 ≤ idx) (hlt : idx < B) :
    (idx + B - 8) % B = idx - 8 := by
  have hsplit : idx + B - 8 = (idx - 8) + B := by
    rw [Nat.add_comm idx B, Nat.add_sub_assoc h8, Nat.add_comm]
  rw [hsplit, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le idx 8) hlt)]

private theorem sub8_add_decomp {M B q idx : Nat} (hm : M = B * (q + 1)) (hB : 8 ≤ B) :
    M - 8 + idx = (idx + B - 8) + B * q := by
  rw [hm, Nat.mul_succ, Nat.add_sub_assoc hB, Nat.add_assoc, Nat.add_comm (B - 8) idx,
      ← Nat.add_sub_assoc hB, Nat.add_comm (B * q)]

theorem groupBeforeOffset_of_ge_eight {k idx : Nat} (hk3 : 3 ≤ k) (hk30 : k ≤ 30)
    (hidx : idx < 2 ^ k) :
    groupBeforeOffset (2 ^ k) idx = (idx + 2 ^ k - 8) % 2 ^ k := by
  unfold groupBeforeOffset
  rw [and_two_pow_sub_one_toNat _ hk30, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have hpow_ge : 8 ≤ 2 ^ k := Nat.pow_le_pow_right Nat.zero_lt_two hk3
  have hpow_le : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right Nat.zero_lt_two hk30
  have h30_64 : 2 ^ 30 < 2 ^ 64 := Nat.pow_lt_pow_right Nat.one_lt_two (by decide)
  have hidx_lt64 : idx < 2 ^ 64 := Nat.lt_trans hidx (Nat.lt_of_le_of_lt hpow_le h30_64)
  change ((2 ^ 64 - 8 + idx % 2 ^ 64) % 2 ^ 64) % 2 ^ k = (idx + 2 ^ k - 8) % 2 ^ k
  rw [Nat.mod_eq_of_lt hidx_lt64]
  by_cases h8 : 8 ≤ idx
  · have hM8 : 8 ≤ 2 ^ 64 := Nat.le_trans hpow_ge (Nat.le_trans hpow_le (Nat.le_of_lt h30_64))
    rw [mod_sub8_add_of_ge hM8 h8 hidx_lt64, mod_add_sub8_of_ge h8 hidx,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le idx 8) hidx)]
  · have hlt8 : idx < 8 := Nat.not_le.mp h8
    have hM8 : 8 ≤ 2 ^ 64 := Nat.le_trans hpow_ge (Nat.le_trans hpow_le (Nat.le_of_lt h30_64))
    have hnowrap : 2 ^ 64 - 8 + idx < 2 ^ 64 := by
      have : ∀ M, 8 ≤ M → idx < 8 → M - 8 + idx < M := fun M h1 h2 => by omega
      exact this (2 ^ 64) hM8 hlt8
    rw [Nat.mod_eq_of_lt hnowrap]
    have hm : 2 ^ 64 = 2 ^ k * 2 ^ (64 - k) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_trans hk30 (by decide))]
    cases hq : 2 ^ (64 - k) with
    | zero => exact absurd hq (Nat.ne_of_gt (Nat.two_pow_pos _))
    | succ q =>
      rw [hq] at hm
      rw [sub8_add_decomp hm hpow_ge, Nat.add_mul_mod_self_left]

theorem mirrorWriteOffset_lt {k idx : Nat} (hk : k ≤ 30) :
    mirrorWriteOffset (2 ^ k) idx < 2 ^ k + 8 := by
  unfold mirrorWriteOffset
  have := groupBeforeOffset_lt (idx := idx) hk
  omega

/-- Dual-store `set_ctrl(idx, b)` at `ctrl + idx` and `ctrl + mirrorWriteOffset (2^k) idx`
    maintains `mirrorCtrlBytes (2^k) (primary.set idx b)` for all `2 ≤ k ≤ 30` (`buckets = 4` and
    `buckets ≥ 8`). -/
theorem setCtrl_mirrorCtrlBytes {k idx : Nat} {primary : List (BitVec 8)} (b : BitVec 8)
    (hk2 : 2 ≤ k) (hk30 : k ≤ 30) (hp : primary.length = 2 ^ k) (hidx : idx < 2 ^ k) :
    ((mirrorCtrlBytes (2 ^ k) primary).set idx b).set (mirrorWriteOffset (2 ^ k) idx) b =
      mirrorCtrlBytes (2 ^ k) (primary.set idx b) := by
  by_cases hk_eq : k = 2
  · subst hk_eq
    have hm : mirrorWriteOffset 4 idx = idx + 8 := by
      unfold mirrorWriteOffset; rw [groupBeforeOffset_of_four hidx]
    change ((mirrorCtrlBytes 4 primary).set idx b).set (mirrorWriteOffset 4 idx) b =
      mirrorCtrlBytes 4 (primary.set idx b)
    rw [hm]; unfold mirrorCtrlBytes; simp only [↓reduceIte]
    have hp4 : primary.length = 4 := hp
    have hidx_p : idx < primary.length := hp4.symm ▸ hidx
    have h8 : (primary ++ List.replicate 4 TAG_EMPTY).length = 8 := by
      rw [List.length_append, hp4, List.length_replicate]
    have h8' : (primary.set idx b ++ List.replicate 4 TAG_EMPTY).length = 8 := by
      rw [List.length_append, List.length_set, hp4, List.length_replicate]
    have hidx8 : idx < (primary ++ List.replicate 4 TAG_EMPTY).length := by
      rw [h8]; exact Nat.lt_trans hidx (by decide)
    have hge8 : (primary.set idx b ++ List.replicate 4 TAG_EMPTY).length ≤ idx + 8 := by
      rw [h8']; exact Nat.le_add_left 8 idx
    rw [List.set_append_left idx b hidx8, List.set_append_left idx b hidx_p,
        List.set_append_right (idx + 8) b hge8, h8', Nat.add_sub_cancel]
  · have hk3 : 3 ≤ k := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hk2 (Ne.symm hk_eq))
    have hpow8 : 8 ≤ 2 ^ k := Nat.pow_le_pow_right Nat.zero_lt_two hk3
    have hne4 : 2 ^ k ≠ 4 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) hpow8)
    have hboff := groupBeforeOffset_of_ge_eight hk3 hk30 hidx
    unfold mirrorWriteOffset; rw [hboff]; unfold mirrorCtrlBytes; simp only [hne4, ↓reduceIte]
    have hidx_p : idx < primary.length := hp.symm ▸ hidx
    by_cases hidx8 : idx < 8
    · have hm : (idx + 2 ^ k - 8) % 2 ^ k + 8 = 2 ^ k + idx := by
        have h : ∀ B, 8 ≤ B → idx < 8 → (idx + B - 8) % B + 8 = B + idx := fun B h1 h2 => by
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        exact h (2 ^ k) hpow8 hidx8
      have hgeB : (primary.set idx b).length ≤ 2 ^ k + idx := by
        rw [List.length_set, hp]; exact Nat.le_add_right _ _
      rw [hm, List.set_append_left idx b hidx_p, List.set_append_right (2 ^ k + idx) b hgeB,
          List.length_set, hp, Nat.add_sub_cancel_left, List.take_set]
    · have hm : (idx + 2 ^ k - 8) % 2 ^ k + 8 = idx := by
        rw [mod_add_sub8_of_ge (Nat.not_lt.mp hidx8) hidx,
            Nat.sub_add_cancel (Nat.not_lt.mp hidx8)]
      rw [hm, List.set_set, List.set_append_left idx b hidx_p,
          List.take_set_of_le (Nat.not_lt.mp hidx8)]

/-- Single-byte control conversion performed by `rehash_in_place`
    (`CMLT V1.8B, V1.8B, #0; ORR V1.8B, V1.8B, #0x80`):
    special bytes (`0xff`, `0x80`) become `0xff` (`TAG_EMPTY`); full `h2Tag` bytes (`< 0x80`) become
    `0x80` (`TAG_DELETED`). -/
def rehashCtrlByte (b : BitVec 8) : BitVec 8 :=
  if b.getLsbD 7 then TAG_EMPTY else TAG_DELETED

@[simp] theorem rehashCtrlByte_tagEmpty : rehashCtrlByte TAG_EMPTY = TAG_EMPTY := by decide
@[simp] theorem rehashCtrlByte_tagDeleted : rehashCtrlByte TAG_DELETED = TAG_EMPTY := by decide
@[simp] theorem rehashCtrlByte_h2Tag (k : BitVec 64) : rehashCtrlByte (h2Tag k) = TAG_DELETED := by
  simp [rehashCtrlByte]

@[simp] theorem rehashCtrlByte_ctrlByte (e : BucketEntry) :
    rehashCtrlByte e.ctrlByte = if e.isFull then TAG_DELETED else TAG_EMPTY := by
  cases e <;> simp [rehashCtrlByte, BucketEntry.ctrlByte, BucketEntry.isFull]

private theorem expandByteMask_or_bitmask_extractLsb' (m8 : BitVec 8) {k : Nat} (hk : k < 8) :
    (expandByteMask m8 ||| BITMASK_MASK).extractLsb' (k * 8) 8 =
      if m8.getLsbD k then TAG_EMPTY else TAG_DELETED := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or,
      expandByteMask_getLsbD _ (by omega), bitmask_mask_getLsbD (by omega)]
  have hdiv : (k * 8 + j) / 8 = k := by omega
  have hmod : (k * 8 + j) % 8 = j := by omega
  rw [hdiv, hmod]
  cases m8.getLsbD k
  · simp only [hj, decide_true, Bool.true_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    have h80 : TAG_DELETED = (if true then 0x80#8 else 0x00#8) := rfl
    rw [h80, ite_80_00_getLsbD true hj, Bool.and_true]
  · simp only [hj, decide_true, Bool.true_and, Bool.true_or, ↓reduceIte]
    have hff : TAG_EMPTY = (if true then 0xff#8 else 0x00#8) := rfl
    rw [hff, ite_ff_00_getLsbD true hj]

private theorem rehash_lane_eq (w : BitVec 64) {k : Nat} (hk : k < 8) :
    (expandByteMask (packMask8 (fun i => (byteLane64 w i).getLsbD 7)) ||| BITMASK_MASK).extractLsb' (k * 8) 8 =
      rehashCtrlByte (w.extractLsb' (k * 8) 8) := by
  rw [expandByteMask_or_bitmask_extractLsb' _ hk, packMask8_getLsbD _ hk, byteLane64_eq_extractLsb']
  rfl

/-- 8-byte NEON `CMLT V1.8B, V1.8B, #0; ORR V1.8B, V1.8B, V0.8B` (`V0.8B = 0x8080808080808080`)
    maps `rehashCtrlByte` lane-wise across all 8 bytes of `w`. -/
theorem rehashCtrlWord64_leBytes64 (w : BitVec 64) :
    Arm64.leBytes64 (((pureCmltZero8b (w.zeroExtend 128)).truncate 64) ||| BITMASK_MASK) =
      (Arm64.leBytes64 w).map rehashCtrlByte := by
  rw [pureCmltZero8b_eq_expandByteMask, truncate64_zeroExtend128, truncate64_zeroExtend128]
  unfold Arm64.leBytes64
  rw [List.map_cons, List.map_cons, List.map_cons, List.map_cons,
      List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_nil,
      rehash_lane_eq w (by decide : 0 < 8), rehash_lane_eq w (by decide : 1 < 8),
      rehash_lane_eq w (by decide : 2 < 8), rehash_lane_eq w (by decide : 3 < 8),
      rehash_lane_eq w (by decide : 4 < 8), rehash_lane_eq w (by decide : 5 < 8),
      rehash_lane_eq w (by decide : 6 < 8), rehash_lane_eq w (by decide : 7 < 8)]

/-- Converting `[0..8)` by `rehashCtrlByte` and `memmove`ing `[0..4)` to `[8..12)` when `buckets = 4`
    produces `mirrorCtrlBytes 4 (primary.map rehashCtrlByte)`. -/
theorem mirrorCtrlBytes_four_rehash {primary : List (BitVec 8)} (hp : primary.length = 4) :
    let init := mirrorCtrlBytes 4 primary
    let step1 := (init.take 8).map rehashCtrlByte ++ init.drop 8
    step1.take 8 ++ step1.take 4 = mirrorCtrlBytes 4 (primary.map rehashCtrlByte) := by
  dsimp only [mirrorCtrlBytes]
  simp only [↓reduceIte]
  have h8 : (primary ++ List.replicate 4 TAG_EMPTY).length = 8 := by simp [hp]
  have htake8 : (primary ++ List.replicate 4 TAG_EMPTY ++ primary).take 8 =
      primary ++ List.replicate 4 TAG_EMPTY := by
    have ht := List.take_append_length (l₁ := primary ++ List.replicate 4 TAG_EMPTY) (l₂ := primary)
    rwa [h8] at ht
  have hdrop8 : (primary ++ List.replicate 4 TAG_EMPTY ++ primary).drop 8 = primary := by
    have hd := List.drop_append_length (l₁ := primary ++ List.replicate 4 TAG_EMPTY) (l₂ := primary)
    rwa [h8] at hd
  rw [htake8, hdrop8, List.map_append]
  have hrep : (List.replicate 4 TAG_EMPTY).map rehashCtrlByte = List.replicate 4 TAG_EMPTY := by decide
  rw [hrep]
  have hlen1 : (primary.map rehashCtrlByte ++ List.replicate 4 TAG_EMPTY).length = 8 := by simp [hp]
  have hlen2 : (primary.map rehashCtrlByte).length = 4 := by simp [hp]
  have hs1 : ((primary.map rehashCtrlByte ++ List.replicate 4 TAG_EMPTY) ++ primary).take 8 =
      primary.map rehashCtrlByte ++ List.replicate 4 TAG_EMPTY := by
    have ht := List.take_append_length (l₁ := primary.map rehashCtrlByte ++ List.replicate 4 TAG_EMPTY) (l₂ := primary)
    rwa [hlen1] at ht
  have hs2 : ((primary.map rehashCtrlByte ++ List.replicate 4 TAG_EMPTY) ++ primary).take 4 =
      primary.map rehashCtrlByte := by
    rw [List.append_assoc]
    have ht := List.take_append_length (l₁ := primary.map rehashCtrlByte) (l₂ := List.replicate 4 TAG_EMPTY ++ primary)
    rwa [hlen2] at ht
  rw [hs1, hs2]

/-- Converting `[0..buckets)` by `rehashCtrlByte` and copying `[0..8)` to `[buckets..buckets+8)`
    when `8 ≤ buckets` produces `mirrorCtrlBytes buckets (primary.map rehashCtrlByte)`. -/
theorem mirrorCtrlBytes_ge_eight_rehash {buckets : Nat} {primary : List (BitVec 8)}
    (hb : 8 ≤ buckets) (hp : primary.length = buckets) :
    let mapped := primary.map rehashCtrlByte
    mapped ++ mapped.take 8 = mirrorCtrlBytes buckets mapped := by
  dsimp only [mirrorCtrlBytes]
  have hne : buckets ≠ 4 := by omega
  have _ := hp
  simp [hne]

end CaseStudies.Hashbrown.Pure

end
