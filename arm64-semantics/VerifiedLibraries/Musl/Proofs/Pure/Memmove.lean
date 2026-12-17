/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Pure

/-!
# Pure Overlapping Slice-Shift & Alignment Models (`VerifiedLibraries.Musl.Proofs.Pure.Memmove`)

ISA-free pure models and bitvector arithmetic lemmas for `memmove` (`compiler_rt.memmove.memmoveFast`):
- `InBufWindow`: contiguous shifted sub-window state for single-buffer overlapping shifts
  (`inBufWindow_empty`, `inBufWindow_full`, `inBufWindow_length`, `inBufWindow_write`,
  `inBufWindow_read_fwd`, `inBufWindow_read_bwd`)
- `zig_writeSlice_zero_readSlice`: prefix-shift simplification when `dstOff = 0`
- Byte-slice, little-endian word encoding, and 16-byte alignment arithmetic lemmas.

Imports **only** `ProofLib.Pure` (`pure-import-boundary`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Pure

open AtomSep.Pure

public section

theorem bv64_off_add (base : BitVec 64) (m n : Nat) :
    (base + BitVec.ofNat 64 m) + BitVec.ofNat 64 n = base + BitVec.ofNat 64 (m + n) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem bv64_toNat_self (x : BitVec 64) : x = BitVec.ofNat 64 x.toNat := by
  simp

theorem eq_of_length_eq_of_getD_eq {xs ys : List (BitVec 8)}
    (hlen : xs.length = ys.length)
    (hget : ∀ i < xs.length, xs.getD i 0#8 = ys.getD i 0#8) : xs = ys := by
  refine List.ext_getElem hlen fun i hi1 hi2 => ?_
  have h := hget i hi1
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1, Option.getD_some,
       List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some] at h

theorem getD_readSlice {bs : List (BitVec 8)} {off len i : Nat}
    (hbnd : off + len ≤ bs.length) (hi : i < len) :
    (readSlice bs off len).getD i 0#8 = bs.getD (off + i) 0#8 := by
  have hrl : (readSlice bs off len).length = len := readSlice_length hbnd
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  unfold readSlice
  rw [List.getElem_take, List.getElem_drop]

theorem getD_writeSlice {bs patch : List (BitVec 8)} {off i : Nat}
    (hbnd : off + patch.length ≤ bs.length) (_hi : i < bs.length) :
    (writeSlice bs off patch).getD i 0#8 =
      if i < off then bs.getD i 0#8
      else if i < off + patch.length then patch.getD (i - off) 0#8
      else bs.getD i 0#8 := by
  unfold writeSlice
  have htl : (bs.take off).length = off := by simp; omega
  have hpl : (bs.take off ++ patch).length = off + patch.length := by simp [htl]
  rw [List.getD_eq_getElem?_getD]
  by_cases h1 : i < off
  · simp only [h1, ↓reduceIte]
    rw [List.append_assoc, List.getElem?_append_left (by rw [htl]; exact h1),
        List.getElem?_take_of_lt h1, ← List.getD_eq_getElem?_getD]
  · by_cases h2 : i < off + patch.length
    · simp only [h1, h2, ↓reduceIte]
      rw [List.getElem?_append_left (by rw [hpl]; exact h2),
          List.getElem?_append_right (by rw [htl]; omega), htl,
          ← List.getD_eq_getElem?_getD]
    · simp only [h1, h2, ↓reduceIte]
      rw [List.getElem?_append_right (by rw [hpl]; omega), hpl,
          List.getElem?_drop, show off + patch.length + (i - (off + patch.length)) = i by omega,
          ← List.getD_eq_getElem?_getD]

theorem readSlice_zero_eq (bs : List (BitVec 8)) (off : Nat) :
    readSlice bs off 0 = [] := by
  simp [readSlice]

theorem writeSlice_nil_eq (bs : List (BitVec 8)) (off : Nat) :
    writeSlice bs off [] = bs := by
  simp [writeSlice]

theorem readSlice_append_step_eq (bs : List (BitVec 8)) (off n1 n2 : Nat) :
    readSlice bs off n1 ++ readSlice bs (off + n1) n2 = readSlice bs off (n1 + n2) := by
  simp [readSlice, List.take_add, List.drop_drop]

theorem readSlice_one_eq_getD {bs : List (BitVec 8)} {off : Nat}
    (hbnd : off + 1 ≤ bs.length) :
    readSlice bs off 1 = [bs.getD off 0#8] := by
  have hlen : (readSlice bs off 1).length = 1 := readSlice_length hbnd
  refine eq_of_length_eq_of_getD_eq (by simp [hlen]) fun i hi => ?_
  have hi0 : i = 0 := by omega
  subst hi0
  rw [getD_readSlice hbnd (by decide), Nat.add_zero]
  rfl

theorem readSlice_split_at {bs : List (BitVec 8)} {lo mid hi : Nat}
    (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    readSlice bs lo (hi - lo) =
      readSlice bs lo (mid - lo) ++ readSlice bs mid (hi - mid) := by
  have h := (readSlice_append_step_eq bs lo (mid - lo) (hi - mid)).symm
  rwa [show lo + (mid - lo) = mid by omega, show (mid - lo) + (hi - mid) = hi - lo by omega] at h

/-- Bridge for `dstOff = 0`: `writeSlice bufBytes 0 (readSlice bufBytes srcOff n)` replaces the
    `n`-byte prefix directly. -/
theorem zig_writeSlice_zero_readSlice {bufBytes : List (BitVec 8)} {srcOff n : Nat}
    (hsrc : srcOff + n ≤ bufBytes.length) :
    writeSlice bufBytes 0 (readSlice bufBytes srcOff n) =
      readSlice bufBytes srcOff n ++ bufBytes.drop n := by
  unfold writeSlice
  rw [List.take_zero, List.nil_append, Nat.zero_add, readSlice_length hsrc]

/-- Pure single-buffer state where `bufBs[dstOff + lo .. dstOff + hi)` holds
    `bufBs[srcOff + lo .. srcOff + hi)`. -/
@[expose] def InBufWindow (bufBs : List (BitVec 8)) (dstOff srcOff lo hi : Nat) : List (BitVec 8) :=
  writeSlice bufBs (dstOff + lo) (readSlice bufBs (srcOff + lo) (hi - lo))

theorem inBufWindow_empty (bufBs : List (BitVec 8)) (dstOff srcOff k : Nat) :
    InBufWindow bufBs dstOff srcOff k k = bufBs := by
  unfold InBufWindow
  rw [Nat.sub_self, readSlice_zero_eq, writeSlice_nil_eq]

theorem inBufWindow_full (bufBs : List (BitVec 8)) (dstOff srcOff n : Nat) :
    InBufWindow bufBs dstOff srcOff 0 n =
      writeSlice bufBs dstOff (readSlice bufBs srcOff n) := by
  unfold InBufWindow
  simp only [Nat.add_zero, Nat.sub_zero]

theorem inBufWindow_length {bufBs : List (BitVec 8)} {dstOff srcOff lo hi : Nat}
    (hlo : lo ≤ hi) (hdst : dstOff + hi ≤ bufBs.length) (hsrc : srcOff + hi ≤ bufBs.length) :
    (InBufWindow bufBs dstOff srcOff lo hi).length = bufBs.length := by
  unfold InBufWindow
  exact writeSlice_length (by rw [readSlice_length (by omega)]; omega)

theorem inBufWindow_write {bufBs : List (BitVec 8)} {dstOff srcOff lo hi off w : Nat}
    (hlo_hi : lo ≤ hi)
    (hdst_hi : dstOff + hi ≤ bufBs.length) (hsrc_hi : srcOff + hi ≤ bufBs.length)
    (hdst_off : dstOff + off + w ≤ bufBs.length) (hsrc_off : srcOff + off + w ≤ bufBs.length)
    (htouch1 : off ≤ hi) (htouch2 : lo ≤ off + w) :
    writeSlice (InBufWindow bufBs dstOff srcOff lo hi) (dstOff + off)
      (readSlice bufBs (srcOff + off) w) =
    InBufWindow bufBs dstOff srcOff (min lo off) (max hi (off + w)) := by
  have hlen_in := inBufWindow_length hlo_hi hdst_hi hsrc_hi
  have hlen_w : (readSlice bufBs (srcOff + off) w).length = w :=
    readSlice_length (by omega)
  have hlen_old : (readSlice bufBs (srcOff + lo) (hi - lo)).length = hi - lo :=
    readSlice_length (by omega)
  have hlen_new : (readSlice bufBs (srcOff + min lo off)
      (max hi (off + w) - min lo off)).length = max hi (off + w) - min lo off :=
    readSlice_length (by omega)
  have hwb_lhs : (dstOff + off) + (readSlice bufBs (srcOff + off) w).length ≤
      (InBufWindow bufBs dstOff srcOff lo hi).length := by omega
  have hwb_old : (dstOff + lo) + (readSlice bufBs (srcOff + lo) (hi - lo)).length ≤
      bufBs.length := by omega
  have hwb_rhs : (dstOff + min lo off) +
      (readSlice bufBs (srcOff + min lo off) (max hi (off + w) - min lo off)).length ≤
      bufBs.length := by omega
  refine eq_of_length_eq_of_getD_eq ?_ fun i hi1 => ?_
  · rw [writeSlice_length hwb_lhs, hlen_in,
        inBufWindow_length (by omega) (by omega) (by omega)]
  · have hi_lt : i < bufBs.length := by
      rwa [writeSlice_length hwb_lhs, hlen_in] at hi1
    rw [getD_writeSlice hwb_lhs (by omega)]
    unfold InBufWindow
    rw [getD_writeSlice hwb_rhs hi_lt, getD_writeSlice hwb_old hi_lt]
    by_cases c1 : i < dstOff + off
    · simp only [c1, ↓reduceIte]
      by_cases c3 : i < dstOff + min lo off
      · have d1 : i < dstOff + lo := by omega
        simp only [c3, d1, ↓reduceIte]
      · have c4 : i < dstOff + min lo off +
            (readSlice bufBs (srcOff + min lo off) (max hi (off + w) - min lo off)).length := by omega
        have d1 : ¬ (i < dstOff + lo) := by omega
        have d2 : i < dstOff + lo + (readSlice bufBs (srcOff + lo) (hi - lo)).length := by omega
        simp only [c3, c4, d1, d2, ↓reduceIte]
        rw [getD_readSlice (by omega) (by omega), getD_readSlice (by omega) (by omega)]
        congr 1; omega
    · simp only [c1, ↓reduceIte]
      by_cases c2 : i < dstOff + off + (readSlice bufBs (srcOff + off) w).length
      · have c3 : ¬ (i < dstOff + min lo off) := by omega
        have c4 : i < dstOff + min lo off +
            (readSlice bufBs (srcOff + min lo off) (max hi (off + w) - min lo off)).length := by omega
        simp only [c2, c3, c4, ↓reduceIte]
        rw [getD_readSlice (by omega) (by omega), getD_readSlice (by omega) (by omega)]
        congr 1; omega
      · have c3 : ¬ (i < dstOff + min lo off) := by omega
        simp only [c2, c3, ↓reduceIte]
        by_cases c4 : i < dstOff + min lo off +
            (readSlice bufBs (srcOff + min lo off) (max hi (off + w) - min lo off)).length
        · have d1 : ¬ (i < dstOff + lo) := by omega
          have d2 : i < dstOff + lo + (readSlice bufBs (srcOff + lo) (hi - lo)).length := by omega
          simp only [c4, d1, d2, ↓reduceIte]
          rw [getD_readSlice (by omega) (by omega), getD_readSlice (by omega) (by omega)]
          congr 1; omega
        · have d1 : ¬ (i < dstOff + lo) := by omega
          have d2 : ¬ (i < dstOff + lo + (readSlice bufBs (srcOff + lo) (hi - lo)).length) := by omega
          simp only [c4, d1, d2, ↓reduceIte]

theorem inBufWindow_read_fwd {bufBs : List (BitVec 8)} {dstOff srcOff lo hi off w : Nat}
    (hle : dstOff ≤ srcOff) (hlo : lo ≤ hi)
    (hdst : dstOff + hi ≤ bufBs.length) (hsrc : srcOff + hi ≤ bufBs.length)
    (hhi_le : hi ≤ off) :
    readSlice (InBufWindow bufBs dstOff srcOff lo hi) (srcOff + off) w =
      readSlice bufBs (srcOff + off) w := by
  unfold InBufWindow
  have hlen : (readSlice bufBs (srcOff + lo) (hi - lo)).length = hi - lo :=
    readSlice_length (by omega)
  exact readSlice_writeSlice_disjoint (by rw [hlen]; omega) (Or.inr (by rw [hlen]; omega))

theorem inBufWindow_read_bwd {bufBs : List (BitVec 8)} {dstOff srcOff lo hi off w : Nat}
    (hle : srcOff ≤ dstOff) (hlo : lo ≤ hi)
    (hdst : dstOff + hi ≤ bufBs.length) (hsrc : srcOff + hi ≤ bufBs.length)
    (hoff_le : off + w ≤ lo) :
    readSlice (InBufWindow bufBs dstOff srcOff lo hi) (srcOff + off) w =
      readSlice bufBs (srcOff + off) w := by
  unfold InBufWindow
  have hlen : (readSlice bufBs (srcOff + lo) (hi - lo)).length = hi - lo :=
    readSlice_length (by omega)
  exact readSlice_writeSlice_disjoint (by rw [hlen]; omega) (Or.inl (by omega))

theorem and_15_toNat_eq_mod (x : BitVec 64) : (x &&& 15#64).toNat = x.toNat % 16 := by
  have h15 : (15#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 4 - 1) := by decide
  rw [h15, BitVec.toNat_and]
  have h4 : (2 : Nat) ^ 4 = 16 := by decide
  have hmod : (BitVec.ofNat 64 (2 ^ 4 - 1)).toNat = 2 ^ 4 - 1 := by decide
  rw [hmod, Nat.and_two_pow_sub_one_eq_mod, h4]

theorem toNat_and_not15 (y : BitVec 64) :
    (y &&& 0xfffffffffffffff0#64).toNat = (y.toNat / 16) * 16 := by
  have hm : (0xfffffffffffffff0#64 : BitVec 64) = BitVec.allOnes 64 <<< 4 := by decide
  rw [hm, ← ushiftRight_shiftLeft_eq_and_allOnes y 4]
  have hy : y.toNat < 2 ^ 64 := y.isLt
  have h4 : (2 : Nat) ^ 4 = 16 := by decide
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq, h4]
  have hle : (y.toNat / 16) * 16 ≤ y.toNat := Nat.div_mul_le_self y.toNat 16
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hle hy)

theorem bv64_sub_eq_ofNat {n c : Nat} (hc : c ≤ n) :
    BitVec.ofNat 64 n - BitVec.ofNat 64 c = BitVec.ofNat 64 (n - c) := by
  conv => lhs; lhs; rw [show n = (n - c) + c by omega, BitVec.ofNat_add]
  rw [BitVec.add_sub_cancel]

theorem bv64_add_sub_ofNat {base : BitVec 64} {n c : Nat} (hc : c ≤ n) :
    (base + BitVec.ofNat 64 n) - BitVec.ofNat 64 c = base + BitVec.ofNat 64 (n - c) := by
  conv => lhs; lhs; rhs; rw [show n = (n - c) + c by omega, BitVec.ofNat_add]
  rw [← BitVec.add_assoc, BitVec.add_sub_cancel]

theorem bv64_add_sub_left (base : BitVec 64) (off : BitVec 64) :
    (base + off) - base = off := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel]

theorem lsr1_fin64 {n : Nat} (hn : n < 64) :
    (BitVec.ofNat 64 n) >>> 1 = BitVec.ofNat 64 (n / 2) :=
  (show ∀ k : Fin 64, (BitVec.ofNat 64 k.val) >>> 1 = BitVec.ofNat 64 (k.val / 2) by decide)
    ⟨n, hn⟩

theorem lsr1_and4_fin16 {n : Nat} (hn : n < 16) :
    ((BitVec.ofNat 64 n) >>> 1) &&& 4#64 = BitVec.ofNat 64 (((n / 2) / 4) * 4) :=
  (show ∀ k : Fin 16, ((BitVec.ofNat 64 k.val) >>> 1) &&& 4#64 =
      BitVec.ofNat 64 (((k.val / 2) / 4) * 4) by decide) ⟨n, hn⟩

theorem lsr1_and16_fin64 {n : Nat} (hn : n < 64) :
    ((BitVec.ofNat 64 n) >>> 1) &&& 16#64 = BitVec.ofNat 64 (((n / 2) / 16) * 16) :=
  (show ∀ k : Fin 64, ((BitVec.ofNat 64 k.val) >>> 1) &&& 16#64 =
      BitVec.ofNat 64 (((k.val / 2) / 16) * 16) by decide) ⟨n, hn⟩

theorem caseB_bounds {n : Nat} (hlo : 4 ≤ n) (hhi : n ≤ 15) :
    (((n / 2) / 4) * 4) + 4 ≤ n ∧
    (n - 4 - (((n / 2) / 4) * 4)) + 4 ≤ n ∧
    (((n / 2) / 4) * 4) ≤ 4 ∧
    (n - 4 - (((n / 2) / 4) * 4)) ≤ (((n / 2) / 4) * 4) + 4 ∧
    max ((((n / 2) / 4) * 4) + 4) ((n - 4 - (((n / 2) / 4) * 4)) + 4) ≤ n ∧
    n - 4 ≤ max ((((n / 2) / 4) * 4) + 4) ((n - 4 - (((n / 2) / 4) * 4)) + 4) ∧
    max (max ((((n / 2) / 4) * 4) + 4) ((n - 4 - (((n / 2) / 4) * 4)) + 4)) n = n :=
  (show ∀ k : Fin 16, 4 ≤ k.val →
      (((k.val / 2) / 4) * 4) + 4 ≤ k.val ∧
      (k.val - 4 - (((k.val / 2) / 4) * 4)) + 4 ≤ k.val ∧
      (((k.val / 2) / 4) * 4) ≤ 4 ∧
      (k.val - 4 - (((k.val / 2) / 4) * 4)) ≤ (((k.val / 2) / 4) * 4) + 4 ∧
      max ((((k.val / 2) / 4) * 4) + 4) ((k.val - 4 - (((k.val / 2) / 4) * 4)) + 4) ≤ k.val ∧
      k.val - 4 ≤ max ((((k.val / 2) / 4) * 4) + 4) ((k.val - 4 - (((k.val / 2) / 4) * 4)) + 4) ∧
      max (max ((((k.val / 2) / 4) * 4) + 4) ((k.val - 4 - (((k.val / 2) / 4) * 4)) + 4)) k.val = k.val
    by decide) ⟨n, by omega⟩ hlo

theorem caseC_bounds {n : Nat} (hlo : 16 ≤ n) (hhi : n ≤ 63) :
    (((n / 2) / 16) * 16) + 16 ≤ n ∧
    (n - 16 - (((n / 2) / 16) * 16)) + 16 ≤ n ∧
    (((n / 2) / 16) * 16) ≤ 16 ∧
    (n - 16 - (((n / 2) / 16) * 16)) ≤ (((n / 2) / 16) * 16) + 16 ∧
    max ((((n / 2) / 16) * 16) + 16) ((n - 16 - (((n / 2) / 16) * 16)) + 16) ≤ n ∧
    n - 16 ≤ max ((((n / 2) / 16) * 16) + 16) ((n - 16 - (((n / 2) / 16) * 16)) + 16) ∧
    max (max ((((n / 2) / 16) * 16) + 16) ((n - 16 - (((n / 2) / 16) * 16)) + 16)) n = n :=
  (show ∀ k : Fin 64, 16 ≤ k.val →
      (((k.val / 2) / 16) * 16) + 16 ≤ k.val ∧
      (k.val - 16 - (((k.val / 2) / 16) * 16)) + 16 ≤ k.val ∧
      (((k.val / 2) / 16) * 16) ≤ 16 ∧
      (k.val - 16 - (((k.val / 2) / 16) * 16)) ≤ (((k.val / 2) / 16) * 16) + 16 ∧
      max ((((k.val / 2) / 16) * 16) + 16) ((k.val - 16 - (((k.val / 2) / 16) * 16)) + 16) ≤ k.val ∧
      k.val - 16 ≤ max ((((k.val / 2) / 16) * 16) + 16) ((k.val - 16 - (((k.val / 2) / 16) * 16)) + 16) ∧
      max (max ((((k.val / 2) / 16) * 16) + 16) ((k.val - 16 - (((k.val / 2) / 16) * 16)) + 16)) k.val = k.val
    by decide) ⟨n, by omega⟩ hlo

theorem d1_align_down_eq {dst : BitVec 64} {n : Nat}
    (hn_ge : 64 ≤ n) (hdst_lt : dst.toNat + n < 2 ^ 64) :
    (BitVec.ofNat 64 n + dst) &&& 0xfffffffffffffff0#64 =
      dst + BitVec.ofNat 64 (n - (dst.toNat + n) % 16) := by
  let span := n - (dst.toNat + n) % 16
  have hn_lt : n < 2 ^ 64 := by omega
  have hsum_nat : (BitVec.ofNat 64 n + dst).toNat = dst.toNat + n := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn_lt,
        Nat.add_comm, Nat.mod_eq_of_lt hdst_lt]
  apply BitVec.eq_of_toNat_eq
  rw [toNat_and_not15, hsum_nat, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show span < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show dst.toNat + span < 2 ^ 64 by omega)]
  omega

theorem lsr4_ofNat_eq {k : Nat} (hk : k < 2 ^ 64) :
    (BitVec.ofNat 64 k) >>> 4 = BitVec.ofNat 64 (k / 16) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hk, Nat.shiftRight_eq_div_pow, show 2 ^ 4 = 16 from rfl,
      Nat.mod_eq_of_lt (by omega)]

theorem d2_head_eq (src : BitVec 64) :
    16#64 - (src &&& 15#64) = BitVec.ofNat 64 (16 - src.toNat % 16) := by
  have hlt : src.toNat % 16 < 16 := Nat.mod_lt _ (by decide)
  have hm : src &&& 15#64 = BitVec.ofNat 64 (src.toNat % 16) := by
    apply BitVec.eq_of_toNat_eq
    rw [and_15_toNat_eq_mod, BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt (show src.toNat % 16 < 2 ^ 64 by omega)).symm
  rw [hm]
  exact bv64_sub_eq_ofNat (c := src.toNat % 16) (by omega)

end

end VerifiedLibraries.Musl.Pure
