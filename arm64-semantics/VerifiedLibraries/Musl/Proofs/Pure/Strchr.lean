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
# Pure `strchr` & `__strchrnul` Models & SWAR Word-Scan Lemmas (`VerifiedLibraries.Musl.Proofs.Pure.Strchr`)

ISA-free pure specification models and SWAR (Mycroft `HASZERO`) bitvector lemmas for musl 1.2.5
`strchr` and `__strchrnul`:
- `strchrnulIdx` / `strchrnulPtr`: first matching index (or `bs.length` on miss) and pointer
- `strchrPtr`: `ptr + idx` on hit (including `ptr + bs.length` when `c = 0`), `0` on miss
- `alignedTailOk`: minimal aligned-word tail padding condition for 8-byte SWAR reads
- `muslHasZero64`: musl's `((w + (-ONES)) &&& ~~~w) &&& HIGHS` zero-byte detector and exact
  byte-level equivalence for both zero-byte and replicated-target (`w ^^^ (c * ONES)`) scans

Imports **only** `ProofLib.Pure` and `VerifiedLibraries.Musl.Proofs.Pure.MemScan` (`pure-import-boundary`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Pure

open AtomSep.Pure

public section

/-- First byte index of `c` in `bs`, or `bs.length` when `c` does not occur in `bs`. -/
@[expose] def strchrnulIdx (c : BitVec 8) (bs : List (BitVec 8)) : Nat :=
  (memchrIdx c bs).getD bs.length

/-- Pointer returned by `strchrnul(ptr, c)` on NUL-terminated `bs ++ [0#8]`:
    `ptr + idx` at the first occurrence of `c` in `bs`, or `ptr + bs.length` (the NUL byte). -/
@[expose] def strchrnulPtr (ptr : BitVec 64) (c : BitVec 8) (bs : List (BitVec 8)) : BitVec 64 :=
  ptr + BitVec.ofNat 64 (strchrnulIdx c bs)

/-- Pointer returned by `strchr(ptr, c)` on NUL-terminated `bs ++ [0#8]`:
    `ptr + bs.length` when `c = 0#8`, otherwise `memchrPtr ptr c bs`. -/
@[expose] def strchrPtr (ptr : BitVec 64) (c : BitVec 8) (bs : List (BitVec 8)) : BitVec 64 :=
  if c == 0#8 then ptr + BitVec.ofNat 64 bs.length else memchrPtr ptr c bs

/-- Minimal readable tail padding after `bs ++ [0#8]` so musl's 8-byte aligned SWAR word loop
    never reads past `ptr + bs.length + 1 + padLen`. Holds whenever `7 ≤ padLen` or when the
    buffer ends on an 8-byte boundary. -/
@[expose] def alignedTailOk (ptr : BitVec 64) (len padLen : Nat) : Prop :=
  (8 - (ptr.toNat + len) % 8) % 8 ≤ padLen

theorem alignedTailOk_of_ge_seven (ptr : BitVec 64) (len padLen : Nat) (h : 7 ≤ padLen) :
    alignedTailOk ptr len padLen := by
  unfold alignedTailOk; omega

theorem alignedTailOk_of_aligned (ptr : BitVec 64) (len padLen : Nat)
    (h : (ptr.toNat + len) % 8 = 0) :
    alignedTailOk ptr len padLen := by
  unfold alignedTailOk; omega

theorem alignedTailOk_word_le {ptr : BitVec 64} {len padLen k : Nat}
    (hTail : alignedTailOk ptr len padLen)
    (hk : k < len)
    (hAlign : (ptr.toNat + k) % 8 = 0) :
    k + 8 ≤ len + padLen := by
  unfold alignedTailOk at hTail
  omega

theorem strchrPtr_ne_zero (ptr : BitVec 64) {c : BitVec 8} (hc : c ≠ 0#8) (bs : List (BitVec 8)) :
    strchrPtr ptr c bs = memchrPtr ptr c bs := by
  unfold strchrPtr
  have h : (c == 0#8) = false := beq_eq_false_iff_ne.mpr hc
  simp [h]

theorem strchrPtr_zero (ptr : BitVec 64) (bs : List (BitVec 8)) :
    strchrPtr ptr 0#8 bs = ptr + BitVec.ofNat 64 bs.length := by
  simp [strchrPtr]

theorem strchrnulIdx_zero_of_no_nul {bs : List (BitVec 8)} (hno : 0#8 ∉ bs) :
    strchrnulIdx 0#8 bs = bs.length := by
  unfold strchrnulIdx memchrIdx
  have hnone : bs.findIdx? (· == 0#8) = none := by
    rw [List.findIdx?_eq_none_iff]
    intro x hx
    exact beq_eq_false_iff_ne.mpr (fun h => hno (h ▸ hx))
  simp [hnone]

theorem strchrnulPtr_zero_of_no_nul (ptr : BitVec 64) {bs : List (BitVec 8)} (hno : 0#8 ∉ bs) :
    strchrnulPtr ptr 0#8 bs = ptr + BitVec.ofNat 64 bs.length := by
  simp [strchrnulPtr, strchrnulIdx_zero_of_no_nul hno]

theorem strchrnulIdx_le (c : BitVec 8) (bs : List (BitVec 8)) :
    strchrnulIdx c bs ≤ bs.length := by
  unfold strchrnulIdx memchrIdx
  cases h : bs.findIdx? (· == c) with
  | none => exact Nat.le_refl _
  | some idx => exact Nat.le_of_lt ((List.findIdx?_eq_some_iff_getElem).mp h).1

theorem strchrnulIdx_of_hit {c : BitVec 8} {bs : List (BitVec 8)} {idx : Nat}
    (hidx : idx < bs.length)
    (hpre : ∀ j, (hj : j < idx) → bs[j]'(Nat.lt_trans hj hidx) ≠ c)
    (hhit : bs[idx]'hidx = c) :
    strchrnulIdx c bs = idx := by
  unfold strchrnulIdx
  have hm : memchrIdx c bs = some idx := by
    unfold memchrIdx
    have h1 : ∀ j, (hj : j < idx) → ¬((bs[j]'(Nat.lt_trans hj hidx) == c) = true) :=
      fun j hj h => hpre j hj (beq_iff_eq.mp h)
    have h2 : (bs[idx]'hidx == c) = true := beq_iff_eq.mpr hhit
    exact (List.findIdx?_eq_some_iff_getElem).mpr ⟨hidx, h2, h1⟩
  simp [hm]

theorem strchrnulIdx_of_miss {c : BitVec 8} {bs : List (BitVec 8)}
    (hmiss : ∀ j, (hj : j < bs.length) → bs[j]'hj ≠ c) :
    strchrnulIdx c bs = bs.length := by
  unfold strchrnulIdx memchrIdx
  have hnone : bs.findIdx? (· == c) = none := by
    rw [List.findIdx?_eq_none_iff]
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    exact beq_eq_false_iff_ne.mpr (hmiss j hj)
  simp [hnone]

theorem strchrPtr_of_strchrnul {ptr : BitVec 64} {c : BitVec 8} {bs : List (BitVec 8)}
    (hno : 0#8 ∉ bs) :
    let idx := strchrnulIdx c bs
    let full := bs ++ [0#8]
    (hidx : idx < full.length) →
    (if full[idx]'hidx = c then strchrnulPtr ptr c bs else 0#64) = strchrPtr ptr c bs := by
  intro idx full hidx
  have hm_cases : memchrIdx c bs = none ∨ ∃ k, memchrIdx c bs = some k := by
    cases h : memchrIdx c bs with
    | none => left; rfl
    | some k => right; exact ⟨k, rfl⟩
  rcases hm_cases with hm | ⟨k, hm⟩
  · have hidx_eq : idx = bs.length := by simp [idx, strchrnulIdx, hm]
    have hget : full[idx]'hidx = 0#8 := by
      simp [full, hidx_eq]
    rw [hget]
    unfold strchrPtr strchrnulPtr
    simp only [strchrnulIdx, hm, Option.getD_none, memchrPtr]
    by_cases hc : c = 0#8
    · subst hc; simp
    · have hne : (0#8 = c) ↔ False := ⟨fun h => hc h.symm, False.elim⟩
      have hbeq : (c == 0#8) = false := beq_eq_false_iff_ne.mpr hc
      simp [hne, hbeq]
  · have hidx_eq : idx = k := by simp [idx, strchrnulIdx, hm]
    have hk := (List.findIdx?_eq_some_iff_getElem).mp hm
    have hlt : k < bs.length := hk.1
    have heq : bs[k]'hlt = c := beq_iff_eq.mp hk.2.1
    have hget : full[idx]'hidx = c := by
      simpa [full, hidx_eq, List.getElem_append_left hlt] using heq
    rw [hget]
    simp only [↓reduceIte]
    have hcne : c ≠ 0#8 := fun hc => hno (hc ▸ heq ▸ List.getElem_mem hlt)
    have hbeq : (c == 0#8) = false := beq_eq_false_iff_ne.mpr hcne
    unfold strchrPtr strchrnulPtr
    simp [strchrnulIdx, memchrPtr, hm, hbeq]

/-! ## Musl SWAR `HASZERO` Word-Scan Lemmas -/

/-- Musl `ONES` (`0x0101010101010101`). -/
@[expose] def muslOnes64 : BitVec 64 := 0x0101010101010101#64

/-- Musl `-ONES` (`0xfefefefefefefeff = 0 - 0x0101010101010101`). -/
@[expose] def muslNegOnes64 : BitVec 64 := 0xfefefefefefefeff#64

/-- Musl `HIGHS` (`0x8080808080808080`). -/
@[expose] def muslHighs64 : BitVec 64 := 0x8080808080808080#64

/-- Musl SWAR zero-byte detector: `((w + (-ONES)) &&& ~~~w) &&& HIGHS`. -/
@[expose] def muslHasZero64 (w : BitVec 64) : BitVec 64 :=
  ((w + muslNegOnes64) &&& ~~~w) &&& muslHighs64

/-- Extract little-endian byte `i` (`0 ≤ i < 8`) from a 64-bit word. -/
@[expose] def wordByte (w : BitVec 64) (i : Nat) : BitVec 8 :=
  w.extractLsb' (8 * i) 8

end

private def ofHiLo (n : Nat) (hi : BitVec (8 * n)) (lo : BitVec 8) : BitVec (8 * (n + 1)) :=
  BitVec.ofNat (8 * (n + 1)) (hi.toNat * 256 + lo.toNat)

private def repByte : (n : Nat) → BitVec 8 → BitVec (8 * n)
  | 0, _ => 0#0
  | n + 1, b => ofHiLo n (repByte n b) b

private theorem pow_8_succ (n : Nat) : 2 ^ (8 * (n + 1)) = 2 ^ (8 * n) * 256 := by
  have h : 8 * (n + 1) = 8 * n + 8 := rfl
  rw [h, Nat.pow_add]

private theorem toNat_ofHiLo (n : Nat) (hi : BitVec (8 * n)) (lo : BitVec 8) :
    (ofHiLo n hi lo).toNat = hi.toNat * 256 + lo.toNat := by
  unfold ofHiLo
  rw [BitVec.toNat_ofNat, pow_8_succ]
  exact Nat.mod_eq_of_lt (by have := hi.isLt; have := lo.isLt; omega)

private theorem ofHiLo_extract (n : Nat) (v : BitVec (8 * (n + 1))) :
    ofHiLo n (v.extractLsb' 8 (8 * n)) (v.extractLsb' 0 8) = v := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_ofHiLo]
  unfold BitVec.extractLsb'
  simp only [BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    show 2 ^ 8 = 256 from rfl, show 2 ^ 0 = 1 from rfl, Nat.div_one]
  have hv : v.toNat < 2 ^ (8 * n) * 256 := by rw [← pow_8_succ]; exact v.isLt
  have hdiv : (v.toNat / 256) % 2 ^ (8 * n) = v.toNat / 256 := Nat.mod_eq_of_lt (by omega)
  rw [hdiv]; omega

private theorem extract_lo_ofHiLo (n : Nat) (hi : BitVec (8 * n)) (lo : BitVec 8) :
    (ofHiLo n hi lo).extractLsb' 0 8 = lo := by
  apply BitVec.eq_of_toNat_eq
  unfold BitVec.extractLsb'
  rw [BitVec.toNat_ofNat, toNat_ofHiLo]
  have hlo := lo.isLt
  change ((hi.toNat * 256 + lo.toNat) >>> 0) % 256 = lo.toNat
  simp only [Nat.shiftRight_zero]; omega

private theorem extract_hi_ofHiLo (n : Nat) (hi : BitVec (8 * n)) (lo : BitVec 8) :
    (ofHiLo n hi lo).extractLsb' 8 (8 * n) = hi := by
  apply BitVec.eq_of_toNat_eq
  unfold BitVec.extractLsb'
  rw [BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, toNat_ofHiLo]
  have hhi := hi.isLt; have hlo := lo.isLt
  have hdiv : (hi.toNat * 256 + lo.toNat) / 256 = hi.toNat := by omega
  change ((hi.toNat * 256 + lo.toNat) / 256) % 2 ^ (8 * n) = hi.toNat
  rw [hdiv, Nat.mod_eq_of_lt hhi]

private theorem extract_lane_succ (n j : Nat) (hj : j < n) (v : BitVec (8 * (n + 1))) :
    v.extractLsb' (8 * (j + 1)) 8 = (v.extractLsb' 8 (8 * n)).extractLsb' (8 * j) 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hdec : decide (8 * j + i < 8 * n) = true := decide_eq_true (by omega)
  have hadd : 8 + (8 * j + i) = 8 * (j + 1) + i := by omega
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, hdec, hadd]

private theorem extractLsb'_and_gen {w : Nat} (a b : BitVec w) (s l : Nat) :
    (a &&& b).extractLsb' s l = a.extractLsb' s l &&& b.extractLsb' s l := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

private theorem extractLsb'_not_gen {w : Nat} (a : BitVec w) (s l : Nat) (h : s + l ≤ w) :
    (~~~a).extractLsb' s l = ~~~(a.extractLsb' s l) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hlt : decide (s + i < w) = true := decide_eq_true (by omega)
  simp [hi, hlt]

private theorem extractLsb'_zero_gen {w : Nat} (s l : Nat) :
    (0#w).extractLsb' s l = 0#l := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

private theorem extract_lo_sub_zero (n : Nat) (hi c : BitVec (8 * n)) :
    (ofHiLo n hi 0#8 - ofHiLo n c 0x01#8).extractLsb' 0 8 = 0xff#8 := by
  apply BitVec.eq_of_toNat_eq
  unfold BitVec.extractLsb'
  rw [BitVec.toNat_ofNat, BitVec.toNat_sub, toNat_ofHiLo, toNat_ofHiLo, pow_8_succ]
  have hP_pos : 0 < 2 ^ (8 * n) := Nat.two_pow_pos _
  have hc := c.isLt
  change (((2 ^ (8 * n) * 256 - (c.toNat * 256 + 1) + (hi.toNat * 256 + 0)) %
    (2 ^ (8 * n) * 256)) >>> 0) % 256 = 255
  simp only [Nat.shiftRight_zero, Nat.add_zero]
  have hmod : ∀ x, (x % (2 ^ (8 * n) * 256)) % 256 = x % 256 := fun x => by
    rw [Nat.mul_comm, Nat.mod_mul_right_mod]
  rw [hmod]
  have hsub : 2 ^ (8 * n) * 256 - (c.toNat * 256 + 1) + hi.toNat * 256 =
      255 + 256 * (2 ^ (8 * n) - c.toNat - 1 + hi.toNat) := by omega
  rw [hsub, Nat.add_mul_mod_self_left]

private theorem ofHiLo_sub_no_borrow (n : Nat) (hi c : BitVec (8 * n)) (lo : BitVec 8)
    (hlo : lo ≠ 0#8) :
    ofHiLo n hi lo - ofHiLo n c 0x01#8 = ofHiLo n (hi - c) (lo - 0x01#8) := by
  have hsum : ofHiLo n (hi - c) (lo - 0x01#8) + ofHiLo n c 0x01#8 = ofHiLo n hi lo := by
    apply BitVec.eq_of_toNat_eq
    have hlo_pos : 1 ≤ lo.toNat := by
      by_cases hz : lo.toNat = 0
      · exact absurd (BitVec.eq_of_toNat_eq hz) hlo
      · omega
    have hlo_sub : (lo - 0x01#8).toNat = lo.toNat - 1 := by
      rw [BitVec.toNat_sub]; have := lo.isLt
      change (256 - 1 + lo.toNat) % 256 = lo.toNat - 1; omega
    rw [BitVec.toNat_add, toNat_ofHiLo, toNat_ofHiLo, toNat_ofHiLo, hlo_sub, pow_8_succ]
    change ((hi - c).toNat * 256 + (lo.toNat - 1) + (c.toNat * 256 + 1)) % (2 ^ (8 * n) * 256) =
      hi.toNat * 256 + lo.toNat
    have hmod_hi : ((hi - c).toNat + c.toNat) % 2 ^ (8 * n) = hi.toNat := by
      rw [← BitVec.toNat_add, BitVec.sub_add_cancel]
    have hdiv_hi := (Nat.div_add_mod ((hi - c).toNat + c.toNat) (2 ^ (8 * n))).symm
    rw [hmod_hi] at hdiv_hi
    generalize hQ : ((hi - c).toNat + c.toNat) / 2 ^ (8 * n) = Q at hdiv_hi
    generalize hP : 2 ^ (8 * n) = P at hdiv_hi ⊢
    have halg :
        ((hi - c).toNat * 256 + (lo.toNat - 1) + (c.toNat * 256 + 1)) =
        (hi.toNat * 256 + lo.toNat) + (P * 256) * Q := by
      have h1 : (hi - c).toNat * 256 + (lo.toNat - 1) + (c.toNat * 256 + 1) =
          ((hi - c).toNat + c.toNat) * 256 + lo.toNat := by omega
      rw [h1, hdiv_hi, Nat.right_distrib, Nat.mul_right_comm P Q 256]
      omega
    rw [halg, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by subst hP; have := hi.isLt; have := lo.isLt; omega)]
  rw [← hsum, BitVec.add_sub_cancel]

private theorem mycroft_byte_zero_of_ne_zero :
    ∀ lo : BitVec 8, lo ≠ 0#8 → ((lo - 0x01#8) &&& ~~~lo) &&& 0x80#8 = 0#8 := by
  decide

private theorem mycroft_gen_zero_iff :
    (n : Nat) → (v : BitVec (8 * n)) →
    (((v - repByte n 0x01#8) &&& ~~~v) &&& repByte n 0x80#8 = 0#(8 * n) ↔
      ∀ i < n, v.extractLsb' (8 * i) 8 ≠ 0#8)
  | 0, v => by
    constructor
    · intro _ i hi; omega
    · intro _
      apply BitVec.eq_of_toNat_eq
      have := (((v - repByte 0 0x01#8) &&& ~~~v) &&& repByte 0 0x80#8).isLt
      simp at this ⊢
  | n + 1, v => by
    let hi := v.extractLsb' 8 (8 * n)
    let lo := v.extractLsb' 0 8
    have hv : v = ofHiLo n hi lo := (ofHiLo_extract n v).symm
    constructor
    · intro h
      have hlo : lo ≠ 0#8 := by
        intro hlo0
        have hpart := congrArg (fun x => x.extractLsb' 0 8) h
        change (((v - ofHiLo n (repByte n 0x01#8) 0x01#8) &&& ~~~v) &&&
            ofHiLo n (repByte n 0x80#8) 0x80#8).extractLsb' 0 8 = (0#(8 * (n + 1))).extractLsb' 0 8
          at hpart
        rw [extractLsb'_and_gen, extractLsb'_and_gen, extractLsb'_not_gen v 0 8 (by omega),
            extract_lo_ofHiLo, extractLsb'_zero_gen, hv, hlo0,
            extract_lo_sub_zero, extract_lo_ofHiLo] at hpart
        exact absurd hpart (by decide)
      have hsub : v - repByte (n + 1) 0x01#8 = ofHiLo n (hi - repByte n 0x01#8) (lo - 0x01#8) := by
        change v - ofHiLo n (repByte n 0x01#8) 0x01#8 = _
        rw [hv]
        exact ofHiLo_sub_no_borrow n hi (repByte n 0x01#8) lo hlo
      have hhi_mask : ((hi - repByte n 0x01#8) &&& ~~~hi) &&& repByte n 0x80#8 = 0#(8 * n) := by
        have hpart := congrArg (fun x => x.extractLsb' 8 (8 * n)) h
        change (((v - repByte (n + 1) 0x01#8) &&& ~~~v) &&&
            ofHiLo n (repByte n 0x80#8) 0x80#8).extractLsb' 8 (8 * n) =
            (0#(8 * (n + 1))).extractLsb' 8 (8 * n) at hpart
        rw [extractLsb'_and_gen, extractLsb'_and_gen, extractLsb'_not_gen v 8 (8 * n) (by omega),
            hsub, extract_hi_ofHiLo, extract_hi_ofHiLo, extractLsb'_zero_gen] at hpart
        exact hpart
      have hhi := (mycroft_gen_zero_iff n hi).mp hhi_mask
      intro i hi_lt
      cases i with
      | zero => exact hlo
      | succ j =>
        rw [extract_lane_succ n j (by omega) v]
        exact hhi j (by omega)
    · intro hall
      have hlo : lo ≠ 0#8 := hall 0 (by omega)
      have hhi : ∀ j < n, hi.extractLsb' (8 * j) 8 ≠ 0#8 := fun j hj => by
        dsimp only [hi]
        rw [← extract_lane_succ n j hj v]
        exact hall (j + 1) (by omega)
      have hsub : v - repByte (n + 1) 0x01#8 = ofHiLo n (hi - repByte n 0x01#8) (lo - 0x01#8) := by
        change v - ofHiLo n (repByte n 0x01#8) 0x01#8 = _
        rw [hv]
        exact ofHiLo_sub_no_borrow n hi (repByte n 0x01#8) lo hlo
      rw [← ofHiLo_extract n (((v - repByte (n + 1) 0x01#8) &&& ~~~v) &&& repByte (n + 1) 0x80#8)]
      have hpart_hi :
          (((v - repByte (n + 1) 0x01#8) &&& ~~~v) &&& repByte (n + 1) 0x80#8).extractLsb' 8 (8 * n) =
          0#(8 * n) := by
        change (((v - repByte (n + 1) 0x01#8) &&& ~~~v) &&& ofHiLo n (repByte n 0x80#8) 0x80#8).extractLsb'
            8 (8 * n) = 0#(8 * n)
        rw [extractLsb'_and_gen, extractLsb'_and_gen, extractLsb'_not_gen v 8 (8 * n) (by omega),
            hsub, extract_hi_ofHiLo, extract_hi_ofHiLo]
        exact (mycroft_gen_zero_iff n hi).mpr hhi
      have hpart_lo :
          (((v - repByte (n + 1) 0x01#8) &&& ~~~v) &&& repByte (n + 1) 0x80#8).extractLsb' 0 8 =
          0#8 := by
        change (((v - repByte (n + 1) 0x01#8) &&& ~~~v) &&& ofHiLo n (repByte n 0x80#8) 0x80#8).extractLsb'
            0 8 = 0#8
        rw [extractLsb'_and_gen, extractLsb'_and_gen, extractLsb'_not_gen v 0 8 (by omega),
            hsub, extract_lo_ofHiLo, extract_lo_ofHiLo]
        exact mycroft_byte_zero_of_ne_zero lo hlo
      rw [hpart_hi, hpart_lo]
      apply BitVec.eq_of_toNat_eq
      rw [toNat_ofHiLo]; simp

public section

/-- `w + muslNegOnes64 = w - muslOnes64`. -/
theorem add_muslNegOnes64_eq_sub (w : BitVec 64) :
    w + muslNegOnes64 = w - muslOnes64 := by
  have h : muslNegOnes64 = -muslOnes64 := by decide
  rw [h, BitVec.sub_eq_add_neg]

/-- Exact characterization of musl's 64-bit `HASZERO` mask: it is `0#64` iff all 8 byte lanes
    of `w` are nonzero. -/
theorem muslHasZero64_eq_zero_iff (w : BitVec 64) :
    muslHasZero64 w = 0#64 ↔ ∀ i < 8, wordByte w i ≠ 0#8 := by
  unfold muslHasZero64 wordByte
  rw [add_muslNegOnes64_eq_sub]
  have hrep01 : repByte 8 0x01#8 = muslOnes64 := by decide
  have hrep80 : repByte 8 0x80#8 = muslHighs64 := by decide
  have hgen := mycroft_gen_zero_iff 8 w
  rw [hrep01, hrep80] at hgen
  exact hgen

/-- Replicating a byte `c` across all 8 lanes via `c.zeroExtend 64 * 0x0101010101010101#64`
    yields `c` in every byte lane `i < 8`. -/
theorem wordByte_mul_muslOnes64 (c : BitVec 8) (i : Nat) (hi : i < 8) :
    wordByte (c.zeroExtend 64 * muslOnes64) i = c := by
  have hall : ∀ (x : BitVec 8) (k : Fin 8),
      wordByte (x.zeroExtend 64 * muslOnes64) k.val = x := by decide
  exact hall c ⟨i, hi⟩

/-- Combined musl `strchrnul` SWAR check: `(HASZERO(w) ||| HASZERO(w ^^^ k)) = 0#64` iff
    no byte lane of `w` is `0#8` or `c` (where `k = c.zeroExtend 64 * muslOnes64`). -/
theorem muslStrchrnulMask_eq_zero_iff (w : BitVec 64) (c : BitVec 8) :
    (muslHasZero64 w ||| muslHasZero64 (w ^^^ (c.zeroExtend 64 * muslOnes64))) = 0#64 ↔
      ∀ i < 8, wordByte w i ≠ 0#8 ∧ wordByte w i ≠ c := by
  have hor : ∀ a b : BitVec 64, (a ||| b) = 0#64 ↔ a = 0#64 ∧ b = 0#64 := by
    intro a b
    constructor
    · intro h
      constructor
      · apply BitVec.eq_of_getLsbD_eq; intro i hi
        have h0 := congrArg (fun v : BitVec 64 => v.getLsbD i) h
        simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at h0
        simpa using h0.1
      · apply BitVec.eq_of_getLsbD_eq; intro i hi
        have h0 := congrArg (fun v : BitVec 64 => v.getLsbD i) h
        simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at h0
        simpa using h0.2
    · rintro ⟨rfl, rfl⟩; rfl
  rw [hor, muslHasZero64_eq_zero_iff, muslHasZero64_eq_zero_iff]
  constructor
  · rintro ⟨hz, hc⟩ i hi
    refine ⟨hz i hi, fun heq => hc i hi ?_⟩
    have hxor : wordByte (w ^^^ (c.zeroExtend 64 * muslOnes64)) i =
        wordByte w i ^^^ wordByte (c.zeroExtend 64 * muslOnes64) i := by
      apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [wordByte, hj]
    rw [hxor, wordByte_mul_muslOnes64 c i hi, heq, BitVec.xor_self]
  · intro hall
    refine ⟨fun i hi => (hall i hi).1, fun i hi h0 => (hall i hi).2 ?_⟩
    have hxor : wordByte (w ^^^ (c.zeroExtend 64 * muslOnes64)) i =
        wordByte w i ^^^ c := by
      have hx : wordByte (w ^^^ (c.zeroExtend 64 * muslOnes64)) i =
          wordByte w i ^^^ wordByte (c.zeroExtend 64 * muslOnes64) i := by
        apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [wordByte, hj]
      rw [hx, wordByte_mul_muslOnes64 c i hi]
    rw [hxor] at h0
    have h1 := congrArg (fun x : BitVec 8 => x ^^^ c) h0
    simpa [BitVec.xor_assoc, BitVec.xor_self] using h1

/-- Extracting byte lane `k < 8` from `Arm64.word64OfBytesLE bs off` recovers `bs[off + k]`. -/
theorem wordByte_word64OfBytesLE {bs : List (BitVec 8)} {off k : Nat}
    (hoff : off + 8 ≤ bs.length) (hk : k < 8) :
    wordByte (Arm64.word64OfBytesLE bs off) k = bs[off + k]'(by omega) := by
  unfold wordByte
  have hle := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := off) hoff
  have hget : (Arm64.leBytes64 (Arm64.word64OfBytesLE bs off))[k]'(by simp [hk]) =
      bs[off + k]'(by omega) := by
    have h1 : (Arm64.leBytes64 (Arm64.word64OfBytesLE bs off))[k]'(by simp [hk]) =
        ((bs.drop off).take 8)[k]'(by simp; omega) := by
      simp [hle]
    simpa using h1
  have hk8 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hk8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simpa [Arm64.leBytes64, Arm64.Obj.bytesLE] using hget

end

end VerifiedLibraries.Musl.Pure
