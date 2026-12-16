/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Pure

/-!
# Pure Mycroft 64-Bit Zero-Byte Mask Characterization (`VerifiedLibraries.MuslRust.Proofs.Pure.Mycroft`)

- **Layer / Role**: Untrusted pure proof module (`Proofs/Pure`, importing `ProofLib.Pure` only).
- **Purpose**: Proves the exact characterization of the Mycroft 64-bit zero-byte test mask
  `((w - 0x0101010101010101#64) &&& ~~~w) &&& 0x8080808080808080#64` used by musl `strlen`,
  together with `word64OfBytesLE_extract_byte`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.MuslRust.Pure

/-- Mycroft 64-bit zero-byte test mask
    `((w - 0x0101010101010101#64) &&& ~~~w) &&& 0x8080808080808080#64`. -/
@[expose] def mycroftZeroMask (w : BitVec 64) : BitVec 64 :=
  ((w - 0x0101010101010101#64) &&& ~~~w) &&& 0x8080808080808080#64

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
  simp only [Nat.shiftRight_zero]
  omega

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
  have hlt : 8 * j + i < 8 * n := by omega
  have hdec : decide (8 * j + i < 8 * n) = true := decide_eq_true hlt
  have hadd : 8 + (8 * j + i) = 8 * (j + 1) + i := by omega
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, hdec, hadd]

private theorem extractLsb'_and_gen {w : Nat} (a b : BitVec w) (s l : Nat) :
    (a &&& b).extractLsb' s l = a.extractLsb' s l &&& b.extractLsb' s l := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]

private theorem extractLsb'_not_gen {w : Nat} (a : BitVec w) (s l : Nat) (h : s + l ≤ w) :
    (~~~a).extractLsb' s l = ~~~(a.extractLsb' s l) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hlt : decide (s + i < w) = true := decide_eq_true (by omega)
  simp [hi, hlt]

private theorem extractLsb'_zero_gen {w : Nat} (s l : Nat) :
    (0#w).extractLsb' s l = 0#l := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]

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
      255 + 256 * (2 ^ (8 * n) - c.toNat - 1 + hi.toNat) := by
    have : c.toNat + 1 ≤ 2 ^ (8 * n) := hc
    omega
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
      rw [BitVec.toNat_sub]; have := lo.isLt; change (256 - 1 + lo.toNat) % 256 = lo.toNat - 1; omega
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

/-- Exact characterization of the Mycroft 64-bit zero-byte mask used in musl `strlen`:
    the mask is `0#64` if and only if every byte lane `0 ≤ i < 8` of `w` is nonzero. -/
theorem mycroftZeroMask_eq_zero_iff (w : BitVec 64) :
    mycroftZeroMask w = 0#64 ↔ ∀ i < 8, w.extractLsb' (8 * i) 8 ≠ 0#8 := by
  have hrep01 : repByte 8 0x01#8 = 0x0101010101010101#64 := by decide
  have hrep80 : repByte 8 0x80#8 = 0x8080808080808080#64 := by decide
  have hgen := mycroft_gen_zero_iff 8 w
  rw [hrep01, hrep80] at hgen
  exact hgen

/-- Extracting byte lane `k < 8` from `Arm64.word64OfBytesLE bs off` recovers `bs[off + k]`. -/
theorem word64OfBytesLE_extract_byte {bs : List (BitVec 8)} {off k : Nat}
    (hoff : off + 8 ≤ bs.length) (hk : k < 8) :
    (Arm64.word64OfBytesLE bs off).extractLsb' (8 * k) 8 = bs[off + k]'(by omega) := by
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

end VerifiedLibraries.MuslRust.Pure

end
