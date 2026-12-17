/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Proofs.F128.F128Pure

public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
import ProofLib.Pure.Bytes

/-!
# IEEE-754 `binary64` → `binary128` Conversion (`__extenddftf2`)

Placement-generic AtomSep machine-code proof for `__extenddftf2` (`extenddftf2Atom`, `54` insns)
against an exact pure IEEE-754 bit-level model (`f64ToF128`), covering normal values,
subnormals (normalized into `binary128` normal form), signed zeros, infinities, and NaN payloads.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure

/-! ## 1. Pure IEEE-754 `binary64` → `binary128` Model -/

public section

/-- Exact conversion from IEEE-754 `binary64` (`double`) to IEEE-754 `binary128` (`long double`).
    Preserves sign bit, maps normals with bias shift `16383 - 1023 = 15360`, normalizes `binary64`
    subnormals into `binary128` normals, preserves `±0.0`, and maps `±∞` / NaN payloads
    (shifting the 52-bit payload into the top 52 bits of the 112-bit `binary128` significand). -/
@[expose] def f64ToF128 (d : BitVec 64) : BitVec 128 :=
  let sign128 : BitVec 128 := if d.msb then (1#128 <<< 127) else 0#128
  let exp := (d.extractLsb' 52 11).toNat
  let mant := (d.extractLsb' 0 52).toNat
  if exp == 0 then
    if mant == 0 then sign128
    else
      let k := Nat.log2 mant
      sign128 ||| BitVec.ofNat 128 ((15309 + k) * 2 ^ 112 + (mant - 2 ^ k) * 2 ^ (112 - k))
  else if exp == 2047 then
    sign128 ||| BitVec.ofNat 128 (0x7fff * 2 ^ 112 + mant * 2 ^ 60)
  else
    sign128 ||| BitVec.ofNat 128 ((exp + 15360) * 2 ^ 112 + mant * 2 ^ 60)

/-- `AbiSpec` for `__extenddftf2(double d) -> long double`. -/
@[expose] def extenddftf2Spec : AbiSpec where
  stackNeed := 16
  pre _ := emp
  post rb0 rb1 :=
    ⌜rb1.simd.v0 = f64ToF128 (rb0.simd.v0.extractLsb' 0 64)⌝

end

/-! ## 2. Bitvector Arithmetic Helpers -/

private theorem sign_mask_val (d : BitVec 64) :
    (d &&& 0x8000000000000000#64).toNat = if d.msb then 2 ^ 63 else 0 := by
  have hmsb : d.msb = d.getLsbD 63 := by simp [BitVec.msb_eq_getLsbD_last]
  rw [hmsb]
  have hall : ∀ i : Fin 64, (0x8000000000000000#64 : BitVec 64).getLsbD i.val = decide (i.val = 63) := by decide
  by_cases h : d.getLsbD 63 = true
  · simp only [h, ↓reduceIte]
    have heq : d &&& 0x8000000000000000#64 = 0x8000000000000000#64 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases hi63 : i = 63
      · subst hi63; simp only [BitVec.getLsbD_and, h, Bool.true_and]
      · simp only [BitVec.getLsbD_and, hall ⟨i, hi⟩, decide_eq_false hi63, Bool.and_false]
    rw [heq]; decide
  · simp only [h]
    have hf : d.getLsbD 63 = false := Bool.eq_false_iff.mpr h
    have heq : d &&& 0x8000000000000000#64 = 0#64 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases hi63 : i = 63
      · subst hi63; simp only [BitVec.getLsbD_and, hf, Bool.false_and, BitVec.getLsbD_zero]
      · simp only [BitVec.getLsbD_and, hall ⟨i, hi⟩, decide_eq_false hi63, Bool.and_false, BitVec.getLsbD_zero]
    rw [heq]; decide

private theorem toNat_extract52 (d : BitVec 64) :
    (d.extractLsb' 0 52).toNat = d.toNat % 2 ^ 52 := by
  simp [BitVec.extractLsb']

private theorem toNat_extract11 (d : BitVec 64) :
    (d.extractLsb' 52 11).toNat = (d.toNat / 2 ^ 52) % 2 ^ 11 := by
  simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]

private theorem abs64_decomp (d : BitVec 64) :
    (d &&& 0x7fffffffffffffff#64).toNat =
      (d.extractLsb' 52 11).toNat * 2 ^ 52 + (d.extractLsb' 0 52).toNat := by
  rw [toNat_and_mask63, toNat_extract11, toNat_extract52]
  have hlt : d.toNat < 2 ^ 64 := d.isLt
  omega

private theorem pack128_eq_f64ToF128_parts (d lo hi : BitVec 64)
    (hlo : hi.toNat < 2 ^ 63) :
    ((hi ||| (d &&& 0x8000000000000000#64)) ++ lo) =
      (if d.msb then (1#128 <<< 127) else 0#128) ||| BitVec.ofNat 128 (hi.toNat * 2 ^ 64 + lo.toNat) := by
  have hall64 : ∀ i : Fin 64, (0x8000000000000000#64 : BitVec 64).getLsbD i.val = decide (i.val = 63) := by decide
  have hall128 : ∀ i : Fin 128, ((1#128 <<< 127 : BitVec 128)).getLsbD i.val = decide (i.val = 127) := by decide
  have hdisj64 : hi &&& (d &&& 0x8000000000000000#64) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi_lt
    by_cases h63 : i = 63
    · subst h63
      have hb : hi.getLsbD 63 = false := by
        simp [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlo]
      simp only [BitVec.getLsbD_and, hb, Bool.false_and, BitVec.getLsbD_zero]
    · simp only [BitVec.getLsbD_and, hall64 ⟨i, hi_lt⟩, decide_eq_false h63, Bool.and_false, BitVec.getLsbD_zero]
  have hsum : hi.toNat * 2 ^ 64 + lo.toNat < 2 ^ 127 := by
    have := lo.isLt; omega
  have hdisj128 : (if d.msb then (1#128 <<< 127) else 0#128) &&&
      BitVec.ofNat 128 (hi.toNat * 2 ^ 64 + lo.toNat) = 0#128 := by
    cases d.msb
    · simp
    · simp only [↓reduceIte]
      apply BitVec.eq_of_getLsbD_eq; intro i hi_lt
      by_cases h127 : i = 127
      · subst h127
        have hb : (BitVec.ofNat 128 (hi.toNat * 2 ^ 64 + lo.toNat)).getLsbD 127 = false := by
          simp [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show hi.toNat * 2 ^ 64 + lo.toNat < 2 ^ 128 by omega),
            Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hsum]
        simp only [BitVec.getLsbD_and, hb, Bool.and_false, BitVec.getLsbD_zero]
      · simp only [BitVec.getLsbD_and, hall128 ⟨i, hi_lt⟩, decide_eq_false h127, Bool.false_and, BitVec.getLsbD_zero]
  apply BitVec.eq_of_toNat_eq
  rw [toNat_append64, toNat_or_eq_add_of_and_zero _ _ hdisj64, sign_mask_val,
    toNat_or_eq_add_of_and_zero _ _ hdisj128, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show hi.toNat * 2 ^ 64 + lo.toNat < 2 ^ 128 by omega)]
  cases d.msb <;> simp <;> omega

private theorem non_normal_branch_iff (d : BitVec 64) :
    let abs := d &&& 0x7fffffffffffffff#64
    let exp := (d.extractLsb' 52 11).toNat
    (decide (1023#64 ≤ (abs + 18442240474082181120#64) >>> 53) = true) ↔
      (exp = 0 ∨ exp = 2047) := by
  intro abs exp
  simp only [decide_eq_true_eq, BitVec.le_def]
  have habs := abs64_decomp d
  have hm : (d.extractLsb' 0 52).toNat < 2 ^ 52 := (d.extractLsb' 0 52).isLt
  have he : exp < 2 ^ 11 := (d.extractLsb' 52 11).isLt
  have h1 : (abs + 18442240474082181120#64).toNat =
      if exp = 0 then (2 ^ 64 - 2 ^ 52) + (d.extractLsb' 0 52).toNat
      else (exp - 1) * 2 ^ 52 + (d.extractLsb' 0 52).toNat := by
    rw [BitVec.toNat_add]
    have hc : (18442240474082181120#64 : BitVec 64).toNat = 2 ^ 64 - 2 ^ 52 := by decide
    rw [hc, habs]
    split <;> omega
  have h3ff : (1023#64 : BitVec 64).toNat = 1023 := by decide
  rw [h3ff, BitVec.toNat_ushiftRight, h1]
  split <;> omega

private theorem exp0_branch_iff (d : BitVec 64) :
    let abs := d &&& 0x7fffffffffffffff#64
    let exp := (d.extractLsb' 52 11).toNat
    (decide (abs >>> 52 ≤ 2046#64) = true) ↔ (exp ≤ 2046) := by
  intro abs exp
  simp only [decide_eq_true_eq, BitVec.le_def]
  have habs := abs64_decomp d
  have hm : (d.extractLsb' 0 52).toNat < 2 ^ 52 := (d.extractLsb' 0 52).isLt
  have hshr : (abs >>> 52).toNat = exp := by
    rw [BitVec.toNat_ushiftRight, habs]; omega
  have h7fe : (2046#64 : BitVec 64).toNat = 2046 := by decide
  rw [hshr, h7fe]

private theorem abs_shiftLeft_60_toNat (d : BitVec 64) :
    ((d &&& 0x7fffffffffffffff#64) <<< 60).toNat = ((d.extractLsb' 0 52).toNat % 16) * 2 ^ 60 := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, abs64_decomp d]
  have hmLt : (d.extractLsb' 0 52).toNat < 2 ^ 52 := (d.extractLsb' 0 52).isLt
  have h264 : 2 ^ 64 = 16 * 2 ^ 60 := by decide
  rw [h264, Nat.mul_mod_mul_right]
  have : ((d.extractLsb' 52 11).toNat * 2 ^ 52 + (d.extractLsb' 0 52).toNat) % 16 =
      (d.extractLsb' 0 52).toNat % 16 := by omega
  rw [this]

private theorem normal_math (d : BitVec 64)
    (hExpPos : 0 < (d.extractLsb' 52 11).toNat) (hExpLt : (d.extractLsb' 52 11).toNat < 2047) :
    let abs := d &&& 0x7fffffffffffffff#64
    ((0x3c00000000000000#64 + (abs >>> 4)) ||| (d &&& 0x8000000000000000#64)) ++ (abs <<< 60) =
      f64ToF128 d := by
  intro abs
  have habs := abs64_decomp d
  have hmLt : (d.extractLsb' 0 52).toNat < 2 ^ 52 := (d.extractLsb' 0 52).isLt
  have hlo := abs_shiftLeft_60_toNat d
  have hhi : (0x3c00000000000000#64 + (abs >>> 4)).toNat =
      ((d.extractLsb' 52 11).toNat + 15360) * 2 ^ 48 + (d.extractLsb' 0 52).toNat / 16 := by
    rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, habs]
    have hc : (0x3c00000000000000#64 : BitVec 64).toNat = 15360 * 2 ^ 48 := by decide
    rw [hc]
    have hlt : 15360 * 2 ^ 48 + ((d.extractLsb' 52 11).toNat * 2 ^ 52 + (d.extractLsb' 0 52).toNat) / 16 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hlt]; omega
  have hhiLt : (0x3c00000000000000#64 + (abs >>> 4)).toNat < 2 ^ 63 := by omega
  have hpack := pack128_eq_f64ToF128_parts d (abs <<< 60) (0x3c00000000000000#64 + (abs >>> 4)) hhiLt
  have hcomb : (0x3c00000000000000#64 + (abs >>> 4)).toNat * 2 ^ 64 + (abs <<< 60).toNat =
      ((d.extractLsb' 52 11).toNat + 15360) * 2 ^ 112 + (d.extractLsb' 0 52).toNat * 2 ^ 60 := by
    rw [hhi]; dsimp only [abs]; rw [hlo]; omega
  rw [hpack, hcomb]
  simp only [f64ToF128, show ((d.extractLsb' 52 11).toNat == 0) = false by exact beq_false_of_ne (by omega),
    show ((d.extractLsb' 52 11).toNat == 2047) = false by exact beq_false_of_ne (by omega),
    Bool.false_eq_true, ↓reduceIte]

private theorem infnan_or_toNat (x : BitVec 64) (hx : x.toNat < 2 ^ 59) :
    (x ||| 0x7fff000000000000#64).toNat = 0x7fff * 2 ^ 48 + x.toNat % 2 ^ 48 := by
  have hall : ∀ i : Fin 64, (0x7fff000000000000#64 : BitVec 64).getLsbD i.val =
      decide (48 ≤ i.val ∧ i.val < 63) := by decide
  have hlo : (x &&& 0xffffffffffff#64).toNat = x.toNat % 2 ^ 48 := toNat_and_mask48 x
  have hdisj : (x &&& 0xffffffffffff#64) &&& 0x7fff000000000000#64 = 0#64 := by
    have hm : (0xffffffffffff#64 &&& 0x7fff000000000000#64 : BitVec 64) = 0#64 := by decide
    rw [BitVec.and_assoc, hm, BitVec.and_zero]
  have heq : x ||| 0x7fff000000000000#64 = (x &&& 0xffffffffffff#64) ||| 0x7fff000000000000#64 := by
    have hm48 : ∀ i : Fin 64, (0xffffffffffff#64 : BitVec 64).getLsbD i.val = decide (i.val < 48) := by decide
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases h48 : i < 48
    · simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, hm48 ⟨i, hi⟩, h48, decide_true, Bool.and_true]
    · by_cases h63 : i < 63
      · simp only [BitVec.getLsbD_or, hall ⟨i, hi⟩, show 48 ≤ i by omega, h63, and_self, decide_true, Bool.or_true]
      · have hi63 : i = 63 := by omega
        subst hi63
        have hlt63 : x.toNat < 2 ^ 63 := by omega
        have hb0 : x.getLsbD 63 = false := by
          simp [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt63]
        simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, hb0, Bool.false_and]
  rw [heq, toNat_or_eq_add_of_and_zero _ _ hdisj, hlo]
  have hc : (0x7fff000000000000#64 : BitVec 64).toNat = 0x7fff * 2 ^ 48 := by decide
  rw [hc]; omega

private theorem infnan_math (d : BitVec 64)
    (hExp2047 : (d.extractLsb' 52 11).toNat = 2047) :
    let abs := d &&& 0x7fffffffffffffff#64
    (((abs >>> 4) ||| 0x7fff000000000000#64) ||| (d &&& 0x8000000000000000#64)) ++ (abs <<< 60) =
      f64ToF128 d := by
  intro abs
  have habs := abs64_decomp d
  have hmLt : (d.extractLsb' 0 52).toNat < 2 ^ 52 := (d.extractLsb' 0 52).isLt
  have hlo := abs_shiftLeft_60_toNat d
  have hshVal : (abs >>> 4).toNat = 2047 * 2 ^ 48 + (d.extractLsb' 0 52).toNat / 16 := by
    rw [BitVec.toNat_ushiftRight, habs, hExp2047]; omega
  have hhi : ((abs >>> 4) ||| 0x7fff000000000000#64).toNat = 0x7fff * 2 ^ 48 + (d.extractLsb' 0 52).toNat / 16 := by
    rw [infnan_or_toNat (abs >>> 4) (by omega), hshVal]; omega
  have hhiLt : ((abs >>> 4) ||| 0x7fff000000000000#64).toNat < 2 ^ 63 := by omega
  have hpack := pack128_eq_f64ToF128_parts d (abs <<< 60) ((abs >>> 4) ||| 0x7fff000000000000#64) hhiLt
  have hcomb : ((abs >>> 4) ||| 0x7fff000000000000#64).toNat * 2 ^ 64 + (abs <<< 60).toNat =
      0x7fff * 2 ^ 112 + (d.extractLsb' 0 52).toNat * 2 ^ 60 := by rw [hhi, hlo]; omega
  rw [hpack, hcomb]
  simp only [f64ToF128, hExp2047]
  rfl

private theorem subnormal_math (d : BitVec 64)
    (hexp : (d.extractLsb' 52 11).toNat = 0) (hmantNe : (d.extractLsb' 0 52).toNat ≠ 0) :
    let abs := d &&& 0x7fffffffffffffff#64
    let lz64 : BitVec 64 := BitVec.ofNat 64 (Arm64.countLeadingZeros abs)
    let s32 : BitVec 32 := BitVec.truncate 32 lz64 + BitVec.truncate 32 49#64
    let s64 : BitVec 64 := BitVec.zeroExtend 64 s32
    let inv32 : BitVec 32 := ~~~s32
    let hiShift := if (s64 &&& 64#64) = 0#64
      then (abs >>> 1) >>> ((BitVec.zeroExtend 64 inv32).toNat % 64)
      else abs <<< (s64.toNat % 64)
    let exp32 : BitVec 32 := BitVec.truncate 32 15372#64 - BitVec.truncate 32 lz64
    let hi := (hiShift ^^^ 0x1000000000000#64) ||| (BitVec.zeroExtend 64 exp32 <<< 48)
    let lo := if (s64 &&& 64#64) = 0#64 then abs <<< (s64.toNat % 64) else 0#64
    hi.toNat < 2 ^ 63 ∧
    hi.toNat * 2 ^ 64 + lo.toNat =
      (15309 + Nat.log2 (d.extractLsb' 0 52).toNat) * 2 ^ 112 +
      ((d.extractLsb' 0 52).toNat - 2 ^ Nat.log2 (d.extractLsb' 0 52).toNat) *
        2 ^ (112 - Nat.log2 (d.extractLsb' 0 52).toNat) := by
  intro abs lz64 s32 s64 inv32 hiShift exp32 hi lo
  have habsNat : abs.toNat = (d.extractLsb' 0 52).toNat := by
    dsimp only [abs]; have := abs64_decomp d; rw [hexp] at this; omega
  have habsNe : abs ≠ 0#64 := fun h => hmantNe (by rw [← habsNat, h]; rfl)
  have ⟨hlzLt, hlzLo, hlzHi⟩ := clz_pow2_bounds habsNe
  let m := (d.extractLsb' 0 52).toNat
  let lz := Arm64.countLeadingZeros abs
  have hmLt : m < 2 ^ 52 := (d.extractLsb' 0 52).isLt
  have hlzGe12 : 12 ≤ lz := Nat.le_of_not_lt fun hlt => by
    have hpow : 2 ^ 52 ≤ 2 ^ (64 - 1 - lz) := Nat.pow_le_pow_right (by omega) (by omega)
    have hleM : 2 ^ (64 - 1 - lz) ≤ m := by dsimp only [m, lz]; rw [← habsNat]; exact hlzLo
    omega
  have hkEq : Nat.log2 m = 63 - lz := by
    have hlo' : 2 ^ (63 - lz) ≤ m := by dsimp only [m, lz]; rw [← habsNat]; exact hlzLo
    have hhi' : m < 2 ^ (63 - lz + 1) := by
      dsimp only [m, lz]; rw [← habsNat]
      simpa [show 63 - Arm64.countLeadingZeros abs + 1 = 64 - Arm64.countLeadingZeros abs by omega] using hlzHi
    have h1 : 63 - lz ≤ Nat.log2 m := (Nat.le_log2 hmantNe).mpr hlo'
    have h2 : ¬ (63 - lz + 1 ≤ Nat.log2 m) := by
      intro hge; have := (Nat.le_log2 hmantNe).mp hge; omega
    omega
  let k := Nat.log2 m
  have hkLe51 : k ≤ 51 := by omega
  have hlzEq : lz = 63 - k := by omega
  have hs64Nat : s64.toNat = lz + 49 := by
    simp only [s64, s32, lz64, BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth,
      BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hall6 : ∀ i : Fin 64, (64#64 : BitVec 64).getLsbD i.val = decide (i.val = 6) := by decide
  have hbit6 : (s64 &&& 64#64 = 0#64) ↔ lz < 15 := by
    constructor
    · intro h
      have hb := congrArg (fun x => x.getLsbD 6) h
      simp only [BitVec.getLsbD_and, hall6 ⟨6, by omega⟩, decide_true, Bool.and_true, BitVec.getLsbD_zero] at hb
      have ht : s64.toNat / 64 % 2 = 0 := by
        simpa [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow] using hb
      omega
    · intro hlt15
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases hi6 : i = 6
      · subst hi6
        have hdiv0 : s64.toNat / 64 = 0 := by omega
        have hb0 : s64.getLsbD 6 = false := by
          simp [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv0]
        simp only [BitVec.getLsbD_and, hb0, Bool.false_and, BitVec.getLsbD_zero]
      · simp only [BitVec.getLsbD_and, hall6 ⟨i, hi⟩, decide_eq_false hi6, Bool.and_false, BitVec.getLsbD_zero]
  have hShiftPair : hiShift.toNat * 2 ^ 64 + lo.toNat = m * 2 ^ (112 - k) := by
    have h112 : 112 - k = lz + 49 := by omega
    rw [h112]
    by_cases h15 : lz < 15
    · have hcond : s64 &&& 64#64 = 0#64 := hbit6.mpr h15
      have hinvNat : (BitVec.zeroExtend 64 inv32).toNat % 64 = 63 - (lz + 49) := by
        have hinv : inv32.toNat = 2 ^ 32 - 1 - (lz + 49) := by
          simp only [inv32, BitVec.toNat_not, s32, lz64, BitVec.truncate, BitVec.toNat_setWidth,
            BitVec.toNat_add, BitVec.toNat_ofNat]
          omega
        simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, hinv]
        omega
      simp only [hiShift, lo, hcond, ↓reduceIte, hs64Nat, hinvNat]
      have hsh2 : (lz + 49) % 64 = lz + 49 := by omega
      rw [hsh2]
      have h1 : (abs >>> 1 >>> (63 - (lz + 49))).toNat = m / 2 ^ (64 - (lz + 49)) := by
        rw [BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
          Nat.shiftRight_eq_div_pow, habsNat]
        dsimp only [m]
        rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]; congr 2; omega
      have h2 : (abs <<< (lz + 49)).toNat = m * 2 ^ (lz + 49) % 2 ^ 64 := by
        rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, habsNat]
      rw [h1, h2]
      have hpow : 2 ^ 64 = 2 ^ (64 - (lz + 49)) * 2 ^ (lz + 49) := by
        rw [← Nat.pow_add]; congr 1; omega
      have hmod : m * 2 ^ (lz + 49) % 2 ^ 64 = (m % 2 ^ (64 - (lz + 49))) * 2 ^ (lz + 49) := by
        rw [hpow, Nat.mul_mod_mul_right]
      have hdm := Nat.div_add_mod m (2 ^ (64 - (lz + 49)))
      rw [hmod, hpow, ← Nat.mul_assoc, ← Nat.add_mul, Nat.mul_comm (m / 2 ^ (64 - (lz + 49))), hdm]
    · have hcond : s64 &&& 64#64 ≠ 0#64 := fun h => h15 (hbit6.mp h)
      simp only [hiShift, lo, hcond, ↓reduceIte, hs64Nat, BitVec.toNat_zero, Nat.add_zero]
      have hsh : (lz + 49) % 64 = lz + 49 - 64 := by omega
      rw [hsh]
      have h1 : (abs <<< (lz + 49 - 64)).toNat = m * 2 ^ (lz + 49 - 64) % 2 ^ 64 := by
        rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, habsNat]
      rw [h1]
      have hlt64 : m * 2 ^ (lz + 49 - 64) < 2 ^ 64 := by
        have hlt2 : m < 2 ^ (64 - lz) := by dsimp only [m, lz]; rw [← habsNat]; exact hlzHi
        calc m * 2 ^ (lz + 49 - 64) < 2 ^ (64 - lz) * 2 ^ (lz + 49 - 64) :=
              Nat.mul_lt_mul_of_pos_right hlt2 (Nat.pow_pos (by omega))
          _ = 2 ^ 49 := by rw [← Nat.pow_add]; congr 1; omega
          _ < 2 ^ 64 := by decide
      rw [Nat.mod_eq_of_lt hlt64, Nat.mul_assoc, ← Nat.pow_add]
      have hexpEq : lz + 49 - 64 + 64 = lz + 49 := by omega
      rw [hexpEq]
  have hlo' : 2 ^ k ≤ m := by
    dsimp only [m]; rw [← habsNat]
    have h63 : 64 - 1 - Arm64.countLeadingZeros abs = k := by dsimp only [lz] at hlzEq; omega
    simpa [h63] using hlzLo
  have hhi' : m < 2 ^ (k + 1) := by
    dsimp only [m]; rw [← habsNat]
    have h64 : 64 - Arm64.countLeadingZeros abs = k + 1 := by dsimp only [lz] at hlzEq; omega
    simpa [h64] using hlzHi
  have hhiShiftBounds : 2 ^ 48 ≤ hiShift.toNat ∧ hiShift.toNat < 2 ^ 49 := by
    have hmulLo : 2 ^ 48 * 2 ^ 64 ≤ m * 2 ^ (112 - k) := by
      calc 2 ^ 48 * 2 ^ 64 = 2 ^ 112 := by decide
        _ = 2 ^ k * 2 ^ (112 - k) := by rw [← Nat.pow_add]; congr 1; omega
        _ ≤ m * 2 ^ (112 - k) := Nat.mul_le_mul_right _ hlo'
    have hmulHi : m * 2 ^ (112 - k) < 2 ^ 49 * 2 ^ 64 := by
      calc m * 2 ^ (112 - k) < 2 ^ (k + 1) * 2 ^ (112 - k) :=
            Nat.mul_lt_mul_of_pos_right hhi' (Nat.pow_pos (by omega))
        _ = 2 ^ 113 := by rw [← Nat.pow_add]; congr 1; omega
        _ = 2 ^ 49 * 2 ^ 64 := by decide
    have := lo.isLt
    omega
  have hall48 : ∀ i : Fin 64, (0x1000000000000#64 : BitVec 64).getLsbD i.val = decide (i.val = 48) := by decide
  have hxorNat : (hiShift ^^^ 0x1000000000000#64).toNat = hiShift.toNat - 2 ^ 48 := by
    have hbit48 : hiShift.getLsbD 48 = true := by
      have hd : hiShift.toNat / 2 ^ 48 = 1 := by omega
      simp [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, hd]
    have hsub : hiShift = (hiShift ^^^ 0x1000000000000#64) ||| 0x1000000000000#64 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi_lt
      by_cases h48 : i = 48
      · subst h48; simp only [BitVec.getLsbD_or, BitVec.getLsbD_xor, hall48 ⟨48, by omega⟩, decide_true, hbit48, Bool.or_true]
      · simp only [BitVec.getLsbD_or, BitVec.getLsbD_xor, hall48 ⟨i, hi_lt⟩, decide_eq_false h48, Bool.xor_false, Bool.or_false]
    have hdisj : (hiShift ^^^ 0x1000000000000#64) &&& 0x1000000000000#64 = 0#64 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi_lt
      by_cases h48 : i = 48
      · subst h48; simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, hall48 ⟨48, by omega⟩, decide_true, hbit48, Bool.xor_self, Bool.false_and, BitVec.getLsbD_zero]
      · simp only [BitVec.getLsbD_and, hall48 ⟨i, hi_lt⟩, decide_eq_false h48, Bool.and_false, BitVec.getLsbD_zero]
    have ht := congrArg BitVec.toNat hsub
    rw [toNat_or_eq_add_of_and_zero _ _ hdisj] at ht
    have h48val : (0x1000000000000#64 : BitVec 64).toNat = 2 ^ 48 := by decide
    omega
  have hexpNat : (BitVec.zeroExtend 64 exp32).toNat = 15309 + k := by
    simp only [exp32, lz64, BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth,
      BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have hhiDisj : (hiShift ^^^ 0x1000000000000#64) &&& (BitVec.zeroExtend 64 exp32 <<< 48) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi_lt
    by_cases h48 : i < 48
    · simp [h48]
    · have hlt48 : (hiShift ^^^ 0x1000000000000#64).toNat < 2 ^ 48 := by omega
      have hlti : (hiShift ^^^ 0x1000000000000#64).toNat < 2 ^ i :=
        Nat.lt_of_lt_of_le hlt48 (Nat.pow_le_pow_right (by omega) (by omega))
      have hb0 : (hiShift ^^^ 0x1000000000000#64).getLsbD i = false := by
        rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlti]; rfl
      simp only [BitVec.getLsbD_and, hb0, Bool.false_and, BitVec.getLsbD_zero]
  have hhiNat : hi.toNat = (15309 + k) * 2 ^ 48 + (hiShift.toNat - 2 ^ 48) := by
    simp only [hi]
    rw [toNat_or_eq_add_of_and_zero _ _ hhiDisj, hxorNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hexpNat,
      Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨by omega, ?_⟩
  have hk112 : k + (112 - k) = 112 := by omega
  have hmulPow : 2 ^ k * 2 ^ (112 - k) = 2 ^ 112 := by rw [← Nat.pow_add, hk112]
  have hsubMul : (m - 2 ^ k) * 2 ^ (112 - k) = m * 2 ^ (112 - k) - 2 ^ 112 := by
    rw [Nat.sub_mul, hmulPow]
  have hp112 : 2 ^ 48 * 2 ^ 64 = 2 ^ 112 := by decide
  rw [hhiNat, hsubMul, Nat.add_mul, Nat.mul_assoc, Nat.sub_mul, hp112]
  have hge112 : 2 ^ 112 ≤ hiShift.toNat * 2 ^ 64 := by
    calc 2 ^ 112 = 2 ^ 48 * 2 ^ 64 := hp112.symm
      _ ≤ hiShift.toNat * 2 ^ 64 := Nat.mul_le_mul_right _ hhiShiftBounds.1
  rw [Nat.add_assoc, Nat.add_comm (hiShift.toNat * 2 ^ 64 - 2 ^ 112), ← Nat.add_sub_assoc hge112,
    Nat.add_comm lo.toNat, hShiftPair]

private theorem subnormal_extend_eq (d : BitVec 64)
    (hexp : (d.extractLsb' 52 11).toNat = 0) (hmantNe : (d.extractLsb' 0 52).toNat ≠ 0) :
    let abs := d &&& 0x7fffffffffffffff#64
    let lz64 : BitVec 64 := BitVec.ofNat 64 (Arm64.countLeadingZeros abs)
    let s32 : BitVec 32 := BitVec.truncate 32 lz64 + BitVec.truncate 32 49#64
    let s64 : BitVec 64 := BitVec.zeroExtend 64 s32
    let inv32 : BitVec 32 := ~~~s32
    let hiShift := if (s64 &&& 64#64) = 0#64
      then (abs >>> 1) >>> ((BitVec.zeroExtend 64 inv32).toNat % 64)
      else abs <<< (s64.toNat % 64)
    let exp32 : BitVec 32 := BitVec.truncate 32 15372#64 - BitVec.truncate 32 lz64
    let hi := (hiShift ^^^ 0x1000000000000#64) ||| (BitVec.zeroExtend 64 exp32 <<< 48)
    let lo := if (s64 &&& 64#64) = 0#64 then abs <<< (s64.toNat % 64) else 0#64
    ((hi ||| (d &&& 0x8000000000000000#64)) ++ lo) = f64ToF128 d := by
  intro abs lz64 s32 s64 inv32 hiShift exp32 hi lo
  have ⟨hhiLt, hcomb⟩ := subnormal_math d hexp hmantNe
  have hpack := pack128_eq_f64ToF128_parts d lo hi hhiLt
  rw [hpack, hcomb]
  simp only [f64ToF128, hexp, beq_self_eq_true, ↓reduceIte,
    show ((d.extractLsb' 0 52).toNat == 0) = false by exact beq_false_of_ne hmantNe, Bool.false_eq_true]

private theorem trunc64_eq_extract_ext (v : BitVec 128) :
    BitVec.truncate 64 v = v.extractLsb' 0 64 := by
  apply BitVec.eq_of_toNat_eq; rw [toNat_lo64]; simp [BitVec.truncate]

/-! ## 3. Machine-Code Proof: `__extenddftf2` -/

private theorem extenddftf2_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr extenddftf2Atom.id)
      (CodeAtomLoaded extenddftf2Atom pl) extenddftf2Spec := by
  intro rb0 cap hsp hcap
  dsimp only [extenddftf2Spec] at hcap ⊢
  rw [← trunc64_eq_extract_ext rb0.simd.v0]
  let d := BitVec.truncate 64 rb0.simd.v0
  let abs := d &&& 0x7fffffffffffffff#64
  let exp := (d.extractLsb' 52 11).toNat
  let mant := (d.extractLsb' 0 52).toNat
  sym_steps
  rw [bf_ubfm_eq_ubfm]
  sym_branch hcond
  · -- Branch taken (`b.hs 0x40`): Non-normal (`exp = 0` or `exp = 2047`)
    have hExpOr : exp = 0 ∨ exp = 2047 :=
      (non_normal_branch_iff d).mp (by simpa [d, abs] using hcond)
    sym_steps
    rw [bf_ubfm_eq_ubfm]
    sym_branch hcond2
    · -- Branch taken (`b.ls 0x70`): `exp ≤ 2046`, so `exp = 0` (Subnormal or ±0.0)
      have hExpLe : exp ≤ 2046 :=
        (exp0_branch_iff d).mp (by simpa [d, abs] using hcond2)
      have hExp0 : exp = 0 := by rcases hExpOr with h | h <;> omega
      sym_branch hcond3
      · -- Branch taken (`cbz x8, 0xc0`): ±0.0 (`abs = 0`)
        have h0 : abs = 0#64 := beq_iff_eq.mp (by simpa [d, abs] using hcond3)
        have hExp0' : (d.extractLsb' 52 11).toNat = 0 := hExp0
        have hMant0 : (d.extractLsb' 0 52).toNat = 0 := by
          have habs := abs64_decomp d
          have h0n : (d &&& 0x7fffffffffffffff#64).toNat = 0 := congrArg BitVec.toNat h0
          rw [habs, hExp0'] at h0n; omega
        have hcap16 : 16 ≤ cap := by omega
        sym_stack_alloc 16
        sym_steps
        sym_stack_free
        sym_ret
        · have hpack := pack128_eq_f64ToF128_parts d 0#64 0#64 (by decide)
          have h0' : d &&& 0x7fffffffffffffff#64 = 0#64 := h0
          have hpack' : ((0#64 ||| d &&& 0x8000000000000000#64) ++ 0#64) = f64ToF128 d := by
            rw [hpack]; simp [f64ToF128, hExp0', hMant0]
          simpa [d, h0', BitVec.truncate] using hpack'
      · -- Fallthrough: Subnormal (`exp = 0, mant ≠ 0`)
        have hExp0' : (d.extractLsb' 52 11).toNat = 0 := hExp0
        have hMantNe : (d.extractLsb' 0 52).toNat ≠ 0 := by
          intro h0
          have habs0 : (abs == 0#64) = true := beq_iff_eq.mpr (by
            apply BitVec.eq_of_toNat_eq; dsimp only [abs]; rw [abs64_decomp d, hExp0', h0]; rfl)
          simp [d, abs, habs0] at hcond3
        have hcap16 : 16 ≤ cap := by omega
        sym_stack_alloc 16
        sym_steps
        sym_stack_free
        sym_ret
        · simpa [d, abs, bf_ubfm_eq_ubfm, BitVec.truncate] using subnormal_extend_eq d hExp0' hMantNe
    · -- Fallthrough: `exp > 2046`, so `exp = 2047` (Inf/NaN)
      have hExpGt : ¬ (exp ≤ 2046) := fun h => by
        have hc := (exp0_branch_iff d).mpr h
        simp [d, hc] at hcond2
      have hExp2047 : exp = 2047 := by rcases hExpOr with h | h <;> omega
      have hcap16 : 16 ≤ cap := by omega
      sym_stack_alloc 16
      sym_steps
      sym_stack_free
      sym_ret
      · simpa [d, abs, bf_ubfm_eq_ubfm] using infnan_math d hExp2047
  · -- Fallthrough: Normal (`0 < exp < 2047`)
    have hNotNonNorm : ¬ (exp = 0 ∨ exp = 2047) := fun h => by
      have hc := (non_normal_branch_iff d).mpr h
      simp [d, hc] at hcond
    have hExpLt : exp < 2047 := by have := (d.extractLsb' 52 11).isLt; omega
    have hExpPos : 0 < exp := by omega
    have hcap16 : 16 ≤ cap := by omega
    sym_stack_alloc 16
    sym_steps
    sym_stack_free
    sym_ret
    · simpa [d, abs, bf_ubfm_eq_ubfm] using normal_math d hExpPos hExpLt

/-! ## 4. Public Interface -/

public section

/-- Persistent code context for `__extenddftf2`. -/
@[expose] def f128ExtendCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded extenddftf2Atom pl

instance instSepPersistentF128ExtendCodeCtx (pl : LinkPlacement) :
    SepPersistent (f128ExtendCodeCtx pl) := by
  unfold f128ExtendCodeCtx; infer_instance

/-- Placement condition for `__extenddftf2`. -/
@[expose] def F128ExtendPlacement (pl : LinkPlacement) : Prop :=
  pl.symAddr "__extenddftf2" = pl.atomAddr extenddftf2Atom.id

/-- Placement-generic contract for `__extenddftf2`. -/
@[fn_spec "__extenddftf2"]
theorem extenddftf2_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "__extenddftf2" = pl.atomAddr extenddftf2Atom.id) :
    AbiCallOk onExit (pl.symAddr "__extenddftf2") (f128ExtendCodeCtx pl) extenddftf2Spec := by
  rw [hsym]; exact extenddftf2_atom_ok onExit pl

/-- Existential interface bundle for `__extenddftf2`. -/
structure F128ExtendIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) where
  Ctx : SepProp
  [isPers : SepPersistent Ctx]
  extenddftf2_ok : AbiCallOk onExit (pl.symAddr "__extenddftf2") Ctx extenddftf2Spec

attribute [instance] F128ExtendIface.isPers

/-- Build `F128ExtendIface` from `F128ExtendPlacement`. -/
def mkF128ExtendIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hPl : F128ExtendPlacement pl) : F128ExtendIface onExit pl where
  Ctx := f128ExtendCodeCtx pl
  extenddftf2_ok := by
    rw [hPl]; exact extenddftf2_atom_ok onExit pl

theorem mkF128ExtendIface_ctx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hPl : F128ExtendPlacement pl) :
    (mkF128ExtendIface onExit pl hPl).Ctx = f128ExtendCodeCtx pl := by rfl

end

end VerifiedLibraries.MuslRust
