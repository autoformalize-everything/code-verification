/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import

/-!
# NEON `compress_{1, 4, 5, 10, 11}` and `decompress_{1, 4, 5, 10, 11}` soundness

1. NEON `compress_1` (`cmlt #0 & 0xf2ff`, `sub`, `+ 1664`, `cmlt #0 ^ ·`, `+ (-832)`, MSB `>>> 15`,
   matching `B04 +0x3990..+0x39c8`) proved equal to `Spec.compressCoeff 1` on `[-3329, 3328]`.
2. NEON `compress_{4, 5, 10, 11}` (`toUnsignedRep16`, even/odd `4s` shift-and-mask split,
   `+ 1664` / `||| 1664`, `sqdmulh32 · 10321340#32`, `>>> 4`, `trn1.8h`, `& (2^d - 1)`, matching
   `B20`, `B03`, `B06`) proved equal to `Spec.compressCoeff d` on `[-3329, 3328]`, plus
   `Spec.neonCompressSerialize4 = Spec.compressAndEncode 4` on `[-3329, 3328]`.
3. NEON `decompress_{1, 4, 5, 10, 11}` (`cmeq #0` + `bic 1665` for `d = 1`; `umlal · 3329` onto
   `2^(d-1)` + `ushr #d` + `trn1.8h` for `d ∈ {4, 5, 10, 11}`) proved equal to `Spec.decompressCoeff d`
   with canonical range `[0, 3328]`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Compress

open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (
  Poly Poly16 mlkemQ sqdmulh32 compressCoeff decompressCoeff
  byteEncode byteDecodeRaw compressAndEncode decodeAndDecompress neonCompressSerialize4
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  lane16 lane32 pack4x32 dup8x16
  lane32_pack4x32 lane16_dup8x16
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdAdd8h simdSub8h simdCmltZero8h simdCmeqZero8h simdSqdmulh4s simdTrn1_8h
  lane16_and lane16_eor lane16_not lane16_simdAdd8h lane16_simdSub8h
  lane16_simdCmeqZero8h lane32_simdSqdmulh4s lane16_simdTrn1_8h
  lane16_simdCmltZero8h_eq_sshiftRight15
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith (
  toUnsignedRep16 toUnsignedRep16_spec lane16_toUnsignedRep_cmlt
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (
  PolyBounded16 PolyRepresents
)

private theorem compressCoeff_mod (d x : Nat) :
    compressCoeff d (x % mlkemQ) = compressCoeff d x := by
  unfold compressCoeff
  rw [Nat.mod_mod]

private theorem mod3329_eq_of_int_mod {x : BitVec 16} {c : Nat}
    (h : x.toInt % 3329 = (c : Int) % 3329) :
    (x.toInt % 3329).toNat = c % mlkemQ := by
  have hlo : 0 ≤ x.toInt % 3329 := Int.emod_nonneg _ (by omega)
  dsimp [mlkemQ]
  omega

/-! ## 1. NEON `compress_1` (`B04 +0x3990..+0x39c8`) -/

/-- Exact 1-lane pre-shift result of NEON `compress_1` (`B04 +0x3990..+0x39c4`):
    bit 15 (`>>> 15`) holds the compressed bit `compressCoeff 1 x`. -/
@[expose] def neonCompress1PreShift16 (x : BitVec 16) : BitVec 16 :=
  let m1 := (x.sshiftRight 15) &&& 0xf2ff#16
  let t1 := (m1 - x) + 1664#16
  let m2 := t1.sshiftRight 15
  (m2 ^^^ t1) + 0xfcc0#16

/-- Extracted 1-bit (`0#16` or `1#16`) output of `neonCompress1PreShift16`. -/
@[expose] def neonCompress1Lane16 (x : BitVec 16) : BitVec 16 :=
  neonCompress1PreShift16 x >>> 15

/-- 8-lane NEON vector `compress_1` pre-shift step matching `B04 +0x3990..+0x39c4`. -/
@[expose] def neonCompress1PreShift8h (vn : BitVec 128) : BitVec 128 :=
  let m1 := simdCmltZero8h vn &&& dup8x16 0xf2ff#16
  let t1 := simdAdd8h (simdSub8h m1 vn) (dup8x16 1664#16)
  let m2 := simdCmltZero8h t1
  simdAdd8h (m2 ^^^ t1) (dup8x16 0xfcc0#16)

@[simp] theorem lane16_neonCompress1PreShift8h (vn : BitVec 128) (i : Fin 8) :
    lane16 (neonCompress1PreShift8h vn) i = neonCompress1PreShift16 (lane16 vn i) := by
  unfold neonCompress1PreShift8h neonCompress1PreShift16
  simp only [lane16_simdAdd8h, lane16_eor, lane16_simdSub8h, lane16_and, lane16_dup8x16,
    lane16_simdCmltZero8h_eq_sshiftRight15]

@[expose] def checkCompress1At (k : Nat) : Bool :=
  let z : Int := (k : Int) - 3329
  let x : BitVec 16 := BitVec.ofInt 16 z
  let u : Nat := (z % 3329).toNat
  decide ((neonCompress1Lane16 x).toNat = compressCoeff 1 u)

private theorem sshiftRight15_eq_ite (x : BitVec 16) :
    x.sshiftRight 15 = if x.toInt < 0 then 0xffff#16 else 0#16 := by
  apply BitVec.eq_of_toInt_eq
  rw [LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith.toInt_sshiftRight_16 x 15 (by omega)]
  have hlo : -32768 ≤ x.toInt := BitVec.le_toInt x
  have hhi : x.toInt < 32768 := @BitVec.toInt_lt 16 x
  split
  · change x.toInt / 32768 = -1; omega
  · change x.toInt / 32768 = 0; omega

private theorem toInt_xor_ffff16 (t : BitVec 16) : (0xffff#16 ^^^ t).toInt = -1 - t.toInt := by
  have hnot : (0xffff#16 ^^^ t) = ~~~t := by
    rw [show (0xffff#16 : BitVec 16) = BitVec.allOnes 16 from rfl, BitVec.allOnes_xor]
  rw [hnot]
  have ht := t.isLt
  rw [BitVec.toInt_eq_msb_cond, BitVec.toInt_eq_msb_cond, BitVec.msb_not, BitVec.toNat_not]
  cases t.msb <;> simp <;> omega

private theorem toNat_ushiftRight_15 (y : BitVec 16) :
    (y >>> 15).toNat = if y.toInt < 0 then 1 else 0 := by
  have hlo : -32768 ≤ y.toInt := BitVec.le_toInt y
  have hhi : y.toInt < 32768 := @BitVec.toInt_lt 16 y
  have hlt := y.isLt
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toInt_eq_msb_cond]
  rw [BitVec.toInt_eq_msb_cond] at hlo hhi
  cases hm : y.msb <;> simp only [hm, Bool.false_eq_true, ↓reduceIte, Nat.reducePow] at hlo hhi ⊢ <;> split <;> omega

/-- Exact soundness of NEON `compress_1` for all signed `x ∈ [-3329, 3328]`. -/
theorem neonCompress1Lane16_spec {x : BitVec 16} (hlo : -3329 ≤ x.toInt) (hhi : x.toInt < 3329) :
    (neonCompress1Lane16 x).toNat = compressCoeff 1 (x.toInt % 3329).toNat ∧
    (neonCompress1Lane16 x).toNat < 2 := by
  let u : Nat := (x.toInt % 3329).toNat
  have hu_lt : u < 3329 := by omega
  unfold neonCompress1Lane16 neonCompress1PreShift16
  dsimp only
  let m1 : BitVec 16 := (x.sshiftRight 15) &&& 0xf2ff#16
  have hm1_int : m1.toInt = if x.toInt < 0 then -3329 else 0 := by
    dsimp only [m1]
    rw [sshiftRight15_eq_ite x]
    split <;> rfl
  have hm1_sub : (m1 - x).toInt = -(u : Int) := by
    rw [LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith.toInt_sub_of_bounds
      (by omega) (by omega)]
    omega
  let t1 : BitVec 16 := (m1 - x) + 1664#16
  have ht1_int : t1.toInt = 1664 - (u : Int) := by
    have h1664 : (1664#16 : BitVec 16).toInt = 1664 := rfl
    dsimp only [t1]
    rw [LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith.toInt_add_of_bounds
      (by omega) (by omega), hm1_sub, h1664]
    omega
  let m2 : BitVec 16 := t1.sshiftRight 15
  have hxor_int : (m2 ^^^ t1).toInt = if t1.toInt < 0 then -1 - t1.toInt else t1.toInt := by
    dsimp only [m2]
    rw [sshiftRight15_eq_ite t1]
    split
    · exact toInt_xor_ffff16 t1
    · rw [BitVec.zero_xor]
  let res : BitVec 16 := (m2 ^^^ t1) + 0xfcc0#16
  have hres_int : res.toInt = (m2 ^^^ t1).toInt - 832 := by
    have h832 : (0xfcc0#16 : BitVec 16).toInt = -832 := rfl
    dsimp only [res]
    rw [LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith.toInt_add_of_bounds
      (by omega) (by omega), h832]
    omega
  change (res >>> 15).toNat = compressCoeff 1 u ∧ (res >>> 15).toNat < 2
  rw [toNat_ushiftRight_15 res, hres_int, hxor_int, ht1_int]
  unfold compressCoeff mlkemQ
  rw [Nat.mod_eq_of_lt hu_lt, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  simp only [Nat.pow_one, Nat.one_mul]
  split <;> split <;> omega

theorem neonCompress1Lane16_of_mod {x : BitVec 16} {c : Nat}
    (hlo : -3329 ≤ x.toInt) (hhi : x.toInt < 3329)
    (hmod : x.toInt % 3329 = (c : Int) % 3329) :
    (neonCompress1Lane16 x).toNat = compressCoeff 1 c := by
  rw [(neonCompress1Lane16_spec hlo hhi).1, mod3329_eq_of_int_mod hmod, compressCoeff_mod]

/-! ## 2. NEON `compress_{4, 5, 10, 11}` (`B20`, `B03`, `B06`) -/

/-- NEON 1-lane unsigned compression via `sqdmulh32 ((u32 <<< d) + 1664) 10321340`. -/
@[expose] def neonCompressUnsigned16 (d : Nat) (u : BitVec 16) : BitVec 16 :=
  let comp : BitVec 32 := (u.zeroExtend 32 <<< d) + 1664#32
  let qd := sqdmulh32 comp 10321340#32
  ((qd >>> 4).truncate 16) &&& BitVec.ofNat 16 ((1 <<< d) - 1)

/-- NEON 1-lane signed compression (`toUnsignedRep16` followed by `neonCompressUnsigned16`). -/
@[expose] def neonCompressLane16 (d : Nat) (x : BitVec 16) : BitVec 16 :=
  neonCompressUnsigned16 d (toUnsignedRep16 x)

private theorem getLsbD_1664_ge11 :
    ∀ i : Fin 32, ¬ (i.val < 11) → (1664#32).getLsbD i.val = false := by
  decide +kernel

private theorem getLsbD_0xffff32 :
    ∀ j : Fin 32, (0x0000ffff#32).getLsbD j.val = decide (j.val < 16) := by
  decide +kernel

/-- In `compress_11` (`B06 +0xb158`), LLVM lowers `+ 1664#32` (`0x680`) to `||| 1664#32` because
    `(u.zeroExtend 32 <<< 11)` has low 11 bits zero (`1664 < 2048 = 2^11`). -/
theorem neonCompress11_orr_eq_add (u : BitVec 16) :
    ((u.zeroExtend 32 <<< 11) ||| 1664#32) = (u.zeroExtend 32 <<< 11) + 1664#32 := by
  have hdisj : ((u.zeroExtend 32 <<< 11) &&& 1664#32) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero, hi, decide_true,
      Bool.true_and]
    by_cases h11 : i < 11
    · simp [h11]
    · rw [getLsbD_1664_ge11 ⟨i, hi⟩ h11]; simp
  exact (BitVec.add_eq_or_of_and_eq_zero (u.zeroExtend 32 <<< 11) 1664#32 hdisj).symm

/-- Even/odd 32-bit lane shift-and-mask extraction used in compiled NEON `compress_{4, 5, 10, 11}`. -/
theorem even_shl_extract32 (w : BitVec 32) (d : Nat) (hd : d ≤ 16) :
    ((w <<< d) &&& (0x0000ffff#32 <<< d)) = ((w.truncate 16).zeroExtend 32 <<< d) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.truncate_eq_setWidth,
    BitVec.zeroExtend, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  by_cases hd_lt : i < d
  · simp [hd_lt]
  · have hlt32 : i - d < 32 := by omega
    have hm := getLsbD_0xffff32 ⟨i - d, hlt32⟩
    dsimp only at hm
    simp only [hd_lt, hlt32, hm, decide_false, Bool.not_false, Bool.true_and, decide_true]
    by_cases h16 : i - d < 16 <;> simp [h16]

theorem odd_ushr_extract32 (w : BitVec 32) (d : Nat) (hd1 : 1 ≤ d) (hd2 : d ≤ 16) :
    ((w >>> (16 - d)) &&& (0x0000ffff#32 <<< d)) = (((w >>> 16).truncate 16).zeroExtend 32 <<< d) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
    BitVec.truncate_eq_setWidth, BitVec.zeroExtend, BitVec.getLsbD_setWidth, hi, decide_true,
    Bool.true_and]
  by_cases hd_lt : i < d
  · simp [hd_lt]
  · have hlt32 : i - d < 32 := by omega
    have hm := getLsbD_0xffff32 ⟨i - d, hlt32⟩
    dsimp only at hm
    simp only [hd_lt, hlt32, hm, decide_false, Bool.not_false, Bool.true_and, decide_true]
    by_cases h16 : i - d < 16
    · have hidx : 16 - d + i = 16 + (i - d) := by omega
      simp [h16, hidx]
    · simp [h16]

/-- Full 8-lane NEON vector `compress_d` matching `B20`, `B03`, and `B06`:
    `toUnsignedRep` → split even/odd to `4s` → `+ 1664` → `sqdmulh.4s` → `ushr #4` → `trn1.8h` → `& mask`. -/
@[expose] def neonCompress8h (d : Nat) (vn : BitVec 128) : BitVec 128 :=
  let u := simdAdd8h vn (simdCmltZero8h vn &&& dup8x16 3329#16)
  let cMul := pack4x32 fun _ => 10321340#32
  let evenIn := pack4x32 fun k => ((lane32 u k <<< d) &&& (0x0000ffff#32 <<< d)) + 1664#32
  let oddIn := pack4x32 fun k => ((lane32 u k >>> (16 - d)) &&& (0x0000ffff#32 <<< d)) + 1664#32
  let evenOut := pack4x32 fun k => lane32 (simdSqdmulh4s evenIn cMul) k >>> 4
  let oddOut := pack4x32 fun k => lane32 (simdSqdmulh4s oddIn cMul) k >>> 4
  simdTrn1_8h evenOut oddOut &&& dup8x16 (BitVec.ofNat 16 ((1 <<< d) - 1))

private theorem lane32_lo16_eq_lane16_even (v : BitVec 128) (k : Fin 4) :
    (lane32 v k).truncate 16 = lane16 v ⟨2 * k.val, by omega⟩ := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  simp only [lane32, lane16, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_extractLsb', hb, show b < 32 by omega, decide_true, Bool.true_and]
  congr 1; omega

private theorem lane32_hi16_eq_lane16_odd (v : BitVec 128) (k : Fin 4) :
    ((lane32 v k) >>> 16).truncate 16 = lane16 v ⟨2 * k.val + 1, by omega⟩ := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  simp only [lane32, lane16, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb', hb, show 16 + b < 32 by omega,
    decide_true, Bool.true_and]
  congr 1; omega

private theorem lane16_trn1_idx_eq_lane32_lo16 (v : BitVec 128) (i : Fin 8) :
    lane16 v ⟨(i.val / 2) * 2, by omega⟩ = (lane32 v ⟨i.val / 2, by omega⟩).truncate 16 := by
  rw [lane32_lo16_eq_lane16_even v ⟨i.val / 2, by omega⟩]
  congr 1; ext; dsimp only; omega

theorem lane16_neonCompress8h {d : Nat} (hd1 : 1 ≤ d) (hd2 : d ≤ 16)
    (vn : BitVec 128) (i : Fin 8) :
    lane16 (neonCompress8h d vn) i = neonCompressLane16 d (lane16 vn i) := by
  unfold neonCompress8h neonCompressLane16 neonCompressUnsigned16
  let u := simdAdd8h vn (simdCmltZero8h vn &&& dup8x16 3329#16)
  have hu_lane : ∀ j : Fin 8, lane16 u j = toUnsignedRep16 (lane16 vn j) := by
    intro j; simp only [u, lane16_simdAdd8h, lane16_and, lane16_dup8x16, lane16_toUnsignedRep_cmlt]
  rw [lane16_and, lane16_dup8x16, lane16_simdTrn1_8h]
  dsimp only
  by_cases he : i.val % 2 = 0
  · have hbeq : (i.val % 2 == 0) = true := beq_iff_eq.mpr he
    have hidx : (⟨2 * (i.val / 2), by omega⟩ : Fin 8) = i := by ext; dsimp only; omega
    simp only [hbeq, ↓reduceIte, lane16_trn1_idx_eq_lane32_lo16, lane32_pack4x32,
      lane32_simdSqdmulh4s, even_shl_extract32 _ d hd2, lane32_lo16_eq_lane16_even]
    rw [hidx, hu_lane i]
  · have hbeq : (i.val % 2 == 0) = false := beq_false_of_ne he
    have hidx : (⟨2 * (i.val / 2) + 1, by omega⟩ : Fin 8) = i := by ext; dsimp only; omega
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, lane16_trn1_idx_eq_lane32_lo16,
      lane32_pack4x32, lane32_simdSqdmulh4s, odd_ushr_extract32 _ d hd1 hd2,
      lane32_hi16_eq_lane16_odd]
    rw [hidx, hu_lane i]

@[expose] def checkCompressUnsignedAt (d u : Nat) : Bool :=
  decide ((neonCompressUnsigned16 d (BitVec.ofNat 16 u)).toNat = compressCoeff d u)

private theorem toNat_sqdmulh32_nonneg {a b : BitVec 32}
    (ha : a.toNat < 2 ^ 31) (hb : b.toNat < 2 ^ 31) :
    (sqdmulh32 a b).toNat = (a.toNat * b.toNat) / 2 ^ 31 := by
  have hne : (a == 0x80000000#32 && b == 0x80000000#32) = false := by
    have ha_ne : a ≠ 0x80000000#32 := by
      intro h; subst h; exact absurd ha (by decide)
    simp [ha_ne]
  unfold sqdmulh32
  rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
  have ha_msb : a.msb = false := by
    rw [BitVec.msb_eq_decide]; exact decide_eq_false (by omega)
  have hb_msb : b.msb = false := by
    rw [BitVec.msb_eq_decide]; exact decide_eq_false (by omega)
  have ha_int : a.toInt = (a.toNat : Int) := by rw [BitVec.toInt_eq_msb_cond, ha_msb]; simp
  have hb_int : b.toInt = (b.toNat : Int) := by rw [BitVec.toInt_eq_msb_cond, hb_msb]; simp
  let p : BitVec 64 := a.signExtend 64 * b.signExtend 64
  have hprod_lt : a.toNat * b.toNat < 2 ^ 62 := by
    have h1 : a.toNat * b.toNat < 2 ^ 31 * 2 ^ 31 :=
      Nat.mul_lt_mul_of_lt_of_lt ha hb
    simpa only [← Nat.pow_add] using h1
  have hp_int : p.toInt = (a.toNat * b.toNat : Nat) := by
    dsimp only [p]
    rw [BitVec.toInt_mul, BitVec.toInt_signExtend_of_le (by omega),
      BitVec.toInt_signExtend_of_le (by omega), ha_int, hb_int, Int.bmod_eq_of_le] <;> omega
  have hp_nat : p.toNat = a.toNat * b.toNat := by
    have hlt := p.isLt
    rw [BitVec.toInt_eq_msb_cond] at hp_int
    cases hpm : p.msb <;> simp only [hpm, Bool.false_eq_true, ↓reduceIte] at hp_int <;> omega
  have hshl_nat : (p <<< 1).toNat = 2 * (a.toNat * b.toNat) := by
    rw [BitVec.toNat_shiftLeft, hp_nat, Nat.shiftLeft_eq]
    simp only [Nat.pow_one]
    rw [Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
  have hshl_msb : (p <<< 1).msb = false := by
    rw [BitVec.msb_eq_decide, hshl_nat]; exact decide_eq_false (by omega)
  have hsr_eq : (p <<< 1).sshiftRight 32 = (p <<< 1) >>> 32 := by
    ext i hi
    by_cases hsi : 32 + i < 64
    · simp [BitVec.getElem_sshiftRight, BitVec.getElem_ushiftRight, hsi]
    · simp [BitVec.getElem_sshiftRight, BitVec.getElem_ushiftRight, hshl_msb, hsi,
        BitVec.getLsbD_of_ge (p <<< 1) (32 + i) (by omega)]
  change (((p <<< 1).sshiftRight 32).truncate 32).toNat = _
  rw [hsr_eq, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, hshl_nat, Nat.shiftRight_eq_div_pow]
  have hdiv : 2 * (a.toNat * b.toNat) / 2 ^ 32 = (a.toNat * b.toNat) / 2 ^ 31 := by
    rw [show (2 ^ 32 : Nat) = 2 * 2 ^ 31 from rfl, Nat.mul_div_mul_left _ _ (by decide)]
  rw [hdiv, Nat.mod_eq_of_lt]
  have : (a.toNat * b.toNat) / 2 ^ 31 < 2 ^ 31 :=
    Nat.div_lt_of_lt_mul (by simpa only [← Nat.pow_add] using hprod_lt)
  omega

private theorem toNat_and_mask16 (x : BitVec 16) {d : Nat} (hd : d ≤ 16) :
    (x &&& BitVec.ofNat 16 ((1 <<< d) - 1)).toNat = x.toNat % 2 ^ d := by
  have hpow : 1 <<< d = 2 ^ d := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  rw [hpow]
  have heq : x &&& BitVec.ofNat 16 (2 ^ d - 1) = BitVec.ofNat 16 (x.toNat % 2 ^ d) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
    simp only [hi, decide_true, Bool.true_and, Nat.testBit_mod_two_pow,
      Nat.testBit_two_pow_sub_one]
    by_cases hid : i < d
    · simp [hid, BitVec.getLsbD_eq_getElem hi]
      exact (BitVec.getLsbD_eq_getElem hi).symm.trans (by rw [BitVec.getLsbD])
    · simp [hid]
  rw [heq, BitVec.toNat_ofNat]
  have : x.toNat % 2 ^ d < 2 ^ 16 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos d)) (Nat.pow_le_pow_right (by decide) hd)
  exact Nat.mod_eq_of_lt this

theorem neonCompressUnsigned16_spec {d u : Nat}
    (hd : d = 4 ∨ d = 5 ∨ d = 10 ∨ d = 11) (hu : u < 3329) :
    (neonCompressUnsigned16 d (BitVec.ofNat 16 u)).toNat = compressCoeff d u ∧
    (neonCompressUnsigned16 d (BitVec.ofNat 16 u)).toNat < 2 ^ d := by
  have hd_le : d ≤ 11 := by omega
  have h2d_le : 2 ^ d ≤ 2048 := by
    rcases hd with rfl | rfl | rfl | rfl <;> decide
  have hpow : 1 <<< d = 2 ^ d := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  unfold neonCompressUnsigned16
  dsimp only
  let comp : BitVec 32 := ((BitVec.ofNat 16 u).zeroExtend 32 <<< d) + 1664#32
  have hcomp_nat : comp.toNat = u * 2 ^ d + 1664 := by
    have hmul_le : u * 2 ^ d ≤ 3328 * 2048 := Nat.mul_le_mul (by omega) h2d_le
    dsimp only [comp]
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq]
    have h16 : (1664#32 : BitVec 32).toNat = 1664 := rfl
    rw [h16, Nat.mod_eq_of_lt (by omega : u < 2 ^ 16),
      Nat.mod_eq_of_lt (by omega : u < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : u * 2 ^ d < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : u * 2 ^ d + 1664 < 2 ^ 32)]
  have hcomp_lt : comp.toNat ≤ 6817408 := by
    rw [hcomp_nat]
    have := Nat.mul_le_mul (by omega : u ≤ 3328) h2d_le
    omega
  have hqd_nat : (sqdmulh32 comp 10321340#32).toNat = (comp.toNat * 10321340) / 2 ^ 31 :=
    toNat_sqdmulh32_nonneg (by omega) (by decide)
  have hshr_nat : ((sqdmulh32 comp 10321340#32) >>> 4).toNat = comp.toNat / 3329 := by
    rw [BitVec.toNat_ushiftRight, hqd_nat, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
    rw [show (2 ^ 31 * 2 ^ 4 : Nat) = 34359738368 from rfl]
    have hq_le : comp.toNat / 3329 ≤ 2047 := by omega
    have hr_lt : comp.toNat % 3329 < 3329 := Nat.mod_lt _ (by decide)
    have hdm : 3329 * (comp.toNat / 3329) + comp.toNat % 3329 = comp.toNat :=
      Nat.div_add_mod comp.toNat 3329
    omega
  have htrunc_nat : (((sqdmulh32 comp 10321340#32) >>> 4).truncate 16).toNat = comp.toNat / 3329 := by
    rw [BitVec.toNat_setWidth, hshr_nat, Nat.mod_eq_of_lt (by omega)]
  have hres : ((((sqdmulh32 comp 10321340#32) >>> 4).truncate 16) &&&
      BitVec.ofNat 16 ((1 <<< d) - 1)).toNat = (comp.toNat / 3329) % 2 ^ d := by
    rw [toNat_and_mask16 _ (by omega), htrunc_nat]
  change ((((sqdmulh32 comp 10321340#32) >>> 4).truncate 16) &&&
      BitVec.ofNat 16 ((1 <<< d) - 1)).toNat = compressCoeff d u ∧ _
  rw [hres, hcomp_nat]
  unfold compressCoeff mlkemQ
  rw [Nat.mod_eq_of_lt hu, Nat.shiftLeft_eq, hpow]
  exact ⟨rfl, Nat.mod_lt _ (Nat.two_pow_pos d)⟩

/-- Exact soundness of NEON `compress_{4, 5, 10, 11}` for all signed `x ∈ [-3329, 3328]`. -/
theorem neonCompressLane16_spec {d : Nat} {x : BitVec 16}
    (hd : d = 4 ∨ d = 5 ∨ d = 10 ∨ d = 11)
    (hlo : -3329 ≤ x.toInt) (hhi : x.toInt < 3329) :
    (neonCompressLane16 d x).toNat = compressCoeff d (x.toInt % 3329).toNat ∧
    (neonCompressLane16 d x).toNat < 2 ^ d := by
  unfold neonCompressLane16
  obtain ⟨hu_eq, hu_lt, _⟩ := toUnsignedRep16_spec hlo hhi
  rw [hu_eq] at hu_lt
  have hbw : toUnsignedRep16 x = BitVec.ofNat 16 (x.toInt % 3329).toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [hu_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [hbw]
  exact neonCompressUnsigned16_spec hd hu_lt

theorem neonCompressLane16_of_mod {d : Nat} {x : BitVec 16} {c : Nat}
    (hd : d = 4 ∨ d = 5 ∨ d = 10 ∨ d = 11)
    (hlo : -3329 ≤ x.toInt) (hhi : x.toInt < 3329)
    (hmod : x.toInt % 3329 = (c : Int) % 3329) :
    (neonCompressLane16 d x).toNat = compressCoeff d c := by
  rw [(neonCompressLane16_spec hd hlo hhi).1, mod3329_eq_of_int_mod hmod, compressCoeff_mod]

private theorem array_getElem_eq_getD_nat (a : Array Nat) (i : Nat) (h : i < a.size) :
    a[i]'h = a.getD i 0 := by
  simp only [Array.getD, h, ↓reduceDIte]; rfl

set_option maxRecDepth 4096 in
/-- Bridge from `Spec.neonCompressSerialize4` to `Spec.compressAndEncode 4` for any `Poly16`
    with lanes in `[-3329, 3328]` representing `f : Poly`. -/
theorem neonCompressSerialize4_eq_compressAndEncode {re : Poly16} {f : Poly}
    (hb : ∀ i < 256, -3329 ≤ (re.getD i 0#16).toInt ∧ (re.getD i 0#16).toInt < 3329)
    (hr : PolyRepresents re f) (hf_size : f.size = 256) :
    neonCompressSerialize4 re = compressAndEncode 4 f := by
  unfold neonCompressSerialize4 compressAndEncode
  dsimp only
  apply congrArg (byteEncode 4)
  apply Array.ext
  · simp [hf_size]
  · intro i hi1 hi2
    have hi : i < 256 := by simp at hi1; exact hi1
    simp only [Array.getElem_ofFn, Array.getElem_map]
    have hdef : (let x := re.getD i 0#16
        let u16 := x + ((x.sshiftRight 15) &&& 3329#16)
        let u32 : BitVec 32 := u16.zeroExtend 32
        let comp := (u32 <<< 4) + 1664#32
        let qd := sqdmulh32 comp 10321340#32
        (((qd >>> 4).truncate 16) &&& 0x000f#16).toNat) =
        (neonCompressLane16 4 (re.getD i 0#16)).toNat := rfl
    rw [hdef, array_getElem_eq_getD_nat f i (by omega)]
    exact neonCompressLane16_of_mod (Or.inl rfl) (hb i hi).1 (hb i hi).2 (hr.2 i hi)

/-! ## 3. NEON `decompress_{1, 4, 5, 10, 11}` (`B20`, `B04`, `B06`) -/

/-- Exact 1-lane NEON `decompress_1` (`cmeq #0` + `bic 1665#16, mask`, matching `B20 +0x076c..+0x0778`). -/
@[expose] def neonDecompress1Lane16 (raw : BitVec 16) : BitVec 16 :=
  let bit := raw &&& 1#16
  let mask := if bit == 0#16 then 0xffff#16 else 0#16
  1665#16 &&& ~~~mask

/-- 8-lane NEON vector `decompress_1` matching `B20 +0x076c..+0x0778`. -/
@[expose] def neonDecompress1_8h (vn : BitVec 128) : BitVec 128 :=
  let bitVec := vn &&& dup8x16 1#16
  let mask := simdCmeqZero8h bitVec
  dup8x16 1665#16 &&& ~~~mask

@[simp] theorem lane16_neonDecompress1_8h (vn : BitVec 128) (i : Fin 8) :
    lane16 (neonDecompress1_8h vn) i = neonDecompress1Lane16 (lane16 vn i) := by
  unfold neonDecompress1_8h neonDecompress1Lane16
  simp only [lane16_and, lane16_not, lane16_simdCmeqZero8h, lane16_dup8x16]

theorem neonDecompress1Lane16_spec (raw : BitVec 16) :
    let b := (raw &&& 1#16).toNat
    neonDecompress1Lane16 raw = BitVec.ofNat 16 (decompressCoeff 1 b) ∧
    0 ≤ (neonDecompress1Lane16 raw).toInt ∧ (neonDecompress1Lane16 raw).toInt ≤ 1665 := by
  dsimp only
  have hcases : (raw &&& 1#16) = 0#16 ∨ (raw &&& 1#16) = 1#16 := by
    have hlt : (raw &&& 1#16).toNat < 2 := by
      rw [BitVec.toNat_and]; change raw.toNat &&& 1 < 2
      rw [Nat.and_one_is_mod]; omega
    rcases n_eq : (raw &&& 1#16).toNat with _ | _ | n <;> try omega
    · left; apply BitVec.eq_of_toNat_eq; exact n_eq
    · right; apply BitVec.eq_of_toNat_eq; exact n_eq
  rcases hcases with h | h <;> unfold neonDecompress1Lane16 <;> rw [h] <;> decide

/-- Exact 1-lane NEON `decompress_d` (`umlal · 3329` onto `2^(d-1)` + `ushr #d`, `B04`/`B06`). -/
@[expose] def neonDecompressLane16 (d : Nat) (y : BitVec 16) : BitVec 16 :=
  (((y.zeroExtend 32 * 3329#32) + BitVec.ofNat 32 (1 <<< (d - 1))) >>> d).truncate 16

@[expose] def checkDecompressAt (d : Nat) (y : Fin (2 ^ d)) : Bool :=
  let out := neonDecompressLane16 d (BitVec.ofNat 16 y.val)
  decide (out = BitVec.ofNat 16 (decompressCoeff d y.val)) &&
  decide (0 ≤ out.toInt ∧ out.toInt ≤ 3328) &&
  decide (decompressCoeff d y.val < mlkemQ)

/-- Exact soundness & canonical range `[0, 3328]` of NEON `decompress_{4, 5, 10, 11}`. -/
theorem neonDecompressLane16_spec {d : Nat} {y : BitVec 16}
    (hd : d = 4 ∨ d = 5 ∨ d = 10 ∨ d = 11) (hy : y.toNat < 2 ^ d) :
    neonDecompressLane16 d y = BitVec.ofNat 16 (decompressCoeff d y.toNat) ∧
    (0 ≤ (neonDecompressLane16 d y).toInt ∧ (neonDecompressLane16 d y).toInt ≤ 3328) ∧
    decompressCoeff d y.toNat < mlkemQ := by
  have hd_nz : (d == 0) = false := by rcases hd with rfl | rfl | rfl | rfl <;> rfl
  have h2d_le : 2 ^ d ≤ 2048 := by rcases hd with rfl | rfl | rfl | rfl <;> decide
  have h2d_eq : 2 ^ d = 2 * 2 ^ (d - 1) := by rcases hd with rfl | rfl | rfl | rfl <;> decide
  have hhalf_le : 2 ^ (d - 1) ≤ 1024 := by rcases hd with rfl | rfl | rfl | rfl <;> decide
  have hshl_half : 1 <<< (d - 1) = 2 ^ (d - 1) := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hdec : decompressCoeff d y.toNat = (y.toNat * 3329 + 2 ^ (d - 1)) / 2 ^ d := by
    unfold decompressCoeff mlkemQ
    rw [hd_nz]; simp only [Bool.false_eq_true, ↓reduceIte, hshl_half, Nat.shiftRight_eq_div_pow]
  have hdec_lt : decompressCoeff d y.toNat < 3329 := by
    rw [hdec]
    apply Nat.div_lt_of_lt_mul
    have hmul : y.toNat * 3329 ≤ (2 ^ d - 1) * 3329 := Nat.mul_le_mul_right 3329 (by omega)
    have h2d_pos : 1 ≤ 2 ^ d := Nat.two_pow_pos d
    have hexp : (2 ^ d - 1) * 3329 + 3329 = 2 ^ d * 3329 := by
      rw [Nat.sub_mul, Nat.one_mul, Nat.sub_add_cancel]
      exact Nat.le_mul_of_pos_left 3329 h2d_pos
    omega
  have hmul_le : y.toNat * 3329 ≤ 2048 * 3329 := Nat.mul_le_mul_right 3329 (by omega)
  have hout_nat : (neonDecompressLane16 d y).toNat = decompressCoeff d y.toNat := by
    unfold neonDecompressLane16
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_mul,
      BitVec.toNat_setWidth, hshl_half, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow]
    rw [Nat.mod_eq_of_lt (by omega : y.toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : 3329 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : y.toNat * 3329 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : 2 ^ (d - 1) < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : y.toNat * 3329 + 2 ^ (d - 1) < 2 ^ 32),
      ← hdec, Nat.mod_eq_of_lt (by omega : decompressCoeff d y.toNat < 2 ^ 16)]
  have heq : neonDecompressLane16 d y = BitVec.ofNat 16 (decompressCoeff d y.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [hout_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hmsb : (neonDecompressLane16 d y).msb = false := by
    rw [BitVec.msb_eq_decide, hout_nat]; exact decide_eq_false (by omega)
  have hint : (neonDecompressLane16 d y).toInt = (decompressCoeff d y.toNat : Int) := by
    rw [BitVec.toInt_eq_msb_cond, hmsb, hout_nat]; simp
  refine ⟨heq, ⟨by omega, by omega⟩, hdec_lt⟩

/-- Lifting `decompressCoeff d` (`d ∈ {1, 4, 5, 10, 11}`) over `byteDecodeRaw d bs` produces a
    `PolyBounded16 3328` `Poly16` representing `Spec.decodeAndDecompress d bs`. -/
theorem decodeAndDecompress_poly16_spec {d : Nat} (bs : List (BitVec 8))
    (hd : d = 1 ∨ d = 4 ∨ d = 5 ∨ d = 10 ∨ d = 11)
    (hraw_lt : ∀ i < 256, (byteDecodeRaw d bs).getD i 0 < 2 ^ d) :
    let out : Poly16 := (decodeAndDecompress d bs).map fun c => BitVec.ofNat 16 c
    PolyBounded16 3328 out ∧ PolyRepresents out (decodeAndDecompress d bs) := by
  dsimp only
  have hsize_dec : (decodeAndDecompress d bs).size = 256 := by
    simp [decodeAndDecompress, byteDecodeRaw]
  have hsize : ((decodeAndDecompress d bs).map fun c => BitVec.ofNat 16 c).size = 256 := by
    simp [hsize_dec]
  have hcoeff_lt : ∀ i < 256, (decodeAndDecompress d bs).getD i 0 < 3329 := by
    intro i hi
    have hy := hraw_lt i hi
    have hget : (decodeAndDecompress d bs).getD i 0 =
        decompressCoeff d ((byteDecodeRaw d bs).getD i 0) := by
      simp [decodeAndDecompress, byteDecodeRaw, Array.getD, hi]
    rw [hget]
    rcases hd with rfl | hd4
    · have hy2 : (byteDecodeRaw 1 bs).getD i 0 = 0 ∨ (byteDecodeRaw 1 bs).getD i 0 = 1 := by omega
      rcases hy2 with h | h <;> rw [h] <;> decide
    · have hbw : (BitVec.ofNat 16 ((byteDecodeRaw d bs).getD i 0)).toNat =
          (byteDecodeRaw d bs).getD i 0 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
        rcases hd4 with rfl | rfl | rfl | rfl <;> omega
      have hs := (neonDecompressLane16_spec hd4 (y := BitVec.ofNat 16 ((byteDecodeRaw d bs).getD i 0))
        (by rw [hbw]; exact hy)).2.2
      rw [hbw] at hs; exact hs
  refine ⟨⟨hsize, ?_⟩, ⟨hsize, ?_⟩⟩
  · intro i hi
    have hc := hcoeff_lt i hi
    have hmap : ((decodeAndDecompress d bs).map fun c => BitVec.ofNat 16 c).getD i 0#16 =
        BitVec.ofNat 16 ((decodeAndDecompress d bs).getD i 0) := by
      simp [Array.getD, hsize_dec, hi]
    rw [hmap, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  · intro i hi
    have hc := hcoeff_lt i hi
    have hmap : ((decodeAndDecompress d bs).map fun c => BitVec.ofNat 16 c).getD i 0#16 =
        BitVec.ofNat 16 ((decodeAndDecompress d bs).getD i 0) := by
      simp [Array.getD, hsize_dec, hi]
    rw [hmap, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hlt64 : 2 * ((decodeAndDecompress d bs).getD i 0) < 65536 := by omega
    omega

end LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Compress
