/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Proofs.F128.F128Pure
public import VerifiedLibraries.MuslRust.Proofs.F128.F128Cmp
public import VerifiedLibraries.MuslRust.Proofs.F128.F128Conv

public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
import ProofLib.Pure.Bytes

/-!
# Musl Floating-Point Scaling & Decomposition (`scalbn`, `scalbnl`, `frexpl`)

Placement-generic AtomSep machine-code proofs for:
- `scalbn` (`scalbnAtom`, `35` insns): `double` exponent scaling via `Arm64.fpMul64`.
- `scalbnl` (`scalbnlAtom` + `scalbnl_cst16_off{0,10}Atom`, `62` insns): `binary128` exponent
  scaling parameterized over `__multf3`.
- `frexpl` (`frexplAtom` + `cst16Atom`, `42` insns): `binary128` normalized mantissa and
  exponent decomposition parameterized over `__netf2` and `__multf3` (including 1-step self-call
  on subnormals).
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure

/-! ## 1. Pure Models -/

public section

/-- Biased `binary64` power of two `2^(biasedExp - 1023)` as raw IEEE-754 bits. -/
@[expose] def pow2F64Bits (biasedExp : BitVec 32) : BitVec 64 :=
  BitVec.zeroExtend 64 biasedExp <<< 52

/-- Biased `binary128` power of two `2^(biasedExp - 16383)` as raw IEEE-754 bits. -/
@[expose] def pow2F128Bits (biasedExp : BitVec 32) : BitVec 128 :=
  (BitVec.zeroExtend 64 (biasedExp.extractLsb' 0 16) <<< 48) ++ 0#64

/-- Pure model of musl `scalbn(double x, int n)` using `Arm64.fpMul64`. -/
@[expose] def scalbnF64Model (x : BitVec 64) (n : BitVec 32) : BitVec 64 :=
  if 1023 < n.toInt then
    let x1 := Arm64.fpMul64 x 0x7fe0000000000000#64
    if n.toInt ≤ 2046 then
      Arm64.fpMul64 x1 (pow2F64Bits n)
    else
      let x2 := Arm64.fpMul64 x1 0x7fe0000000000000#64
      let n2 := if n.toInt - 2046 ≤ 1023 then n - 2046#32 else 1023#32
      Arm64.fpMul64 x2 (pow2F64Bits (n2 + 1023#32))
  else if -1022 ≤ n.toInt then
    Arm64.fpMul64 x (pow2F64Bits (n + 1023#32))
  else
    let x1 := Arm64.fpMul64 x 0x0360000000000000#64
    if -1022 ≤ n.toInt + 969 then
      Arm64.fpMul64 x1 (pow2F64Bits (n + 1992#32))
    else
      let x2 := Arm64.fpMul64 x1 0x0360000000000000#64
      let n2 := if -1022 ≤ n.toInt + 1938 then n + 1938#32 else BitVec.ofInt 32 (-1022)
      Arm64.fpMul64 x2 (pow2F64Bits (n2 + 1023#32))

/-- Pure model of musl `scalbnl(long double x, int n)` parameterized by `mulFn` (`__multf3`). -/
@[expose] def scalbnlModel (mulFn : BitVec 128 → BitVec 128 → BitVec 128)
    (x : BitVec 128) (n : BitVec 32) : BitVec 128 :=
  let cPos : BitVec 128 := 0x7ffe000000000000#64 ++ 0#64
  let cNeg : BitVec 128 := 0x0072000000000000#64 ++ 0#64
  if 16383 < n.toInt then
    let x1 := mulFn x cPos
    let n1 := n - 16383#32
    if 16383 < n1.toInt then
      let x2 := mulFn x1 cPos
      let n2 := if (n - 32766#32).toInt ≤ 16383 then n - 32766#32 else 16383#32
      mulFn x2 (pow2F128Bits (n2 + 16383#32))
    else
      mulFn x1 (pow2F128Bits (n1 + 16383#32))
  else if -16382 ≤ n.toInt then
    mulFn x (pow2F128Bits (n + 16383#32))
  else
    let x1 := mulFn x cNeg
    let n1 := n + 16269#32
    if -16382 ≤ n1.toInt then
      mulFn x1 (pow2F128Bits (n1 + 16383#32))
    else
      let x2 := mulFn x1 cNeg
      let n2 := if -16382 ≤ (n + 32538#32).toInt then n + 32538#32 else BitVec.ofInt 32 (-16382)
      mulFn x2 (pow2F128Bits (n2 + 16383#32))

/-- Replace the 15-bit exponent field of a `binary128` value with `0x3ffe` (`0.5 ≤ |ret| < 1`). -/
@[expose] def f128SetExp3ffe (x : BitVec 128) : BitVec 128 :=
  let lo := x.extractLsb' 0 64
  let hi := x.extractLsb' 64 64
  ((hi &&& 0x8000ffffffffffff#64) ||| 0x3ffe000000000000#64) ++ lo

/-- Pure non-subnormal step of `frexpl(x, e)`: returns `(mant, newExpWord)` given old `*e`. -/
@[expose] def frexplNonSubModel (x : BitVec 128) (oldE : BitVec 32) : BitVec 128 × BitVec 32 :=
  let e := (f128Exp x).toNat
  if e == 0 then
    (x, 0#32)
  else if e == 0x7fff then
    (x, oldE)
  else
    (f128SetExp3ffe x, BitVec.ofNat 32 e - 16382#32)

/-- Pure model of `frexpl(x, e)` parameterized by `mulFn` (`__multf3`), assuming multiplying
    a nonzero subnormal by `2^120` produces a normal `binary128` value. -/
@[expose] def frexplModel (mulFn : BitVec 128 → BitVec 128 → BitVec 128)
    (x : BitVec 128) (oldE : BitVec 32) : BitVec 128 × BitVec 32 :=
  if (f128Exp x).toNat == 0 && !f128IsZero x then
    let x' := mulFn x (0x4077000000000000#64 ++ 0#64)
    let (m', e') := frexplNonSubModel x' oldE
    (m', e' - 120#32)
  else
    frexplNonSubModel x oldE

/-! ## 2. ABI Specifications -/

/-- `AbiSpec` for `scalbn(double x, int n) -> double`. -/
@[expose] def scalbnSpec : AbiSpec where
  stackNeed := 0
  pre _ := emp
  post rb0 rb1 :=
    ⌜rb1.simd.v0.extractLsb' 0 64 = scalbnF64Model (rb0.simd.v0.extractLsb' 0 64) (BitVec.truncate 32 rb0.x0)⌝

/-- `AbiSpec` for `scalbnl(long double x, int n) -> long double`. -/
@[expose] def scalbnlSpec (mulFn : BitVec 128 → BitVec 128 → BitVec 128) (mulStk : Nat) : AbiSpec where
  stackNeed := 48 + mulStk
  pre _ := emp
  post rb0 rb1 :=
    ⌜rb1.simd.v0 = scalbnlModel mulFn rb0.simd.v0 (BitVec.truncate 32 rb0.x0)⌝

/-- `AbiSpec` for `frexpl(long double x, int *e) -> long double`. -/
@[expose] def frexplSpec (mulFn : BitVec 128 → BitVec 128 → BitVec 128)
    (ePtr : BitVec 64) (oldE : BitVec 32) (mulStk : Nat) : AbiSpec where
  stackNeed := 96 + max cmpLeTf2Spec.stackNeed mulStk
  pre rb :=
    ⌜rb.x0 = ePtr ∧
      (((f128Exp rb.simd.v0).toNat = 0 ∧ f128IsZero rb.simd.v0 = false) →
        0 < (f128Exp (mulFn rb.simd.v0 (0x4077000000000000#64 ++ 0#64))).toNat ∧
        (f128Exp (mulFn rb.simd.v0 (0x4077000000000000#64 ++ 0#64))).toNat < 0x7fff)⌝ ∗
    ptsTo ePtr .full (leBytes32 oldE)
  post rb0 rb1 :=
    let res := frexplModel mulFn rb0.simd.v0 oldE
    ⌜rb1.simd.v0 = res.1⌝ ∗ ptsTo ePtr .full (leBytes32 res.2)

end

/-! ## 3. Bitvector & Constant Helpers -/

private theorem scalbnl_cst0_bytes :
    scalbnl_cst16_off0Atom.bytes = leBytes128 (0x7ffe000000000000#64 ++ 0#64) := by decide

private theorem scalbnl_cst10_bytes :
    scalbnl_cst16_off10Atom.bytes = leBytes128 (0x0072000000000000#64 ++ 0#64) := by decide

private theorem frexpl_cst_bytes :
    cst16Atom.bytes = leBytes128 (0x4077000000000000#64 ++ 0#64) := by decide

private theorem leBytes32_len_fm (v : BitVec 32) : (leBytes32 v).length = 4 := by
  simp [leBytes32]

private theorem extract64_setWidth128_fm (x : BitVec 64) :
    (BitVec.setWidth 128 x).extractLsb' 0 64 = x := by
  apply BitVec.eq_of_toNat_eq; rw [toNat_lo64]
  simp only [BitVec.toNat_setWidth]
  have hlt := x.isLt; omega

private theorem setWidth64_eq_extract_fm (v : BitVec 128) :
    BitVec.setWidth 64 v = v.extractLsb' 0 64 := by
  apply BitVec.eq_of_toNat_eq; rw [toNat_lo64]; simp [BitVec.toNat_setWidth]

private theorem evalFp2Op64_mul_eq (a b : BitVec 64) :
    Arm64.evalFp2Op64 0#4 a b = Arm64.fpMul64 a b := rfl

private theorem word64_leBytes128_lo (x : BitVec 128) :
    word64OfBytesLE (leBytes128 x) 0 = x.extractLsb' 0 64 := by
  have h := lane64_word128OfBytesLE (leBytes128 x) 0 (i := 0) (by decide)
  rw [word128OfBytesLE_leBytes128] at h
  simp only [lane64, Nat.mul_zero, Nat.add_zero] at h
  exact h.symm

private theorem word64_leBytes128_hi (x : BitVec 128) :
    word64OfBytesLE (leBytes128 x) 8 = x.extractLsb' 64 64 := by
  have h := lane64_word128OfBytesLE (leBytes128 x) 0 (i := 1) (by decide)
  rw [word128OfBytesLE_leBytes128] at h
  simp only [lane64, Nat.mul_one, Nat.zero_add] at h
  exact h.symm

private theorem split_ptsToUninit_48_frexp (base : BitVec 64) :
    ptsToUninit base 48 ⊢
      ptsToUninit base 16 ∗ ptsToUninit (base + 16#64) 8 ∗
      ptsToUninit (base + 24#64) 8 ∗ ptsToUninit (base + 32#64) 16 := by
  have h1 := ptsToUninit_split base 16 32 (by decide)
  have h2 := ptsToUninit_split (base + 16#64) 8 24 (by decide)
  have h3 := ptsToUninit_split (base + 24#64) 8 16 (by decide)
  have ha1 : base + 16#64 + BitVec.ofNat 64 8 = base + 24#64 := by bv_omega
  have ha2 : base + 24#64 + BitVec.ofNat 64 8 = base + 32#64 := by bv_omega
  rw [ha1] at h2; rw [ha2] at h3
  rw [h1, h2, h3]; exact Entails.rfl

private theorem split_ptsToUninit_48_scalbnl (base : BitVec 64) :
    ptsToUninit base 48 ⊢
      ptsToUninit base 16 ∗ ptsToUninit (base + 16#64) 16 ∗
      ptsToUninit (base + 32#64) 8 ∗ ptsToUninit (base + 40#64) 8 := by
  have h1 := ptsToUninit_split base 16 32 (by decide)
  have h2 := ptsToUninit_split (base + 16#64) 16 16 (by decide)
  have h3 := ptsToUninit_split (base + 32#64) 8 8 (by decide)
  have ha1 : base + 16#64 + BitVec.ofNat 64 16 = base + 32#64 := by bv_omega
  have ha2 : base + 32#64 + BitVec.ofNat 64 8 = base + 40#64 := by bv_omega
  rw [ha1] at h2; rw [ha2] at h3
  rw [h1, h2, h3]; exact Entails.rfl

private theorem sle_eq_decide_32 (a b : BitVec 32) :
    a.sle b = decide (a.toInt ≤ b.toInt) := by
  simp [BitVec.sle]

private theorem addPState_lt_1022 (a : BitVec 32) :
    ConditionHolds CondCode.LT (addPState a 1022#32) = decide (a.toInt < -1022) := by
  rw [conditionHolds_LT_addPState]
  have h1 : (1022#32 == BitVec.intMin 32) = false := by decide
  rw [h1, Bool.false_or]; simp [BitVec.slt]

private theorem addPState_ge_1022 (a : BitVec 32) :
    ConditionHolds CondCode.GE (addPState a 1022#32) = decide (-1022 ≤ a.toInt) := by
  rw [conditionHolds_GE_addPState]
  have h1 : (1022#32 != BitVec.intMin 32) = true := by decide
  rw [h1, Bool.true_and]; simp [BitVec.sle]

private theorem add_toInt_noOv_32 (a c : BitVec 32)
    (hNoOv : -2147483648 ≤ a.toInt + c.toInt ∧ a.toInt + c.toInt < 2147483648) :
    (a + c).toInt = a.toInt + c.toInt := by
  have ha := a.isLt; have hc := c.isLt
  simp only [BitVec.toInt_eq_toNat_cond, BitVec.toNat_add] at hNoOv ⊢
  split at hNoOv <;> split at hNoOv <;> split <;> omega

private theorem sub_toInt_noOv_32 (a c : BitVec 32)
    (hNoOv : -2147483648 ≤ a.toInt - c.toInt ∧ a.toInt - c.toInt < 2147483648) :
    (a - c).toInt = a.toInt - c.toInt := by
  have ha := a.isLt; have hc := c.isLt
  simp only [BitVec.toInt_eq_toNat_cond, BitVec.toNat_sub] at hNoOv ⊢
  split at hNoOv <;> split at hNoOv <;> split <;> omega

private theorem scalbnl_pack_pow2 (k : BitVec 32) :
    ((0x3fff000000000000#64 &&& ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 16 - 1) <<< 48)) |||
      ((BitVec.zeroExtend 64 k &&& BitVec.ofNat 64 (Nat.shiftLeft 1 16 - 1)) <<< 48)) =
      (BitVec.zeroExtend 64 (k.extractLsb' 0 16) <<< 48) := by
  have hm0 : (0x3fff000000000000#64 &&& ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 16 - 1) <<< 48)) = 0#64 := by decide
  rw [hm0, BitVec.zero_or]
  have hm16 : ∀ i : Fin 64, (BitVec.ofNat 64 (Nat.shiftLeft 1 16 - 1)).getLsbD i.val = decide (i.val < 16) := by decide
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases h48 : 48 ≤ i
  · have hlt16 : i - 48 < 16 := by omega
    simp only [BitVec.getLsbD_shiftLeft, hi, show ¬ (i < 48) by omega, decide_true, decide_false,
      Bool.not_false, Bool.true_and, BitVec.getLsbD_and, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_extractLsb', hm16 ⟨i - 48, by omega⟩, hlt16, show i - 48 < 64 by omega,
      Nat.zero_add, Bool.and_true]
  · simp [show i < 48 by omega]

private theorem f128_pack_3ffe (hi lo : BitVec 64) :
    let w0 : BitVec 32 := (BitVec.truncate 32 (hi >>> 48) &&& 0xffff8000#32) ||| 0x3ffe#32
    let hi' := (hi &&& ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 16 - 1) <<< 48)) |||
      ((BitVec.zeroExtend 64 w0 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 16 - 1)) <<< 48)
    (hi' ++ lo) = f128SetExp3ffe (hi ++ lo) := by
  intro w0 hi'
  dsimp only [f128SetExp3ffe]
  have hlo : (hi ++ lo).extractLsb' 0 64 = lo := by
    apply BitVec.eq_of_toNat_eq; rw [toNat_lo64, toNat_append64]
    have := lo.isLt; omega
  have hhi : (hi ++ lo).extractLsb' 64 64 = hi := by
    apply BitVec.eq_of_toNat_eq; rw [toNat_hi64, toNat_append64]
    have := lo.isLt; omega
  rw [hlo, hhi]
  congr 1
  have hmNot : ∀ i : Fin 64, (~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 16 - 1) <<< 48)).getLsbD i.val = decide (i.val < 48) := by decide
  have hm16 : ∀ i : Fin 64, (BitVec.ofNat 64 (Nat.shiftLeft 1 16 - 1)).getLsbD i.val = decide (i.val < 16) := by decide
  have hmKeep : ∀ i : Fin 64, (0x8000ffffffffffff#64 : BitVec 64).getLsbD i.val = decide (i.val < 48 ∨ i.val = 63) := by decide
  have hm3ffe64 : ∀ i : Fin 64, (0x3ffe000000000000#64 : BitVec 64).getLsbD i.val =
      decide (48 < i.val ∧ i.val < 62) := by decide
  have hm3ffe32 : ∀ i : Fin 32, (0x3ffe#32 : BitVec 32).getLsbD i.val =
      decide (0 < i.val ∧ i.val < 14) := by decide
  have hmSign32 : ∀ i : Fin 32, (0xffff8000#32 : BitVec 32).getLsbD i.val = decide (15 ≤ i.val) := by decide
  apply BitVec.eq_of_getLsbD_eq; intro i hi_lt
  by_cases h48 : i < 48
  · simp only [hi', BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
      hmNot ⟨i, hi_lt⟩, hmKeep ⟨i, hi_lt⟩, hm3ffe64 ⟨i, hi_lt⟩,
      h48, show ¬ (48 < i ∧ i < 62) by omega, true_or,
      decide_true, decide_false, Bool.and_true, Bool.and_false, Bool.false_and, Bool.or_false, Bool.not_true]
  · by_cases h63 : i = 63
    · subst h63
      simp only [hi', w0, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
        BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
        hmNot ⟨63, by omega⟩, hm16 ⟨15, by omega⟩, hmKeep ⟨63, by omega⟩, hm3ffe64 ⟨63, by omega⟩,
        hmSign32 ⟨15, by omega⟩, hm3ffe32 ⟨15, by omega⟩]
      cases hi.getLsbD 63 <;> simp
    · by_cases h48e : i = 48
      · subst h48e
        simp only [hi', w0, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
          BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth,
          hmNot ⟨48, by omega⟩, hm16 ⟨0, by omega⟩, hmKeep ⟨48, by omega⟩,
          hm3ffe64 ⟨48, by omega⟩, hmSign32 ⟨0, by omega⟩, hm3ffe32 ⟨0, by omega⟩]
        simp
      · by_cases h62 : i = 62
        · subst h62
          simp only [hi', w0, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
            BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth,
            hmNot ⟨62, by omega⟩, hm16 ⟨14, by omega⟩, hmKeep ⟨62, by omega⟩,
            hm3ffe64 ⟨62, by omega⟩, hmSign32 ⟨14, by omega⟩, hm3ffe32 ⟨14, by omega⟩]
          simp
        · have hmid1 : 48 < i ∧ i < 62 := by omega
          have hmid2 : 0 < i - 48 ∧ i - 48 < 14 := by omega
          simp only [hi', w0, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
            BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth,
            hmNot ⟨i, hi_lt⟩, hm16 ⟨i - 48, by omega⟩, hmKeep ⟨i, hi_lt⟩, hm3ffe64 ⟨i, hi_lt⟩,
            hmSign32 ⟨i - 48, by omega⟩, hm3ffe32 ⟨i - 48, by omega⟩,
            h48, hi_lt, h63, hmid1, hmid2, show i - 48 < 16 by omega,
            show i - 48 < 64 by omega, show i - 48 < 32 by omega, show ¬ (15 ≤ i - 48) by omega,
            decide_true, decide_false, Bool.not_false, Bool.and_true, Bool.and_false,
            Bool.true_and, Bool.false_or, or_self]

private theorem f128_ubfx_exp (hi lo : BitVec 64) :
    (BitVec.truncate 32 ((hi >>> 48) &&& 0x7fff#64)).toNat = (f128Exp (hi ++ lo)).toNat := by
  rw [toNat_f128Exp, toNat_append64]
  simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]
  have h7fff : (0x7fff#64 : BitVec 64).toNat = 2 ^ 15 - 1 := by decide
  rw [h7fff, Nat.and_two_pow_sub_one_eq_mod]
  have hlo : lo.toNat < 2 ^ 64 := lo.isLt
  have h112 : (hi.toNat * 2 ^ 64 + lo.toNat) / 2 ^ 112 = hi.toNat / 2 ^ 48 := by omega
  rw [h112]
  have hmod : hi.toNat / 2 ^ 48 % 2 ^ 15 < 2 ^ 32 := by omega
  exact Nat.mod_eq_of_lt hmod

private theorem mask15_eq_7fff : BitVec.ofNat 64 (Nat.shiftLeft 1 15 - 1) = 0x7fff#64 := by decide

private theorem cmp_le_zero_of_isZero (x : BitVec 128) (hz : f128IsZero x = true) :
    f128CmpLe x 0#128 = 0#32 := by
  have hz0 : f128IsZero 0#128 = true := by decide
  have hn0 : f128IsNaN 0#128 = false := by decide
  have hnx : f128IsNaN x = false := by
    have h0 : f128Abs x = 0#128 := beq_iff_eq.mp hz
    have h1 : (f128Abs x).toNat = 0 := by rw [h0]; rfl
    rw [toNat_and_mask127] at h1
    have hexp0 : (f128Exp x).toNat = 0 := by rw [toNat_f128Exp]; omega
    simp only [f128IsNaN]
    have : (f128Exp x == 0x7fff#15) = false := beq_false_of_ne (fun h => by
      have := congrArg BitVec.toNat h; rw [hexp0] at this; exact absurd this (by decide))
    simp [this]
  simp [f128CmpLe, hnx, hn0, hz, hz0]

private theorem cmp_le_zero_ne_of_subnormal (x : BitVec 128)
    (he0 : (f128Exp x).toNat = 0) (hz : f128IsZero x = false) :
    f128CmpLe x 0#128 ≠ 0#32 := by
  intro h0
  have hz0 : f128IsZero 0#128 = true := by decide
  have hn0 : f128IsNaN 0#128 = false := by decide
  have hnx : f128IsNaN x = false := by
    simp only [f128IsNaN]
    have : (f128Exp x == 0x7fff#15) = false := beq_false_of_ne (fun h => by
      have := congrArg BitVec.toNat h; rw [he0] at this; exact absurd this (by decide))
    simp [this]
  have hne0 : (x == 0#128) = false := beq_false_of_ne (fun hx => by
    subst hx; exact absurd (by decide : f128IsZero 0#128 = true) (by rw [hz]; decide))
  simp only [f128CmpLe, hnx, hn0, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
    hz, hz0, hne0] at h0
  cases hlt : f128Lt x 0#128 <;> simp [hlt] at h0

/-! ## 4. Machine-Code Proof: `scalbn` -/

private theorem scalbn_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr scalbnAtom.id)
      (CodeAtomLoaded scalbnAtom pl) scalbnSpec := by
  intro rb0 cap hsp hcap
  dsimp only [scalbnSpec] at hcap ⊢
  let n := BitVec.truncate 32 rb0.x0
  have hnLo : -2147483648 ≤ n.toInt := BitVec.le_toInt (x := n)
  have hnHi : n.toInt < 2147483648 := BitVec.toInt_lt (x := n)
  sym_steps
  sym_branch hle1023
  · -- Branch taken (`b.le 0x38`): `n.toInt ≤ 1023`
    have hLe1 : n.toInt ≤ 1023 := by
      rw [sle_eq_decide_32] at hle1023
      have hc : (BitVec.truncate 32 1023#64).toInt = 1023 := by decide
      have := of_decide_eq_true hle1023; dsimp only [n]; omega
    sym_steps
    sym_branch hltM1022
    · -- Branch taken (`b.lt 0x54`): `n.toInt < -1022`
      have hLt : n.toInt < -1022 := by
        have h := addPState_lt_1022 n
        have : ConditionHolds CondCode.LT (addPState n 1022#32) = true := hltM1022
        rw [this] at h; exact of_decide_eq_true h.symm
      sym_steps
      sym_branch hlt2
      · -- Branch taken (`b.lt 0x74`): `n.toInt + 969 < -1022`
        have h969c : (BitVec.truncate 32 969#64).toInt = 969 := by decide
        have h969 : (n + BitVec.truncate 32 969#64).toInt = n.toInt + 969 := by
          rw [add_toInt_noOv_32 n _ (by omega), h969c]
        have hLt2 : n.toInt + 969 < -1022 := by
          have h := addPState_lt_1022 (n + BitVec.truncate 32 969#64)
          have : ConditionHolds CondCode.LT (addPState (n + BitVec.truncate 32 969#64) 1022#32) = true := hlt2
          rw [this] at h; have := of_decide_eq_true h.symm; omega
        sym_steps
        sym_ret
        · have h1938c : (BitVec.truncate 32 1938#64).toInt = 1938 := by decide
          have h1938 : (n + BitVec.truncate 32 1938#64).toInt = n.toInt + 1938 := by
            rw [add_toInt_noOv_32 n _ (by omega), h1938c]
          have hneMin : (¬ (1022#32 : BitVec 32) = BitVec.intMin 32) = True := by decide
          have hm1022c : (4294966274#32 : BitVec 32).toInt = -1022 := by decide
          have h1938eq : BitVec.setWidth 32 rb0.x0 + 1938#32 = n + BitVec.truncate 32 1938#64 := rfl
          have hsleCond : ((4294966274#32 : BitVec 32).sle (BitVec.setWidth 32 rb0.x0 + 1938#32)) =
              decide (-1022 ≤ n.toInt + 1938) := by
            rw [sle_eq_decide_32, hm1022c, h1938eq, h1938]
          have h1023f : ¬ (1023 < (BitVec.setWidth 32 rb0.x0).toInt) := by dsimp only [n, BitVec.truncate] at hLe1; omega
          have hm1022f : ¬ (-1022 ≤ (BitVec.setWidth 32 rb0.x0).toInt) := by dsimp only [n, BitVec.truncate] at hLt; omega
          have hm969f : ¬ (-1022 ≤ (BitVec.setWidth 32 rb0.x0).toInt + 969) := by dsimp only [n, BitVec.truncate] at hLt2; omega
          simp only [scalbnF64Model, h1023f, hm1022f, hm969f, ↓reduceIte, pow2F64Bits,
            extract64_setWidth128_fm, evalFp2Op64_mul_eq, setWidth64_eq_extract_fm, hneMin, true_and, hsleCond]
          by_cases h : -1022 ≤ n.toInt + 1938
          · have h' : -1022 ≤ (BitVec.setWidth 32 rb0.x0).toInt + 1938 := h
            have hsw : BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 rb0.x0 + 1938#32)) =
                BitVec.setWidth 32 rb0.x0 + 1938#32 := BitVec.setWidth_setWidth_of_le _ (by omega)
            simp only [h, h', decide_true, ↓reduceIte, BitVec.zeroExtend, hsw]
          · have h' : ¬ (-1022 ≤ (BitVec.setWidth 32 rb0.x0).toInt + 1938) := h
            have hm1022bv : BitVec.setWidth 32 (4294966274#64 : BitVec 64) = BitVec.ofInt 32 (-1022) := by decide
            simp only [h, h', decide_false, Bool.false_eq_true, ↓reduceIte, hm1022bv, BitVec.zeroExtend]
      · -- Fallthrough: `-1022 ≤ n.toInt + 969`
        have h969c : (BitVec.truncate 32 969#64).toInt = 969 := by decide
        have h969 : (n + BitVec.truncate 32 969#64).toInt = n.toInt + 969 := by
          rw [add_toInt_noOv_32 n _ (by omega), h969c]
        have hGe2 : -1022 ≤ n.toInt + 969 := by
          have h := addPState_lt_1022 (n + BitVec.truncate 32 969#64)
          have : ConditionHolds CondCode.LT (addPState (n + BitVec.truncate 32 969#64) 1022#32) = false := hlt2
          rw [this] at h; have := of_decide_eq_false h.symm; omega
        sym_steps
        sym_ret
        · dsimp only [n, BitVec.truncate] at hLe1 hLt hGe2
          simp only [scalbnF64Model, show ¬ (1023 < (BitVec.setWidth 32 rb0.x0).toInt) by omega,
            show ¬ (-1022 ≤ (BitVec.setWidth 32 rb0.x0).toInt) by omega, hGe2, ↓reduceIte,
            pow2F64Bits, extract64_setWidth128_fm, evalFp2Op64_mul_eq,
            setWidth64_eq_extract_fm, BitVec.zeroExtend]
    · -- Fallthrough: `-1022 ≤ n.toInt ≤ 1023`
      have hGe : -1022 ≤ n.toInt := by
        have h := addPState_lt_1022 n
        have : ConditionHolds CondCode.LT (addPState n 1022#32) = false := hltM1022
        rw [this] at h; have := of_decide_eq_false h.symm; omega
      sym_steps
      sym_ret
      · dsimp only [n, BitVec.truncate] at hLe1 hGe
        simp only [scalbnF64Model, show ¬ (1023 < (BitVec.setWidth 32 rb0.x0).toInt) by omega,
          hGe, ↓reduceIte, pow2F64Bits,
          extract64_setWidth128_fm, evalFp2Op64_mul_eq, setWidth64_eq_extract_fm, BitVec.zeroExtend]
  · -- Fallthrough: `1023 < n.toInt`
    have hGt1 : 1023 < n.toInt := by
      rw [sle_eq_decide_32] at hle1023
      have hc : (BitVec.truncate 32 1023#64).toInt = 1023 := by decide
      have := of_decide_eq_false hle1023; dsimp only [n]; omega
    sym_steps
    sym_branch hle2046
    · -- Branch taken (`b.le 0x44`): `1023 < n.toInt ≤ 2046`
      have hLe2 : n.toInt ≤ 2046 := by
        rw [sle_eq_decide_32] at hle2046
        have hc : (BitVec.truncate 32 2046#64).toInt = 2046 := by decide
        have := of_decide_eq_true hle2046; dsimp only [n]; omega
      sym_steps
      sym_ret
      · dsimp only [n, BitVec.truncate] at hGt1 hLe2
        simp only [scalbnF64Model, hGt1, hLe2, ↓reduceIte, pow2F64Bits,
          extract64_setWidth128_fm, evalFp2Op64_mul_eq, setWidth64_eq_extract_fm, BitVec.zeroExtend]
        have hsh : rb0.x0 <<< 52 = BitVec.setWidth 64 (BitVec.setWidth 32 rb0.x0) <<< 52 := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          by_cases h52 : i < 52
          · simp [h52]
          · simp [hi, show ¬ (i < 52) by omega, show i - 52 < 32 by omega, show i - 52 < 64 by omega]
        rw [hsh]
    · -- Fallthrough: `2046 < n.toInt`
      have hGt2 : 2046 < n.toInt := by
        rw [sle_eq_decide_32] at hle2046
        have hc : (BitVec.truncate 32 2046#64).toInt = 2046 := by decide
        have := of_decide_eq_false hle2046; dsimp only [n]; omega
      sym_steps
      sym_ret
      · have h2046c : (BitVec.truncate 32 2046#64).toInt = 2046 := by decide
        have h1023c : (1023#32 : BitVec 32).toInt = 1023 := by decide
        have hsub : (n - BitVec.truncate 32 2046#64).toInt = n.toInt - 2046 := by
          rw [sub_toInt_noOv_32 n _ (by omega), h2046c]
        have hsubEq : BitVec.setWidth 32 rb0.x0 - 2046#32 = n - BitVec.truncate 32 2046#64 := rfl
        have hsle : (BitVec.setWidth 32 rb0.x0 - 2046#32).sle 1023#32 = decide (n.toInt - 2046 ≤ 1023) := by
          rw [sle_eq_decide_32, hsubEq, hsub, h1023c]
        have hsw : ∀ v : BitVec 32, BitVec.setWidth 32 (BitVec.setWidth 64 v) = v :=
          fun v => BitVec.setWidth_setWidth_of_le v (by omega)
        dsimp only [n, BitVec.truncate] at hGt1 hGt2
        simp only [scalbnF64Model, hGt1, show ¬ ((BitVec.setWidth 32 rb0.x0).toInt ≤ 2046) by omega, ↓reduceIte,
          pow2F64Bits, extract64_setWidth128_fm, evalFp2Op64_mul_eq, setWidth64_eq_extract_fm, BitVec.zeroExtend]
        by_cases h : (BitVec.setWidth 32 rb0.x0).toInt - 2046 ≤ 1023
        · have hsle' : (BitVec.setWidth 32 rb0.x0 - 2046#32).sle 1023#32 = true := by
            rw [hsle]; exact decide_eq_true h
          simp only [h, hsle', ↓reduceIte, hsw]
        · have hsle' : (BitVec.setWidth 32 rb0.x0 - 2046#32).sle 1023#32 = false := by
            rw [hsle]; exact decide_eq_false h
          simp only [h, hsle', Bool.false_eq_true, ↓reduceIte]; rfl

/-! ## 5. Machine-Code Proof: `scalbnl` -/

private def ScalbnlTailSaved (rb0 rb : MachineRegs) : Prop :=
  rb.x22 = rb0.x22 ∧ rb.x23 = rb0.x23 ∧ rb.x24 = rb0.x24 ∧ rb.x25 = rb0.x25 ∧
  rb.x26 = rb0.x26 ∧ rb.x27 = rb0.x27 ∧ rb.x28 = rb0.x28 ∧
  rb.simd.v8.truncate 64 = rb0.simd.v8.truncate 64 ∧
  rb.simd.v9.truncate 64 = rb0.simd.v9.truncate 64 ∧
  rb.simd.v10.truncate 64 = rb0.simd.v10.truncate 64 ∧
  rb.simd.v11.truncate 64 = rb0.simd.v11.truncate 64 ∧
  rb.simd.v12.truncate 64 = rb0.simd.v12.truncate 64 ∧
  rb.simd.v13.truncate 64 = rb0.simd.v13.truncate 64 ∧
  rb.simd.v14.truncate 64 = rb0.simd.v14.truncate 64 ∧
  rb.simd.v15.truncate 64 = rb0.simd.v15.truncate 64

private theorem scalbnl_tail_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxMul : SepProp} [SepPersistent ctxMul]
    (mulFn : BitVec 128 → BitVec 128 → BitVec 128) (mulStk : Nat)
    (hVen3 : pl.veneerAt scalbnlAtom.id 132 = none)
    (hMul : AbiCallOk onExit (pl.symAddr "__multf3") ctxMul (f128BinOpSpec mulFn mulStk))
    (rb0 rb : MachineRegs) (cap : Nat) (xCur : BitVec 128) (nCur : BitVec 32)
    (hsp : rb.sp = rb0.sp - 48#64) (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bound : 48 ≤ rb0.sp.toNat) (hcap : 48 + mulStk ≤ cap)
    (hSaved : ScalbnlTailSaved rb0 rb)
    (hx19 : BitVec.truncate 32 rb.x19 = nCur) (hv2 : rb.simd.v2 = xCur) :
    Reaches onExit (pl.atomAddr scalbnlAtom.id + 100#64)
      (CodeAtomLoaded scalbnlAtom pl ∗ ctxMul ∗ regsOwn rb ∗
        StackBelow (rb0.sp - 48#64) (cap - 48) ∗
        ptsTo (rb0.sp - 48#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (rb0.sp - 48#64 + 16#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
        ptsTo (rb0.sp - 48#64 + 32#64) .full (leBytes64 rb0.x21) ∗
        ptsToUninit (rb0.sp - 48#64 + 40#64) 8)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp cap ∗
        ⌜rb'.simd.v0 = mulFn xCur (pow2F128Bits (nCur + 16383#32))⌝) := by
  obtain ⟨h22, h23, h24, h25, h26, h27, h28, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩ := hSaved
  sym_steps
  have h16383 : BitVec.truncate 32 16383#64 = 16383#32 := by decide
  have hv1eq : ((if (BitfieldOp.BFM == BitfieldOp.UBFM && decide True) = true then
      BitVec.zeroExtend 64 (BitVec.truncate 32 rb.x19 + BitVec.truncate 32 16383#64) <<< 48
    else
      4611404543450677248#64 &&& ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 16 - 1) <<< 48) |||
        (BitVec.zeroExtend 64 (BitVec.truncate 32 rb.x19 + BitVec.truncate 32 16383#64) &&&
            BitVec.ofNat 64 (Nat.shiftLeft 1 16 - 1)) <<<
          48) ++
      BitVec.truncate 64 0#128) = pow2F128Bits (nCur + 16383#32) := by
    rw [hx19, h16383]
    dsimp only [pow2F128Bits]
    have hpack := scalbnl_pack_pow2 (nCur + 16383#32)
    simpa [BitVec.truncate, BitVec.zeroExtend, bf_bfm_ne_ubfm] using congrArg (· ++ 0#64) hpack
  rw [hsp, BitVec.or_self, hv2, hv1eq]
  sym_call hMul
  have hd8 := hcs.d8_eq.trans hv8; have hd9 := hcs.d9_eq.trans hv9
  have hd10 := hcs.d10_eq.trans hv10; have hd11 := hcs.d11_eq.trans hv11
  have hd12 := hcs.d12_eq.trans hv12; have hd13 := hcs.d13_eq.trans hv13
  have hd14 := hcs.d14_eq.trans hv14; have hd15 := hcs.d15_eq.trans hv15
  sym_steps
  sym_stack_free
  sym_ret

private theorem scalbnl_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxMul : SepProp} [SepPersistent ctxMul]
    (mulFn : BitVec 128 → BitVec 128 → BitVec 128) (mulStk : Nat)
    (hVen1 : pl.veneerAt scalbnlAtom.id 48 = none)
    (hVen2 : pl.veneerAt scalbnlAtom.id 84 = none)
    (hVen3 : pl.veneerAt scalbnlAtom.id 132 = none)
    (hVen4 : pl.veneerAt scalbnlAtom.id 192 = none)
    (hVen5 : pl.veneerAt scalbnlAtom.id 228 = none)
    (hMul : AbiCallOk onExit (pl.symAddr "__multf3") ctxMul (f128BinOpSpec mulFn mulStk)) :
    AbiCallOk onExit (pl.atomAddr scalbnlAtom.id)
      (CodeAtomLoaded scalbnlAtom pl ∗
        RODataAtomLoaded scalbnl_cst16_off0Atom pl ∗
        RODataAtomLoaded scalbnl_cst16_off10Atom pl ∗
        ctxMul)
      (scalbnlSpec mulFn mulStk) := by
  intro rb0 cap hsp hcap
  dsimp only [scalbnlSpec] at hcap ⊢
  have hcap48 : 48 ≤ cap := by omega
  let x := rb0.simd.v0
  let n := BitVec.truncate 32 rb0.x0
  have hro0 : RODataAtomLoaded scalbnl_cst16_off0Atom pl ⊢
      ptsTo (pl.atomAddr scalbnl_cst16_off0Atom.id) .discarded (leBytes128 (0x7ffe000000000000#64 ++ 0#64)) := by
    rw [← scalbnl_cst0_bytes]; exact roDataAtomLoaded_noRelocs rfl rfl
  have hro10 : RODataAtomLoaded scalbnl_cst16_off10Atom pl ⊢
      ptsTo (pl.atomAddr scalbnl_cst16_off10Atom.id) .discarded (leBytes128 (0x0072000000000000#64 ++ 0#64)) := by
    rw [← scalbnl_cst10_bytes]; exact roDataAtomLoaded_noRelocs rfl rfl
  sym_stack_alloc 48
  refine Reaches.mono_pre
    (P' := (ptsToUninit (rb0.sp - 48#64) 16 ∗ ptsToUninit (rb0.sp - 48#64 + 16#64) 16 ∗
            ptsToUninit (rb0.sp - 48#64 + 32#64) 8 ∗ ptsToUninit (rb0.sp - 48#64 + 40#64) 8) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono (split_ptsToUninit_48_scalbnl (rb0.sp - 48#64)) Entails.rfl)) ?_
  sym_steps
  sym_branch hle1
  · -- Branch taken (`b.le 0x98`): `n.toInt ≤ 16383`
    have hLe1 : n.toInt ≤ 16383 := by
      rw [sle_eq_decide_32] at hle1
      have hc : (BitVec.truncate 32 16383#64).toInt = 16383 := by decide
      have := of_decide_eq_true hle1; dsimp only [n]; omega
    sym_steps
    sym_branch hge1
    · -- Branch taken (`b.ge 0x64`): `-16382 ≤ n.toInt ≤ 16383`
      have hGe1 : -16382 ≤ n.toInt := by
        rw [sle_eq_decide_32] at hge1
        have hc : (BitVec.truncate 32 18446744073709535234#64).toInt = -16382 := by decide
        have := of_decide_eq_true hge1; dsimp only [n]; omega
      refine Reaches.conseq (by sep_cancel) (fun pc' => ?_)
        (Reaches.frame (R := RODataAtomLoaded scalbnl_cst16_off0Atom pl ∗ RODataAtomLoaded scalbnl_cst16_off10Atom pl)
          (scalbnl_tail_ok onExit pl mulFn mulStk hVen3 hMul rb0 _ cap x n ?_ hsp hsp_bound hcap ?_ ?_ ?_))
      · dsimp only [n] at hLe1 hGe1
        simp only [scalbnlModel, x, n, show ¬ (16383 < (BitVec.truncate 32 rb0.x0).toInt) by omega,
          hGe1, ↓reduceIte]
        sep_cancel
      · rfl
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · simp [n, BitVec.truncate, BitVec.zeroExtend]
      · exact BitVec.or_self
    · -- Fallthrough: `n.toInt < -16382`
      have hLt1 : n.toInt < -16382 := by
        rw [sle_eq_decide_32] at hge1
        have hc : (BitVec.truncate 32 18446744073709535234#64).toInt = -16382 := by decide
        have := of_decide_eq_false hge1; dsimp only [n]; omega
      refine Reaches.mono_pre
        (entails_add_from_pers (C := RODataAtomLoaded scalbnl_cst16_off10Atom pl) (by sep_perm) hro10) ?_
      sym_steps
      sym_call hMul
      have hcs1 := hcs
      refine Reaches.mono_pre
        (P' := ⌜rb_ret.simd.v0 = mulFn rb0.simd.v0 (word128OfBytesLE (leBytes128 (0x0072000000000000#64 ++ 0#64)) 0)⌝ ∗ _)
        (by sep_perm) (Reaches.pure_left fun hmul1 => ?_)
      have hmul1' : rb_ret.simd.v0 = mulFn x (0x0072000000000000#64 ++ 0#64) := by
        simpa [x] using hmul1
      sym_steps
      sym_branch hge2
      · -- Branch taken (`b.ge 0x64`): `-16382 ≤ (n + 16269).toInt`
        have hGe2 : -16382 ≤ (n + 16269#32).toInt := by
          rw [sle_eq_decide_32] at hge2
          have hc : (BitVec.truncate 32 18446744073709535234#64).toInt = -16382 := by decide
          have hc2 : BitVec.truncate 32 16269#64 = 16269#32 := by decide
          have := of_decide_eq_true hge2; rw [hc, hc2] at this; exact this
        refine Reaches.conseq (by sep_cancel) (fun pc' => ?_)
          (Reaches.frame (R := RODataAtomLoaded scalbnl_cst16_off0Atom pl ∗ RODataAtomLoaded scalbnl_cst16_off10Atom pl ∗
              ptsTo (pl.atomAddr scalbnl_cst16_off10Atom.id) .discarded (leBytes128 (0x0072000000000000#64 ++ 0#64)))
            (scalbnl_tail_ok onExit pl mulFn mulStk hVen3 hMul rb0 _ cap
              (mulFn x (0x0072000000000000#64 ++ 0#64)) (n + 16269#32) ?_ hsp hsp_bound hcap ?_ ?_ ?_))
        · dsimp only [n] at hLe1 hLt1 hGe2
          simp only [scalbnlModel, x, n, show ¬ (16383 < (BitVec.truncate 32 rb0.x0).toInt) by omega,
            show ¬ (-16382 ≤ (BitVec.truncate 32 rb0.x0).toInt) by omega, hGe2, ↓reduceIte]
          sep_cancel
        · rfl
        · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            hcs1.d8_eq, hcs1.d9_eq, hcs1.d10_eq, hcs1.d11_eq, hcs1.d12_eq, hcs1.d13_eq, hcs1.d14_eq, hcs1.d15_eq⟩
        · simp [n, BitVec.truncate, BitVec.zeroExtend]
        · dsimp only; rw [BitVec.or_self, hmul1']
      · -- Fallthrough: `(n + 16269).toInt < -16382`
        have hLt2 : (n + 16269#32).toInt < -16382 := by
          rw [sle_eq_decide_32] at hge2
          have hc : (BitVec.truncate 32 18446744073709535234#64).toInt = -16382 := by decide
          have hc2 : BitVec.truncate 32 16269#64 = 16269#32 := by decide
          have := of_decide_eq_false hge2; rw [hc, hc2] at this; exact (Int.not_le.mp this)
        sym_steps
        rw [hmul1']
        sym_call hMul
        have hcs2 := hcs
        refine Reaches.mono_pre
          (P' := ⌜rb_ret.simd.v0 = mulFn (mulFn x (0x0072000000000000#64 ++ 0#64)) (word128OfBytesLE (leBytes128 (0x0072000000000000#64 ++ 0#64)) 0)⌝ ∗ _)
          (by sep_perm) (Reaches.pure_left fun hmul2 => ?_)
        have hmul2' : rb_ret.simd.v0 = mulFn (mulFn x (0x0072000000000000#64 ++ 0#64)) (0x0072000000000000#64 ++ 0#64) := by
          simpa using hmul2
        sym_steps
        let n2 := if -16382 ≤ (n + 32538#32).toInt then n + 32538#32 else BitVec.ofInt 32 (-16382)
        have hcsel : BitVec.truncate 32
            (if (BitVec.truncate 32 18446744073709535234#64).sle
                (BitVec.truncate 32
                    (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x0)) +
                  BitVec.truncate 32 32538#64) = true
              then BitVec.zeroExtend 64
                (BitVec.truncate 32
                    (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x0)) +
                  BitVec.truncate 32 32538#64)
              else BitVec.zeroExtend 64 (BitVec.truncate 32 18446744073709535234#64)) = n2 := by
          have hor : BitVec.truncate 32
              (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x0)) = n := by
            simp [n, BitVec.truncate, BitVec.zeroExtend]
          have h32538 : BitVec.truncate 32 32538#64 = 32538#32 := by decide
          rw [hor, h32538, sle_eq_decide_32]
          have hc : (BitVec.truncate 32 18446744073709535234#64).toInt = -16382 := by decide
          have hbv : BitVec.truncate 32 18446744073709535234#64 = BitVec.ofInt 32 (-16382) := by decide
          have hsw : ∀ v : BitVec 32, BitVec.setWidth 32 (BitVec.setWidth 64 v) = v :=
            fun v => BitVec.setWidth_setWidth_of_le v (by omega)
          rw [hc]
          by_cases h : -16382 ≤ (n + 32538#32).toInt
          · simp only [n2, h, decide_true, ↓reduceIte, BitVec.truncate, BitVec.zeroExtend, hsw]
          · simp only [n2, h, hbv, decide_false, Bool.false_eq_true, ↓reduceIte, BitVec.truncate, BitVec.zeroExtend, hsw]
        have h16383 : BitVec.truncate 32 16383#64 = 16383#32 := by decide
        have hv1eq : ((if (BitfieldOp.BFM == BitfieldOp.UBFM && decide True) = true then
            BitVec.zeroExtend 64 (n2 + 16383#32) <<< 48
          else
            4611404543450677248#64 &&& ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 16 - 1) <<< 48) |||
              (BitVec.zeroExtend 64 (n2 + 16383#32) &&& BitVec.ofNat 64 (Nat.shiftLeft 1 16 - 1)) <<< 48) ++
            BitVec.truncate 64 0#128) = pow2F128Bits (n2 + 16383#32) := by
          dsimp only [pow2F128Bits]
          have hpack := scalbnl_pack_pow2 (n2 + 16383#32)
          simpa [BitVec.truncate, BitVec.zeroExtend, bf_bfm_ne_ubfm] using congrArg (· ++ 0#64) hpack
        rw [hcsel, h16383, hv1eq, BitVec.or_self, BitVec.or_self, hmul2']
        sym_call hMul
        have hd8 := hcs.d8_eq.trans (hcs2.d8_eq.trans hcs1.d8_eq)
        have hd9 := hcs.d9_eq.trans (hcs2.d9_eq.trans hcs1.d9_eq)
        have hd10 := hcs.d10_eq.trans (hcs2.d10_eq.trans hcs1.d10_eq)
        have hd11 := hcs.d11_eq.trans (hcs2.d11_eq.trans hcs1.d11_eq)
        have hd12 := hcs.d12_eq.trans (hcs2.d12_eq.trans hcs1.d12_eq)
        have hd13 := hcs.d13_eq.trans (hcs2.d13_eq.trans hcs1.d13_eq)
        have hd14 := hcs.d14_eq.trans (hcs2.d14_eq.trans hcs1.d14_eq)
        have hd15 := hcs.d15_eq.trans (hcs2.d15_eq.trans hcs1.d15_eq)
        sym_steps
        sym_stack_free
        sym_ret
        · dsimp only [n] at hLe1 hLt1 hLt2
          have hc10 : (32088147345014784#64 ++ 0#64 : BitVec 128) = 591921841872970349652476581531090944#128 := by decide
          simp only [scalbnlModel, hc10, show ¬ (16383 < (BitVec.truncate 32 rb0.x0).toInt) by omega,
            show ¬ (-16382 ≤ (BitVec.truncate 32 rb0.x0).toInt) by omega,
            show ¬ (-16382 ≤ (BitVec.truncate 32 rb0.x0 + 16269#32).toInt) by omega, ↓reduceIte]
          exact hpure
  · -- Fallthrough: `16383 < n.toInt`
    have hGt1 : 16383 < n.toInt := by
      rw [sle_eq_decide_32] at hle1
      have hc : (BitVec.truncate 32 16383#64).toInt = 16383 := by decide
      have := of_decide_eq_false hle1; dsimp only [n]; omega
    refine Reaches.mono_pre
      (entails_add_from_pers (C := RODataAtomLoaded scalbnl_cst16_off0Atom pl) (by sep_perm) hro0) ?_
    sym_steps
    sym_call hMul
    have hcs1 := hcs
    refine Reaches.mono_pre
      (P' := ⌜rb_ret.simd.v0 = mulFn rb0.simd.v0 (word128OfBytesLE (leBytes128 (0x7ffe000000000000#64 ++ 0#64)) 0)⌝ ∗ _)
      (by sep_perm) (Reaches.pure_left fun hmul1 => ?_)
    have hmul1' : rb_ret.simd.v0 = mulFn x (0x7ffe000000000000#64 ++ 0#64) := by
      simpa [x] using hmul1
    sym_steps
    have haddM : n + BitVec.truncate 32 18446744073709535233#64 = n - 16383#32 := by bv_omega
    sym_branch hle2
    · -- Branch taken (`b.le 0x64`): `(n - 16383).toInt ≤ 16383`
      have hLe2 : (n - 16383#32).toInt ≤ 16383 := by
        rw [sle_eq_decide_32] at hle2
        have hc : (BitVec.truncate 32 16383#64).toInt = 16383 := by decide
        have := of_decide_eq_true hle2; rw [hc] at this
        simpa [n, haddM] using this
      refine Reaches.conseq (by sep_cancel) (fun pc' => ?_)
        (Reaches.frame (R := RODataAtomLoaded scalbnl_cst16_off0Atom pl ∗ RODataAtomLoaded scalbnl_cst16_off10Atom pl ∗
            ptsTo (pl.atomAddr scalbnl_cst16_off0Atom.id) .discarded (leBytes128 (0x7ffe000000000000#64 ++ 0#64)))
          (scalbnl_tail_ok onExit pl mulFn mulStk hVen3 hMul rb0 _ cap
            (mulFn x (0x7ffe000000000000#64 ++ 0#64)) (n - 16383#32) ?_ hsp hsp_bound hcap ?_ ?_ ?_))
      · dsimp only [n] at hGt1 hLe2
        simp only [scalbnlModel, x, n, hGt1,
          show ¬ (16383 < (BitVec.truncate 32 rb0.x0 - 16383#32).toInt) by omega, ↓reduceIte]
        sep_cancel
      · rfl
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          hcs1.d8_eq, hcs1.d9_eq, hcs1.d10_eq, hcs1.d11_eq, hcs1.d12_eq, hcs1.d13_eq, hcs1.d14_eq, hcs1.d15_eq⟩
      · simp [n, BitVec.truncate, BitVec.zeroExtend]
      · dsimp only; rw [BitVec.or_self, hmul1']
    · -- Fallthrough: `16383 < (n - 16383).toInt`
      have hGt2 : 16383 < (n - 16383#32).toInt := by
        rw [sle_eq_decide_32] at hle2
        have hc : (BitVec.truncate 32 16383#64).toInt = 16383 := by decide
        have := of_decide_eq_false hle2; rw [hc] at this
        exact Int.not_le.mp (by simpa [n, haddM] using this)
      sym_steps
      rw [hmul1']
      sym_call hMul
      have hcs2 := hcs
      refine Reaches.mono_pre
        (P' := ⌜rb_ret.simd.v0 = mulFn (mulFn x (0x7ffe000000000000#64 ++ 0#64)) (word128OfBytesLE (leBytes128 (0x7ffe000000000000#64 ++ 0#64)) 0)⌝ ∗ _)
        (by sep_perm) (Reaches.pure_left fun hmul2 => ?_)
      have hmul2' : rb_ret.simd.v0 = mulFn (mulFn x (0x7ffe000000000000#64 ++ 0#64)) (0x7ffe000000000000#64 ++ 0#64) := by
        simpa using hmul2
      sym_steps
      let n2 := if (n - 32766#32).toInt ≤ 16383 then n - 32766#32 else 16383#32
      have haddSub : n + BitVec.truncate 32 18446744073709518850#64 = n - 32766#32 := by bv_omega
      have hcsel : BitVec.truncate 32
          (if (BitVec.truncate 32
                (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x0)) +
              BitVec.truncate 32 18446744073709518850#64).sle (BitVec.truncate 32 16383#64) = true
            then BitVec.zeroExtend 64
              (BitVec.truncate 32
                  (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x0)) +
                BitVec.truncate 32 18446744073709518850#64)
            else BitVec.zeroExtend 64 (BitVec.truncate 32 16383#64)) = n2 := by
        have hor : BitVec.truncate 32
            (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x0)) = n := by
          simp [n, BitVec.truncate, BitVec.zeroExtend]
        rw [hor, haddSub, sle_eq_decide_32]
        have hc : (BitVec.truncate 32 16383#64).toInt = 16383 := by decide
        have hbv : BitVec.truncate 32 16383#64 = 16383#32 := by decide
        have hsw : ∀ v : BitVec 32, BitVec.setWidth 32 (BitVec.setWidth 64 v) = v :=
          fun v => BitVec.setWidth_setWidth_of_le v (by omega)
        rw [hc]
        by_cases h : (n - 32766#32).toInt ≤ 16383
        · simp only [n2, h, decide_true, ↓reduceIte, BitVec.truncate, BitVec.zeroExtend, hsw]
        · simp only [n2, h, hbv, decide_false, Bool.false_eq_true, ↓reduceIte, BitVec.truncate, BitVec.zeroExtend, hsw]
      have h16383 : BitVec.truncate 32 16383#64 = 16383#32 := by decide
      have hv1eq : ((if (BitfieldOp.BFM == BitfieldOp.UBFM && decide True) = true then
          BitVec.zeroExtend 64 (n2 + 16383#32) <<< 48
        else
          4611404543450677248#64 &&& ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 16 - 1) <<< 48) |||
            (BitVec.zeroExtend 64 (n2 + 16383#32) &&& BitVec.ofNat 64 (Nat.shiftLeft 1 16 - 1)) <<< 48) ++
          BitVec.truncate 64 0#128) = pow2F128Bits (n2 + 16383#32) := by
        dsimp only [pow2F128Bits]
        have hpack := scalbnl_pack_pow2 (n2 + 16383#32)
        simpa [BitVec.truncate, BitVec.zeroExtend, bf_bfm_ne_ubfm] using congrArg (· ++ 0#64) hpack
      rw [hcsel, h16383, hv1eq, BitVec.or_self, BitVec.or_self, hmul2']
      sym_call hMul
      have hd8 := hcs.d8_eq.trans (hcs2.d8_eq.trans hcs1.d8_eq)
      have hd9 := hcs.d9_eq.trans (hcs2.d9_eq.trans hcs1.d9_eq)
      have hd10 := hcs.d10_eq.trans (hcs2.d10_eq.trans hcs1.d10_eq)
      have hd11 := hcs.d11_eq.trans (hcs2.d11_eq.trans hcs1.d11_eq)
      have hd12 := hcs.d12_eq.trans (hcs2.d12_eq.trans hcs1.d12_eq)
      have hd13 := hcs.d13_eq.trans (hcs2.d13_eq.trans hcs1.d13_eq)
      have hd14 := hcs.d14_eq.trans (hcs2.d14_eq.trans hcs1.d14_eq)
      have hd15 := hcs.d15_eq.trans (hcs2.d15_eq.trans hcs1.d15_eq)
      sym_steps
      sym_stack_free
      sym_ret
      · dsimp only [n] at hGt1 hGt2
        have hc0 : (9222809086901354496#64 ++ 0#64 : BitVec 128) = 170130798866752162076430242723225665536#128 := by decide
        simp only [scalbnlModel, hc0, hGt1, hGt2, ↓reduceIte]
        exact hpure

/-! ## 6. Machine-Code Proof: `frexpl` -/

/-- Non-subnormal (`exp ≠ 0` or `x == 0`) fast-path specification for `frexpl`,
    used both directly and as the callee contract for the 1-step subnormal self-call. -/
private theorem frexpl_nonsub_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxNe : SepProp} [SepPersistent ctxNe]
    (ePtr : BitVec 64) (oldE : BitVec 32)
    (hVenNe : pl.veneerAt frexplAtom.id 104 = none)
    (hNe : AbiCallOk onExit (pl.symAddr "__netf2") ctxNe cmpLeTf2Spec) :
    AbiCallOk onExit (pl.atomAddr frexplAtom.id)
      (CodeAtomLoaded frexplAtom pl ∗ ctxNe)
      { stackNeed := 48 + cmpLeTf2Spec.stackNeed,
        pre := fun rb =>
          ⌜rb.x0 = ePtr ∧ ((f128Exp rb.simd.v0).toNat ≠ 0 ∨ f128IsZero rb.simd.v0 = true)⌝ ∗
          ptsTo ePtr .full (leBytes32 oldE),
        post := fun rb0 rb1 =>
          let res := frexplNonSubModel rb0.simd.v0 oldE
          ⌜rb1.simd.v0 = res.1⌝ ∗ ptsTo ePtr .full (leBytes32 res.2) } := by
  intro rb0 cap hsp hcap
  dsimp only [cmpLeTf2Spec] at hcap ⊢
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = ePtr ∧ ((f128Exp rb0.simd.v0).toNat ≠ 0 ∨ f128IsZero rb0.simd.v0 = true)⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hNonSub⟩ => ?_)
  have hcap48 : 48 ≤ cap := by omega
  let x := rb0.simd.v0
  let lo := x.extractLsb' 0 64
  let hi := x.extractLsb' 64 64
  have hxEq : x = hi ++ lo := by
    apply BitVec.eq_of_toNat_eq; rw [toNat_append64, toNat_hi64, toNat_lo64]; omega
  sym_stack_alloc 48
  rw [← hx0]
  refine Reaches.mono_pre
    (P' := (ptsToUninit (rb0.sp - 48#64) 16 ∗ ptsToUninit (rb0.sp - 48#64 + 16#64) 8 ∗
            ptsToUninit (rb0.sp - 48#64 + 24#64) 8 ∗ ptsToUninit (rb0.sp - 48#64 + 32#64) 16) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono (split_ptsToUninit_48_frexp (rb0.sp - 48#64)) Entails.rfl)) ?_
  sym_steps
  rw [mask15_eq_7fff, bf_ubfm_eq_ubfm]
  have hexpEq : (BitVec.truncate 32 ((hi >>> 48) &&& 0x7fff#64)).toNat = (f128Exp x).toNat := by
    rw [hxEq]; exact f128_ubfx_exp hi lo
  sym_branch hcbz
  · -- Branch taken (`cbz w1, 0x64`): `exp == 0` → must be `±0.0`
    have hExp0 : (f128Exp x).toNat = 0 := by
      rw [← hexpEq]
      have h0 : BitVec.truncate 32 ((hi >>> 48) &&& 0x7fff#64) = 0#32 := beq_iff_eq.mp (by simpa [x, hi] using hcbz)
      rw [h0]; rfl
    have hZero : f128IsZero x = true := by
      rcases hNonSub with hne | hz
      · exact absurd hExp0 hne
      · exact hz
    sym_steps
    sym_call hNe
    have hcmp0 : f128CmpLe x 0#128 = 0#32 := cmp_le_zero_of_isZero x hZero
    refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = BitVec.zeroExtend 64 (f128CmpLe rb0.simd.v0 0#128)⌝ ∗ _)
      (by sep_perm) (Reaches.pure_left fun hne => ?_)
    sym_branch hne0
    · simp_all [x, BitVec.truncate, BitVec.zeroExtend]
    · sym_steps
      sym_stack_free
      sym_ret
      · simp [frexplNonSubModel, hExp0, x]
      · dsimp only [x] at hExp0
        simp only [frexplNonSubModel, hExp0, beq_self_eq_true, ↓reduceIte]
        exact Entails.trans (by sep_cancel) (bupd_intro _)
  · -- Fallthrough: `exp ≠ 0`
    have hExpNe0 : (f128Exp x).toNat ≠ 0 := by
      intro h0
      have h0bv : (BitVec.truncate 32 (BitVec.extractLsb' 64 64 rb0.simd.v0 >>> 48 &&& 32767#64) == 0#32) = true :=
        beq_iff_eq.mpr (by apply BitVec.eq_of_toNat_eq; exact (by simpa [x, hi, h0] using hexpEq))
      rw [h0bv] at hcbz; exact absurd hcbz (by decide)
    sym_steps
    sym_branch heqInf
    · -- Branch taken (`b.eq 0x58`): `exp == 0x7fff` (Inf/NaN)
      have hExpInf : (f128Exp x).toNat = 0x7fff := by
        rw [← hexpEq]
        have h1 : BitVec.truncate 32 ((hi >>> 48) &&& 0x7fff#64) = 0x7fff#32 :=
          beq_iff_eq.mp (by simpa [x, hi] using heqInf)
        rw [h1]; decide
      sym_steps
      sym_stack_free
      sym_ret
      · simp [frexplNonSubModel, hExpInf, x]
      · dsimp only [x] at hExpInf
        simp only [frexplNonSubModel, hExpInf, show (0x7fff == 0) = false by decide,
          Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
        exact Entails.trans (by sep_cancel) (bupd_intro _)
    · -- Fallthrough: Normal (`0 < exp < 0x7fff`)
      have hExpNeInf : (f128Exp x).toNat ≠ 0x7fff := by
        intro h1
        have h1bv : (BitVec.truncate 32 (BitVec.extractLsb' 64 64 rb0.simd.v0 >>> 48 &&& 32767#64) ==
            BitVec.truncate 32 32767#64) = true :=
          beq_iff_eq.mpr (by apply BitVec.eq_of_toNat_eq; exact (by simpa [x, hi, h1] using hexpEq))
        rw [h1bv] at heqInf; exact absurd heqInf (by decide)
      sym_steps
      sym_stack_free
      sym_ret
      · have hne0 : ((f128Exp rb0.simd.v0).toNat == 0) = false := beq_false_of_ne hExpNe0
        have hneInf : ((f128Exp rb0.simd.v0).toNat == 0x7fff) = false := beq_false_of_ne hExpNeInf
        dsimp only [frexplNonSubModel]
        rw [hne0, hneInf]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hpack := f128_pack_3ffe hi lo
        rw [← hxEq] at hpack
        simpa [x, hi, lo, word64_leBytes128_lo, word64_leBytes128_hi, bf_bfm_ne_ubfm,
          BitVec.truncate, BitVec.zeroExtend] using hpack
      · have hne0 : ((f128Exp rb0.simd.v0).toNat == 0) = false := beq_false_of_ne hExpNe0
        have hneInf : ((f128Exp rb0.simd.v0).toNat == 0x7fff) = false := beq_false_of_ne hExpNeInf
        dsimp only [frexplNonSubModel]
        rw [hne0, hneInf]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hsub : BitVec.truncate 32 (BitVec.extractLsb' 64 64 rb0.simd.v0 >>> 48 &&& 32767#64) +
            BitVec.truncate 32 18446744073709535234#64 =
            BitVec.ofNat 32 (f128Exp rb0.simd.v0).toNat - 16382#32 := by
          have hbv : BitVec.truncate 32 (BitVec.extractLsb' 64 64 rb0.simd.v0 >>> 48 &&& 32767#64) =
              BitVec.ofNat 32 (f128Exp rb0.simd.v0).toNat := by
            apply BitVec.eq_of_toNat_eq; rw [hexpEq, BitVec.toNat_ofNat]
            exact (Nat.mod_eq_of_lt (Nat.lt_trans (f128Exp rb0.simd.v0).isLt (by decide))).symm
          rw [hbv]; bv_omega
        rw [hsub]; exact Entails.trans (by sep_cancel) (bupd_intro _)

private theorem frexpl_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxNe ctxMul : SepProp} [SepPersistent ctxNe] [SepPersistent ctxMul]
    (mulFn : BitVec 128 → BitVec 128 → BitVec 128)
    (ePtr : BitVec 64) (oldE : BitVec 32) (mulStk : Nat)
    (hVenNe : pl.veneerAt frexplAtom.id 104 = none)
    (hVenMul : pl.veneerAt frexplAtom.id 140 = none)
    (hNe : AbiCallOk onExit (pl.symAddr "__netf2") ctxNe cmpLeTf2Spec)
    (hMul : AbiCallOk onExit (pl.symAddr "__multf3") ctxMul (f128BinOpSpec mulFn mulStk)) :
    AbiCallOk onExit (pl.atomAddr frexplAtom.id)
      (CodeAtomLoaded frexplAtom pl ∗
        RODataAtomLoaded cst16Atom pl ∗
        ctxNe ∗ ctxMul)
      (frexplSpec mulFn ePtr oldE mulStk) := by
  intro rb0 cap hsp hcap
  dsimp only [frexplSpec, cmpLeTf2Spec] at hcap ⊢
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = ePtr ∧
      (((f128Exp rb0.simd.v0).toNat = 0 ∧ f128IsZero rb0.simd.v0 = false) →
        0 < (f128Exp (mulFn rb0.simd.v0 (0x4077000000000000#64 ++ 0#64))).toNat ∧
        (f128Exp (mulFn rb0.simd.v0 (0x4077000000000000#64 ++ 0#64))).toNat < 0x7fff)⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hSubNorm⟩ => ?_)
  by_cases hSub : (f128Exp rb0.simd.v0).toNat = 0 ∧ f128IsZero rb0.simd.v0 = false
  · -- Subnormal case: multiply by `2^120`, self-call `frexpl` (hits normal path), subtract 120 from `*e`.
    have hcap48 : 48 ≤ cap := by omega
    let x := rb0.simd.v0
    let lo := x.extractLsb' 0 64
    let hi := x.extractLsb' 64 64
    have hxEq : x = hi ++ lo := by
      apply BitVec.eq_of_toNat_eq; rw [toNat_append64, toNat_hi64, toNat_lo64]; omega
    have hro : RODataAtomLoaded cst16Atom pl ⊢
        ptsTo (pl.atomAddr cst16Atom.id) .discarded (leBytes128 (0x4077000000000000#64 ++ 0#64)) := by
      rw [← frexpl_cst_bytes]; exact roDataAtomLoaded_noRelocs rfl rfl
    sym_stack_alloc 48
    rw [← hx0]
    refine Reaches.mono_pre
      (P' := (ptsToUninit (rb0.sp - 48#64) 16 ∗ ptsToUninit (rb0.sp - 48#64 + 16#64) 8 ∗
              ptsToUninit (rb0.sp - 48#64 + 24#64) 8 ∗ ptsToUninit (rb0.sp - 48#64 + 32#64) 16) ∗ _)
      (Entails.trans (by sep_perm) (sepConj_mono (split_ptsToUninit_48_frexp (rb0.sp - 48#64)) Entails.rfl)) ?_
    have hexp0 : BitVec.truncate 32 ((hi >>> 48) &&& 0x7fff#64) = 0#32 := by
      apply BitVec.eq_of_toNat_eq
      have := f128_ubfx_exp hi lo; rw [← hxEq] at this; rw [this, hSub.1]; rfl
    sym_steps
    rw [mask15_eq_7fff, bf_ubfm_eq_ubfm]
    have hcbzT : (BitVec.truncate 32 (BitVec.extractLsb' 64 64 rb0.simd.v0 >>> 48 &&& 32767#64) == 0#32) = true := by
      exact beq_iff_eq.mpr hexp0
    sym_branch hcbzSub
    · sym_steps
      sym_call hNe
      have hcs1 := hcs
      have hcmpNe : f128CmpLe x 0#128 ≠ 0#32 :=
        cmp_le_zero_ne_of_subnormal x hSub.1 hSub.2
      refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = BitVec.zeroExtend 64 (f128CmpLe rb0.simd.v0 0#128)⌝ ∗ _)
        (by sep_perm) (Reaches.pure_left fun hne => ?_)
      sym_branch hneSub
      · refine Reaches.mono_pre
          (entails_add_from_pers (C := RODataAtomLoaded cst16Atom pl) (by sep_perm) hro) ?_
        sym_steps
        sym_call hMul
        have hcs2 := hcs
        refine Reaches.mono_pre
          (P' := ⌜rb_ret.simd.v0 = mulFn rb0.simd.v0 85688475056400260353638780921119244288#128⌝ ∗ _)
          (by sep_perm) (Reaches.pure_left fun hmul => ?_)
        have hSelf := frexpl_nonsub_atom_ok onExit pl rb0.x0 oldE hVenNe hNe
        have ⟨hNormPos, _⟩ := hSubNorm hSub
        sym_steps
        rw [BitVec.add_zero]
        have hspSub : (rb0.sp - 48#64).toNat % 16 = 0 := by
          have h48 : (48#64 : BitVec 64).toNat = 48 := by decide
          rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, h48]; exact hsp_bound), h48]; omega
        have hcapSub : 48 + cmpLeTf2Spec.stackNeed ≤ cap - 48 := by
          dsimp only [cmpLeTf2Spec]
          have hle : 64 ≤ max 64 mulStk := Nat.le_max_left _ _
          omega
        have hNormDisj : (f128Exp rb_ret.simd.v0).toNat ≠ 0 ∨ f128IsZero rb_ret.simd.v0 = true :=
          Or.inl (by rw [hmul]; exact Nat.ne_of_gt hNormPos)
        refine Reaches.bind
          (Reaches.conseq (by dsimp only [AbiSpec.pre]; sep_cancel) (fun _ => Entails.rfl)
            (Reaches.frame (R := ptsTo (pl.atomAddr cst16Atom.id) .discarded (leBytes128 (0x4077000000000000#64 ++ 0#64)) ∗
              RODataAtomLoaded cst16Atom pl ∗ ctxMul ∗
              ptsTo (rb0.sp - 48#64 + 32#64) .full (leBytes128 rb0.simd.v0) ∗
              ptsTo (rb0.sp - 48#64 + 16#64) .full (leBytes64 rb0.x19) ∗
              ptsTo (rb0.sp - 48#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
              ptsToUninit (rb0.sp - 48#64 + 24#64) 8 ∗
              CodeAtomLoaded frexplAtom pl) (hSelf _ (cap - 48) ?_ hcapSub))) ?_
        · exact hspSub
        · intro pc'
          dsimp only [AbiSpec.post]
          refine Reaches.mono_pre (P' := ⌜pc' = pl.atomAddr frexplAtom.id + 152#64⌝ ∗ _) (by sep_perm)
            (Reaches.pure_left fun hpc' => ?_)
          rw [hpc', sepExists_sepConj_left]
          refine Reaches.mono_pre (sepConj_elim_right _ _) (Reaches.exists_left fun rb2 => ?_)
          rw [sepConj_assoc]
          refine Reaches.pure_left fun hcs3 => ?_
          refine Reaches.mono_pre (P' := ⌜rb2.simd.v0 = (frexplNonSubModel rb_ret.simd.v0 oldE).1⌝ ∗ _) (by sep_perm)
            (Reaches.pure_left fun hv02 => ?_)
          have hd8 := hcs3.d8_eq.trans (hcs2.d8_eq.trans hcs1.d8_eq)
          have hd9 := hcs3.d9_eq.trans (hcs2.d9_eq.trans hcs1.d9_eq)
          have hd10 := hcs3.d10_eq.trans (hcs2.d10_eq.trans hcs1.d10_eq)
          have hd11 := hcs3.d11_eq.trans (hcs2.d11_eq.trans hcs1.d11_eq)
          have hd12 := hcs3.d12_eq.trans (hcs2.d12_eq.trans hcs1.d12_eq)
          have hd13 := hcs3.d13_eq.trans (hcs2.d13_eq.trans hcs1.d13_eq)
          have hd14 := hcs3.d14_eq.trans (hcs2.d14_eq.trans hcs1.d14_eq)
          have hd15 := hcs3.d15_eq.trans (hcs2.d15_eq.trans hcs1.d15_eq)
          have hsp2 : rb2.sp = rb0.sp - 48#64 := hcs3.sp_eq
          have hx19_2 : rb2.x19 = rb0.x0 := hcs3.x19_eq
          have hx20_2 : rb2.x20 = rb0.x20 := hcs3.x20_eq
          have hx21_2 : rb2.x21 = rb0.x21 := hcs3.x21_eq
          have hx22_2 : rb2.x22 = rb0.x22 := hcs3.x22_eq
          have hx23_2 : rb2.x23 = rb0.x23 := hcs3.x23_eq
          have hx24_2 : rb2.x24 = rb0.x24 := hcs3.x24_eq
          have hx25_2 : rb2.x25 = rb0.x25 := hcs3.x25_eq
          have hx26_2 : rb2.x26 = rb0.x26 := hcs3.x26_eq
          have hx27_2 : rb2.x27 = rb0.x27 := hcs3.x27_eq
          have hx28_2 : rb2.x28 = rb0.x28 := hcs3.x28_eq
          have hlenE : (leBytes32 (frexplNonSubModel rb_ret.simd.v0 oldE).2).length = 4 :=
            leBytes32_len_fm _
          sym_steps
          rw [hsp2, hx19_2] at *
          sym_steps
          sym_stack_free
          sym_ret
          · have hc120 : (4645181540655955968#64 ++ 0#64 : BitVec 128) = 85688475056400260353638780921119244288#128 := by decide
            simp only [frexplModel, hSub.1, hSub.2, hc120, hv02, hmul, beq_self_eq_true, Bool.not_false, Bool.and_true, ↓reduceIte]
          · have hc120 : (4645181540655955968#64 ++ 0#64 : BitVec 128) = 85688475056400260353638780921119244288#128 := by decide
            simp only [frexplModel, hSub.1, hSub.2, hc120, hmul, beq_self_eq_true, Bool.not_false, Bool.and_true, ↓reduceIte]
            rw [← hmul]
            exact Entails.trans (by sep_cancel) (bupd_intro _)
      · simp_all [x, BitVec.truncate, BitVec.zeroExtend]
  · -- Non-subnormal case: delegate directly to `frexpl_nonsub_atom_ok`.
    have hNonSub : (f128Exp rb0.simd.v0).toNat ≠ 0 ∨ f128IsZero rb0.simd.v0 = true := by
      by_cases h0 : (f128Exp rb0.simd.v0).toNat = 0
      · right; cases hz : f128IsZero rb0.simd.v0
        · exact absurd ⟨h0, hz⟩ hSub
        · rfl
      · exact Or.inl h0
    have hSubF : ((f128Exp rb0.simd.v0).toNat == 0 && !f128IsZero rb0.simd.v0) = false := by
      rcases hNonSub with hne | hz
      · simp [beq_false_of_ne hne]
      · simp [hz]
    have hcapFast : 48 + cmpLeTf2Spec.stackNeed ≤ cap := by
      dsimp only [cmpLeTf2Spec]
      have hle : 64 ≤ max 64 mulStk := Nat.le_max_left _ _
      omega
    have hFast := frexpl_nonsub_atom_ok onExit pl ePtr oldE hVenNe hNe rb0 cap hsp hcapFast
    dsimp only [AbiSpec.pre, AbiSpec.post] at hFast
    refine Reaches.conseq (by sep_cancel) (fun pc' => ?_)
      (Reaches.frame (R := RODataAtomLoaded cst16Atom pl ∗ ctxMul) hFast)
    simp only [frexplModel, hSubF, Bool.false_eq_true, ↓reduceIte]
    sep_cancel

/-! ## 7. Public Interface -/

public section

@[fn_spec "scalbn"]
theorem scalbn_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "scalbn" = pl.atomAddr scalbnAtom.id) :
    AbiCallOk onExit (pl.symAddr "scalbn")
      (CodeAtomLoaded scalbnAtom pl) scalbnSpec := by
  rw [hsym]; exact scalbn_atom_ok onExit pl

@[fn_spec "scalbnl"]
theorem scalbnl_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxMul : SepProp} [SepPersistent ctxMul]
    (mulFn : BitVec 128 → BitVec 128 → BitVec 128) (mulStk : Nat)
    (hsym : pl.symAddr "scalbnl" = pl.atomAddr scalbnlAtom.id)
    (hv1 : pl.veneerAt scalbnlAtom.id 48 = none)
    (hv2 : pl.veneerAt scalbnlAtom.id 84 = none)
    (hv3 : pl.veneerAt scalbnlAtom.id 132 = none)
    (hv4 : pl.veneerAt scalbnlAtom.id 192 = none)
    (hv5 : pl.veneerAt scalbnlAtom.id 228 = none)
    (hMul : AbiCallOk onExit (pl.symAddr "__multf3") ctxMul (f128BinOpSpec mulFn mulStk)) :
    AbiCallOk onExit (pl.symAddr "scalbnl")
      (CodeAtomLoaded scalbnlAtom pl ∗
       RODataAtomLoaded scalbnl_cst16_off0Atom pl ∗
       RODataAtomLoaded scalbnl_cst16_off10Atom pl ∗
       ctxMul)
      (scalbnlSpec mulFn mulStk) := by
  rw [hsym]; exact scalbnl_atom_ok onExit pl mulFn mulStk hv1 hv2 hv3 hv4 hv5 hMul

@[fn_spec "frexpl"]
theorem frexpl_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxNe ctxMul : SepProp} [SepPersistent ctxNe] [SepPersistent ctxMul]
    (mulFn : BitVec 128 → BitVec 128 → BitVec 128)
    (ePtr : BitVec 64) (oldE : BitVec 32) (mulStk : Nat)
    (hsym : pl.symAddr "frexpl" = pl.atomAddr frexplAtom.id)
    (hvNe : pl.veneerAt frexplAtom.id 104 = none)
    (hvMul : pl.veneerAt frexplAtom.id 140 = none)
    (hNe : AbiCallOk onExit (pl.symAddr "__netf2") ctxNe cmpLeTf2Spec)
    (hMul : AbiCallOk onExit (pl.symAddr "__multf3") ctxMul (f128BinOpSpec mulFn mulStk)) :
    AbiCallOk onExit (pl.symAddr "frexpl")
      (CodeAtomLoaded frexplAtom pl ∗
       RODataAtomLoaded cst16Atom pl ∗
       ctxNe ∗ ctxMul)
      (frexplSpec mulFn ePtr oldE mulStk) := by
  rw [hsym]; exact frexpl_atom_ok onExit pl mulFn ePtr oldE mulStk hvNe hvMul hNe hMul

/-- Persistent code and rodata context for `scalbn`, `scalbnl`, and `frexpl`. -/
@[expose] def f128MathCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded scalbnAtom pl ∗
  CodeAtomLoaded scalbnlAtom pl ∗
  RODataAtomLoaded scalbnl_cst16_off0Atom pl ∗
  RODataAtomLoaded scalbnl_cst16_off10Atom pl ∗
  CodeAtomLoaded frexplAtom pl ∗
  RODataAtomLoaded cst16Atom pl

instance instSepPersistentF128MathCodeCtx (pl : LinkPlacement) :
    SepPersistent (f128MathCodeCtx pl) := by
  unfold f128MathCodeCtx; infer_instance

/-- Placement conditions for `scalbn`, `scalbnl`, and `frexpl`. -/
@[expose] def F128MathPlacement (pl : LinkPlacement) : Prop :=
  pl.symAddr "scalbn" = pl.atomAddr scalbnAtom.id ∧
  pl.symAddr "scalbnl" = pl.atomAddr scalbnlAtom.id ∧
  pl.symAddr "frexpl" = pl.atomAddr frexplAtom.id ∧
  pl.veneerAt scalbnlAtom.id 48 = none ∧
  pl.veneerAt scalbnlAtom.id 84 = none ∧
  pl.veneerAt scalbnlAtom.id 132 = none ∧
  pl.veneerAt scalbnlAtom.id 192 = none ∧
  pl.veneerAt scalbnlAtom.id 228 = none ∧
  pl.veneerAt frexplAtom.id 104 = none ∧
  pl.veneerAt frexplAtom.id 140 = none

/-- Existential interface bundle for `scalbn`, `scalbnl`, and `frexpl`. -/
structure F128MathIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mulFn : BitVec 128 → BitVec 128 → BitVec 128) (mulStk : Nat) where
  Ctx : SepProp
  [isPers : SepPersistent Ctx]
  scalbn_ok : AbiCallOk onExit (pl.symAddr "scalbn") Ctx scalbnSpec
  scalbnl_ok : AbiCallOk onExit (pl.symAddr "scalbnl") Ctx (scalbnlSpec mulFn mulStk)
  frexpl_ok : ∀ (ePtr : BitVec 64) (oldE : BitVec 32),
    AbiCallOk onExit (pl.symAddr "frexpl") Ctx (frexplSpec mulFn ePtr oldE mulStk)

attribute [instance] F128MathIface.isPers

/-- Build `F128MathIface` from `F128MathPlacement`, `__netf2`, and `__multf3`. -/
def mkF128MathIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxNe ctxMul : SepProp} [SepPersistent ctxNe] [SepPersistent ctxMul]
    (mulFn : BitVec 128 → BitVec 128 → BitVec 128) (mulStk : Nat)
    (hPl : F128MathPlacement pl)
    (hNe : AbiCallOk onExit (pl.symAddr "__netf2") ctxNe cmpLeTf2Spec)
    (hMul : AbiCallOk onExit (pl.symAddr "__multf3") ctxMul (f128BinOpSpec mulFn mulStk)) :
    F128MathIface onExit pl mulFn mulStk where
  Ctx := f128MathCodeCtx pl ∗ ctxNe ∗ ctxMul
  scalbn_ok := by
    obtain ⟨h1, _⟩ := hPl; rw [h1]
    exact AbiCallOk.mono_ctx (by unfold f128MathCodeCtx; sep_cancel)
      (scalbn_atom_ok onExit pl)
  scalbnl_ok := by
    obtain ⟨_, h2, _, hv1, hv2, hv3, hv4, hv5, _⟩ := hPl; rw [h2]
    exact AbiCallOk.mono_ctx (by unfold f128MathCodeCtx; sep_cancel)
      (scalbnl_atom_ok onExit pl mulFn mulStk hv1 hv2 hv3 hv4 hv5 hMul)
  frexpl_ok ePtr oldE := by
    obtain ⟨_, _, h3, _, _, _, _, _, hvNe, hvMul⟩ := hPl; rw [h3]
    exact AbiCallOk.mono_ctx (by unfold f128MathCodeCtx; sep_cancel)
      (frexpl_atom_ok onExit pl mulFn ePtr oldE mulStk hvNe hvMul hNe hMul)

theorem mkF128MathIface_ctx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxNe ctxMul : SepProp} [SepPersistent ctxNe] [SepPersistent ctxMul]
    (mulFn : BitVec 128 → BitVec 128 → BitVec 128) (mulStk : Nat)
    (hPl : F128MathPlacement pl)
    (hNe : AbiCallOk onExit (pl.symAddr "__netf2") ctxNe cmpLeTf2Spec)
    (hMul : AbiCallOk onExit (pl.symAddr "__multf3") ctxMul (f128BinOpSpec mulFn mulStk)) :
    (mkF128MathIface onExit pl mulFn mulStk hPl hNe hMul).Ctx =
      f128MathCodeCtx pl ∗ ctxNe ∗ ctxMul := by rfl

end

end VerifiedLibraries.MuslRust
