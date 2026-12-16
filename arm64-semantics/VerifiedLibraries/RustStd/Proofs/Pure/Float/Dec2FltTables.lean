/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Pure.Float.Float64

/-!
# Pure `core::num::dec2flt` Mathematical Tables & IEEE-754 Primitives (`VerifiedLibraries.RustStd.Proofs.Pure.Float.Dec2FltTables`)

- **Role**: Machine-free pure proof module for `VerifiedLibraries.RustStd` (`core::num::dec2flt`).
- **Contents**:
  1. Pure IEEE-754 `binary64` unpacking, dyadic RNE rounding, and fast-path arithmetic (`PureFp`).
  2. Base-10 digit conversion helpers (`base10Digits`, `decDigitsVal`).
  3. Mathematical generators for all `core::num::dec2flt` lookup tables:
     `powerOfFive128Val` / `powerOfFive128`, `pow10F64`, `intPow10`, `oneE22`,
     `shiftTable`, `leftShiftDigitsFor`, `leftShiftStart`, and `leftShiftOff`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.Pure.Float.Dec2Flt

/-! ## 0. Pure IEEE-754 `binary64` Unpacking & Dyadic Rounding (`PureFp`) -/

namespace PureFp

/-- IEEE-754 floating-point rounding modes. -/
inductive FpRoundMode where
  | RNE
  | RTP
  | RTN
  | RTZ
  | RNA
  deriving DecidableEq, Repr

/-- Format parameters for an IEEE-754 binary floating-point format. -/
structure FpFormat where
  expBits  : Nat
  fracBits : Nat
  deriving DecidableEq, Repr

/-- IEEE-754 double-precision (`binary64`: 11 exponent bits, 52 fraction bits). -/
@[expose] def fpFormat64 : FpFormat := { expBits := 11, fracBits := 52 }

/-- Unpacked IEEE-754 operand category (`FZ = 0`). -/
inductive UnpackedFp where
  | nan (signaling : Bool)
  | inf (sign : Bool)
  | zero (sign : Bool)
  | finite (sign : Bool) (sig : Nat) (exp2 : Int)
  deriving DecidableEq, Repr

namespace FpFormat

@[expose] def width (fmt : FpFormat) : Nat := 1 + fmt.expBits + fmt.fracBits

@[expose] def maxExp (fmt : FpFormat) : Nat := (1 <<< fmt.expBits) - 1

@[expose] def bias (fmt : FpFormat) : Int := Int.ofNat ((1 <<< (fmt.expBits - 1)) - 1)

@[expose] def minExp2 (fmt : FpFormat) : Int := 1 - fmt.bias - Int.ofNat fmt.fracBits

@[expose] def maxExp2 (fmt : FpFormat) : Int :=
  Int.ofNat (fmt.maxExp - 1) - fmt.bias - Int.ofNat fmt.fracBits

@[expose] def packNat (fmt : FpFormat) (sign : Bool) (biasedExp : Nat) (frac : Nat) : Nat :=
  let s := if sign then (1 <<< (fmt.expBits + fmt.fracBits)) else 0
  let e := (biasedExp % (1 <<< fmt.expBits)) <<< fmt.fracBits
  let m := frac % (1 <<< fmt.fracBits)
  s ||| e ||| m

@[expose] def packZero (fmt : FpFormat) (sign : Bool) : Nat :=
  fmt.packNat sign 0 0

@[expose] def packInf (fmt : FpFormat) (sign : Bool) : Nat :=
  fmt.packNat sign fmt.maxExp 0

@[expose] def packMaxFinite (fmt : FpFormat) (sign : Bool) : Nat :=
  fmt.packNat sign (fmt.maxExp - 1) ((1 <<< fmt.fracBits) - 1)

@[expose] def defaultNaN (fmt : FpFormat) : Nat :=
  fmt.packNat false fmt.maxExp (1 <<< (fmt.fracBits - 1))

@[expose] def unpackRaw (fmt : FpFormat) (raw : Nat) : Bool × Nat × Nat :=
  let sign := ((raw >>> (fmt.expBits + fmt.fracBits)) &&& 1) != 0
  let exp := (raw >>> fmt.fracBits) &&& ((1 <<< fmt.expBits) - 1)
  let frac := raw &&& ((1 <<< fmt.fracBits) - 1)
  (sign, exp, frac)

@[expose] def unpackFinite (fmt : FpFormat) (raw : Nat) : Bool × Nat × Int :=
  let (sign, exp, frac) := fmt.unpackRaw raw
  if exp == 0 then
    (sign, frac, fmt.minExp2)
  else
    (sign, (1 <<< fmt.fracBits) ||| frac, Int.ofNat exp - fmt.bias - Int.ofNat fmt.fracBits)

@[expose] def unpackFp (fmt : FpFormat) (x : BitVec fmt.width) : UnpackedFp :=
  let raw := x.toNat
  let (sign, exp, frac) := fmt.unpackRaw raw
  if exp == fmt.maxExp then
    if frac == 0 then .inf sign
    else .nan (((frac >>> (fmt.fracBits - 1)) &&& 1) == 0)
  else if exp == 0 && frac == 0 then
    .zero sign
  else
    let (s, sig, exp2) := fmt.unpackFinite raw
    .finite s sig exp2

end FpFormat

@[expose] def fpsrIOC : BitVec 32 := 0x00000001#32
@[expose] def fpsrDZC : BitVec 32 := 0x00000002#32
@[expose] def fpsrOFC : BitVec 32 := 0x00000004#32
@[expose] def fpsrUFC : BitVec 32 := 0x00000008#32
@[expose] def fpsrIXC : BitVec 32 := 0x00000010#32

@[expose] def processNaNs2 (fmt : FpFormat) (a b : BitVec fmt.width) :
    Option (BitVec fmt.width × BitVec 32) :=
  let quietBit := BitVec.ofNat fmt.width (1 <<< (fmt.fracBits - 1))
  match fmt.unpackFp a, fmt.unpackFp b with
  | .nan true, _ => some (a ||| quietBit, fpsrIOC)
  | _, .nan true => some (b ||| quietBit, fpsrIOC)
  | .nan false, _ => some (a, 0#32)
  | _, .nan false => some (b, 0#32)
  | _, _ => none

@[expose] def fpRoundIncrement (sign : Bool) (rm : FpRoundMode) (isOdd roundBit stickyBit : Bool) :
    Bool :=
  match rm with
  | .RNE => roundBit && (stickyBit || isOdd)
  | .RNA => roundBit
  | .RTP => !sign && (roundBit || stickyBit)
  | .RTN => sign && (roundBit || stickyBit)
  | .RTZ => false

@[expose] def rshiftWithRoundSticky (maxShift sig rshift : Nat) (stickyIn : Bool) :
    Nat × Bool × Bool :=
  if rshift > maxShift then
    (0, false, (sig != 0) || stickyIn)
  else
    let q := sig >>> rshift
    let rBit := ((sig >>> (rshift - 1)) &&& 1) != 0
    let sMask := (1 <<< (rshift - 1)) - 1
    let sBit := ((sig &&& sMask) != 0) || stickyIn
    (q, rBit, sBit)

@[expose] def roundDyadic (fmt : FpFormat) (rm : FpRoundMode) (sign : Bool) (sig : Nat)
    (exp2 : Int) (stickyIn : Bool) : Nat × BitVec 32 :=
  if sig == 0 && !stickyIn then
    (fmt.packZero sign, 0#32)
  else
    let bits : Nat := if sig == 0 then 0 else Nat.log2 sig + 1
    let targetBits : Nat := fmt.fracBits + 1
    let exp2Norm : Int := exp2 + Int.ofNat bits - Int.ofNat targetBits
    let isTiny : Bool := exp2Norm < fmt.minExp2
    let ulpExp2 : Int := if isTiny then fmt.minExp2 else exp2Norm
    let shift : Int := exp2 - ulpExp2
    let (quot, roundBit, stickyBit) : Nat × Bool × Bool :=
      if shift ≥ 0 then
        (sig <<< shift.toNat, false, stickyIn)
      else
        rshiftWithRoundSticky (bits + 1) sig (-shift).toNat stickyIn
    let inexact : Bool := roundBit || stickyBit
    let inc := fpRoundIncrement sign rm ((quot &&& 1) != 0) roundBit stickyBit
    let qRounded := if inc then quot + 1 else quot
    let (qFinal, ulpExp2Final) : Nat × Int :=
      if qRounded ≥ (1 <<< (fmt.fracBits + 1)) then
        (qRounded >>> 1, ulpExp2 + 1)
      else
        (qRounded, ulpExp2)
    if ulpExp2Final > fmt.maxExp2 then
      let val :=
        match rm with
        | .RNE | .RNA => fmt.packInf sign
        | .RTZ => fmt.packMaxFinite sign
        | .RTP => if sign then fmt.packMaxFinite true else fmt.packInf false
        | .RTN => if sign then fmt.packInf true else fmt.packMaxFinite false
      (val, fpsrOFC ||| fpsrIXC)
    else
      let flags : BitVec 32 :=
        (if isTiny && inexact then fpsrUFC else 0#32) |||
        (if inexact then fpsrIXC else 0#32)
      if qFinal < (1 <<< fmt.fracBits) then
        (fmt.packNat sign 0 qFinal, flags)
      else
        let biasedExp := (ulpExp2Final - fmt.minExp2 + 1).toNat
        let frac := qFinal - (1 <<< fmt.fracBits)
        (fmt.packNat sign biasedExp frac, flags)

@[expose] def fpNeg (fmt : FpFormat) (x : BitVec fmt.width) : BitVec fmt.width :=
  x ^^^ BitVec.ofNat fmt.width (1 <<< (fmt.expBits + fmt.fracBits))

@[expose] def fpMul (fmt : FpFormat) (rm : FpRoundMode) (a b : BitVec fmt.width) :
    BitVec fmt.width × BitVec 32 :=
  match processNaNs2 fmt a b with
  | some res => res
  | none =>
    let signOut := a.msb != b.msb
    match fmt.unpackFp a, fmt.unpackFp b with
    | .inf _, .zero _ | .zero _, .inf _ =>
      (BitVec.ofNat fmt.width fmt.defaultNaN, fpsrIOC)
    | .inf _, _ | _, .inf _ =>
      (BitVec.ofNat fmt.width (fmt.packInf signOut), 0#32)
    | .zero _, _ | _, .zero _ =>
      (BitVec.ofNat fmt.width (fmt.packZero signOut), 0#32)
    | .finite _ sigA expA, .finite _ sigB expB =>
      let (raw, flags) := roundDyadic fmt rm signOut (sigA * sigB) (expA + expB) false
      (BitVec.ofNat fmt.width raw, flags)
    | _, _ => (0#(fmt.width), 0#32)

@[expose] def fpDiv (fmt : FpFormat) (rm : FpRoundMode) (a b : BitVec fmt.width) :
    BitVec fmt.width × BitVec 32 :=
  match processNaNs2 fmt a b with
  | some res => res
  | none =>
    let signOut := a.msb != b.msb
    match fmt.unpackFp a, fmt.unpackFp b with
    | .inf _, .inf _ | .zero _, .zero _ =>
      (BitVec.ofNat fmt.width fmt.defaultNaN, fpsrIOC)
    | .inf _, _ =>
      (BitVec.ofNat fmt.width (fmt.packInf signOut), 0#32)
    | _, .zero _ =>
      (BitVec.ofNat fmt.width (fmt.packInf signOut), fpsrDZC)
    | .zero _, _ | _, .inf _ =>
      (BitVec.ofNat fmt.width (fmt.packZero signOut), 0#32)
    | .finite _ sigA expA, .finite _ sigB expB =>
      let shift : Nat := 2 * fmt.fracBits + 4
      let num : Nat := sigA <<< shift
      let (raw, flags) :=
        roundDyadic fmt rm signOut (num / sigB) (expA - expB - Int.ofNat shift) (num % sigB != 0)
      (BitVec.ofNat fmt.width raw, flags)
    | _, _ => (0#(fmt.width), 0#32)

@[expose] def fixedToFp (fmt : FpFormat) {intWidth : Nat} (unsigned : Bool) (rm : FpRoundMode)
    (fbits : Nat) (x : BitVec intWidth) : BitVec fmt.width × BitVec 32 :=
  if x == 0#(intWidth) then
    (BitVec.ofNat fmt.width (fmt.packZero false), 0#32)
  else
    let sign : Bool := if unsigned then false else x.msb
    let mag : Nat := if !unsigned && x.msb then (0#(intWidth) - x).toNat else x.toNat
    let (raw, flags) := roundDyadic fmt rm sign mag (-Int.ofNat fbits) false
    (BitVec.ofNat fmt.width raw, flags)

@[expose] def fpNeg64 (x : BitVec 64) : BitVec 64 := fpNeg fpFormat64 x
@[expose] def fpMul64 (a b : BitVec 64) : BitVec 64 := (fpMul fpFormat64 .RNE a b).1
@[expose] def fpDiv64 (a b : BitVec 64) : BitVec 64 := (fpDiv fpFormat64 .RNE a b).1
@[expose] def evalFixedToFp64_64 (unsigned : Bool) (fbits : Nat) (x : BitVec 64) : BitVec 64 :=
  (fixedToFp fpFormat64 unsigned .RNE fbits x).1
@[expose] def evalIntToFp64_64 (unsigned : Bool) (x : BitVec 64) : BitVec 64 :=
  evalFixedToFp64_64 unsigned 0 x

end PureFp

/-! ## 1. Base-10 Digit Helpers -/

/-- Big-endian base-10 digits of `n` (`0 ↦ [0]`, `42 ↦ [4, 2]`), each in `0..9`. -/
@[expose] def base10DigitsAux : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc
  | fuel + 1, n, acc =>
    let d := n % 10
    let q := n / 10
    if q == 0 then d :: acc else base10DigitsAux fuel q (d :: acc)

@[expose] def base10Digits (n : Nat) : List Nat :=
  base10DigitsAux (n + 1) n []

/-- Value of big-endian base-10 digits `ds`. -/
@[expose] def decDigitsVal (ds : List Nat) : Nat :=
  ds.foldl (fun acc d => acc * 10 + d) 0

private theorem decDigitsVal_foldl_shift (zs : List Nat) (init : Nat) :
    zs.foldl (fun acc d => acc * 10 + d) init =
      init * 10 ^ zs.length + decDigitsVal zs := by
  induction zs generalizing init with
  | nil => simp [decDigitsVal]
  | cons z zs ih =>
    simp only [decDigitsVal, List.foldl_cons, List.length_cons, Nat.pow_succ]
    rw [ih (init * 10 + z), ih (0 * 10 + z)]
    simp only [decDigitsVal, Nat.zero_mul, Nat.zero_add, Nat.add_mul, Nat.mul_assoc]
    rw [Nat.mul_comm (10 ^ zs.length) 10, ← Nat.mul_assoc]
    omega

theorem decDigitsVal_append (xs ys : List Nat) :
    decDigitsVal (xs ++ ys) = decDigitsVal xs * 10 ^ ys.length + decDigitsVal ys := by
  simp only [decDigitsVal, List.foldl_append]
  exact decDigitsVal_foldl_shift ys _

theorem decDigitsVal_cons (d : Nat) (ds : List Nat) :
    decDigitsVal (d :: ds) = d * 10 ^ ds.length + decDigitsVal ds := by
  simpa [decDigitsVal] using decDigitsVal_append [d] ds

private theorem log10_of_lt10 {n : Nat} (h : n < 10) : log10 n = 0 := by
  rw [log10]; simp [h]

private theorem log10_of_ge10 {n : Nat} (h : ¬(n < 10)) : log10 n = 1 + log10 (n / 10) := by
  rw [log10]; simp [h]

private theorem base10DigitsAux_props :
    ∀ (fuel n : Nat) (acc : List Nat),
      n < fuel →
      (∀ d ∈ acc, d < 10) →
      (∀ d ∈ base10DigitsAux fuel n acc, d < 10) ∧
      decDigitsVal (base10DigitsAux fuel n acc) = n * 10 ^ acc.length + decDigitsVal acc ∧
      (base10DigitsAux fuel n acc).length = (log10 n + 1) + acc.length
  | 0, _, _, hlt, _ => by omega
  | fuel + 1, n, acc, hlt, hacc => by
    unfold base10DigitsAux
    by_cases hq : n / 10 = 0
    · have hq' : (n / 10 == 0) = true := beq_iff_eq.mpr hq
      have hn : n < 10 := by omega
      have hlog : log10 n = 0 := log10_of_lt10 hn
      simp only [hq', ↓reduceIte, List.mem_cons, List.length_cons, hlog]
      refine ⟨?_, ?_, by omega⟩
      · rintro d (rfl | hd)
        · omega
        · exact hacc d hd
      · rw [decDigitsVal_cons, Nat.mod_eq_of_lt hn]
    · have hq' : (n / 10 == 0) = false := beq_false_of_ne hq
      have hge10 : ¬(n < 10) := by omega
      have hlog : log10 n = 1 + log10 (n / 10) := log10_of_ge10 hge10
      simp only [hq', Bool.false_eq_true, ↓reduceIte]
      have hacc' : ∀ d ∈ (n % 10) :: acc, d < 10 := by
        intro d hd
        rcases List.mem_cons.mp hd with rfl | hd'
        · omega
        · exact hacc d hd'
      have hrec := base10DigitsAux_props fuel (n / 10) ((n % 10) :: acc) (by omega) hacc'
      rcases hrec with ⟨hdig, hval, hlen⟩
      refine ⟨hdig, ?_, ?_⟩
      · rw [hval, List.length_cons, decDigitsVal_cons, Nat.pow_succ]
        have hdm : n = (n / 10) * 10 + n % 10 := by omega
        calc
          n / 10 * (10 ^ acc.length * 10) + (n % 10 * 10 ^ acc.length + decDigitsVal acc)
              = (n / 10 * 10 + n % 10) * 10 ^ acc.length + decDigitsVal acc := by
                simp only [Nat.add_mul, Nat.mul_assoc]
                rw [Nat.mul_comm (10 ^ acc.length) 10]
                omega
          _ = n * 10 ^ acc.length + decDigitsVal acc := by rw [← hdm]
      · rw [hlen, List.length_cons, hlog]; omega

theorem base10Digits_lt10 (n : Nat) : ∀ d ∈ base10Digits n, d < 10 :=
  (base10DigitsAux_props (n + 1) n [] (by omega) (by simp)).1

theorem decDigitsVal_base10Digits (n : Nat) : decDigitsVal (base10Digits n) = n := by
  have h := (base10DigitsAux_props (n + 1) n [] (by omega) (by simp)).2.1
  simpa [base10Digits, decDigitsVal] using h

theorem base10Digits_length (n : Nat) : (base10Digits n).length = log10 n + 1 := by
  have h := (base10DigitsAux_props (n + 1) n [] (by omega) (by simp)).2.2
  simpa [base10Digits] using h

/-! ## 2. `POWER_OF_FIVE_128` (`651 × 16 = 10416` B) -/

/-- Exact 128-bit normalized approximation of `5^q` used in Rust's `POWER_OF_FIVE_128` table
    for `q ∈ [-342, 308]`. -/
@[expose] def powerOfFive128Val (q : Int) : Nat :=
  if q ≥ 0 then
    let p := 5 ^ q.toNat
    let bl := Nat.log2 p + 1
    if bl ≤ 128 then p <<< (128 - bl) else p >>> (bl - 128)
  else
    let d := 5 ^ (-q).toNat
    let s := Nat.log2 d + 128
    let base := (1 <<< s) / d
    if q ≥ -27 then base + 1 else base

/-- `(hi, lo)` pair at index `i ∈ 0..650` (`q = i - 342`) in `POWER_OF_FIVE_128`. -/
@[expose] def powerOfFive128 (i : Nat) : BitVec 64 × BitVec 64 :=
  let v := powerOfFive128Val ((i : Int) - 342)
  (BitVec.ofNat 64 (v >>> 64), BitVec.ofNat 64 v)

/-! ## 3. `POW10_F64` (`184` B), `INT_POW10` (`128` B), and `1e22` (`8` B) -/

/-- Exact IEEE-754 `binary64` encoding of `10^k` for `k ∈ 0..22`. -/
@[expose] def pow10F64 (k : Nat) : BitVec 64 :=
  decToF64 false (10 ^ k) 0

/-- Exact 64-bit unsigned `10^k` for `k ∈ 0..15` (`INT_POW10`). -/
@[expose] def intPow10 (k : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (10 ^ k)

/-- IEEE-754 `binary64` constant `1e22` (`0x4480f0cf064dd592`). -/
@[expose] def oneE22 : BitVec 64 := 0x4480f0cf064dd592#64

theorem oneE22_eq_pow10F64_22 : oneE22 = pow10F64 22 := by decide +kernel

/-! ## 4. `SHIFT_TABLE` (`19` B), `LEFT_SHIFT_OFFS` (`130` B), `LEFT_SHIFT_DIGITS` (`1308` B) -/

/-- `SHIFT_TABLE[k] = ⌊log₂(10^k)⌋` for `k ∈ 0..18` (`SHIFT_TABLE[0] = 0`). -/
@[expose] def shiftTable (k : Nat) : BitVec 8 :=
  BitVec.ofNat 8 (Nat.log2 (10 ^ k))

/-- Base-10 digit bytes (`0..9`, not ASCII) of `5^s`. -/
@[expose] def leftShiftDigitsFor (s : Nat) : List (BitVec 8) :=
  (base10Digits (5 ^ s)).map (BitVec.ofNat 8)

/-- Cumulative starting byte offset of `5^s` inside `LEFT_SHIFT_DIGITS` (`1 ≤ s ≤ 61`). -/
@[expose] def leftShiftStart (s : Nat) : Nat :=
  ((List.range (s - 1)).map fun j => (base10Digits (5 ^ (j + 1))).length).sum

/-- Packed 16-bit entry `LEFT_SHIFT_OFFS[s]` (`s ∈ 0..64`):
    - `s = 0`: `0`
    - `1 ≤ s ≤ 60`: `(⌊log₁₀(2^s)⌋ + 1) <<< 11 ||| leftShiftStart s`
    - `61 ≤ s ≤ 64`: `1308`. -/
@[expose] def leftShiftOff (s : Nat) : BitVec 16 :=
  if s == 0 then 0#16
  else if s ≤ 60 then
    BitVec.ofNat 16 (((log10 (2 ^ s) + 1) <<< 11) ||| leftShiftStart s)
  else 1308#16

private theorem leftShiftStart_succ_eq (s : Nat) (hs1 : 1 ≤ s) :
    leftShiftStart (s + 1) = leftShiftStart s + (base10Digits (5 ^ s)).length := by
  unfold leftShiftStart
  rw [show s + 1 - 1 = (s - 1) + 1 by omega, List.range_succ, List.map_append,
      List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      show s - 1 + 1 = s by omega]
  omega

theorem leftShiftStart_61 : leftShiftStart 61 = 1308 := by decide +kernel

theorem leftShiftStart_lt_2048 {s : Nat} (hs : s ≤ 61) : leftShiftStart s < 2048 := by
  have hcheck : ∀ k : Fin 62, leftShiftStart k.val < 2048 := by decide +kernel
  exact hcheck ⟨s, by omega⟩

theorem leftShift_log10_2pow_lt32 {s : Nat} (hs : s ≤ 60) : log10 (2 ^ s) + 1 < 32 := by
  have hcheck : ∀ k : Fin 61, log10 (2 ^ k.val) + 1 < 32 := by decide +kernel
  exact hcheck ⟨s, by omega⟩

theorem leftShiftOff_lo11 {s : Nat} (hs1 : 1 ≤ s) (hs61 : s ≤ 61) :
    ((leftShiftOff s) &&& 0x7ff#16).toNat = leftShiftStart s := by
  have hcheck : ∀ k : Fin 61,
      ((leftShiftOff (k.val + 1)) &&& 0x7ff#16).toNat = leftShiftStart (k.val + 1) := by
    decide +kernel
  simpa [show s - 1 + 1 = s by omega] using hcheck ⟨s - 1, by omega⟩

theorem leftShiftOff_hi5 {s : Nat} (hs1 : 1 ≤ s) (hs60 : s ≤ 60) :
    ((leftShiftOff s) >>> 11).toNat = log10 (2 ^ s) + 1 := by
  have hcheck : ∀ k : Fin 60,
      ((leftShiftOff (k.val + 1)) >>> 11).toNat = log10 (2 ^ (k.val + 1)) + 1 := by
    decide +kernel
  simpa [show s - 1 + 1 = s by omega] using hcheck ⟨s - 1, by omega⟩

theorem leftShift_span_len {s : Nat} (hs1 : 1 ≤ s) (hs60 : s ≤ 60) :
    ((leftShiftOff (s + 1)) &&& 0x7ff#16).toNat - ((leftShiftOff s) &&& 0x7ff#16).toNat =
      (base10Digits (5 ^ s)).length := by
  rw [leftShiftOff_lo11 (by omega) (by omega), leftShiftOff_lo11 hs1 (by omega),
      leftShiftStart_succ_eq s hs1]
  omega

end VerifiedLibraries.RustStd.Pure.Float.Dec2Flt

end
