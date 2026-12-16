/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

/-!
# IEEE 754 `binary64` Bit Predicates & Pure Decimal Rounding (`VerifiedLibraries.RustStd.Proofs.Pure.Float.Float64`)

Pure, machine-independent IEEE 754 `binary64` (`f64`) primitives shared by the verified
`core::num::imp::flt2dec` (shortest decimal formatting) and `core::num::imp::dec2flt`
(`f64::from_str` parsing) stacks in `VerifiedLibraries.RustStd`:

- Bit-level predicates and constants (`packF64`, `f64PosInf`, `f64NegInf`, `f64NegZero`,
  `f64CanonNaN`, `f64Abs`, `isFiniteF64`, `isF64NaN`, `isF64Inf`, `isCanonFiniteF64`,
  `canonZeroF64`, `f64SubnormalUnits`).
- Declarative IEEE 754 §4.3.1 round-to-nearest-even relation `F64RoundsTiesToEven` and
  exact pure-integer executable converter `decToF64`.
- Base-10 digit evaluation and ASCII encoding helpers (`digits10`, `digitsToAscii`,
  `evalDigits`, `log10`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.Pure.Float

/-- Pack IEEE 754 `binary64` fields `(neg, exp, sig)` in MSB-first order (`1 + 11 + 52 = 64` bits). -/
@[expose] def packF64 (neg : Bool) (exp : Nat) (sig : Nat) : BitVec 64 :=
  (BitVec.ofBool neg ++ BitVec.ofNat 11 exp) ++ BitVec.ofNat 52 sig

/-- IEEE 754 `binary64` `+∞` (`[sign = 0, exp = 0x7ff, mant = 0]`). -/
@[expose] def f64PosInf : BitVec 64 := packF64 false 0x7ff 0

/-- IEEE 754 `binary64` `-∞` (`[sign = 1, exp = 0x7ff, mant = 0]`). -/
@[expose] def f64NegInf : BitVec 64 := packF64 true 0x7ff 0

/-- IEEE 754 `binary64` `-0.0` (`[sign = 1, exp = 0, mant = 0]`). -/
@[expose] def f64NegZero : BitVec 64 := packF64 true 0 0

/-- Canonical IEEE 754 `binary64` quiet `NaN` (`0x7ff8_0000_0000_0000`). -/
@[expose] def f64CanonNaN : BitVec 64 := packF64 false 0x7ff (1 <<< 51)

/-- Clear the sign bit (`bits[63]`) of an IEEE 754 `binary64` bit pattern. -/
@[expose] def f64Abs (bits : BitVec 64) : BitVec 64 :=
  bits &&& 0x7fff_ffff_ffff_ffff#64

/-- Whether `bits` encodes a finite IEEE 754 `binary64` number (`exp < 0x7ff`). -/
@[expose] def isFiniteF64 (bits : BitVec 64) : Bool :=
  f64Abs bits < f64PosInf

/-- Whether `bits` encodes an IEEE 754 `binary64` `NaN` (`exp = 0x7ff`, `mant ≠ 0`). -/
@[expose] def isF64NaN (bits : BitVec 64) : Bool :=
  (((bits >>> 52) &&& 0x7ff#64) == 0x7ff#64) && ((bits &&& 0xfffffffffffff#64) != 0#64)

/-- Whether `bits` encodes an IEEE 754 `binary64` infinity (`exp = 0x7ff`, `mant = 0`). -/
@[expose] def isF64Inf (bits : BitVec 64) : Bool :=
  (((bits >>> 52) &&& 0x7ff#64) == 0x7ff#64) && ((bits &&& 0xfffffffffffff#64) == 0#64)

/-- Normalize `-0.0` (`0x8000_0000_0000_0000`) to `+0.0` (`0`), leaving all other bit patterns unchanged. -/
@[expose] def canonZeroF64 (bits : BitVec 64) : BitVec 64 :=
  if bits == f64NegZero then 0#64 else bits

/-- Whether `bits` is a finite IEEE 754 `binary64` number with canonical unsigned zero (`bits ≠ -0.0`). -/
@[expose] def isCanonFiniteF64 (bits : BitVec 64) : Bool :=
  isFiniteF64 bits && bits != f64NegZero

/-- Exact magnitude of a finite unsigned IEEE 754 `binary64` bit pattern `b` (`exp < 2047`) in units
    of the smallest subnormal step `2 ^ (-1074)` (`mant` when `exp = 0`, and
    `(2 ^ 52 + mant) * 2 ^ (exp - 1)` when `1 ≤ exp < 2047`; IEEE 754-2008 §3.4). -/
@[expose] def f64SubnormalUnits (b : BitVec 64) : Nat :=
  let exp  := ((b >>> 52) &&& 0x7ff#64).toNat
  let mant := (b &&& 0x000f_ffff_ffff_ffff#64).toNat
  if exp = 0 then mant else (2 ^ 52 + mant) * 2 ^ (exp - 1)

/-- Declarative IEEE 754-2008 §4.3.1 `roundTiesToEven` specification for decimal literals:
    `bits` is the `binary64` encoding of `(-1)^neg · m · 10^e10`, overflowing to `±∞` at the halfway
    threshold `(2 ^ 53 - 1/2) · 2 ^ 971 = (2 ^ 54 - 1) · 2 ^ 970` and otherwise selecting the
    unique finite `binary64` value minimizing `|m · 10^e10 - val(b)|` with even significand LSB
    (`bits[0] = 0`) on exact halfway ties. -/
@[expose] def F64RoundsTiesToEven (neg : Bool) (m : Nat) (e10 : Int) (bits : BitVec 64) : Prop :=
  let mag := f64Abs bits
  let (num, den) := if e10 ≥ 0 then (m * 10 ^ e10.toNat, 1) else (m, 10 ^ (-e10).toNat)
  bits.msb = neg ∧
  if m = 0 then
    mag = 0#64
  else if num ≥ den * (2 ^ 54 - 1) * 2 ^ 970 then
    mag = f64PosInf
  else
    mag < f64PosInf ∧
    let dist (c : BitVec 64) : Nat :=
      Int.natAbs (Int.ofNat (num * 2 ^ 1074) - Int.ofNat (f64SubnormalUnits c * den))
    ∀ alt : BitVec 64, alt < f64PosInf →
      dist mag ≤ dist alt ∧ (dist mag = dist alt → alt ≠ mag → mag.getLsbD 0 = false)

/-- Base-10 digits of `n` in most-significant-first order (`[0]` when `n = 0`). -/
@[expose] def digits10 (n : Nat) : List Nat := Id.run do
  if n < 10 then
    return [n]
  let mut cur := n
  let mut rev : List Nat := []
  for _ in List.replicate (Nat.log2 n + 2) () do
    if cur == 0 then break
    rev := (cur % 10) :: rev
    cur := cur / 10
  return rev

/-- ASCII digit bytes (`'0' + d`) for decimal digit values `ds`. -/
@[expose] def digitsToAscii (ds : List Nat) : List (BitVec 8) :=
  ds.map fun d => BitVec.ofNat 8 (48 + d)

/-- Evaluate a big-endian list of digits in base `radix`. -/
@[expose] def evalDigits (radix : Nat) (ds : List Nat) : Nat :=
  ds.foldl (fun acc d => acc * radix + d) 0

/-- Floor base-10 logarithm (`⌊log₁₀ n⌋` for `n > 0`, `0` for `n = 0`). -/
@[expose] def log10 (n : Nat) : Nat :=
  if h : n < 10 then 0 else 1 + log10 (n / 10)
termination_by n
decreasing_by omega

/-- Exact IEEE 754 `binary64` round-to-nearest-even conversion of `(-1)^neg * m * 10^e10`
    in pure integer arithmetic (zero Lean `Float` primitives). -/
@[expose] def decToF64 (neg : Bool) (m : Nat) (e10 : Int) : BitVec 64 :=
  let zero : BitVec 64 := packF64 neg 0 0
  let inf  : BitVec 64 := packF64 neg 0x7ff 0
  if m == 0 then zero
  else
    let approxLog10 : Int := Int.ofNat (log10 m) + e10
    if approxLog10 ≥ 310 then inf
    else if approxLog10 ≤ -326 then zero
    else
      let (num, den) : Nat × Nat :=
        if e10 ≥ 0 then (m * 10 ^ e10.toNat, 1)
        else (m, 10 ^ (-e10).toNat)
      let k : Int := Int.ofNat (Nat.log2 num) - Int.ofNat (Nat.log2 den)
      let gePow2 : Bool :=
        if k ≥ 0 then num ≥ den <<< k.toNat
        else (num <<< (-k).toNat) ≥ den
      let e2 : Int := if gePow2 then k else k - 1
      let shift : Int := max (-1074) (e2 - 52)
      let (p, rDen) : Nat × Nat :=
        if shift ≥ 0 then (num, den <<< shift.toNat)
        else (num <<< (-shift).toNat, den)
      let q0 := p / rDen
      let rem := p % rDen
      let roundUp := (2 * rem > rDen) || (2 * rem == rDen && q0 % 2 == 1)
      let q := if roundUp then q0 + 1 else q0
      if e2 < -1022 then
        if q == (1 <<< 52) then packF64 neg 1 0
        else packF64 neg 0 q
      else
        let (expBiased, sig) :=
          if q == (1 <<< 53) then ((e2 + 1024).toNat, 0)
          else ((e2 + 1023).toNat, q - (1 <<< 52))
        if expBiased ≥ 2047 then inf
        else packF64 neg expBiased sig

end VerifiedLibraries.RustStd.Pure.Float

end
