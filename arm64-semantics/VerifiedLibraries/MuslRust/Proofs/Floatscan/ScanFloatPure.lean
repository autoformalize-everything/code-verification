/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Proofs.F128.F128Pure
public import VerifiedLibraries.MuslRust.Proofs.F128.F128Conv
public import VerifiedLibraries.MuslRust.Proofs.F128.F128Extend
public import VerifiedLibraries.MuslRust.Proofs.F128.F128Math
public import VerifiedLibraries.MuslRust.Proofs.Scan.ScanExp
public import VerifiedLibraries.MuslRust.Proofs.Scan.ScanIntPure

/-!
# Pure Models for Musl `decfloat` and `__floatscan`

- **Layer / Role**: Untrusted pure specification / proof helper (`Role::Proof`, `0` TCB).
- **Contents**:
  - `F128Ops`: abstract `binary128` arithmetic operations (`addFn`, `mulFn`, `divFn`, `fmodFn`)
    matching `F128Conv` / `F128Math` so `decfloat` and `__floatscan` remain decoupled from
    `F128Arith/` leaf proofs.
  - `FloatscanResult`: return value (`BitVec 128`), bytes consumed from `rpos`, optional `errno`,
    and whether `__shlim(f, 0)` was called.
  - Exact pure models of `decfloat` (leading-zero scan, base-`10^9` ring-buffer accumulation,
    fast small-value paths, `2^29` shift-left, `2^9`/`2^1` shift-right, rounding & `scalbnl`)
    and `__floatscan` (whitespace, sign, `inf`/`infinity`, `nan`/`nan(...)`, `0x...p...` hexfloat,
    and decimal tail-call).
  - Stack word-array helpers (`ptsToWords32`, `ptsTo_focus_u32_at`, `ptsToUninit_to_words32`).
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace VerifiedLibraries.MuslRust

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure

public section

/-! ## 1. Abstract `f128` Operations & Result Types -/

/-- Abstract `binary128` arithmetic operations parameterized over the `compiler_builtins`
    / `libm` leaf proofs (`__addtf3`, `__multf3`, `__divtf3`, `fmodl`). -/
structure F128Ops where
  addFn  : BitVec 128 → BitVec 128 → BitVec 128
  mulFn  : BitVec 128 → BitVec 128 → BitVec 128
  divFn  : BitVec 128 → BitVec 128 → BitVec 128
  fmodFn : BitVec 128 → BitVec 128 → BitVec 128

/-- Derived `binary128` subtraction (`__subtf3(a, b) = __addtf3(a, -b)`). -/
@[expose] def F128Ops.subFn (ops : F128Ops) (a b : BitVec 128) : BitVec 128 :=
  ops.addFn a (f128Neg b)

/-- Pure result of musl's `decfloat` or `__floatscan`. -/
structure FloatscanResult where
  retVal        : BitVec 128
  consumed      : Nat
  errnoOpt      : Option (BitVec 32)
  didResetShlim : Bool

/-- Static atom address of musl's `decfloat` (`decfloatAtomId`). -/
@[expose] def decfloatAddr (pl : LinkPlacement) : BitVec 64 :=
  pl.atomAddr ⟨"floatscan", 4⟩

/-- Static atom address of musl's `scanexp` (`scanexpAtomId`). -/
@[expose] def floatscanScanexpAddr (pl : LinkPlacement) : BitVec 64 :=
  pl.atomAddr ⟨"floatscan", 3⟩

/-! ## 2. Exact IEEE-754 `binary128` & Power-of-10 Constants -/

@[expose] def f128LdblMax : BitVec 128 := 0x7ffeffffffffffffffffffffffffffff#128
@[expose] def f128LdblMin : BitVec 128 := 0x00010000000000000000000000000000#128
@[expose] def f128OneE9   : BitVec 128 := 0x401cdcd6500000000000000000000000#128
@[expose] def f128One     : BitVec 128 := 0x3fff0000000000000000000000000000#128
@[expose] def f128Two113  : BitVec 128 := 0x40700000000000000000000000000000#128
@[expose] def f128Half    : BitVec 128 := 0x3ffe0000000000000000000000000000#128
@[expose] def f128PosInf  : BitVec 128 := 0x7fff0000000000000000000000000000#128
@[expose] def f128NegInf  : BitVec 128 := 0xffff0000000000000000000000000000#128
@[expose] def f128QNaN    : BitVec 128 := 0x7fff8000000000000000000000000000#128
@[expose] def f128Sixteenth : BitVec 128 := 0x3ffb0000000000000000000000000000#128

/-- Musl `p10s[0..7]` table (`10^1 .. 10^8`). -/
@[expose] def decfloatP10s (i : Nat) : BitVec 32 :=
  match i with
  | 0 => 10#32
  | 1 => 100#32
  | 2 => 1000#32
  | 3 => 10000#32
  | 4 => 100000#32
  | 5 => 1000000#32
  | 6 => 10000000#32
  | 7 => 100000000#32
  | _ => 0#32

/-- Musl `CSWTCH.38` (`bits` for `prec = 0, 1, 2`: float=24, double=53, long double=113). -/
@[expose] def floatscanBits (prec : Nat) : BitVec 32 :=
  match prec with
  | 0 => 24#32
  | 1 => 53#32
  | _ => 113#32

/-- Musl `CSWTCH.39` (`emin` for `prec = 0, 1, 2`: -149, -1074, -16494). -/
@[expose] def floatscanEmin (prec : Nat) : BitVec 32 :=
  match prec with
  | 0 => BitVec.ofInt 32 (-149)
  | 1 => BitVec.ofInt 32 (-1074)
  | _ => BitVec.ofInt 32 (-16494)

/-- Double-precision signed-int multiply `f64ToF128 (fpMul64 (scvtf sign) rhs)` used by
    musl for signed zero (`rhs = 0.0`) and rounding nudges (`0.25`, `0.5`, `0.75`). -/
@[expose] def f128SignMulF64 (sign : BitVec 32) (rhsF64 : BitVec 64) : BitVec 128 :=
  f64ToF128 (Arm64.fpMul64 (Arm64.evalIntToFp64_32 false sign) rhsF64)

/-! ## 3. Stack 32-Bit Word-Array Helpers (`x[2048]` Ring Buffer) -/

/-- Contiguous little-endian 32-bit word array owned at `base`. -/
@[expose] def ptsToWords32 (base : BitVec 64) (arr : List (BitVec 32)) : SepProp :=
  ptsTo base .full (arr.flatMap leBytes32)

/-- Ring-buffer index membership (`i ∈ [a, z)` modulo 2048). -/
@[expose] def inRing2048 (a z i : Nat) : Prop :=
  i < 2048 ∧ (i + 2048 - a % 2048) % 2048 < (z + 2048 - a % 2048) % 2048

/-- Read element `i % 2048` of a 2048-element `List (BitVec 32)`. -/
@[expose] def ringGet (arr : List (BitVec 32)) (i : Nat) : BitVec 32 :=
  arr.getD (i % 2048) 0#32

/-- Write element `i % 2048` of a 2048-element `List (BitVec 32)`. -/
@[expose] def ringSet (arr : List (BitVec 32)) (i : Nat) (v : BitVec 32) : List (BitVec 32) :=
  arr.set (i % 2048) v

/-! ## 4. Pure `decfloat` Model -/

/-- Step 1a: skip leading `'0'` bytes starting with `c0` already read from `bs`.
    Returns `(nextByte, consumedFromBs, gotdig)`. -/
@[expose] def decfloatSkipZeros (c : BitVec 8) (gotdig : Bool) :
    List (BitVec 8) → BitVec 8 × Nat × Bool
  | [] => (c, 0, gotdig)
  | b :: rest =>
    if c = 0x30#8 then
      let (c', n, gd) := decfloatSkipZeros b true rest
      (c', n + 1, gd)
    else
      (c, 0, gotdig)

/-- Step 1b: skip fractional leading `'0'` bytes after `'.'`, decrementing `rp` for each `'0'`.
    Returns `(nextByte, consumedFromBs, rpDelta, gotdig)`. -/
@[expose] def decfloatSkipFracZeros (c : BitVec 8) (rp : BitVec 64) (gotdig : Bool) :
    List (BitVec 8) → BitVec 8 × Nat × BitVec 64 × Bool
  | [] => (c, 0, rp, gotdig)
  | b :: rest =>
    if c = 0x30#8 then
      let (c', n, rp', gd) := decfloatSkipFracZeros b (rp - 1#64) true rest
      (c', n + 1, rp', gd)
    else
      (c, 0, rp, gotdig)

/-- State of the `decfloat` base-`10^9` digit parsing loop (`+0114..+01cc`). -/
structure DecParseState where
  arr     : List (BitVec 32)
  k       : Nat
  j       : Nat
  l       : BitVec 64
  rp      : BitVec 64
  lastrp  : BitVec 32
  gotdig  : Bool
  gotrad  : Bool
  c       : BitVec 8
  consumed : Nat

/-- Step 2: parse significant decimal digits and optional `'.'` into base-`10^9` words. -/
@[expose] def decfloatParseDigits (st : DecParseState) : List (BitVec 8) → DecParseState
  | [] => st
  | b :: rest =>
    if st.c = 0x2e#8 then
      if st.gotrad then st
      else
        decfloatParseDigits
          { st with rp := st.l, gotrad := true, c := b, consumed := st.consumed + 1 }
          rest
    else if isAsciiDigitByte st.c then
      let d : BitVec 32 := BitVec.zeroExtend 32 (st.c - 0x30#8)
      let l' := st.l + 1#64
      if st.k ≤ 2044 then
        let lastrp' := if st.c = 0x30#8 then st.lastrp else BitVec.truncate 32 l'
        if st.j = 0 then
          let arr' := st.arr.set st.k d
          decfloatParseDigits
            { st with arr := arr', j := 1, l := l', lastrp := lastrp',
                      gotdig := true, c := b, consumed := st.consumed + 1 }
            rest
        else
          let old := st.arr.getD st.k 0#32
          let nv := old * 10#32 + d
          let arr' := st.arr.set st.k nv
          let j' := st.j + 1
          let (k', j'') := if j' = 9 then (st.k + 1, 0) else (st.k, j')
          decfloatParseDigits
            { st with arr := arr', k := k', j := j'', l := l', lastrp := lastrp',
                      gotdig := true, c := b, consumed := st.consumed + 1 }
            rest
      else
        let (arr', lastrp') :=
          if st.c = 0x30#8 then (st.arr, st.lastrp)
          else (st.arr.set 2044 (st.arr.getD 2044 0#32 ||| 1#32), 18396#32)
        decfloatParseDigits
          { st with arr := arr', l := l', lastrp := lastrp', c := b, consumed := st.consumed + 1 }
          rest
    else
      st

/-- Step 3c: pad the trailing partial limb `x[k]` by `10^(9 - j)` when `1 ≤ j ≤ 8`. -/
@[expose] def decfloatPadPartial (arr : List (BitVec 32)) (k j : Nat) : List (BitVec 32) × Nat :=
  if j = 0 then (arr, k)
  else if j ≤ 8 then
    let mul : BitVec 32 := decfloatP10s (8 - j)
    (arr.set k (arr.getD k 0#32 * mul), k + 1)
  else
    (arr, k + 1)

/-- Step 4a: drop trailing zero limbs from `z` down toward `0` (while `x[z-1] = 0`). -/
@[expose] def decfloatStripZeros (arr : List (BitVec 32)) : Nat → Nat
  | 0 => 0
  | z + 1 => if arr.getD z 0#32 = 0#32 then decfloatStripZeros arr z else z + 1

/-- Step 4b inner loop (`+0c98..+0cd8`): divide limbs `[0, z)` by `p10 = 10^(9 - rem)`. -/
@[expose] def decfloatAlign9Loop (arr : List (BitVec 32)) (p10 : BitVec 32) (z : Nat)
    (idx a : Nat) (rp : BitVec 32) (carry : BitVec 32) :
    List (BitVec 32) × Nat × Nat × BitVec 32 :=
  if idx < z then
    let cur := arr.getD idx 0#32
    let mul := BitVec.sdiv 1000000000#32 p10
    let q := BitVec.udiv cur p10
    let r := cur - q * p10
    let nv := q + carry
    let arr' := arr.set idx nv
    let carry' := mul * r
    let (a', rp') := if nv = 0#32 ∧ idx = a then ((a + 1) % 2048, rp - 9#32) else (a, rp)
    decfloatAlign9Loop arr' p10 z (idx + 1) a' rp' carry'
  else
    if carry = 0#32 then (arr, a, z, rp)
    else (arr.set z carry, a, z + 1, rp)
termination_by z - idx

/-- Step 4b: align `rp` modulo 9 (`+0c40..+0cd8`, `+03f4..+0408`). -/
@[expose] def decfloatAlign9 (arr : List (BitVec 32)) (z : Nat) (rp : BitVec 32) :
    List (BitVec 32) × Nat × Nat × BitVec 32 :=
  let remSigned := rp.toInt.tmod 9
  if remSigned = 0 then
    (arr, 0, z, rp)
  else
    let remAdj : Int := if rp.toInt < 0 then remSigned + 9 else remSigned
    let p10Idx := (8 - remAdj).toNat
    let p10 := decfloatP10s p10Idx
    let (arr', a', z', rp') := decfloatAlign9Loop arr p10 z 0 0 rp 0#32
    (arr', a', z', rp' - BitVec.ofInt 32 remAdj + 9#32)

/-- Exact single limb step of the `2^29` shift-left inner loop (`+0450..+0488`). -/
@[expose] def decfloatMul29Step (x : BitVec 32) (carry : BitVec 32) : BitVec 32 × BitVec 32 :=
  let tmp : BitVec 64 := BitVec.zeroExtend 64 carry + (BitVec.zeroExtend 64 x <<< 29)
  if tmp ≤ 1000000000#64 then
    (BitVec.truncate 32 tmp, 0#32)
  else
    let q : BitVec 32 := BitVec.truncate 32 (BitVec.ofNat 64 (tmp.toNat / 1000000000))
    let r : BitVec 32 := BitVec.truncate 32 tmp - q * 1000000000#32
    (r, q)

/-- Inner loop of `decfloat` shift-left (`+0434..+04b8`), walking backwards from `z - 1` down to `a`. -/
@[expose] def decfloatShiftLeftInner (arr : List (BitVec 32)) (a z : Nat)
    (steps : Nat) (cur : Nat) (carry : BitVec 32) :
    List (BitVec 32) × Nat × BitVec 32 :=
  match steps with
  | 0 => (arr, z, carry)
  | s + 1 =>
    let (nv, carry') := decfloatMul29Step (ringGet arr cur) carry
    let arr' := ringSet arr cur nv
    let z' := if cur = (z + 2047) % 2048 ∧ nv = 0#32 ∧ cur ≠ a then cur else z
    if cur = a then (arr', z', carry')
    else decfloatShiftLeftInner arr' a z' s ((cur + 2047) % 2048) carry'

/-- Single outer iteration of `decfloat` shift-left (`+04f0..+0520`). -/
@[expose] def decfloatShiftLeftOnce (arr : List (BitVec 32)) (a z : Nat)
    (rp e2 : BitVec 32) : List (BitVec 32) × Nat × Nat × BitVec 32 × BitVec 32 :=
  let ringLen := (z + 2048 - a % 2048) % 2048
  let start := (z + 2047) % 2048
  let (arr1, z1, carry) := decfloatShiftLeftInner arr (a % 2048) (z % 2048) ringLen start 0#32
  let e2' := e2 - 29#32
  if carry = 0#32 then
    (arr1, a % 2048, z1, rp, e2')
  else
    let a' := (a + 2047) % 2048
    let rp' := rp + 9#32
    if z1 = a' then
      let prev := (z1 + 2047) % 2048
      let prev2 := (prev + 2047) % 2048
      let arr2 := ringSet arr1 prev2 (ringGet arr1 prev2 ||| ringGet arr1 prev)
      (ringSet arr2 a' carry, a', prev, rp', e2')
    else
      (ringSet arr1 a' carry, a', z1, rp', e2')

/-- Condition to keep running `decfloat` shift-left (`rp < 36 ∨ (rp = 36 ∧ x[a] ≤ 10384592)`). -/
@[expose] def decfloatNeedShiftLeft (arr : List (BitVec 32)) (a : Nat) (rp : BitVec 32) : Bool :=
  decide (rp.toInt < 36) || (decide (rp = 36#32) && decide ((ringGet arr a).toNat ≤ 10384592))

/-- Bounded-fuel wrapper for `decfloat` shift-left (proved exact for `fuel ≥ 2 * (40 - rp / 9) + 2`). -/
@[expose] def decfloatShiftLeftFuel (arr : List (BitVec 32)) (a z : Nat)
    (rp e2 : BitVec 32) : Nat → List (BitVec 32) × Nat × Nat × BitVec 32 × BitVec 32
  | 0 => (arr, a, z, rp, e2)
  | fuel + 1 =>
    if decfloatNeedShiftLeft arr a rp then
      let (arr', a', z', rp', e2') := decfloatShiftLeftOnce arr a z rp e2
      decfloatShiftLeftFuel arr' a' z' rp' e2' fuel
    else
      (arr, a, z, rp, e2)

/-- Test whether the top 4 limbs `x[a..a+3]` strictly exceed `2^113 - 1` (`+059c..+061c`). -/
@[expose] def decfloatExceeds2_113 (arr : List (BitVec 32)) (a z : Nat) (rp : BitVec 32) : Bool :=
  if a % 2048 = z % 2048 then decide (rp ≠ 36#32)
  else
    let w0 := (ringGet arr a).toNat
    if w0 ≤ 10384592 then decide (rp ≠ 36#32)
    else if w0 ≠ 10384593 then true
    else
      let i1 := (a + 1) % 2048
      if i1 = z % 2048 then decide (rp ≠ 36#32)
      else
        let w1 := (ringGet arr i1).toNat
        if w1 ≤ 717069654 then decide (rp ≠ 36#32)
        else if w1 ≠ 717069655 then true
        else
          let i2 := (a + 2) % 2048
          if i2 = z % 2048 then decide (rp ≠ 36#32)
          else
            let w2 := (ringGet arr i2).toNat
            if w2 ≤ 257060991 then decide (rp ≠ 36#32)
            else if w2 ≠ 257060992 then true
            else
              let i3 := (a + 3) % 2048
              if i3 = z % 2048 then decide (rp ≠ 36#32)
              else
                let w3 := (ringGet arr i3).toNat
                if w3 > 658440191 then true
                else decide (rp ≠ 36#32)

/-- Inner loop of `decfloat` shift-right (`+0640..+0680`), walking forwards from `a` to `z`. -/
@[expose] def decfloatShiftRightInner (arr : List (BitVec 32)) (a z : Nat)
    (sh : Nat) (mask mul : BitVec 32) (steps : Nat) (cur : Nat)
    (rp : BitVec 32) (carry : BitVec 32) :
    List (BitVec 32) × Nat × BitVec 32 × BitVec 32 :=
  match steps with
  | 0 => (arr, a, rp, carry)
  | s + 1 =>
    let curVal := ringGet arr cur
    let rem := curVal &&& mask
    let nv := (curVal >>> sh) + carry
    let arr' := ringSet arr cur nv
    let carry' := rem * mul
    let (a', rp') := if nv = 0#32 ∧ cur = a then ((a + 1) % 2048, rp - 9#32) else (a, rp)
    decfloatShiftRightInner arr' a' z sh mask mul s ((cur + 1) % 2048) rp' carry'

/-- Single outer iteration of `decfloat` shift-right (`+0620..+0698`). -/
@[expose] def decfloatShiftRightOnce (arr : List (BitVec 32)) (a z : Nat)
    (rp e2 : BitVec 32) : List (BitVec 32) × Nat × Nat × BitVec 32 × BitVec 32 :=
  let (sh, mask, mul) :=
    if rp.toInt ≤ 45 then (1, 1#32, 500000000#32) else (9, 511#32, 1953125#32)
  let e2' := e2 + BitVec.ofNat 32 sh
  let ringLen := (z + 2048 - a % 2048) % 2048
  let (arr1, a1, rp1, carry) :=
    decfloatShiftRightInner arr (a % 2048) (z % 2048) sh mask mul ringLen (a % 2048) rp 0#32
  if carry = 0#32 then
    (arr1, a1, z % 2048, rp1, e2')
  else
    let zNext := (z + 1) % 2048
    if zNext = a1 then
      let prev := (z + 2047) % 2048
      (ringSet arr1 prev (ringGet arr1 prev ||| 1#32), a1, z % 2048, rp1, e2')
    else
      (ringSet arr1 (z % 2048) carry, a1, zNext, rp1, e2')

/-- Bounded-fuel wrapper for `decfloat` shift-right. -/
@[expose] def decfloatShiftRightFuel (arr : List (BitVec 32)) (a z : Nat)
    (rp e2 : BitVec 32) : Nat → List (BitVec 32) × Nat × Nat × BitVec 32 × BitVec 32
  | 0 => (arr, a, z, rp, e2)
  | fuel + 1 =>
    if decfloatExceeds2_113 arr a z rp then
      let (arr', a', z', rp', e2') := decfloatShiftRightOnce arr a z rp e2
      decfloatShiftRightFuel arr' a' z' rp' e2' fuel
    else
      (arr, a, z, rp, e2)

/-- Step 5: extract 4 normalized limbs into `binary128`, round for `(bits, emin)`,
    determine `ERANGE`, and apply `scalbnl` (`+069c..+0ac4`). -/
@[expose] def decfloatRound (ops : F128Ops) (arr : List (BitVec 32)) (a z : Nat)
    (bits emin sign e2 : BitVec 32) : BitVec 128 × Option (BitVec 32) :=
  -- Ensure at least 4 words starting at `a` (zero-padding at `z` if needed)
  let (arr0, z0) := if a % 2048 = z % 2048 then (ringSet arr (z % 2048) 0#32, (z + 1) % 2048) else (arr, z % 2048)
  let y0 := ops.addFn (f128OfUInt32 (ringGet arr0 a)) 0#128
  let i1 := (a + 1) % 2048
  let (arr1, z1) := if i1 = z0 then (ringSet arr0 z0 0#32, (z0 + 1) % 2048) else (arr0, z0)
  let y1 := ops.addFn (f128OfUInt32 (ringGet arr1 i1)) (ops.mulFn y0 f128OneE9)
  let i2 := (a + 2) % 2048
  let (arr2, z2) := if i2 = z1 then (ringSet arr1 z1 0#32, (z1 + 1) % 2048) else (arr1, z1)
  let y2 := ops.addFn (f128OfUInt32 (ringGet arr2 i2)) (ops.mulFn y1 f128OneE9)
  let i3 := (a + 3) % 2048
  let (arr3, z3) := if i3 = z2 then (ringSet arr2 z2 0#32, (z2 + 1) % 2048) else (arr2, z2)
  let y3 := ops.addFn (f128OfUInt32 (ringGet arr3 i3)) (ops.mulFn y2 f128OneE9)
  let signF := f128OfInt32 sign
  let yInit := ops.mulFn y3 signF
  let e2Plus113 : BitVec 32 := e2 + 113#32
  let bitsSub : BitVec 32 := e2Plus113 - emin
  let (bits', tiny0) :=
    if bits.toInt ≤ bitsSub.toInt then (bits, false)
    else if bitsSub.msb then (0#32, true)
    else (bitsSub, true)
  let (yPre, frac0, roundTerm) :=
    if 112 < bits'.toInt then
      (yInit, 0#128, 0#128)
    else
      let r1 := f64ToF128 (scalbnF64Model 0x3ff0000000000000#64 (225#32 - bits'))
      let rt := f128Copysign r1 yInit
      let modArg := f64ToF128 (scalbnF64Model 0x3ff0000000000000#64 (113#32 - bits'))
      let rem := ops.fmodFn yInit modArg
      let ySub := ops.subFn yInit rem
      let yPlus := ops.addFn rt ySub
      (yPlus, rem, rt)
  let i4 := (a + 4) % 2048
  let frac1 :=
    if i4 = z3 then frac0
    else
      let w4 := (ringGet arr3 i4).toNat
      if w4 ≤ 499999999 then
        if w4 = 0 ∧ (a + 5) % 2048 = z3 then frac0
        else ops.addFn frac0 (f128SignMulF64 sign 0x3fd0000000000000#64) -- 0.25
      else if w4 = 500000000 then
        let rhs := if (a + 5) % 2048 = z3 then 0x3fe0000000000000#64 else 0x3fe8000000000000#64
        ops.addFn frac0 (f128SignMulF64 sign rhs) -- 0.5 or 0.75
      else
        ops.addFn frac0 (f128SignMulF64 sign 0x3fe8000000000000#64) -- 0.75
  let frac2 :=
    if i4 ≠ z3 ∧ 1 < (113#32 - bits').toInt then
      if f128CmpLe (ops.fmodFn frac1 f128One) 0#128 = 0#32 then
        ops.addFn frac1 f128One
      else frac1
    else frac1
  let yRounded := ops.subFn (ops.addFn yPre frac2) roundTerm
  let emax : BitVec 32 := (0#32 - emin) - bits
  let e2Abs : BitVec 32 := e2Plus113 &&& 0x7fffffff#32
  if e2Abs.toInt < (emax - 1#32).toInt then
    (scalbnlModel ops.mulFn yRounded e2, none)
  else
    let (yFinal, e2Final, tiny1) :=
      if (f128CmpGe (f128Abs yRounded) f128Two113).msb then
        (yRounded, e2, tiny0)
      else
        (ops.mulFn yRounded f128Half, e2 + 1#32, if bitsSub = bits' then false else tiny0)
    let isErr : Bool :=
      if (emax + 3#32).toInt ≤ (e2Final + 112#32).toInt then true
      else tiny1 && decide (f128CmpLe frac2 0#128 ≠ 0#32)
    (scalbnlModel ops.mulFn yFinal e2Final, if isErr then some 34#32 else none)

/-- Complete pure model of musl's `decfloat(f, c0, bits, emin, sign, pok)`. -/
@[expose] def decfloatPure (ops : F128Ops) (bs : List (BitVec 8)) (c0 : BitVec 8)
    (bits emin sign pok : BitVec 32) : FloatscanResult :=
  let (c1, n1, gd1) := decfloatSkipZeros c0 false bs
  let bs1 := bs.drop n1
  let (c2, n2, rp0, gd2, gr2) :=
    if c1 = 0x2e#8 then
      match bs1 with
      | [] => (c1, 0, 0#64, gd1, true)
      | b :: rest =>
        let (c', m, rp', gd') := decfloatSkipFracZeros b 0#64 gd1 rest
        (c', m + 1, rp', gd', true)
    else
      (c1, 0, 0#64, gd1, false)
  let bs2 := bs1.drop n2
  let initSt : DecParseState :=
    { arr := List.replicate 2048 0#32, k := 0, j := 0, l := 0#64, rp := rp0,
      lastrp := 0#32, gotdig := gd2, gotrad := gr2, c := c2, consumed := 1 + n1 + n2 }
  let st := decfloatParseDigits initSt bs2
  let rp1 := if st.gotrad then st.rp else st.l
  if !st.gotdig then
    { retVal := 0#128, consumed := st.consumed - 1, errnoOpt := some 22#32, didResetShlim := true }
  else
    let bsAfter := bs.drop (st.consumed - 1)
    let (rp2, consAfter, abortShlim) :=
      if (st.c ||| 0x20#8) = 0x65#8 then
        let (eVal, eCons) := scanexpPure bsAfter pok
        if eVal = 0x8000000000000000#64 then
          if pok ≠ 0#32 then (rp1, st.consumed + eCons - 1, false)
          else (rp1, st.consumed + eCons, true)
        else
          (rp1 + eVal, st.consumed + eCons, false)
      else
        (rp1, st.consumed - 1, false)
    if abortShlim then
      { retVal := 0#128, consumed := consAfter, errnoOpt := none, didResetShlim := true }
    else
      let x0 := st.arr.getD 0 0#32
      if x0 = 0#32 then
        { retVal := f128SignMulF64 sign 0#64, consumed := consAfter,
          errnoOpt := none, didResetShlim := false }
      else if st.l = rp2 ∧ st.l.toInt ≤ 9 ∧ (30 < bits.toInt ∨ (x0 >>> bits.toNat) = 0#32) then
        { retVal := ops.mulFn (f128OfInt32 sign) (f128OfUInt32 x0), consumed := consAfter,
          errnoOpt := none, didResetShlim := false }
      else
        let signF := f128OfInt32 sign
        let maxRp : Int := -(emin.toInt.tdiv 2)
        if maxRp < rp2.toInt then
          { retVal := ops.mulFn (ops.mulFn signF f128LdblMax) f128LdblMax, consumed := consAfter,
            errnoOpt := some 34#32, didResetShlim := false }
        else if rp2.toInt < emin.toInt - 226 then
          { retVal := ops.mulFn (ops.mulFn signF f128LdblMin) f128LdblMin, consumed := consAfter,
            errnoOpt := some 34#32, didResetShlim := false }
        else
          let (arrP, kP) := decfloatPadPartial st.arr st.k st.j
          let rp32 := BitVec.truncate 32 rp2
          let minRp8 := if rp32.toInt ≤ 8 then rp32.toInt else 8
          let canSmall :=
            st.lastrp.toInt ≤ minRp8 ∧ rp2.toInt ≤ 17 ∧
            (rp32.toInt ≤ 9 ∨
              let sh := bits.toInt - 3 * (rp32.toInt - 9)
              30 < sh ∨ (arrP.getD 0 0#32 >>> sh.toNat) = 0#32)
          if canSmall then
            let x0P := arrP.getD 0 0#32
            let rv :=
              if rp2 = 9#64 then ops.mulFn (f128OfUInt32 x0P) signF
              else if rp32.toInt ≤ 8 then
                ops.divFn (ops.mulFn (f128OfUInt32 x0P) signF)
                  (f128OfInt32 (decfloatP10s (8 - rp32.toInt).toNat))
              else
                ops.mulFn (f128OfInt32 (decfloatP10s (rp32.toInt - 10).toNat))
                  (ops.mulFn (f128OfUInt32 x0P) signF)
            { retVal := rv, consumed := consAfter, errnoOpt := none, didResetShlim := false }
          else
            let zStrip := decfloatStripZeros arrP kP
            let (arrA, aA, zA, rpA) := decfloatAlign9 arrP zStrip rp32
            let (arrL, aL, zL, rpL, e2L) := decfloatShiftLeftFuel arrA aA zA rpA 0#32 6000
            let (arrR, aR, zR, _, e2R) := decfloatShiftRightFuel arrL aL zL rpL e2L 60000
            let (rv, eo) := decfloatRound ops arrR aR zR bits emin sign e2R
            { retVal := rv, consumed := consAfter, errnoOpt := eo, didResetShlim := false }

/-! ## 5. Pure `__floatscan` Model (Hexfloat, Inf, NaN, Decimal Dispatch) -/

/-- Hex digit test (`'0'..'9'`, `'a'..'f'`, `'A'..'F'`). -/
@[expose] def isAsciiHexByte (b : BitVec 8) : Bool :=
  isAsciiDigitByte b || decide ((((b ||| 0x20#8) - 0x61#8).toNat) ≤ 5)

/-- Value of an ASCII hex digit (`0..15`). -/
@[expose] def asciiHexVal (b : BitVec 8) : BitVec 32 :=
  if b.toNat ≤ 0x39 then BitVec.zeroExtend 32 (b - 0x30#8)
  else BitVec.zeroExtend 32 ((b ||| 0x20#8) - 0x57#8)

/-- NaN n-char-sequence byte test (`[A-Za-z0-9_]`). -/
@[expose] def isNanSeqByte (b : BitVec 8) : Bool :=
  let up := b &&& 0xdf#8
  decide ((up - 0x41#8).toNat ≤ 25) || isAsciiDigitByte b || decide (b = 0x5f#8)

/-- Hexfloat digit accumulation state (`+052c..+0640`). -/
structure HexParseState where
  mant    : BitVec 32
  frac    : BitVec 128
  scale   : BitVec 128
  dcount  : BitVec 64
  rp      : BitVec 64
  gotrad  : Bool
  gotdig  : Bool
  inexact : Bool
  c       : BitVec 8
  consumed : Nat

/-- Parse hex mantissa digits and optional `'.'` (`+052c..+0640`). -/
@[expose] def floatscanHexDigits (ops : F128Ops) (st : HexParseState) :
    List (BitVec 8) → HexParseState
  | [] => st
  | b :: rest =>
    if st.c = 0x2e#8 then
      if st.gotrad then st
      else
        floatscanHexDigits ops
          { st with rp := st.dcount, gotrad := true, c := b, consumed := st.consumed + 1 }
          rest
    else if isAsciiHexByte st.c then
      let d := asciiHexVal st.c
      let (mant', frac', scale', inexact') :=
        if st.dcount.toInt ≤ 7 then
          ((st.mant <<< 4) + d, st.frac, st.scale, st.inexact)
        else if st.dcount.toInt ≤ 28 then
          let sc' := ops.mulFn st.scale f128Sixteenth
          let fr' := ops.addFn st.frac (ops.mulFn (f128OfInt32 d) sc')
          (st.mant, fr', sc', st.inexact)
        else if d ≠ 0#32 ∧ !st.inexact then
          let fr' := ops.addFn st.frac (ops.mulFn st.scale f128Half)
          (st.mant, fr', st.scale, true)
        else
          (st.mant, st.frac, st.scale, st.inexact)
      floatscanHexDigits ops
        { st with mant := mant', frac := frac', scale := scale', inexact := inexact',
                  dcount := st.dcount + 1#64, gotdig := true, c := b, consumed := st.consumed + 1 }
        rest
    else
      st

/-- Normalize nonzero 32-bit hex mantissa `mant` until MSB (`bit 31`) is set (`+0820..+087c`). -/
@[expose] def floatscanHexNorm (ops : F128Ops) (mant : BitVec 32) (frac : BitVec 128)
    (e2 : BitVec 64) : Nat → BitVec 32 × BitVec 128 × BitVec 64
  | 0 => (mant, frac, e2)
  | fuel + 1 =>
    if mant.msb then (mant, frac, e2)
    else
      let mant1 := mant <<< 1
      let geHalf := !(f128CmpGe frac f128Half).msb
      let (mant2, frac') :=
        if geHalf then (mant1 + 1#32, ops.addFn frac (ops.subFn frac f128One))
        else (mant1, ops.addFn frac frac)
      floatscanHexNorm ops mant2 frac' (e2 - 1#64) fuel

/-- Pure model of the inlined `hexfloat` branch of `__floatscan` (`+0404..+09a8`). -/
@[expose] def floatscanHexPure (ops : F128Ops) (bs : List (BitVec 8))
    (bits emin sign pok : BitVec 32) : FloatscanResult :=
  match bs with
  | [] => { retVal := 0#128, consumed := 0, errnoOpt := none, didResetShlim := true }
  | b0 :: rest0 =>
    let (c1, n1, gd1) := decfloatSkipZeros b0 false rest0
    let bs1 := rest0.drop n1
    let (c2, n2, rp0, gd2, gr2) :=
      if c1 = 0x2e#8 then
        match bs1 with
        | [] => (c1, 0, 0#64, gd1, true)
        | b :: rest =>
          let (c', m, rp', gd') := decfloatSkipFracZeros b 0#64 gd1 rest
          (c', m + 1, rp', gd', true)
      else
        (c1, 0, 0#64, gd1, false)
    let bs2 := bs1.drop n2
    let st0 : HexParseState :=
      { mant := 0#32, frac := 0#128, scale := f128One, dcount := 0#64, rp := rp0,
        gotrad := gr2, gotdig := gd2, inexact := false, c := c2, consumed := 3 + n1 + n2 }
    let st := floatscanHexDigits ops st0 bs2
    if !st.gotdig then
      let consErr :=
        if pok ≠ 0#32 then
          if st.gotrad then st.consumed - 3 else st.consumed - 2
        else st.consumed - 1
      { retVal := f128SignMulF64 sign 0#64, consumed := consErr,
        errnoOpt := none, didResetShlim := pok = 0#32 }
    else
      let rp1 := if st.gotrad then st.rp else st.dcount
      let mantSh :=
        if st.dcount.toInt ≤ 7 then st.mant <<< (4 * (8 - st.dcount.toNat))
        else st.mant
      let bsAfter := bs.drop (st.consumed - 2)
      let (expVal, consAfter, abortShlim) :=
        if (st.c ||| 0x20#8) = 0x70#8 then
          let (e, ec) := scanexpPure bsAfter pok
          if e = 0x8000000000000000#64 then
            if pok ≠ 0#32 then (0#64, st.consumed + ec - 1, false)
            else (0#64, st.consumed + ec, true)
          else
            (e, st.consumed + ec, false)
        else
          (0#64, st.consumed - 1, false)
      if abortShlim then
        { retVal := 0#128, consumed := consAfter, errnoOpt := none, didResetShlim := true }
      else if mantSh = 0#32 then
        { retVal := f128SignMulF64 sign 0#64, consumed := consAfter,
          errnoOpt := none, didResetShlim := false }
      else
        let e2Init : BitVec 64 := expVal + ((rp1 - 8#64) <<< 2)
        if (-emin.toInt) < e2Init.toInt then
          let sF := f128OfInt32 sign
          { retVal := ops.mulFn (ops.mulFn sF f128LdblMax) f128LdblMax,
            consumed := consAfter, errnoOpt := some 34#32, didResetShlim := false }
        else if e2Init.toInt < emin.toInt - 226 then
          let sF := f128OfInt32 sign
          { retVal := ops.mulFn (ops.mulFn sF f128LdblMin) f128LdblMin,
            consumed := consAfter, errnoOpt := some 34#32, didResetShlim := false }
        else
          let (mantN, fracN, e2N) := floatscanHexNorm ops mantSh st.frac e2Init 32
          let bitsSub := e2N.toInt + 32 - emin.toInt
          let bits' : BitVec 32 :=
            if bits.toInt ≤ bitsSub then bits
            else if bitsSub < 0 then 0#32
            else BitVec.ofInt 32 bitsSub
          let roundTerm :=
            if 112 < bits'.toInt then 0#128
            else
              let r1 := f64ToF128 (scalbnF64Model 0x3ff0000000000000#64 (144#32 - bits'))
              f128Copysign r1 (f128OfInt32 sign)
          let (mantR, fracR) :=
            if bits'.toInt ≤ 31 ∧ f128CmpLe fracN 0#128 ≠ 0#32 ∧ (mantN &&& 1#32) = 0#32 then
              (mantN + 1#32, 0#128)
            else
              (mantN, fracN)
          let signF := f128OfInt32 sign
          let yFrac := ops.mulFn signF fracR
          let yMant := ops.mulFn (f128OfUInt32 mantR) signF
          let yFinal := ops.subFn (ops.addFn (ops.addFn yMant roundTerm) yFrac) roundTerm
          let isErr := f128CmpLe yFinal 0#128 = 0#32
          { retVal := scalbnlModel ops.mulFn yFinal (BitVec.truncate 32 e2N),
            consumed := consAfter,
            errnoOpt := if isErr then some 34#32 else none,
            didResetShlim := false }

/-- Consume `nan(...)` n-char sequence after `'('` has been read (`+0378..+03ec`). -/
@[expose] def floatscanNanSeq (cnt : Nat) : List (BitVec 8) → Bool × Nat
  | [] => (false, cnt)
  | b :: rest =>
    if isNanSeqByte b then floatscanNanSeq (cnt + 1) rest
    else if b = 0x29#8 then (true, cnt + 1)
    else (false, cnt + 1)

/-- Complete pure model of musl's `__floatscan(f, prec, pok)` over a NUL-terminated buffer `bs`. -/
@[expose] def floatscanPure (ops : F128Ops) (bs : List (BitVec 8))
    (prec pok : BitVec 32) : FloatscanResult :=
  if 2 < prec.toNat then
    { retVal := 0#128, consumed := 0, errnoOpt := none, didResetShlim := false }
  else
    let bits := floatscanBits prec.toNat
    let emin := floatscanEmin prec.toNat
    let spIdx := countSpaces bs
    match bs.drop spIdx with
    | [] => { retVal := 0#128, consumed := spIdx, errnoOpt := some 22#32, didResetShlim := true }
    | b0 :: rest0 =>
      let (sign, infVal, cIdx, afterSign) :=
        if b0 = 0x2d#8 then (BitVec.ofInt 32 (-1), f128NegInf, spIdx + 1, rest0)
        else if b0 = 0x2b#8 then (1#32, f128PosInf, spIdx + 1, rest0)
        else (1#32, f128PosInf, spIdx, b0 :: rest0)
      match afterSign with
      | [] => { retVal := 0#128, consumed := cIdx, errnoOpt := some 22#32, didResetShlim := true }
      | c0 :: rest1 =>
        let lo0 := c0 ||| 0x20#8
        if lo0 = 0x69#8 then -- 'i'/'I': inf / infinity
          match rest1 with
          | c1 :: c2 :: rest3 =>
            if (c1 ||| 0x20#8) = 0x6e#8 ∧ (c2 ||| 0x20#8) = 0x66#8 then
              match rest3 with
              | c3 :: rest4 =>
                if (c3 ||| 0x20#8) = 0x69#8 then
                  match rest4 with
                  | c4 :: rest5 =>
                    if (c4 ||| 0x20#8) = 0x6e#8 then
                      match rest5 with
                      | c5 :: rest6 =>
                        if (c5 ||| 0x20#8) = 0x69#8 then
                          match rest6 with
                          | c6 :: rest7 =>
                            if (c6 ||| 0x20#8) = 0x74#8 then
                              match rest7 with
                              | c7 :: _ =>
                                if (c7 ||| 0x20#8) = 0x79#8 then
                                  { retVal := infVal, consumed := cIdx + 8, errnoOpt := none, didResetShlim := false }
                                else if pok ≠ 0#32 then
                                  { retVal := infVal, consumed := cIdx + 3, errnoOpt := none, didResetShlim := false }
                                else
                                  { retVal := 0#128, consumed := cIdx + 7, errnoOpt := some 22#32, didResetShlim := true }
                              | [] => { retVal := 0#128, consumed := cIdx + 7, errnoOpt := some 22#32, didResetShlim := true }
                            else if pok ≠ 0#32 then
                              { retVal := infVal, consumed := cIdx + 3, errnoOpt := none, didResetShlim := false }
                            else
                              { retVal := 0#128, consumed := cIdx + 6, errnoOpt := some 22#32, didResetShlim := true }
                          | [] => { retVal := 0#128, consumed := cIdx + 6, errnoOpt := some 22#32, didResetShlim := true }
                        else if pok ≠ 0#32 then
                          { retVal := infVal, consumed := cIdx + 3, errnoOpt := none, didResetShlim := false }
                        else
                          { retVal := 0#128, consumed := cIdx + 5, errnoOpt := some 22#32, didResetShlim := true }
                      | [] => { retVal := 0#128, consumed := cIdx + 5, errnoOpt := some 22#32, didResetShlim := true }
                    else if pok ≠ 0#32 then
                      { retVal := infVal, consumed := cIdx + 3, errnoOpt := none, didResetShlim := false }
                    else
                      { retVal := 0#128, consumed := cIdx + 4, errnoOpt := some 22#32, didResetShlim := true }
                  | [] => { retVal := 0#128, consumed := cIdx + 4, errnoOpt := some 22#32, didResetShlim := true }
                else
                  { retVal := infVal, consumed := cIdx + 3, errnoOpt := none, didResetShlim := false }
              | [] => { retVal := infVal, consumed := cIdx + 3, errnoOpt := none, didResetShlim := false }
            else if (c1 ||| 0x20#8) ≠ 0x6e#8 then
              { retVal := 0#128, consumed := cIdx + 1, errnoOpt := some 22#32, didResetShlim := true }
            else
              { retVal := 0#128, consumed := cIdx + 2, errnoOpt := some 22#32, didResetShlim := true }
          | _ => { retVal := 0#128, consumed := cIdx + 1, errnoOpt := some 22#32, didResetShlim := true }
        else if lo0 = 0x6e#8 then -- 'n'/'N': nan / nan(...)
          match rest1 with
          | c1 :: c2 :: rest3 =>
            if (c1 ||| 0x20#8) = 0x61#8 ∧ (c2 ||| 0x20#8) = 0x6e#8 then
              match rest3 with
              | c3 :: rest4 =>
                if c3 = 0x28#8 then
                  let (okParen, seqLen) := floatscanNanSeq 0 rest4
                  if okParen then
                    { retVal := f128QNaN, consumed := cIdx + 4 + seqLen, errnoOpt := none, didResetShlim := false }
                  else if pok ≠ 0#32 then
                    { retVal := f128QNaN, consumed := cIdx + 3, errnoOpt := none, didResetShlim := false }
                  else
                    { retVal := 0#128, consumed := cIdx + 3 + seqLen, errnoOpt := some 22#32, didResetShlim := true }
                else
                  { retVal := f128QNaN, consumed := cIdx + 3, errnoOpt := none, didResetShlim := false }
              | [] => { retVal := f128QNaN, consumed := cIdx + 3, errnoOpt := none, didResetShlim := false }
            else if (c1 ||| 0x20#8) ≠ 0x61#8 then
              { retVal := 0#128, consumed := cIdx + 1, errnoOpt := some 22#32, didResetShlim := true }
            else
              { retVal := 0#128, consumed := cIdx + 2, errnoOpt := some 22#32, didResetShlim := true }
          | _ => { retVal := 0#128, consumed := cIdx + 1, errnoOpt := some 22#32, didResetShlim := true }
        else if c0 = 0x30#8 then
          match rest1 with
          | c1 :: rest2 =>
            if (c1 ||| 0x20#8) = 0x78#8 then
              let hr := floatscanHexPure ops rest2 bits emin sign pok
              { hr with consumed := cIdx + hr.consumed }
            else
              let dr := decfloatPure ops rest1 c0 bits emin sign pok
              { dr with consumed := cIdx + dr.consumed }
          | [] =>
            let dr := decfloatPure ops [] c0 bits emin sign pok
            { dr with consumed := cIdx + dr.consumed }
        else
          let dr := decfloatPure ops rest1 c0 bits emin sign pok
          { dr with consumed := cIdx + dr.consumed }

/-! ## 6. Reusable Memory-Focus Theorems for `ptsToWords32` -/

theorem length_flatMap_leBytes32 (arr : List (BitVec 32)) :
    (arr.flatMap leBytes32).length = 4 * arr.length := by
  induction arr with
  | nil => simp
  | cons w ws ih => simp [leBytes32, ih]; omega

theorem ptsTo_focus_u32_at {base : BitVec 64} {arr : List (BitVec 32)}
    (idx : Nat) (hlt : idx < arr.length) (hbd : base.toNat + 4 * arr.length ≤ 2 ^ 64) :
    ptsToWords32 base arr ⊢
      ptsTo (base + BitVec.ofNat 64 (4 * idx)) .full (leBytes32 (arr[idx]'hlt)) ∗
      sepExists fun R => R ∗
        ⌜∀ v : BitVec 32,
          ptsTo (base + BitVec.ofNat 64 (4 * idx)) .full (leBytes32 v) ∗ R ⊢
            ptsToWords32 base (arr.set idx v)⌝ := by
  have hSplit : ∀ v : BitVec 32,
      (arr.set idx v).flatMap leBytes32 =
        (arr.take idx).flatMap leBytes32 ++ (leBytes32 v ++ (arr.drop (idx + 1)).flatMap leBytes32) := by
    intro v
    have hSet : arr.set idx v = arr.take idx ++ [v] ++ arr.drop (idx + 1) := by
      rw [List.set_eq_take_append_cons_drop]; simp [hlt, List.append_assoc]
    rw [hSet, List.flatMap_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.append_assoc]
  have hOrig : arr.flatMap leBytes32 =
      (arr.take idx).flatMap leBytes32 ++ (leBytes32 (arr[idx]'hlt) ++ (arr.drop (idx + 1)).flatMap leBytes32) := by
    have h := hSplit (arr[idx]'hlt)
    rwa [List.set_getElem_self] at h
  have hLenTake : ((arr.take idx).flatMap leBytes32).length = 4 * idx := by
    rw [length_flatMap_leBytes32, List.length_take]; omega
  have hLenDrop : ((arr.drop (idx + 1)).flatMap leBytes32).length = 4 * (arr.length - (idx + 1)) := by
    rw [length_flatMap_leBytes32, List.length_drop]
  have hLenCur : ∀ v : BitVec 32, (leBytes32 v).length = 4 := by intro v; simp [leBytes32]
  have hBaseEq : base + BitVec.ofNat 64 (4 * idx) + BitVec.ofNat 64 4 =
      base + BitVec.ofNat 64 (4 * idx + 4) := by bv_omega
  unfold ptsToWords32
  rw [show ptsTo base .full (arr.flatMap leBytes32) =
      ptsTo base .full ((arr.take idx).flatMap leBytes32 ++
        (leBytes32 (arr[idx]'hlt) ++ (arr.drop (idx + 1)).flatMap leBytes32)) from
      congrArg (ptsTo base .full) hOrig]
  rw [ptsTo_append (by simp only [List.length_append, hLenTake, hLenCur, hLenDrop]; omega), hLenTake,
      ptsTo_append (by simp only [hLenCur, hLenDrop]; bv_omega), hLenCur, hBaseEq]
  let R := ptsTo base .full ((arr.take idx).flatMap leBytes32) ∗
           ptsTo (base + BitVec.ofNat 64 (4 * idx + 4)) .full ((arr.drop (idx + 1)).flatMap leBytes32)
  refine Entails.trans (by dsimp only [R]; sep_perm : _ ⊢ ptsTo (base + BitVec.ofNat 64 (4 * idx)) .full (leBytes32 (arr[idx]'hlt)) ∗ R)
    (sepConj_mono (Entails.refl _) (Entails.trans ?_ (sepExists_intro _ R)))
  refine Entails.trans (by sep_perm : _ ⊢ R ∗ emp)
    (sepConj_mono (Entails.refl _) (pure_intro fun v => by
      rw [hSplit v, ptsTo_append (by simp only [List.length_append, hLenTake, hLenCur, hLenDrop]; omega), hLenTake,
          ptsTo_append (by simp only [hLenCur, hLenDrop]; bv_omega), hLenCur, hBaseEq]
      dsimp only [R]; sep_perm))

theorem ptsToWords32_to_uninit {base : BitVec 64} (arr : List (BitVec 32)) :
    ptsToWords32 base arr ⊢ |==> ptsToUninit base (4 * arr.length) := by
  unfold ptsToWords32
  exact stackFrame_ptsTo_to_uninit_len (addr := base) (bs := arr.flatMap leBytes32)
    (len := 4 * arr.length) (length_flatMap_leBytes32 arr)

end

end VerifiedLibraries.MuslRust
