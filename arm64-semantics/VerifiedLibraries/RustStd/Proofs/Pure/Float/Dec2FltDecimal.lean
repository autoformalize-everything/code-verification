/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Pure.Float.Dec2FltCore
import VerifiedLibraries.RustStd.Proofs.Pure.Float.Dec2FltTableProps
import VerifiedLibraries.RustStd.Proofs.Pure.Float.Dec2FltRel

/-!
# Pure Model of `core::num::dec2flt::decimal_seq` (`Dec2FltDecimal`)

- **Role**: Machine-free pure proof module for `VerifiedLibraries.RustStd` (`core::num::dec2flt`).
- **Contents**:
  1. Pure bit-exact models of Rust `dec2flt::decimal_seq`: `PureDecSeq`, `PureDecSeq.WF`,
     `pureDecimalRound`, `pureDecimalRightShift`, `pureDecimalLeftShift`, `pureParseDecimalSeq`,
     and `pureDecimalToF64`.
  2. Preservation of `PureDecSeq.WF` across all operations (on arbitrary input byte slices).
  3. Exact 768-digit dyadic-lower-bound invariance (`DecSeqApprox`) proving that
     `pureDecimalToF64 (pureParseDecimalSeq lit.unsignedBytes) = decToF64 false lit.sig lit.decExp`
     for every valid finite decimal literal `lit : DecFloatLit` (`lit.Valid`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.Pure.Float.Dec2Flt

/-! ## 1. `PureDecSeq` Representation & Well-Formedness -/

/-- Pure state corresponding to Rust `core::num::dec2flt::decimal_seq::DecimalSeq` (`0x310` B):
    - `digits`: active base-10 digits `0..9` (`length = num_digits ≤ 768`),
    - `dp`: signed 32-bit `decimal_point` (offset `+0x308`),
    - `truncated`: sticky truncation flag (offset `+0x30c`). -/
structure PureDecSeq where
  digits    : List Nat
  dp        : BitVec 32
  truncated : Bool
  deriving DecidableEq, Repr

/-- Unconditional structural invariant maintained by `parse_decimal_seq`, `right_shift`, and
    `left_shift` on every input byte slice:
    1. `digits.length ≤ 768`,
    2. every digit is in `0..9`,
    3. no leading zero (`digits ≠ [] → digits.getD 0 0 ≠ 0`),
    4. if `truncated = false`, no trailing zero (`digits ≠ [] → digits.getD (digits.length - 1) 0 ≠ 0`). -/
structure PureDecSeq.WF (ds : PureDecSeq) : Prop where
  len_le   : ds.digits.length ≤ 768
  lt10     : ∀ d ∈ ds.digits, d < 10
  head_nz  : ds.digits ≠ [] → ds.digits.getD 0 0 ≠ 0
  last_nz  : ds.truncated = false → ds.digits ≠ [] → ds.digits.getD (ds.digits.length - 1) 0 ≠ 0

/-- Exact rational numerator & denominator `(num, den)` represented by `ds`:
    `val(ds) = decDigitsVal ds.digits * 10^(dp - ds.digits.length)`. -/
@[expose] def PureDecSeq.rat (ds : PureDecSeq) : Nat × Nat :=
  let e : Int := ds.dp.toInt - (ds.digits.length : Int)
  if e ≥ 0 then (decDigitsVal ds.digits * 10 ^ e.toNat, 1)
  else (decDigitsVal ds.digits, 10 ^ (-e).toNat)

/-- Trim trailing `0` digits from a big-endian digit list. -/
@[expose] def trimTrailingZeros : List Nat → List Nat
  | [] => []
  | d :: ds =>
    let ds' := trimTrailingZeros ds
    if ds' == [] && d == 0 then [] else d :: ds'

theorem trimTrailingZeros_length_le (ds : List Nat) :
    (trimTrailingZeros ds).length ≤ ds.length := by
  induction ds with
  | nil => simp [trimTrailingZeros]
  | cons d ds ih =>
    simp only [trimTrailingZeros]
    split <;> simp <;> omega

theorem trimTrailingZeros_lt10 {ds : List Nat} (h : ∀ x ∈ ds, x < 10) :
    ∀ x ∈ trimTrailingZeros ds, x < 10 := by
  induction ds with
  | nil => simp [trimTrailingZeros]
  | cons d ds ih =>
    simp only [trimTrailingZeros]
    split
    · simp
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact h _ (List.mem_cons_self ..)
      · exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) x hx'

theorem trimTrailingZeros_head {d : Nat} {ds : List Nat} (hd : d ≠ 0) :
    (trimTrailingZeros (d :: ds)) ≠ [] ∧ (trimTrailingZeros (d :: ds)).getD 0 0 = d := by
  simp only [trimTrailingZeros, beq_false_of_ne hd, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  exact ⟨List.cons_ne_nil _ _, rfl⟩

theorem trimTrailingZeros_last_nz (ds : List Nat) :
    trimTrailingZeros ds ≠ [] →
      (trimTrailingZeros ds).getD ((trimTrailingZeros ds).length - 1) 0 ≠ 0 := by
  induction ds with
  | nil => simp [trimTrailingZeros]
  | cons d ds ih =>
    simp only [trimTrailingZeros]
    split
    · intro h; exact absurd rfl h
    · rename_i hne
      intro _
      cases htr : trimTrailingZeros ds with
      | nil =>
        have hd : d ≠ 0 := by
          intro hd0
          apply hne
          simp [htr, hd0]
        simpa using hd
      | cons y ys =>
        have hih := ih (by rw [htr]; exact List.cons_ne_nil _ _)
        rw [htr] at hih
        simpa [List.length_cons, List.getD_eq_getElem?_getD] using hih

theorem trimTrailingZeros_append_zeros (ds : List Nat) (k : Nat) :
    trimTrailingZeros (ds ++ List.replicate k 0) = trimTrailingZeros ds := by
  induction ds with
  | nil =>
    simp only [List.nil_append]
    induction k with
    | zero => rfl
    | succ k ihk => simp [List.replicate_succ, trimTrailingZeros, ihk]
  | cons d ds ih =>
    simp [List.cons_append, trimTrailingZeros, ih]

theorem trimTrailingZeros_eq_drop_zeros (ds : List Nat) :
    ∃ k, ds = trimTrailingZeros ds ++ List.replicate k 0 := by
  induction ds with
  | nil => exact ⟨0, rfl⟩
  | cons d ds ih =>
    rcases ih with ⟨k, hk⟩
    simp only [trimTrailingZeros]
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      rcases hcond with ⟨htr, rfl⟩
      rw [htr, List.nil_append] at hk
      exact ⟨k + 1, by simp [List.replicate_succ, hk]⟩
    · exact ⟨k, by rw [List.cons_append]; exact congrArg (d :: ·) hk⟩

private theorem list_getElem_eq_of_eq {α : Type} {a b : List α} (h : a = b) (i : Nat)
    (ha : i < a.length) (hb : i < b.length) : a[i]'ha = b[i]'hb := by
  subst h; rfl

theorem trimTrailingZeros_prefix_eq (ds : List Nat) (i : Nat)
    (hi : i < (trimTrailingZeros ds).length) :
    (trimTrailingZeros ds)[i]'hi = ds[i]'(Nat.lt_of_lt_of_le hi (trimTrailingZeros_length_le ds)) := by
  rcases trimTrailingZeros_eq_drop_zeros ds with ⟨k, hk⟩
  have h1 : (trimTrailingZeros ds ++ List.replicate k 0)[i]'(by rw [List.length_append]; omega) =
      (trimTrailingZeros ds)[i]'hi := List.getElem_append_left hi
  exact h1.symm.trans (list_getElem_eq_of_eq hk.symm i _ _)

theorem trimTrailingZeros_val (ds : List Nat) :
    decDigitsVal ds =
      decDigitsVal (trimTrailingZeros ds) * 10 ^ (ds.length - (trimTrailingZeros ds).length) := by
  rcases trimTrailingZeros_eq_drop_zeros ds with ⟨k, hk⟩
  have hlen : ds.length - (trimTrailingZeros ds).length = k := by
    have := congrArg List.length hk
    simp only [List.length_append, List.length_replicate] at this
    omega
  rw [hlen]
  conv => lhs; rw [hk]
  rw [decDigitsVal_append]
  have hz : ∀ m, decDigitsVal (List.replicate m 0) = 0 := by
    intro m; induction m with
    | zero => rfl
    | succ m ihm => simp [List.replicate_succ, decDigitsVal_cons, ihm]
  rw [hz, List.length_replicate, Nat.add_zero]

/-! ## 2. Pure Model of `DecimalSeq::round` -/

/-- Exact model of `core::num::dec2flt::decimal_seq::DecimalSeq::round`. -/
@[expose] def pureDecimalRound (ds : PureDecSeq) : BitVec 64 :=
  if ds.digits.isEmpty then 0#64
  else if ds.dp.msb then 0#64
  else if ds.dp.toNat > 18 then 0xffffffffffffffff#64
  else
    let dp := ds.dp.toNat
    let intVal : Nat :=
      (List.range dp).foldl (fun acc i => acc * 10 + ds.digits.getD i 0) 0
    if ds.digits.length ≤ dp then
      BitVec.ofNat 64 intVal
    else
      let d := ds.digits.getD dp 0
      let roundUp : Bool :=
        if dp + 1 == ds.digits.length && d == 5 then
          ds.truncated || (dp > 0 && ds.digits.getD (dp - 1) 0 % 2 == 1)
        else
          d > 4
      BitVec.ofNat 64 (if roundUp then intVal + 1 else intVal)

/-! ## 3. Pure Model of `DecimalSeq::right_shift` -/

/-- Phase 1A of `right_shift`: consume digits while `acc >>> shift == 0`. -/
@[expose] def rsAccumDigits : List Nat → Nat → Nat → Nat → Nat × Nat
  | [], _, acc, idx => (acc, idx)
  | d :: rest, s, acc, idx =>
    let acc' := acc * 10 + d
    let idx' := idx + 1
    if acc' >>> s == 0 then rsAccumDigits rest s acc' idx' else (acc', idx')

/-- Phase 1B of `right_shift`: multiply by 10 until `acc >>> shift ≠ 0` (when `acc > 0`). -/
@[expose] def rsScaleUp : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, _, acc, idx => (acc, idx)
  | fuel + 1, s, acc, idx =>
    if acc >>> s == 0 then rsScaleUp fuel s (acc * 10) (idx + 1) else (acc, idx)

/-- Phase 3 of `right_shift`: emit digits while consuming remaining input digits. -/
@[expose] def rsEmitRest : List Nat → Nat → Nat → List Nat → Nat × List Nat
  | [], _, acc, revOut => (acc, revOut)
  | d :: rest, s, acc, revOut =>
    let mask := (1 <<< s) - 1
    let q := acc >>> s
    let acc' := (acc &&& mask) * 10 + d
    rsEmitRest rest s acc' (q :: revOut)

/-- Phase 4 of `right_shift`: drain remaining `acc` while `acc ≠ 0` (bounded by `fuel` steps),
    recording digits up to index `768` and setting `trunc` on any nonzero dropped digit. -/
@[expose] def rsDrain : Nat → Nat → Nat → List Nat → Bool → List Nat × Bool
  | 0, _, _, revOut, trunc => (revOut, trunc)
  | fuel + 1, s, acc, revOut, trunc =>
    if acc == 0 then (revOut, trunc)
    else
      let mask := (1 <<< s) - 1
      let q := acc >>> s
      let (revOut', trunc') :=
        if revOut.length < 768 then (q :: revOut, trunc)
        else (revOut, trunc || (q % 256 != 0))
      let acc' := (acc &&& mask) * 10
      rsDrain fuel s acc' revOut' trunc'

/-- Exact model of `DecimalSeq::right_shift(self, shift)` for `1 ≤ shift ≤ 60`. -/
@[expose] def pureDecimalRightShift (ds : PureDecSeq) (shift : Nat) : PureDecSeq :=
  let s := shift % 64
  if ds.digits.isEmpty then ds
  else
    let (acc0, idx0) := rsAccumDigits ds.digits s 0 0
    if idx0 == ds.digits.length && acc0 == 0 then ds
    else
      let (acc1, idx1) :=
        if idx0 == ds.digits.length then rsScaleUp 25 s acc0 idx0 else (acc0, idx0)
      let dp' : BitVec 32 := ds.dp - BitVec.ofNat 32 idx1 + 1#32
      if dp'.toInt < -2047 then
        { digits := [], dp := 0#32, truncated := false }
      else
        let (acc2, revOut1) :=
          if idx1 < ds.digits.length then rsEmitRest (ds.digits.drop idx1) s acc1 []
          else (acc1, [])
        let (revOut2, trunc2) := rsDrain (s + 1) s acc2 revOut1 ds.truncated
        { digits := trimTrailingZeros revOut2.reverse
          dp := dp'
          truncated := trunc2 }

/-! ## 4. Pure Model of `DecimalSeq::left_shift` -/

/-- Lexicographical comparison `ds < target` on digit lists (matching `DecimalSeq::left_shift`). -/
@[expose] def digitsLtLex : List Nat → List Nat → Bool
  | _, [] => false
  | [], _ :: _ => true
  | a :: as, b :: bs =>
    if a == b then digitsLtLex as bs else decide (a < b)

/-- Delta added to `decimal_point` in `DecimalSeq::left_shift(self, shift)` (`1 ≤ shift ≤ 60`). -/
@[expose] def lsDelta (digits : List Nat) (shift : Nat) : Nat :=
  let d0 := log10 (2 ^ shift) + 1
  if digitsLtLex digits (base10Digits (5 ^ shift)) then d0 - 1 else d0

/-- Right-to-left multiply-by-`2^s` pass over `revDigits` (starting at index `idx = num_digits - 1`),
    writing positions `idx + delta < 768` and recording truncation for positions `≥ 768`. -/
@[expose] def lsMulPass : List Nat → Nat → Nat → Nat → Nat → List Nat → Bool → Nat × List Nat × Bool
  | [], _, _, _, carry, outDigits, trunc => (carry, outDigits, trunc)
  | d :: rest, s, delta, idx, carry, outDigits, trunc =>
    let v := d * 2 ^ s + carry
    let q := v / 10
    let rem := v % 10
    let (out', trunc') :=
      if idx + delta < 768 then (rem :: outDigits, trunc)
      else (outDigits, trunc || (rem != 0))
    lsMulPass rest s delta (idx - 1) q out' trunc'

/-- Carry-flush pass writing remaining `carry` from position `pos = delta - 1` down to `0`. -/
@[expose] def lsFlushCarry : Nat → Nat → Nat → List Nat → Bool → List Nat × Bool
  | 0, _, _, outDigits, trunc => (outDigits, trunc)
  | fuel + 1, pos, carry, outDigits, trunc =>
    if carry == 0 then (outDigits, trunc)
    else
      let q := carry / 10
      let rem := carry % 10
      let (out', trunc') :=
        if pos < 768 then (rem :: outDigits, trunc)
        else (outDigits, trunc || (rem != 0))
      lsFlushCarry fuel (pos - 1) q out' trunc'

/-- Exact model of `DecimalSeq::left_shift(self, shift)` for `1 ≤ shift ≤ 60`. -/
@[expose] def pureDecimalLeftShift (ds : PureDecSeq) (shift : Nat) : PureDecSeq :=
  let s := shift % 64
  if ds.digits.isEmpty then ds
  else
    let delta := lsDelta ds.digits s
    let (carry, out1, trunc1) :=
      lsMulPass ds.digits.reverse s delta (ds.digits.length - 1) 0 [] ds.truncated
    let (out2, trunc2) :=
      if carry == 0 then (out1, trunc1)
      else lsFlushCarry (delta + 25) (delta - 1) carry out1 trunc1
    { digits := trimTrailingZeros out2
      dp := ds.dp + BitVec.ofNat 32 delta
      truncated := trunc2 }

/-! ## 5. Pure Model of `parse_decimal_seq` -/

@[expose] def isAsciiDigitB (b : BitVec 8) : Bool :=
  0x30 ≤ b.toNat && b.toNat ≤ 0x39

/-- Split `bs` into `(longest prefix satisfying p, remainder)`. -/
@[expose] def spanBytes (p : BitVec 8 → Bool) : List (BitVec 8) → List (BitVec 8) × List (BitVec 8)
  | [] => ([], [])
  | b :: rest =>
    if p b then
      let (pre, suf) := spanBytes p rest
      (b :: pre, suf)
    else ([], b :: rest)

/-- Saturated unsigned decimal exponent accumulator (stops updating once `acc ≥ 0x10000`). -/
@[expose] def parseSatExpDigits : List (BitVec 8) → Nat → Nat × List (BitVec 8)
  | [], acc => (acc, [])
  | b :: rest, acc =>
    if isAsciiDigitB b then
      let d := b.toNat - 0x30
      let acc' := if acc < 0x10000 then acc * 10 + d else acc
      parseSatExpDigits rest acc'
    else (acc, b :: rest)

/-- Parse optional `[eE][+-]?[0-9]*` exponent from `rem` with saturation at `0x10000`
    (matching `parse_decimal_seq`). -/
@[expose] def parseDecSeqExp (rem : List (BitVec 8)) : BitVec 32 :=
  match rem with
  | [] => 0#32
  | b :: rest =>
    if (b ||| 0x20#8) == 0x65#8 then
      match rest with
      | [] => 0#32
      | s :: rest2 =>
        let (isNeg, digSlice) :=
          if s == 0x2d#8 then (true, rest2)
          else if s == 0x2b#8 then (false, rest2)
          else (false, rest)
        let (acc, _) := parseSatExpDigits digSlice 0
        let v := BitVec.ofNat 32 acc
        if isNeg then -v else v
    else 0#32

/-- Exact model of `core::num::dec2flt::decimal_seq::parse_decimal_seq` on any byte slice `bs`. -/
@[expose] def pureParseDecimalSeq (bs : List (BitVec 8)) : PureDecSeq :=
  let (_, afterZ0) := spanBytes (· == 0x30#8) bs
  let (intBytes, afterInt) := spanBytes isAsciiDigitB afterZ0
  let intDigs := intBytes.map fun (b : BitVec 8) => b.toNat - 0x30
  let (allDigs, dpBase, rem) :=
    match afterInt with
    | 0x2e#8 :: afterDot =>
      if intDigs.isEmpty then
        let (zFrac, afterZFrac) := spanBytes (· == 0x30#8) afterDot
        let (fracBytes, rem) := spanBytes isAsciiDigitB afterZFrac
        let fracDigs := fracBytes.map fun (b : BitVec 8) => b.toNat - 0x30
        (fracDigs, -(BitVec.ofNat 32 (zFrac.length + fracDigs.length)), rem)
      else
        let (fracBytes, rem) := spanBytes isAsciiDigitB afterDot
        let fracDigs := fracBytes.map fun (b : BitVec 8) => b.toNat - 0x30
        (intDigs ++ fracDigs, -(BitVec.ofNat 32 fracDigs.length), rem)
    | _ => (intDigs, 0#32, afterInt)
  let (digits', dpMant, trunc') :=
    if allDigs.isEmpty then ([], dpBase, false)
    else
      let trimmed := trimTrailingZeros allDigs
      let dpM := dpBase + BitVec.ofNat 32 allDigs.length
      if trimmed.length > 768 then (trimmed.take 768, dpM, true)
      else (trimmed, dpM, false)
  let expAdj := parseDecSeqExp rem
  { digits := digits'
    dp := dpMant + expAdj
    truncated := trunc' }

/-! ## 6. Pure Model of `from_str`'s `DecimalSeq` Scaling & Rounding -/

/-- Loop 1: shift right while `ds.dp > 0`. -/
@[expose] def decToF64Loop1 : Nat → PureDecSeq → BitVec 32 → Option (PureDecSeq × BitVec 32)
  | 0, ds, exp2 => some (ds, exp2)
  | fuel + 1, ds, exp2 =>
    if ds.dp.toInt > 0 then
      let sh := if ds.dp.toInt < 19 then (shiftTable ds.dp.toNat).toNat else 60
      let ds' := pureDecimalRightShift ds sh
      if ds'.dp.toInt ≤ -2048 then none
      else decToF64Loop1 fuel ds' (exp2 + BitVec.ofNat 32 sh)
    else some (ds, exp2)

/-- Loop 2: shift left while `ds.dp < 0 ∨ (ds.dp = 0 ∧ digits[0] ≤ 4)`. -/
@[expose] def decToF64Loop2 : Nat → PureDecSeq → BitVec 32 → Option (PureDecSeq × BitVec 32)
  | 0, ds, exp2 => some (ds, exp2)
  | fuel + 1, ds, exp2 =>
    if ds.dp.toInt < 1 then
      if ds.dp == 0#32 then
        let d0 := ds.digits.getD 0 0
        if d0 > 4 then some (ds, exp2)
        else
          let sh := if d0 < 2 then 2 else 1
          let ds' := pureDecimalLeftShift ds sh
          if ds'.dp.toInt > 2047 then none
          else decToF64Loop2 fuel ds' (exp2 - BitVec.ofNat 32 sh)
      else
        let negDp := (-ds.dp).toNat
        let sh := if negDp < 19 then (shiftTable negDp).toNat else 60
        let ds' := pureDecimalLeftShift ds sh
        if ds'.dp.toInt > 2047 then none
        else decToF64Loop2 fuel ds' (exp2 - BitVec.ofNat 32 sh)
    else some (ds, exp2)

/-- Loop 3: subnormal right-shift until `exp2 = -1022`. -/
@[expose] def decToF64Loop3 : Nat → PureDecSeq → BitVec 32 → PureDecSeq × BitVec 32
  | 0, ds, e2 => (ds, e2)
  | fuel + 1, ds, e2 =>
    if e2.toInt < -1022 then
      let diff := ((-1022 : BitVec 32) - e2).toNat
      let sh := if diff < 60 then diff else 60
      let ds' := pureDecimalRightShift ds sh
      decToF64Loop3 fuel ds' (e2 + BitVec.ofNat 32 sh)
    else (ds, e2)

/-- Exact model of `core::num::dec2flt` converting a `PureDecSeq` to an unsigned
    binary64 bit pattern. -/
@[expose] def pureDecimalToF64 (ds : PureDecSeq) : BitVec 64 :=
  if ds.digits.isEmpty then 0#64
  else if ds.dp.toInt < -324 then 0#64
  else if ds.dp.toInt > 309 then f64PosInf
  else
    match decToF64Loop1 64 ds 0#32 with
    | none => 0#64
    | some (ds1, e1) =>
      match decToF64Loop2 64 ds1 e1 with
      | none => f64PosInf
      | some (ds2, e2Raw) =>
        let e2 := e2Raw - 1#32
        let (ds3, e3) :=
          if e2.toInt < -1022 then decToF64Loop3 64 ds2 e2 else (ds2, e2)
        if (e3 + 1023#32).toInt > 2046 then f64PosInf
        else
          let ds4 := pureDecimalLeftShift ds3 53
          let m0 := pureDecimalRound ds4
          if (m0 >>> 53) != 0#64 then
            let ds5 := pureDecimalRightShift ds4 1
            let m1 := pureDecimalRound ds5
            if (e3 + 1024#32).toInt > 2046 then f64PosInf
            else
              let e4 := e3 + 1#32
              let mantLow := m1 &&& 0xfffffffffffff#64
              let bexp : BitVec 32 := (if (m1 >>> 52) != 0#64 then 1023#32 else 1022#32) + e4
              (BitVec.zeroExtend 64 bexp <<< 52) ||| mantLow
          else
            let mantLow := m0 &&& 0xfffffffffffff#64
            let bexp : BitVec 32 := (if (m0 >>> 52) != 0#64 then 1023#32 else 1022#32) + e3
            (BitVec.zeroExtend 64 bexp <<< 52) ||| mantLow

/-! ## 7. Structural & Rational Properties of `DecimalSeq` Operations -/

/-- Rational-valued `DecSeqApprox ds num den`: `ds` is a well-formed 768-digit truncated decimal
    approximation of the positive rational `num / den` (`num > 0, den > 0`).
    Specifically, for `e = dp - 768`, `val(ds)` equals `floor((num / den) / 10^e) * 10^e`,
    and `truncated = true` whenever `val(ds) < num / den`. -/
structure DecSeqApprox (ds : PureDecSeq) (num den : Nat) : Prop where
  wf        : ds.WF
  nonempty  : ds.digits ≠ []
  dp_range  : -2047 ≤ ds.dp.toInt ∧ ds.dp.toInt ≤ 768
  -- `10^(dp - 1) ≤ val(ds)` (follows from `head_nz`, recorded for convenience)
  -- `val(ds) ≤ num / den < 10^dp`
  val_le    :
    let r := ds.rat
    r.1 * den ≤ num * r.2
  lt_ten_dp :
    if ds.dp.toInt ≥ 0 then num < den * 10 ^ ds.dp.toInt.toNat
    else num * 10 ^ (-ds.dp.toInt).toNat < den
  exact_of_not_trunc :
    ds.truncated = false →
      let r := ds.rat
      r.1 * den = num * r.2
  -- 768-digit truncation floor: `num / den < val(ds) + 10^(dp - 768)`
  err_lt_ulp :
    let m : Nat := (768 - ds.dp.toInt).toNat
    let r := ds.rat
    num * (r.2 * 10 ^ m) < (r.1 * 10 ^ m + r.2) * den

/-! ### 7.1 Basic Digit-Value & `spanBytes` Lemmas -/

theorem decDigitsVal_lt_pow10 {ds : List Nat} (h : ∀ d ∈ ds, d < 10) :
    decDigitsVal ds < 10 ^ ds.length := by
  induction ds with
  | nil => simp [decDigitsVal]
  | cons d ds ih =>
    rw [decDigitsVal_cons, List.length_cons, Nat.pow_succ']
    have hd : d < 10 := h d (List.mem_cons_self ..)
    have hrest := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hmul : d * 10 ^ ds.length + 10 ^ ds.length = (d + 1) * 10 ^ ds.length := by
      rw [Nat.add_mul, Nat.one_mul]
    have hle : (d + 1) * 10 ^ ds.length ≤ 10 * 10 ^ ds.length :=
      Nat.mul_le_mul_right _ (by omega)
    omega

theorem decDigitsVal_ge_pow10_of_head_nz {ds : List Nat} (hne : ds ≠ [])
    (hh : ds.getD 0 0 ≠ 0) :
    10 ^ (ds.length - 1) ≤ decDigitsVal ds := by
  cases ds with
  | nil => exact absurd rfl hne
  | cons d rest =>
    simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some] at hh
    rw [decDigitsVal_cons, List.length_cons, Nat.add_sub_cancel]
    have h1 : 1 * 10 ^ rest.length ≤ d * 10 ^ rest.length := Nat.mul_le_mul_right _ (by omega)
    omega

theorem decDigitsVal_take_bounds {ds : List Nat} (h : ∀ d ∈ ds, d < 10) (k : Nat) :
    decDigitsVal (ds.take k) * 10 ^ (ds.length - k) ≤ decDigitsVal ds ∧
    decDigitsVal ds < (decDigitsVal (ds.take k) + 1) * 10 ^ (ds.length - k) := by
  have hsplit : ds = ds.take k ++ ds.drop k := (List.take_append_drop k ds).symm
  have hlen : (ds.drop k).length = ds.length - k := List.length_drop
  have hval : decDigitsVal ds = decDigitsVal (ds.take k) * 10 ^ (ds.length - k) + decDigitsVal (ds.drop k) := by
    conv => lhs; rw [hsplit]
    rw [decDigitsVal_append, hlen]
  have hdrop_lt : decDigitsVal (ds.drop k) < 10 ^ (ds.length - k) := by
    rw [← hlen]
    exact decDigitsVal_lt_pow10 fun d hd => h d (List.mem_of_mem_drop hd)
  rw [hval, Nat.add_mul, Nat.one_mul]
  exact ⟨Nat.le_add_right _ _, by omega⟩

theorem decDigitsVal_take_eq_iff_drop_zeros {ds : List Nat}
    (k : Nat) :
    decDigitsVal (ds.take k) * 10 ^ (ds.length - k) = decDigitsVal ds ↔
      ∀ d ∈ ds.drop k, d = 0 := by
  have hsplit : ds = ds.take k ++ ds.drop k := (List.take_append_drop k ds).symm
  have hlen : (ds.drop k).length = ds.length - k := List.length_drop
  have hval : decDigitsVal ds = decDigitsVal (ds.take k) * 10 ^ (ds.length - k) + decDigitsVal (ds.drop k) := by
    conv => lhs; rw [hsplit]
    rw [decDigitsVal_append, hlen]
  rw [hval]
  have hz : ∀ xs : List Nat, decDigitsVal xs = 0 ↔ ∀ d ∈ xs, d = 0 := by
    intro xs
    induction xs with
    | nil => simp [decDigitsVal]
    | cons x xs ih =>
      rw [decDigitsVal_cons]
      have hpos : 0 < 10 ^ xs.length := Nat.pow_pos (by decide)
      constructor
      · intro h0 d hd
        have hx0 : x = 0 := by
          cases x with
          | zero => rfl
          | succ x' =>
            have : 1 * 10 ^ xs.length ≤ (x' + 1) * 10 ^ xs.length := Nat.mul_le_mul_right _ (by omega)
            omega
        have hxs0 : decDigitsVal xs = 0 := by rw [hx0, Nat.zero_mul, Nat.zero_add] at h0; exact h0
        rcases List.mem_cons.mp hd with rfl | hd'
        · exact hx0
        · exact ih.mp hxs0 d hd'
      · intro hall
        have hx0 : x = 0 := hall x (List.mem_cons_self ..)
        have hxs0 : decDigitsVal xs = 0 := ih.mpr (fun d hd => hall d (List.mem_cons_of_mem _ hd))
        simp [hx0, hxs0]
  constructor
  · intro heq; exact (hz _).mp (by omega)
  · intro hall; rw [(hz _).mpr hall, Nat.add_zero]

theorem decSeq_rat_pos {ds : PureDecSeq} (hwf : ds.WF) (hne : ds.digits ≠ []) :
    0 < ds.rat.1 ∧ 0 < ds.rat.2 := by
  have hge := decDigitsVal_ge_pow10_of_head_nz hne (hwf.head_nz hne)
  have hval_pos : 0 < decDigitsVal ds.digits :=
    Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hge
  unfold PureDecSeq.rat
  dsimp only
  split
  · exact ⟨Nat.mul_pos hval_pos (Nat.pow_pos (by decide)), Nat.zero_lt_one⟩
  · exact ⟨hval_pos, Nat.pow_pos (by decide)⟩

/-- Key 768-digit dyadic-lower-bound invariance lemma:
    If `ds` is a `DecSeqApprox` of `num / den`, and a dyadic rational `a * 2^k ≤ num / den`
    satisfies `ds.dp.toInt - k ≤ 768`, then `a * 2^k ≤ val(ds)`!
    Moreover, if `a * 2^k = num / den` and `ds.err_lt_ulp` came from `ds.truncated = false`
    or exactness, then `val(ds) = a * 2^k`! -/
theorem decSeqApprox_dyadic_le {ds : PureDecSeq} {num den a : Nat} {k : Int}
    (hA : DecSeqApprox ds num den)
    (hdk : ds.dp.toInt - k ≤ 768)
    (hle : if k ≥ 0 then a * 2 ^ k.toNat * den ≤ num
           else a * den ≤ num * 2 ^ (-k).toNat) :
    let r := ds.rat
    if k ≥ 0 then a * 2 ^ k.toNat * r.2 ≤ r.1
    else a * r.2 ≤ r.1 * 2 ^ (-k).toNat := by
  dsimp only
  have hdp_le : ds.dp.toInt ≤ 768 := hA.dp_range.2
  have hden_pos : 0 < den := by
    have := hA.lt_ten_dp
    by_cases h0 : ds.dp.toInt ≥ 0
    · simp only [h0, ↓reduceIte] at this
      cases den with
      | zero => simp at this
      | succ _ => omega
    · simp only [h0, ↓reduceIte] at this; omega
  let m : Nat := (768 - ds.dp.toInt).toNat
  have hm_eq : (m : Int) = 768 - ds.dp.toInt := by omega
  have herr := hA.err_lt_ulp
  dsimp only at herr
  -- Show `r.1 * 10^m` is divisible by `r.2`! Wait: `val(ds) = decDigitsVal * 10^(dp - L)` and
  -- `L ≤ 768`, so `val(ds) * 10^m = decDigitsVal * 10^(768 - L)` is an INTEGER!
  have hlen_le : ds.digits.length ≤ 768 := hA.wf.len_le
  let N_ds : Nat := decDigitsVal ds.digits * 10 ^ (768 - ds.digits.length)
  have hN_eq : ds.rat.1 * 10 ^ m = N_ds * ds.rat.2 := by
    unfold PureDecSeq.rat
    dsimp only [N_ds]
    by_cases he : ds.dp.toInt - (ds.digits.length : Int) ≥ 0
    · simp only [he, ↓reduceIte, Nat.mul_one]
      rw [Nat.mul_assoc, ← Nat.pow_add]
      congr 2; omega
    · simp only [he, ↓reduceIte]
      have hm_split : m = (768 - ds.digits.length) + (-(ds.dp.toInt - (ds.digits.length : Int))).toNat := by
        omega
      rw [hm_split, Nat.pow_add, ← Nat.mul_assoc]
  -- From `err_lt_ulp`, `num * 10^m < (N_ds + 1) * den`!
  have hnum_lt : num * 10 ^ m < (N_ds + 1) * den := by
    have hpos_r2 : 0 < ds.rat.2 := (decSeq_rat_pos hA.wf hA.nonempty).2
    have h1 : num * 10 ^ m * ds.rat.2 < (N_ds + 1) * den * ds.rat.2 := by
      calc num * 10 ^ m * ds.rat.2
          = num * (ds.rat.2 * 10 ^ m) := by ac_rfl
        _ < (ds.rat.1 * 10 ^ m + ds.rat.2) * den := herr
        _ = (N_ds * ds.rat.2 + ds.rat.2) * den := by rw [hN_eq]
        _ = (N_ds + 1) * den * ds.rat.2 := by
            rw [show N_ds * ds.rat.2 + ds.rat.2 = (N_ds + 1) * ds.rat.2 by
              rw [Nat.add_mul, Nat.one_mul]]
            ac_rfl
    exact Nat.lt_of_mul_lt_mul_right h1
  by_cases hk : k ≥ 0
  · simp only [hk, ↓reduceIte] at hle ⊢
    -- `a * 2^k * 10^m ≤ N_ds` because `a * 2^k * 10^m * den ≤ num * 10^m < (N_ds + 1) * den`
    have hmul_lt : a * 2 ^ k.toNat * 10 ^ m * den < (N_ds + 1) * den :=
      Nat.lt_of_le_of_lt
        (by rw [Nat.mul_right_comm _ (10 ^ m) den]; exact Nat.mul_le_mul_right (10 ^ m) hle)
        hnum_lt
    have hInt_le : a * 2 ^ k.toNat * 10 ^ m ≤ N_ds := by
      have := Nat.lt_of_mul_lt_mul_right hmul_lt; omega
    have hpos10 : 0 < 10 ^ m := Nat.pow_pos (by decide)
    have h1 : a * 2 ^ k.toNat * ds.rat.2 * 10 ^ m ≤ ds.rat.1 * 10 ^ m := by
      rw [hN_eq]
      calc a * 2 ^ k.toNat * ds.rat.2 * 10 ^ m
          = a * 2 ^ k.toNat * 10 ^ m * ds.rat.2 := by ac_rfl
        _ ≤ N_ds * ds.rat.2 := Nat.mul_le_mul_right _ hInt_le
    exact Nat.le_of_mul_le_mul_right h1 hpos10
  · simp only [hk, ↓reduceIte] at hle ⊢
    -- `(-k).toNat ≤ m`, so `10^m = 2^(-k) * (2^(m - (-k)) * 5^m)`!
    have hkm : (-k).toNat ≤ m := by omega
    have h10_div : 10 ^ m = 2 ^ (-k).toNat * (2 ^ (m - (-k).toNat) * 5 ^ m) := by
      have h10 : 10 ^ m = 2 ^ m * 5 ^ m := by rw [← Nat.mul_pow]
      rw [h10, ← Nat.mul_assoc, ← Nat.pow_add, show (-k).toNat + (m - (-k).toNat) = m by omega]
    let Q := a * (2 ^ (m - (-k).toNat) * 5 ^ m)
    have hQ_mul : Q * 2 ^ (-k).toNat = a * 10 ^ m := by
      dsimp only [Q]; rw [h10_div]; ac_rfl
    have hQ_den_lt : Q * den * 2 ^ (-k).toNat < (N_ds + 1) * den * 2 ^ (-k).toNat := by
      calc Q * den * 2 ^ (-k).toNat
          = Q * 2 ^ (-k).toNat * den := by ac_rfl
        _ = a * den * 10 ^ m := by rw [hQ_mul]; ac_rfl
        _ ≤ num * 2 ^ (-k).toNat * 10 ^ m := Nat.mul_le_mul_right _ hle
        _ = num * 10 ^ m * 2 ^ (-k).toNat := by ac_rfl
        _ < (N_ds + 1) * den * 2 ^ (-k).toNat :=
            Nat.mul_lt_mul_of_pos_right hnum_lt (Nat.pow_pos (by decide))
    have hQ_le : Q ≤ N_ds := by
      have h1 := Nat.lt_of_mul_lt_mul_right hQ_den_lt
      have h2 := Nat.lt_of_mul_lt_mul_right h1
      omega
    have hpos10 : 0 < 10 ^ m := Nat.pow_pos (by decide)
    have hfinal : a * ds.rat.2 * 10 ^ m ≤ ds.rat.1 * 2 ^ (-k).toNat * 10 ^ m := by
      calc a * ds.rat.2 * 10 ^ m
          = a * 10 ^ m * ds.rat.2 := by ac_rfl
        _ = Q * ds.rat.2 * 2 ^ (-k).toNat := by rw [← hQ_mul]; ac_rfl
        _ ≤ N_ds * ds.rat.2 * 2 ^ (-k).toNat :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hQ_le)
        _ = ds.rat.1 * 2 ^ (-k).toNat * 10 ^ m := by rw [← hN_eq]; ac_rfl
    exact Nat.le_of_mul_le_mul_right hfinal hpos10

/-! ### 7.2 `right_shift` Exactness & `DecSeqApprox` Preservation -/

private theorem rsAccumDigits_props :
    ∀ (ds : List Nat) (s acc idx : Nat),
      (∀ d ∈ ds, d < 10) →
      1 ≤ s → s ≤ 60 →
      acc < 2 ^ s →
      let res := rsAccumDigits ds s acc idx
      res.2 ≤ idx + ds.length ∧
      res.1 = acc * 10 ^ (res.2 - idx) + decDigitsVal (ds.take (res.2 - idx)) ∧
      res.1 < 10 * 2 ^ s ∧
      (res.2 < idx + ds.length → 2 ^ s ≤ res.1) ∧
      (res.2 = idx + ds.length → res.1 = acc * 10 ^ ds.length + decDigitsVal ds)
  | [], s, acc, idx, _, _, _, hacc => by
    dsimp only [rsAccumDigits]
    exact ⟨by simp, by simp [decDigitsVal], by omega, fun h => by simp at h, fun _ => by simp [decDigitsVal]⟩
  | d :: rest, s, acc, idx, hlt, hs1, hs60, hacc => by
    have hd : d < 10 := hlt d (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, x < 10 := fun x hx => hlt x (List.mem_cons_of_mem _ hx)
    have hacc'_lt : acc * 10 + d < 10 * 2 ^ s := by omega
    unfold rsAccumDigits
    by_cases h0 : (acc * 10 + d) >>> s == 0
    · simp only [h0, ↓reduceIte]
      have hdiv0 : (acc * 10 + d) / 2 ^ s = 0 := by
        have := beq_iff_eq.mp h0; rwa [Nat.shiftRight_eq_div_pow] at this
      have hacc'_lt2 : acc * 10 + d < 2 ^ s := by
        have hpos : 0 < 2 ^ s := Nat.pow_pos (by decide)
        have hdm := Nat.div_add_mod (acc * 10 + d) (2 ^ s)
        rw [hdiv0, Nat.mul_zero, Nat.zero_add] at hdm
        have hml := Nat.mod_lt (acc * 10 + d) hpos
        omega
      have ih := rsAccumDigits_props rest s (acc * 10 + d) (idx + 1) hrest hs1 hs60 hacc'_lt2
      dsimp only at ih ⊢
      have hge1 : ∀ (xs : List Nat) (a j : Nat), j ≤ (rsAccumDigits xs s a j).2 := by
        intro xs
        induction xs with
        | nil => intro a j; simp [rsAccumDigits]
        | cons x xs' ihx =>
          intro a j; dsimp only [rsAccumDigits]
          split
          · have := ihx (a * 10 + x) (j + 1); omega
          · omega
      have hge1' := hge1 rest (acc * 10 + d) (idx + 1)
      have hsub : (rsAccumDigits rest s (acc * 10 + d) (idx + 1)).2 - idx =
          ((rsAccumDigits rest s (acc * 10 + d) (idx + 1)).2 - (idx + 1)) + 1 := by omega
      refine ⟨by simp [List.length_cons]; omega, ?_, ih.2.2.1, ?_, ?_⟩
      · rw [ih.2.1, hsub, List.take_succ_cons, decDigitsVal_cons, Nat.pow_succ']
        have hlen_t : (rest.take ((rsAccumDigits rest s (acc * 10 + d) (idx + 1)).2 - (idx + 1))).length =
            (rsAccumDigits rest s (acc * 10 + d) (idx + 1)).2 - (idx + 1) := by
          rw [List.length_take]; omega
        rw [hlen_t]
        have h1 : (acc * 10 + d) * 10 ^ ((rsAccumDigits rest s (acc * 10 + d) (idx + 1)).2 - (idx + 1)) =
            acc * (10 * 10 ^ ((rsAccumDigits rest s (acc * 10 + d) (idx + 1)).2 - (idx + 1))) +
            d * 10 ^ ((rsAccumDigits rest s (acc * 10 + d) (idx + 1)).2 - (idx + 1)) := by
          rw [Nat.add_mul, Nat.mul_assoc]
        omega
      · intro hlt'; exact ih.2.2.2.1 (by simp [List.length_cons] at hlt'; omega)
      · intro heq
        have heq' : (rsAccumDigits rest s (acc * 10 + d) (idx + 1)).2 = idx + 1 + rest.length := by
          simp [List.length_cons] at heq; omega
        rw [ih.2.2.2.2 heq', List.length_cons, decDigitsVal_cons, Nat.pow_succ']
        have h1 : (acc * 10 + d) * 10 ^ rest.length =
            acc * (10 * 10 ^ rest.length) + d * 10 ^ rest.length := by
          rw [Nat.add_mul, Nat.mul_assoc]
        omega
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      have hge2 : 2 ^ s ≤ acc * 10 + d := by
        have hne : (acc * 10 + d) / 2 ^ s ≠ 0 := by
          intro h; apply h0; rw [Nat.shiftRight_eq_div_pow, h]; rfl
        exact Nat.le_of_not_lt fun hlt2 => hne (Nat.div_eq_of_lt hlt2)
      refine ⟨by simp [List.length_cons], ?_, hacc'_lt, fun _ => hge2, ?_⟩
      · simp [Nat.add_sub_cancel_left, decDigitsVal]
      · intro heq
        have hr0 : rest = [] := by
          simp only [List.length_cons] at heq
          exact List.eq_nil_of_length_eq_zero (by omega)
        subst hr0; simp [decDigitsVal]

private theorem rsScaleUp_props :
    ∀ (fuel s acc idx : Nat),
      1 ≤ s → s ≤ 60 →
      0 < acc → acc < 10 * 2 ^ s →
      (acc * 10 ^ fuel ≥ 2 ^ s) →
      let res := rsScaleUp fuel s acc idx
      idx ≤ res.2 ∧
      res.2 ≤ idx + fuel ∧
      res.1 = acc * 10 ^ (res.2 - idx) ∧
      2 ^ s ≤ res.1 ∧ res.1 < 10 * 2 ^ s
  | 0, s, acc, idx, _, _, _, hacc_hi, hfuel => by
    simp only [Nat.pow_zero, Nat.mul_one] at hfuel
    dsimp only [rsScaleUp]
    refine ⟨Nat.le_refl _, by omega, by simp, hfuel, hacc_hi⟩
  | fuel + 1, s, acc, idx, hs1, hs60, hpos, hacc_hi, hfuel => by
    unfold rsScaleUp
    by_cases h0 : acc >>> s == 0
    · simp only [h0, ↓reduceIte]
      have hacc_lt : acc < 2 ^ s := by
        have hdiv : acc / 2 ^ s = 0 := by have := beq_iff_eq.mp h0; rwa [Nat.shiftRight_eq_div_pow] at this
        have hpos2 : 0 < 2 ^ s := Nat.pow_pos (by decide)
        have hdm := Nat.div_add_mod acc (2 ^ s)
        rw [hdiv, Nat.mul_zero, Nat.zero_add] at hdm
        have hml := Nat.mod_lt acc hpos2
        omega
      have hfuel' : acc * 10 * 10 ^ fuel ≥ 2 ^ s := by
        rw [Nat.mul_assoc, ← Nat.pow_succ']; exact hfuel
      have ih := rsScaleUp_props fuel s (acc * 10) (idx + 1) hs1 hs60 (by omega) (by omega) hfuel'
      dsimp only at ih ⊢
      refine ⟨by omega, by omega, ?_, ih.2.2.2.1, ih.2.2.2.2⟩
      rw [ih.2.2.1, show (rsScaleUp fuel s (acc * 10) (idx + 1)).2 - idx =
        ((rsScaleUp fuel s (acc * 10) (idx + 1)).2 - (idx + 1)) + 1 by omega, Nat.pow_succ',
        ← Nat.mul_assoc]
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      have hge2 : 2 ^ s ≤ acc := by
        have hne : acc / 2 ^ s ≠ 0 := by
          intro h; apply h0; rw [Nat.shiftRight_eq_div_pow, h]; rfl
        exact Nat.le_of_not_lt fun hlt2 => hne (Nat.div_eq_of_lt hlt2)
      exact ⟨Nat.le_refl _, by omega, by simp, hge2, hacc_hi⟩

private theorem rsEmitRest_props :
    ∀ (rest : List Nat) (s acc : Nat) (revOut : List Nat),
      (∀ d ∈ rest, d < 10) →
      1 ≤ s → s ≤ 60 →
      acc < 10 * 2 ^ s →
      (∀ x ∈ revOut, x < 10) →
      let res := rsEmitRest rest s acc revOut
      res.2.length = revOut.length + rest.length ∧
      (∀ x ∈ res.2, x < 10) ∧
      res.1 < 10 * 2 ^ s ∧
      decDigitsVal res.2.reverse * 10 * 2 ^ s + res.1 =
        (decDigitsVal revOut.reverse * 10 * 2 ^ s + acc) * 10 ^ rest.length + decDigitsVal rest ∧
      (revOut ≠ [] → res.2.reverse.getD 0 0 = revOut.reverse.getD 0 0) ∧
      (revOut = [] → rest ≠ [] → res.2.reverse.getD 0 0 = acc / 2 ^ s)
  | [], s, acc, revOut, _, _, _, hacc, hrev => by
    dsimp only [rsEmitRest]
    exact ⟨by simp, hrev, hacc, by simp [decDigitsVal], fun _ => rfl, fun _ h => absurd rfl h⟩
  | d :: rest, s, acc, revOut, hlt, hs1, hs60, hacc, hrev => by
    have hd : d < 10 := hlt d (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, x < 10 := fun x hx => hlt x (List.mem_cons_of_mem _ hx)
    have hpos2 : 0 < 2 ^ s := Nat.pow_pos (by decide)
    have hq_eq : acc >>> s = acc / 2 ^ s := Nat.shiftRight_eq_div_pow acc s
    have hmask_eq : acc &&& ((1 <<< s) - 1) = acc % 2 ^ s := by
      rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod]
    have hq_lt : acc / 2 ^ s < 10 := (Nat.div_lt_iff_lt_mul hpos2).mpr hacc
    have hrem_lt : acc % 2 ^ s < 2 ^ s := Nat.mod_lt acc hpos2
    have hacc'_lt : (acc % 2 ^ s) * 10 + d < 10 * 2 ^ s := by omega
    have hrev' : ∀ x ∈ (acc / 2 ^ s) :: revOut, x < 10 := by
      intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
      · exact hq_lt
      · exact hrev x hx'
    dsimp only [rsEmitRest]
    rw [hq_eq, hmask_eq]
    have ih := rsEmitRest_props rest s ((acc % 2 ^ s) * 10 + d) ((acc / 2 ^ s) :: revOut)
      hrest hs1 hs60 hacc'_lt hrev'
    dsimp only at ih ⊢
    refine ⟨by rw [ih.1, List.length_cons, List.length_cons]; omega, ih.2.1, ih.2.2.1, ?_, ?_, ?_⟩
    · have hrev_val : decDigitsVal ((acc / 2 ^ s) :: revOut).reverse =
          decDigitsVal revOut.reverse * 10 + acc / 2 ^ s := by
        rw [List.reverse_cons, decDigitsVal_append, decDigitsVal_cons]
        simp [decDigitsVal]
      have hdm : acc / 2 ^ s * 2 ^ s + acc % 2 ^ s = acc := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod acc (2 ^ s)
      have hstep : (decDigitsVal revOut.reverse * 10 + acc / 2 ^ s) * 10 * 2 ^ s + ((acc % 2 ^ s) * 10 + d) =
          (decDigitsVal revOut.reverse * 10 * 2 ^ s + acc) * 10 + d := by
        have h1 : (decDigitsVal revOut.reverse * 10 + acc / 2 ^ s) * 10 * 2 ^ s =
            decDigitsVal revOut.reverse * 10 * 2 ^ s * 10 + (acc / 2 ^ s * 2 ^ s) * 10 := by
          rw [Nat.add_mul, Nat.add_mul]
          have ha : decDigitsVal revOut.reverse * 10 * 10 * 2 ^ s =
              decDigitsVal revOut.reverse * 10 * 2 ^ s * 10 := by ac_rfl
          have hb : acc / 2 ^ s * 10 * 2 ^ s = acc / 2 ^ s * 2 ^ s * 10 := by ac_rfl
          rw [ha, hb]
        rw [h1, Nat.add_mul]
        have h2 : (acc / 2 ^ s * 2 ^ s) * 10 + (acc % 2 ^ s) * 10 = acc * 10 := by
          rw [← Nat.add_mul, hdm]
        omega
      rw [ih.2.2.2.1, hrev_val, hstep, List.length_cons, decDigitsVal_cons, Nat.pow_succ',
        ← Nat.mul_assoc, Nat.add_mul, Nat.add_assoc]
    · intro hne
      rw [ih.2.2.2.2.1 (List.cons_ne_nil _ _), List.reverse_cons]
      cases hrr : revOut.reverse with
      | nil =>
        have : revOut.length = 0 := by rw [← List.length_reverse, hrr]; rfl
        exact absurd (List.eq_nil_of_length_eq_zero this) hne
      | cons hd' tl' => rfl
    · intro hnil _
      subst hnil
      rw [ih.2.2.2.2.1 (List.cons_ne_nil _ _)]
      rfl

/-! ### 7.2b `DecSeqFaithful`, `rsDrain`, and `pureDecimalRightShift` -/

/-- Dyadic-grid faithful 768-digit approximation of `num / den` at resolution `2^k`:
    preserved by BOTH `pureDecimalRightShift` and `pureDecimalLeftShift` whenever `dp' - k' ≤ 768`! -/
structure DecSeqFaithful (ds : PureDecSeq) (num den : Nat) (k : Int) : Prop where
  wf        : ds.WF
  nonempty  : ds.digits ≠ []
  dp_range  : -2047 ≤ ds.dp.toInt ∧ ds.dp.toInt ≤ 768
  num_pos   : 0 < num
  den_pos   : 0 < den
  val_le    :
    let r := ds.rat
    r.1 * den ≤ num * r.2
  exact_of_not_trunc :
    ds.truncated = false →
      let r := ds.rat
      r.1 * den = num * r.2
  strict_of_trunc :
    ds.truncated = true →
      let r := ds.rat
      r.1 * den < num * r.2
  dyadic_le :
    ∀ a : Nat,
      (if k ≥ 0 then a * 2 ^ k.toNat * den ≤ num
       else a * den ≤ num * 2 ^ (-k).toNat) →
      let r := ds.rat
      if k ≥ 0 then a * 2 ^ k.toNat * r.2 ≤ r.1
      else a * r.2 ≤ r.1 * 2 ^ (-k).toNat

theorem decSeqFaithful_of_approx {ds : PureDecSeq} {num den : Nat} {k : Int}
    (hA : DecSeqApprox ds num den)
    (hstrict : ds.truncated = true → ds.rat.1 * den < num * ds.rat.2)
    (hdk : ds.dp.toInt - k ≤ 768) :
    DecSeqFaithful ds num den k := by
  have hden_pos : 0 < den := by
    have := hA.lt_ten_dp
    by_cases h0 : ds.dp.toInt ≥ 0
    · simp only [h0, ↓reduceIte] at this
      cases den with | zero => simp at this | succ _ => omega
    · simp only [h0, ↓reduceIte] at this; omega
  have hrpos := decSeq_rat_pos hA.wf hA.nonempty
  have hnum_pos : 0 < num := by
    have hle := hA.val_le
    dsimp only at hle
    have h1 : 0 < ds.rat.1 * den := Nat.mul_pos hrpos.1 hden_pos
    cases num with | zero => simp at hle; omega | succ _ => omega
  exact
    { wf := hA.wf
      nonempty := hA.nonempty
      dp_range := hA.dp_range
      num_pos := hnum_pos
      den_pos := hden_pos
      val_le := hA.val_le
      exact_of_not_trunc := hA.exact_of_not_trunc
      strict_of_trunc := hstrict
      dyadic_le := fun _ hle => decSeqApprox_dyadic_le hA hdk hle }

theorem decSeqFaithful_weaken_k {ds : PureDecSeq} {num den : Nat} {k k' : Int}
    (hF : DecSeqFaithful ds num den k) (hkk : k ≤ k') :
    DecSeqFaithful ds num den k' := by
  refine { hF with dyadic_le := fun a hle => ?_ }
  let d : Nat := (k' - k).toNat
  have hd_eq : (d : Int) = k' - k := by omega
  have hpow_pos : 0 < 2 ^ d := Nat.pow_pos (by decide)
  by_cases hk : k ≥ 0
  · have hk' : k' ≥ 0 := by omega
    simp only [hk', ↓reduceIte] at hle ⊢
    have hstep := hF.dyadic_le (a * 2 ^ d) (by
      simp only [hk, ↓reduceIte]
      have : k'.toNat = d + k.toNat := by omega
      rw [this, Nat.pow_add] at hle
      simpa [Nat.mul_assoc] using hle)
    simp only [hk, ↓reduceIte] at hstep
    have : k'.toNat = d + k.toNat := by omega
    rw [this, Nat.pow_add]
    simpa [Nat.mul_assoc] using hstep
  · by_cases hk' : k' ≥ 0
    · simp only [hk', ↓reduceIte] at hle ⊢
      have hstep := hF.dyadic_le (a * 2 ^ d) (by
        simp only [hk, ↓reduceIte]
        have hd_split : d = k'.toNat + (-k).toNat := by omega
        rw [hd_split, Nat.pow_add]
        calc a * (2 ^ k'.toNat * 2 ^ (-k).toNat) * den
            = a * 2 ^ k'.toNat * den * 2 ^ (-k).toNat := by ac_rfl
          _ ≤ num * 2 ^ (-k).toNat := Nat.mul_le_mul_right _ hle)
      simp only [hk, ↓reduceIte] at hstep
      have hd_split : d = k'.toNat + (-k).toNat := by omega
      rw [hd_split, Nat.pow_add] at hstep
      have h1 : a * 2 ^ k'.toNat * ds.rat.2 * 2 ^ (-k).toNat ≤ ds.rat.1 * 2 ^ (-k).toNat := by
        calc a * 2 ^ k'.toNat * ds.rat.2 * 2 ^ (-k).toNat
            = a * (2 ^ k'.toNat * 2 ^ (-k).toNat) * ds.rat.2 := by ac_rfl
          _ ≤ ds.rat.1 * 2 ^ (-k).toNat := hstep
      exact Nat.le_of_mul_le_mul_right h1 (Nat.pow_pos (by decide))
    · simp only [hk', ↓reduceIte] at hle ⊢
      have hstep := hF.dyadic_le (a * 2 ^ d) (by
        simp only [hk, ↓reduceIte]
        have hk_split : (-k).toNat = (-k').toNat + d := by omega
        rw [hk_split, Nat.pow_add]
        calc a * 2 ^ d * den = a * den * 2 ^ d := by ac_rfl
          _ ≤ num * 2 ^ (-k').toNat * 2 ^ d := Nat.mul_le_mul_right _ hle
          _ = num * (2 ^ (-k').toNat * 2 ^ d) := by ac_rfl)
      simp only [hk, ↓reduceIte] at hstep
      have hk_split : (-k).toNat = (-k').toNat + d := by omega
      rw [hk_split, Nat.pow_add] at hstep
      have h1 : a * ds.rat.2 * 2 ^ d ≤ ds.rat.1 * 2 ^ (-k').toNat * 2 ^ d := by
        calc a * ds.rat.2 * 2 ^ d = a * 2 ^ d * ds.rat.2 := by ac_rfl
          _ ≤ ds.rat.1 * (2 ^ (-k').toNat * 2 ^ d) := hstep
          _ = ds.rat.1 * 2 ^ (-k').toNat * 2 ^ d := by ac_rfl
      exact Nat.le_of_mul_le_mul_right h1 hpow_pos

theorem ten_pow_307_lt_two_pow_1021 : 10 ^ 307 < 2 ^ 1021 := by decide +kernel
theorem two_pow_1075_lt_ten_pow_324 : 2 ^ 1075 < 10 ^ 324 := by decide +kernel
theorem two_pow_1024_lt_ten_pow_309 : 2 ^ 1024 < 10 ^ 309 := by decide +kernel

/-- Core 768-digit resolution bound: if `10^(dp - 1) ≤ val(ds) ≤ num / den < 2^(k + 54)` and
    `k ≥ -1075`, then `dp - k ≤ 768`! -/
theorem dp_sub_k_le_768 {ds : PureDecSeq} {num den : Nat} {k : Int}
    (hwf : ds.WF) (hne : ds.digits ≠ []) (_hden : 0 < den)
    (hval_le : ds.rat.1 * den ≤ num * ds.rat.2)
    (hk : -1075 ≤ k)
    (hlt : if k + 54 ≥ 0 then num < den * 2 ^ (k + 54).toNat
           else num * 2 ^ (-(k + 54)).toNat < den) :
    ds.dp.toInt - k ≤ 768 := by
  -- First show `10^(dp - 1) ≤ val(ds)`
  have hge := decDigitsVal_ge_pow10_of_head_nz hne (hwf.head_nz hne)
  have h10_le_rat :
      if ds.dp.toInt - 1 ≥ 0 then ds.rat.2 * 10 ^ (ds.dp.toInt - 1).toNat ≤ ds.rat.1
      else ds.rat.2 ≤ ds.rat.1 * 10 ^ (1 - ds.dp.toInt).toNat := by
    unfold PureDecSeq.rat
    dsimp only
    have hlen_pos : 1 ≤ ds.digits.length := by
      cases h : ds.digits with
      | nil => exact absurd h hne
      | cons _ _ => simp
    by_cases he : ds.dp.toInt - (ds.digits.length : Int) ≥ 0
    · have hdp1 : ds.dp.toInt - 1 ≥ 0 := by omega
      simp only [he, hdp1, ↓reduceIte, Nat.one_mul]
      have hexp : (ds.dp.toInt - 1).toNat = (ds.digits.length - 1) + (ds.dp.toInt - (ds.digits.length : Int)).toNat := by
        omega
      rw [hexp, Nat.pow_add]
      exact Nat.mul_le_mul_right _ hge
    · simp only [he, ↓reduceIte]
      by_cases hdp1 : ds.dp.toInt - 1 ≥ 0
      · simp only [hdp1, ↓reduceIte]
        rw [← Nat.pow_add]
        have hexp : (-(ds.dp.toInt - (ds.digits.length : Int))).toNat + (ds.dp.toInt - 1).toNat =
            ds.digits.length - 1 := by omega
        rw [hexp]; exact hge
      · simp only [hdp1, ↓reduceIte]
        have hexp : (-(ds.dp.toInt - (ds.digits.length : Int))).toNat =
            (ds.digits.length - 1) + (1 - ds.dp.toInt).toNat := by omega
        rw [hexp, Nat.pow_add]
        exact Nat.mul_le_mul_right _ hge
  -- Therefore `10^(dp - 1) ≤ num / den`, so `10^(dp - 1) < 2^(k + 54)`!
  -- Let `n := (k + 1075).toNat`, so `k + 54 = n - 1021` and we want `dp - 1 < n - 307` (i.e. `dp ≤ k + 768`).
  let n : Nat := (k + 1075).toNat
  have h2_le_10 : 2 ^ n ≤ 10 ^ n := Nat.pow_le_pow_left (by decide) n
  have hkey : 2 ^ n * 10 ^ 307 < 10 ^ n * 2 ^ 1021 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ h2_le_10)
      (Nat.mul_lt_mul_of_pos_left ten_pow_307_lt_two_pow_1021 (Nat.pow_pos (by decide)))
  by_cases hok : ds.dp.toInt - k ≤ 768
  · exact hok
  · exfalso
    have hgt : 768 < ds.dp.toInt - k := by omega
    have hrpos := decSeq_rat_pos hwf hne
    have h10_le_num :
        if ds.dp.toInt - 1 ≥ 0 then den * 10 ^ (ds.dp.toInt - 1).toNat ≤ num
        else den ≤ num * 10 ^ (1 - ds.dp.toInt).toNat := by
      by_cases hdp1 : ds.dp.toInt - 1 ≥ 0
      · simp only [hdp1, ↓reduceIte] at h10_le_rat ⊢
        have h1 : den * 10 ^ (ds.dp.toInt - 1).toNat * ds.rat.2 ≤ num * ds.rat.2 :=
          calc den * 10 ^ (ds.dp.toInt - 1).toNat * ds.rat.2
              = ds.rat.2 * 10 ^ (ds.dp.toInt - 1).toNat * den := by ac_rfl
            _ ≤ ds.rat.1 * den := Nat.mul_le_mul_right _ h10_le_rat
            _ ≤ num * ds.rat.2 := hval_le
        exact Nat.le_of_mul_le_mul_right h1 hrpos.2
      · simp only [hdp1, ↓reduceIte] at h10_le_rat ⊢
        have h1 : den * ds.rat.2 ≤ num * 10 ^ (1 - ds.dp.toInt).toNat * ds.rat.2 :=
          calc den * ds.rat.2 = ds.rat.2 * den := by ac_rfl
            _ ≤ ds.rat.1 * 10 ^ (1 - ds.dp.toInt).toNat * den := Nat.mul_le_mul_right _ h10_le_rat
            _ = ds.rat.1 * den * 10 ^ (1 - ds.dp.toInt).toNat := by ac_rfl
            _ ≤ num * ds.rat.2 * 10 ^ (1 - ds.dp.toInt).toNat := Nat.mul_le_mul_right _ hval_le
            _ = num * 10 ^ (1 - ds.dp.toInt).toNat * ds.rat.2 := by ac_rfl
        exact Nat.le_of_mul_le_mul_right h1 hrpos.2
    by_cases hdp1 : ds.dp.toInt - 1 ≥ 0 <;> by_cases hk54 : k + 54 ≥ 0
    · simp only [hdp1, ↓reduceIte] at h10_le_num
      simp only [hk54, ↓reduceIte] at hlt
      have hlt' : 10 ^ (ds.dp.toInt - 1).toNat < 2 ^ (k + 54).toNat :=
        Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt h10_le_num hlt)
      have hge_pow : 10 ^ (n - 307) ≤ 10 ^ (ds.dp.toInt - 1).toNat :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hn1 : n - 307 + 307 = n := by omega
      have hn2 : (k + 54).toNat + 1021 = n := by omega
      have h1 : 10 ^ (n - 307) * 10 ^ 307 * 2 ^ 1021 < 2 ^ (k + 54).toNat * 2 ^ 1021 * 10 ^ 307 := by
        calc 10 ^ (n - 307) * 10 ^ 307 * 2 ^ 1021
            ≤ 10 ^ (ds.dp.toInt - 1).toNat * 10 ^ 307 * 2 ^ 1021 :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hge_pow)
          _ < 2 ^ (k + 54).toNat * 10 ^ 307 * 2 ^ 1021 :=
                Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hlt' (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide))
          _ = 2 ^ (k + 54).toNat * 2 ^ 1021 * 10 ^ 307 := Nat.mul_right_comm _ _ _
      rw [← Nat.pow_add 10 (n - 307) 307, hn1, ← Nat.pow_add 2 (k + 54).toNat 1021, hn2] at h1
      have hge_contra : 2 ^ n * 10 ^ 307 ≤ 10 ^ n * 2 ^ 1021 := by
        have h307 : 10 ^ 307 < 2 ^ 1021 := ten_pow_307_lt_two_pow_1021
        have h210 : 2 ^ n ≤ 10 ^ n := Nat.pow_le_pow_left (by decide) n
        exact Nat.le_of_lt (Nat.mul_lt_mul_of_le_of_lt h210 h307 (Nat.pow_pos (by decide)))
      exact absurd h1 (Nat.not_lt_of_ge hge_contra)
    · simp only [hdp1, ↓reduceIte] at h10_le_num
      simp only [hk54, ↓reduceIte] at hlt
      have h1 : den * (10 ^ (ds.dp.toInt - 1).toNat * 2 ^ (-(k + 54)).toNat) < den * 1 := by
        calc den * (10 ^ (ds.dp.toInt - 1).toNat * 2 ^ (-(k + 54)).toNat)
            = den * 10 ^ (ds.dp.toInt - 1).toNat * 2 ^ (-(k + 54)).toNat := by ac_rfl
          _ ≤ num * 2 ^ (-(k + 54)).toNat := Nat.mul_le_mul_right _ h10_le_num
          _ < den := hlt
          _ = den * 1 := (Nat.mul_one _).symm
      have hlt1 := Nat.lt_of_mul_lt_mul_left h1
      have hpos : 0 < 10 ^ (ds.dp.toInt - 1).toNat * 2 ^ (-(k + 54)).toNat :=
        Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
      omega
    · omega
    · simp only [hdp1, ↓reduceIte] at h10_le_num
      simp only [hk54, ↓reduceIte] at hlt
      have h1 : den * 2 ^ (-(k + 54)).toNat < den * 10 ^ (1 - ds.dp.toInt).toNat := by
        calc den * 2 ^ (-(k + 54)).toNat
            ≤ num * 10 ^ (1 - ds.dp.toInt).toNat * 2 ^ (-(k + 54)).toNat := Nat.mul_le_mul_right _ h10_le_num
          _ = num * 2 ^ (-(k + 54)).toNat * 10 ^ (1 - ds.dp.toInt).toNat := by ac_rfl
          _ < den * 10 ^ (1 - ds.dp.toInt).toNat := Nat.mul_lt_mul_of_pos_right hlt (Nat.pow_pos (by decide))
      have hlt' : 2 ^ (-(k + 54)).toNat < 10 ^ (1 - ds.dp.toInt).toNat := Nat.lt_of_mul_lt_mul_left h1
      have hle_exp : (1 - ds.dp.toInt).toNat ≤ 307 - n := by omega
      have hn1 : n + (-(k + 54)).toNat = 1021 := by omega
      have hn2 : 307 - n + n = 307 := by omega
      have hle_pow : 10 ^ (1 - ds.dp.toInt).toNat ≤ 10 ^ (307 - n) := Nat.pow_le_pow_right (by decide) hle_exp
      have h2 : 2 ^ n * 2 ^ (-(k + 54)).toNat * 10 ^ n < 2 ^ n * 10 ^ (307 - n) * 10 ^ n := by
        have hlt2 := Nat.lt_of_lt_of_le hlt' hle_pow
        exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hlt2 (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide))
      have hleft : 2 ^ n * 2 ^ (-(k + 54)).toNat * 10 ^ n = 10 ^ n * 2 ^ 1021 := by
        rw [← Nat.pow_add, Nat.mul_comm _ (10 ^ n), hn1]
      have hright : 2 ^ n * 10 ^ (307 - n) * 10 ^ n = 2 ^ n * 10 ^ 307 := by
        rw [Nat.mul_assoc, ← Nat.pow_add, hn2]
      rw [hleft, hright] at h2
      exact absurd h2 (Nat.not_lt_of_ge (Nat.le_of_lt hkey))

private theorem bv32_toInt_ofNat {n : Nat} (hn : n < 2 ^ 31) :
    (BitVec.ofNat 32 n).toInt = (n : Int) := by
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
  have hmod : n % 2 ^ 32 = n := Nat.mod_eq_of_lt (by omega)
  simp only [hmod, show 2 * n < 2 ^ 32 by omega, ↓reduceIte]

private theorem bv32_toInt_add {a b : BitVec 32}
    (hlo : -(2 ^ 31 : Int) ≤ a.toInt + b.toInt) (hhi : a.toInt + b.toInt < 2 ^ 31) :
    (a + b).toInt = a.toInt + b.toInt := by
  rw [BitVec.toInt_add]
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem bv32_toInt_sub {a b : BitVec 32}
    (hlo : -(2 ^ 31 : Int) ≤ a.toInt - b.toInt) (hhi : a.toInt - b.toInt < 2 ^ 31) :
    (a - b).toInt = a.toInt - b.toInt := by
  rw [BitVec.toInt_sub]
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem rsDrain_trunc_sticky :
    ∀ (fuel s acc : Nat) (revOut : List Nat),
      (rsDrain fuel s acc revOut true).2 = true
  | 0, _, _, _ => rfl
  | fuel + 1, s, acc, revOut => by
    dsimp only [rsDrain]
    split
    · rfl
    · split
      · exact rsDrain_trunc_sticky fuel s _ _
      · simp only [Bool.true_or]; exact rsDrain_trunc_sticky fuel s _ _

private theorem two_pow_dvd_mod {a k s : Nat} (hks : k ≤ s) (hdvd : 2 ^ k ∣ a) :
    2 ^ k ∣ a % 2 ^ s := by
  have h1 : 2 ^ k ∣ 2 ^ s := Nat.pow_dvd_pow 2 hks
  have hdm := Nat.div_add_mod a (2 ^ s)
  have h2 : 2 ^ k ∣ 2 ^ s * (a / 2 ^ s) := Nat.dvd_trans h1 (Nat.dvd_mul_right _ _)
  exact (Nat.dvd_add_right h2).mp (by rwa [hdm])

private theorem two_pow_succ_dvd_mul10 {a k : Nat} (hdvd : 2 ^ k ∣ a) :
    2 ^ (k + 1) ∣ a * 10 := by
  rcases hdvd with ⟨q, rfl⟩
  refine ⟨q * 5, ?_⟩
  rw [Nat.pow_succ, show (10 : Nat) = 2 * 5 by rfl]; ac_rfl

private theorem rsDrain_trunc_of_pos :
    ∀ (fuel s k acc : Nat) (revOut : List Nat) (trunc : Bool),
      1 ≤ s → s ≤ 60 →
      revOut.length = 768 →
      0 < acc → acc < 10 * 2 ^ s →
      k ≤ s → 2 ^ k ∣ acc →
      s + 1 ≤ fuel + k →
      (rsDrain fuel s acc revOut trunc).2 = true
  | 0, s, k, _, _, _, _, _, _, _, _, hks, _, hfk => by omega
  | fuel + 1, s, k, acc, revOut, trunc, hs1, hs60, hlen, hpos, hhi, hks, hdvd, hfk => by
    have hpos2 : 0 < 2 ^ s := Nat.pow_pos (by decide)
    have hq_eq : acc >>> s = acc / 2 ^ s := Nat.shiftRight_eq_div_pow acc s
    have hmask_eq : acc &&& ((1 <<< s) - 1) = acc % 2 ^ s := by
      rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod]
    have hq_lt : acc / 2 ^ s < 10 := (Nat.div_lt_iff_lt_mul hpos2).mpr hhi
    dsimp only [rsDrain]
    have hacc_ne : (acc == 0) = false := beq_false_of_ne (by omega)
    have hlt768 : ¬(revOut.length < 768) := by omega
    simp only [hacc_ne, Bool.false_eq_true, ↓reduceIte, hlt768, hq_eq, hmask_eq]
    by_cases hq0 : acc / 2 ^ s = 0
    · have hks_lt : k < s := by
        apply Nat.lt_of_le_of_ne hks
        intro heq; subst heq
        rcases hdvd with ⟨c, hc⟩
        have hc0 : 0 < c := by cases c with | zero => simp at hc; omega | succ _ => omega
        have : acc / 2 ^ k = c := by rw [hc, Nat.mul_div_cancel_left _ hpos2]
        omega
      have hdm := Nat.div_add_mod acc (2 ^ s)
      rw [hq0, Nat.mul_zero, Nat.zero_add] at hdm
      have hrem_pos : 0 < acc % 2 ^ s := by omega
      have hacc'_pos : 0 < (acc % 2 ^ s) * 10 := by omega
      have hacc'_hi : (acc % 2 ^ s) * 10 < 10 * 2 ^ s := by
        have := Nat.mod_lt acc hpos2; omega
      have hdvd' : 2 ^ (k + 1) ∣ (acc % 2 ^ s) * 10 :=
        two_pow_succ_dvd_mul10 (two_pow_dvd_mod hks hdvd)
      exact rsDrain_trunc_of_pos fuel s (k + 1) ((acc % 2 ^ s) * 10) revOut _
        hs1 hs60 hlen hacc'_pos hacc'_hi (by omega) hdvd' (by omega)
    · have hq256 : ((acc / 2 ^ s) % 256 != 0) = true := by
        rw [Nat.mod_eq_of_lt (by omega : acc / 2 ^ s < 256)]
        simp [bne, beq_false_of_ne hq0]
      rw [hq256, Bool.or_true]
      exact rsDrain_trunc_sticky fuel s _ _

private theorem rsDrain_props :
    ∀ (fuel s k acc : Nat) (revOut : List Nat) (trunc : Bool),
      1 ≤ s → s ≤ 60 →
      revOut.length ≤ 768 →
      (∀ x ∈ revOut, x < 10) →
      acc < 10 * 2 ^ s →
      k ≤ s → 2 ^ k ∣ acc →
      (acc = 0 ∨ s + 1 ≤ fuel + k) →
      let res := rsDrain fuel s acc revOut trunc
      let L0 := revOut.length
      let L' := res.1.length
      let S0 := (decDigitsVal revOut.reverse * 10 * 2 ^ s + acc) * 10 ^ (768 - L0)
      let N' := decDigitsVal res.1.reverse * 10 ^ (768 - L')
      L0 ≤ L' ∧ L' ≤ 768 ∧
      (∀ x ∈ res.1, x < 10) ∧
      (revOut ≠ [] → res.1.reverse.getD 0 0 = revOut.reverse.getD 0 0) ∧
      (revOut = [] → acc ≠ 0 → res.1.reverse.getD 0 0 = acc / 2 ^ s) ∧
      N' * (10 * 2 ^ s) ≤ S0 ∧ S0 < (N' + 1) * (10 * 2 ^ s) ∧
      (res.2 = false → trunc = false ∧ N' * (10 * 2 ^ s) = S0) ∧
      (res.2 = true → trunc = true ∨ N' * (10 * 2 ^ s) < S0)
  | 0, s, k, acc, revOut, trunc, hs1, _, hlen, hrev, _, hks, _, hterm => by
    have hacc0 : acc = 0 := by rcases hterm with h | h; exact h; omega
    subst hacc0
    dsimp only [rsDrain]
    refine ⟨Nat.le_refl _, hlen, hrev, fun _ => rfl, fun _ h => absurd rfl h, ?_, ?_, fun ht => ⟨ht, ?_⟩, fun ht => Or.inl ht⟩
    · simp only [Nat.add_zero]; exact Nat.le_of_eq (by ac_rfl)
    · simp only [Nat.add_zero]
      have hpos : 0 < 10 * 2 ^ s := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
      have heq : decDigitsVal revOut.reverse * 10 * 2 ^ s * 10 ^ (768 - revOut.length) =
          decDigitsVal revOut.reverse * 10 ^ (768 - revOut.length) * (10 * 2 ^ s) := by ac_rfl
      rw [heq, Nat.add_mul, Nat.one_mul]; omega
    · simp only [Nat.add_zero]; ac_rfl
  | fuel + 1, s, k, acc, revOut, trunc, hs1, hs60, hlen, hrev, hacc, hks, hdvd, hterm => by
    dsimp only [rsDrain]
    by_cases hacc0 : acc = 0
    · subst hacc0
      simp only [beq_self_eq_true, ↓reduceIte]
      refine ⟨Nat.le_refl _, hlen, hrev, fun _ => trivial, fun _ h => absurd rfl h, ?_, ?_, fun ht => ⟨ht, ?_⟩, fun ht => Or.inl ht⟩
      · simp only [Nat.add_zero]; exact Nat.le_of_eq (by ac_rfl)
      · simp only [Nat.add_zero]
        have hpos : 0 < 10 * 2 ^ s := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
        have heq : decDigitsVal revOut.reverse * 10 * 2 ^ s * 10 ^ (768 - revOut.length) =
            decDigitsVal revOut.reverse * 10 ^ (768 - revOut.length) * (10 * 2 ^ s) := by ac_rfl
        rw [heq, Nat.add_mul, Nat.one_mul]; omega
      · simp only [Nat.add_zero]; ac_rfl
    · have hfk : s + 1 ≤ fuel + 1 + k := by rcases hterm with h | h; exact absurd h hacc0; exact h
      have hbeq : (acc == 0) = false := beq_false_of_ne hacc0
      have hpos2 : 0 < 2 ^ s := Nat.pow_pos (by decide)
      have hq_eq : acc >>> s = acc / 2 ^ s := Nat.shiftRight_eq_div_pow acc s
      have hmask_eq : acc &&& ((1 <<< s) - 1) = acc % 2 ^ s := by
        rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod]
      have hq_lt : acc / 2 ^ s < 10 := (Nat.div_lt_iff_lt_mul hpos2).mpr hacc
      have hrem_lt : acc % 2 ^ s < 2 ^ s := Nat.mod_lt acc hpos2
      have hacc'_hi : (acc % 2 ^ s) * 10 < 10 * 2 ^ s := by omega
      have hterm' : (acc % 2 ^ s) * 10 = 0 ∨ s + 1 ≤ fuel + min (k + 1) s := by
        by_cases hkeq : k = s
        · subst hkeq
          left
          have hmod0 : acc % 2 ^ k = 0 := Nat.mod_eq_zero_of_dvd hdvd
          simp [hmod0]
        · right; omega
      have hdvd' : 2 ^ min (k + 1) s ∣ (acc % 2 ^ s) * 10 := by
        have h1 : 2 ^ (k + 1) ∣ (acc % 2 ^ s) * 10 :=
          two_pow_succ_dvd_mul10 (two_pow_dvd_mod hks hdvd)
        exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.min_le_left _ _)) h1
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hq_eq, hmask_eq]
      by_cases hlt768 : revOut.length < 768
      · simp only [hlt768, ↓reduceIte]
        have hrev' : ∀ x ∈ (acc / 2 ^ s) :: revOut, x < 10 := by
          intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
          · exact hq_lt
          · exact hrev x hx'
        have ih := rsDrain_props fuel s (min (k + 1) s) ((acc % 2 ^ s) * 10)
          ((acc / 2 ^ s) :: revOut) trunc hs1 hs60
          (by simp [List.length_cons]; omega) hrev' hacc'_hi (Nat.min_le_right _ _) hdvd' hterm'
        dsimp only at ih ⊢
        -- Show `S1 = S0`!
        have hS_eq :
            (decDigitsVal ((acc / 2 ^ s) :: revOut).reverse * 10 * 2 ^ s + (acc % 2 ^ s) * 10) *
              10 ^ (768 - ((acc / 2 ^ s) :: revOut).length) =
            (decDigitsVal revOut.reverse * 10 * 2 ^ s + acc) * 10 ^ (768 - revOut.length) := by
          have hrev_val : decDigitsVal ((acc / 2 ^ s) :: revOut).reverse =
              decDigitsVal revOut.reverse * 10 + acc / 2 ^ s := by
            rw [List.reverse_cons, decDigitsVal_append, decDigitsVal_cons]
            simp [decDigitsVal]
          have hdm : acc / 2 ^ s * 2 ^ s + acc % 2 ^ s = acc := by
            rw [Nat.mul_comm]; exact Nat.div_add_mod acc (2 ^ s)
          have hstep : (decDigitsVal revOut.reverse * 10 + acc / 2 ^ s) * 10 * 2 ^ s + (acc % 2 ^ s) * 10 =
              (decDigitsVal revOut.reverse * 10 * 2 ^ s + acc) * 10 := by
            have h1 : (decDigitsVal revOut.reverse * 10 + acc / 2 ^ s) * 10 * 2 ^ s =
                decDigitsVal revOut.reverse * 10 * 2 ^ s * 10 + (acc / 2 ^ s * 2 ^ s) * 10 := by
              rw [Nat.add_mul, Nat.add_mul]
              have ha : decDigitsVal revOut.reverse * 10 * 10 * 2 ^ s =
                  decDigitsVal revOut.reverse * 10 * 2 ^ s * 10 := by ac_rfl
              have hb : acc / 2 ^ s * 10 * 2 ^ s = acc / 2 ^ s * 2 ^ s * 10 := by ac_rfl
              rw [ha, hb]
            rw [h1, Nat.add_mul]
            have h2 : (acc / 2 ^ s * 2 ^ s) * 10 + (acc % 2 ^ s) * 10 = acc * 10 := by
              rw [← Nat.add_mul, hdm]
            omega
          rw [hrev_val, hstep, List.length_cons,
            show 768 - revOut.length = (768 - (revOut.length + 1)) + 1 by omega,
            Nat.pow_succ', ← Nat.mul_assoc]
        rw [hS_eq] at ih
        refine ⟨by simp [List.length_cons] at ih; omega, ih.2.1, ih.2.2.1, ?_, ?_,
          ih.2.2.2.2.2.1, ih.2.2.2.2.2.2.1, ih.2.2.2.2.2.2.2.1, ih.2.2.2.2.2.2.2.2⟩
        · intro hne
          rw [ih.2.2.2.1 (List.cons_ne_nil _ _), List.reverse_cons]
          cases hrr : revOut.reverse with
          | nil =>
            have : revOut.length = 0 := by rw [← List.length_reverse, hrr]; rfl
            exact absurd (List.eq_nil_of_length_eq_zero this) hne
          | cons hd' tl' => rfl
        · intro hnil _
          subst hnil
          rw [ih.2.2.2.1 (List.cons_ne_nil _ _)]
          rfl
      · simp only [hlt768, ↓reduceIte]
        have hlen768 : revOut.length = 768 := by omega
        -- At `length = 768`, `revOut` NEVER changes in `rsDrain`!
        have hstay : ∀ (f a : Nat) (tr : Bool), (rsDrain f s a revOut tr).1 = revOut := by
          intro f
          induction f with
          | zero => intro _ _; rfl
          | succ f ihf =>
            intro a tr; dsimp only [rsDrain]
            split
            · rfl
            · exact ihf _ _
        have hrev_eq : (rsDrain fuel s ((acc % 2 ^ s) * 10) revOut (trunc || ((acc / 2 ^ s) % 256 != 0))).1 = revOut :=
          hstay fuel _ _
        have htrunc_true : (rsDrain fuel s ((acc % 2 ^ s) * 10) revOut (trunc || ((acc / 2 ^ s) % 256 != 0))).2 = true := by
          have hwhole := rsDrain_trunc_of_pos (fuel + 1) s k acc revOut trunc hs1 hs60 hlen768
            (by omega) hacc hks hdvd hfk
          dsimp only [rsDrain] at hwhole
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hq_eq, hmask_eq] at hwhole
          have hlt768' : ¬(revOut.length < 768) := hlt768
          simp only [hlt768', ↓reduceIte] at hwhole
          exact hwhole
        rw [hrev_eq]
        refine ⟨Nat.le_refl _, hlen, hrev, fun _ => rfl, fun hnil => by rw [hnil] at hlen768; simp at hlen768, ?_, ?_, ?_, ?_⟩
        · simp only [hlen768, Nat.sub_self, Nat.pow_zero, Nat.mul_one]
          have : decDigitsVal revOut.reverse * (10 * 2 ^ s) = decDigitsVal revOut.reverse * 10 * 2 ^ s := by ac_rfl
          omega
        · simp only [hlen768, Nat.sub_self, Nat.pow_zero, Nat.mul_one, Nat.add_mul, Nat.one_mul]
          have : decDigitsVal revOut.reverse * (10 * 2 ^ s) = decDigitsVal revOut.reverse * 10 * 2 ^ s := by ac_rfl
          omega
        · intro hf; rw [htrunc_true] at hf; exact Bool.noConfusion hf
        · intro _; right
          simp only [hlen768, Nat.sub_self, Nat.pow_zero, Nat.mul_one]
          have : decDigitsVal revOut.reverse * (10 * 2 ^ s) = decDigitsVal revOut.reverse * 10 * 2 ^ s := by ac_rfl
          omega

/-- Unconditional `WF` preservation for `pureDecimalRightShift` (`1 ≤ shift ≤ 60`). -/
theorem pureDecimalRightShift_wf {ds : PureDecSeq} {shift : Nat}
    (hwf : ds.WF) (hs1 : 1 ≤ shift) (hs60 : shift ≤ 60) :
    (pureDecimalRightShift ds shift).WF := by
  unfold pureDecimalRightShift
  have hs_mod : shift % 64 = shift := Nat.mod_eq_of_lt (by omega)
  simp only [hs_mod]
  cases hdigs : ds.digits with
  | nil => simp only [List.isEmpty_nil, ↓reduceIte]; exact hwf
  | cons d0 rest0 =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    have hlt : ∀ d ∈ d0 :: rest0, d < 10 := by rw [← hdigs]; exact hwf.lt10
    have hlen : (d0 :: rest0).length ≤ 768 := by rw [← hdigs]; exact hwf.len_le
    have hhead : d0 ≠ 0 := by
      have := hwf.head_nz (by rw [hdigs]; exact List.cons_ne_nil _ _)
      rw [hdigs] at this; exact this
    have hacc0 := rsAccumDigits_props (d0 :: rest0) shift 0 0 hlt hs1 hs60 (Nat.pow_pos (by decide))
    dsimp only at hacc0
    generalize hres0 : rsAccumDigits (d0 :: rest0) shift 0 0 = res0 at hacc0 ⊢
    rcases res0 with ⟨acc0, idx0⟩
    dsimp only at hacc0 ⊢
    have hidx0_pos : 1 ≤ idx0 := by
      have hidx_eq : idx0 = (rsAccumDigits (d0 :: rest0) shift 0 0).2 := by rw [hres0]
      rw [hidx_eq]; dsimp only [rsAccumDigits]
      split
      · have hge : ∀ (xs : List Nat) (a j : Nat), j ≤ (rsAccumDigits xs shift a j).2 := by
          intro xs; induction xs with
          | nil => intro _ _; simp [rsAccumDigits]
          | cons d' _ ihx =>
            intro a j; dsimp only [rsAccumDigits]; split
            · have := ihx (a * 10 + d') (j + 1); omega
            · omega
        have := hge rest0 (0 * 10 + d0) (0 + 1); omega
      · omega
    have hacc0_pos : 0 < acc0 := by
      rw [hacc0.2.1, Nat.zero_mul, Nat.zero_add, Nat.sub_zero]
      have htake_ne : ((d0 :: rest0).take idx0) ≠ [] := by
        cases idx0 with
        | zero => omega
        | succ _ => simp
      have htake_head : ((d0 :: rest0).take idx0).getD 0 0 ≠ 0 := by
        cases idx0 with
        | zero => omega
        | succ _ => simpa using hhead
      exact Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) (decDigitsVal_ge_pow10_of_head_nz htake_ne htake_head)
    have hzero_false : (idx0 == (d0 :: rest0).length && acc0 == 0) = false := by
      simp [beq_false_of_ne (by omega : acc0 ≠ 0)]
    simp only [hzero_false, Bool.false_eq_true, ↓reduceIte]
    have hpow25 : 2 ^ shift ≤ acc0 * 10 ^ 25 := by
      have h260 : 2 ^ 60 ≤ 10 ^ 25 := by decide +kernel
      have hle2 : 2 ^ shift ≤ 2 ^ 60 := Nat.pow_le_pow_right (by decide) hs60
      have hmul : 1 * 10 ^ 25 ≤ acc0 * 10 ^ 25 := Nat.mul_le_mul_right _ (by omega)
      omega
    have hpair1 :
        let p := if idx0 == (d0 :: rest0).length then rsScaleUp 25 shift acc0 idx0 else (acc0, idx0)
        2 ^ shift ≤ p.1 ∧ p.1 < 10 * 2 ^ shift ∧ idx0 ≤ p.2 := by
      by_cases heq : idx0 == (d0 :: rest0).length
      · simp only [heq, ↓reduceIte]
        have hs := rsScaleUp_props 25 shift acc0 idx0 hs1 hs60 hacc0_pos hacc0.2.2.1 hpow25
        exact ⟨hs.2.2.2.1, hs.2.2.2.2, hs.1⟩
      · simp only [heq, Bool.false_eq_true, ↓reduceIte]
        have hlt_len : idx0 < 0 + (d0 :: rest0).length := by
          have hne : idx0 ≠ (d0 :: rest0).length := fun h => heq (beq_iff_eq.mpr h)
          omega
        exact ⟨hacc0.2.2.2.1 hlt_len, hacc0.2.2.1, Nat.le_refl _⟩
    generalize hp1 : (if idx0 == (d0 :: rest0).length then rsScaleUp 25 shift acc0 idx0 else (acc0, idx0)) = p1 at hpair1 ⊢
    rcases p1 with ⟨acc1, idx1⟩
    dsimp only at hpair1 ⊢
    split
    · exact ⟨by simp, by simp, fun h => absurd rfl h, fun _ h => absurd rfl h⟩
    · have hpair2 :
          let p2 := if idx1 < (d0 :: rest0).length then rsEmitRest ((d0 :: rest0).drop idx1) shift acc1 [] else (acc1, [])
          p2.2.length ≤ 768 ∧ (∀ x ∈ p2.2, x < 10) ∧ p2.1 < 10 * 2 ^ shift ∧
          (p2.2 ≠ [] → p2.2.reverse.getD 0 0 = acc1 / 2 ^ shift) ∧
          (p2.2 = [] → p2.1 = acc1) := by
        by_cases hlt1 : idx1 < (d0 :: rest0).length
        · simp only [hlt1, ↓reduceIte]
          have he := rsEmitRest_props ((d0 :: rest0).drop idx1) shift acc1 []
            (fun d hd => hlt d (List.mem_of_mem_drop hd))
            hs1 hs60 hpair1.2.1 (by simp)
          dsimp only at he
          refine ⟨by rw [he.1, List.length_nil, Nat.zero_add, List.length_drop]; omega,
            he.2.1, he.2.2.1, ?_, ?_⟩
          · intro _
            have hdrop_ne : (d0 :: rest0).drop idx1 ≠ [] := by
              intro hnil; have := congrArg List.length hnil
              rw [List.length_drop, List.length_nil] at this; omega
            exact he.2.2.2.2.2 rfl hdrop_ne
          · intro hnil
            have h1 := congrArg List.length hnil; rw [he.1, List.length_nil, Nat.zero_add, List.length_drop] at h1; omega
        · simp only [hlt1, ↓reduceIte]
          exact ⟨by simp, by simp, hpair1.2.1, fun h => absurd rfl h, fun _ => trivial⟩
      generalize hp2 : (if idx1 < (d0 :: rest0).length then rsEmitRest ((d0 :: rest0).drop idx1) shift acc1 [] else (acc1, [])) = p2 at hpair2 ⊢
      rcases p2 with ⟨acc2, revOut1⟩
      dsimp only at hpair2 ⊢
      have hdr := rsDrain_props (shift + 1) shift 0 acc2 revOut1 ds.truncated hs1 hs60
        hpair2.1 hpair2.2.1 hpair2.2.2.1 (Nat.zero_le _) (by simp) (Or.inr (by omega))
      dsimp only at hdr
      generalize hp3 : rsDrain (shift + 1) shift acc2 revOut1 ds.truncated = p3 at hdr ⊢
      rcases p3 with ⟨revOut2, trunc2⟩
      dsimp only at hdr ⊢
      have hpos2 : 0 < 2 ^ shift := Nat.pow_pos (by decide)
      have hq1_pos : acc1 / 2 ^ shift ≠ 0 := by
        have := Nat.div_le_div_right (c := 2 ^ shift) hpair1.1
        rw [Nat.div_self hpos2] at this; omega
      have hhead2 : revOut2.reverse.getD 0 0 = acc1 / 2 ^ shift := by
        by_cases hrev1 : revOut1 = []
        · have hacc2_eq : acc2 = acc1 := hpair2.2.2.2.2 hrev1
          exact (hdr.2.2.2.2.1 hrev1 (by omega)).trans (by rw [hacc2_eq])
        · rw [hdr.2.2.2.1 hrev1, hpair2.2.2.2.1 hrev1]
      have hrev2_ne : revOut2.reverse ≠ [] := by
        intro hnil; rw [hnil] at hhead2; simp at hhead2; exact hq1_pos hhead2.symm
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact Nat.le_trans (trimTrailingZeros_length_le _) (by rw [List.length_reverse]; exact hdr.2.1)
      · exact trimTrailingZeros_lt10 fun x hx => hdr.2.2.1 x (List.mem_reverse.mp hx)
      · cases hrr : revOut2.reverse with
        | nil => exact absurd hrr hrev2_ne
        | cons hd' tl' =>
          rw [hrr] at hhead2
          have hhd_nz : hd' ≠ 0 := by
            change hd' = acc1 / 2 ^ shift at hhead2
            rw [hhead2]; exact hq1_pos
          have ht := trimTrailingZeros_head (ds := tl') hhd_nz
          intro _; rw [ht.2]; exact hhd_nz
      · intro _; exact trimTrailingZeros_last_nz _

private theorem pureDecSeq_rat_mul_pow10 {ds : PureDecSeq} (hwf : ds.WF) (hdp : ds.dp.toInt ≤ 768) :
    ds.rat.1 * 10 ^ (768 - ds.dp.toInt).toNat =
      decDigitsVal ds.digits * 10 ^ (768 - ds.digits.length) * ds.rat.2 := by
  unfold PureDecSeq.rat
  have hle768 := hwf.len_le
  by_cases he : ds.dp.toInt - (ds.digits.length : Int) ≥ 0
  · simp only [he, ↓reduceIte, Nat.mul_one]
    rw [Nat.mul_assoc, ← Nat.pow_add,
      show (ds.dp.toInt - (ds.digits.length : Int)).toNat + (768 - ds.dp.toInt).toNat =
        768 - ds.digits.length by omega]
  · simp only [he, ↓reduceIte]
    have hms : (768 - ds.dp.toInt).toNat =
        (768 - ds.digits.length) + (-(ds.dp.toInt - (ds.digits.length : Int))).toNat := by omega
    rw [hms, Nat.pow_add, ← Nat.mul_assoc]

private theorem pureDecimalRightShift_approx_tail {ds ds' : PureDecSeq} {shift idx1 : Nat}
    {revOut2 : List Nat}
    (hwf : ds.WF) (hne : ds.digits ≠ [])
    (hwf' : ds'.WF) (hds'_ne : ds'.digits ≠ [])
    (hdp_lo : -2028 ≤ ds.dp.toInt) (hdp_hi : ds.dp.toInt ≤ 768)
    (hidx1_pos : 1 ≤ idx1) (hidx1_le20 : idx1 ≤ 20)
    (hdp'_eq : ds'.dp.toInt = ds.dp.toInt - (idx1 : Int) + 1)
    (hdigs'_eq : ds'.digits = trimTrailingZeros revOut2.reverse)
    (hrev2_len : revOut2.length ≤ 768)
    (hrev2_lt : ∀ x ∈ revOut2, x < 10)
    (hN'_lo : decDigitsVal revOut2.reverse * 10 ^ (768 - revOut2.length) * (10 * 2 ^ shift) ≤
      decDigitsVal ds.digits * 10 ^ (768 + idx1 - ds.digits.length))
    (hN'_hi : decDigitsVal ds.digits * 10 ^ (768 + idx1 - ds.digits.length) <
      (decDigitsVal revOut2.reverse * 10 ^ (768 - revOut2.length) + 1) * (10 * 2 ^ shift))
    (hN'_exact : ds'.truncated = false → ds.truncated = false ∧
      decDigitsVal revOut2.reverse * 10 ^ (768 - revOut2.length) * (10 * 2 ^ shift) =
        decDigitsVal ds.digits * 10 ^ (768 + idx1 - ds.digits.length))
    (hN'_strict : ds'.truncated = true → ds.truncated = true ∨
      decDigitsVal revOut2.reverse * 10 ^ (768 - revOut2.length) * (10 * 2 ^ shift) <
        decDigitsVal ds.digits * 10 ^ (768 + idx1 - ds.digits.length)) :
    DecSeqApprox ds' ds.rat.1 (ds.rat.2 * 2 ^ shift) ∧
    (ds'.truncated = false → ds.truncated = false) ∧
    (ds'.truncated = true → ds.truncated = true ∨ ds'.rat.1 * (ds.rat.2 * 2 ^ shift) < ds.rat.1 * ds'.rat.2) ∧
    ds.dp.toInt - 19 ≤ ds'.dp.toInt ∧ ds'.dp.toInt ≤ ds.dp.toInt := by
  let N' : Nat := decDigitsVal ds'.digits * 10 ^ (768 - ds'.digits.length)
  have hN'_eq : N' = decDigitsVal revOut2.reverse * 10 ^ (768 - revOut2.length) := by
    dsimp only [N']
    rw [hdigs'_eq]
    have htv := trimTrailingZeros_val revOut2.reverse
    have hle_tr := trimTrailingZeros_length_le revOut2.reverse
    have hlen_rev : revOut2.reverse.length = revOut2.length := List.length_reverse
    rw [htv, Nat.mul_assoc, ← Nat.pow_add,
      show 768 - (trimTrailingZeros revOut2.reverse).length =
        (revOut2.reverse.length - (trimTrailingZeros revOut2.reverse).length) + (768 - revOut2.length) by omega]
  rw [← hN'_eq] at hN'_lo hN'_hi hN'_exact hN'_strict
  let m' : Nat := (768 - ds'.dp.toInt).toNat
  have hm'_eq : (m' : Int) = 768 - ds'.dp.toInt := by dsimp only [m']; omega
  have hN'_rat : ds'.rat.1 * 10 ^ m' = N' * ds'.rat.2 :=
    pureDecSeq_rat_mul_pow10 hwf' (by omega)
  have hds_rat : ds.rat.1 * 10 ^ (m' + 1) = decDigitsVal ds.digits * 10 ^ (768 + idx1 - ds.digits.length) * ds.rat.2 := by
    have hbase := pureDecSeq_rat_mul_pow10 hwf hdp_hi
    have hlen_le := hwf.len_le
    have hstep : m' + 1 = (768 - ds.dp.toInt).toNat + idx1 := by omega
    rw [hstep, Nat.pow_add, ← Nat.mul_assoc, hbase]
    have hexp : (768 - ds.digits.length) + idx1 = 768 + idx1 - ds.digits.length := by omega
    calc decDigitsVal ds.digits * 10 ^ (768 - ds.digits.length) * ds.rat.2 * 10 ^ idx1
        = decDigitsVal ds.digits * (10 ^ (768 - ds.digits.length) * 10 ^ idx1) * ds.rat.2 := by
            rw [Nat.mul_right_comm _ ds.rat.2, Nat.mul_assoc (decDigitsVal ds.digits)]
      _ = decDigitsVal ds.digits * 10 ^ (768 + idx1 - ds.digits.length) * ds.rat.2 := by
            rw [← Nat.pow_add, hexp]
  have hpos10 : 0 < 10 ^ (m' + 1) := Nat.pow_pos (by decide)
  have hval_le : ds'.rat.1 * (ds.rat.2 * 2 ^ shift) ≤ ds.rat.1 * ds'.rat.2 := by
    have h1 : ds'.rat.1 * (ds.rat.2 * 2 ^ shift) * 10 ^ (m' + 1) ≤ ds.rat.1 * ds'.rat.2 * 10 ^ (m' + 1) := by
      calc ds'.rat.1 * (ds.rat.2 * 2 ^ shift) * 10 ^ (m' + 1)
          = ds'.rat.1 * 10 ^ m' * (10 * 2 ^ shift) * ds.rat.2 := by rw [Nat.pow_succ]; ac_rfl
        _ = N' * (10 * 2 ^ shift) * ds'.rat.2 * ds.rat.2 := by rw [hN'_rat]; ac_rfl
        _ ≤ decDigitsVal ds.digits * 10 ^ (768 + idx1 - ds.digits.length) * ds'.rat.2 * ds.rat.2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hN'_lo)
        _ = ds.rat.1 * 10 ^ (m' + 1) * ds'.rat.2 := by
            rw [Nat.mul_right_comm _ ds'.rat.2, ← hds_rat]
        _ = ds.rat.1 * ds'.rat.2 * 10 ^ (m' + 1) := by rw [Nat.mul_right_comm]
    exact Nat.le_of_mul_le_mul_right h1 hpos10
  let P768 : Nat := 10 ^ 768
  have hN'_lt : N' + 1 ≤ P768 := by
    rw [hN'_eq]
    have hlt_rev := decDigitsVal_lt_pow10 (ds := revOut2.reverse)
      (fun x hx => hrev2_lt x (List.mem_reverse.mp hx))
    rw [List.length_reverse] at hlt_rev
    have h1 : (decDigitsVal revOut2.reverse + 1) * 10 ^ (768 - revOut2.length) ≤
        10 ^ revOut2.length * 10 ^ (768 - revOut2.length) := Nat.mul_le_mul_right _ hlt_rev
    have h2 : 10 ^ revOut2.length * 10 ^ (768 - revOut2.length) = P768 := by
      dsimp only [P768]
      rw [← Nat.pow_add, show revOut2.length + (768 - revOut2.length) = 768 by omega]
    rw [h2, Nat.add_mul, Nat.one_mul] at h1
    exact Nat.le_trans (Nat.add_le_add_left (Nat.pow_pos (by decide)) _) h1
  have hlt_ten :
      if ds'.dp.toInt ≥ 0 then ds.rat.1 < ds.rat.2 * 2 ^ shift * 10 ^ ds'.dp.toInt.toNat
      else ds.rat.1 * 10 ^ (-ds'.dp.toInt).toNat < ds.rat.2 * 2 ^ shift := by
    have hbig : ds.rat.1 * 10 ^ (m' + 1) < P768 * (10 * 2 ^ shift) * ds.rat.2 := by
      rw [hds_rat]
      exact Nat.mul_lt_mul_of_pos_right
        (Nat.lt_of_lt_of_le hN'_hi (Nat.mul_le_mul_right (10 * 2 ^ shift) hN'_lt))
        (decSeq_rat_pos hwf hne).2
    by_cases h0 : ds'.dp.toInt ≥ 0
    · simp only [h0, ↓reduceIte]
      have h1 : ds.rat.1 * 10 ^ (m' + 1) < ds.rat.2 * 2 ^ shift * 10 ^ ds'.dp.toInt.toNat * 10 ^ (m' + 1) := by
        have hrhs : ds.rat.2 * 2 ^ shift * 10 ^ ds'.dp.toInt.toNat * 10 ^ (m' + 1) =
            P768 * (10 * 2 ^ shift) * ds.rat.2 := by
          have hsum768 : ds'.dp.toInt.toNat + m' = 768 := by omega
          rw [Nat.pow_succ]
          have hrearr : ds.rat.2 * 2 ^ shift * 10 ^ ds'.dp.toInt.toNat * (10 ^ m' * 10) =
              (10 ^ ds'.dp.toInt.toNat * 10 ^ m') * (10 * 2 ^ shift) * ds.rat.2 := by ac_rfl
          dsimp only [P768]
          rw [hrearr, ← Nat.pow_add, hsum768]
        rw [hrhs]; exact hbig
      exact Nat.lt_of_mul_lt_mul_right h1
    · simp only [h0, ↓reduceIte]
      have h1 : ds.rat.1 * 10 ^ (-ds'.dp.toInt).toNat * (P768 * 10) <
          ds.rat.2 * 2 ^ shift * (P768 * 10) := by
        have hlhs : ds.rat.1 * 10 ^ (-ds'.dp.toInt).toNat * (P768 * 10) = ds.rat.1 * 10 ^ (m' + 1) := by
          have hsum768 : (-ds'.dp.toInt).toNat + 768 = m' := by omega
          have hrearr : ∀ T : Nat, ds.rat.1 * 10 ^ (-ds'.dp.toInt).toNat * (T * 10) =
              ds.rat.1 * ((10 ^ (-ds'.dp.toInt).toNat * T) * 10) := fun _ => by ac_rfl
          have hmul : 10 ^ (-ds'.dp.toInt).toNat * P768 = 10 ^ m' := by
            dsimp only [P768]; rw [← hsum768, Nat.pow_add]
          rw [hrearr P768, hmul, ← Nat.pow_succ]
        have hrhs : ds.rat.2 * 2 ^ shift * (P768 * 10) = P768 * (10 * 2 ^ shift) * ds.rat.2 := by
          have hgen : ∀ T : Nat, ds.rat.2 * 2 ^ shift * (T * 10) = T * (10 * 2 ^ shift) * ds.rat.2 :=
            fun _ => by ac_rfl
          exact hgen P768
        rw [hlhs, hrhs]; exact hbig
      exact Nat.lt_of_mul_lt_mul_right h1
  have herr : ds.rat.1 * (ds'.rat.2 * 10 ^ m') < (ds'.rat.1 * 10 ^ m' + ds'.rat.2) * (ds.rat.2 * 2 ^ shift) := by
    have h1 : ds.rat.1 * (ds'.rat.2 * 10 ^ m') * 10 <
        (ds'.rat.1 * 10 ^ m' + ds'.rat.2) * (ds.rat.2 * 2 ^ shift) * 10 := by
      have hlhs : ds.rat.1 * (ds'.rat.2 * 10 ^ m') * 10 =
          decDigitsVal ds.digits * 10 ^ (768 + idx1 - ds.digits.length) * ds.rat.2 * ds'.rat.2 := by
        calc ds.rat.1 * (ds'.rat.2 * 10 ^ m') * 10
            = ds.rat.1 * (10 ^ m' * 10) * ds'.rat.2 := by ac_rfl
          _ = ds.rat.1 * 10 ^ (m' + 1) * ds'.rat.2 := by rw [Nat.pow_succ]
          _ = decDigitsVal ds.digits * 10 ^ (768 + idx1 - ds.digits.length) * ds.rat.2 * ds'.rat.2 := by rw [hds_rat]
      have hrhs : (ds'.rat.1 * 10 ^ m' + ds'.rat.2) * (ds.rat.2 * 2 ^ shift) * 10 =
          (N' + 1) * (10 * 2 ^ shift) * ds.rat.2 * ds'.rat.2 := by
        rw [hN'_rat, show N' * ds'.rat.2 + ds'.rat.2 = (N' + 1) * ds'.rat.2 by rw [Nat.add_mul, Nat.one_mul]]
        ac_rfl
      rw [hlhs, hrhs]
      exact Nat.mul_lt_mul_of_pos_right
        (Nat.mul_lt_mul_of_pos_right hN'_hi (decSeq_rat_pos hwf hne).2)
        (decSeq_rat_pos hwf' hds'_ne).2
    exact Nat.lt_of_mul_lt_mul_right h1
  have hexact : ds'.truncated = false → ds'.rat.1 * (ds.rat.2 * 2 ^ shift) = ds.rat.1 * ds'.rat.2 := by
    intro ht
    have heq := (hN'_exact ht).2
    have h1 : ds'.rat.1 * (ds.rat.2 * 2 ^ shift) * 10 ^ (m' + 1) = ds.rat.1 * ds'.rat.2 * 10 ^ (m' + 1) := by
      calc ds'.rat.1 * (ds.rat.2 * 2 ^ shift) * 10 ^ (m' + 1)
          = ds'.rat.1 * 10 ^ m' * (10 * 2 ^ shift) * ds.rat.2 := by rw [Nat.pow_succ]; ac_rfl
        _ = N' * (10 * 2 ^ shift) * ds'.rat.2 * ds.rat.2 := by rw [hN'_rat]; ac_rfl
        _ = decDigitsVal ds.digits * 10 ^ (768 + idx1 - ds.digits.length) * ds'.rat.2 * ds.rat.2 := by rw [heq]
        _ = ds.rat.1 * 10 ^ (m' + 1) * ds'.rat.2 := by
            rw [Nat.mul_right_comm _ ds'.rat.2, ← hds_rat]
        _ = ds.rat.1 * ds'.rat.2 * 10 ^ (m' + 1) := by rw [Nat.mul_right_comm]
    exact Nat.eq_of_mul_eq_mul_right hpos10 h1
  have hstrict : ds'.truncated = true →
      ds.truncated = true ∨ ds'.rat.1 * (ds.rat.2 * 2 ^ shift) < ds.rat.1 * ds'.rat.2 := by
    intro ht
    rcases hN'_strict ht with ht0 | hltN
    · exact Or.inl ht0
    · right
      have h1 : ds'.rat.1 * (ds.rat.2 * 2 ^ shift) * 10 ^ (m' + 1) < ds.rat.1 * ds'.rat.2 * 10 ^ (m' + 1) := by
        calc ds'.rat.1 * (ds.rat.2 * 2 ^ shift) * 10 ^ (m' + 1)
            = ds'.rat.1 * 10 ^ m' * (10 * 2 ^ shift) * ds.rat.2 := by rw [Nat.pow_succ]; ac_rfl
          _ = N' * (10 * 2 ^ shift) * ds'.rat.2 * ds.rat.2 := by rw [hN'_rat]; ac_rfl
          _ < decDigitsVal ds.digits * 10 ^ (768 + idx1 - ds.digits.length) * ds'.rat.2 * ds.rat.2 :=
              Nat.mul_lt_mul_of_pos_right
                (Nat.mul_lt_mul_of_pos_right hltN (decSeq_rat_pos hwf' hds'_ne).2)
                (decSeq_rat_pos hwf hne).2
          _ = ds.rat.1 * 10 ^ (m' + 1) * ds'.rat.2 := by
              rw [Nat.mul_right_comm _ ds'.rat.2, ← hds_rat]
          _ = ds.rat.1 * ds'.rat.2 * 10 ^ (m' + 1) := by rw [Nat.mul_right_comm]
      exact Nat.lt_of_mul_lt_mul_right h1
  exact ⟨{ wf := hwf', nonempty := hds'_ne, dp_range := by omega, val_le := hval_le,
           lt_ten_dp := hlt_ten, exact_of_not_trunc := hexact, err_lt_ulp := herr },
         fun ht => (hN'_exact ht).1, hstrict, by omega, by omega⟩

/-- One-step 768-digit exactness of `pureDecimalRightShift`: on any well-formed non-empty `ds`
    with `1 ≤ shift ≤ 60` and `-2028 ≤ ds.dp.toInt ≤ 768`, `pureDecimalRightShift ds shift` is a
    `DecSeqApprox` of `ds.rat.1 / (ds.rat.2 * 2^shift)`, and `dp' ∈ [dp - 19, dp]`. -/
theorem pureDecimalRightShift_approx_self {ds : PureDecSeq} {shift : Nat}
    (hwf : ds.WF) (hne : ds.digits ≠ []) (hs1 : 1 ≤ shift) (hs60 : shift ≤ 60)
    (hdp_lo : -2028 ≤ ds.dp.toInt) (hdp_hi : ds.dp.toInt ≤ 768) :
    let ds' := pureDecimalRightShift ds shift
    DecSeqApprox ds' ds.rat.1 (ds.rat.2 * 2 ^ shift) ∧
    (ds'.truncated = false → ds.truncated = false) ∧
    (ds'.truncated = true → ds.truncated = true ∨ ds'.rat.1 * (ds.rat.2 * 2 ^ shift) < ds.rat.1 * ds'.rat.2) ∧
    ds.dp.toInt - 19 ≤ ds'.dp.toInt ∧ ds'.dp.toInt ≤ ds.dp.toInt := by
  dsimp only
  unfold pureDecimalRightShift
  have hs_mod : shift % 64 = shift := Nat.mod_eq_of_lt (by omega)
  simp only [hs_mod]
  cases hdigs : ds.digits with
  | nil => exact absurd hdigs hne
  | cons d0 rest0 =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    have hlt : ∀ d ∈ d0 :: rest0, d < 10 := by rw [← hdigs]; exact hwf.lt10
    have hlen : (d0 :: rest0).length ≤ 768 := by rw [← hdigs]; exact hwf.len_le
    have hhead : d0 ≠ 0 := by
      have := hwf.head_nz hne; rw [hdigs] at this; exact this
    have hacc0 := rsAccumDigits_props (d0 :: rest0) shift 0 0 hlt hs1 hs60 (Nat.pow_pos (by decide))
    dsimp only at hacc0
    generalize hres0 : rsAccumDigits (d0 :: rest0) shift 0 0 = res0 at hacc0 ⊢
    rcases res0 with ⟨acc0, idx0⟩
    dsimp only at hacc0 ⊢
    have hidx0_pos : 1 ≤ idx0 := by
      have hidx_eq : idx0 = (rsAccumDigits (d0 :: rest0) shift 0 0).2 := by rw [hres0]
      rw [hidx_eq]; dsimp only [rsAccumDigits]
      split
      · have hge : ∀ (xs : List Nat) (a j : Nat), j ≤ (rsAccumDigits xs shift a j).2 := by
          intro xs; induction xs with
          | nil => intro _ _; simp [rsAccumDigits]
          | cons d' _ ihx =>
            intro a j; dsimp only [rsAccumDigits]; split
            · have := ihx (a * 10 + d') (j + 1); omega
            · omega
        have := hge rest0 (0 * 10 + d0) (0 + 1); omega
      · omega
    have hacc0_pos : 0 < acc0 := by
      rw [hacc0.2.1, Nat.zero_mul, Nat.zero_add, Nat.sub_zero]
      have htake_ne : ((d0 :: rest0).take idx0) ≠ [] := by cases idx0 with | zero => omega | succ _ => simp
      have htake_head : ((d0 :: rest0).take idx0).getD 0 0 ≠ 0 := by cases idx0 with | zero => omega | succ _ => simpa using hhead
      exact Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) (decDigitsVal_ge_pow10_of_head_nz htake_ne htake_head)
    have hzero_false : (idx0 == (d0 :: rest0).length && acc0 == 0) = false := by
      simp [beq_false_of_ne (by omega : acc0 ≠ 0)]
    simp only [hzero_false, Bool.false_eq_true, ↓reduceIte]
    have hpow25 : 2 ^ shift ≤ acc0 * 10 ^ 25 := by
      have h260 : 2 ^ 60 ≤ 10 ^ 25 := by decide +kernel
      have hle2 : 2 ^ shift ≤ 2 ^ 60 := Nat.pow_le_pow_right (by decide) hs60
      have hmul : 1 * 10 ^ 25 ≤ acc0 * 10 ^ 25 := Nat.mul_le_mul_right _ (by omega)
      omega
    have hpair1 :
        let p := if idx0 == (d0 :: rest0).length then rsScaleUp 25 shift acc0 idx0 else (acc0, idx0)
        2 ^ shift ≤ p.1 ∧ p.1 < 10 * 2 ^ shift ∧ idx0 ≤ p.2 ∧ p.2 ≤ (d0 :: rest0).length + 25 ∧
        (p.2 < (d0 :: rest0).length → p.2 = idx0 ∧ p.1 = decDigitsVal ((d0 :: rest0).take p.2)) ∧
        ((d0 :: rest0).length ≤ p.2 → p.1 = decDigitsVal (d0 :: rest0) * 10 ^ (p.2 - (d0 :: rest0).length)) := by
      by_cases heq : idx0 == (d0 :: rest0).length
      · simp only [heq, ↓reduceIte]
        have heq' : idx0 = (d0 :: rest0).length := beq_iff_eq.mp heq
        have hs := rsScaleUp_props 25 shift acc0 idx0 hs1 hs60 hacc0_pos hacc0.2.2.1 hpow25
        refine ⟨hs.2.2.2.1, hs.2.2.2.2, hs.1, by omega, fun hlt' => by omega, fun _ => ?_⟩
        rw [hs.2.2.1, hacc0.2.2.2.2 (by omega), Nat.zero_mul, Nat.zero_add, heq']
      · simp only [heq, Bool.false_eq_true, ↓reduceIte]
        have hlt_len : idx0 < 0 + (d0 :: rest0).length := by
          have hne' : idx0 ≠ (d0 :: rest0).length := fun h => heq (beq_iff_eq.mpr h)
          omega
        refine ⟨hacc0.2.2.2.1 hlt_len, hacc0.2.2.1, Nat.le_refl _, by omega, fun _ => ?_, fun hge => by omega⟩
        exact ⟨trivial, by rw [hacc0.2.1, Nat.zero_mul, Nat.zero_add, Nat.sub_zero]⟩
    generalize hp1 : (if idx0 == (d0 :: rest0).length then rsScaleUp 25 shift acc0 idx0 else (acc0, idx0)) = p1 at hpair1 ⊢
    rcases p1 with ⟨acc1, idx1⟩
    dsimp only at hpair1 ⊢
    have hacc1_ge_pow10 : 10 ^ (idx1 - 1) ≤ acc1 := by
      by_cases hlt1 : idx1 < (d0 :: rest0).length
      · rw [(hpair1.2.2.2.2.1 hlt1).2]
        have htake_len : ((d0 :: rest0).take idx1).length = idx1 := by rw [List.length_take]; omega
        have htake_ne : ((d0 :: rest0).take idx1) ≠ [] := by cases idx1 with | zero => omega | succ _ => simp
        have htake_head : ((d0 :: rest0).take idx1).getD 0 0 ≠ 0 := by cases idx1 with | zero => omega | succ _ => simpa using hhead
        simpa [htake_len] using decDigitsVal_ge_pow10_of_head_nz htake_ne htake_head
      · rw [hpair1.2.2.2.2.2 (by omega)]
        have hge_all := decDigitsVal_ge_pow10_of_head_nz (List.cons_ne_nil d0 rest0) (by simpa using hhead)
        have hlen_pos : 1 ≤ (d0 :: rest0).length := by simp
        have hexp : idx1 - 1 = ((d0 :: rest0).length - 1) + (idx1 - (d0 :: rest0).length) := by omega
        rw [hexp, Nat.pow_add]
        exact Nat.mul_le_mul_right _ hge_all
    have hidx1_le20 : idx1 ≤ 20 := by
      have h10_20 : 10 * 2 ^ 60 < 10 ^ 20 := by decide +kernel
      have h2_le : 10 * 2 ^ shift ≤ 10 * 2 ^ 60 := Nat.mul_le_mul_left 10 (Nat.pow_le_pow_right (by decide) hs60)
      have hlt20 : 10 ^ (idx1 - 1) < 10 ^ 20 := by omega
      apply Nat.le_of_not_lt
      intro hgt20
      have hge20 : 10 ^ 20 ≤ 10 ^ (idx1 - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hdp'_toInt : (ds.dp - BitVec.ofNat 32 idx1 + 1#32).toInt = ds.dp.toInt - (idx1 : Int) + 1 := by
      have h1 : (BitVec.ofNat 32 idx1).toInt = (idx1 : Int) := bv32_toInt_ofNat (by omega)
      have h2 : (1#32 : BitVec 32).toInt = 1 := by decide
      have hsub : (ds.dp - BitVec.ofNat 32 idx1).toInt = ds.dp.toInt - (idx1 : Int) := by
        rw [bv32_toInt_sub (by omega) (by omega), h1]
      rw [bv32_toInt_add (by omega) (by omega), hsub, h2]
    have hnot_under : ¬((ds.dp - BitVec.ofNat 32 idx1 + 1#32).toInt < -2047) := by omega
    simp only [hnot_under, ↓reduceIte]
    let L : Nat := (d0 :: rest0).length
    have hL_le : L ≤ 768 := hlen
    have hpair2 :
        let p2 := if idx1 < L then rsEmitRest ((d0 :: rest0).drop idx1) shift acc1 [] else (acc1, [])
        p2.2.length ≤ 768 ∧ (∀ x ∈ p2.2, x < 10) ∧ p2.1 < 10 * 2 ^ shift ∧
        (p2.2 ≠ [] → p2.2.reverse.getD 0 0 = acc1 / 2 ^ shift) ∧
        (p2.2 = [] → p2.1 = acc1) ∧
        (decDigitsVal p2.2.reverse * 10 * 2 ^ shift + p2.1) * 10 ^ (768 - p2.2.length) =
          decDigitsVal (d0 :: rest0) * 10 ^ (768 + idx1 - L) := by
      by_cases hlt1 : idx1 < L
      · simp only [hlt1, ↓reduceIte]
        have he := rsEmitRest_props ((d0 :: rest0).drop idx1) shift acc1 []
          (fun d hd => hlt d (List.mem_of_mem_drop hd))
          hs1 hs60 hpair1.2.1 (by simp)
        dsimp only at he
        have hlen_r1 : (rsEmitRest ((d0 :: rest0).drop idx1) shift acc1 []).2.length = L - idx1 := by
          rw [he.1, List.length_nil, Nat.zero_add, List.length_drop]
        refine ⟨by omega, he.2.1, he.2.2.1, ?_, ?_, ?_⟩
        · intro _
          have hdrop_ne : (d0 :: rest0).drop idx1 ≠ [] := by
            intro hnil
            have h1 := congrArg List.length hnil
            rw [List.length_drop, List.length_nil] at h1
            dsimp only [L] at hlt1; omega
          exact he.2.2.2.2.2 rfl hdrop_ne
        · intro hnil
          have h1 := congrArg List.length hnil
          rw [hlen_r1, List.length_nil] at h1; omega
        · rw [he.2.2.2.1, hlen_r1, List.reverse_nil, decDigitsVal, List.foldl_nil]
          simp only [Nat.zero_mul, Nat.zero_add, List.length_drop]
          rw [(hpair1.2.2.2.2.1 hlt1).2]
          have hjoin : decDigitsVal ((d0 :: rest0).take idx1) * 10 ^ (L - idx1) +
              decDigitsVal ((d0 :: rest0).drop idx1) = decDigitsVal (d0 :: rest0) := by
            have hsp : d0 :: rest0 = (d0 :: rest0).take idx1 ++ (d0 :: rest0).drop idx1 :=
              (List.take_append_drop idx1 (d0 :: rest0)).symm
            conv => rhs; rw [hsp]
            rw [decDigitsVal_append, List.length_drop]
          rw [hjoin]
          congr 2; omega
      · simp only [hlt1, ↓reduceIte]
        refine ⟨by simp, by simp, hpair1.2.1, fun h => absurd rfl h, fun _ => trivial, ?_⟩
        have hgeL : (d0 :: rest0).length ≤ idx1 := Nat.le_of_not_lt hlt1
        have hexpL : (idx1 - (d0 :: rest0).length) + 768 = 768 + idx1 - L := by
          change (idx1 - L) + 768 = 768 + idx1 - L; omega
        rw [List.reverse_nil, List.length_nil, decDigitsVal, List.foldl_nil,
            Nat.zero_mul, Nat.zero_add, Nat.sub_zero]
        rw [hpair1.2.2.2.2.2 hgeL, Nat.mul_assoc, ← Nat.pow_add 10 (idx1 - (d0 :: rest0).length) 768, hexpL]
    generalize hp2 : (if idx1 < L then rsEmitRest ((d0 :: rest0).drop idx1) shift acc1 [] else (acc1, [])) = p2 at hpair2 ⊢
    rcases p2 with ⟨acc2, revOut1⟩
    dsimp only at hpair2 ⊢
    have hdr := rsDrain_props (shift + 1) shift 0 acc2 revOut1 ds.truncated hs1 hs60
      hpair2.1 hpair2.2.1 hpair2.2.2.1 (Nat.zero_le _) (by simp) (Or.inr (by omega))
    dsimp only at hdr
    generalize hp3 : rsDrain (shift + 1) shift acc2 revOut1 ds.truncated = p3 at hdr ⊢
    rcases p3 with ⟨revOut2, trunc2⟩
    dsimp only at hdr ⊢
    let ds' : PureDecSeq :=
      { digits := trimTrailingZeros revOut2.reverse
        dp := ds.dp - BitVec.ofNat 32 idx1 + 1#32
        truncated := trunc2 }
    have hpos2 : 0 < 2 ^ shift := Nat.pow_pos (by decide)
    have hq1_pos : acc1 / 2 ^ shift ≠ 0 := by
      have := Nat.div_le_div_right (c := 2 ^ shift) hpair1.1
      rw [Nat.div_self hpos2] at this; omega
    have hhead2 : revOut2.reverse.getD 0 0 = acc1 / 2 ^ shift := by
      by_cases hrev1 : revOut1 = []
      · have hacc2_eq : acc2 = acc1 := hpair2.2.2.2.2.1 hrev1
        exact (hdr.2.2.2.2.1 hrev1 (by omega)).trans (by rw [hacc2_eq])
      · rw [hdr.2.2.2.1 hrev1, hpair2.2.2.2.1 hrev1]
    have hrev2_ne : revOut2.reverse ≠ [] := by
      intro hnil; rw [hnil] at hhead2; simp at hhead2; exact hq1_pos hhead2.symm
    have hds'_ne : ds'.digits ≠ [] := by
      dsimp only [ds']
      cases hrr : revOut2.reverse with
      | nil => exact absurd hrr hrev2_ne
      | cons hd' tl' =>
        rw [hrr] at hhead2
        have hhd_nz : hd' ≠ 0 := by
          change hd' = acc1 / 2 ^ shift at hhead2
          rw [hhead2]; exact hq1_pos
        exact (trimTrailingZeros_head (ds := tl') hhd_nz).1
    have hwf' : ds'.WF := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact Nat.le_trans (trimTrailingZeros_length_le _) (by rw [List.length_reverse]; exact hdr.2.1)
      · exact trimTrailingZeros_lt10 fun x hx => hdr.2.2.1 x (List.mem_reverse.mp hx)
      · dsimp only [ds']
        cases hrr : revOut2.reverse with
        | nil => exact absurd hrr hrev2_ne
        | cons hd' tl' =>
          rw [hrr] at hhead2
          have hhd_nz : hd' ≠ 0 := by
            change hd' = acc1 / 2 ^ shift at hhead2
            rw [hhead2]; exact hq1_pos
          have ht := trimTrailingZeros_head (ds := tl') hhd_nz
          intro _; rw [ht.2]; exact hhd_nz
      · intro _; exact trimTrailingZeros_last_nz _
    have hN'_lo : decDigitsVal revOut2.reverse * 10 ^ (768 - revOut2.length) * (10 * 2 ^ shift) ≤
        decDigitsVal ds.digits * 10 ^ (768 + idx1 - ds.digits.length) := by
      simp only [hdigs]; rw [← hpair2.2.2.2.2.2]; exact hdr.2.2.2.2.2.1
    have hN'_hi : decDigitsVal ds.digits * 10 ^ (768 + idx1 - ds.digits.length) <
        (decDigitsVal revOut2.reverse * 10 ^ (768 - revOut2.length) + 1) * (10 * 2 ^ shift) := by
      simp only [hdigs]; rw [← hpair2.2.2.2.2.2]; exact hdr.2.2.2.2.2.2.1
    have hN'_exact : ds'.truncated = false → ds.truncated = false ∧
        decDigitsVal revOut2.reverse * 10 ^ (768 - revOut2.length) * (10 * 2 ^ shift) =
          decDigitsVal ds.digits * 10 ^ (768 + idx1 - ds.digits.length) := by
      intro ht; simp only [hdigs]; rw [← hpair2.2.2.2.2.2]; exact hdr.2.2.2.2.2.2.2.1 ht
    have hN'_strict : ds'.truncated = true → ds.truncated = true ∨
        decDigitsVal revOut2.reverse * 10 ^ (768 - revOut2.length) * (10 * 2 ^ shift) <
          decDigitsVal ds.digits * 10 ^ (768 + idx1 - ds.digits.length) := by
      intro ht; simp only [hdigs]; rw [← hpair2.2.2.2.2.2]; exact hdr.2.2.2.2.2.2.2.2 ht
    exact pureDecimalRightShift_approx_tail hwf hne hwf' hds'_ne hdp_lo hdp_hi
      (by omega) hidx1_le20 hdp'_toInt rfl hdr.2.1 hdr.2.2.1 hN'_lo hN'_hi hN'_exact hN'_strict

/-- `DecSeqFaithful` preservation across `pureDecimalRightShift`! -/
theorem pureDecimalRightShift_faithful {ds : PureDecSeq} {num den shift : Nat} {k : Int}
    (hF : DecSeqFaithful ds num den k)
    (hs1 : 1 ≤ shift) (hs60 : shift ≤ 60)
    (hdp_lo : -2028 ≤ ds.dp.toInt)
    (hdk' : (pureDecimalRightShift ds shift).dp.toInt - (k - (shift : Int)) ≤ 768) :
    let ds' := pureDecimalRightShift ds shift
    DecSeqFaithful ds' num (den * 2 ^ shift) (k - (shift : Int)) ∧
    ds.dp.toInt - 19 ≤ ds'.dp.toInt ∧ ds'.dp.toInt ≤ ds.dp.toInt := by
  have hself := pureDecimalRightShift_approx_self hF.wf hF.nonempty hs1 hs60 hdp_lo hF.dp_range.2
  dsimp only at hself ⊢
  generalize hds'_eq : pureDecimalRightShift ds shift = ds' at hself hdk' ⊢
  have hpos2 : 0 < 2 ^ shift := Nat.pow_pos (by decide)
  have hrpos := decSeq_rat_pos hF.wf hF.nonempty
  have hrpos' := decSeq_rat_pos hself.1.wf hself.1.nonempty
  have hval_le : ds'.rat.1 * (den * 2 ^ shift) ≤ num * ds'.rat.2 := by
    have h1 : ds'.rat.1 * (den * 2 ^ shift) * ds.rat.2 ≤ num * ds'.rat.2 * ds.rat.2 := by
      calc ds'.rat.1 * (den * 2 ^ shift) * ds.rat.2
          = ds'.rat.1 * (ds.rat.2 * 2 ^ shift) * den := by ac_rfl
        _ ≤ ds.rat.1 * ds'.rat.2 * den := Nat.mul_le_mul_right _ hself.1.val_le
        _ = ds.rat.1 * den * ds'.rat.2 := by ac_rfl
        _ ≤ num * ds.rat.2 * ds'.rat.2 := Nat.mul_le_mul_right _ hF.val_le
        _ = num * ds'.rat.2 * ds.rat.2 := by ac_rfl
    exact Nat.le_of_mul_le_mul_right h1 hrpos.2
  have hexact : ds'.truncated = false → ds'.rat.1 * (den * 2 ^ shift) = num * ds'.rat.2 := by
    intro ht
    have ht0 := hself.2.1 ht
    have h1 : ds'.rat.1 * (den * 2 ^ shift) * ds.rat.2 = num * ds'.rat.2 * ds.rat.2 := by
      calc ds'.rat.1 * (den * 2 ^ shift) * ds.rat.2
          = ds'.rat.1 * (ds.rat.2 * 2 ^ shift) * den := by ac_rfl
        _ = ds.rat.1 * ds'.rat.2 * den := by rw [hself.1.exact_of_not_trunc ht]
        _ = ds.rat.1 * den * ds'.rat.2 := by ac_rfl
        _ = num * ds.rat.2 * ds'.rat.2 := by rw [hF.exact_of_not_trunc ht0]
        _ = num * ds'.rat.2 * ds.rat.2 := by ac_rfl
    exact Nat.eq_of_mul_eq_mul_right hrpos.2 h1
  have hstrict : ds'.truncated = true → ds'.rat.1 * (den * 2 ^ shift) < num * ds'.rat.2 := by
    intro ht
    have h1 : ds'.rat.1 * (den * 2 ^ shift) * ds.rat.2 < num * ds'.rat.2 * ds.rat.2 := by
      rcases hself.2.2.1 ht with ht0 | hlt_self
      · calc ds'.rat.1 * (den * 2 ^ shift) * ds.rat.2
            = ds'.rat.1 * (ds.rat.2 * 2 ^ shift) * den := by ac_rfl
          _ ≤ ds.rat.1 * ds'.rat.2 * den := Nat.mul_le_mul_right _ hself.1.val_le
          _ = ds.rat.1 * den * ds'.rat.2 := by ac_rfl
          _ < num * ds.rat.2 * ds'.rat.2 := Nat.mul_lt_mul_of_pos_right (hF.strict_of_trunc ht0) hrpos'.2
          _ = num * ds'.rat.2 * ds.rat.2 := by ac_rfl
      · calc ds'.rat.1 * (den * 2 ^ shift) * ds.rat.2
            = ds'.rat.1 * (ds.rat.2 * 2 ^ shift) * den := by ac_rfl
          _ < ds.rat.1 * ds'.rat.2 * den := Nat.mul_lt_mul_of_pos_right hlt_self hF.den_pos
          _ = ds.rat.1 * den * ds'.rat.2 := by ac_rfl
          _ ≤ num * ds.rat.2 * ds'.rat.2 := Nat.mul_le_mul_right _ hF.val_le
          _ = num * ds'.rat.2 * ds.rat.2 := by ac_rfl
    exact Nat.lt_of_mul_lt_mul_right h1
  have hdyad : ∀ a : Nat,
      (if k - (shift : Int) ≥ 0 then a * 2 ^ (k - (shift : Int)).toNat * (den * 2 ^ shift) ≤ num
       else a * (den * 2 ^ shift) ≤ num * 2 ^ (-(k - (shift : Int))).toNat) →
      if k - (shift : Int) ≥ 0 then a * 2 ^ (k - (shift : Int)).toNat * ds'.rat.2 ≤ ds'.rat.1
      else a * ds'.rat.2 ≤ ds'.rat.1 * 2 ^ (-(k - (shift : Int))).toNat := by
    intro a hle
    apply decSeqApprox_dyadic_le hself.1 hdk'
    -- Lift `a * 2^(k - shift) ≤ num / (den * 2^shift)` to `a * 2^k ≤ num / den`, apply `hF.dyadic_le`, then divide by `2^shift`!
    by_cases hks : k - (shift : Int) ≥ 0
    · have hk : k ≥ 0 := by omega
      simp only [hks, ↓reduceIte] at hle ⊢
      have hpow : 2 ^ k.toNat = 2 ^ (k - (shift : Int)).toNat * 2 ^ shift := by
        rw [← Nat.pow_add]; congr 1; omega
      have hstep := hF.dyadic_le a (by
        simp only [hk, ↓reduceIte]
        rw [hpow]; simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hle)
      simp only [hk, ↓reduceIte] at hstep
      rw [hpow] at hstep
      simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hstep
    · simp only [hks, ↓reduceIte] at hle ⊢
      by_cases hk : k ≥ 0
      · have hstep := hF.dyadic_le a (by
          simp only [hk, ↓reduceIte]
          have hpow : 2 ^ shift = 2 ^ k.toNat * 2 ^ (-(k - (shift : Int))).toNat := by
            rw [← Nat.pow_add]; congr 1; omega
          rw [hpow] at hle
          have h1 : a * 2 ^ k.toNat * den * 2 ^ (-(k - (shift : Int))).toNat ≤
              num * 2 ^ (-(k - (shift : Int))).toNat := by
            calc a * 2 ^ k.toNat * den * 2 ^ (-(k - (shift : Int))).toNat
                = a * (den * (2 ^ k.toNat * 2 ^ (-(k - (shift : Int))).toNat)) := by ac_rfl
              _ ≤ num * 2 ^ (-(k - (shift : Int))).toNat := hle
          exact Nat.le_of_mul_le_mul_right h1 (Nat.pow_pos (by decide)))
        simp only [hk, ↓reduceIte] at hstep
        have hpow : 2 ^ shift = 2 ^ k.toNat * 2 ^ (-(k - (shift : Int))).toNat := by
          rw [← Nat.pow_add]; congr 1; omega
        rw [hpow]
        calc a * (ds.rat.2 * (2 ^ k.toNat * 2 ^ (-(k - (shift : Int))).toNat))
            = a * 2 ^ k.toNat * ds.rat.2 * 2 ^ (-(k - (shift : Int))).toNat := by ac_rfl
          _ ≤ ds.rat.1 * 2 ^ (-(k - (shift : Int))).toNat := Nat.mul_le_mul_right _ hstep
      · have hpow : 2 ^ (-(k - (shift : Int))).toNat = 2 ^ (-k).toNat * 2 ^ shift := by
          rw [← Nat.pow_add]; congr 1; omega
        have hstep := hF.dyadic_le a (by
          simp only [hk, ↓reduceIte]
          rw [hpow] at hle
          have h1 : a * den * 2 ^ shift ≤ num * 2 ^ (-k).toNat * 2 ^ shift := by
            calc a * den * 2 ^ shift = a * (den * 2 ^ shift) := by ac_rfl
              _ ≤ num * (2 ^ (-k).toNat * 2 ^ shift) := hle
              _ = num * 2 ^ (-k).toNat * 2 ^ shift := by ac_rfl
          exact Nat.le_of_mul_le_mul_right h1 hpos2)
        simp only [hk, ↓reduceIte] at hstep
        rw [hpow]
        calc a * (ds.rat.2 * 2 ^ shift) = a * ds.rat.2 * 2 ^ shift := by ac_rfl
          _ ≤ ds.rat.1 * 2 ^ (-k).toNat * 2 ^ shift := Nat.mul_le_mul_right _ hstep
          _ = ds.rat.1 * (2 ^ (-k).toNat * 2 ^ shift) := by ac_rfl
  exact ⟨{ wf := hself.1.wf
           nonempty := hself.1.nonempty
           dp_range := hself.1.dp_range
           num_pos := hF.num_pos
           den_pos := Nat.mul_pos hF.den_pos hpos2
           val_le := hval_le
           exact_of_not_trunc := hexact
           strict_of_trunc := hstrict
           dyadic_le := hdyad },
         hself.2.2.2.1, hself.2.2.2.2⟩

/-! ### 7.3 `left_shift` Exactness & `DecSeqFaithful` Preservation -/

private theorem digitsLtLex_iff :
    ∀ (as bs : List Nat),
      (∀ d ∈ as, d < 10) →
      (∀ d ∈ bs, d < 10) →
      (bs = [] ∨ bs.getLast? ≠ some 0) →
      (digitsLtLex as bs = true ↔
        decDigitsVal as * 10 ^ bs.length < decDigitsVal bs * 10 ^ as.length)
  | _, [], _, _, _ => by simp [digitsLtLex, decDigitsVal]
  | [], b :: bs, _, hbs, hlast => by
    simp only [digitsLtLex, decDigitsVal, List.foldl_nil, Nat.zero_mul, List.length_nil, Nat.pow_zero,
      Nat.mul_one, true_iff]
    -- Show `decDigitsVal (b :: bs) > 0` from `getLast? ≠ some 0`
    have hnz : ∃ d ∈ b :: bs, d ≠ 0 := by
      have hne : b :: bs ≠ [] := List.cons_ne_nil _ _
      have hlast_ne : (b :: bs).getLast? ≠ some 0 := hlast.resolve_left hne
      have hgl : (b :: bs).getLast? = some ((b :: bs).getLast hne) := List.getLast?_eq_some_getLast hne
      refine ⟨(b :: bs).getLast hne, List.getLast_mem hne, ?_⟩
      intro h0; rw [h0] at hgl; exact hlast_ne hgl
    rcases hnz with ⟨d, hd_mem, hd_ne⟩
    have hpos : ∀ (xs : List Nat), (∃ x ∈ xs, x ≠ 0) → 0 < decDigitsVal xs := by
      intro xs
      induction xs with
      | nil => intro ⟨_, hm, _⟩; simp at hm
      | cons x xs' ihx =>
        intro ⟨y, hy, hyne⟩
        rw [decDigitsVal_cons]
        rcases List.mem_cons.mp hy with rfl | hy'
        · have h1 : 1 * 10 ^ xs'.length ≤ y * 10 ^ xs'.length := Nat.mul_le_mul_right _ (by omega)
          have h2 : 0 < 10 ^ xs'.length := Nat.pow_pos (by decide)
          omega
        · have := ihx ⟨y, hy', hyne⟩; omega
    exact hpos (b :: bs) ⟨d, hd_mem, hd_ne⟩
  | a :: as, b :: bs, has, hbs, hlast => by
    have ha : a < 10 := has a (List.mem_cons_self ..)
    have hb : b < 10 := hbs b (List.mem_cons_self ..)
    have has' : ∀ d ∈ as, d < 10 := fun d hd => has d (List.mem_cons_of_mem _ hd)
    have hbs' : ∀ d ∈ bs, d < 10 := fun d hd => hbs d (List.mem_cons_of_mem _ hd)
    have hlast' : bs = [] ∨ bs.getLast? ≠ some 0 := by
      cases bs with
      | nil => exact Or.inl rfl
      | cons b2 bs2 =>
        right
        have h1 : (b :: b2 :: bs2).getLast? ≠ some 0 := hlast.resolve_left (List.cons_ne_nil _ _)
        simpa [List.getLast?_cons_cons] using h1
    dsimp only [digitsLtLex]
    rw [decDigitsVal_cons, decDigitsVal_cons, List.length_cons, List.length_cons, Nat.pow_succ', Nat.pow_succ']
    by_cases hab : a = b
    · subst hab
      simp only [beq_self_eq_true, ↓reduceIte]
      rw [digitsLtLex_iff as bs has' hbs' hlast']
      have hpos10 : 0 < 10 := by decide
      have h1 : (a * 10 ^ as.length + decDigitsVal as) * (10 * 10 ^ bs.length) =
          a * 10 * (10 ^ as.length * 10 ^ bs.length) + decDigitsVal as * 10 ^ bs.length * 10 := by
        rw [Nat.add_mul]; ac_rfl
      have h2 : (a * 10 ^ bs.length + decDigitsVal bs) * (10 * 10 ^ as.length) =
          a * 10 * (10 ^ as.length * 10 ^ bs.length) + decDigitsVal bs * 10 ^ as.length * 10 := by
        rw [Nat.add_mul]; ac_rfl
      rw [h1, h2]
      constructor
      · intro hlt
        have := Nat.mul_lt_mul_of_pos_right hlt hpos10; omega
      · intro hlt
        have hmul : decDigitsVal as * 10 ^ bs.length * 10 < decDigitsVal bs * 10 ^ as.length * 10 := by omega
        exact Nat.lt_of_mul_lt_mul_right hmul
    · have hbeq : (a == b) = false := beq_false_of_ne hab
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
      have hvas : decDigitsVal as < 10 ^ as.length := decDigitsVal_lt_pow10 has'
      have hvbs : decDigitsVal bs < 10 ^ bs.length := decDigitsVal_lt_pow10 hbs'
      have hp1 : 0 < 10 ^ as.length := Nat.pow_pos (by decide)
      have hp2 : 0 < 10 ^ bs.length := Nat.pow_pos (by decide)
      have hpos10 : 0 < 10 := by decide
      constructor
      · intro hlt
        have hL : (a * 10 ^ as.length + decDigitsVal as) * (10 * 10 ^ bs.length) <
            (a + 1) * 10 ^ as.length * (10 * 10 ^ bs.length) := by
          apply Nat.mul_lt_mul_of_pos_right _ (Nat.mul_pos hpos10 hp2)
          rw [Nat.add_mul, Nat.one_mul]; omega
        have hM : (a + 1) * 10 ^ as.length * (10 * 10 ^ bs.length) ≤
            b * 10 ^ bs.length * (10 * 10 ^ as.length) := by
          have : b * 10 ^ bs.length * (10 * 10 ^ as.length) = b * (10 ^ as.length * (10 * 10 ^ bs.length)) := by ac_rfl
          rw [this, Nat.mul_assoc]
          exact Nat.mul_le_mul_right _ (by omega)
        have hR : b * 10 ^ bs.length * (10 * 10 ^ as.length) ≤
            (b * 10 ^ bs.length + decDigitsVal bs) * (10 * 10 ^ as.length) :=
          Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
        omega
      · intro hlt
        apply Nat.lt_of_not_ge
        intro hge
        have hba : b < a := by omega
        have hL : (b * 10 ^ bs.length + decDigitsVal bs) * (10 * 10 ^ as.length) <
            (b + 1) * 10 ^ bs.length * (10 * 10 ^ as.length) := by
          apply Nat.mul_lt_mul_of_pos_right _ (Nat.mul_pos hpos10 hp1)
          rw [Nat.add_mul, Nat.one_mul]; omega
        have hM : (b + 1) * 10 ^ bs.length * (10 * 10 ^ as.length) ≤
            a * 10 ^ as.length * (10 * 10 ^ bs.length) := by
          have : a * 10 ^ as.length * (10 * 10 ^ bs.length) = a * (10 ^ bs.length * (10 * 10 ^ as.length)) := by ac_rfl
          rw [this, Nat.mul_assoc]
          exact Nat.mul_le_mul_right _ (by omega)
        have hR : a * 10 ^ as.length * (10 * 10 ^ bs.length) ≤
            (a * 10 ^ as.length + decDigitsVal as) * (10 * 10 ^ bs.length) :=
          Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
        omega

private theorem log10_bounds : ∀ n : Nat, 0 < n → 10 ^ log10 n ≤ n ∧ n < 10 ^ (log10 n + 1) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hpos
    unfold log10
    by_cases hlt : n < 10
    · simp only [hlt, ↓reduceDIte, Nat.pow_zero, Nat.zero_add, Nat.pow_one]
      exact ⟨by omega, trivial⟩
    · simp only [hlt, ↓reduceDIte]
      have hdiv_pos : 0 < n / 10 := by omega
      have hdiv_lt : n / 10 < n := by omega
      obtain ⟨hlo, hhi⟩ := ih (n / 10) hdiv_lt hdiv_pos
      have h1 : 10 ^ (1 + log10 (n / 10)) = 10 ^ log10 (n / 10) * 10 := by
        rw [Nat.add_comm, Nat.pow_succ]
      have h2 : 10 ^ (1 + log10 (n / 10) + 1) = 10 ^ (log10 (n / 10) + 1) * 10 := by
        rw [Nat.add_comm 1 (log10 (n / 10)), Nat.pow_succ]
      rw [h1, h2]
      constructor
      · have := Nat.mul_le_mul_right 10 hlo; omega
      · have := Nat.mul_le_mul_right 10 hhi; omega

private theorem log10_eq_of_bounds {n k : Nat} (hlo : 10 ^ k ≤ n) (hhi : n < 10 ^ (k + 1)) :
    log10 n = k := by
  have hpos : 0 < n := Nat.lt_of_lt_of_le (Nat.pow_pos (a := 10) (by decide)) hlo
  obtain ⟨h1, h2⟩ := log10_bounds n hpos
  have hlt1 : log10 n < k + 1 := by
    apply Nat.lt_of_not_ge; intro hge
    have hpow : 10 ^ (k + 1) ≤ 10 ^ log10 n := Nat.pow_le_pow_right (by decide) hge
    omega
  have hlt2 : k < log10 n + 1 := by
    apply Nat.lt_of_not_ge; intro hge
    have hpow : 10 ^ (log10 n + 1) ≤ 10 ^ k := Nat.pow_le_pow_right (by decide) hge
    omega
  omega

private theorem two_pow_mod_five_ne_zero : ∀ s : Nat, 2 ^ s % 5 ≠ 0
  | 0 => by decide
  | s + 1 => by
    have ih := two_pow_mod_five_ne_zero s
    rw [Nat.pow_succ, Nat.mul_mod]
    omega

private theorem five_pow_mod_two : ∀ s : Nat, 5 ^ s % 2 = 1
  | 0 => rfl
  | s + 1 => by rw [Nat.pow_succ, Nat.mul_mod, five_pow_mod_two s]

private theorem pow5DigitsProps {s : Nat} (hs1 : 1 ≤ s) (hs60 : s ≤ 60) :
    let ds := base10Digits (5 ^ s)
    let d0 := log10 (2 ^ s) + 1
    d0 ≤ s ∧ d0 ≤ 19 ∧ 10 ^ (d0 - 1) ≤ 2 ^ s ∧ 2 ^ s < 10 ^ d0 ∧
    ds.length = s - log10 (2 ^ s) ∧ decDigitsVal ds = 5 ^ s ∧
    (∀ d ∈ ds, d < 10) ∧ ds.getLast? ≠ some 0 := by
  dsimp only
  have hpos2 : 0 < 2 ^ s := Nat.pow_pos (by decide)
  obtain ⟨hlo2, hhi2⟩ := log10_bounds (2 ^ s) hpos2
  generalize hk_eq : log10 (2 ^ s) = k at hlo2 hhi2 ⊢
  have hlt_pow2 : 10 ^ k < 2 ^ s := by
    apply Nat.lt_of_le_of_ne hlo2
    intro heq
    cases k with
    | zero =>
      have : 2 ≤ 2 ^ s := by
        have := Nat.pow_le_pow_right (n := 2) (by decide) hs1; simpa using this
      simp at heq; omega
    | succ k' =>
      have h5dvd : 10 ^ (k' + 1) % 5 = 0 := by
        rw [Nat.pow_succ, Nat.mul_mod]; simp
      rw [heq] at h5dvd
      exact two_pow_mod_five_ne_zero s h5dvd
  have h2_lt_10s : 2 ^ s < 10 ^ s := Nat.pow_lt_pow_left (by decide) (by omega)
  have hk_lt_s : k < s := by
    apply Nat.lt_of_not_ge; intro hge
    have hpow : 10 ^ s ≤ 10 ^ k := Nat.pow_le_pow_right (by decide) hge
    omega
  have h2_le_60 : 2 ^ s ≤ 2 ^ 60 := Nat.pow_le_pow_right (by decide) hs60
  have h60_lt_19 : 2 ^ 60 < 10 ^ 19 := by decide
  have hk_lt_19 : k < 19 := by
    apply Nat.lt_of_not_ge; intro hge
    have hpow : 10 ^ 19 ≤ 10 ^ k := Nat.pow_le_pow_right (by decide) hge
    omega
  have h10s : 2 ^ s * 5 ^ s = 10 ^ s := by rw [← Nat.mul_pow]
  have h5_lo : 10 ^ (s - k - 1) ≤ 5 ^ s := by
    have hmul : 10 ^ (k + 1) * 10 ^ (s - k - 1) < 10 ^ (k + 1) * 5 ^ s := by
      rw [← Nat.pow_add, show k + 1 + (s - k - 1) = s by omega, ← h10s]
      exact Nat.mul_lt_mul_of_pos_right hhi2 (Nat.pow_pos (by decide))
    exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left hmul)
  have h5_hi : 5 ^ s < 10 ^ (s - k - 1 + 1) := by
    have hmul : 10 ^ k * 5 ^ s < 10 ^ k * 10 ^ (s - k - 1 + 1) := by
      rw [← Nat.pow_add, show k + (s - k - 1 + 1) = s by omega, ← h10s]
      exact Nat.mul_lt_mul_of_pos_right hlt_pow2 (Nat.pow_pos (by decide))
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hlog5 : log10 (5 ^ s) = s - k - 1 := log10_eq_of_bounds h5_lo h5_hi
  have hlen5 : (base10Digits (5 ^ s)).length = s - k := by
    rw [base10Digits_length, hlog5]; omega
  have hlast_ne : (base10Digits (5 ^ s)).getLast? ≠ some 0 := by
    intro hlast
    rcases List.eq_nil_or_concat (base10Digits (5 ^ s)) with hnil | ⟨pref, last, hcat⟩
    · rw [hnil] at hlast; simp at hlast
    · rw [List.concat_eq_append] at hcat
      rw [hcat, List.getLast?_concat] at hlast
      have hlast0 : last = 0 := Option.some.inj hlast
      subst hlast0
      have hval := decDigitsVal_base10Digits (5 ^ s)
      rw [hcat, decDigitsVal_append, List.length_singleton, Nat.pow_one] at hval
      have h0 : decDigitsVal [0] = 0 := rfl
      rw [h0, Nat.add_zero] at hval
      have hmod := five_pow_mod_two s
      rw [← hval] at hmod
      omega
  exact ⟨by omega, by omega, by simpa using hlo2, hhi2, hlen5,
         decDigitsVal_base10Digits (5 ^ s), base10Digits_lt10 (5 ^ s), hlast_ne⟩

/-- Exact digit-count specification of `lsDelta ds s`: for `1 ≤ s ≤ 60` and well-formed non-empty
    `ds`, `decDigitsVal ds * 2^s` has EXACTLY `ds.length + lsDelta ds s` decimal digits! -/
theorem lsDelta_spec {ds : List Nat} {s : Nat}
    (hne : ds ≠ []) (hlt : ∀ d ∈ ds, d < 10) (hh : ds.getD 0 0 ≠ 0)
    (hs1 : 1 ≤ s) (hs60 : s ≤ 60) :
    let delta := lsDelta ds s
    delta ≤ s ∧ delta ≤ 19 ∧
    10 ^ (ds.length + delta - 1) ≤ decDigitsVal ds * 2 ^ s ∧
    decDigitsVal ds * 2 ^ s < 10 ^ (ds.length + delta) := by
  have hp := pow5DigitsProps hs1 hs60
  dsimp only at hp
  let p5 := base10Digits (5 ^ s)
  let d0 := log10 (2 ^ s) + 1
  have hlt_iff := digitsLtLex_iff ds p5 hlt hp.2.2.2.2.2.2.1 (Or.inr hp.2.2.2.2.2.2.2)
  rw [hp.2.2.2.2.1, hp.2.2.2.2.2.1] at hlt_iff
  have hge_ds := decDigitsVal_ge_pow10_of_head_nz hne hh
  have hlt_ds := decDigitsVal_lt_pow10 hlt
  have h10s : 2 ^ s * 5 ^ s = 10 ^ s := by rw [← Nat.mul_pow]
  have hpos5 : 0 < 5 ^ s := Nat.pow_pos (by decide)
  have hlen_pos : 1 ≤ ds.length := by cases ds with | nil => exact absurd rfl hne | cons _ _ => simp
  have hexp_s : s - log10 (2 ^ s) + (d0 - 1) = s := by dsimp only [d0]; omega
  unfold lsDelta
  dsimp only
  by_cases hlex : digitsLtLex ds (base10Digits (5 ^ s)) = true
  · simp only [hlex, ↓reduceIte]
    have hlt_mul := hlt_iff.mp hlex
    refine ⟨by omega, by omega, ?_, ?_⟩
    · have hexp : ds.length + (d0 - 1) - 1 = (ds.length - 1) + (d0 - 1) := by omega
      rw [hexp, Nat.pow_add]
      exact Nat.mul_le_mul hge_ds hp.2.2.1
    · have h1 : decDigitsVal ds * 2 ^ s * 5 ^ s < 10 ^ (ds.length + (d0 - 1)) * 5 ^ s := by
        calc decDigitsVal ds * 2 ^ s * 5 ^ s
            = decDigitsVal ds * (2 ^ s * 5 ^ s) := by ac_rfl
          _ = decDigitsVal ds * 10 ^ s := by rw [h10s]
          _ = decDigitsVal ds * 10 ^ (s - log10 (2 ^ s)) * 10 ^ (d0 - 1) := by
              rw [Nat.mul_assoc, ← Nat.pow_add, hexp_s]
          _ < 5 ^ s * 10 ^ ds.length * 10 ^ (d0 - 1) :=
              Nat.mul_lt_mul_of_pos_right hlt_mul (Nat.pow_pos (by decide))
          _ = 10 ^ (ds.length + (d0 - 1)) * 5 ^ s := by rw [Nat.pow_add]; ac_rfl
      exact Nat.lt_of_mul_lt_mul_right h1
  · have hbf : digitsLtLex ds (base10Digits (5 ^ s)) = false := by
      cases h : digitsLtLex ds (base10Digits (5 ^ s)) <;> simp_all
    simp only [hbf, Bool.false_eq_true, ↓reduceIte]
    have hge_mul : 5 ^ s * 10 ^ ds.length ≤ decDigitsVal ds * 10 ^ (s - log10 (2 ^ s)) := by
      apply Nat.le_of_not_lt; intro hlt_m; exact hlex (hlt_iff.mpr hlt_m)
    refine ⟨hp.1, hp.2.1, ?_, ?_⟩
    · have h1 : 10 ^ (ds.length + d0 - 1) * 5 ^ s ≤ decDigitsVal ds * 2 ^ s * 5 ^ s := by
        calc 10 ^ (ds.length + d0 - 1) * 5 ^ s
            = 5 ^ s * 10 ^ ds.length * 10 ^ (d0 - 1) := by
                rw [show ds.length + d0 - 1 = ds.length + (d0 - 1) by omega, Nat.pow_add]; ac_rfl
          _ ≤ decDigitsVal ds * 10 ^ (s - log10 (2 ^ s)) * 10 ^ (d0 - 1) :=
                Nat.mul_le_mul_right _ hge_mul
          _ = decDigitsVal ds * 10 ^ s := by rw [Nat.mul_assoc, ← Nat.pow_add, hexp_s]
          _ = decDigitsVal ds * 2 ^ s * 5 ^ s := by rw [← h10s]; ac_rfl
      exact Nat.le_of_mul_le_mul_right h1 hpos5
    · rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_lt_of_lt hlt_ds hp.2.2.2.1

private theorem lsMulPass_props :
    ∀ (rev : List Nat) (s delta carry dropCount dropped : Nat) (out : List Nat) (trunc : Bool),
      delta ≤ 768 →
      (∀ d ∈ rev, d < 10) →
      (∀ x ∈ out, x < 10) →
      dropped < 10 ^ dropCount →
      (trunc = false → dropped = 0) →
      (rev.length + delta ≥ 768 → out = []) →
      (rev.length + delta < 768 → out.length + (rev.length + delta) ≤ 768 ∧
        (out.length + (rev.length + delta) < 768 → dropCount = 0 ∧ dropped = 0)) →
      let res := lsMulPass rev s delta (rev.length - 1) carry out trunc
      ∃ dropCount' dropped',
        (∀ x ∈ res.2.1, x < 10) ∧
        res.2.1.length + dropCount' = out.length + dropCount + rev.length ∧
        res.2.1.length + delta = min (out.length + dropCount + rev.length + delta) 768 ∧
        dropped' < 10 ^ dropCount' ∧
        (res.2.2 = false → trunc = false ∧ dropped' = 0) ∧
        (0 < dropped → 0 < dropped') ∧
        (res.2.2 = true → trunc = true ∨ 0 < dropped') ∧
        res.1 * 10 ^ (res.2.1.length + dropCount') + (decDigitsVal res.2.1 * 10 ^ dropCount' + dropped') =
          (decDigitsVal rev.reverse * 2 ^ s + carry) * 10 ^ (out.length + dropCount) +
          (decDigitsVal out * 10 ^ dropCount + dropped)
  | [], s, delta, carry, dropCount, dropped, out, trunc, hdelta, _, hout, hdrop_lt, htrunc, hge, hlt => by
    dsimp only [lsMulPass, List.length_nil, Nat.zero_add, List.reverse_nil]
    simp only [List.length_nil, Nat.zero_add] at hge hlt
    have hnil_val : decDigitsVal [] = 0 := rfl
    refine ⟨dropCount, dropped, hout, by omega, ?_, hdrop_lt, fun ht => ⟨ht, htrunc ht⟩, id, fun ht => Or.inl ht, by simp [hnil_val]⟩
    by_cases hd : delta < 768
    · have h1 := hlt hd
      by_cases h2 : out.length + delta < 768
      · have h0 := h1.2 h2; omega
      · omega
    · have ho := hge (by omega); subst ho; simp; omega
  | d :: rest, s, delta, carry, dropCount, dropped, out, trunc, hdelta, hrev, hout, hdrop_lt, htrunc, hge, hlt => by
    have hd : d < 10 := hrev d (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, x < 10 := fun x hx => hrev x (List.mem_cons_of_mem _ hx)
    have hidx : (d :: rest).length - 1 = rest.length := by simp
    dsimp only [lsMulPass]
    rw [hidx]
    let v := d * 2 ^ s + carry
    let q := v / 10
    let rem := v % 10
    have hrem_lt : rem < 10 := Nat.mod_lt v (by decide)
    have hv_eq : q * 10 + rem = d * 2 ^ s + carry := by
      have := Nat.div_add_mod v 10; rw [Nat.mul_comm] at this; exact this
    have hrev_val : decDigitsVal (d :: rest).reverse = decDigitsVal rest.reverse * 10 + d := by
      rw [List.reverse_cons, decDigitsVal_append, decDigitsVal_cons]
      simp [decDigitsVal]
    have hstep_val : decDigitsVal (d :: rest).reverse * 2 ^ s + carry =
        (decDigitsVal rest.reverse * 2 ^ s + q) * 10 + rem := by
      rw [hrev_val, Nat.add_mul]
      have : decDigitsVal rest.reverse * 10 * 2 ^ s = decDigitsVal rest.reverse * 2 ^ s * 10 := by ac_rfl
      rw [this, Nat.add_assoc, ← hv_eq, Nat.add_mul, Nat.add_assoc]
    by_cases hlt768 : rest.length + delta < 768
    · simp only [hlt768, ↓reduceIte]
      have hout' : ∀ x ∈ rem :: out, x < 10 := by
        intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
        · exact hrem_lt
        · exact hout x hx'
      have ih := lsMulPass_props rest s delta q dropCount dropped (rem :: out) trunc
        hdelta hrest hout' hdrop_lt htrunc (fun h => by omega)
        (fun _ => by
          by_cases hbig : (d :: rest).length + delta < 768
          · have h1 := hlt hbig; simp only [List.length_cons] at h1 ⊢
            exact ⟨by omega, fun hlt' => h1.2 (by omega)⟩
          · have ho := hge (by omega); subst ho; simp only [List.length_cons, List.length_nil] at hbig ⊢
            exact ⟨by omega, fun hlt' => by omega⟩)
      dsimp only at ih ⊢
      rcases ih with ⟨dc', dr', h1, h2, h3, h4, h5, hpos_dr, hstrict_dr, h6⟩
      dsimp only [q, rem, v] at h1 h2 h3 h4 h5 hpos_dr hstrict_dr h6 ⊢
      simp only [List.length_cons] at h2 h3 ⊢
      refine ⟨dc', dr', h1, by omega, by omega, h4, h5, hpos_dr, hstrict_dr, ?_⟩
      rw [h6, hstep_val, decDigitsVal_cons]
      simp only [List.length_cons]
      have hexp : out.length + 1 + dropCount = (out.length + dropCount) + 1 := by omega
      rw [hexp, Nat.pow_succ']
      have ha : (decDigitsVal rest.reverse * 2 ^ s + q) * (10 * 10 ^ (out.length + dropCount)) =
          (decDigitsVal rest.reverse * 2 ^ s + q) * 10 * 10 ^ (out.length + dropCount) := by ac_rfl
      have hb : rem * 10 ^ out.length * 10 ^ dropCount = rem * 10 ^ (out.length + dropCount) := by
        rw [Nat.mul_assoc, ← Nat.pow_add]
      dsimp only [q, rem, v] at ha hb ⊢
      rw [ha, Nat.add_mul (rem * 10 ^ out.length), hb, Nat.add_mul ((decDigitsVal rest.reverse * 2 ^ s + (d * 2 ^ s + carry) / 10) * 10),
          Nat.add_assoc, Nat.add_assoc]
    · simp only [hlt768, ↓reduceIte]
      have ho : out = [] := hge (by simp only [List.length_cons]; omega)
      subst ho
      have hdrop'_lt : rem * 10 ^ dropCount + dropped < 10 ^ (dropCount + 1) := by
        rw [Nat.pow_succ']
        have hmul : (rem + 1) * 10 ^ dropCount ≤ 10 * 10 ^ dropCount := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.one_mul] at hmul; omega
      have htrunc' : (trunc || (rem != 0)) = false → rem * 10 ^ dropCount + dropped = 0 := by
        intro hf
        simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hf
        rw [hf.2, Nat.zero_mul, htrunc hf.1]
      have ih := lsMulPass_props rest s delta q (dropCount + 1) (rem * 10 ^ dropCount + dropped) []
        (trunc || (rem != 0)) hdelta hrest (by simp) hdrop'_lt htrunc' (fun _ => rfl) (fun h => by omega)
      dsimp only at ih ⊢
      rcases ih with ⟨dc', dr', h1, h2, h3, h4, h5, hpos_dr, hstrict_dr, h6⟩
      dsimp only [q, rem, v] at h1 h2 h3 h4 h5 hpos_dr hstrict_dr h6 ⊢
      simp only [List.length_cons, List.length_nil] at h2 h3 ⊢
      refine ⟨dc', dr', h1, by omega, by omega, h4, ?_, ?_, ?_, ?_⟩
      · intro hf; have hh := h5 hf
        simp only [Bool.or_eq_false_iff] at hh
        exact ⟨hh.1.1, hh.2⟩
      · intro hpos; exact hpos_dr (by omega)
      · intro ht
        rcases hstrict_dr ht with hor | hpos
        · simp only [Bool.or_eq_true, bne_iff_ne] at hor
          rcases hor with ht0 | hrem_ne
          · exact Or.inl ht0
          · right; apply hpos_dr
            have hpow : 0 < 10 ^ dropCount := Nat.pow_pos (by decide)
            have hmul : 0 < (d * 2 ^ s + carry) % 10 * 10 ^ dropCount := Nat.mul_pos (by omega) hpow
            omega
        · exact Or.inr hpos
      · have hnil_val : decDigitsVal [] = 0 := rfl
        rw [h6, hstep_val]
        simp only [List.length_nil, Nat.zero_add, hnil_val, Nat.zero_mul]
        rw [Nat.pow_succ']
        have ha : (decDigitsVal rest.reverse * 2 ^ s + q) * (10 * 10 ^ dropCount) =
            (decDigitsVal rest.reverse * 2 ^ s + q) * 10 * 10 ^ dropCount := by ac_rfl
        dsimp only [q, rem, v] at ha ⊢
        rw [ha, Nat.add_mul ((decDigitsVal rest.reverse * 2 ^ s + (d * 2 ^ s + carry) / 10) * 10),
            Nat.add_assoc]

private theorem lsFlushCarry_props :
    ∀ (fuel pos carry : Nat) (out : List Nat) (trunc : Bool),
      (∀ x ∈ out, x < 10) →
      pos < 768 →
      0 < carry →
      carry < 10 ^ (pos + 1) →
      pos + 1 ≤ fuel →
      let res := lsFlushCarry fuel pos carry out trunc
      res.2 = trunc ∧
      (∀ x ∈ res.1, x < 10) ∧
      res.1.length ≤ out.length + pos + 1 ∧
      (10 ^ pos ≤ carry → res.1.length = out.length + pos + 1 ∧ res.1.getD 0 0 ≠ 0) ∧
      decDigitsVal res.1 = carry * 10 ^ out.length + decDigitsVal out
  | 0, pos, _, _, _, _, _, _, _, hfuel => by omega
  | fuel + 1, pos, carry, out, trunc, hout, hpos768, hcarry_pos, hcarry_hi, hfuel => by
    dsimp only [lsFlushCarry]
    have hne0 : (carry == 0) = false := beq_false_of_ne (by omega)
    simp only [hne0, Bool.false_eq_true, ↓reduceIte, hpos768]
    have hrem_lt : carry % 10 < 10 := Nat.mod_lt carry (by decide)
    have hout' : ∀ x ∈ (carry % 10) :: out, x < 10 := by
      intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
      · exact hrem_lt
      · exact hout x hx'
    have hdm : carry / 10 * 10 + carry % 10 = carry := by
      have := Nat.div_add_mod carry 10; rw [Nat.mul_comm] at this; exact this
    by_cases hq0 : carry / 10 = 0
    · have hcarry_lt10 : carry < 10 := by omega
      have hpos0 : 10 ^ pos ≤ carry → pos = 0 := by
        intro hge
        cases pos with
        | zero => rfl
        | succ p' =>
          have h10 : 10 ≤ 10 ^ (p' + 1) := by
            rw [Nat.pow_succ']; exact Nat.le_mul_of_pos_right 10 (Nat.pow_pos (by decide))
          omega
      have hflush0 : lsFlushCarry fuel (pos - 1) 0 ((carry % 10) :: out) trunc = ((carry % 10) :: out, trunc) := by
        cases fuel with | zero => rfl | succ _ => simp [lsFlushCarry]
      rw [hq0, hflush0]
      refine ⟨rfl, hout', by simp [List.length_cons], ?_, ?_⟩
      · intro hge
        have hp0 := hpos0 hge; subst hp0
        refine ⟨by simp [List.length_cons], ?_⟩
        rw [Nat.mod_eq_of_lt hcarry_lt10]; simpa using (by omega : carry ≠ 0)
      · rw [decDigitsVal_cons, Nat.mod_eq_of_lt hcarry_lt10]
    · have hpos_ge1 : 1 ≤ pos := by
        cases pos with
        | zero => simp at hcarry_hi; omega
        | succ _ => omega
      have hq_hi : carry / 10 < 10 ^ ((pos - 1) + 1) := by
        rw [show (pos - 1) + 1 = pos by omega]
        apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr
        rw [← Nat.pow_succ]; exact hcarry_hi
      have ih := lsFlushCarry_props fuel (pos - 1) (carry / 10) ((carry % 10) :: out) trunc
        hout' (by omega) (by omega) hq_hi (by omega)
      dsimp only at ih ⊢
      refine ⟨ih.1, ih.2.1, by simp only [List.length_cons] at ih ⊢; omega, ?_, ?_⟩
      · intro hge
        have hq_ge : 10 ^ (pos - 1) ≤ carry / 10 := by
          apply (Nat.le_div_iff_mul_le (by decide : 0 < 10)).mpr
          rw [← Nat.pow_succ, show (pos - 1).succ = pos by omega]; exact hge
        have hh := ih.2.2.2.1 hq_ge
        simp only [List.length_cons] at hh
        exact ⟨by omega, hh.2⟩
      · rw [ih.2.2.2.2, decDigitsVal_cons, List.length_cons, Nat.pow_succ', ← Nat.mul_assoc,
            Nat.mul_comm (carry / 10) 10, ← Nat.add_assoc]
        have : (10 * (carry / 10)) * 10 ^ out.length + carry % 10 * 10 ^ out.length =
            carry * 10 ^ out.length := by
          rw [← Nat.add_mul, Nat.mul_comm 10, hdm]
        rw [this]

private theorem lsMulFlush_props {d0 : Nat} {rest0 : List Nat} {shift : Nat} {trunc : Bool}
    (hlt : ∀ d ∈ d0 :: rest0, d < 10) (hlen : (d0 :: rest0).length ≤ 768)
    (hhead : d0 ≠ 0) (hs1 : 1 ≤ shift) (hs60 : shift ≤ 60) :
    let L := (d0 :: rest0).length
    let delta := lsDelta (d0 :: rest0) shift
    let res1 := lsMulPass (d0 :: rest0).reverse shift delta (L - 1) 0 [] trunc
    let p := if res1.1 == 0 then (res1.2.1, res1.2.2)
             else lsFlushCarry (delta + 25) (delta - 1) res1.1 res1.2.1 res1.2.2
    delta ≤ shift ∧ delta ≤ 19 ∧
    10 ^ (L + delta - 1) ≤ decDigitsVal (d0 :: rest0) * 2 ^ shift ∧
    decDigitsVal (d0 :: rest0) * 2 ^ shift < 10 ^ (L + delta) ∧
    ∃ dc1 dr1,
      p.1.length = min (L + delta) 768 ∧
      p.1.length + dc1 = L + delta ∧
      dr1 < 10 ^ dc1 ∧
      (∀ x ∈ p.1, x < 10) ∧
      (p.1 ≠ [] ∧ p.1.getD 0 0 ≠ 0) ∧
      decDigitsVal p.1 * 10 ^ dc1 + dr1 = decDigitsVal (d0 :: rest0) * 2 ^ shift ∧
      (p.2 = false → trunc = false ∧ dr1 = 0) ∧
      (p.2 = true → trunc = true ∨ 0 < dr1) := by
  dsimp only
  let L := (d0 :: rest0).length
  let delta := lsDelta (d0 :: rest0) shift
  have hd_spec : delta ≤ shift ∧ delta ≤ 19 ∧
      10 ^ (L + delta - 1) ≤ decDigitsVal (d0 :: rest0) * 2 ^ shift ∧
      decDigitsVal (d0 :: rest0) * 2 ^ shift < 10 ^ (L + delta) :=
    lsDelta_spec (List.cons_ne_nil d0 rest0) hlt (by simpa using hhead) hs1 hs60
  have hmul := lsMulPass_props (d0 :: rest0).reverse shift delta 0 0 0 [] trunc
    (by omega) (fun d hd => hlt d (List.mem_reverse.mp hd)) (by simp) (by decide) (fun _ => rfl)
    (fun _ => rfl) (fun h => by rw [List.length_reverse] at h ⊢; exact ⟨by simp only [List.length_nil]; omega, fun _ => ⟨rfl, rfl⟩⟩)
  rw [List.length_reverse, List.reverse_reverse] at hmul
  dsimp only at hmul
  generalize hres1 : lsMulPass (d0 :: rest0).reverse shift delta (L - 1) 0 [] trunc = res1 at hmul ⊢
  rcases res1 with ⟨carry, out1, trunc1⟩
  dsimp only at hmul ⊢
  rcases hmul with ⟨dc1, dr1, hout1_lt, hlen1, hmin1, hdr1_lt, htrunc1, _, hstrict1, hval1⟩
  have hnil_val : decDigitsVal [] = 0 := rfl
  simp only [List.length_nil, Nat.zero_add, Nat.add_zero, hnil_val, Nat.pow_zero, Nat.mul_one] at hlen1 hmin1 hval1
  change out1.length + dc1 = L at hlen1
  change out1.length + delta = min (L + delta) 768 at hmin1
  have hrem_lt : decDigitsVal out1 * 10 ^ dc1 + dr1 < 10 ^ L := by
    have ho := decDigitsVal_lt_pow10 hout1_lt
    have h1 : (decDigitsVal out1 + 1) * 10 ^ dc1 ≤ 10 ^ out1.length * 10 ^ dc1 :=
      Nat.mul_le_mul_right _ ho
    rw [← Nat.pow_add, hlen1, Nat.add_mul, Nat.one_mul] at h1
    omega
  refine ⟨hd_spec.1, hd_spec.2.1, hd_spec.2.2.1, hd_spec.2.2.2, dc1, dr1, ?_⟩
  by_cases hc0 : carry = 0
  · subst hc0
    simp only [beq_self_eq_true, ↓reduceIte]
    have hdelta0 : delta = 0 := by
      rw [Nat.zero_mul, Nat.zero_add] at hval1
      by_cases hd0 : delta = 0
      · exact hd0
      · exfalso
        have hge1 : 10 ^ L ≤ 10 ^ (L + delta - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
    have hdc0 : dc1 = 0 := by omega
    have hdr0 : dr1 = 0 := by rw [hdc0, Nat.pow_zero] at hdr1_lt; omega
    have hout1_len : out1.length = L := by omega
    have hout1_val : decDigitsVal out1 = decDigitsVal (d0 :: rest0) * 2 ^ shift := by
      rw [hdc0, hdr0, Nat.zero_mul, Nat.zero_add, Nat.pow_zero, Nat.mul_one, Nat.add_zero] at hval1
      exact hval1
    have hout1_ne : out1 ≠ [] := by
      intro hnil; rw [hnil] at hout1_len; simp [L] at hout1_len
    have hout1_hd : out1.getD 0 0 ≠ 0 := by
      cases ho : out1 with
      | nil => exact absurd ho hout1_ne
      | cons y ys =>
        intro hy0
        change y = 0 at hy0; subst hy0
        rw [ho, decDigitsVal_cons, Nat.zero_mul, Nat.zero_add] at hout1_val
        have hlt_ys := decDigitsVal_lt_pow10 (fun x hx => hout1_lt x (by rw [ho]; exact List.mem_cons_of_mem _ hx))
        have hlen_ys : ys.length = L - 1 := by rw [ho] at hout1_len; simp at hout1_len; omega
        rw [hlen_ys] at hlt_ys
        rw [hdelta0, Nat.add_zero] at hd_spec
        omega
    refine ⟨by omega, by omega, hdr1_lt, hout1_lt, ⟨hout1_ne, hout1_hd⟩, ?_, htrunc1, hstrict1⟩
    rw [Nat.zero_mul, Nat.zero_add] at hval1; exact hval1
  · have hbf : (carry == 0) = false := beq_false_of_ne hc0
    simp only [hbf, Bool.false_eq_true, ↓reduceIte]
    have hdelta_pos : 1 ≤ delta := by
      by_cases hd0 : delta = 0
      · exfalso
        rw [hd0, Nat.add_zero] at hd_spec
        have h1 : 1 * 10 ^ L ≤ carry * 10 ^ L := Nat.mul_le_mul_right _ (by omega)
        rw [hlen1] at hval1; omega
      · omega
    have hcarry_ge : 10 ^ (delta - 1) ≤ carry := by
      apply Nat.le_of_not_lt; intro hlt_c
      have h1 : (carry + 1) * 10 ^ L ≤ 10 ^ (delta - 1) * 10 ^ L := Nat.mul_le_mul_right _ hlt_c
      rw [← Nat.pow_add, show delta - 1 + L = L + delta - 1 by omega, Nat.add_mul, Nat.one_mul] at h1
      rw [hlen1] at hval1; omega
    have hcarry_lt : carry < 10 ^ ((delta - 1) + 1) := by
      rw [show delta - 1 + 1 = delta by omega]
      apply Nat.lt_of_not_ge; intro hge_c
      have h1 : 10 ^ delta * 10 ^ L ≤ carry * 10 ^ L := Nat.mul_le_mul_right _ hge_c
      rw [← Nat.pow_add, Nat.add_comm delta L] at h1
      rw [hlen1] at hval1; omega
    have hfl := lsFlushCarry_props (delta + 25) (delta - 1) carry out1 trunc1
      hout1_lt (by omega) (by omega) hcarry_lt (by omega)
    dsimp only at hfl
    have hh := hfl.2.2.2.1 hcarry_ge
    have hfl_len : (lsFlushCarry (lsDelta (d0 :: rest0) shift + 25) (lsDelta (d0 :: rest0) shift - 1) carry out1 trunc1).1.length =
        out1.length + (delta - 1) + 1 := hh.1
    refine ⟨by omega, by omega, hdr1_lt, hfl.2.1, ⟨fun hnil => by rw [hnil] at hh; simp at hh, hh.2⟩, ?_, ?_, ?_⟩
    · rw [hfl.2.2.2.2, Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add, Nat.add_assoc, hval1]
    · intro hf; rw [hfl.1] at hf; exact htrunc1 hf
    · intro ht; rw [hfl.1] at ht; exact hstrict1 ht

/-- Unconditional `WF` preservation for `pureDecimalLeftShift` (`1 ≤ shift ≤ 60`). -/
theorem pureDecimalLeftShift_wf {ds : PureDecSeq} {shift : Nat}
    (hwf : ds.WF) (hs1 : 1 ≤ shift) (hs60 : shift ≤ 60) :
    (pureDecimalLeftShift ds shift).WF := by
  unfold pureDecimalLeftShift
  have hs_mod : shift % 64 = shift := Nat.mod_eq_of_lt (by omega)
  simp only [hs_mod]
  cases hdigs : ds.digits with
  | nil => simp only [List.isEmpty_nil, ↓reduceIte]; exact hwf
  | cons d0 rest0 =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    have hlt : ∀ d ∈ d0 :: rest0, d < 10 := by rw [← hdigs]; exact hwf.lt10
    have hlen : (d0 :: rest0).length ≤ 768 := by rw [← hdigs]; exact hwf.len_le
    have hhead : d0 ≠ 0 := by
      have := hwf.head_nz (by rw [hdigs]; exact List.cons_ne_nil _ _)
      rw [hdigs] at this; exact this
    have hmf := lsMulFlush_props (trunc := ds.truncated) hlt hlen hhead hs1 hs60
    dsimp only at hmf
    rcases hmf with ⟨_, _, _, _, _, _, hout2_len, _, _, hout2_lt, hout2_hd, _, _, _⟩
    generalize hres2 :
      (let delta := lsDelta (d0 :: rest0) shift
       let res1 := lsMulPass (d0 :: rest0).reverse shift delta ((d0 :: rest0).length - 1) 0 [] ds.truncated
       if res1.1 == 0 then (res1.2.1, res1.2.2)
       else lsFlushCarry (delta + 25) (delta - 1) res1.1 res1.2.1 res1.2.2) = res2 at hout2_len hout2_lt hout2_hd ⊢
    rcases res2 with ⟨out2, trunc2⟩
    dsimp only at hout2_len hout2_lt hout2_hd ⊢
    refine ⟨Nat.le_trans (trimTrailingZeros_length_le _) (by omega),
            trimTrailingZeros_lt10 hout2_lt, ?_, fun _ => trimTrailingZeros_last_nz _⟩
    cases ho2 : out2 with
    | nil => exact absurd ho2 hout2_hd.1
    | cons y ys =>
      rw [ho2] at hout2_hd
      have hy_nz : y ≠ 0 := hout2_hd.2
      have ht := trimTrailingZeros_head (ds := ys) hy_nz
      intro _; rw [ht.2]; exact hy_nz

private theorem pureDecimalLeftShift_approx_tail {ds ds' : PureDecSeq} {shift delta dc1 dr1 : Nat}
    {out2 : List Nat}
    (hwf : ds.WF) (hne : ds.digits ≠ [])
    (hwf' : ds'.WF) (hds'_ne : ds'.digits ≠ [])
    (hdp_lo : -2047 ≤ ds.dp.toInt) (hdp_hi : ds.dp.toInt ≤ 749)
    (hdelta_sh : delta ≤ shift) (hdelta_19 : delta ≤ 19)
    (hdp'_eq : ds'.dp.toInt = ds.dp.toInt + (delta : Int))
    (hdigs'_eq : ds'.digits = trimTrailingZeros out2)
    (hout2_len : out2.length = min (ds.digits.length + delta) 768)
    (hout2_dc : out2.length + dc1 = ds.digits.length + delta)
    (hdr1_lt : dr1 < 10 ^ dc1)
    (hout2_val : decDigitsVal out2 * 10 ^ dc1 + dr1 = decDigitsVal ds.digits * 2 ^ shift)
    (hd_lt : decDigitsVal ds.digits * 2 ^ shift < 10 ^ (ds.digits.length + delta))
    (htrunc_f : ds'.truncated = false → ds.truncated = false ∧ dr1 = 0)
    (htrunc_t : ds'.truncated = true → ds.truncated = true ∨ 0 < dr1) :
    DecSeqApprox ds' (ds.rat.1 * 2 ^ shift) ds.rat.2 ∧
    (ds'.truncated = false → ds.truncated = false) ∧
    (ds'.truncated = true → ds.truncated = true ∨ ds'.rat.1 * ds.rat.2 < ds.rat.1 * 2 ^ shift * ds'.rat.2) ∧
    ds.dp.toInt ≤ ds'.dp.toInt ∧ ds'.dp.toInt ≤ ds.dp.toInt + (shift : Int) ∧
    ds'.dp.toInt ≤ ds.dp.toInt + 19 := by
  let N' : Nat := decDigitsVal ds'.digits * 10 ^ (768 - ds'.digits.length)
  have hN'_eq : N' = decDigitsVal out2 * 10 ^ (768 - out2.length) := by
    dsimp only [N']
    rw [hdigs'_eq]
    have htv := trimTrailingZeros_val out2
    have hle_tr := trimTrailingZeros_length_le out2
    rw [htv, Nat.mul_assoc, ← Nat.pow_add,
      show 768 - (trimTrailingZeros out2).length =
        (out2.length - (trimTrailingZeros out2).length) + (768 - out2.length) by omega]
  have hdc_case : dc1 = 0 ∨ out2.length = 768 := by omega
  have hN'_eq_all :
      N' * 10 ^ dc1 + dr1 = decDigitsVal ds.digits * 2 ^ shift * 10 ^ (768 - out2.length) := by
    rcases hdc_case with hdc0 | ho768
    · have hdr0 : dr1 = 0 := by rw [hdc0, Nat.pow_zero] at hdr1_lt; omega
      rw [hN'_eq, hdc0, hdr0, Nat.pow_zero, Nat.mul_one, Nat.add_zero]
      rw [hdc0, hdr0, Nat.pow_zero, Nat.mul_one, Nat.add_zero] at hout2_val
      rw [hout2_val]
    · rw [hN'_eq, ho768, Nat.sub_self, Nat.pow_zero, Nat.mul_one, Nat.mul_one]
      exact hout2_val
  let m' : Nat := (768 - ds'.dp.toInt).toNat
  have hm'_eq : (m' : Int) = 768 - ds'.dp.toInt := by dsimp only [m']; omega
  have hN'_rat : ds'.rat.1 * 10 ^ m' = N' * ds'.rat.2 :=
    pureDecSeq_rat_mul_pow10 hwf' (by omega)
  have hds_rat : ds.rat.1 * 2 ^ shift * 10 ^ (m' + dc1) =
      decDigitsVal ds.digits * 2 ^ shift * 10 ^ (768 - out2.length) * ds.rat.2 := by
    have hlen_le := hwf.len_le
    have hbase := pureDecSeq_rat_mul_pow10 hwf (by omega)
    have hstep1 : (768 - ds.dp.toInt).toNat = m' + delta := by omega
    have hstep2 : (768 - ds.digits.length) + dc1 = (768 - out2.length) + delta := by omega
    have hcancel : ds.rat.1 * 10 ^ (m' + dc1) * 10 ^ delta =
        decDigitsVal ds.digits * 10 ^ (768 - out2.length) * ds.rat.2 * 10 ^ delta := by
      calc ds.rat.1 * 10 ^ (m' + dc1) * 10 ^ delta
          = ds.rat.1 * 10 ^ (768 - ds.dp.toInt).toNat * 10 ^ dc1 := by
              rw [Nat.mul_assoc, ← Nat.pow_add, show m' + dc1 + delta = (768 - ds.dp.toInt).toNat + dc1 by omega,
                Nat.pow_add, ← Nat.mul_assoc]
        _ = decDigitsVal ds.digits * 10 ^ (768 - ds.digits.length) * ds.rat.2 * 10 ^ dc1 := by rw [hbase]
        _ = decDigitsVal ds.digits * 10 ^ (768 - out2.length) * ds.rat.2 * 10 ^ delta := by
              rw [Nat.mul_right_comm _ ds.rat.2, Nat.mul_assoc (decDigitsVal ds.digits), ← Nat.pow_add, hstep2,
                Nat.pow_add, ← Nat.mul_assoc (decDigitsVal ds.digits), Nat.mul_right_comm _ (10 ^ delta)]
    have hrat_eq : ds.rat.1 * 10 ^ (m' + dc1) =
        decDigitsVal ds.digits * 10 ^ (768 - out2.length) * ds.rat.2 :=
      Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide)) hcancel
    calc ds.rat.1 * 2 ^ shift * 10 ^ (m' + dc1)
        = ds.rat.1 * 10 ^ (m' + dc1) * 2 ^ shift := by rw [Nat.mul_right_comm]
      _ = decDigitsVal ds.digits * 10 ^ (768 - out2.length) * ds.rat.2 * 2 ^ shift := by rw [hrat_eq]
      _ = decDigitsVal ds.digits * 2 ^ shift * 10 ^ (768 - out2.length) * ds.rat.2 := by ac_rfl
  have hpos10 : 0 < 10 ^ (m' + dc1) := Nat.pow_pos (by decide)
  have hval_le : ds'.rat.1 * ds.rat.2 ≤ ds.rat.1 * 2 ^ shift * ds'.rat.2 := by
    have h1 : ds'.rat.1 * ds.rat.2 * 10 ^ (m' + dc1) ≤ ds.rat.1 * 2 ^ shift * ds'.rat.2 * 10 ^ (m' + dc1) := by
      calc ds'.rat.1 * ds.rat.2 * 10 ^ (m' + dc1)
          = ds'.rat.1 * 10 ^ m' * 10 ^ dc1 * ds.rat.2 := by rw [Nat.pow_add]; ac_rfl
        _ = N' * 10 ^ dc1 * ds'.rat.2 * ds.rat.2 := by rw [hN'_rat]; ac_rfl
        _ ≤ (N' * 10 ^ dc1 + dr1) * ds'.rat.2 * ds.rat.2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
        _ = decDigitsVal ds.digits * 2 ^ shift * 10 ^ (768 - out2.length) * ds.rat.2 * ds'.rat.2 := by
            rw [hN'_eq_all, Nat.mul_right_comm _ ds'.rat.2]
        _ = ds.rat.1 * 2 ^ shift * ds'.rat.2 * 10 ^ (m' + dc1) := by
            rw [← hds_rat, Nat.mul_right_comm _ (10 ^ (m' + dc1))]
    exact Nat.le_of_mul_le_mul_right h1 hpos10
  have hlt_ten :
      if ds'.dp.toInt ≥ 0 then ds.rat.1 * 2 ^ shift < ds.rat.2 * 10 ^ ds'.dp.toInt.toNat
      else ds.rat.1 * 2 ^ shift * 10 ^ (-ds'.dp.toInt).toNat < ds.rat.2 := by
    have hval_lt : decDigitsVal ds.digits * 2 ^ shift * 10 ^ (768 - out2.length) < 10 ^ (768 + dc1) := by
      have h1 : decDigitsVal ds.digits * 2 ^ shift * 10 ^ (768 - out2.length) <
          10 ^ (ds.digits.length + delta) * 10 ^ (768 - out2.length) :=
        Nat.mul_lt_mul_of_pos_right hd_lt (Nat.pow_pos (by decide))
      rw [← Nat.pow_add, show ds.digits.length + delta + (768 - out2.length) = 768 + dc1 by omega] at h1
      exact h1
    have hbig : ds.rat.1 * 2 ^ shift * 10 ^ (m' + dc1) < 10 ^ (768 + dc1) * ds.rat.2 := by
      rw [hds_rat]; exact Nat.mul_lt_mul_of_pos_right hval_lt (decSeq_rat_pos hwf hne).2
    by_cases h0 : ds'.dp.toInt ≥ 0
    · simp only [h0, ↓reduceIte]
      have h1 : ds.rat.1 * 2 ^ shift * 10 ^ (m' + dc1) <
          ds.rat.2 * 10 ^ ds'.dp.toInt.toNat * 10 ^ (m' + dc1) := by
        have hrhs : ds.rat.2 * 10 ^ ds'.dp.toInt.toNat * 10 ^ (m' + dc1) = 10 ^ (768 + dc1) * ds.rat.2 := by
          rw [Nat.mul_assoc, ← Nat.pow_add, show ds'.dp.toInt.toNat + (m' + dc1) = 768 + dc1 by omega, Nat.mul_comm]
        rw [hrhs]; exact hbig
      exact Nat.lt_of_mul_lt_mul_right h1
    · simp only [h0, ↓reduceIte]
      have h1 : ds.rat.1 * 2 ^ shift * 10 ^ (-ds'.dp.toInt).toNat * 10 ^ (768 + dc1) <
          ds.rat.2 * 10 ^ (768 + dc1) := by
        have hlhs : ds.rat.1 * 2 ^ shift * 10 ^ (-ds'.dp.toInt).toNat * 10 ^ (768 + dc1) =
            ds.rat.1 * 2 ^ shift * 10 ^ (m' + dc1) := by
          rw [Nat.mul_assoc, ← Nat.pow_add,
            show (-ds'.dp.toInt).toNat + (768 + dc1) = m' + dc1 by omega]
        rw [hlhs, Nat.mul_comm ds.rat.2]; exact hbig
      exact Nat.lt_of_mul_lt_mul_right h1
  have herr : ds.rat.1 * 2 ^ shift * (ds'.rat.2 * 10 ^ m') <
      (ds'.rat.1 * 10 ^ m' + ds'.rat.2) * ds.rat.2 := by
    have h1 : ds.rat.1 * 2 ^ shift * (ds'.rat.2 * 10 ^ m') * 10 ^ dc1 <
        (ds'.rat.1 * 10 ^ m' + ds'.rat.2) * ds.rat.2 * 10 ^ dc1 := by
      have hlhs : ds.rat.1 * 2 ^ shift * (ds'.rat.2 * 10 ^ m') * 10 ^ dc1 =
          (N' * 10 ^ dc1 + dr1) * ds.rat.2 * ds'.rat.2 := by
        calc ds.rat.1 * 2 ^ shift * (ds'.rat.2 * 10 ^ m') * 10 ^ dc1
            = ds.rat.1 * 2 ^ shift * (10 ^ m' * 10 ^ dc1) * ds'.rat.2 := by ac_rfl
          _ = ds.rat.1 * 2 ^ shift * 10 ^ (m' + dc1) * ds'.rat.2 := by rw [← Nat.pow_add]
          _ = (N' * 10 ^ dc1 + dr1) * ds.rat.2 * ds'.rat.2 := by rw [hds_rat, ← hN'_eq_all]
      have hrhs : (ds'.rat.1 * 10 ^ m' + ds'.rat.2) * ds.rat.2 * 10 ^ dc1 =
          (N' * 10 ^ dc1 + 10 ^ dc1) * ds.rat.2 * ds'.rat.2 := by
        rw [hN'_rat, show N' * ds'.rat.2 + ds'.rat.2 = (N' + 1) * ds'.rat.2 by rw [Nat.add_mul, Nat.one_mul]]
        have : (N' + 1) * ds'.rat.2 * ds.rat.2 * 10 ^ dc1 = (N' + 1) * 10 ^ dc1 * ds.rat.2 * ds'.rat.2 := by ac_rfl
        rw [this, Nat.add_mul, Nat.one_mul]
      rw [hlhs, hrhs]
      exact Nat.mul_lt_mul_of_pos_right
        (Nat.mul_lt_mul_of_pos_right (by omega) (decSeq_rat_pos hwf hne).2)
        (decSeq_rat_pos hwf' hds'_ne).2
    exact Nat.lt_of_mul_lt_mul_right h1
  have hexact : ds'.truncated = false → ds'.rat.1 * ds.rat.2 = ds.rat.1 * 2 ^ shift * ds'.rat.2 := by
    intro ht
    have hdr0 : dr1 = 0 := (htrunc_f ht).2
    have h1 : ds'.rat.1 * ds.rat.2 * 10 ^ (m' + dc1) = ds.rat.1 * 2 ^ shift * ds'.rat.2 * 10 ^ (m' + dc1) := by
      calc ds'.rat.1 * ds.rat.2 * 10 ^ (m' + dc1)
          = ds'.rat.1 * 10 ^ m' * 10 ^ dc1 * ds.rat.2 := by rw [Nat.pow_add]; ac_rfl
        _ = (N' * 10 ^ dc1 + dr1) * ds.rat.2 * ds'.rat.2 := by rw [hN'_rat, hdr0, Nat.add_zero]; ac_rfl
        _ = ds.rat.1 * 2 ^ shift * ds'.rat.2 * 10 ^ (m' + dc1) := by
            rw [hN'_eq_all, ← hds_rat, Nat.mul_right_comm _ (10 ^ (m' + dc1))]
    exact Nat.eq_of_mul_eq_mul_right hpos10 h1
  have hstrict : ds'.truncated = true →
      ds.truncated = true ∨ ds'.rat.1 * ds.rat.2 < ds.rat.1 * 2 ^ shift * ds'.rat.2 := by
    intro ht
    rcases htrunc_t ht with ht0 | hdr_pos
    · exact Or.inl ht0
    · right
      have h1 : ds'.rat.1 * ds.rat.2 * 10 ^ (m' + dc1) < ds.rat.1 * 2 ^ shift * ds'.rat.2 * 10 ^ (m' + dc1) := by
        calc ds'.rat.1 * ds.rat.2 * 10 ^ (m' + dc1)
            = ds'.rat.1 * 10 ^ m' * 10 ^ dc1 * ds.rat.2 := by rw [Nat.pow_add]; ac_rfl
          _ = N' * 10 ^ dc1 * ds'.rat.2 * ds.rat.2 := by rw [hN'_rat]; ac_rfl
          _ < (N' * 10 ^ dc1 + dr1) * ds'.rat.2 * ds.rat.2 :=
              Nat.mul_lt_mul_of_pos_right
                (Nat.mul_lt_mul_of_pos_right (by omega) (decSeq_rat_pos hwf' hds'_ne).2)
                (decSeq_rat_pos hwf hne).2
          _ = decDigitsVal ds.digits * 2 ^ shift * 10 ^ (768 - out2.length) * ds.rat.2 * ds'.rat.2 := by
              rw [hN'_eq_all, Nat.mul_right_comm _ ds'.rat.2]
          _ = ds.rat.1 * 2 ^ shift * ds'.rat.2 * 10 ^ (m' + dc1) := by
              rw [← hds_rat, Nat.mul_right_comm _ (10 ^ (m' + dc1))]
      exact Nat.lt_of_mul_lt_mul_right h1
  exact ⟨{ wf := hwf', nonempty := hds'_ne, dp_range := by omega, val_le := hval_le,
           lt_ten_dp := hlt_ten, exact_of_not_trunc := hexact, err_lt_ulp := herr },
         fun ht => (htrunc_f ht).1, hstrict, by omega, by omega, by omega⟩

/-- One-step 768-digit exactness of `pureDecimalLeftShift`: on any well-formed non-empty `ds`
    with `1 ≤ shift ≤ 60` and `-2047 ≤ ds.dp.toInt ≤ 749`, `pureDecimalLeftShift ds shift` is a
    `DecSeqApprox` of `(ds.rat.1 * 2^shift) / ds.rat.2`, with `dp' = dp + delta` (`0 ≤ delta ≤ min shift 19`). -/
theorem pureDecimalLeftShift_approx_self {ds : PureDecSeq} {shift : Nat}
    (hwf : ds.WF) (hne : ds.digits ≠ []) (hs1 : 1 ≤ shift) (hs60 : shift ≤ 60)
    (hdp_lo : -2047 ≤ ds.dp.toInt) (hdp_hi : ds.dp.toInt ≤ 749) :
    let ds' := pureDecimalLeftShift ds shift
    DecSeqApprox ds' (ds.rat.1 * 2 ^ shift) ds.rat.2 ∧
    (ds'.truncated = false → ds.truncated = false) ∧
    (ds'.truncated = true → ds.truncated = true ∨ ds'.rat.1 * ds.rat.2 < ds.rat.1 * 2 ^ shift * ds'.rat.2) ∧
    ds.dp.toInt ≤ ds'.dp.toInt ∧ ds'.dp.toInt ≤ ds.dp.toInt + (shift : Int) ∧
    ds'.dp.toInt ≤ ds.dp.toInt + 19 := by
  dsimp only
  unfold pureDecimalLeftShift
  have hs_mod : shift % 64 = shift := Nat.mod_eq_of_lt (by omega)
  simp only [hs_mod]
  cases hdigs : ds.digits with
  | nil => exact absurd hdigs hne
  | cons d0 rest0 =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    have hlt : ∀ d ∈ d0 :: rest0, d < 10 := by rw [← hdigs]; exact hwf.lt10
    have hlen : (d0 :: rest0).length ≤ 768 := by rw [← hdigs]; exact hwf.len_le
    have hhead : d0 ≠ 0 := by
      have := hwf.head_nz hne; rw [hdigs] at this; exact this
    let delta := lsDelta (d0 :: rest0) shift
    have hmf := lsMulFlush_props (trunc := ds.truncated) hlt hlen hhead hs1 hs60
    dsimp only at hmf
    rcases hmf with ⟨hdelta_sh, hdelta_19, _, hd_lt, dc1, dr1, hout2_len, hout2_dc, hdr1_lt, hout2_lt, hout2_hd, hout2_val, htrunc_f, htrunc_t⟩
    generalize hres2 :
      (let res1 := lsMulPass (d0 :: rest0).reverse shift delta ((d0 :: rest0).length - 1) 0 [] ds.truncated
       if res1.1 == 0 then (res1.2.1, res1.2.2)
       else lsFlushCarry (delta + 25) (delta - 1) res1.1 res1.2.1 res1.2.2) = res2 at hout2_len hout2_dc hout2_lt hout2_hd hout2_val htrunc_f htrunc_t ⊢
    rcases res2 with ⟨out2, trunc2⟩
    dsimp only at hout2_len hout2_dc hout2_lt hout2_hd hout2_val htrunc_f htrunc_t ⊢
    let ds' : PureDecSeq :=
      { digits := trimTrailingZeros out2
        dp := ds.dp + BitVec.ofNat 32 delta
        truncated := trunc2 }
    have hdp'_toInt : ds'.dp.toInt = ds.dp.toInt + (delta : Int) := by
      dsimp only [ds']
      have h1 : (BitVec.ofNat 32 delta).toInt = (delta : Int) := bv32_toInt_ofNat (by omega)
      rw [bv32_toInt_add (by omega) (by omega), h1]
    have hds'_ne : ds'.digits ≠ [] := by
      dsimp only [ds']
      cases ho2 : out2 with
      | nil => exact absurd ho2 hout2_hd.1
      | cons y ys =>
        rw [ho2] at hout2_hd
        exact (trimTrailingZeros_head (ds := ys) hout2_hd.2).1
    have hwf' : ds'.WF := by
      refine ⟨Nat.le_trans (trimTrailingZeros_length_le _) (by omega),
              trimTrailingZeros_lt10 hout2_lt, ?_, fun _ => trimTrailingZeros_last_nz _⟩
      dsimp only [ds']
      cases ho2 : out2 with
      | nil => exact absurd ho2 hout2_hd.1
      | cons y ys =>
        rw [ho2] at hout2_hd
        have hy_nz : y ≠ 0 := hout2_hd.2
        have ht := trimTrailingZeros_head (ds := ys) hy_nz
        intro _; rw [ht.2]; exact hy_nz
    exact pureDecimalLeftShift_approx_tail hwf hne hwf' hds'_ne hdp_lo hdp_hi
      hdelta_sh hdelta_19 hdp'_toInt rfl (by simp only [hdigs]; exact hout2_len)
      (by simp only [hdigs]; exact hout2_dc) hdr1_lt (by simp only [hdigs]; exact hout2_val)
      (by simp only [hdigs]; exact hd_lt) htrunc_f htrunc_t

/-- `DecSeqFaithful` preservation across `pureDecimalLeftShift`!
    Notice: since `dp' ≤ dp + shift` and `k' = k + shift`, `dp' - k' ≤ dp - k` AUTOMATICALLY! -/
theorem pureDecimalLeftShift_faithful {ds : PureDecSeq} {num den shift : Nat} {k : Int}
    (hF : DecSeqFaithful ds num den k)
    (hs1 : 1 ≤ shift) (hs60 : shift ≤ 60)
    (hdp_hi : ds.dp.toInt ≤ 749)
    (hdk' : (pureDecimalLeftShift ds shift).dp.toInt - (k + (shift : Int)) ≤ 768) :
    let ds' := pureDecimalLeftShift ds shift
    DecSeqFaithful ds' (num * 2 ^ shift) den (k + (shift : Int)) ∧
    ds.dp.toInt ≤ ds'.dp.toInt ∧ ds'.dp.toInt ≤ ds.dp.toInt + (shift : Int) ∧
    ds'.dp.toInt ≤ ds.dp.toInt + 19 := by
  have hself := pureDecimalLeftShift_approx_self hF.wf hF.nonempty hs1 hs60 hF.dp_range.1 hdp_hi
  dsimp only at hself ⊢
  generalize hds'_eq : pureDecimalLeftShift ds shift = ds' at hself hdk' ⊢
  have hpos2 : 0 < 2 ^ shift := Nat.pow_pos (by decide)
  have hrpos := decSeq_rat_pos hF.wf hF.nonempty
  have hrpos' := decSeq_rat_pos hself.1.wf hself.1.nonempty
  have hval_le : ds'.rat.1 * den ≤ num * 2 ^ shift * ds'.rat.2 := by
    have h1 : ds'.rat.1 * den * ds.rat.2 ≤ num * 2 ^ shift * ds'.rat.2 * ds.rat.2 := by
      calc ds'.rat.1 * den * ds.rat.2
          = ds'.rat.1 * ds.rat.2 * den := by ac_rfl
        _ ≤ ds.rat.1 * 2 ^ shift * ds'.rat.2 * den := Nat.mul_le_mul_right _ hself.1.val_le
        _ = ds.rat.1 * den * 2 ^ shift * ds'.rat.2 := by ac_rfl
        _ ≤ num * ds.rat.2 * 2 ^ shift * ds'.rat.2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hF.val_le)
        _ = num * 2 ^ shift * ds'.rat.2 * ds.rat.2 := by ac_rfl
    exact Nat.le_of_mul_le_mul_right h1 hrpos.2
  have hexact : ds'.truncated = false → ds'.rat.1 * den = num * 2 ^ shift * ds'.rat.2 := by
    intro ht
    have ht0 := hself.2.1 ht
    have h1 : ds'.rat.1 * den * ds.rat.2 = num * 2 ^ shift * ds'.rat.2 * ds.rat.2 := by
      calc ds'.rat.1 * den * ds.rat.2
          = ds'.rat.1 * ds.rat.2 * den := by ac_rfl
        _ = ds.rat.1 * 2 ^ shift * ds'.rat.2 * den := by rw [hself.1.exact_of_not_trunc ht]
        _ = ds.rat.1 * den * 2 ^ shift * ds'.rat.2 := by ac_rfl
        _ = num * ds.rat.2 * 2 ^ shift * ds'.rat.2 := by rw [hF.exact_of_not_trunc ht0]
        _ = num * 2 ^ shift * ds'.rat.2 * ds.rat.2 := by ac_rfl
    exact Nat.eq_of_mul_eq_mul_right hrpos.2 h1
  have hstrict : ds'.truncated = true → ds'.rat.1 * den < num * 2 ^ shift * ds'.rat.2 := by
    intro ht
    have h1 : ds'.rat.1 * den * ds.rat.2 < num * 2 ^ shift * ds'.rat.2 * ds.rat.2 := by
      rcases hself.2.2.1 ht with ht0 | hlt_self
      · calc ds'.rat.1 * den * ds.rat.2
            = ds'.rat.1 * ds.rat.2 * den := by ac_rfl
          _ ≤ ds.rat.1 * 2 ^ shift * ds'.rat.2 * den := Nat.mul_le_mul_right _ hself.1.val_le
          _ = ds.rat.1 * den * 2 ^ shift * ds'.rat.2 := by ac_rfl
          _ < num * ds.rat.2 * 2 ^ shift * ds'.rat.2 :=
              Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right (hF.strict_of_trunc ht0) hpos2) hrpos'.2
          _ = num * 2 ^ shift * ds'.rat.2 * ds.rat.2 := by ac_rfl
      · calc ds'.rat.1 * den * ds.rat.2
            = ds'.rat.1 * ds.rat.2 * den := by ac_rfl
          _ < ds.rat.1 * 2 ^ shift * ds'.rat.2 * den := Nat.mul_lt_mul_of_pos_right hlt_self hF.den_pos
          _ = ds.rat.1 * den * 2 ^ shift * ds'.rat.2 := by ac_rfl
          _ ≤ num * ds.rat.2 * 2 ^ shift * ds'.rat.2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hF.val_le)
          _ = num * 2 ^ shift * ds'.rat.2 * ds.rat.2 := by ac_rfl
    exact Nat.lt_of_mul_lt_mul_right h1
  have hdyad : ∀ a : Nat,
      (if k + (shift : Int) ≥ 0 then a * 2 ^ (k + (shift : Int)).toNat * den ≤ num * 2 ^ shift
       else a * den ≤ num * 2 ^ shift * 2 ^ (-(k + (shift : Int))).toNat) →
      if k + (shift : Int) ≥ 0 then a * 2 ^ (k + (shift : Int)).toNat * ds'.rat.2 ≤ ds'.rat.1
      else a * ds'.rat.2 ≤ ds'.rat.1 * 2 ^ (-(k + (shift : Int))).toNat := by
    intro a hle
    apply decSeqApprox_dyadic_le hself.1 hdk'
    by_cases hks : k + (shift : Int) ≥ 0
    · simp only [hks, ↓reduceIte] at hle ⊢
      by_cases hk : k ≥ 0
      · have hpow : 2 ^ (k + (shift : Int)).toNat = 2 ^ k.toNat * 2 ^ shift := by
          rw [← Nat.pow_add]; congr 1; omega
        have hstep := hF.dyadic_le a (by
          simp only [hk, ↓reduceIte]
          rw [hpow] at hle
          have h1 : a * 2 ^ k.toNat * den * 2 ^ shift ≤ num * 2 ^ shift := by
            calc a * 2 ^ k.toNat * den * 2 ^ shift = a * (2 ^ k.toNat * 2 ^ shift) * den := by ac_rfl
              _ ≤ num * 2 ^ shift := hle
          exact Nat.le_of_mul_le_mul_right h1 hpos2)
        simp only [hk, ↓reduceIte] at hstep
        rw [hpow]
        calc a * (2 ^ k.toNat * 2 ^ shift) * ds.rat.2 = a * 2 ^ k.toNat * ds.rat.2 * 2 ^ shift := by ac_rfl
          _ ≤ ds.rat.1 * 2 ^ shift := Nat.mul_le_mul_right _ hstep
      · have hpow : 2 ^ shift = 2 ^ (k + (shift : Int)).toNat * 2 ^ (-k).toNat := by
          rw [← Nat.pow_add]; congr 1; omega
        have hstep := hF.dyadic_le a (by
          simp only [hk, ↓reduceIte]
          rw [hpow] at hle
          have h1 : a * den * 2 ^ (k + (shift : Int)).toNat ≤ num * 2 ^ (-k).toNat * 2 ^ (k + (shift : Int)).toNat := by
            calc a * den * 2 ^ (k + (shift : Int)).toNat = a * 2 ^ (k + (shift : Int)).toNat * den := by ac_rfl
              _ ≤ num * (2 ^ (k + (shift : Int)).toNat * 2 ^ (-k).toNat) := hle
              _ = num * 2 ^ (-k).toNat * 2 ^ (k + (shift : Int)).toNat := by ac_rfl
          exact Nat.le_of_mul_le_mul_right h1 (Nat.pow_pos (by decide)))
        simp only [hk, ↓reduceIte] at hstep
        rw [hpow]
        calc a * 2 ^ (k + (shift : Int)).toNat * ds.rat.2 = a * ds.rat.2 * 2 ^ (k + (shift : Int)).toNat := by ac_rfl
          _ ≤ ds.rat.1 * 2 ^ (-k).toNat * 2 ^ (k + (shift : Int)).toNat := Nat.mul_le_mul_right _ hstep
          _ = ds.rat.1 * (2 ^ (k + (shift : Int)).toNat * 2 ^ (-k).toNat) := by ac_rfl
    · have hk : ¬(k ≥ 0) := by omega
      simp only [hks, ↓reduceIte] at hle ⊢
      have hpow : 2 ^ (-k).toNat = 2 ^ shift * 2 ^ (-(k + (shift : Int))).toNat := by
        rw [← Nat.pow_add]; congr 1; omega
      have hstep := hF.dyadic_le a (by
        simp only [hk, ↓reduceIte]
        rw [hpow, ← Nat.mul_assoc]; exact hle)
      simp only [hk, ↓reduceIte] at hstep
      rw [hpow, ← Nat.mul_assoc] at hstep
      exact hstep
  exact ⟨{ wf := hself.1.wf
           nonempty := hself.1.nonempty
           dp_range := hself.1.dp_range
           num_pos := Nat.mul_pos hF.num_pos hpos2
           den_pos := hF.den_pos
           val_le := hval_le
           exact_of_not_trunc := hexact
           strict_of_trunc := hstrict
           dyadic_le := hdyad },
         hself.2.2.2.1, hself.2.2.2.2.1, hself.2.2.2.2.2⟩

end VerifiedLibraries.RustStd.Pure.Float.Dec2Flt

end
