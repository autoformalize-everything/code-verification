/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Pure.Float.Dec2FltLemire
public import VerifiedLibraries.RustStd.Proofs.Pure.Float.Dec2FltDecimalSound
import VerifiedLibraries.RustStd.Proofs.Pure.Float.Dec2FltTableProps
import VerifiedLibraries.RustStd.Proofs.Pure.Float.Dec2FltRel
import VerifiedLibraries.RustStd.Proofs.Pure.Float.Dec2FltMono
import VerifiedLibraries.RustStd.Proofs.Pure.Float.Dec2FltFast

/-!
# End-to-End Pure Functional Model of `<f64 as FromStr>::from_str` (`Dec2FltModel`)

- **Role**: Machine-free pure proof module for `VerifiedLibraries.RustStd` (`core::num::dec2flt`).
- **Contents**:
  1. `PureNumber`, `foldDigits64`, `parseCappedDigits`, and `pureParseNumber`: bit-exact pure
     model of `core::num::dec2flt::parse::parse_number`.
  2. `pureParseInfNan`, `pureFloatParseFromNum`, and `pureFloatParseModel : List (BitVec 8) → Option (BitVec 64)`:
     bit-exact pure model of `<f64 as FromStr>::from_str`, composing the fast path,
     Eisel-Lemire (with `many_digits` interval sandwich), `DecimalSeq` fallback, and `inf`/`nan`.
  3. End-to-end semantic soundness theorem `pureFloatParseModel_decFloatLit`:
     `lit.Valid → pureFloatParseModel lit.bytes = some (decToF64 lit.isNeg lit.sig lit.decExp)`.
  4. Special-value theorems for `±inf`, `±infinity`, and `±nan` (case-insensitive).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.Pure.Float.Dec2Flt

open PureFp
/-! ## 1. Pure Models of `parse_number`, `parse_inf_nan`, and `f64::from_str` -/

/-- Unsigned parsed decimal number matching Rust `core::num::dec2flt::common::Number`
    (as produced by `parse_number` with `negative = false`). -/
structure PureNumber where
  exponent   : BitVec 64
  mantissa   : BitVec 64
  manyDigits : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Wrapping 64-bit decimal accumulation over ASCII digit bytes (`'0'..'9'`). -/
@[expose] def foldDigits64 (acc : BitVec 64) (ds : List (BitVec 8)) : BitVec 64 :=
  ds.foldl (fun m b => m * 10#64 + BitVec.zeroExtend 64 (b - 0x30#8)) acc

/-- Capped decimal accumulation stopping immediately once `acc' > 999999999999999999` (`10^18 - 1`).
    Returns `(finalAcc, digitsConsumed)`. -/
@[expose] def parseCappedDigits : List (BitVec 8) → Nat → Nat × Nat
  | [], acc => (acc, 0)
  | b :: rest, acc =>
    let acc' := acc * 10 + (b.toNat - 0x30)
    if acc' > 999999999999999999 then (acc', 1)
    else
      let (finalAcc, cnt) := parseCappedDigits rest acc'
      (finalAcc, cnt + 1)

/-- Bit-exact pure model of `core::num::dec2flt::parse::parse_number` on any byte
    slice `bs` (after optional leading `[+-]` has been stripped by `from_str`). -/
@[expose] def pureParseNumber (bs : List (BitVec 8)) : Option PureNumber :=
  let (intBytes, afterInt) := spanBytes isAsciiDigitB bs
  let (fracBytes, afterFrac) :=
    match afterInt with
    | 0x2e#8 :: afterDot => spanBytes isAsciiDigitB afterDot
    | _ => ([], afterInt)
  let digitCount := intBytes.length + fracBytes.length
  if digitCount == 0 then
    none
  else
    let expOpt : Option (BitVec 64) :=
      match afterFrac with
      | [] => some 0#64
      | b :: rest =>
        if (b ||| 0x20#8) == 0x65#8 then
          match rest with
          | [] => none
          | s :: rest2 =>
            if s == 0x2d#8 || s == 0x2b#8 then
              match rest2 with
              | [] => none
              | d0 :: _ =>
                if !isAsciiDigitB d0 then none
                else
                  let (acc, remExp) := parseSatExpDigits rest2 0
                  if remExp.isEmpty then
                    let v := BitVec.ofNat 64 acc
                    some (if s == 0x2d#8 then -v else v)
                  else none
            else
              if !isAsciiDigitB s then none
              else
                let (acc, remExp) := parseSatExpDigits rest 0
                if remExp.isEmpty then some (BitVec.ofNat 64 acc)
                else none
        else none
    match expOpt with
    | none => none
    | some sciExp =>
      if digitCount < 20 then
        let mant := foldDigits64 0#64 (intBytes ++ fracBytes)
        let exp := sciExp - BitVec.ofNat 64 fracBytes.length
        some ⟨exp, mant, false⟩
      else
        let (lzDot, _) := spanBytes (fun b => b == 0x2e#8 || b == 0x30#8) bs
        let leadingZeros := (lzDot.filter (· == 0x30#8)).length
        if digitCount - leadingZeros ≤ 19 then
          let mant := foldDigits64 0#64 (intBytes ++ fracBytes)
          let exp := sciExp - BitVec.ofNat 64 fracBytes.length
          some ⟨exp, mant, false⟩
        else
          let (mInt, cInt) := parseCappedDigits intBytes 0
          if mInt > 999999999999999999 then
            let exp := BitVec.ofNat 64 (intBytes.length - cInt) + sciExp
            some ⟨exp, BitVec.ofNat 64 mInt, true⟩
          else
            let (mFrac, cFrac) := parseCappedDigits fracBytes mInt
            let exp := (-BitVec.ofNat 64 cFrac) + sciExp
            some ⟨exp, BitVec.ofNat 64 mFrac, true⟩

/-- Bit-exact pure model of `parse_inf_nan` inlined in `<f64 as FromStr>::from_str`
    Matches ASCII case-insensitive `"inf"`, `"infinity"`, and `"nan"`. -/
@[expose] def pureParseInfNan (bs : List (BitVec 8)) : Option (BitVec 64) :=
  match bs with
  | [b0, b1, b2] =>
    let u0 := b0 &&& 0xdf#8
    let u1 := b1 &&& 0xdf#8
    let u2 := b2 &&& 0xdf#8
    if u0 == 0x49#8 && u1 == 0x4e#8 && u2 == 0x46#8 then some f64PosInf
    else if u0 == 0x4e#8 && u1 == 0x41#8 && u2 == 0x4e#8 then some f64CanonNaN
    else none
  | [b0, b1, b2, b3, b4, b5, b6, b7] =>
    if (b0 &&& 0xdf#8) == 0x49#8 && (b1 &&& 0xdf#8) == 0x4e#8 &&
       (b2 &&& 0xdf#8) == 0x46#8 && (b3 &&& 0xdf#8) == 0x49#8 &&
       (b4 &&& 0xdf#8) == 0x4e#8 && (b5 &&& 0xdf#8) == 0x49#8 &&
       (b6 &&& 0xdf#8) == 0x54#8 && (b7 &&& 0xdf#8) == 0x59#8 then
      some f64PosInf
    else none
  | _ => none

/-- Unsigned conversion from parsed `PureNumber` (plus original unsigned slice `rest` for the
    `DecimalSeq` fallback) matching `<f64 as core::str::FromStr>::from_str`. -/
@[expose] def pureFloatParseFromNum (rest : List (BitVec 8)) (num : PureNumber) : BitVec 64 :=
  let e := num.exponent.toInt
  let m := num.mantissa.toNat
  if -22 ≤ e ∧ e ≤ 37 ∧ m ≤ 2 ^ 53 ∧ !num.manyDigits then
    if e ≤ 22 then
      let d0 := evalIntToFp64_64 true num.mantissa
      if e < 0 then fpDiv64 d0 (pow10F64 (-e).toNat)
      else fpMul64 (pow10F64 e.toNat) d0
    else
      let k := (e - 22).toNat
      let prod := m * (intPow10 k).toNat
      if prod ≤ 2 ^ 53 then
        fpMul64 (evalIntToFp64_64 true (BitVec.ofNat 64 prod)) oneE22
      else
        let r := pureComputeFloat e m
        if !r.2.msb then packLemireResult r
        else pureDecimalToF64 (pureParseDecimalSeq rest)
  else
    let r := pureComputeFloat e m
    if num.manyDigits && !r.2.msb then
      let r2 := pureComputeFloat e (num.mantissa + 1#64).toNat
      if r == r2 then packLemireResult r
      else pureDecimalToF64 (pureParseDecimalSeq rest)
    else if !r.2.msb then packLemireResult r
    else pureDecimalToF64 (pureParseDecimalSeq rest)

/-- Bit-exact pure functional model of Rust `<f64 as core::str::FromStr>::from_str`
    on arbitrary byte slices `bs`. -/
@[expose] def pureFloatParseModel (bs : List (BitVec 8)) : Option (BitVec 64) :=
  match bs with
  | [] => none
  | b0 :: tail =>
    let isNeg := b0 == 0x2d#8
    let restOpt :=
      if b0 == 0x2d#8 || b0 == 0x2b#8 then
        if tail.isEmpty then none else some tail
      else some bs
    match restOpt with
    | none => none
    | some rest =>
      let rawOpt :=
        match pureParseNumber rest with
        | some num => some (pureFloatParseFromNum rest num)
        | none => pureParseInfNan rest
      rawOpt.map fun raw => if isNeg then fpNeg64 raw else raw

/-! ## 2. Basic Properties of `foldDigits64` and `parseCappedDigits` -/

private theorem digitByte_isAsciiDigit' {d : Nat} (hd : d < 10) :
    isAsciiDigitB (BitVec.ofNat 8 (0x30 + d)) = true := by
  unfold isAsciiDigitB
  have h : (BitVec.ofNat 8 (0x30 + d)).toNat = 0x30 + d := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 0x30 + d < 256)]
  simp [h]; omega

private theorem digitByte_sub_30 {d : Nat} (hd : d < 10) :
    BitVec.ofNat 8 (0x30 + d) - 0x30#8 = BitVec.ofNat 8 d := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 0x30 + d < 256),
    Nat.mod_eq_of_lt (by omega : d < 256)]
  omega

private theorem digitByte_toNat_sub' {d : Nat} (hd : d < 10) :
    (BitVec.ofNat 8 (0x30 + d)).toNat - 0x30 = d := by
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 0x30 + d < 256)]

private theorem foldDigits64_digits (ds : List Nat) (hlt : ∀ d ∈ ds, d < 10) :
    ∀ acc : Nat,
      foldDigits64 (BitVec.ofNat 64 acc) (ds.map fun d => BitVec.ofNat 8 (0x30 + d)) =
        BitVec.ofNat 64 (acc * 10 ^ ds.length + decDigitsVal ds) := by
  induction ds with
  | nil =>
    intro acc
    simp [foldDigits64, decDigitsVal]
  | cons d rest ih =>
    intro acc
    have hd : d < 10 := hlt d (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, x < 10 := fun x hx => hlt x (List.mem_cons_of_mem _ hx)
    simp only [foldDigits64, List.map_cons, List.foldl_cons]
    have hstep : BitVec.ofNat 64 acc * 10#64 +
        BitVec.zeroExtend 64 (BitVec.ofNat 8 (0x30 + d) - 0x30#8) =
        BitVec.ofNat 64 (acc * 10 + d) := by
      rw [digitByte_sub_30 hd]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : d < 256), Nat.add_mod, Nat.mul_mod]
    rw [hstep]
    have hrec := ih hrest (acc * 10 + d)
    simp only [foldDigits64] at hrec
    rw [hrec]
    congr 1
    rw [List.length_cons, Nat.pow_succ', decDigitsVal_cons, Nat.add_mul, Nat.mul_assoc]
    omega

private theorem decDigitsVal_leading_zeros (ds : List Nat) (hlt : ∀ d ∈ ds, d < 10) :
    ∀ k, k ≤ ds.length → (∀ i < k, ds.getD i 0 = 0) →
      decDigitsVal ds < 10 ^ (ds.length - k) := by
  intro k hk hzero
  have hsplit : ds = ds.take k ++ ds.drop k := (List.take_append_drop k ds).symm
  have htake0 : decDigitsVal (ds.take k) = 0 := by
    have hall0 : ∀ d ∈ ds.take k, d = 0 := by
      intro d hd
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
      have hlen : (ds.take k).length = k := by simp [List.length_take]; omega
      have hik : i < k := by omega
      have hget : (ds.take k)[i]'hi = ds.getD i 0 := by
        rw [List.getElem_take, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : i < ds.length), Option.getD_some]
      rw [hget]
      exact hzero i hik
    suffices ∀ xs : List Nat, (∀ d ∈ xs, d = 0) → decDigitsVal xs = 0 from this _ hall0
    intro xs hxs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [decDigitsVal_cons, hxs x (List.mem_cons_self ..), Nat.zero_mul, Nat.zero_add]
      exact ih (fun d hd => hxs d (List.mem_cons_of_mem _ hd))
  conv => lhs; rw [hsplit]
  rw [decDigitsVal_append, htake0, Nat.zero_mul, Nat.zero_add]
  have hdrop_lt := decDigitsVal_lt_pow10 (ds := ds.drop k) (fun d hd => hlt d (List.mem_of_mem_drop hd))
  simpa [List.length_drop] using hdrop_lt

private theorem parseCappedDigits_spec (ds : List Nat) (hlt : ∀ d ∈ ds, d < 10) :
    ∀ acc : Nat, acc ≤ 999999999999999999 →
      let res := parseCappedDigits (ds.map fun d => BitVec.ofNat 8 (0x30 + d)) acc
      res.2 ≤ ds.length ∧
      res.1 < 10 ^ 19 ∧
      (res.1 ≤ 999999999999999999 → res.2 = ds.length ∧ res.1 = acc * 10 ^ ds.length + decDigitsVal ds) ∧
      (res.1 > 999999999999999999 →
        res.1 * 10 ^ (ds.length - res.2) ≤ acc * 10 ^ ds.length + decDigitsVal ds ∧
        acc * 10 ^ ds.length + decDigitsVal ds < (res.1 + 1) * 10 ^ (ds.length - res.2)) := by
  induction ds with
  | nil =>
    intro acc hacc
    simp [parseCappedDigits, decDigitsVal]
    omega
  | cons d rest ih =>
    intro acc hacc
    have hd : d < 10 := hlt d (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, x < 10 := fun x hx => hlt x (List.mem_cons_of_mem _ hx)
    simp only [List.map_cons]
    unfold parseCappedDigits
    rw [digitByte_toNat_sub' hd]
    have hval_eq : acc * 10 ^ (d :: rest).length + decDigitsVal (d :: rest) =
        (acc * 10 + d) * 10 ^ rest.length + decDigitsVal rest := by
      rw [List.length_cons, Nat.pow_succ', decDigitsVal_cons, Nat.add_mul, Nat.mul_assoc]
      omega
    by_cases hgt : acc * 10 + d > 999999999999999999
    · simp only [hgt, ↓reduceIte]
      have hlt19 : acc * 10 + d < 10 ^ 19 := by
        have : (10 ^ 19 : Nat) = 10000000000000000000 := by decide
        omega
      have hrem_lt : decDigitsVal rest < 10 ^ rest.length := decDigitsVal_lt_pow10 hrest
      have hlen_sub : (d :: rest).length - 1 = rest.length := by simp
      refine ⟨by simp, hlt19, fun h => by omega, fun _ => ?_⟩
      rw [hlen_sub, hval_eq]
      refine ⟨Nat.le_add_right _ _, ?_⟩
      conv => rhs; rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_lt_add_left hrem_lt _
    · simp only [hgt, ↓reduceIte]
      have hih := ih hrest (acc * 10 + d) (by omega)
      rcases hih with ⟨hlen, hlt19, hle_case, hgt_case⟩
      refine ⟨by simp; omega, hlt19, fun h => ?_, fun h => ?_⟩
      · have ⟨hc, hv⟩ := hle_case h
        exact ⟨by simp; omega, by rw [hval_eq]; exact hv⟩
      · have ⟨hlo, hhi⟩ := hgt_case h
        have hsub : (d :: rest).length - ((parseCappedDigits (rest.map fun d => BitVec.ofNat 8 (0x30 + d))
            (acc * 10 + d)).2 + 1) =
            rest.length - (parseCappedDigits (rest.map fun d => BitVec.ofNat 8 (0x30 + d))
            (acc * 10 + d)).2 := by simp
        rw [hsub, hval_eq]
        exact ⟨hlo, hhi⟩

private theorem parseSatExpDigits_spec' (ds : List Nat) (hlt : ∀ d ∈ ds, d < 10) :
    ∀ acc : Nat, acc < 10 * 0x10000 →
      let res := parseSatExpDigits (ds.map fun d => BitVec.ofNat 8 (0x30 + d)) acc
      res.2 = [] ∧
      res.1 < 10 * 0x10000 ∧
      (acc * 10 ^ ds.length + decDigitsVal ds < 0x10000 →
        res.1 = acc * 10 ^ ds.length + decDigitsVal ds) ∧
      (acc * 10 ^ ds.length + decDigitsVal ds ≥ 0x10000 →
        0x10000 ≤ res.1) := by
  induction ds with
  | nil =>
    intro acc hacc
    simp [parseSatExpDigits, decDigitsVal]
    omega
  | cons d rest ih =>
    intro acc hacc
    have hd : d < 10 := hlt d (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, x < 10 := fun x hx => hlt x (List.mem_cons_of_mem _ hx)
    simp only [List.map_cons]
    unfold parseSatExpDigits
    rw [digitByte_isAsciiDigit' hd, digitByte_toNat_sub' hd]
    simp only [↓reduceIte]
    have hval_eq : acc * 10 ^ (d :: rest).length + decDigitsVal (d :: rest) =
        (acc * 10 + d) * 10 ^ rest.length + decDigitsVal rest := by
      rw [List.length_cons, Nat.pow_succ', decDigitsVal_cons, Nat.add_mul, Nat.mul_assoc]
      omega
    by_cases hlt16 : acc < 0x10000
    · simp only [hlt16, ↓reduceIte]
      have hih := ih hrest (acc * 10 + d) (by omega)
      rw [hval_eq]; exact hih
    · simp only [hlt16, ↓reduceIte]
      have hih := ih hrest acc hacc
      have hpos : 1 ≤ 10 ^ rest.length := Nat.pow_pos (by decide)
      have hge16 : acc * 10 ^ rest.length + decDigitsVal rest ≥ 0x10000 := by
        have := Nat.mul_le_mul_left acc hpos; omega
      have hge16_orig : acc * 10 ^ (d :: rest).length + decDigitsVal (d :: rest) ≥ 0x10000 := by
        rw [hval_eq]
        have := Nat.mul_le_mul_left (acc * 10 + d) hpos; omega
      refine ⟨hih.1, hih.2.1, fun h => by omega, fun _ => hih.2.2.2 hge16⟩

private theorem bv64_ofNat_toInt_small {a : Nat} (ha : a < 2 ^ 30) :
    (BitVec.ofNat 64 a).toInt = (a : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]
  have ht : (BitVec.ofNat 64 a).toNat = a := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [ht]
  have hlt : 2 * a < 2 ^ 64 := by omega
  simp [hlt]

private theorem bv64_neg_ofNat_toInt_small {a : Nat} (ha : a < 2 ^ 30) :
    (-(BitVec.ofNat 64 a)).toInt = -(a : Int) := by
  rw [BitVec.toInt_neg, bv64_ofNat_toInt_small ha, Int.bmod_eq_of_le (by omega) (by omega)]

private theorem bv64_sub_toInt_small {a b : Nat} (ha : a < 2 ^ 30) (hb : b < 2 ^ 30) :
    (BitVec.ofNat 64 a - BitVec.ofNat 64 b).toInt = (a : Int) - (b : Int) := by
  rw [BitVec.toInt_sub, bv64_ofNat_toInt_small ha, bv64_ofNat_toInt_small hb,
    Int.bmod_eq_of_le (by omega) (by omega)]

private theorem bv64_neg_sub_toInt_small {a b : Nat} (ha : a < 2 ^ 30) (hb : b < 2 ^ 30) :
    (-(BitVec.ofNat 64 a) - BitVec.ofNat 64 b).toInt = -(a : Int) - (b : Int) := by
  rw [BitVec.toInt_sub, bv64_neg_ofNat_toInt_small ha, bv64_ofNat_toInt_small hb,
    Int.bmod_eq_of_le (by omega) (by omega)]

private theorem bv64_add_toInt_small {x y : BitVec 64}
    (hx1 : -(2 ^ 30) ≤ x.toInt) (hx2 : x.toInt ≤ 2 ^ 30)
    (hy1 : -(2 ^ 30) ≤ y.toInt) (hy2 : y.toInt ≤ 2 ^ 30) :
    (x + y).toInt = x.toInt + y.toInt := by
  rw [BitVec.toInt_add, Int.bmod_eq_of_le (by omega) (by omega)]

/-! ## 3. Exact Parsing of `DecFloatLit` via `pureParseNumber` -/

private theorem spanBytes_filter_lz_zeros (intDs fracDs : List Nat) (hasDot : Bool)
    (suf : List (BitVec 8))
    (hint : ∀ d ∈ intDs, d < 10) (hfrac : ∀ d ∈ fracDs, d < 10)
    (hfrac_nd : hasDot = false → fracDs = [])
    (hsuf : ∀ b rest, suf = b :: rest → b ≠ 0x2e#8 ∧ b ≠ 0x30#8) :
    let bs := intDs.map (fun d => BitVec.ofNat 8 (0x30 + d)) ++
      (if hasDot then [0x2e#8] ++ fracDs.map (fun d => BitVec.ofNat 8 (0x30 + d)) else []) ++ suf
    let k := ((spanBytes (fun b => b == 0x2e#8 || b == 0x30#8) bs).1.filter (· == 0x30#8)).length
    k ≤ (intDs ++ fracDs).length ∧
    ∀ i < k, (intDs ++ fracDs).getD i 0 = 0 := by
  intro bs k
  have hzero_b : ∀ d, d < 10 → (BitVec.ofNat 8 (0x30 + d) == 0x2e#8) = false := by
    intro d hd
    apply beq_false_of_ne; intro h
    have := congrArg BitVec.toNat h
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 0x30 + d < 256)] at this
    omega
  have hzero_30 : ∀ d, d < 10 → ((BitVec.ofNat 8 (0x30 + d) == 0x30#8) = true ↔ d = 0) := by
    intro d hd
    constructor
    · intro h
      have h' := beq_iff_eq.mp h
      have := congrArg BitVec.toNat h'
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 0x30 + d < 256)] at this
      omega
    · intro hd0; subst hd0; decide
  -- Direct structural lemma on `spanBytes p (xs ++ ys)` when `p` stops at first nonzero
  have hmain : ∀ (xs : List Nat) (tail : List (BitVec 8)), (∀ d ∈ xs, d < 10) →
      (∀ b r, tail = b :: r → b ≠ 0x2e#8 ∧ b ≠ 0x30#8) →
      let z := (spanBytes (fun b => b == 0x2e#8 || b == 0x30#8)
        (xs.map (fun d => BitVec.ofNat 8 (0x30 + d)) ++ tail)).1
      (z.filter (· == 0x30#8)).length ≤ xs.length ∧
      ∀ i < (z.filter (· == 0x30#8)).length, xs.getD i 0 = 0 := by
    intro xs tail hxs htail
    induction xs with
    | nil =>
      simp only [List.map_nil, List.nil_append]
      have hsp : (spanBytes (fun b => b == 0x2e#8 || b == 0x30#8) tail).1 = [] := by
        cases tail with
        | nil => rfl
        | cons b r =>
          have ⟨h1, h2⟩ := htail b r rfl
          unfold spanBytes
          have hf : (b == 0x2e#8 || b == 0x30#8) = false := by
            simp [beq_false_of_ne h1, beq_false_of_ne h2]
          simp [hf]
      simp [hsp]
    | cons d rest ih =>
      have hd : d < 10 := hxs d (List.mem_cons_self ..)
      have hrest : ∀ x ∈ rest, x < 10 := fun x hx => hxs x (List.mem_cons_of_mem _ hx)
      simp only [List.map_cons, List.cons_append]
      unfold spanBytes
      by_cases hd0 : d = 0
      · subst hd0
        have ht : (BitVec.ofNat 8 (0x30 + 0) == 0x2e#8 || BitVec.ofNat 8 (0x30 + 0) == 0x30#8) = true := by decide
        have heq30 : (BitVec.ofNat 8 (0x30 + 0) == 0x30#8) = true := by decide
        rw [ht]
        simp only [↓reduceIte, List.filter_cons, heq30, List.length_cons]
        have ⟨hlen, hget⟩ := ih hrest
        refine ⟨by omega, fun i hi => ?_⟩
        cases i with
        | zero => rfl
        | succ i' => simpa using hget i' (by omega)
      · have hf : (BitVec.ofNat 8 (0x30 + d) == 0x2e#8 || BitVec.ofNat 8 (0x30 + d) == 0x30#8) = false := by
          rw [hzero_b d hd, Bool.false_or]
          cases h30 : (BitVec.ofNat 8 (0x30 + d) == 0x30#8)
          · rfl
          · exact absurd ((hzero_30 d hd).mp h30) hd0
        simp [hf]
  -- Now split on `hasDot`
  cases hasDot with
  | false =>
    have hf := hfrac_nd rfl
    subst hf
    dsimp only [bs, k]
    simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
    exact hmain intDs suf hint hsuf
  | true =>
    dsimp only [bs, k]
    simp only [↓reduceIte, List.cons_append, List.nil_append]
    -- Show leading zeros across `intDs ++ [.] ++ fracDs ++ suf`
    have hsplit_int : ∀ (xs : List Nat), (∀ d ∈ xs, d < 10) →
        let bs' := xs.map (fun d => BitVec.ofNat 8 (0x30 + d)) ++
          (0x2e#8 :: fracDs.map (fun d => BitVec.ofNat 8 (0x30 + d))) ++ suf
        let z := (spanBytes (fun b => b == 0x2e#8 || b == 0x30#8) bs').1
        (z.filter (· == 0x30#8)).length ≤ (xs ++ fracDs).length ∧
        ∀ i < (z.filter (· == 0x30#8)).length, (xs ++ fracDs).getD i 0 = 0 := by
      intro xs hxs
      induction xs with
      | nil =>
        simp only [List.map_nil, List.nil_append, List.cons_append]
        unfold spanBytes
        have hdot_t : (0x2e#8 == 0x2e#8 || 0x2e#8 == 0x30#8) = true := by decide
        have hdot_f : (0x2e#8 == 0x30#8) = false := by decide
        rw [hdot_t]
        simp only [↓reduceIte, List.filter_cons, hdot_f, Bool.false_eq_true]
        exact hmain fracDs suf hfrac hsuf
      | cons d rest ih =>
        have hd : d < 10 := hxs d (List.mem_cons_self ..)
        have hrest : ∀ x ∈ rest, x < 10 := fun x hx => hxs x (List.mem_cons_of_mem _ hx)
        simp only [List.map_cons, List.cons_append]
        unfold spanBytes
        by_cases hd0 : d = 0
        · subst hd0
          have ht : (BitVec.ofNat 8 (0x30 + 0) == 0x2e#8 || BitVec.ofNat 8 (0x30 + 0) == 0x30#8) = true := by decide
          have heq30 : (BitVec.ofNat 8 (0x30 + 0) == 0x30#8) = true := by decide
          rw [ht]
          simp only [↓reduceIte, List.filter_cons, heq30, List.length_cons]
          have ⟨hlen, hget⟩ := ih hrest
          refine ⟨by omega, fun i hi => ?_⟩
          cases i with
          | zero => rfl
          | succ i' => simpa using hget i' (by omega)
        · have hf : (BitVec.ofNat 8 (0x30 + d) == 0x2e#8 || BitVec.ofNat 8 (0x30 + d) == 0x30#8) = false := by
            rw [hzero_b d hd, Bool.false_or]
            cases h30 : (BitVec.ofNat 8 (0x30 + d) == 0x30#8)
            · rfl
            · exact absurd ((hzero_30 d hd).mp h30) hd0
          simp [hf]
    exact hsplit_int intDs hint

/-- Characterizes `pureParseNumber lit.unsignedBytes` on any valid `DecFloatLit`. -/
theorem pureParseNumber_decFloatLit {lit : DecFloatLit} (hV : lit.Valid) :
    ∃ num : PureNumber,
      pureParseNumber lit.unsignedBytes = some num ∧
      let satExp : Bool :=
        match lit.exp with
        | none => false
        | some e => decide (decDigitsVal e.digits ≥ 0x10000)
      let expNeg : Bool :=
        match lit.exp with
        | none => false
        | some e => e.sign == .minus
      -- Non-manyDigits case
      (num.manyDigits = false →
        num.mantissa.toNat = lit.sig ∧
        lit.sig < 10 ^ 19 ∧
        (satExp = false → num.exponent.toInt = lit.decExp) ∧
        (satExp = true →
          if expNeg then num.exponent.toInt ≤ -65536 ∧ lit.decExp ≤ -65536
          else 5536 ≤ num.exponent.toInt ∧ 5536 ≤ lit.decExp)) ∧
      -- manyDigits case
      (num.manyDigits = true →
        10 ^ 18 ≤ num.mantissa.toNat ∧ num.mantissa.toNat < 10 ^ 19 ∧
        0 < lit.sig ∧
        (satExp = false →
          ∃ dropped : Nat,
            dropped ≤ 2 ^ 28 ∧
            num.exponent.toInt = lit.decExp + (dropped : Int) ∧
            num.mantissa.toNat * 10 ^ dropped ≤ lit.sig ∧
            lit.sig < (num.mantissa.toNat + 1) * 10 ^ dropped) ∧
        (satExp = true →
          if expNeg then num.exponent.toInt ≤ -5536 ∧ lit.decExp ≤ -65536
          else 5536 ≤ num.exponent.toInt ∧ 5536 ≤ lit.decExp)) := by
  have hlen_u := lit.unsignedBytes_length_le hV
  have hlen_int_frac : lit.intDs.length + lit.fracDs.length ≤ 2 ^ 28 := by
    unfold DecFloatLit.unsignedBytes at hlen_u
    cases hdot : lit.hasDot
    · simp [hdot, hV.frac_nodot hdot] at hlen_u ⊢; omega
    · simp [hdot] at hlen_u; omega
  let intBytes := lit.intDs.map (fun d => BitVec.ofNat 8 (0x30 + d))
  let fracBytes := lit.fracDs.map (fun d => BitVec.ofNat 8 (0x30 + d))
  let expBytes := match lit.exp with | none => [] | some e => e.bytes
  -- Step 3 (proved before hypotheses mentioning `expBytes` to avoid match generalization):
  have hexp_parse :
      ∃ sciExp : BitVec 64,
        (match expBytes with
         | [] => some 0#64
         | b :: rest =>
           if (b ||| 0x20#8) == 0x65#8 then
             match rest with
             | [] => none
             | s :: rest2 =>
               if s == 0x2d#8 || s == 0x2b#8 then
                 match rest2 with
                 | [] => none
                 | d0 :: _ =>
                   if !isAsciiDigitB d0 then none
                   else
                     let (acc, remExp) := parseSatExpDigits rest2 0
                     if remExp.isEmpty then
                       let v := BitVec.ofNat 64 acc
                       some (if s == 0x2d#8 then -v else v)
                     else none
               else
                 if !isAsciiDigitB s then none
                 else
                   let (acc, remExp) := parseSatExpDigits rest 0
                   if remExp.isEmpty then some (BitVec.ofNat 64 acc)
                   else none
           else none) = some sciExp ∧
        -655360 < sciExp.toInt ∧ sciExp.toInt < 655360 ∧
        (match lit.exp with
         | none => sciExp = 0#64
         | some e =>
           let em := decDigitsVal e.digits
           (em < 0x10000 → sciExp.toInt = if e.sign == .minus then -(em : Int) else (em : Int)) ∧
           (em ≥ 0x10000 → if e.sign == .minus then sciExp.toInt ≤ -65536 else 65536 ≤ sciExp.toInt)) := by
    dsimp only [expBytes]
    cases hexp : lit.exp with
    | none =>
      exact ⟨0#64, rfl, by decide, by decide, rfl⟩
    | some e =>
      have ⟨hne, hlt, _⟩ := hV.exp_valid e hexp
      cases hds : e.digits with
      | nil => exact absurd hds hne
      | cons d0 ds =>
        have hd0 : d0 < 10 := hlt d0 (by rw [hds]; exact List.mem_cons_self ..)
        have hsat := parseSatExpDigits_spec' (d0 :: ds) (by rw [← hds]; exact hlt) 0 (by decide)
        simp only [Nat.zero_mul, Nat.zero_add] at hsat
        rcases hsat with ⟨hrem_nil, hacc_lt, hacc_exact, hacc_sat⟩
        have hdig0 : isAsciiDigitB (BitVec.ofNat 8 (0x30 + d0)) = true := digitByte_isAsciiDigit' hd0
        have he_char : (((if e.upper then 0x45#8 else 0x65#8) ||| 0x20#8) == 0x65#8) = true := by
          cases e.upper <;> decide
        cases hsign : e.sign with
        | none =>
          have hs_not_pm : (BitVec.ofNat 8 (0x30 + d0) == 0x2d#8 || BitVec.ofNat 8 (0x30 + d0) == 0x2b#8) = false := by
            have h1 : BitVec.ofNat 8 (0x30 + d0) ≠ 0x2d#8 := by
              intro h; have := congrArg BitVec.toNat h
              simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 0x30 + d0 < 256)] at this; omega
            have h2 : BitVec.ofNat 8 (0x30 + d0) ≠ 0x2b#8 := by
              intro h; have := congrArg BitVec.toNat h
              simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 0x30 + d0 < 256)] at this; omega
            simp [beq_false_of_ne h1, beq_false_of_ne h2]
          let acc := (parseSatExpDigits ((d0 :: ds).map fun d => BitVec.ofNat 8 (0x30 + d)) 0).1
          refine ⟨BitVec.ofNat 64 acc, ?_, ?_, ?_, ?_⟩
          · simp only [DecFloatExp.bytes, hsign, SignChar.bytes, hds,
              List.append_nil, List.cons_append, List.nil_append, List.map_cons, he_char, ↓reduceIte,
              hs_not_pm, Bool.false_eq_true, hdig0, Bool.not_true]
            change (let (a, r) := parseSatExpDigits ((d0 :: ds).map fun d => BitVec.ofNat 8 (0x30 + d)) 0;
              if r.isEmpty then some (BitVec.ofNat 64 a) else none) = some (BitVec.ofNat 64 acc)
            rw [show parseSatExpDigits ((d0 :: ds).map fun d => BitVec.ofNat 8 (0x30 + d)) 0 = (acc, []) by
              exact Prod.ext rfl hrem_nil]
            simp
          · have := bv64_ofNat_toInt_small (a := acc) (by omega); omega
          · have := bv64_ofNat_toInt_small (a := acc) (by omega); omega
          · simp only [hsign, hds, beq_iff_eq, reduceCtorEq, ↓reduceIte]
            have htoI := bv64_ofNat_toInt_small (a := acc) (by omega)
            exact ⟨fun h => by rw [htoI]; dsimp only [acc]; rw [hacc_exact h], fun h => by have := hacc_sat h; omega⟩
        | plus =>
          let acc := (parseSatExpDigits ((d0 :: ds).map fun d => BitVec.ofNat 8 (0x30 + d)) 0).1
          refine ⟨BitVec.ofNat 64 acc, ?_, ?_, ?_, ?_⟩
          · simp only [DecFloatExp.bytes, hsign, SignChar.bytes, hds,
              List.cons_append, List.nil_append, List.map_cons, he_char, ↓reduceIte,
              show (0x2b#8 == 0x2d#8 || 0x2b#8 == 0x2b#8) = true by decide,
              hdig0, Bool.not_true, Bool.false_eq_true]
            change (let (a, r) := parseSatExpDigits ((d0 :: ds).map fun d => BitVec.ofNat 8 (0x30 + d)) 0;
              if r.isEmpty then some (if (0x2b#8 == 0x2d#8) then -(BitVec.ofNat 64 a) else BitVec.ofNat 64 a)
              else none) = some (BitVec.ofNat 64 acc)
            rw [show parseSatExpDigits ((d0 :: ds).map fun d => BitVec.ofNat 8 (0x30 + d)) 0 = (acc, []) by
              exact Prod.ext rfl hrem_nil]
            simp
          · have := bv64_ofNat_toInt_small (a := acc) (by omega); omega
          · have := bv64_ofNat_toInt_small (a := acc) (by omega); omega
          · simp only [hsign, hds, beq_iff_eq, reduceCtorEq, ↓reduceIte]
            have htoI := bv64_ofNat_toInt_small (a := acc) (by omega)
            exact ⟨fun h => by rw [htoI]; dsimp only [acc]; rw [hacc_exact h], fun h => by have := hacc_sat h; omega⟩
        | minus =>
          let acc := (parseSatExpDigits ((d0 :: ds).map fun d => BitVec.ofNat 8 (0x30 + d)) 0).1
          refine ⟨-(BitVec.ofNat 64 acc), ?_, ?_, ?_, ?_⟩
          · simp only [DecFloatExp.bytes, hsign, SignChar.bytes, hds,
              List.cons_append, List.nil_append, List.map_cons, he_char, ↓reduceIte,
              show (0x2d#8 == 0x2d#8 || 0x2d#8 == 0x2b#8) = true by decide,
              hdig0, Bool.not_true, Bool.false_eq_true]
            change (let (a, r) := parseSatExpDigits ((d0 :: ds).map fun d => BitVec.ofNat 8 (0x30 + d)) 0;
              if r.isEmpty then some (if (0x2d#8 == 0x2d#8) then -(BitVec.ofNat 64 a) else BitVec.ofNat 64 a)
              else none) = some (-(BitVec.ofNat 64 acc))
            rw [show parseSatExpDigits ((d0 :: ds).map fun d => BitVec.ofNat 8 (0x30 + d)) 0 = (acc, []) by
              exact Prod.ext rfl hrem_nil]
            simp
          · have := bv64_neg_ofNat_toInt_small (a := acc) (by omega); omega
          · have := bv64_neg_ofNat_toInt_small (a := acc) (by omega); omega
          · simp only [hsign, hds, beq_self_eq_true, ↓reduceIte]
            have htoI := bv64_neg_ofNat_toInt_small (a := acc) (by omega)
            exact ⟨fun h => by rw [htoI]; dsimp only [acc]; rw [hacc_exact h], fun h => by have := hacc_sat h; omega⟩
  have hexp_head_nondig : ∀ b r, expBytes = b :: r →
      isAsciiDigitB b = false ∧ b ≠ 0x2e#8 ∧ b ≠ 0x30#8 := by
    intro b r h
    cases hexp : lit.exp with
    | none => simp [expBytes, hexp] at h
    | some e =>
      simp only [expBytes, hexp, DecFloatExp.bytes, List.cons_append] at h
      injection h with hb _
      subst hb
      cases e.upper <;> decide
  have hint_all : ∀ b ∈ intBytes, isAsciiDigitB b = true := by
    intro b hb
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hb
    exact digitByte_isAsciiDigit' (hV.int_lt10 d hd)
  have hfrac_all : ∀ b ∈ fracBytes, isAsciiDigitB b = true := by
    intro b hb
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hb
    exact digitByte_isAsciiDigit' (hV.frac_lt10 d hd)
  -- Step 1: `spanBytes isAsciiDigitB lit.unsignedBytes`
  have hspan_int : spanBytes isAsciiDigitB lit.unsignedBytes =
      (intBytes, (if lit.hasDot then [0x2e#8] ++ fracBytes else []) ++ expBytes) := by
    unfold DecFloatLit.unsignedBytes
    rw [List.append_assoc]
    apply spanBytes_append_of_all isAsciiDigitB intBytes _ hint_all
    intro b r h
    cases hdot : lit.hasDot with
    | true =>
      simp only [hdot, ↓reduceIte, List.cons_append] at h
      injection h with hb _; subst hb; decide
    | false =>
      simp only [hdot, Bool.false_eq_true, ↓reduceIte, List.nil_append] at h
      exact (hexp_head_nondig b r h).1
  rcases hexp_parse with ⟨sciExp, hsci_eq, hsci_lo, hsci_hi, hsci_spec⟩
  have hdig_nz : (intBytes.length + fracBytes.length == 0) = false := by
    have : intBytes.length ≠ 0 ∨ fracBytes.length ≠ 0 := by
      rcases hV.digits_ne with h | h
      · left; simp only [intBytes, List.length_map, ne_eq, List.length_eq_zero_iff]; exact h
      · right; simp only [fracBytes, List.length_map, ne_eq, List.length_eq_zero_iff]; exact h
    apply beq_false_of_ne; omega
  have hfold_eq : foldDigits64 0#64 (intBytes ++ fracBytes) = BitVec.ofNat 64 lit.sig := by
    have hmap : intBytes ++ fracBytes = (lit.intDs ++ lit.fracDs).map (fun d => BitVec.ofNat 8 (0x30 + d)) := by
      simp [intBytes, fracBytes, List.map_append]
    rw [hmap]
    have hlt_all : ∀ d ∈ lit.intDs ++ lit.fracDs, d < 10 := by
      intro d hd
      rcases List.mem_append.mp hd with h | h
      · exact hV.int_lt10 d h
      · exact hV.frac_lt10 d h
    simpa [DecFloatLit.sig] using foldDigits64_digits (lit.intDs ++ lit.fracDs) hlt_all 0
  have hexp_sub_toInt : (sciExp - BitVec.ofNat 64 fracBytes.length).toInt =
      sciExp.toInt - (lit.fracLen : Int) := by
    have hf_len : fracBytes.length = lit.fracLen := by simp [fracBytes, DecFloatLit.fracLen]
    have hfl_def : lit.fracLen = lit.fracDs.length := rfl
    rw [hf_len, BitVec.toInt_sub, bv64_ofNat_toInt_small (by omega),
      Int.bmod_eq_of_le (by omega) (by omega)]
  -- Helper for non-manyDigits exponent relation
  have hnonmany_exp :
      let satExp : Bool := match lit.exp with | none => false | some e => decide (decDigitsVal e.digits ≥ 0x10000)
      let expNeg : Bool := match lit.exp with | none => false | some e => e.sign == .minus
      (satExp = false → (sciExp - BitVec.ofNat 64 fracBytes.length).toInt = lit.decExp) ∧
      (satExp = true →
        if expNeg then (sciExp - BitVec.ofNat 64 fracBytes.length).toInt ≤ -65536 ∧ lit.decExp ≤ -65536
        else 5536 ≤ (sciExp - BitVec.ofNat 64 fracBytes.length).toInt ∧ 5536 ≤ lit.decExp) := by
    rw [hexp_sub_toInt]
    cases hexp : lit.exp with
    | none =>
      rw [hexp] at hsci_spec
      simp only [DecFloatLit.decExp, DecFloatLit.expVal, hexp, hsci_spec]
      have h0 : (0#64 : BitVec 64).toInt = 0 := rfl
      exact ⟨fun _ => by omega, fun h => Bool.noConfusion h⟩
    | some e =>
      rw [hexp] at hsci_spec
      rcases hsci_spec with ⟨hsmall, hbig⟩
      simp only [DecFloatLit.decExp, DecFloatLit.expVal, hexp, DecFloatLit.fracLen]
      constructor
      · intro hsat
        have hlt : decDigitsVal e.digits < 0x10000 := by
          have : ¬(decDigitsVal e.digits ≥ 0x10000) := by
            intro hc; have : decide (decDigitsVal e.digits ≥ 0x10000) = true := decide_eq_true hc
            rw [this] at hsat; exact Bool.noConfusion hsat
          omega
        rw [hsmall hlt]
      · intro hsat
        have hge : decDigitsVal e.digits ≥ 0x10000 := of_decide_eq_true hsat
        have hbig' := hbig hge
        have ⟨_, _, hsatLen⟩ := hV.exp_valid e hexp
        have hlen60 := hsatLen hge
        by_cases hsn : (e.sign == .minus) = true <;>
          simp only [hsn, ↓reduceIte, Bool.false_eq_true] at hbig' ⊢ <;> omega
  -- Evaluate `pureParseNumber lit.unsignedBytes`
  have hpn_eq : pureParseNumber lit.unsignedBytes =
      if intBytes.length + fracBytes.length < 20 then
        some ⟨sciExp - BitVec.ofNat 64 fracBytes.length, foldDigits64 0#64 (intBytes ++ fracBytes), false⟩
      else
        if intBytes.length + fracBytes.length -
            ((spanBytes (fun b => b == 0x2e#8 || b == 0x30#8) lit.unsignedBytes).1.filter (· == 0x30#8)).length ≤ 19 then
          some ⟨sciExp - BitVec.ofNat 64 fracBytes.length, foldDigits64 0#64 (intBytes ++ fracBytes), false⟩
        else
          if (parseCappedDigits intBytes 0).1 > 999999999999999999 then
            some ⟨BitVec.ofNat 64 (intBytes.length - (parseCappedDigits intBytes 0).2) + sciExp,
                  BitVec.ofNat 64 (parseCappedDigits intBytes 0).1, true⟩
          else
            some ⟨(-BitVec.ofNat 64 (parseCappedDigits fracBytes (parseCappedDigits intBytes 0).1).2) + sciExp,
                  BitVec.ofNat 64 (parseCappedDigits fracBytes (parseCappedDigits intBytes 0).1).1, true⟩ := by
    unfold pureParseNumber
    rw [hspan_int]
    dsimp only []
    cases hdot : lit.hasDot with
    | true =>
      simp only [↓reduceIte, List.cons_append, List.nil_append]
      rw [spanBytes_append_of_all isAsciiDigitB fracBytes expBytes hfrac_all
        (fun b r h => (hexp_head_nondig b r h).1)]
      dsimp only []
      simp only [hdig_nz, Bool.false_eq_true, ↓reduceIte, hsci_eq]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
      have hfb : fracBytes = [] := by simp [fracBytes, hV.frac_nodot hdot]
      cases hexp : expBytes with
      | nil =>
        have hsci0 : sciExp = 0#64 := by rw [hexp] at hsci_eq; exact (Option.some.inj hsci_eq).symm
        simp only [hfb, hsci0] at hdig_nz ⊢
        simp only [hdig_nz, Bool.false_eq_true, ↓reduceIte]
      | cons b r =>
        have hne : b ≠ 0x2e#8 := (hexp_head_nondig b r hexp).2.1
        split
        · next heq => injection heq with h _; exact absurd h hne
        · dsimp only []
          rw [hexp] at hsci_eq
          dsimp only [] at hsci_eq
          simp only [hfb] at hdig_nz ⊢
          simp only [hdig_nz, Bool.false_eq_true, ↓reduceIte, hsci_eq]
  have h19_lt_64 : (10 ^ 19 : Nat) < 2 ^ 64 := by decide
  by_cases hlt20 : intBytes.length + fracBytes.length < 20
  · refine ⟨⟨sciExp - BitVec.ofNat 64 fracBytes.length, foldDigits64 0#64 (intBytes ++ fracBytes), false⟩,
      by simp only [hpn_eq, hlt20, ↓reduceIte], ?_, fun h => Bool.noConfusion h⟩
    intro _
    have hsig_lt : lit.sig < 10 ^ 19 := by
      have h1 := decDigitsVal_lt_pow10 (ds := lit.intDs ++ lit.fracDs) (fun d hd =>
        (List.mem_append.mp hd).elim (hV.int_lt10 d) (hV.frac_lt10 d))
      have hlen19 : (lit.intDs ++ lit.fracDs).length ≤ 19 := by
        simp [intBytes, fracBytes] at hlt20; simp; omega
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) hlen19)
    have hmant : (foldDigits64 0#64 (intBytes ++ fracBytes)).toNat = lit.sig := by
      rw [hfold_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hsig_lt h19_lt_64)]
    exact ⟨hmant, hsig_lt, hnonmany_exp.1, hnonmany_exp.2⟩
  · let lzDot := (spanBytes (fun b => b == 0x2e#8 || b == 0x30#8) lit.unsignedBytes).1
    let leadingZeros := (lzDot.filter (· == 0x30#8)).length
    by_cases hle19 : intBytes.length + fracBytes.length - leadingZeros ≤ 19
    · refine ⟨⟨sciExp - BitVec.ofNat 64 fracBytes.length, foldDigits64 0#64 (intBytes ++ fracBytes), false⟩,
        by rw [hpn_eq]; dsimp only [lzDot, leadingZeros] at hle19; simp only [hlt20, hle19, ↓reduceIte],
        ?_, fun h => Bool.noConfusion h⟩
      intro _
      have hlz := spanBytes_filter_lz_zeros lit.intDs lit.fracDs lit.hasDot expBytes
        hV.int_lt10 hV.frac_lt10 hV.frac_nodot (fun b r h => (hexp_head_nondig b r h).2)
      have hsig_lt : lit.sig < 10 ^ 19 := by
        have h1 := decDigitsVal_leading_zeros (lit.intDs ++ lit.fracDs)
          (fun d hd => (List.mem_append.mp hd).elim (hV.int_lt10 d) (hV.frac_lt10 d))
          leadingZeros hlz.1 hlz.2
        have hlen_sub : (lit.intDs ++ lit.fracDs).length - leadingZeros ≤ 19 := by
          simp only [intBytes, fracBytes, List.length_map] at hle19
          simp only [List.length_append]; omega
        exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) hlen_sub)
      have hmant : (foldDigits64 0#64 (intBytes ++ fracBytes)).toNat = lit.sig := by
        rw [hfold_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hsig_lt h19_lt_64)]
      exact ⟨hmant, hsig_lt, hnonmany_exp.1, hnonmany_exp.2⟩
    · -- `manyDigits = true` (`digitCount - leadingZeros ≥ 20`)
      have hlz_gt19 : 20 ≤ lit.intDs.length + lit.fracDs.length - leadingZeros := by
        simp only [intBytes, fracBytes, List.length_map] at hle19; omega
      -- First prove `lit.sig ≥ 10^19` (in fact `> 999999999999999999`)!
      have hsig_ge19 : 10 ^ 19 ≤ lit.sig := by
        have h_at_lz : ∃ j, j = leadingZeros ∧ j < (lit.intDs ++ lit.fracDs).length ∧
            (lit.intDs ++ lit.fracDs).getD j 0 ≠ 0 := by
          have h_pos : ∀ (ds : List Nat) (tail : List (BitVec 8)), (∀ d ∈ ds, d < 10) →
              (∀ b r, tail = b :: r → b ≠ 0x2e#8 ∧ b ≠ 0x30#8) →
              let z := (spanBytes (fun b => b == 0x2e#8 || b == 0x30#8)
                (ds.map (fun d => BitVec.ofNat 8 (0x30 + d)) ++ tail)).1
              (z.filter (· == 0x30#8)).length < ds.length →
              ds.getD (z.filter (· == 0x30#8)).length 0 ≠ 0 := by
            intro ds tail hds htail
            induction ds with
            | nil => dsimp only; intro h; exact absurd h (Nat.not_lt_zero _)
            | cons d rest ih =>
              have hd : d < 10 := hds d (List.mem_cons_self ..)
              have hrest : ∀ x ∈ rest, x < 10 := fun x hx => hds x (List.mem_cons_of_mem _ hx)
              simp only [List.map_cons, List.cons_append]
              unfold spanBytes
              by_cases hd0 : d = 0
              · subst hd0
                have ht : (BitVec.ofNat 8 (0x30 + 0) == 0x2e#8 || BitVec.ofNat 8 (0x30 + 0) == 0x30#8) = true := by decide
                have h30 : (BitVec.ofNat 8 (0x30 + 0) == 0x30#8) = true := by decide
                rw [ht]
                simp only [↓reduceIte, List.filter_cons, h30, List.length_cons]
                intro hlt'
                simpa using ih hrest (by omega)
              · have hf : (BitVec.ofNat 8 (0x30 + d) == 0x2e#8 || BitVec.ofNat 8 (0x30 + d) == 0x30#8) = false := by
                  have h1 : BitVec.ofNat 8 (0x30 + d) ≠ 0x2e#8 := by
                    intro h; have := congrArg BitVec.toNat h
                    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 0x30 + d < 256)] at this; omega
                  have h2 : BitVec.ofNat 8 (0x30 + d) ≠ 0x30#8 := by
                    intro h; have := congrArg BitVec.toNat h
                    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 0x30 + d < 256)] at this; omega
                  simp [beq_false_of_ne h1, beq_false_of_ne h2]
                rw [hf]
                simp only [Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.length_nil]
                intro _; exact hd0
          have h_pos_dot : ∀ (xs : List Nat), (∀ d ∈ xs, d < 10) →
              let bs' := xs.map (fun d => BitVec.ofNat 8 (0x30 + d)) ++
                ((if lit.hasDot then 0x2e#8 :: fracBytes else []) ++ expBytes)
              let z := (spanBytes (fun b => b == 0x2e#8 || b == 0x30#8) bs').1
              (z.filter (· == 0x30#8)).length < (xs ++ lit.fracDs).length →
              (xs ++ lit.fracDs).getD (z.filter (· == 0x30#8)).length 0 ≠ 0 := by
            intro xs hxs
            induction xs with
            | nil =>
              cases hdot : lit.hasDot with
              | false =>
                have hf := hV.frac_nodot hdot
                simp only [hf, List.nil_append, List.length_nil]
                intro h; omega
              | true =>
                simp only [↓reduceIte, List.map_nil, List.nil_append, List.cons_append]
                unfold spanBytes
                have hdt : (0x2e#8 == 0x2e#8 || 0x2e#8 == 0x30#8) = true := by decide
                have hdf : (0x2e#8 == 0x30#8) = false := by decide
                rw [hdt]
                simp only [↓reduceIte, List.filter_cons, hdf, Bool.false_eq_true]
                exact h_pos lit.fracDs expBytes hV.frac_lt10 (fun b r h => (hexp_head_nondig b r h).2)
            | cons d rest ih =>
              have hd : d < 10 := hxs d (List.mem_cons_self ..)
              have hrest : ∀ x ∈ rest, x < 10 := fun x hx => hxs x (List.mem_cons_of_mem _ hx)
              simp only [List.map_cons, List.cons_append]
              unfold spanBytes
              by_cases hd0 : d = 0
              · subst hd0
                have ht : (BitVec.ofNat 8 (0x30 + 0) == 0x2e#8 || BitVec.ofNat 8 (0x30 + 0) == 0x30#8) = true := by decide
                have h30 : (BitVec.ofNat 8 (0x30 + 0) == 0x30#8) = true := by decide
                rw [ht]
                simp only [↓reduceIte, List.filter_cons, h30, List.length_cons]
                intro hlt'
                simpa using ih hrest (by omega)
              · have hf : (BitVec.ofNat 8 (0x30 + d) == 0x2e#8 || BitVec.ofNat 8 (0x30 + d) == 0x30#8) = false := by
                  have h1 : BitVec.ofNat 8 (0x30 + d) ≠ 0x2e#8 := by
                    intro h; have := congrArg BitVec.toNat h
                    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 0x30 + d < 256)] at this; omega
                  have h2 : BitVec.ofNat 8 (0x30 + d) ≠ 0x30#8 := by
                    intro h; have := congrArg BitVec.toNat h
                    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 0x30 + d < 256)] at this; omega
                  simp [beq_false_of_ne h1, beq_false_of_ne h2]
                rw [hf]
                simp only [Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.length_nil]
                intro _; exact hd0
          refine ⟨leadingZeros, rfl, by simp; omega, ?_⟩
          have hu_eq : lit.unsignedBytes =
              lit.intDs.map (fun d => BitVec.ofNat 8 (0x30 + d)) ++
                ((if lit.hasDot then 0x2e#8 :: fracBytes else []) ++ expBytes) := by
            unfold DecFloatLit.unsignedBytes
            rw [List.append_assoc]
            cases lit.hasDot <;> rfl
          have hlt_lz : leadingZeros < (lit.intDs ++ lit.fracDs).length := by
            simp only [List.length_append]; omega
          dsimp only [leadingZeros, lzDot] at hlt_lz ⊢
          rw [hu_eq] at hlt_lz ⊢
          exact h_pos_dot lit.intDs hV.int_lt10 hlt_lz
        rcases h_at_lz with ⟨j, rfl, hj_lt, hj_nz⟩
        have hsp := List.take_append_drop leadingZeros (lit.intDs ++ lit.fracDs)
        rw [DecFloatLit.sig, ← hsp, decDigitsVal_append]
        have hdrop_ne : (lit.intDs ++ lit.fracDs).drop leadingZeros ≠ [] := by
          intro h; have := congrArg List.length h; simp [List.length_drop] at this; omega
        cases hdrop : (lit.intDs ++ lit.fracDs).drop leadingZeros with
        | nil => exact absurd hdrop hdrop_ne
        | cons d0 tail =>
          have hd0_eq : d0 = (lit.intDs ++ lit.fracDs).getD leadingZeros 0 := by
            have := congrArg (·.head?) hdrop
            rw [List.head?_drop, List.getElem?_eq_getElem hj_lt] at this
            simp only [List.head?_cons, Option.some.injEq] at this
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt, Option.getD_some, ← this]
          have hd0_ge1 : 1 ≤ d0 := by omega
          have htail_len : 19 ≤ tail.length := by
            have := congrArg List.length hdrop
            simp [List.length_drop, List.length_append] at this
            omega
          rw [decDigitsVal_cons]
          have h1 : 10 ^ 19 ≤ 10 ^ tail.length := Nat.pow_le_pow_right (by decide) htail_len
          have h2 : 1 * 10 ^ tail.length ≤ d0 * 10 ^ tail.length := Nat.mul_le_mul_right _ hd0_ge1
          omega
      have hcap_int := parseCappedDigits_spec lit.intDs hV.int_lt10 0 (by decide)
      simp only [Nat.zero_mul, Nat.zero_add] at hcap_int
      rcases hcap_int with ⟨hcInt_le, hmInt_lt19, hmInt_le_spec, hmInt_gt_spec⟩
      let mInt := (parseCappedDigits intBytes 0).1
      let cInt := (parseCappedDigits intBytes 0).2
      have hmInt_def : mInt = (parseCappedDigits (lit.intDs.map fun d => BitVec.ofNat 8 (0x30 + d)) 0).1 := rfl
      have hcInt_def : cInt = (parseCappedDigits (lit.intDs.map fun d => BitVec.ofNat 8 (0x30 + d)) 0).2 := rfl
      have hintBytes_len : intBytes.length = lit.intDs.length := List.length_map _
      by_cases hmInt_gt : mInt > 999999999999999999
      · -- Stopped inside `intBytes`!
        let num : PureNumber := ⟨BitVec.ofNat 64 (intBytes.length - cInt) + sciExp, BitVec.ofNat 64 mInt, true⟩
        refine ⟨num, by
            rw [hpn_eq]
            dsimp only [lzDot, leadingZeros, mInt, cInt] at hle19 hmInt_gt
            simp only [hlt20, hle19, hmInt_gt, ↓reduceIte, num, mInt, cInt],
          fun h => Bool.noConfusion h, fun _ => ?_⟩
        have hmant : num.mantissa.toNat = mInt := by
          dsimp only [num]
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans (by rw [hmInt_def]; exact hmInt_lt19) h19_lt_64)]
        have ⟨hlo_i, hhi_i⟩ := hmInt_gt_spec (by rwa [← hmInt_def])
        have hdropped : (intBytes.length - cInt) + lit.fracLen =
            (lit.intDs.length - cInt) + lit.fracDs.length := by
          simp [hintBytes_len, DecFloatLit.fracLen]
        have hexp_toI : num.exponent.toInt = (intBytes.length - cInt : Int) + sciExp.toInt := by
          dsimp only [num]
          have ha : (BitVec.ofNat 64 (intBytes.length - cInt)).toInt = ((intBytes.length - cInt : Nat) : Int) :=
            bv64_ofNat_toInt_small (a := intBytes.length - cInt) (by omega)
          rw [bv64_add_toInt_small (by omega) (by omega) (by omega) (by omega), ha]
          omega
        have h10_18 : 10 ^ 18 ≤ mInt := by
          have : (10 ^ 18 : Nat) = 1000000000000000000 := by decide
          omega
        refine ⟨by omega, by rw [hmant, hmInt_def]; exact hmInt_lt19, by omega, ?_, ?_⟩
        · intro hsat
          refine ⟨(intBytes.length - cInt) + lit.fracLen, by simp only [hintBytes_len, DecFloatLit.fracLen]; omega, ?_, ?_, ?_⟩
          · rw [hexp_toI]
            cases hexp : lit.exp with
            | none =>
              rw [hexp] at hsci_spec
              simp only [DecFloatLit.decExp, DecFloatLit.expVal, DecFloatLit.fracLen, hexp, hsci_spec]
              have h0 : (0#64 : BitVec 64).toInt = 0 := rfl
              omega
            | some e =>
              rw [hexp] at hsci_spec
              have hlt : decDigitsVal e.digits < 0x10000 := by
                have : ¬(decDigitsVal e.digits ≥ 0x10000) := by
                  intro hc; have : decide (decDigitsVal e.digits ≥ 0x10000) = true := decide_eq_true hc
                  rw [hexp] at hsat; dsimp only [] at hsat; rw [this] at hsat; exact Bool.noConfusion hsat
                omega
              rw [hsci_spec.1 hlt]
              simp only [DecFloatLit.decExp, DecFloatLit.expVal, DecFloatLit.fracLen, hexp]; omega
          · rw [hmant, hdropped, Nat.pow_add, ← Nat.mul_assoc, DecFloatLit.sig, decDigitsVal_append, hmInt_def, hcInt_def]
            exact Nat.le_trans (Nat.mul_le_mul_right _ hlo_i) (Nat.le_add_right _ _)
          · rw [hmant, hdropped, Nat.pow_add, ← Nat.mul_assoc, DecFloatLit.sig, decDigitsVal_append, hmInt_def, hcInt_def]
            have hfrac_lt := decDigitsVal_lt_pow10 (ds := lit.fracDs) hV.frac_lt10
            have h1 : (decDigitsVal lit.intDs + 1) * 10 ^ lit.fracDs.length ≤
                ((parseCappedDigits (lit.intDs.map fun d => BitVec.ofNat 8 (0x30 + d)) 0).1 + 1) *
                  10 ^ (lit.intDs.length - (parseCappedDigits (lit.intDs.map fun d => BitVec.ofNat 8 (0x30 + d)) 0).2) *
                  10 ^ lit.fracDs.length :=
              Nat.mul_le_mul_right _ hhi_i
            rw [Nat.add_mul, Nat.one_mul] at h1
            omega
        · intro hsat
          rw [hexp_toI]
          cases hexp : lit.exp with
          | none => simp [hexp] at hsat
          | some e =>
            rw [hexp] at hsci_spec hsat
            have hge : decDigitsVal e.digits ≥ 0x10000 := of_decide_eq_true hsat
            have hbig' := hsci_spec.2 hge
            have ⟨_, _, hsatLen⟩ := hV.exp_valid e hexp
            have hlen60 := hsatLen hge
            simp only [DecFloatLit.decExp, DecFloatLit.expVal, hexp, DecFloatLit.fracLen]
            have hsub_le : intBytes.length - cInt ≤ 60000 := by omega
            by_cases hsn : (e.sign == .minus) = true <;>
              simp only [hsn, ↓reduceIte, Bool.false_eq_true] at hbig' ⊢ <;> omega
      · -- Continued into `fracBytes`!
        have ⟨hcInt_eq, hmInt_eq⟩ := hmInt_le_spec (by rw [← hmInt_def]; omega)
        have hcap_frac := parseCappedDigits_spec lit.fracDs hV.frac_lt10 mInt (by omega)
        rcases hcap_frac with ⟨hcFrac_le, hmFrac_lt19, hmFrac_le_spec, hmFrac_gt_spec⟩
        let mFrac := (parseCappedDigits fracBytes mInt).1
        let cFrac := (parseCappedDigits fracBytes mInt).2
        have hmFrac_def : mFrac = (parseCappedDigits (lit.fracDs.map fun d => BitVec.ofNat 8 (0x30 + d)) mInt).1 := rfl
        have hcFrac_def : cFrac = (parseCappedDigits (lit.fracDs.map fun d => BitVec.ofNat 8 (0x30 + d)) mInt).2 := rfl
        -- Prove `mFrac > 999999999999999999` because otherwise `mFrac = lit.sig ≥ 10^19`, contradiction!
        have hmFrac_gt : mFrac > 999999999999999999 := by
          by_cases hgt : mFrac > 999999999999999999
          · exact hgt
          · exfalso
            have ⟨_, hmeq⟩ := hmFrac_le_spec (by rw [← hmFrac_def]; omega)
            have hsig_eq : mFrac = lit.sig := by
              rw [hmFrac_def, hmeq, hmInt_def, hmInt_eq, DecFloatLit.sig, decDigitsVal_append]
            have : (10 ^ 19 : Nat) = 10000000000000000000 := by decide
            omega
        let num : PureNumber := ⟨(-BitVec.ofNat 64 cFrac) + sciExp, BitVec.ofNat 64 mFrac, true⟩
        refine ⟨num, by
            rw [hpn_eq]
            dsimp only [lzDot, leadingZeros, mInt, cInt, mFrac, cFrac] at hle19 hmInt_gt
            simp only [hlt20, hle19, hmInt_gt, ↓reduceIte, num, mInt, mFrac, cFrac],
          fun h => Bool.noConfusion h, fun _ => ?_⟩
        have hmant : num.mantissa.toNat = mFrac := by
          dsimp only [num]
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans (by rw [hmFrac_def]; exact hmFrac_lt19) h19_lt_64)]
        have ⟨hlo_f, hhi_f⟩ := hmFrac_gt_spec (by rwa [← hmFrac_def])
        have hcomb : mInt * 10 ^ lit.fracDs.length + decDigitsVal lit.fracDs = decDigitsVal (lit.intDs ++ lit.fracDs) := by
          rw [hmInt_def, hmInt_eq, ← decDigitsVal_append]
        rw [hcomb] at hlo_f hhi_f
        have hexp_toI : num.exponent.toInt = -(cFrac : Int) + sciExp.toInt := by
          dsimp only [num]
          have ha : (-(BitVec.ofNat 64 cFrac)).toInt = -(cFrac : Int) :=
            bv64_neg_ofNat_toInt_small (by omega)
          rw [bv64_add_toInt_small (by omega) (by omega) (by omega) (by omega), ha]
        have h10_18 : 10 ^ 18 ≤ mFrac := by
          have : (10 ^ 18 : Nat) = 1000000000000000000 := by decide
          omega
        refine ⟨by omega, by rw [hmant, hmFrac_def]; exact hmFrac_lt19, by omega, ?_, ?_⟩
        · intro hsat
          refine ⟨lit.fracDs.length - cFrac, by omega, ?_, ?_, ?_⟩
          · rw [hexp_toI]
            cases hexp : lit.exp with
            | none =>
              rw [hexp] at hsci_spec
              simp only [DecFloatLit.decExp, DecFloatLit.expVal, DecFloatLit.fracLen, hexp, hsci_spec]
              have h0 : (0#64 : BitVec 64).toInt = 0 := rfl
              omega
            | some e =>
              rw [hexp] at hsci_spec
              have hlt : decDigitsVal e.digits < 0x10000 := by
                have : ¬(decDigitsVal e.digits ≥ 0x10000) := by
                  intro hc; have : decide (decDigitsVal e.digits ≥ 0x10000) = true := decide_eq_true hc
                  rw [hexp] at hsat; dsimp only [] at hsat; rw [this] at hsat; exact Bool.noConfusion hsat
                omega
              rw [hsci_spec.1 hlt]
              simp only [DecFloatLit.decExp, DecFloatLit.expVal, DecFloatLit.fracLen, hexp]; omega
          · rw [hmant, DecFloatLit.sig, hmFrac_def, hcFrac_def]; exact hlo_f
          · rw [hmant, DecFloatLit.sig, hmFrac_def, hcFrac_def]; exact hhi_f
        · intro hsat
          rw [hexp_toI]
          cases hexp : lit.exp with
          | none => simp [hexp] at hsat
          | some e =>
            rw [hexp] at hsci_spec hsat
            have hge : decDigitsVal e.digits ≥ 0x10000 := of_decide_eq_true hsat
            have hbig' := hsci_spec.2 hge
            have ⟨_, _, hsatLen⟩ := hV.exp_valid e hexp
            have hlen60 := hsatLen hge
            simp only [DecFloatLit.decExp, DecFloatLit.expVal, DecFloatLit.fracLen, hexp]
            by_cases hsn : (e.sign == .minus) = true <;>
              simp only [hsn, ↓reduceIte, Bool.false_eq_true] at hbig' ⊢ <;> omega

/-! ## 4. End-to-End Soundness on `DecFloatLit` (`pureFloatParseModel_decFloatLit`) -/

private theorem decToF64_overflow_of_exp_ge {m : Nat} {e : Int} (hm : 0 < m) (he : 310 ≤ e) :
    decToF64 false m e = f64PosInf := by
  unfold decToF64
  have hm0 : (m == 0) = false := beq_false_of_ne (by omega)
  have hhi : 310 ≤ Int.ofNat (log10 m) + e := by change 310 ≤ (log10 m : Int) + e; omega
  simp only [hm0, Bool.false_eq_true, hhi, ↓reduceIte]
  rfl

private theorem decToF64_underflow_of_small {m : Nat} {e : Int} (hlog : (log10 m : Int) + e ≤ -326) :
    decToF64 false m e = 0#64 := by
  by_cases hm : m = 0
  · subst hm; exact decToF64_zero false e
  · unfold decToF64
    have hm0 : (m == 0) = false := beq_false_of_ne hm
    have hhi : ¬(310 ≤ Int.ofNat (log10 m) + e) := by change ¬(310 ≤ (log10 m : Int) + e); omega
    have hlo : Int.ofNat (log10 m) + e ≤ -326 := hlog
    simp only [hm0, Bool.false_eq_true, hhi, hlo, ↓reduceIte]
    rfl

private theorem ten_pow_log10_le' {m : Nat} (hm : 0 < m) : 10 ^ log10 m ≤ m := by
  induction m using Nat.strongRecOn with
  | ind n ih =>
    by_cases hlt : n < 10
    · rw [log10]; simp [hlt]; omega
    · rw [log10]; simp only [hlt, ↓reduceDIte]
      have hsub := ih (n / 10) (by omega) (by omega)
      rw [Nat.pow_add, Nat.pow_one]; omega

private theorem log10_lt_of_lt_pow10 {m k : Nat} (h : m < 10 ^ k) (hk : 0 < k) : log10 m < k := by
  by_cases hm : m = 0
  · subst hm; simp [log10]; omega
  · have hle := ten_pow_log10_le' (by omega : 0 < m)
    have hlt : 10 ^ log10 m < 10 ^ k := Nat.lt_of_le_of_lt hle h
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp hlt

private theorem lemire_sandwich_scale {w trueSig dropped : Nat} {e trueExp : Int}
    (he : e = trueExp + (dropped : Int))
    (hlo : w * 10 ^ dropped ≤ trueSig) (hhi : trueSig < (w + 1) * 10 ^ dropped) :
    (if e ≥ 0 then w * 10 ^ e.toNat else w) * (if trueExp ≥ 0 then 1 else 10 ^ (-trueExp).toNat) ≤
    (if trueExp ≥ 0 then trueSig * 10 ^ trueExp.toNat else trueSig) * (if e ≥ 0 then 1 else 10 ^ (-e).toNat) ∧
    (if trueExp ≥ 0 then trueSig * 10 ^ trueExp.toNat else trueSig) * (if e ≥ 0 then 1 else 10 ^ (-e).toNat) ≤
    (if e ≥ 0 then (w + 1) * 10 ^ e.toNat else w + 1) * (if trueExp ≥ 0 then 1 else 10 ^ (-trueExp).toNat) := by
  by_cases h1 : e ≥ 0 <;> by_cases h2 : trueExp ≥ 0 <;> simp only [h1, h2, ↓reduceIte, Nat.mul_one]
  · have hp : e.toNat = dropped + trueExp.toNat := by omega
    rw [hp, Nat.pow_add, ← Nat.mul_assoc, ← Nat.mul_assoc]
    exact ⟨Nat.mul_le_mul_right _ hlo, Nat.mul_le_mul_right _ (Nat.le_of_lt hhi)⟩
  · have hp : e.toNat + (-trueExp).toNat = dropped := by omega
    rw [Nat.mul_assoc, ← Nat.pow_add, Nat.mul_assoc, ← Nat.pow_add, hp]
    exact ⟨hlo, Nat.le_of_lt hhi⟩
  · omega
  · have hp : (-trueExp).toNat = dropped + (-e).toNat := by omega
    rw [hp, Nat.pow_add, ← Nat.mul_assoc, ← Nat.mul_assoc]
    exact ⟨Nat.mul_le_mul_right _ hlo, Nat.mul_le_mul_right _ (Nat.le_of_lt hhi)⟩

private theorem pureFloatParseFromNum_decFloatLit {lit : DecFloatLit} (hV : lit.Valid)
    {num : PureNumber} (hpn : pureParseNumber lit.unsignedBytes = some num) :
    pureFloatParseFromNum lit.unsignedBytes num = decToF64 false lit.sig lit.decExp := by
  have ⟨num', hpn', hnonmany, hmany⟩ := pureParseNumber_decFloatLit hV
  have hnum_eq : num = num' := Option.some.inj (hpn.symm.trans hpn')
  subst hnum_eq
  let satExp : Bool :=
    match lit.exp with
    | none => false
    | some e => decide (decDigitsVal e.digits ≥ 0x10000)
  let expNeg : Bool :=
    match lit.exp with
    | none => false
    | some e => e.sign == .minus
  have hdec_fallback : pureDecimalToF64 (pureParseDecimalSeq lit.unsignedBytes) =
      decToF64 false lit.sig lit.decExp := pureDecimalToF64_sound hV
  have hlog_sig_le_of_sat : satExp = true → log10 lit.sig ≤ 60000 := by
    intro hse
    have hlen60 : (lit.intDs ++ lit.fracDs).length ≤ 60000 := by
      cases hexp : lit.exp with
      | none => simp [satExp, hexp] at hse
      | some e =>
        simp only [satExp, hexp] at hse
        have hge : decDigitsVal e.digits ≥ 0x10000 := of_decide_eq_true hse
        have ⟨_, _, hsatLen⟩ := hV.exp_valid e hexp
        rw [List.length_append]; exact hsatLen hge
    have h1 := decDigitsVal_lt_pow10 (ds := lit.intDs ++ lit.fracDs)
      (fun d hd => (List.mem_append.mp hd).elim (hV.int_lt10 d) (hV.frac_lt10 d))
    have hsig_lt : lit.sig < 10 ^ 60000 :=
      Nat.lt_of_lt_of_le h1 (@Nat.pow_le_pow_right 10 (by decide) _ 60000 hlen60)
    have := log10_lt_of_lt_pow10 hsig_lt (by decide); omega
  -- Helper for Lemire branch
  have hlemire_ok : ∀ (w : Nat) (e : Int), w < 2 ^ 64 →
      num.mantissa.toNat = w → num.exponent.toInt = e →
      (if num.manyDigits && !(pureComputeFloat e w).2.msb then
         let r2 := pureComputeFloat e (num.mantissa + 1#64).toNat
         if pureComputeFloat e w == r2 then packLemireResult (pureComputeFloat e w)
         else pureDecimalToF64 (pureParseDecimalSeq lit.unsignedBytes)
       else if !(pureComputeFloat e w).2.msb then packLemireResult (pureComputeFloat e w)
       else pureDecimalToF64 (pureParseDecimalSeq lit.unsignedBytes)) =
      decToF64 false lit.sig lit.decExp := by
    intro w e hw hwm hwe
    cases hm : num.manyDigits with
    | false =>
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have ⟨hmant, hsig19, hunsat, hsat⟩ := hnonmany hm
      have hw_sig : w = lit.sig := by omega
      cases hmsb : (pureComputeFloat e w).2.msb with
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hdec_fallback]
      | false =>
        simp only [Bool.not_false, ↓reduceIte]
        rw [pureComputeFloat_sound hw hmsb, hw_sig]
        cases hse : satExp with
        | false => rw [← hwe, hunsat hse]
        | true =>
          have hsat' := hsat hse
          cases hen : expNeg with
          | true =>
            dsimp only [expNeg] at hen
            rw [hen] at hsat'
            simp only [↓reduceIte] at hsat'
            have hlog19 : log10 lit.sig < 19 := log10_lt_of_lt_pow10 hsig19 (by decide)
            rw [decToF64_underflow_of_small (by omega), decToF64_underflow_of_small (by omega)]
          | false =>
            dsimp only [expNeg] at hen
            rw [hen] at hsat'
            simp only [Bool.false_eq_true, ↓reduceIte] at hsat'
            by_cases hs0 : lit.sig = 0
            · rw [hs0]; simp [decToF64_zero]
            · rw [decToF64_overflow_of_exp_ge (by omega) (by omega),
                  decToF64_overflow_of_exp_ge (by omega) (by omega)]
    | true =>
      have ⟨hlo18, hhi19, hsig_pos, hunsat, hsat⟩ := hmany hm
      have hw1 : 0 < w := by omega
      have hw2 : w + 1 < 2 ^ 64 := by
        have : (10 ^ 19 : Nat) + 1 < 2 ^ 64 := by decide
        omega
      have hplus1 : (num.mantissa + 1#64).toNat = w + 1 := by
        rw [BitVec.toNat_add, hwm]
        simp [Nat.mod_eq_of_lt hw2]
      simp only [Bool.true_and, hplus1]
      cases hmsb : (pureComputeFloat e w).2.msb with
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hdec_fallback]
      | false =>
        simp only [Bool.not_false, ↓reduceIte]
        by_cases hsame : (pureComputeFloat e w == pureComputeFloat e (w + 1)) = true
        · simp only [hsame, ↓reduceIte]
          have hsame_eq : pureComputeFloat e (w + 1) = pureComputeFloat e w :=
            (beq_iff_eq.mp hsame).symm
          cases hse : satExp with
          | false =>
            obtain ⟨dropped, _, hexp_eq, hlo_s, hhi_s⟩ := hunsat hse
            have hsand := lemire_sandwich_scale (by omega : e = lit.decExp + (dropped : Int))
              (by omega) (by omega)
            rw [hwm] at hsand
            exact pureComputeFloat_sandwich hw1 hw2 hsig_pos hmsb hsame_eq hsand.1 hsand.2
          | true =>
            have hsat' := hsat hse
            rw [pureComputeFloat_sound hw hmsb]
            cases hen : expNeg with
            | true =>
              dsimp only [expNeg] at hen
              rw [hen] at hsat'
              simp only [↓reduceIte] at hsat'
              have hlog_w : log10 w < 19 := log10_lt_of_lt_pow10 (by omega : w < 10 ^ 19) (by decide)
              have hlog_sig_le : log10 lit.sig ≤ 60000 := hlog_sig_le_of_sat hse
              rw [decToF64_underflow_of_small (by omega), decToF64_underflow_of_small (by omega)]
            | false =>
              dsimp only [expNeg] at hen
              rw [hen] at hsat'
              simp only [Bool.false_eq_true, ↓reduceIte] at hsat'
              rw [decToF64_overflow_of_exp_ge hw1 (by omega),
                  decToF64_overflow_of_exp_ge hsig_pos (by omega)]
        · simp only [hsame, Bool.false_eq_true, ↓reduceIte, hdec_fallback]
  unfold pureFloatParseFromNum
  dsimp only
  split
  · next hfast =>
    rcases hfast with ⟨he_lo, he_hi, hm_le53, hnotmany⟩
    have hm_false : num.manyDigits = false := by
      cases h : num.manyDigits <;> simp [h] at hnotmany ⊢
    have ⟨hmant, _hsig19, hunsat, hsat⟩ := hnonmany hm_false
    -- Since `-22 ≤ num.exponent.toInt ≤ 37`, `satExp` MUST be `false`!
    have hsat_false : satExp = false := by
      cases hse : satExp with
      | false => rfl
      | true =>
        have hsat' := hsat hse
        cases hen : expNeg <;> (dsimp only [expNeg] at hen; rw [hen] at hsat'; simp at hsat'; omega)
    have hexp_eq : num.exponent.toInt = lit.decExp := hunsat hsat_false
    have hmant_bv : num.mantissa = BitVec.ofNat 64 lit.sig := by
      apply BitVec.eq_of_toNat_eq
      have h53_64 : 2 ^ 53 < 2 ^ 64 := by decide
      rw [hmant, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hsig_le53 : lit.sig ≤ 2 ^ 53 := by omega
    by_cases he22 : num.exponent.toInt ≤ 22
    · simp only [he22, ↓reduceIte]
      by_cases he0 : num.exponent.toInt < 0
      · simp only [he0, ↓reduceIte]
        rw [hmant_bv, fastPath_div_eq_decToF64 hsig_le53 (by omega)]
        rw [show -((-num.exponent.toInt).toNat : Int) = lit.decExp by omega]
      · simp only [he0, ↓reduceIte]
        rw [hmant_bv, fastPath_mul_eq_decToF64 hsig_le53 (by omega)]
        rw [show (num.exponent.toInt.toNat : Int) = lit.decExp by omega]
    · simp only [he22, ↓reduceIte]
      let k := (num.exponent.toInt - 22).toNat
      have hk15 : k ≤ 15 := by omega
      have hintPow : (intPow10 k).toNat = 10 ^ k := by
        unfold intPow10
        have h10_15 : 10 ^ k ≤ 10 ^ 15 := Nat.pow_le_pow_right (by decide) hk15
        have h15_64 : 10 ^ 15 < 2 ^ 64 := by decide
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      by_cases hprod : num.mantissa.toNat * (intPow10 k).toNat ≤ 2 ^ 53
      · dsimp only [k] at hprod
        simp only [hprod, ↓reduceIte]
        rw [hmant, hintPow] at hprod ⊢
        rw [fastPath_oneE22_eq_decToF64 (by omega) he_hi hprod, hexp_eq]
      · dsimp only [k] at hprod
        simp only [hprod, ↓reduceIte]
        cases hmsb : (pureComputeFloat num.exponent.toInt num.mantissa.toNat).2.msb with
        | true => simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hdec_fallback]
        | false =>
          simp only [Bool.not_false, ↓reduceIte]
          rw [pureComputeFloat_sound num.mantissa.isLt hmsb, hmant, hexp_eq]
  · next _hfast =>
    exact hlemire_ok num.mantissa.toNat num.exponent.toInt num.mantissa.isLt rfl rfl

/-- End-to-end semantic soundness theorem: on every valid decimal float literal `lit`
    `pureFloatParseModel lit.bytes` agrees bit-for-bit with
    `decToF64 lit.isNeg lit.sig lit.decExp`. -/
theorem pureFloatParseModel_decFloatLit {lit : DecFloatLit} (hV : lit.Valid) :
    pureFloatParseModel lit.bytes = some (decToF64 lit.isNeg lit.sig lit.decExp) := by
  have ⟨num, hpn, _, _⟩ := pureParseNumber_decFloatLit hV
  have hfrom := pureFloatParseFromNum_decFloatLit hV hpn
  rcases lit.unsignedBytes_head_ne_sign hV with ⟨b0, utail, hutail, hne_m, hne_p⟩
  have hdig_ne_pm : (b0 == 0x2d#8) = false ∧ (b0 == 0x2b#8) = false :=
    ⟨beq_false_of_ne hne_m, beq_false_of_ne hne_p⟩
  rw [lit.bytes_eq_sign_append_unsigned]
  cases hsign : lit.sign with
  | none =>
    simp only [SignChar.bytes, List.nil_append, DecFloatLit.isNeg, hsign]
    rw [hutail] at hpn hfrom ⊢
    unfold pureFloatParseModel
    simp only [hdig_ne_pm.1, hdig_ne_pm.2, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      hpn, Option.map_some, hfrom]
    rfl
  | plus =>
    simp only [SignChar.bytes, List.cons_append, List.nil_append, DecFloatLit.isNeg, hsign]
    unfold pureFloatParseModel
    have hne_nil : lit.unsignedBytes.isEmpty = false := by rw [hutail]; rfl
    simp only [show (0x2b#8 == 0x2d#8) = false by decide,
      show (0x2b#8 == 0x2b#8) = true by decide, Bool.false_or, ↓reduceIte, hne_nil,
      Bool.false_eq_true, hpn, Option.map_some, hfrom]
    rfl
  | minus =>
    simp only [SignChar.bytes, List.cons_append, List.nil_append, DecFloatLit.isNeg, hsign,
      beq_self_eq_true]
    unfold pureFloatParseModel
    have hne_nil : lit.unsignedBytes.isEmpty = false := by rw [hutail]; rfl
    simp only [show (0x2d#8 == 0x2d#8) = true by decide, Bool.true_or, ↓reduceIte, hne_nil,
      Bool.false_eq_true, hpn, Option.map_some, hfrom]
    rw [decToF64_neg_eq_fpNeg true lit.sig lit.decExp]
    rfl

/-! ## 5. Special Float Literals (`±inf`, `±infinity`, `±nan`) & Empty/Sign Rejects -/

theorem pureFloatParseModel_nil : pureFloatParseModel [] = none := rfl
theorem pureFloatParseModel_plus_only : pureFloatParseModel [0x2b#8] = none := by decide
theorem pureFloatParseModel_minus_only : pureFloatParseModel [0x2d#8] = none := by decide

theorem pureFloatParseModel_inf :
    pureFloatParseModel [0x69#8, 0x6e#8, 0x66#8] = some f64PosInf := by decide

theorem pureFloatParseModel_pos_inf :
    pureFloatParseModel [0x2b#8, 0x69#8, 0x6e#8, 0x66#8] = some f64PosInf := by decide

theorem pureFloatParseModel_neg_inf :
    pureFloatParseModel [0x2d#8, 0x69#8, 0x6e#8, 0x66#8] = some f64NegInf := by decide

theorem pureFloatParseModel_infinity :
    pureFloatParseModel [0x69#8, 0x6e#8, 0x66#8, 0x69#8, 0x6e#8, 0x69#8, 0x74#8, 0x79#8] =
      some f64PosInf := by decide

theorem pureFloatParseModel_pos_infinity :
    pureFloatParseModel [0x2b#8, 0x69#8, 0x6e#8, 0x66#8, 0x69#8, 0x6e#8, 0x69#8, 0x74#8, 0x79#8] =
      some f64PosInf := by decide

theorem pureFloatParseModel_neg_infinity :
    pureFloatParseModel [0x2d#8, 0x69#8, 0x6e#8, 0x66#8, 0x69#8, 0x6e#8, 0x69#8, 0x74#8, 0x79#8] =
      some f64NegInf := by decide

theorem pureFloatParseModel_nan :
    pureFloatParseModel [0x6e#8, 0x61#8, 0x6e#8] = some f64CanonNaN := by decide

theorem pureFloatParseModel_pos_nan :
    pureFloatParseModel [0x2b#8, 0x6e#8, 0x61#8, 0x6e#8] = some f64CanonNaN := by decide

theorem pureFloatParseModel_neg_nan :
    pureFloatParseModel [0x2d#8, 0x6e#8, 0x61#8, 0x6e#8] = some (fpNeg64 f64CanonNaN) := by decide

theorem pureFpNeg64_f64PosInf : fpNeg64 f64PosInf = f64NegInf := by decide

theorem pureFpNeg64_f64CanonNaN : fpNeg64 f64CanonNaN = 0xfff8000000000000#64 := by decide

/-! ## 6. Regression Checks: Leading-Dot & Long (`> 4096` B) `DecFloatLit` Literals -/

private example :
    let lit : DecFloatLit :=
      { sign := .none, intDs := [], hasDot := true
        fracDs := List.replicate 15 0 ++ [1, 2, 3, 4, 5], exp := none }
    lit.Valid ∧
      pureFloatParseModel lit.bytes = some (decToF64 lit.isNeg lit.sig lit.decExp) := by
  intro lit
  have hV : lit.Valid :=
    { digits_ne := Or.inr (by simp [lit])
      int_lt10 := by simp [lit]
      frac_lt10 := by
        intro d hd
        simp only [lit, List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil,
          or_false] at hd
        rcases hd with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl | rfl <;> omega
      frac_nodot := by simp [lit]
      exp_valid := by simp [lit]
      len_le := by simp [lit, DecFloatLit.bytes, SignChar.bytes] }
  exact ⟨hV, pureFloatParseModel_decFloatLit hV⟩

private example :
    let lit : DecFloatLit :=
      { sign := .minus, intDs := [], hasDot := true
        fracDs := List.replicate 5000 0 ++ [1], exp := none }
    4096 < lit.bytes.length ∧ lit.Valid ∧
      pureFloatParseModel lit.bytes = some (decToF64 lit.isNeg lit.sig lit.decExp) := by
  intro lit
  have hlen : lit.bytes.length = 5003 := by
    simp only [lit, DecFloatLit.bytes, SignChar.bytes, ↓reduceIte, List.map_nil,
      List.append_nil, List.length_append, List.length_cons, List.length_nil, List.length_map,
      List.length_replicate]
  have hV : lit.Valid :=
    { digits_ne := Or.inr (by
        intro h
        have := congrArg List.length h
        simp only [lit, List.length_append, List.length_replicate, List.length_cons,
          List.length_nil] at this
        omega)
      int_lt10 := by intro d hd; simp only [lit, List.not_mem_nil] at hd
      frac_lt10 := by
        intro d hd
        simp only [lit, List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil,
          or_false] at hd
        rcases hd with ⟨_, rfl⟩ | rfl <;> omega
      frac_nodot := by intro h; simp only [lit, Bool.true_eq_false] at h
      exp_valid := by intro e h; simp only [lit, reduceCtorEq] at h
      len_le := by omega }
  exact ⟨by omega, hV, pureFloatParseModel_decFloatLit hV⟩

end VerifiedLibraries.RustStd.Pure.Float.Dec2Flt

end
