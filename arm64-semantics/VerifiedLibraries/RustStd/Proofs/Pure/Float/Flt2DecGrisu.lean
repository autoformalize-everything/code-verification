/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Pure.Float.Float64

/-!
# Pure Rust `flt2dec` Decoder & Grisu3 Shortest-Decimal Mirror (`Flt2DecGrisu`)

Pure, machine-independent mathematical mirror and soundness proof for:
- `core::num::imp::flt2dec::decoder::decode` (`decodeF64`, `Decoded`, `FullDecoded`)
- `core::num::imp::diy_float::Fp` (`DiyFp`)
- `core::num::imp::flt2dec::strategy::grisu::format_shortest_opt` (`grisuShortest`),
  including the exact 81-entry `CACHED_POW10` table (`grisuCachedPow10`).

Headline theorem `grisuShortest_sound`: whenever `grisuShortest` succeeds on a decoded
finite non-zero `f64`, its digit list is non-empty, consists of base-10 digits `< 10`,
has leading digit `≥ 1`, length `≤ 17`, exponent `exp ≤ 309`, `ds.length - exp ≤ 324`,
lands strictly inside the `Decoded` halfway rounding interval, and satisfies
`ds.length ≤ exp` for exact integer `f64` values.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048

public section

namespace VerifiedLibraries.RustStd.Pure.Float

/-! ## 1. `flt2dec::decoder` Mirror & Halfway-Interval Predicate -/

/-- Pure mirror of `core::num::imp::flt2dec::decoder::Decoded`. -/
structure Decoded where
  mant : Nat
  minus : Nat
  plus : Nat
  exp : Int
  inclusive : Bool
  deriving DecidableEq, Repr

/-- Pure mirror of `core::num::imp::flt2dec::decoder::FullDecoded`. -/
inductive FullDecoded where
  | nan
  | infinite
  | zero
  | finite (d : Decoded)
  deriving DecidableEq, Repr

/-- Pure mirror of `core::num::imp::flt2dec::decoder::decode` for `f64`.
    For subnormals, Rust's `FloatExt::integer_decode` shifts `frac` left by 1,
    making `mant` even and `inclusive = true`. -/
@[expose] def decodeF64 (bits : BitVec 64) : Bool × FullDecoded :=
  let sign := bits.msb
  let expField := ((bits >>> 52) &&& 0x7ff#64).toNat
  let frac := (bits &&& 0x000f_ffff_ffff_ffff#64).toNat
  if expField == 0x7ff then
    if frac == 0 then (sign, .infinite) else (sign, .nan)
  else if expField == 0 then
    if frac == 0 then (sign, .zero)
    else
      (sign, .finite {
        mant := frac * 2
        minus := 1
        plus := 1
        exp := -1075
        inclusive := true
      })
  else
    let mant0 := 2 ^ 52 + frac
    let exp0 : Int := (expField : Int) - 1075
    let even := mant0 % 2 == 0
    if frac == 0 then
      (sign, .finite {
        mant := mant0 * 4
        minus := 1
        plus := 2
        exp := exp0 - 2
        inclusive := even
      })
    else
      (sign, .finite {
        mant := mant0 * 2
        minus := 1
        plus := 1
        exp := exp0 - 1
        inclusive := even
      })

/-- Exact integer test matching `self % 1.0 == 0.0` on non-zero non-NaN `f64` values
    (returns `false` for `±inf`, `NaN`, subnormals, and non-integer finite normals). -/
@[expose] def isExactIntF64 (bits : BitVec 64) : Bool :=
  let expField := ((bits >>> 52) &&& 0x7ff#64).toNat
  let frac := (bits &&& 0x000f_ffff_ffff_ffff#64).toNat
  if expField < 1023 || expField == 0x7ff then false
  else if expField ≥ 1075 then true
  else frac % (2 ^ (1075 - expField)) == 0

/-- Cross-multiplied membership of `m * 10^e10` in the decoded halfway interval
    `((d.mant - d.minus) * 2^d.exp, (d.mant + d.plus) * 2^d.exp)` (strict when `strict = true`,
    closed when `strict = false`). -/
@[expose] def InDecodedInterval (d : Decoded) (strict : Bool) (m : Nat) (e10 : Int) : Prop :=
  let lhs2 : Nat := if d.exp ≥ 0 then 2 ^ d.exp.toNat else 1
  let rhs2 : Nat := if d.exp ≥ 0 then 1 else 2 ^ (-d.exp).toNat
  let num10 : Nat := if e10 ≥ 0 then m * 10 ^ e10.toNat else m
  let den10 : Nat := if e10 ≥ 0 then 1 else 10 ^ (-e10).toNat
  let lo := (d.mant - d.minus) * lhs2 * den10
  let mid := num10 * rhs2
  let hi := (d.mant + d.plus) * lhs2 * den10
  if strict then lo < mid ∧ mid < hi else lo ≤ mid ∧ mid ≤ hi

theorem inDecodedInterval_weaken {d : Decoded} {m : Nat} {e10 : Int}
    (h : InDecodedInterval d true m e10) : InDecodedInterval d false m e10 := by
  simp only [InDecodedInterval, ite_true] at h
  simp only [InDecodedInterval]
  exact ⟨Nat.le_of_lt h.1, Nat.le_of_lt h.2⟩

/-! ## 2. `diy_float::Fp` & Grisu3 Definitions -/

/-- Pure mirror of `core::num::imp::diy_float::Fp`. -/
structure DiyFp where
  f : Nat
  e : Int
  deriving DecidableEq, Repr

/-- Number of leading zero bits in a 64-bit unsigned integer `n` (`64` when `n = 0`). -/
@[expose] def leadingZeros64 (n : Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, acc => acc
    | k + 1, acc =>
      if n ≥ 2 ^ k then acc else go k (acc + 1)
  go 64 0

/-- Pure mirror of `Fp::mul` (rounded 64x64→64 multiplication). -/
@[expose] def DiyFp.mul (a b : DiyFp) : DiyFp :=
  let prod := a.f * b.f
  let hi := prod / 2 ^ 64
  let lo := prod % 2 ^ 64
  { f := hi + lo / 2 ^ 63, e := a.e + b.e + 64 }

/-- Pure mirror of `Fp::normalize`. -/
@[expose] def DiyFp.normalize (a : DiyFp) : DiyFp :=
  let lz := leadingZeros64 a.f
  { f := a.f * 2 ^ lz, e := a.e - (lz : Int) }

/-- Pure mirror of `Fp::normalize_to`. -/
@[expose] def DiyFp.normalizeTo (a : DiyFp) (e : Int) : DiyFp :=
  let edelta := (a.e - e).toNat
  { f := a.f * 2 ^ edelta, e := e }

/-- Exact 81-entry `CACHED_POW10` table from `core::num::imp::flt2dec::strategy::grisu`. -/
@[expose] def grisuCachedPow10 : Array (Nat × Int × Int) := #[
  (0xe61acf033d1a45df, -1087, -308),
  (0xab70fe17c79ac6ca, -1060, -300),
  (0xff77b1fcbebcdc4f, -1034, -292),
  (0xbe5691ef416bd60c, -1007, -284),
  (0x8dd01fad907ffc3c, -980, -276),
  (0xd3515c2831559a83, -954, -268),
  (0x9d71ac8fada6c9b5, -927, -260),
  (0xea9c227723ee8bcb, -901, -252),
  (0xaecc49914078536d, -874, -244),
  (0x823c12795db6ce57, -847, -236),
  (0xc21094364dfb5637, -821, -228),
  (0x9096ea6f3848984f, -794, -220),
  (0xd77485cb25823ac7, -768, -212),
  (0xa086cfcd97bf97f4, -741, -204),
  (0xef340a98172aace5, -715, -196),
  (0xb23867fb2a35b28e, -688, -188),
  (0x84c8d4dfd2c63f3b, -661, -180),
  (0xc5dd44271ad3cdba, -635, -172),
  (0x936b9fcebb25c996, -608, -164),
  (0xdbac6c247d62a584, -582, -156),
  (0xa3ab66580d5fdaf6, -555, -148),
  (0xf3e2f893dec3f126, -529, -140),
  (0xb5b5ada8aaff80b8, -502, -132),
  (0x87625f056c7c4a8b, -475, -124),
  (0xc9bcff6034c13053, -449, -116),
  (0x964e858c91ba2655, -422, -108),
  (0xdff9772470297ebd, -396, -100),
  (0xa6dfbd9fb8e5b88f, -369, -92),
  (0xf8a95fcf88747d94, -343, -84),
  (0xb94470938fa89bcf, -316, -76),
  (0x8a08f0f8bf0f156b, -289, -68),
  (0xcdb02555653131b6, -263, -60),
  (0x993fe2c6d07b7fac, -236, -52),
  (0xe45c10c42a2b3b06, -210, -44),
  (0xaa242499697392d3, -183, -36),
  (0xfd87b5f28300ca0e, -157, -28),
  (0xbce5086492111aeb, -130, -20),
  (0x8cbccc096f5088cc, -103, -12),
  (0xd1b71758e219652c, -77, -4),
  (0x9c40000000000000, -50, 4),
  (0xe8d4a51000000000, -24, 12),
  (0xad78ebc5ac620000, 3, 20),
  (0x813f3978f8940984, 30, 28),
  (0xc097ce7bc90715b3, 56, 36),
  (0x8f7e32ce7bea5c70, 83, 44),
  (0xd5d238a4abe98068, 109, 52),
  (0x9f4f2726179a2245, 136, 60),
  (0xed63a231d4c4fb27, 162, 68),
  (0xb0de65388cc8ada8, 189, 76),
  (0x83c7088e1aab65db, 216, 84),
  (0xc45d1df942711d9a, 242, 92),
  (0x924d692ca61be758, 269, 100),
  (0xda01ee641a708dea, 295, 108),
  (0xa26da3999aef774a, 322, 116),
  (0xf209787bb47d6b85, 348, 124),
  (0xb454e4a179dd1877, 375, 132),
  (0x865b86925b9bc5c2, 402, 140),
  (0xc83553c5c8965d3d, 428, 148),
  (0x952ab45cfa97a0b3, 455, 156),
  (0xde469fbd99a05fe3, 481, 164),
  (0xa59bc234db398c25, 508, 172),
  (0xf6c69a72a3989f5c, 534, 180),
  (0xb7dcbf5354e9bece, 561, 188),
  (0x88fcf317f22241e2, 588, 196),
  (0xcc20ce9bd35c78a5, 614, 204),
  (0x98165af37b2153df, 641, 212),
  (0xe2a0b5dc971f303a, 667, 220),
  (0xa8d9d1535ce3b396, 694, 228),
  (0xfb9b7cd9a4a7443c, 720, 236),
  (0xbb764c4ca7a44410, 747, 244),
  (0x8bab8eefb6409c1a, 774, 252),
  (0xd01fef10a657842c, 800, 260),
  (0x9b10a4e5e9913129, 827, 268),
  (0xe7109bfba19c0c9d, 853, 276),
  (0xac2820d9623bf429, 880, 284),
  (0x80444b5e7aa7cf85, 907, 292),
  (0xbf21e44003acdd2d, 933, 300),
  (0x8e679c2f5e44ff8f, 960, 308),
  (0xd433179d9c8cb841, 986, 316),
  (0x9e19db92b4e31ba9, 1013, 324),
  (0xeb96bf6ebadf77d9, 1039, 332)
]

/-- Pure mirror of `grisu::cached_power`. -/
@[expose] def grisuCachedPower (_alpha gamma : Int) : Int × DiyFp :=
  let idx := ((gamma - (-1087)) * 80 / 2126).toNat
  let (f, e, k) := grisuCachedPow10[idx]!
  (k, { f := f, e := e })

/-- Pure mirror of `grisu::max_pow10_no_more_than`. -/
@[expose] def maxPow10NoMoreThan (x : Nat) : Nat × Nat :=
  if x < 10000 then
    if x < 100 then
      if x < 10 then (0, 1) else (1, 10)
    else
      if x < 1000 then (2, 100) else (3, 1000)
  else
    if x < 1000000 then
      if x < 100000 then (4, 10000) else (5, 100000)
    else if x < 100000000 then
      if x < 10000000 then (6, 1000000) else (7, 10000000)
    else
      if x < 1000000000 then (8, 100000000) else (9, 1000000000)

/-- Inner rounding loop of `grisu::round_and_weed` (operates on `last` digit + `plus1w`). -/
@[expose] def grisuRoundLoop (threshold plus1vUp tenKappa : Nat) :
    Nat → Nat → Nat × Nat
  | 0, plus1w => (0, plus1w)
  | last + 1, plus1w =>
    if plus1w < plus1vUp ∧
       threshold - plus1w ≥ tenKappa ∧
       (plus1w + tenKappa < plus1vUp ∨
        plus1vUp - plus1w ≥ plus1w + tenKappa - plus1vUp) then
      grisuRoundLoop threshold plus1vUp tenKappa last (plus1w + tenKappa)
    else
      (last + 1, plus1w)

/-- Pure mirror of `grisu::round_and_weed`. `revInit` stores digits before the last digit
    in reverse order; `last` is the last generated digit. -/
@[expose] def grisuRoundAndWeed (revInit : List Nat) (last : Nat) (exp : Int)
    (remainder threshold plus1v tenKappa ulp : Nat) : Option (List Nat × Int) :=
  let plus1vDown := plus1v + ulp
  let plus1vUp := plus1v - ulp
  let (last', plus1w) := grisuRoundLoop threshold plus1vUp tenKappa last remainder
  if plus1w < plus1vDown ∧
     threshold - plus1w ≥ tenKappa ∧
     (plus1w + tenKappa < plus1vDown ∨
      plus1vDown - plus1w ≥ plus1w + tenKappa - plus1vDown) then
    none
  else if 2 * ulp ≤ plus1w ∧ plus1w + 4 * ulp ≤ threshold then
    some ((last' :: revInit).reverse, exp)
  else
    none

/-- Integral digit-generation loop of `grisu::format_shortest_opt`.
    Returns `.inl optRes` on early exit, or `.inr revDigits` to continue into the
    fractional loop. -/
@[expose] def grisuIntLoop (exp : Int) (e plus1frac delta1 plus1v : Nat) :
    Nat → Nat → List Nat → Sum (Option (List Nat × Int)) (List Nat)
  | 0, remainder, rev =>
    let q := remainder
    let plus1rem := plus1frac
    if plus1rem < delta1 then
      .inl (grisuRoundAndWeed rev q exp plus1rem delta1 plus1v (2 ^ e) 1)
    else
      .inr (q :: rev)
  | kappa + 1, remainder, rev =>
    let tenKappa := 10 ^ (kappa + 1)
    let q := remainder / tenKappa
    let r := remainder % tenKappa
    let plus1rem := r * 2 ^ e + plus1frac
    if plus1rem < delta1 then
      .inl (grisuRoundAndWeed rev q exp plus1rem delta1 plus1v (tenKappa * 2 ^ e) 1)
    else
      grisuIntLoop exp e plus1frac delta1 plus1v kappa r (q :: rev)

/-- Fractional digit-generation loop of `grisu::format_shortest_opt`.
    Fuel `20` strictly exceeds the provable maximum of `16` fractional digits. -/
@[expose] def grisuFracLoop (exp : Int) (e plus1vBase : Nat) :
    Nat → Nat → Nat → Nat → List Nat → Option (List Nat × Int)
  | 0, _, _, _, _ => none
  | fuel + 1, remainder, threshold, ulp, rev =>
    let rem10 := remainder * 10
    let thr10 := threshold * 10
    let ulp10 := ulp * 10
    let q := rem10 / 2 ^ e
    let r := rem10 % 2 ^ e
    if r < thr10 then
      grisuRoundAndWeed rev q exp r thr10 (plus1vBase * ulp10) (2 ^ e) ulp10
    else
      grisuFracLoop exp e plus1vBase fuel r thr10 ulp10 (q :: rev)

/-- Pure mirror of `core::num::imp::flt2dec::strategy::grisu::format_shortest_opt`. -/
@[expose] def grisuShortest (d : Decoded) : Option (List Nat × Int) :=
  let plus0 := DiyFp.normalize { f := d.mant + d.plus, e := d.exp }
  let minus0 := DiyFp.normalizeTo { f := d.mant - d.minus, e := d.exp } plus0.e
  let v0 := DiyFp.normalizeTo { f := d.mant, e := d.exp } plus0.e
  let (minusk, cached) := grisuCachedPower (-60 - plus0.e - 64) (-32 - plus0.e - 64)
  let plus := plus0.mul cached
  let minus := minus0.mul cached
  let v := v0.mul cached
  let plus1 := plus.f + 1
  let minus1 := minus.f - 1
  let e := (-plus.e).toNat
  let plus1int := plus1 / 2 ^ e
  let plus1frac := plus1 % 2 ^ e
  let (maxKappa, _) := maxPow10NoMoreThan plus1int
  let exp : Int := (maxKappa : Int) - minusk + 1
  let delta1 := plus1 - minus1
  let delta1frac := delta1 % 2 ^ e
  match grisuIntLoop exp e plus1frac delta1 (plus1 - v.f) maxKappa plus1int [] with
  | .inl res => res
  | .inr rev => grisuFracLoop exp e (plus1 - v.f) 20 plus1frac delta1frac 1 rev

/-! ## 3. Shared Arithmetic & `evalDigits` Helpers -/

theorem evalDigits_append_singleton (radix : Nat) (ds : List Nat) (d : Nat) :
    evalDigits radix (ds ++ [d]) = evalDigits radix ds * radix + d := by
  simp [evalDigits, List.foldl_append]

theorem evalDigits_ge_pow (ds : List Nat) (hne : ds ≠ []) (hhead : 1 ≤ ds.head!) :
    10 ^ (ds.length - 1) ≤ evalDigits 10 ds := by
  cases ds with
  | nil => contradiction
  | cons d rest =>
    dsimp only [List.head!] at hhead
    simp only [List.length_cons, Nat.add_sub_cancel, evalDigits, List.foldl_cons, Nat.zero_mul,
      Nat.zero_add]
    suffices ∀ (xs : List Nat) (acc : Nat), acc * 10 ^ xs.length ≤ xs.foldl (fun a x => a * 10 + x) acc by
      have h := this rest d
      have h1 : 1 * 10 ^ rest.length ≤ d * 10 ^ rest.length := Nat.mul_le_mul_right _ hhead
      omega
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.length_cons, List.foldl_cons]
      have h1 := ih (acc * 10 + x)
      have h2 : acc * 10 ^ (xs.length + 1) ≤ (acc * 10 + x) * 10 ^ xs.length := by
        rw [Nat.pow_succ, Nat.mul_comm (10 ^ xs.length) 10, ← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
      omega

private theorem pow_eq_mul_pow {b k m n : Nat} (h : k = m + n) : b ^ k = b ^ m * b ^ n := by
  subst h; exact Nat.pow_add b m n

private theorem pow_eq_pow_mul {b k m : Nat} (h : k = m + 1) : b ^ k = b ^ m * b := by
  subst h; exact Nat.pow_succ b m

theorem pow2_485_lt_pow10_146 : 2 ^ 485 < 10 ^ 146 := by
  have h : 2 ^ 242 * 2 ^ 243 < 10 ^ 73 * 10 ^ 73 := by decide
  rw [pow_eq_mul_pow (k := 485) (m := 242) (n := 243) rfl,
      pow_eq_mul_pow (k := 146) (m := 73) (n := 73) rfl]
  exact h

theorem pow2_1076_lt_pow10_324 : 2 ^ 1076 < 10 ^ 324 := by
  have h1 : 2 ^ 485 < 10 ^ 146 := pow2_485_lt_pow10_146
  have h2 : 2 ^ 106 < 10 ^ 32 := by decide
  have h3 : (2 ^ 485) * (2 ^ 485) * 2 ^ 106 < (10 ^ 146) * (10 ^ 146) * 10 ^ 32 :=
    Nat.mul_lt_mul'' (Nat.mul_lt_mul'' h1 h1) h2
  rw [pow_eq_mul_pow (k := 1076) (m := 970) (n := 106) rfl,
      pow_eq_mul_pow (k := 970) (m := 485) (n := 485) rfl,
      pow_eq_mul_pow (k := 324) (m := 292) (n := 32) rfl,
      pow_eq_mul_pow (k := 292) (m := 146) (n := 146) rfl]
  exact h3

theorem pow2_1024_lt_pow10_309 : 2 ^ 1024 < 10 ^ 309 := by
  have h1 : 2 ^ 485 < 10 ^ 146 := pow2_485_lt_pow10_146
  have h2 : 2 ^ 54 < 10 ^ 17 := by decide
  have h3 : (2 ^ 485) * (2 ^ 485) * 2 ^ 54 < (10 ^ 146) * (10 ^ 146) * 10 ^ 17 :=
    Nat.mul_lt_mul'' (Nat.mul_lt_mul'' h1 h1) h2
  rw [pow_eq_mul_pow (k := 1024) (m := 970) (n := 54) rfl,
      pow_eq_mul_pow (k := 970) (m := 485) (n := 485) rfl,
      pow_eq_mul_pow (k := 309) (m := 292) (n := 17) rfl,
      pow_eq_mul_pow (k := 292) (m := 146) (n := 146) rfl]
  exact h3

/-- Generic `exp ≤ 309` bound for any positive normalized digit list in a valid decoded interval. -/
theorem exp_le_309_of_inDecodedInterval {d : Decoded} {ds : List Nat} {exp : Int}
    (hhi_max :
      (d.mant + d.plus) * (if d.exp ≥ 0 then 2 ^ d.exp.toNat else 1) ≤
      (2 ^ 54 - 1) * 2 ^ 970 * (if d.exp ≥ 0 then 1 else 2 ^ (-d.exp).toNat))
    (hne : ds ≠ []) (hhead : 1 ≤ ds.head!)
    (hin : InDecodedInterval d false (evalDigits 10 ds) (exp - ds.length)) :
    exp ≤ 309 := by
  by_cases hle : exp ≤ 309
  · exact hle
  · exfalso
    have hge310 : exp ≥ 310 := by omega
    have hw := evalDigits_ge_pow ds hne hhead
    have hpow := pow2_1024_lt_pow10_309
    have hmax_lt : (2 ^ 54 - 1) * 2 ^ 970 < 2 ^ 1024 := by
      have h1 : (2 ^ 54 - 1) * 2 ^ 970 < 2 ^ 54 * 2 ^ 970 :=
        Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
      rw [pow_eq_mul_pow (k := 1024) (m := 54) (n := 970) rfl]
      exact h1
    have hmax_lt_10 : (2 ^ 54 - 1) * 2 ^ 970 < 10 ^ 309 := Nat.lt_trans hmax_lt hpow
    simp only [InDecodedInterval] at hin
    have hmid := hin.2
    generalize hlhs2 : (if d.exp ≥ 0 then 2 ^ d.exp.toNat else 1) = lhs2 at hhi_max hmid
    generalize hrhs2 : (if d.exp ≥ 0 then 1 else 2 ^ (-d.exp).toNat) = rhs2 at hhi_max hmid
    have hrhs2_pos : 0 < rhs2 := by
      rw [← hrhs2]; split
      · exact Nat.zero_lt_one
      · exact Nat.pow_pos (by omega)
    let den10 := if exp - ↑ds.length ≥ 0 then 1 else 10 ^ (-(exp - ↑ds.length)).toNat
    have hden_pos : 0 < den10 := by
      dsimp [den10]; split
      · exact Nat.zero_lt_one
      · exact Nat.pow_pos (by omega)
    have h1 : (if exp - ↑ds.length ≥ 0 then evalDigits 10 ds * 10 ^ (exp - ↑ds.length).toNat
        else evalDigits 10 ds) * rhs2 ≤ (2 ^ 54 - 1) * 2 ^ 970 * rhs2 * den10 :=
      Nat.le_trans hmid (Nat.mul_le_mul_right den10 hhi_max)
    have hlen : 1 ≤ ds.length := by cases ds with | nil => exact absurd rfl hne | cons _ _ => simp
    have h2 : 10 ^ 309 * den10 ≤
        (if exp - ↑ds.length ≥ 0 then evalDigits 10 ds * 10 ^ (exp - ↑ds.length).toNat
         else evalDigits 10 ds) := by
      dsimp only [den10]
      by_cases he : exp - ↑ds.length ≥ 0
      · simp only [he, ite_true, Nat.mul_one]
        have hsum : 309 ≤ (ds.length - 1) + (exp - ↑ds.length).toNat := by omega
        calc 10 ^ 309 ≤ 10 ^ ((ds.length - 1) + (exp - ↑ds.length).toNat) :=
              Nat.pow_le_pow_right (by omega) hsum
          _ = 10 ^ (ds.length - 1) * 10 ^ (exp - ↑ds.length).toNat := Nat.pow_add _ _ _
          _ ≤ evalDigits 10 ds * 10 ^ (exp - ↑ds.length).toNat := Nat.mul_le_mul_right _ hw
      · simp only [he, ite_false]
        have hsum : 309 + (-(exp - ↑ds.length)).toNat ≤ ds.length - 1 := by omega
        calc 10 ^ 309 * 10 ^ (-(exp - ↑ds.length)).toNat
            = 10 ^ (309 + (-(exp - ↑ds.length)).toNat) := (Nat.pow_add _ _ _).symm
          _ ≤ 10 ^ (ds.length - 1) := Nat.pow_le_pow_right (by omega) hsum
          _ ≤ evalDigits 10 ds := hw
    have h3 : (2 ^ 54 - 1) * 2 ^ 970 * (rhs2 * den10) < 10 ^ 309 * (rhs2 * den10) :=
      Nat.mul_lt_mul_of_pos_right hmax_lt_10 (Nat.mul_pos hrhs2_pos hden_pos)
    have h4 := Nat.mul_le_mul_right rhs2 h2
    have ha : 10 ^ 309 * (rhs2 * den10) = 10 ^ 309 * den10 * rhs2 := by
      rw [Nat.mul_comm rhs2, ← Nat.mul_assoc]
    have hb : (2 ^ 54 - 1) * 2 ^ 970 * (rhs2 * den10) = (2 ^ 54 - 1) * 2 ^ 970 * rhs2 * den10 := by
      rw [← Nat.mul_assoc]
    rw [ha, hb] at h3
    exact Nat.not_lt_of_ge (Nat.le_trans h4 h1) h3

/-! ## 4. Structural Invariants of `decodeF64` -/

/-- Structural invariants satisfied by every finite non-zero `f64` decoded by `decodeF64`. -/
structure DecodedValid (d : Decoded) : Prop where
  hmant_ge : 2 ≤ d.mant
  hminus_eq : d.minus = 1
  hplus_bounds : d.plus = 1 ∨ d.plus = 2
  hhi_lt : d.mant + d.plus ≤ 2 ^ 54 + 2
  h3x : d.mant + d.plus ≤ 3 * (d.mant - d.minus)
  hratio : d.mant + d.plus + 1 ≤ (d.plus + d.minus) * 2 ^ 53
  hexp_lo : -1076 ≤ d.exp
  hexp_hi : d.exp ≤ 970
  hgap_lo :
    (d.plus + d.minus) * (if d.exp ≥ 0 then 2 ^ d.exp.toNat else 1) * 2 ^ 1076 ≥
    3 * (if d.exp ≥ 0 then 1 else 2 ^ (-d.exp).toNat)
  hhi_max :
    (d.mant + d.plus) * (if d.exp ≥ 0 then 2 ^ d.exp.toNat else 1) ≤
    (2 ^ 54 - 1) * 2 ^ 970 * (if d.exp ≥ 0 then 1 else 2 ^ (-d.exp).toNat)

theorem decodeF64_valid {bits : BitVec 64} {sign : Bool} {d : Decoded}
    (hdec : decodeF64 bits = (sign, .finite d)) :
    DecodedValid d := by
  unfold decodeF64 at hdec
  generalize hexpF : ((bits >>> 52) &&& 0x7ff#64).toNat = expField at hdec
  generalize hfracF : (bits &&& 0x000f_ffff_ffff_ffff#64).toNat = frac at hdec
  have hexpLe : expField ≤ 2047 := by
    rw [← hexpF, BitVec.toNat_and]
    exact Nat.and_le_right
  have hfracLt : frac < 2 ^ 52 := by
    rw [← hfracF, BitVec.toNat_and]
    have h2 : (bits.toNat &&& (0x000f_ffff_ffff_ffff#64).toNat) ≤ (0x000f_ffff_ffff_ffff#64).toNat :=
      Nat.and_le_right
    have h3 : (0x000f_ffff_ffff_ffff#64).toNat = 2 ^ 52 - 1 := by decide
    omega
  by_cases h7ff : expField == 0x7ff
  · simp only [h7ff, ite_true] at hdec
    split at hdec <;> cases hdec
  · simp only [h7ff] at hdec
    have hexpLt : expField < 2047 := by
      have : expField ≠ 2047 := by simpa using h7ff
      omega
    by_cases h0 : expField == 0
    · simp only [h0, ite_true] at hdec
      by_cases hf0 : frac == 0
      · simp only [hf0, ite_true] at hdec; cases hdec
      · simp only [hf0] at hdec
        have hfp : 1 ≤ frac := by
          have : frac ≠ 0 := by simpa using hf0
          omega
        cases hdec
        refine ⟨by dsimp only; omega, rfl, Or.inl rfl, by dsimp only; omega, by dsimp only; omega,
          by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, ?_, ?_⟩
        · dsimp only
          simp only [show ¬((-1075 : Int) ≥ 0) by omega, ite_false,
            show (-(-1075 : Int)).toNat = 1075 by omega]
          rw [Nat.mul_one, pow_eq_pow_mul (k := 1076) (m := 1075) rfl]
          have : 2 * (2 ^ 1075 * 2) = 4 * 2 ^ 1075 := by rw [Nat.mul_comm (2 ^ 1075) 2, ← Nat.mul_assoc]
          rw [this]
          exact Nat.mul_le_mul_right _ (by omega)
        · dsimp only
          simp only [show ¬((-1075 : Int) ≥ 0) by omega, ite_false,
            show (-(-1075 : Int)).toNat = 1075 by omega]
          have h1 : 1 ≤ 2 ^ 970 := Nat.one_le_pow _ _ (by omega)
          have h2 : 1 ≤ 2 ^ 1075 := Nat.one_le_pow _ _ (by omega)
          have h3 : frac * 2 + 1 ≤ 2 ^ 54 - 1 := by omega
          have h4 : (2 ^ 54 - 1) * 1 ≤ (2 ^ 54 - 1) * (2 ^ 970 * 2 ^ 1075) :=
            Nat.mul_le_mul_left _ (Nat.mul_pos h1 h2)
          rw [Nat.mul_assoc]; exact Nat.le_trans (by omega) h4
    · simp only [h0] at hdec
      have hexpPos : 1 ≤ expField := by
        have : expField ≠ 0 := by simpa using h0
        omega
      by_cases hf0 : frac == 0
      · simp only [hf0, ite_true] at hdec
        have hfeq : frac = 0 := by simpa using hf0
        cases hdec
        refine ⟨by dsimp only; omega, rfl, Or.inr rfl, by dsimp only; omega, by dsimp only; omega,
          by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, ?_, ?_⟩
        · dsimp only
          by_cases hge : ((expField : Int) - 1075 - 2 ≥ 0)
          · simp only [hge, ite_true]
            have h1 : 1 ≤ 2 ^ ((expField : Int) - 1075 - 2).toNat := Nat.one_le_pow _ _ (by omega)
            have h2 : 1 ≤ 2 ^ 1076 := Nat.one_le_pow _ _ (by omega)
            have h3 : 1 ≤ 2 ^ ((expField : Int) - 1075 - 2).toNat * 2 ^ 1076 := Nat.mul_pos h1 h2
            rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 3 h3
          · simp only [hge, ite_false]
            have hle : (-((expField : Int) - 1075 - 2)).toNat ≤ 1076 := by omega
            have hpow := Nat.pow_le_pow_right (n := 2) (by omega) hle
            rw [Nat.mul_one]
            change 3 * 2 ^ (-((expField : Int) - 1075 - 2)).toNat ≤ (2 + 1) * 2 ^ 1076
            rw [show (2 + 1 : Nat) = 3 by rfl]
            exact Nat.mul_le_mul_left 3 hpow
        · dsimp only
          by_cases hge : ((expField : Int) - 1075 - 2 ≥ 0)
          · simp only [hge, ite_true]
            have hle : ((expField : Int) - 1075 - 2).toNat ≤ 969 := by omega
            have hpow := Nat.pow_le_pow_right (n := 2) (by omega) hle
            have h970 : 2 ^ 970 = 2 * 2 ^ 969 := by
              rw [pow_eq_pow_mul (k := 970) (m := 969) rfl, Nat.mul_comm]
            have hmul : ((2 ^ 52 + frac) * 4 + 2) * 2 ^ ((expField : Int) - 1075 - 2).toNat ≤
                (2 ^ 54 + 2) * 2 ^ 969 := Nat.mul_le_mul (by omega) hpow
            have hcmp : (2 ^ 54 + 2) * 2 ^ 969 ≤ (2 ^ 54 - 1) * (2 * 2 ^ 969) := by
              rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
            rw [Nat.mul_one, h970]; exact Nat.le_trans hmul hcmp
          · simp only [hge, ite_false]
            have h2 : 1 ≤ 2 ^ (-((expField : Int) - 1075 - 2)).toNat := Nat.one_le_pow _ _ (by omega)
            have h3 : 2 ≤ 2 ^ 970 := show 2 ^ 1 ≤ 2 ^ 970 from Nat.pow_le_pow_right (by omega) (by omega)
            have h4 : ((2 ^ 52 + frac) * 4 + 2) * 1 ≤ (2 ^ 54 - 1) * 2 := by omega
            have h5 : (2 ^ 54 - 1) * 2 ≤ (2 ^ 54 - 1) * 2 ^ 970 := Nat.mul_le_mul_left _ h3
            have h6 : (2 ^ 54 - 1) * 2 ^ 970 * 1 ≤
                (2 ^ 54 - 1) * 2 ^ 970 * 2 ^ (-((expField : Int) - 1075 - 2)).toNat :=
              Nat.mul_le_mul_left _ h2
            exact Nat.le_trans h4 (Nat.le_trans h5 (by simpa using h6))
      · simp only [hf0] at hdec
        have hfp : 1 ≤ frac := by
          have : frac ≠ 0 := by simpa using hf0
          omega
        cases hdec
        refine ⟨by dsimp only; omega, rfl, Or.inl rfl, by dsimp only; omega, by dsimp only; omega,
          by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, ?_, ?_⟩
        · dsimp only
          by_cases hge : ((expField : Int) - 1075 - 1 ≥ 0)
          · simp only [hge, ite_true]
            have h1 : 1 ≤ 2 ^ ((expField : Int) - 1075 - 1).toNat := Nat.one_le_pow _ _ (by omega)
            have h2 : 2 ≤ 2 ^ 1076 := show 2 ^ 1 ≤ 2 ^ 1076 from Nat.pow_le_pow_right (by omega) (by omega)
            have h3 : 2 ≤ 2 ^ ((expField : Int) - 1075 - 1).toNat * 2 ^ 1076 := by
              calc 2 = 1 * 2 := by omega
                _ ≤ 2 ^ ((expField : Int) - 1075 - 1).toNat * 2 ^ 1076 := Nat.mul_le_mul h1 h2
            rw [Nat.mul_assoc]
            have h4 : 4 ≤ 2 * (2 ^ ((expField : Int) - 1075 - 1).toNat * 2 ^ 1076) :=
              Nat.mul_le_mul_left 2 h3
            exact Nat.le_trans (by omega : 3 * 1 ≤ 4) h4
          · simp only [hge, ite_false]
            have hle : (-((expField : Int) - 1075 - 1)).toNat ≤ 1075 := by omega
            have hpow := Nat.pow_le_pow_right (n := 2) (by omega) hle
            have h1076 : 2 ^ 1076 = 2 * 2 ^ 1075 := by
              rw [pow_eq_pow_mul (k := 1076) (m := 1075) rfl, Nat.mul_comm]
            rw [Nat.mul_one, h1076]
            have := Nat.mul_le_mul_left 4 hpow
            have h4 : 2 * (2 * 2 ^ 1075) = 4 * 2 ^ 1075 := by rw [← Nat.mul_assoc]
            rw [h4]
            have h34 : 3 * 2 ^ (-((expField : Int) - 1075 - 1)).toNat ≤
                4 * 2 ^ (-((expField : Int) - 1075 - 1)).toNat := Nat.mul_le_mul_right _ (by omega)
            exact Nat.le_trans h34 this
        · dsimp only
          by_cases hge : ((expField : Int) - 1075 - 1 ≥ 0)
          · simp only [hge, ite_true]
            have hle : ((expField : Int) - 1075 - 1).toNat ≤ 970 := by omega
            have hpow := Nat.pow_le_pow_right (n := 2) (by omega) hle
            have hmul : ((2 ^ 52 + frac) * 2 + 1) * 2 ^ ((expField : Int) - 1075 - 1).toNat ≤
                (2 ^ 54 - 1) * 2 ^ 970 := Nat.mul_le_mul (by omega) hpow
            rw [Nat.mul_one]; exact hmul
          · simp only [hge, ite_false]
            have h1 : 1 ≤ 2 ^ 970 := Nat.one_le_pow _ _ (by omega)
            have h2 : 1 ≤ 2 ^ (-((expField : Int) - 1075 - 1)).toNat := Nat.one_le_pow _ _ (by omega)
            have h3 : (2 ^ 54 - 1) * 1 ≤ (2 ^ 54 - 1) * (2 ^ 970 * 2 ^ (-((expField : Int) - 1075 - 1)).toNat) :=
              Nat.mul_le_mul_left _ (Nat.mul_pos h1 h2)
            rw [Nat.mul_assoc]
            exact Nat.le_trans (Nat.mul_le_mul_right 1 (by omega)) h3

theorem isExactIntF64_spec {bits : BitVec 64} {sign : Bool} {d : Decoded}
    (hdec : decodeF64 bits = (sign, .finite d))
    (hint : isExactIntF64 bits = true) :
    ∃ N : Nat, 1 ≤ N ∧
      d.mant * (if d.exp ≥ 0 then 2 ^ d.exp.toNat else 1) =
        N * (if d.exp ≥ 0 then 1 else 2 ^ (-d.exp).toNat) := by
  unfold decodeF64 at hdec
  unfold isExactIntF64 at hint
  generalize hexpF : ((bits >>> 52) &&& 0x7ff#64).toNat = expField at hdec hint
  generalize hfracF : (bits &&& 0x000f_ffff_ffff_ffff#64).toNat = frac at hdec hint
  by_cases hlt : expField < 1023
  · simp [hlt] at hint
  · by_cases h7ff : expField == 0x7ff
    · simp [h7ff] at hint
    · simp only [hlt, h7ff] at hint
      have h0 : (expField == 0) = false := by
        have : expField ≠ 0 := by omega
        simpa using this
      simp only [h7ff, h0] at hdec
      by_cases hge1075 : expField ≥ 1075
      · by_cases hf0 : frac == 0
        · simp only [hf0, ite_true] at hdec; cases hdec
          have hfeq : frac = 0 := by simpa using hf0
          by_cases hge : (expField : Int) - 1075 - 2 ≥ 0
          · refine ⟨(2 ^ 52 + frac) * 4 * 2 ^ ((expField : Int) - 1075 - 2).toNat, ?_, ?_⟩
            · exact Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
            · dsimp only; simp only [hge, ite_true, Nat.mul_one]
          · have hexp_cases : expField = 1075 ∨ expField = 1076 := by omega
            rcases hexp_cases with rfl | rfl
            · refine ⟨2 ^ 52, by omega, ?_⟩
              dsimp only; simp [hfeq]
            · refine ⟨2 ^ 53, by omega, ?_⟩
              dsimp only; simp [hfeq]
        · simp only [hf0] at hdec; cases hdec
          by_cases hge : (expField : Int) - 1075 - 1 ≥ 0
          · refine ⟨(2 ^ 52 + frac) * 2 * 2 ^ ((expField : Int) - 1075 - 1).toNat, ?_, ?_⟩
            · exact Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
            · dsimp only; simp only [hge, ite_true, Nat.mul_one]
          · have hexp_eq : expField = 1075 := by omega
            subst hexp_eq
            refine ⟨2 ^ 52 + frac, by omega, ?_⟩
            dsimp only; simp
      · simp only [hge1075, ite_false] at hint
        have hdiv : frac % 2 ^ (1075 - expField) = 0 := by simpa using hint
        let s := 1075 - expField
        have hs_ge : 1 ≤ s := by omega
        have hs_le : s ≤ 52 := by omega
        have h52 : 2 ^ 52 = 2 ^ (52 - s) * 2 ^ s := by
          rw [← Nat.pow_add]; congr 1; omega
        have hfrac_eq : frac = (frac / 2 ^ s) * 2 ^ s := by
          have := Nat.div_add_mod frac (2 ^ s)
          rw [hdiv, Nat.add_zero, Nat.mul_comm] at this
          exact this.symm
        by_cases hf0 : frac == 0
        · simp only [hf0, ite_true] at hdec; cases hdec
          have hfeq : frac = 0 := by simpa using hf0
          refine ⟨2 ^ (52 - s), Nat.one_le_pow _ _ (by omega), ?_⟩
          have hneg : ¬((expField : Int) - 1075 - 2 ≥ 0) := by omega
          have htoNat : (-((expField : Int) - 1075 - 2)).toNat = s + 2 := by omega
          dsimp only
          simp only [hneg, ite_false, htoNat, hfeq, Nat.add_zero, Nat.mul_one]
          rw [h52, Nat.pow_add 2 s 2]
          have : 2 ^ 2 = 4 := by decide
          rw [this, Nat.mul_assoc]
        · simp only [hf0] at hdec; cases hdec
          refine ⟨2 ^ (52 - s) + frac / 2 ^ s,
            Nat.le_trans (Nat.one_le_pow (52 - s) 2 (by omega)) (Nat.le_add_right _ _), ?_⟩
          have hneg : ¬((expField : Int) - 1075 - 1 ≥ 0) := by omega
          have htoNat : (-((expField : Int) - 1075 - 1)).toNat = s + 1 := by omega
          dsimp only
          simp only [hneg, ite_false, htoNat, Nat.mul_one]
          calc (2 ^ 52 + frac) * 2
              = (2 ^ (52 - s) * 2 ^ s + (frac / 2 ^ s) * 2 ^ s) * 2 := by rw [h52, ← hfrac_eq]
            _ = (2 ^ (52 - s) + frac / 2 ^ s) * (2 ^ s * 2) := by rw [← Nat.add_mul, Nat.mul_assoc]
            _ = (2 ^ (52 - s) + frac / 2 ^ s) * 2 ^ (s + 1) := by rw [Nat.pow_succ]

/-! ## 5. `leadingZeros64`, `grisuCachedPow10`, & Loitsch Theorem 5.1 -/

private theorem leadingZeros64_go_spec (n : Nat) :
    ∀ (k acc : Nat), n < 2 ^ k →
      (n > 0 →
        let lz := leadingZeros64.go n k acc
        acc ≤ lz ∧ lz < acc + k ∧
        2 ^ (acc + k - 1) ≤ n * 2 ^ lz ∧
        n * 2 ^ lz < 2 ^ (acc + k)) := by
  intro k
  induction k with
  | zero =>
    intro acc hlt hpos
    simp at hlt; omega
  | succ k ih =>
    intro acc hlt hpos
    simp only [leadingZeros64.go]
    by_cases hge : n ≥ 2 ^ k
    · simp only [hge, ite_true]
      refine ⟨Nat.le_refl _, by omega, ?_, ?_⟩
      · have h1 : 2 ^ (acc + k) = 2 ^ k * 2 ^ acc := by rw [← Nat.pow_add, Nat.add_comm]
        have h2 : acc + (k + 1) - 1 = acc + k := by omega
        rw [h2, h1]
        exact Nat.mul_le_mul_right _ hge
      · have h1 : 2 ^ (acc + (k + 1)) = 2 ^ (k + 1) * 2 ^ acc := by rw [← Nat.pow_add, Nat.add_comm]
        rw [h1]
        exact Nat.mul_lt_mul_of_pos_right hlt (Nat.pow_pos (by omega))
    · simp only [hge, ite_false]
      have hlt' : n < 2 ^ k := by omega
      have h := ih (acc + 1) hlt' hpos
      have heq1 : acc + 1 + k = acc + (k + 1) := by omega
      rw [heq1] at h
      exact ⟨by omega, h.2.1, h.2.2.1, h.2.2.2⟩

private theorem leadingZeros64_spec {n : Nat} (hpos : 0 < n) (hlt : n < 2 ^ 64) :
    let lz := leadingZeros64 n
    lz < 64 ∧ 2 ^ 63 ≤ n * 2 ^ lz ∧ n * 2 ^ lz < 2 ^ 64 := by
  have h := leadingZeros64_go_spec n 64 0 hlt hpos
  simpa [leadingZeros64] using h

private theorem leadingZeros64_ge_9 {n : Nat} (hge3 : 3 ≤ n) (hle : n ≤ 2 ^ 54 + 2) :
    9 ≤ leadingZeros64 n ∧ leadingZeros64 n ≤ 62 := by
  have h := leadingZeros64_spec (n := n) (by omega) (by omega)
  dsimp only at h
  refine ⟨?_, ?_⟩
  · by_cases hok : 9 ≤ leadingZeros64 n
    · exact hok
    · exfalso
      have hle8 : leadingZeros64 n ≤ 8 := by omega
      have hpow : 2 ^ leadingZeros64 n ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega) hle8
      have hmul : n * 2 ^ leadingZeros64 n ≤ (2 ^ 54 + 2) * 2 ^ 8 := Nat.mul_le_mul hle hpow
      omega
  · by_cases hok : leadingZeros64 n ≤ 62
    · exact hok
    · exfalso
      have heq63 : leadingZeros64 n = 63 := by omega
      rw [heq63] at h
      have hmul : 3 * 2 ^ 63 ≤ n * 2 ^ 63 := Nat.mul_le_mul_right _ hge3
      have h3lt : 2 ^ 64 < 3 * 2 ^ 63 := by decide
      omega

/-- Structurally recursive binary exponentiation (`12` steps, covering exponents `< 4096`)
    so kernel `decide` evaluates powers up to `2 ^ 1088` and `10 ^ 332` cleanly without hitting
    `maxRecDepth` or `exponentiation.threshold`. -/
private def fastPowAux (b : Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | _, 0 => 1
  | fuel + 1, n =>
    let half := fastPowAux b fuel (n / 2)
    if n % 2 == 0 then half * half else half * half * b

private def fastPow (b n : Nat) : Nat := fastPowAux b 12 n

private theorem fastPowAux_eq (b : Nat) : ∀ (fuel n : Nat), n < 2 ^ fuel → fastPowAux b fuel n = b ^ n
  | 0, n, hlt => by
    have hn : n = 0 := by simp at hlt; omega
    subst hn; simp [fastPowAux]
  | fuel + 1, 0, _ => by simp [fastPowAux]
  | fuel + 1, n + 1, hlt => by
    simp only [fastPowAux]
    have hlt2 : (n + 1) / 2 < 2 ^ fuel := by
      rw [Nat.pow_succ] at hlt; omega
    rw [fastPowAux_eq b fuel ((n + 1) / 2) hlt2]
    by_cases hev : (n + 1) % 2 == 0
    · simp only [hev, ite_true]
      have hdiv : (n + 1) / 2 + (n + 1) / 2 = n + 1 := by
        have : (n + 1) % 2 = 0 := by simpa using hev
        omega
      rw [← Nat.pow_add, hdiv]
    · simp only [hev, Bool.false_eq_true, ite_false]
      have hdiv : (n + 1) / 2 + (n + 1) / 2 + 1 = n + 1 := by
        have : (n + 1) % 2 ≠ 0 := by simpa using hev
        omega
      rw [← Nat.pow_add, ← Nat.pow_succ, Nat.succ_eq_add_one, hdiv]

private theorem fastPow_eq (b n : Nat) (hn : n < 4096) : fastPow b n = b ^ n :=
  fastPowAux_eq b 12 n (by simpa using hn)

/-- Single-entry accuracy predicate for `grisuCachedPow10`: `2^63 ≤ f < 2^64 - 2^55` and
    `|f * 2^e - 10^k| ≤ (1/2) * 2^e`. -/
private def cachedEntryOk (entry : Nat × Int × Int) : Bool :=
  let (f, e, k) := entry
  let fOk := decide (2 ^ 63 ≤ f ∧ f < 2 ^ 64 - 2 ^ 55)
  let eOk := decide (-1087 ≤ e ∧ e ≤ 1039 ∧ -308 ≤ k ∧ k ≤ 332)
  let errOk :=
    if k ≥ 0 then
      if e - 1 ≥ 0 then
        let lo := (2 * f - 1) * fastPow 2 (e - 1).toNat
        let hi := (2 * f + 1) * fastPow 2 (e - 1).toNat
        let v := fastPow 10 k.toNat
        decide (lo ≤ v ∧ v ≤ hi)
      else
        let v := fastPow 10 k.toNat * fastPow 2 (1 - e).toNat
        decide (2 * f - 1 ≤ v ∧ v ≤ 2 * f + 1)
    else
      if e - 1 < 0 then
        let lo := (2 * f - 1) * fastPow 10 (-k).toNat
        let hi := (2 * f + 1) * fastPow 10 (-k).toNat
        let v := fastPow 2 (1 - e).toNat
        decide (lo ≤ v ∧ v ≤ hi)
      else
        false
  fOk && eOk && errOk

private theorem list_all_getElem! {α : Type} [Inhabited α] (p : α → Bool) :
    ∀ (xs : List α) (i : Nat), xs.all p = true → i < xs.length → p xs[i]! = true
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | x :: xs, 0, hall, _ => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    simpa using hall.1
  | _ :: xs, i + 1, hall, hi => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    simp only [List.length_cons] at hi
    simpa using list_all_getElem! p xs i hall.2 (by omega)

private def checkAllWindow : Nat → List (Nat × Int × Int) → Bool
  | _, [] => true
  | i, (_, e, _) :: rest =>
    (if i ≥ 1 then
      let gmin : Int := ((i : Int) * 2126 + 79) / 80 - 1087
      let gmax : Int := min 1042 ((((i : Int) + 1) * 2126 - 1) / 80 - 1087)
      decide (gmax - 28 ≤ e ∧ e ≤ gmin)
    else true) && checkAllWindow (i + 1) rest

private theorem checkAllWindow_getElem! :
    ∀ (xs : List (Nat × Int × Int)) (base j : Nat),
      checkAllWindow base xs = true → j < xs.length → base + j ≥ 1 →
      let e := (xs[j]!).2.1
      let idx := base + j
      let gmin : Int := ((idx : Int) * 2126 + 79) / 80 - 1087
      let gmax : Int := min 1042 ((((idx : Int) + 1) * 2126 - 1) / 80 - 1087)
      gmax - 28 ≤ e ∧ e ≤ gmin
  | [], _, _, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | (f, e, k) :: rest, base, 0, hchk, _, hge => by
    simp only [checkAllWindow, Bool.and_eq_true] at hchk
    have hge' : base ≥ 1 := by omega
    have h1 := hchk.1
    simp only [hge', ite_true, decide_eq_true_eq] at h1
    simpa using h1
  | _ :: rest, base, j + 1, hchk, hj, hge => by
    simp only [checkAllWindow, Bool.and_eq_true] at hchk
    simp only [List.length_cons] at hj
    have hrec := checkAllWindow_getElem! rest (base + 1) j hchk.2 (by omega) (by omega)
    have heq : base + 1 + j = base + (j + 1) := by omega
    rw [heq] at hrec
    simpa using hrec

private theorem grisuCachedPow10_toList_len : grisuCachedPow10.toList.length = 81 := by decide

private theorem grisuCachedPow10_list_all_ok :
    grisuCachedPow10.toList.all cachedEntryOk = true := by
  decide

private theorem grisuCachedPow10_window_ok :
    checkAllWindow 0 grisuCachedPow10.toList = true := by
  decide

private theorem array_getElem!_eq_toList {α : Type} [Inhabited α] (a : Array α) (i : Nat) :
    a[i]! = a.toList[i]! := by
  by_cases h : i < a.size
  · have h' : i < a.toList.length := by simpa using h
    rw [getElem!_pos a i h, getElem!_pos a.toList i h']
    rfl
  · have hle : a.size ≤ i := Nat.le_of_not_lt h
    have hle' : a.toList.length ≤ i := by simpa using hle
    rw [getElem!_neg a i h, getElem!_neg a.toList i (Nat.not_lt_of_ge hle')]

private theorem grisuCachedPow10_getElem!_eq_list (i : Nat) :
    grisuCachedPow10[i]! = grisuCachedPow10.toList[i]! :=
  array_getElem!_eq_toList grisuCachedPow10 i

private theorem grisuCachedPow10_all_ok (idx : Nat) (hidx : idx < 81) :
    cachedEntryOk grisuCachedPow10[idx]! = true := by
  rw [grisuCachedPow10_getElem!_eq_list]
  exact list_all_getElem! cachedEntryOk grisuCachedPow10.toList idx grisuCachedPow10_list_all_ok
    (by rw [grisuCachedPow10_toList_len]; exact hidx)

private theorem grisuCachedPower_in_range {plusE : Int} (hlo : -1138 ≤ plusE) (hhi : plusE ≤ 961) :
    let alpha : Int := -60 - plusE - 64
    let gamma : Int := -32 - plusE - 64
    let idx := ((gamma - (-1087)) * 80 / 2126).toNat
    idx < 81 ∧ alpha ≤ (grisuCachedPow10[idx]!).2.1 ∧ (grisuCachedPow10[idx]!).2.1 ≤ gamma := by
  dsimp only
  let gamma : Int := -32 - plusE - 64
  let idx := ((gamma - (-1087)) * 80 / 2126).toNat
  change idx < 81 ∧ -60 - plusE - 64 ≤ (grisuCachedPow10[idx]!).2.1 ∧ (grisuCachedPow10[idx]!).2.1 ≤ gamma
  have hgamma_lo : -1057 ≤ gamma := by omega
  have hgamma_hi : gamma ≤ 1042 := by omega
  have hidx_ge1 : 1 ≤ idx := by omega
  have hidx_lt : idx < 81 := by omega
  have hw := checkAllWindow_getElem! grisuCachedPow10.toList 0 idx grisuCachedPow10_window_ok
    (by rw [grisuCachedPow10_toList_len]; exact hidx_lt) (by omega)
  simp only [Nat.zero_add, ← grisuCachedPow10_getElem!_eq_list] at hw
  have hg_ge : ((idx : Int) * 2126 + 79) / 80 - 1087 ≤ gamma := by omega
  have hg_le : gamma ≤ min 1042 ((((idx : Int) + 1) * 2126 - 1) / 80 - 1087) := by omega
  refine ⟨hidx_lt, ?_, ?_⟩ <;> omega

private theorem grisuCachedPow10_bounds {idx : Nat} (hidx : idx < 81) :
    let (f, e, k) := grisuCachedPow10[idx]!
    2 ^ 63 ≤ f ∧ f < 2 ^ 64 - 2 ^ 55 ∧
    (2 * f - 1) * (if e - 1 ≥ 0 then 2 ^ (e - 1).toNat else 1) *
      (if k ≥ 0 then 1 else 10 ^ (-k).toNat) ≤
      (if k ≥ 0 then 10 ^ k.toNat else 1) * (if e - 1 ≥ 0 then 1 else 2 ^ (1 - e).toNat) ∧
    (if k ≥ 0 then 10 ^ k.toNat else 1) * (if e - 1 ≥ 0 then 1 else 2 ^ (1 - e).toNat) ≤
      (2 * f + 1) * (if e - 1 ≥ 0 then 2 ^ (e - 1).toNat else 1) *
      (if k ≥ 0 then 1 else 10 ^ (-k).toNat) := by
  have hok := grisuCachedPow10_all_ok idx hidx
  simp only [cachedEntryOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨hf, he⟩, herr⟩
  dsimp only
  refine ⟨hf.1, hf.2, ?_⟩
  generalize hent : grisuCachedPow10[idx]! = entry at he herr ⊢
  rcases entry with ⟨f, e, k⟩
  dsimp only at he herr ⊢
  by_cases hk : k ≥ 0
  · simp only [hk, ite_true] at herr ⊢
    by_cases he1 : e - 1 ≥ 0
    · simp only [he1, ite_true, decide_eq_true_eq] at herr
      have hk_lt : k.toNat < 4096 := by omega
      rw [fastPow_eq _ _ (by omega), fastPow_eq _ _ hk_lt] at herr
      simp only [he1, ite_true, Nat.mul_one]
      exact herr
    · simp only [he1, ite_false, decide_eq_true_eq] at herr
      rw [fastPow_eq _ _ (by omega), fastPow_eq _ _ (by omega)] at herr
      simp only [he1, ite_false, Nat.mul_one]
      exact herr
  · simp only [hk, ite_false] at herr ⊢
    have hlt : e - 1 < 0 := by
      by_cases h : e - 1 < 0
      · exact h
      · simp only [h, ite_false] at herr
        exact absurd herr (by decide)
    have hnotge : ¬(e - 1 ≥ 0) := by omega
    simp only [hlt, ite_true, decide_eq_true_eq] at herr
    rw [fastPow_eq _ _ (by omega), fastPow_eq _ _ (by omega)] at herr
    simp only [hnotge, ite_false, Nat.mul_one, Nat.one_mul]
    exact herr

/-- Loitsch Theorem 5.1: for `0 < xf < 2^64` and a cached power `(cf, ce, ck)` within `1/2` ulp of
    `10^ck`, the rounded product `pf = (xf * cf + 2^63) / 2^64` lies strictly within `1` ulp of
    `xf * 10^ck * 2^(-ce - 64)`. -/
private theorem fp_mul_cached_err {xf cf : Nat} {ce ck : Int}
    (hxf_pos : 0 < xf) (hxf : xf < 2 ^ 64)
    (hlo : (2 * cf - 1) * (if ce - 1 ≥ 0 then 2 ^ (ce - 1).toNat else 1) *
        (if ck ≥ 0 then 1 else 10 ^ (-ck).toNat) ≤
      (if ck ≥ 0 then 10 ^ ck.toNat else 1) * (if ce - 1 ≥ 0 then 1 else 2 ^ (1 - ce).toNat))
    (hhi : (if ck ≥ 0 then 10 ^ ck.toNat else 1) * (if ce - 1 ≥ 0 then 1 else 2 ^ (1 - ce).toNat) ≤
      (2 * cf + 1) * (if ce - 1 ≥ 0 then 2 ^ (ce - 1).toNat else 1) *
        (if ck ≥ 0 then 1 else 10 ^ (-ck).toNat))
    (hcf_pos : 1 ≤ cf) :
    let pf := (xf * cf) / 2 ^ 64 + ((xf * cf) % 2 ^ 64) / 2 ^ 63
    let A := if ce - 1 ≥ 0 then 2 ^ (ce - 1).toNat else 1
    let B := if ce - 1 ≥ 0 then 1 else 2 ^ (1 - ce).toNat
    let P := if ck ≥ 0 then 10 ^ ck.toNat else 1
    let Q := if ck ≥ 0 then 1 else 10 ^ (-ck).toNat
    (pf - 1) * (2 ^ 65 * A * Q) < xf * (P * B) ∧
    xf * (P * B) < (pf + 1) * (2 ^ 65 * A * Q) := by
  dsimp only
  let pf := (xf * cf) / 2 ^ 64 + ((xf * cf) % 2 ^ 64) / 2 ^ 63
  let A := if ce - 1 ≥ 0 then 2 ^ (ce - 1).toNat else 1
  let B := if ce - 1 ≥ 0 then 1 else 2 ^ (1 - ce).toNat
  let P := if ck ≥ 0 then 10 ^ ck.toNat else 1
  let Q := if ck ≥ 0 then 1 else 10 ^ (-ck).toNat
  have hA : 0 < A := by dsimp [A]; split <;> first | exact Nat.zero_lt_one | exact Nat.pow_pos (by omega)
  have hB : 0 < B := by dsimp [B]; split <;> first | exact Nat.zero_lt_one | exact Nat.pow_pos (by omega)
  have hP : 0 < P := by dsimp [P]; split <;> first | exact Nat.zero_lt_one | exact Nat.pow_pos (by omega)
  have hQ : 0 < Q := by dsimp [Q]; split <;> first | exact Nat.zero_lt_one | exact Nat.pow_pos (by omega)
  have hAQ : 0 < A * Q := Nat.mul_pos hA hQ
  have hdiv := Nat.div_add_mod (xf * cf) (2 ^ 64)
  have hmod : (xf * cf) % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  have hpf_lo : pf * 2 ^ 64 ≤ xf * cf + 2 ^ 63 := by
    have : ((xf * cf) % 2 ^ 64) / 2 ^ 63 = 0 ∨ ((xf * cf) % 2 ^ 64) / 2 ^ 63 = 1 := by omega
    rcases this with h0 | h1
    · have : pf = (xf * cf) / 2 ^ 64 := by dsimp [pf]; omega
      rw [this]; omega
    · have : (xf * cf) % 2 ^ 64 ≥ 2 ^ 63 := by omega
      have : pf = (xf * cf) / 2 ^ 64 + 1 := by dsimp [pf]; omega
      rw [this]; omega
  have hpf_hi : xf * cf ≤ pf * 2 ^ 64 + 2 ^ 63 := by
    have : ((xf * cf) % 2 ^ 64) / 2 ^ 63 = 0 ∨ ((xf * cf) % 2 ^ 64) / 2 ^ 63 = 1 := by omega
    rcases this with h0 | h1
    · have : (xf * cf) % 2 ^ 64 < 2 ^ 63 := by omega
      have : pf = (xf * cf) / 2 ^ 64 := by dsimp [pf]; omega
      rw [this]; omega
    · have : pf = (xf * cf) / 2 ^ 64 + 1 := by dsimp [pf]; omega
      rw [this]; omega
  have hxf_lo : xf * ((2 * cf - 1) * A * Q) ≤ xf * (P * B) := Nat.mul_le_mul_left xf hlo
  have hxf_hi : xf * (P * B) ≤ xf * ((2 * cf + 1) * A * Q) := Nat.mul_le_mul_left xf hhi
  change (pf - 1) * (2 ^ 65 * A * Q) < xf * (P * B) ∧ xf * (P * B) < (pf + 1) * (2 ^ 65 * A * Q)
  constructor
  · by_cases hpf0 : pf = 0
    · simp only [hpf0, Nat.zero_sub, Nat.zero_mul]
      exact Nat.mul_pos hxf_pos (Nat.mul_pos hP hB)
    · have h1 : (pf - 1) * 2 ^ 65 < xf * (2 * cf - 1) := by
        have h2 : (pf - 1) * 2 ^ 64 + 2 ^ 64 = pf * 2 ^ 64 := by
          rw [← Nat.add_one_mul]; congr 1; omega
        have h3 : (pf - 1) * 2 ^ 65 + 2 ^ 64 ≤ 2 * (xf * cf) := by
          have h265 : (pf - 1) * 2 ^ 65 = 2 * ((pf - 1) * 2 ^ 64) := by
            rw [show (2 ^ 65 : Nat) = 2 ^ 64 * 2 by decide, ← Nat.mul_assoc, Nat.mul_comm _ 2]
          have h264 : 2 ^ 64 = 2 * 2 ^ 63 := by decide
          have h2lo : 2 * (pf * 2 ^ 64) ≤ 2 * (xf * cf) + 2 ^ 64 := by
            have := Nat.mul_le_mul_left 2 hpf_lo
            rw [Nat.mul_add, ← h264] at this; exact this
          have h2eq : 2 * ((pf - 1) * 2 ^ 64) + 2 * 2 ^ 64 = 2 * (pf * 2 ^ 64) := by
            rw [← Nat.mul_add, h2]
          have h2add : (pf - 1) * 2 ^ 65 + 2 ^ 64 + 2 ^ 64 ≤ 2 * (xf * cf) + 2 ^ 64 := by
            rw [h265, Nat.add_assoc, ← Nat.two_mul, h2eq]
            exact h2lo
          exact Nat.le_of_add_le_add_right h2add
        have h4 : 2 * (xf * cf) = xf * (2 * cf - 1) + xf := by
          have hcf : (2 * cf - 1) + 1 = 2 * cf := by omega
          calc 2 * (xf * cf) = xf * (2 * cf) := by ac_rfl
            _ = xf * ((2 * cf - 1) + 1) := by rw [hcf]
            _ = xf * (2 * cf - 1) + xf := by rw [Nat.mul_add, Nat.mul_one]
        omega
      have h2 : (pf - 1) * 2 ^ 65 * (A * Q) < xf * (2 * cf - 1) * (A * Q) :=
        Nat.mul_lt_mul_of_pos_right h1 hAQ
      have hl : (pf - 1) * (2 ^ 65 * A * Q) = (pf - 1) * 2 ^ 65 * (A * Q) := by
        simp only [Nat.mul_assoc]
      have hr : xf * (2 * cf - 1) * (A * Q) = xf * ((2 * cf - 1) * A * Q) := by
        simp only [Nat.mul_assoc]
      rw [hl]; rw [hr] at h2; omega
  · have h1 : xf * (2 * cf + 1) < (pf + 1) * 2 ^ 65 := by
      have h2 : xf * (2 * cf + 1) = 2 * (xf * cf) + xf := by
        calc xf * (2 * cf + 1) = xf * (2 * cf) + xf := by rw [Nat.mul_add, Nat.mul_one]
          _ = 2 * (xf * cf) + xf := by
              rw [Nat.mul_comm 2 (xf * cf), Nat.mul_assoc, Nat.mul_comm cf 2]
      have h3 : (pf + 1) * 2 ^ 65 = 2 * (pf * 2 ^ 64) + 2 ^ 65 := by
        have : 2 ^ 65 = 2 * 2 ^ 64 := by decide
        rw [Nat.add_mul, Nat.one_mul, this]; omega
      have : 2 ^ 65 = 2 * 2 ^ 64 := by decide
      have : 2 ^ 64 = 2 * 2 ^ 63 := by decide
      omega
    have h2 : xf * (2 * cf + 1) * (A * Q) < (pf + 1) * 2 ^ 65 * (A * Q) :=
      Nat.mul_lt_mul_of_pos_right h1 hAQ
    have hl : xf * (2 * cf + 1) * (A * Q) = xf * ((2 * cf + 1) * A * Q) := by
      simp only [Nat.mul_assoc]
    have hr : (pf + 1) * (2 ^ 65 * A * Q) = (pf + 1) * 2 ^ 65 * (A * Q) := by
      simp only [Nat.mul_assoc]
    rw [hr]; rw [hl] at h2; omega

/-- Power-of-2 cancellation identity relating normalized `DiyFp` scale to `d.exp` and `e`. -/
private theorem pow2_scale_eq {dexp ce : Int} {lz e : Nat}
    (hsum : dexp - (lz : Int) + ce + 64 = -(e : Int)) :
    2 ^ lz * (if ce - 1 ≥ 0 then 1 else 2 ^ (1 - ce).toNat) *
      (if dexp ≥ 0 then 1 else 2 ^ (-dexp).toNat) =
    2 ^ 65 * (if ce - 1 ≥ 0 then 2 ^ (ce - 1).toNat else 1) *
      (if dexp ≥ 0 then 2 ^ dexp.toNat else 1) * 2 ^ e := by
  by_cases hce : ce - 1 ≥ 0 <;> by_cases hde : dexp ≥ 0 <;>
    simp only [hce, hde, ite_true, ite_false, Nat.mul_one] <;>
    repeat rw [← Nat.pow_add]
  · congr 1; omega
  · congr 1; omega
  · congr 1; omega
  · congr 1; omega

/-- Clean form of Loitsch Theorem 5.1 directly in `(lhs2, rhs2, P, Q, 2^e)` units. -/
private theorem fp_mul_cached_scaled {x cf lz e : Nat} {dexp ce ck : Int}
    (hx_pos : 0 < x) (hxf_lt : x * 2 ^ lz < 2 ^ 64)
    (hsum : dexp - (lz : Int) + ce + 64 = -(e : Int))
    (hcf_pos : 1 ≤ cf)
    (hlo : (2 * cf - 1) * (if ce - 1 ≥ 0 then 2 ^ (ce - 1).toNat else 1) *
        (if ck ≥ 0 then 1 else 10 ^ (-ck).toNat) ≤
      (if ck ≥ 0 then 10 ^ ck.toNat else 1) * (if ce - 1 ≥ 0 then 1 else 2 ^ (1 - ce).toNat))
    (hhi : (if ck ≥ 0 then 10 ^ ck.toNat else 1) * (if ce - 1 ≥ 0 then 1 else 2 ^ (1 - ce).toNat) ≤
      (2 * cf + 1) * (if ce - 1 ≥ 0 then 2 ^ (ce - 1).toNat else 1) *
        (if ck ≥ 0 then 1 else 10 ^ (-ck).toNat)) :
    let pf := ((x * 2 ^ lz) * cf) / 2 ^ 64 + (((x * 2 ^ lz) * cf) % 2 ^ 64) / 2 ^ 63
    let lhs2 := if dexp ≥ 0 then 2 ^ dexp.toNat else 1
    let rhs2 := if dexp ≥ 0 then 1 else 2 ^ (-dexp).toNat
    let P := if ck ≥ 0 then 10 ^ ck.toNat else 1
    let Q := if ck ≥ 0 then 1 else 10 ^ (-ck).toNat
    (pf - 1) * Q * rhs2 < x * lhs2 * P * 2 ^ e ∧
    x * lhs2 * P * 2 ^ e < (pf + 1) * Q * rhs2 := by
  dsimp only
  have hxf_pos : 0 < x * 2 ^ lz := Nat.mul_pos hx_pos (Nat.pow_pos (by omega))
  have herr := fp_mul_cached_err hxf_pos hxf_lt hlo hhi hcf_pos
  dsimp only at herr
  have hpow := pow2_scale_eq hsum
  let pf := ((x * 2 ^ lz) * cf) / 2 ^ 64 + (((x * 2 ^ lz) * cf) % 2 ^ 64) / 2 ^ 63
  let A := if ce - 1 ≥ 0 then 2 ^ (ce - 1).toNat else 1
  let B := if ce - 1 ≥ 0 then 1 else 2 ^ (1 - ce).toNat
  let P := if ck ≥ 0 then 10 ^ ck.toNat else 1
  let Q := if ck ≥ 0 then 1 else 10 ^ (-ck).toNat
  let lhs2 := if dexp ≥ 0 then 2 ^ dexp.toNat else 1
  let rhs2 := if dexp ≥ 0 then 1 else 2 ^ (-dexp).toNat
  have hA : 0 < A := by dsimp [A]; split <;> first | exact Nat.zero_lt_one | exact Nat.pow_pos (by omega)
  have h265A : 0 < 2 ^ 65 * A := Nat.mul_pos (by decide) hA
  have hrhs2 : 0 < rhs2 := by dsimp [rhs2]; split <;> first | exact Nat.zero_lt_one | exact Nat.pow_pos (by omega)
  have hlhs_eq : (pf - 1) * (2 ^ 65 * A * Q) * rhs2 = (2 ^ 65 * A) * ((pf - 1) * Q * rhs2) := by
    ac_rfl
  have hmid_eq : x * 2 ^ lz * (P * B) * rhs2 = (2 ^ 65 * A) * (x * lhs2 * P * 2 ^ e) := by
    calc x * 2 ^ lz * (P * B) * rhs2
        = x * P * (2 ^ lz * B * rhs2) := by ac_rfl
      _ = x * P * (2 ^ 65 * A * lhs2 * 2 ^ e) := by rw [hpow]
      _ = (2 ^ 65 * A) * (x * lhs2 * P * 2 ^ e) := by ac_rfl
  have hhi_eq : (pf + 1) * (2 ^ 65 * A * Q) * rhs2 = (2 ^ 65 * A) * ((pf + 1) * Q * rhs2) := by
    ac_rfl
  have h1 := Nat.mul_lt_mul_of_pos_right herr.1 hrhs2
  have h2 := Nat.mul_lt_mul_of_pos_right herr.2 hrhs2
  change (pf - 1) * (2 ^ 65 * A * Q) * rhs2 < x * 2 ^ lz * (P * B) * rhs2 at h1
  change x * 2 ^ lz * (P * B) * rhs2 < (pf + 1) * (2 ^ 65 * A * Q) * rhs2 at h2
  rw [hlhs_eq, hmid_eq] at h1
  rw [hmid_eq, hhi_eq] at h2
  exact ⟨Nat.lt_of_mul_lt_mul_left h1, Nat.lt_of_mul_lt_mul_left h2⟩

/-! ## 6. Grisu3 Loop Invariants & `grisuShortest_sound` -/

private theorem maxPow10NoMoreThan_spec {x : Nat} (hpos : 0 < x) (hlt : x < 2 ^ 32) :
    let (k, pk) := maxPow10NoMoreThan x
    k ≤ 9 ∧ pk = 10 ^ k ∧ 10 ^ k ≤ x ∧ x < 10 ^ (k + 1) := by
  unfold maxPow10NoMoreThan
  by_cases h4 : x < 10000
  · simp only [h4, ite_true]
    by_cases h2 : x < 100
    · simp only [h2, ite_true]
      by_cases h1 : x < 10 <;> simp [h1] <;> omega
    · simp only [h2, ite_false]
      by_cases h3 : x < 1000 <;> simp [h3] <;> omega
  · simp only [h4, ite_false]
    by_cases h6 : x < 1000000
    · simp only [h6, ite_true]
      by_cases h5 : x < 100000 <;> simp [h5] <;> omega
    · simp only [h6, ite_false]
      by_cases h8 : x < 100000000
      · simp only [h8, ite_true]
        by_cases h7 : x < 10000000 <;> simp [h7] <;> omega
      · simp only [h8, ite_false]
        by_cases h9 : x < 1000000000 <;> simp [h9] <;> omega

private theorem grisuRoundLoop_spec (threshold plus1vUp tenKappa : Nat) :
    ∀ (last plus1w : Nat),
      let (last', plus1w') := grisuRoundLoop threshold plus1vUp tenKappa last plus1w
      last' ≤ last ∧ last' * tenKappa + plus1w' = last * tenKappa + plus1w := by
  intro last
  induction last with
  | zero =>
    intro plus1w
    simp [grisuRoundLoop]
  | succ last ih =>
    intro plus1w
    simp only [grisuRoundLoop]
    split
    · have h := ih (plus1w + tenKappa)
      dsimp only at h
      refine ⟨by omega, ?_⟩
      have h1 : (last + 1) * tenKappa + plus1w = last * tenKappa + (plus1w + tenKappa) := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      omega
    · exact ⟨Nat.le_refl _, rfl⟩

private theorem getLast!_append_singleton {α : Type} [Inhabited α] (xs : List α) (x : α) :
    (xs ++ [x]).getLast! = x := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    cases ys with
    | nil => rfl
    | cons z zs => simpa [List.getLast!] using ih

private theorem grisuRoundAndWeed_spec {revInit : List Nat} {last : Nat} {exp : Int}
    {remainder threshold plus1v tenKappa ulp plus1 : Nat} {ds : List Nat} {expOut : Int}
    (hres : grisuRoundAndWeed revInit last exp remainder threshold plus1v tenKappa ulp =
      some (ds, expOut))
    (hlast_lt : last < 10)
    (hrev_digits : ∀ c ∈ revInit, c < 10)
    (hrev_head : revInit ≠ [] → 1 ≤ revInit.getLast!)
    (heq : (evalDigits 10 revInit.reverse * 10 + last) * tenKappa + remainder = plus1 * ulp)
    (hthr_le : threshold < plus1 * ulp)
    (_htenk_pos : 0 < tenKappa)
    (hulp_pos : 0 < ulp) :
    expOut = exp ∧
    ds.length = revInit.length + 1 ∧
    ds ≠ [] ∧
    (∀ c ∈ ds, c < 10) ∧
    1 ≤ ds.head! ∧
    ∃ plus1w : Nat,
      evalDigits 10 ds * tenKappa + plus1w = plus1 * ulp ∧
      2 * ulp ≤ plus1w ∧
      plus1w + 4 * ulp ≤ threshold := by
  unfold grisuRoundAndWeed at hres
  dsimp only at hres
  have hloop := grisuRoundLoop_spec threshold (plus1v - ulp) tenKappa last remainder
  generalize hl : grisuRoundLoop threshold (plus1v - ulp) tenKappa last remainder = p at hres hloop
  rcases p with ⟨last', plus1w⟩
  dsimp only at hres hloop
  split at hres
  · cases hres
  · split at hres
    · rename_i _ hsafe
      cases hres
      have heval : evalDigits 10 (last' :: revInit).reverse =
          evalDigits 10 revInit.reverse * 10 + last' := by
        rw [List.reverse_cons, evalDigits_append_singleton]
      have hscale : evalDigits 10 (last' :: revInit).reverse * tenKappa + plus1w = plus1 * ulp := by
        rw [heval, Nat.add_mul, Nat.add_assoc, hloop.2, ← Nat.add_assoc, ← Nat.add_mul]
        exact heq
      have hne : (last' :: revInit).reverse ≠ [] := by simp
      have hdigs : ∀ c ∈ (last' :: revInit).reverse, c < 10 := by
        intro c hc
        simp only [List.mem_reverse, List.mem_cons] at hc
        rcases hc with rfl | hmem
        · omega
        · exact hrev_digits c hmem
      have hhead : 1 ≤ (last' :: revInit).reverse.head! := by
        cases revInit with
        | nil =>
          simp only [List.reverse_cons, List.reverse_nil, List.nil_append]
          dsimp only [List.head!]
          by_cases h1 : 1 ≤ last'
          · exact h1
          · exfalso
            have hl0 : last' = 0 := by omega
            rw [hl0] at hscale
            simp [evalDigits] at hscale
            omega
        | cons r rs =>
          have hrev_ne : r :: rs ≠ [] := by simp
          have hg := hrev_head hrev_ne
          have hhead_eq : (last' :: r :: rs).reverse.head! = (r :: rs).getLast! := by
            rw [List.reverse_cons]
            have hne' : (r :: rs).reverse ≠ [] := by simp
            cases hrev : (r :: rs).reverse with
            | nil => exact absurd hrev hne'
            | cons x xs =>
              simp only [List.cons_append]
              dsimp only [List.head!]
              have : (r :: rs) = (x :: xs).reverse := by
                rw [← hrev, List.reverse_reverse]
              rw [this, List.reverse_cons, getLast!_append_singleton]
          rw [hhead_eq]; exact hg
      exact ⟨rfl, by simp, hne, hdigs, hhead, plus1w, hscale, hsafe.1, hsafe.2⟩
    · cases hres

private theorem grisuIntLoop_spec (exp : Int) (e plus1frac delta1 plus1v plus1 : Nat)
    (hfrac_lt : plus1frac < 2 ^ e) (hdelta_lt : delta1 < plus1) (_hdelta_pos : 0 < delta1) :
    ∀ (kappa remainder : Nat) (rev : List Nat),
      remainder < 10 ^ (kappa + 1) →
      (evalDigits 10 rev.reverse * 10 ^ (kappa + 1) + remainder) * 2 ^ e + plus1frac = plus1 →
      (∀ c ∈ rev, c < 10) →
      (rev ≠ [] → 1 ≤ rev.getLast!) →
      (rev = [] → 10 ^ kappa ≤ remainder) →
      (∀ j ≤ kappa, plus1 % (10 ^ j * 2 ^ e) < delta1 →
        ∀ opt, grisuIntLoop exp e plus1frac delta1 plus1v kappa remainder rev = .inl opt →
          ∀ ds expOut, opt = some (ds, expOut) → ds.length ≤ rev.length + (kappa + 1 - j)) ∧
      (match grisuIntLoop exp e plus1frac delta1 plus1v kappa remainder rev with
       | .inl none => True
       | .inl (some (ds, expOut)) =>
         expOut = exp ∧
         rev.length + 1 ≤ ds.length ∧
         ds.length ≤ rev.length + kappa + 1 ∧
         ds ≠ [] ∧
         (∀ c ∈ ds, c < 10) ∧
         1 ≤ ds.head! ∧
         let kRem := rev.length + kappa + 1 - ds.length
         (∃ plus1w : Nat,
           evalDigits 10 ds * (10 ^ kRem * 2 ^ e) + plus1w = plus1 ∧
           2 ≤ plus1w ∧ plus1w + 4 ≤ delta1) ∧
         (∀ j, kRem < j → j ≤ kappa → delta1 ≤ plus1 % (10 ^ j * 2 ^ e))
       | .inr revOut =>
         revOut.length = rev.length + kappa + 1 ∧
         (∀ c ∈ revOut, c < 10) ∧
         revOut ≠ [] ∧
         1 ≤ revOut.getLast! ∧
         evalDigits 10 revOut.reverse * 2 ^ e + plus1frac = plus1 ∧
         delta1 ≤ plus1frac ∧
         (∀ j ≤ kappa, delta1 ≤ plus1 % (10 ^ j * 2 ^ e))) := by
  intro kappa
  induction kappa with
  | zero =>
    intro remainder rev hrem_lt hinv hdigs hhead hfirst
    have hq_lt : remainder < 10 := by simpa using hrem_lt
    have hrem_eq : plus1 % (10 ^ 0 * 2 ^ e) = plus1frac := by
      simp only [Nat.pow_zero, Nat.one_mul, ← hinv]
      rw [Nat.mul_comm _ (2 ^ e), Nat.mul_add_mod, Nat.mod_eq_of_lt hfrac_lt]
    simp only [grisuIntLoop]
    by_cases hstop : plus1frac < delta1
    · simp only [hstop, ite_true]
      constructor
      · intro j hj _ opt hopt ds expOut hsome
        cases hopt
        have hraw := grisuRoundAndWeed_spec hsome hq_lt hdigs hhead
          (by simpa [Nat.mul_one] using hinv) (by simpa using hdelta_lt) (Nat.pow_pos (by omega)) (by omega)
        omega
      · cases hopt : grisuRoundAndWeed rev remainder exp plus1frac delta1 plus1v (2 ^ e) 1 with
        | none => trivial
        | some p =>
          rcases p with ⟨ds, expOut⟩
          have hraw := grisuRoundAndWeed_spec hopt hq_lt hdigs hhead
            (by simpa [Nat.mul_one] using hinv) (by simpa using hdelta_lt) (Nat.pow_pos (by omega)) (by omega)
          rcases hraw with ⟨hexp, hlen, hne, hds_dig, hds_head, plus1w, hsc, hlo, hhi⟩
          refine ⟨hexp, by omega, by omega, hne, hds_dig, hds_head, ?_, ?_⟩
          · have hk0 : rev.length + 0 + 1 - ds.length = 0 := by omega
            simp only [hk0, Nat.pow_zero, Nat.one_mul]
            exact ⟨plus1w, by simpa using hsc, by omega, by omega⟩
          · intro j hj1 hj2; omega
    · simp only [hstop, ite_false]
      constructor
      · intro j hj hlt opt hopt; cases hopt
      · refine ⟨by simp, ?_, by simp, ?_, ?_, by omega, ?_⟩
        · intro c hc
          simp only [List.mem_cons] at hc
          rcases hc with rfl | hmem
          · exact hq_lt
          · exact hdigs c hmem
        · cases rev with
          | nil =>
            dsimp only [List.getLast!]
            have h1 := hfirst rfl
            simpa using h1
          | cons r rs =>
            dsimp only [List.getLast!]
            exact hhead (by simp)
        · rw [List.reverse_cons, evalDigits_append_singleton]
          simpa using hinv
        · intro j hj
          have hj0 : j = 0 := by omega
          subst hj0; rw [hrem_eq]; omega
  | succ kappa ih =>
    intro remainder rev hrem_lt hinv hdigs hhead hfirst
    let tenK := 10 ^ (kappa + 1)
    let q := remainder / tenK
    let r := remainder % tenK
    have htenK_pos : 0 < tenK := Nat.pow_pos (by omega)
    have hq_lt : q < 10 := by
      have hpow : 10 ^ (kappa + 1 + 1) = tenK * 10 := by rw [Nat.pow_succ]
      rw [hpow] at hrem_lt
      exact Nat.div_lt_of_lt_mul hrem_lt
    have hr_lt : r < 10 ^ (kappa + 1) := Nat.mod_lt _ htenK_pos
    have hdiv_rem : q * tenK + r = remainder := by
      have := Nat.div_add_mod remainder tenK
      rw [Nat.mul_comm] at this; exact this
    have heval_step :
        (evalDigits 10 rev.reverse * 10 + q) * (tenK * 2 ^ e) + (r * 2 ^ e + plus1frac) = plus1 := by
      have hpow : 10 ^ (kappa + 1 + 1) = 10 * tenK := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow] at hinv
      calc (evalDigits 10 rev.reverse * 10 + q) * (tenK * 2 ^ e) + (r * 2 ^ e + plus1frac)
          = (evalDigits 10 rev.reverse * 10 * tenK + (q * tenK + r)) * 2 ^ e + plus1frac := by
              rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc,
                Nat.mul_assoc, Nat.mul_assoc q tenK (2 ^ e), Nat.add_assoc, Nat.add_assoc,
                Nat.add_assoc]
        _ = (evalDigits 10 rev.reverse * (10 * tenK) + remainder) * 2 ^ e + plus1frac := by
              rw [hdiv_rem, Nat.mul_assoc]
        _ = plus1 := hinv
    have hplus1rem_lt : r * 2 ^ e + plus1frac < tenK * 2 ^ e := by
      have : (r + 1) * 2 ^ e ≤ tenK * 2 ^ e := Nat.mul_le_mul_right _ hr_lt
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    have hmod_step : plus1 % (tenK * 2 ^ e) = r * 2 ^ e + plus1frac := by
      rw [← heval_step, Nat.mul_comm _ (tenK * 2 ^ e), Nat.mul_add_mod,
        Nat.mod_eq_of_lt hplus1rem_lt]
    simp only [grisuIntLoop]
    change (∀ j ≤ kappa + 1, plus1 % (10 ^ j * 2 ^ e) < delta1 →
        ∀ opt, (if r * 2 ^ e + plus1frac < delta1 then
          Sum.inl (grisuRoundAndWeed rev q exp (r * 2 ^ e + plus1frac) delta1 plus1v (tenK * 2 ^ e) 1)
        else grisuIntLoop exp e plus1frac delta1 plus1v kappa r (q :: rev)) = Sum.inl opt →
          ∀ ds expOut, opt = some (ds, expOut) → ds.length ≤ rev.length + (kappa + 1 + 1 - j)) ∧
      (match (if r * 2 ^ e + plus1frac < delta1 then
          Sum.inl (grisuRoundAndWeed rev q exp (r * 2 ^ e + plus1frac) delta1 plus1v (tenK * 2 ^ e) 1)
        else grisuIntLoop exp e plus1frac delta1 plus1v kappa r (q :: rev)) with
       | .inl none => True
       | .inl (some (ds, expOut)) => _
       | .inr revOut => _)
    by_cases hstop : r * 2 ^ e + plus1frac < delta1
    · simp only [hstop, ite_true]
      constructor
      · intro j hj _ opt hopt ds expOut hsome
        cases hopt
        have hraw := grisuRoundAndWeed_spec hsome hq_lt hdigs hhead
          (by simpa [Nat.mul_one] using heval_step) (by simpa using hdelta_lt)
          (Nat.mul_pos htenK_pos (Nat.pow_pos (by omega))) (by omega)
        omega
      · cases hopt : grisuRoundAndWeed rev q exp (r * 2 ^ e + plus1frac) delta1 plus1v
            (tenK * 2 ^ e) 1 with
        | none => trivial
        | some p =>
          rcases p with ⟨ds, expOut⟩
          have hraw := grisuRoundAndWeed_spec hopt hq_lt hdigs hhead
            (by simpa [Nat.mul_one] using heval_step) (by simpa using hdelta_lt)
            (Nat.mul_pos htenK_pos (Nat.pow_pos (by omega))) (by omega)
          rcases hraw with ⟨hexp, hlen, hne, hds_dig, hds_head, plus1w, hsc, hlo, hhi⟩
          refine ⟨hexp, by omega, by omega, hne, hds_dig, hds_head, ?_, ?_⟩
          · have hk : rev.length + (kappa + 1) + 1 - ds.length = kappa + 1 := by omega
            simp only [hk]
            exact ⟨plus1w, by simpa using hsc, by omega, by omega⟩
          · intro j hj1 hj2; omega
    · simp only [hstop, ite_false]
      have hrev'_digs : ∀ c ∈ q :: rev, c < 10 := by
        intro c hc
        simp only [List.mem_cons] at hc
        rcases hc with rfl | hmem
        · exact hq_lt
        · exact hdigs c hmem
      have hrev'_head : q :: rev ≠ [] → 1 ≤ (q :: rev).getLast! := by
        intro _
        cases rev with
        | nil =>
          dsimp only [List.getLast!]
          have hge := hfirst rfl
          exact Nat.div_pos hge htenK_pos
        | cons x xs =>
          dsimp only [List.getLast!]
          exact hhead (by simp)
      have hinv' : (evalDigits 10 (q :: rev).reverse * 10 ^ (kappa + 1) + r) * 2 ^ e + plus1frac = plus1 := by
        rw [List.reverse_cons, evalDigits_append_singleton]
        calc ((evalDigits 10 rev.reverse * 10 + q) * tenK + r) * 2 ^ e + plus1frac
            = (evalDigits 10 rev.reverse * 10 + q) * (tenK * 2 ^ e) + (r * 2 ^ e + plus1frac) := by
                rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
          _ = plus1 := heval_step
      have hrec := ih r (q :: rev) hr_lt hinv' hrev'_digs hrev'_head (by intro h; cases h)
      constructor
      · intro j hj hmod_lt opt hopt ds expOut hsome
        by_cases hjeq : j = kappa + 1
        · subst hjeq; rw [hmod_step] at hmod_lt; omega
        · have hjle : j ≤ kappa := by omega
          have := hrec.1 j hjle hmod_lt opt hopt ds expOut hsome
          simp only [List.length_cons] at this
          omega
      · have hrec2 := hrec.2
        cases hcall : grisuIntLoop exp e plus1frac delta1 plus1v kappa r (q :: rev) with
        | inl opt =>
          rw [hcall] at hrec2
          cases opt with
          | none => trivial
          | some p =>
            rcases p with ⟨ds, expOut⟩
            dsimp only at hrec2 ⊢
            rcases hrec2 with ⟨hexp, hlen1, hlen2, hne, hdig, hhd, hsc, hmod_ge⟩
            simp only [List.length_cons] at hlen1 hlen2 hsc hmod_ge
            have hk_eq : rev.length + 1 + kappa + 1 - ds.length = rev.length + (kappa + 1) + 1 - ds.length := by
              omega
            rw [hk_eq] at hsc hmod_ge
            refine ⟨hexp, by omega, by omega, hne, hdig, hhd, hsc, ?_⟩
            intro j hj1 hj2
            by_cases hjeq : j = kappa + 1
            · subst hjeq; rw [hmod_step]; omega
            · exact hmod_ge j hj1 (by omega)
        | inr revOut =>
          rw [hcall] at hrec2
          dsimp only at hrec2 ⊢
          rcases hrec2 with ⟨hlen, hdig, hne, hhd, hev, hdl, hmod_ge⟩
          simp only [List.length_cons] at hlen
          refine ⟨by omega, hdig, hne, hhd, hev, hdl, ?_⟩
          intro j hj
          by_cases hjeq : j = kappa + 1
          · subst hjeq; rw [hmod_step]; omega
          · exact hmod_ge j (by omega)

private theorem grisuFracLoop_spec (exp : Int) (e plus1vBase plus1 delta1 : Nat)
    (he_pos : 0 < 2 ^ e) (hdelta_lt : delta1 < plus1) (_hdelta_pos : 0 < delta1) :
    ∀ (fuel remainder threshold ulp : Nat) (rev : List Nat),
      remainder < 2 ^ e →
      threshold = delta1 * ulp →
      0 < ulp →
      evalDigits 10 rev.reverse * 2 ^ e + remainder = plus1 * ulp →
      (∀ c ∈ rev, c < 10) →
      rev ≠ [] →
      1 ≤ rev.getLast! →
      delta1 * ulp ≤ remainder →
      ∀ ds expOut,
        grisuFracLoop exp e plus1vBase fuel remainder threshold ulp rev = some (ds, expOut) →
        expOut = exp ∧
        rev.length + 1 ≤ ds.length ∧
        ds ≠ [] ∧
        (∀ c ∈ ds, c < 10) ∧
        1 ≤ ds.head! ∧
        let s := ds.length - rev.length
        (∃ plus1w : Nat,
          evalDigits 10 ds * 2 ^ e + plus1w = plus1 * (ulp * 10 ^ s) ∧
          2 * (ulp * 10 ^ s) ≤ plus1w ∧
          plus1w + 4 * (ulp * 10 ^ s) ≤ delta1 * (ulp * 10 ^ s)) ∧
        delta1 * (ulp * 10 ^ (s - 1)) < 2 ^ e ∧
        (∀ t, 1 ≤ t → t < s → delta1 * (ulp * 10 ^ t) ≤ (plus1 * (ulp * 10 ^ t)) % 2 ^ e) := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
    simp [grisuFracLoop] at h
  | succ fuel ih =>
    intro remainder threshold ulp rev hrem_lt hthr_eq hulp_pos hinv hdigs hne hhead hrem_ge ds expOut hres
    let rem10 := remainder * 10
    let thr10 := threshold * 10
    let ulp10 := ulp * 10
    let q := rem10 / 2 ^ e
    let r := rem10 % 2 ^ e
    have hq_lt : q < 10 := by
      have : rem10 < 2 ^ e * 10 := Nat.mul_lt_mul_of_pos_right hrem_lt (by omega)
      exact Nat.div_lt_of_lt_mul this
    have hr_lt : r < 2 ^ e := Nat.mod_lt _ he_pos
    have hdiv_rem : q * 2 ^ e + r = rem10 := by
      have := Nat.div_add_mod rem10 (2 ^ e)
      rw [Nat.mul_comm] at this; exact this
    have heval_step :
        (evalDigits 10 rev.reverse * 10 + q) * 2 ^ e + r = plus1 * ulp10 := by
      calc (evalDigits 10 rev.reverse * 10 + q) * 2 ^ e + r
          = evalDigits 10 rev.reverse * 2 ^ e * 10 + (q * 2 ^ e + r) := by
              rw [Nat.add_mul, Nat.add_assoc, Nat.mul_assoc (evalDigits 10 rev.reverse) 10,
                Nat.mul_comm 10 (2 ^ e), ← Nat.mul_assoc]
        _ = (evalDigits 10 rev.reverse * 2 ^ e + remainder) * 10 := by
              rw [hdiv_rem]; dsimp [rem10]; rw [Nat.add_mul]
        _ = plus1 * ulp10 := by rw [hinv, Nat.mul_assoc]
    have hmod_step : (plus1 * ulp10) % 2 ^ e = r := by
      rw [← heval_step, Nat.mul_comm _ (2 ^ e), Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
    have hthr10_eq : thr10 = delta1 * ulp10 := by
      dsimp [thr10, ulp10]; rw [hthr_eq, Nat.mul_assoc]
    have hthr10_lt : thr10 < plus1 * ulp10 := by
      rw [hthr10_eq]; exact Nat.mul_lt_mul_of_pos_right hdelta_lt (Nat.mul_pos hulp_pos (by omega))
    simp only [grisuFracLoop] at hres
    change (if r < thr10 then
        grisuRoundAndWeed rev q exp r thr10 (plus1vBase * ulp10) (2 ^ e) ulp10
      else
        grisuFracLoop exp e plus1vBase fuel r thr10 ulp10 (q :: rev)) = some (ds, expOut) at hres
    by_cases hstop : r < thr10
    · simp only [hstop, ite_true] at hres
      have hraw := grisuRoundAndWeed_spec hres hq_lt hdigs (fun _ => hhead) heval_step hthr10_lt he_pos
        (Nat.mul_pos hulp_pos (by omega))
      rcases hraw with ⟨hexp, hlen, hds_ne, hds_dig, hds_head, plus1w, hsc, hlo, hhi⟩
      have hs1 : ds.length - rev.length = 1 := by omega
      refine ⟨hexp, by omega, hds_ne, hds_dig, hds_head, ?_, ?_, ?_⟩
      · simp only [hs1, Nat.pow_one]
        exact ⟨plus1w, hsc, hlo, by rw [← hthr10_eq]; exact hhi⟩
      · simp only [hs1, Nat.sub_self, Nat.pow_zero, Nat.mul_one]
        omega
      · intro t ht1 ht2; omega
    · simp only [hstop, ite_false] at hres
      have hrev'_digs : ∀ c ∈ q :: rev, c < 10 := by
        intro c hc
        simp only [List.mem_cons] at hc
        rcases hc with rfl | hmem
        · exact hq_lt
        · exact hdigs c hmem
      have hrev'_head : 1 ≤ (q :: rev).getLast! := by
        cases rev with
        | nil => exact absurd rfl hne
        | cons x xs => dsimp only [List.getLast!]; exact hhead
      have hinv' : evalDigits 10 (q :: rev).reverse * 2 ^ e + r = plus1 * ulp10 := by
        rw [List.reverse_cons, evalDigits_append_singleton]; exact heval_step
      have hrec := ih r thr10 ulp10 (q :: rev) hr_lt hthr10_eq (Nat.mul_pos hulp_pos (by omega))
        hinv' hrev'_digs (by simp) hrev'_head (by rw [← hthr10_eq]; omega) ds expOut hres
      rcases hrec with ⟨hexp, hlen, hds_ne, hds_dig, hds_head, hsc, hlt2e, hmods⟩
      simp only [List.length_cons] at hlen hsc hlt2e hmods
      have hs_eq : ds.length - rev.length = (ds.length - (rev.length + 1)) + 1 := by omega
      have hulp_pow : ulp * 10 ^ (ds.length - rev.length) = ulp10 * 10 ^ (ds.length - (rev.length + 1)) := by
        rw [hs_eq, Nat.pow_succ]; dsimp [ulp10]; ac_rfl
      have hulp_pow1 : ulp * 10 ^ (ds.length - rev.length - 1) =
          ulp10 * 10 ^ (ds.length - (rev.length + 1) - 1) := by
        have hpos_sub : 1 ≤ ds.length - (rev.length + 1) := by omega
        have hsub : ds.length - rev.length - 1 = (ds.length - (rev.length + 1) - 1) + 1 := by omega
        rw [hsub, Nat.pow_succ]; dsimp [ulp10]; ac_rfl
      refine ⟨hexp, by omega, hds_ne, hds_dig, hds_head, ?_, ?_, ?_⟩
      · rw [hulp_pow]; exact hsc
      · rw [hulp_pow1]; exact hlt2e
      · intro t ht1 ht2
        by_cases ht_eq : t = 1
        · subst ht_eq
          simp only [Nat.pow_one]
          change delta1 * ulp10 ≤ (plus1 * ulp10) % 2 ^ e
          rw [hmod_step, ← hthr10_eq]; omega
        · have ht_sub : t = (t - 1) + 1 := by omega
          have hpow_t : ulp * 10 ^ t = ulp10 * 10 ^ (t - 1) := by
            rw [ht_sub, Nat.pow_succ]; dsimp [ulp10]; ac_rfl
          rw [hpow_t]
          exact hmods (t - 1) (by omega) (by omega)

/-- Cancellation of common powers of 10 from Grisu3's scaled bounds into `InDecodedInterval`. -/
private theorem grisu_to_inDecodedInterval {d : Decoded} {w kappa ulpS : Nat} {ck e10 : Int}
    (he10 : e10 = (kappa : Int) - (ulpS : Int) - ck)
    (hlo : (d.mant - d.minus) * (if d.exp ≥ 0 then 2 ^ d.exp.toNat else 1) *
        (if ck ≥ 0 then 10 ^ ck.toNat else 1) * 10 ^ ulpS <
      w * 10 ^ kappa * (if ck ≥ 0 then 1 else 10 ^ (-ck).toNat) *
        (if d.exp ≥ 0 then 1 else 2 ^ (-d.exp).toNat))
    (hhi : w * 10 ^ kappa * (if ck ≥ 0 then 1 else 10 ^ (-ck).toNat) *
        (if d.exp ≥ 0 then 1 else 2 ^ (-d.exp).toNat) <
      (d.mant + d.plus) * (if d.exp ≥ 0 then 2 ^ d.exp.toNat else 1) *
        (if ck ≥ 0 then 10 ^ ck.toNat else 1) * 10 ^ ulpS) :
    InDecodedInterval d true w e10 := by
  simp only [InDecodedInterval, ite_true]
  let lhs2 := if d.exp ≥ 0 then 2 ^ d.exp.toNat else 1
  let rhs2 := if d.exp ≥ 0 then 1 else 2 ^ (-d.exp).toNat
  let P := if ck ≥ 0 then 10 ^ ck.toNat else 1
  let Q := if ck ≥ 0 then 1 else 10 ^ (-ck).toNat
  let N10 := if e10 ≥ 0 then 10 ^ e10.toNat else 1
  let D10 := if e10 ≥ 0 then 1 else 10 ^ (-e10).toNat
  have h10 : P * 10 ^ ulpS * N10 = 10 ^ kappa * Q * D10 := by
    dsimp only [P, Q, N10, D10]
    by_cases hck : ck ≥ 0 <;> by_cases he : e10 ≥ 0 <;>
      simp only [hck, he, ite_true, ite_false, Nat.mul_one, Nat.one_mul] <;>
      repeat rw [← Nat.pow_add]
    · congr 1; omega
    · congr 1; omega
    · congr 1; omega
    · congr 1; omega
  have hN10_pos : 0 < N10 := by dsimp [N10]; split <;> first | exact Nat.zero_lt_one | exact Nat.pow_pos (by omega)
  have hD10_pos : 0 < D10 := by dsimp [D10]; split <;> first | exact Nat.zero_lt_one | exact Nat.pow_pos (by omega)
  have hP_pos : 0 < P := by dsimp [P]; split <;> first | exact Nat.zero_lt_one | exact Nat.pow_pos (by omega)
  have hC_pos : 0 < 10 ^ kappa * Q := Nat.mul_pos (Nat.pow_pos (by omega)) (by dsimp [Q]; split <;> first | exact Nat.zero_lt_one | exact Nat.pow_pos (by omega))
  have hmid_eq : (if e10 ≥ 0 then w * 10 ^ e10.toNat else w) = w * N10 := by
    dsimp [N10]; split <;> simp
  rw [hmid_eq]
  change (d.mant - d.minus) * lhs2 * D10 < w * N10 * rhs2 ∧
    w * N10 * rhs2 < (d.mant + d.plus) * lhs2 * D10
  have hlo' := Nat.mul_lt_mul_of_pos_right hlo hN10_pos
  have hhi' := Nat.mul_lt_mul_of_pos_right hhi hN10_pos
  have ha1 : (d.mant - d.minus) * lhs2 * P * 10 ^ ulpS * N10 =
      ((d.mant - d.minus) * lhs2 * D10) * (10 ^ kappa * Q) := by
    calc (d.mant - d.minus) * lhs2 * P * 10 ^ ulpS * N10
        = (d.mant - d.minus) * lhs2 * (P * 10 ^ ulpS * N10) := by ac_rfl
      _ = (d.mant - d.minus) * lhs2 * (10 ^ kappa * Q * D10) := by rw [h10]
      _ = ((d.mant - d.minus) * lhs2 * D10) * (10 ^ kappa * Q) := by ac_rfl
  have ha2 : w * 10 ^ kappa * Q * rhs2 * N10 = (w * N10 * rhs2) * (10 ^ kappa * Q) := by
    ac_rfl
  have ha3 : (d.mant + d.plus) * lhs2 * P * 10 ^ ulpS * N10 =
      ((d.mant + d.plus) * lhs2 * D10) * (10 ^ kappa * Q) := by
    calc (d.mant + d.plus) * lhs2 * P * 10 ^ ulpS * N10
        = (d.mant + d.plus) * lhs2 * (P * 10 ^ ulpS * N10) := by ac_rfl
      _ = (d.mant + d.plus) * lhs2 * (10 ^ kappa * Q * D10) := by rw [h10]
      _ = ((d.mant + d.plus) * lhs2 * D10) * (10 ^ kappa * Q) := by ac_rfl
  change (d.mant - d.minus) * lhs2 * P * 10 ^ ulpS * N10 < w * 10 ^ kappa * Q * rhs2 * N10 at hlo'
  change w * 10 ^ kappa * Q * rhs2 * N10 < (d.mant + d.plus) * lhs2 * P * 10 ^ ulpS * N10 at hhi'
  rw [ha1, ha2] at hlo'
  rw [ha2, ha3] at hhi'
  exact ⟨Nat.lt_of_mul_lt_mul_right hlo', Nat.lt_of_mul_lt_mul_right hhi'⟩

private theorem mul_gap_helper {a b c d e p : Nat}
    (h1 : a * b < c * d) (h2 : e * d ≤ a * p) (hp : 0 < p) :
    e * b < c * p := by
  have h3 : e * d * b ≤ a * p * b := Nat.mul_le_mul_right b h2
  have h4 : a * b * p < c * d * p := Nat.mul_lt_mul_of_pos_right h1 hp
  have hA : e * d * b = (e * b) * d := by ac_rfl
  have hB : a * p * b = a * b * p := by ac_rfl
  have hC : c * d * p = (c * p) * d := by ac_rfl
  rw [hA, hB] at h3; rw [hC] at h4
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt h3 h4)

private def grisuRoundMul (x : Nat) : Nat :=
  x / 2 ^ 64 + (x % 2 ^ 64) / 2 ^ 63

private theorem grisuRoundMul_bounds (x : Nat) :
    x ≤ grisuRoundMul x * 2 ^ 64 + 2 ^ 63 ∧ grisuRoundMul x * 2 ^ 64 ≤ x + 2 ^ 63 := by
  have hdiv := Nat.div_add_mod x (2 ^ 64)
  have hmod := Nat.mod_lt x (show 0 < 2 ^ 64 by decide)
  have hq : (x % 2 ^ 64) / 2 ^ 63 = 0 ∨ (x % 2 ^ 64) / 2 ^ 63 = 1 := by omega
  rcases hq with h0 | h1
  · simp only [grisuRoundMul, h0]; omega
  · simp only [grisuRoundMul, h1]; omega

private theorem grisu_scaled_bounds {d : Decoded} {lz cf : Nat}
    (hv : DecodedValid d)
    (hlz_ge9 : 9 ≤ lz)
    (hlz_lo : 2 ^ 63 ≤ (d.mant + d.plus) * 2 ^ lz)
    (hlz_hi : (d.mant + d.plus) * 2 ^ lz < 2 ^ 64)
    (hcf_lo : 2 ^ 63 ≤ cf) (hcf_hi : cf < 2 ^ 64 - 2 ^ 55) :
    let plusF := grisuRoundMul ((d.mant + d.plus) * 2 ^ lz * cf)
    let minusF := grisuRoundMul ((d.mant - d.minus) * 2 ^ lz * cf)
    let plus1 := plusF + 1
    let minus1 := minusF - 1
    let delta1 := plus1 - minus1
    2 ^ 62 ≤ plusF ∧
    plus1 < 2 ^ 64 ∧
    (d.mant - d.minus) * 2 ^ lz < (d.mant + d.plus) * 2 ^ lz ∧
    2 ^ 60 ≤ minusF ∧
    (d.plus + d.minus) * 2 ^ lz * cf + 2 ^ 64 ≤ delta1 * 2 ^ 64 ∧
    0 < delta1 ∧
    delta1 < plus1 ∧
    plus1 < delta1 * 10 ^ 16 := by
  dsimp only
  let plusF := grisuRoundMul ((d.mant + d.plus) * 2 ^ lz * cf)
  let minusF := grisuRoundMul ((d.mant - d.minus) * 2 ^ lz * cf)
  let plus1 := plusF + 1
  let minus1 := minusF - 1
  let delta1 := plus1 - minus1
  have hplusF_ge : 2 ^ 62 ≤ plusF := by
    have h1 : 2 ^ 63 * 2 ^ 63 ≤ (d.mant + d.plus) * 2 ^ lz * cf :=
      Nat.mul_le_mul hlz_lo hcf_lo
    have h2 : 2 ^ 62 * 2 ^ 64 = 2 ^ 63 * 2 ^ 63 := by decide
    have h3 : 2 ^ 62 ≤ ((d.mant + d.plus) * 2 ^ lz * cf) / 2 ^ 64 :=
      Nat.le_div_iff_mul_le (by decide) |>.mpr (by rw [h2]; exact h1)
    exact Nat.le_trans h3 (Nat.le_add_right _ _)
  have hplus1_lt : plus1 < 2 ^ 64 := by
    have h1 : (d.mant + d.plus) * 2 ^ lz * cf ≤ (2 ^ 64 - 1) * (2 ^ 64 - 2 ^ 55) :=
      Nat.mul_le_mul (Nat.le_sub_one_of_lt hlz_hi) (Nat.le_of_lt hcf_hi)
    have h2 : ((d.mant + d.plus) * 2 ^ lz * cf) / 2 ^ 64 ≤ 2 ^ 64 - 2 ^ 55 := by
      have hlt_prod : (2 ^ 64 - 1) * (2 ^ 64 - 2 ^ 55) < (2 ^ 64 - 2 ^ 55 + 1) * 2 ^ 64 := by decide
      have hdiv := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.lt_of_le_of_lt h1 hlt_prod)
      omega
    have h3 : (((d.mant + d.plus) * 2 ^ lz * cf) % 2 ^ 64) / 2 ^ 63 ≤ 1 := by
      have := Nat.mod_lt ((d.mant + d.plus) * 2 ^ lz * cf) (show 0 < 2 ^ 64 by decide)
      omega
    have h2_64_sub : (2 ^ 64 - 2 ^ 55) + 1 + 1 < 2 ^ 64 := by decide
    dsimp only [plus1, plusF, grisuRoundMul]; omega
  have hminus_lt_plus : (d.mant - d.minus) * 2 ^ lz < (d.mant + d.plus) * 2 ^ lz :=
    Nat.mul_lt_mul_of_pos_right (by have := hv.hmant_ge; have := hv.hminus_eq; have := hv.hplus_bounds; omega)
      (Nat.pow_pos (by decide))
  have hminusF_ge : 2 ^ 60 ≤ minusF := by
    have h1 : 2 ^ 63 ≤ 3 * ((d.mant - d.minus) * 2 ^ lz) := by
      have := Nat.mul_le_mul_right (2 ^ lz) hv.h3x
      rw [Nat.mul_assoc] at this; exact Nat.le_trans hlz_lo this
    have h2 : 2 ^ 61 ≤ (d.mant - d.minus) * 2 ^ lz := by omega
    have h3 : 2 ^ 61 * 2 ^ 63 ≤ (d.mant - d.minus) * 2 ^ lz * cf :=
      Nat.mul_le_mul h2 hcf_lo
    have h4 : 2 ^ 60 * 2 ^ 64 = 2 ^ 61 * 2 ^ 63 := by decide
    have h5 : 2 ^ 60 ≤ ((d.mant - d.minus) * 2 ^ lz * cf) / 2 ^ 64 :=
      Nat.le_div_iff_mul_le (by decide) |>.mpr (by rw [h4]; exact h3)
    exact Nat.le_trans h5 (Nat.le_add_right _ _)
  have ⟨hp_ge, hp_le⟩ := grisuRoundMul_bounds ((d.mant + d.plus) * 2 ^ lz * cf)
  have ⟨_, hm_le⟩ := grisuRoundMul_bounds ((d.mant - d.minus) * 2 ^ lz * cf)
  have hsub_eq : (d.mant + d.plus) * 2 ^ lz * cf =
      (d.mant - d.minus) * 2 ^ lz * cf + (d.plus + d.minus) * 2 ^ lz * cf := by
    have : d.mant + d.plus = (d.mant - d.minus) + (d.plus + d.minus) := by
      have := hv.hmant_ge; have := hv.hminus_eq; omega
    rw [this, Nat.add_mul, Nat.add_mul]
  have hdiff_ge : (d.plus + d.minus) * 2 ^ lz * cf + 2 ^ 64 ≤ delta1 * 2 ^ 64 := by
    have hpm : minusF ≤ plusF := by
      have hM_lt_P : (d.mant - d.minus) * 2 ^ lz * cf < (d.mant + d.plus) * 2 ^ lz * cf :=
        Nat.mul_lt_mul_of_pos_right hminus_lt_plus (Nat.lt_of_lt_of_le (by decide) hcf_lo)
      have hle_mul : minusF * 2 ^ 64 < (plusF + 1) * 2 ^ 64 := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have := Nat.lt_of_mul_lt_mul_right hle_mul
      omega
    have hdelta_eq : delta1 = plusF - minusF + 2 := by
      have : 1 ≤ minusF := Nat.le_trans (by decide) hminusF_ge
      dsimp only [delta1, plus1, minus1]; omega
    rw [hdelta_eq]
    have hmul_sub : (plusF - minusF + 2) * 2 ^ 64 + minusF * 2 ^ 64 = plusF * 2 ^ 64 + 2 * 2 ^ 64 := by
      rw [Nat.add_mul, Nat.add_right_comm, ← Nat.add_mul, Nat.sub_add_cancel hpm]
    omega
  have hdelta_pos : 0 < delta1 := by
    by_cases hpos : 0 < delta1
    · exact hpos
    · exfalso
      have h0 : delta1 = 0 := by omega
      rw [h0] at hdiff_ge; simp at hdiff_ge
  have hdelta_lt_plus1 : delta1 < plus1 := by
    have : 1 ≤ minus1 := by
      have : 2 ≤ minusF := Nat.le_trans (by decide) hminusF_ge
      dsimp only [minus1]; omega
    dsimp only [delta1]; omega
  have hplus1_lt_delta1_pow16 : plus1 < delta1 * 10 ^ 16 := by
    have hpow53_lt : 2 ^ 53 < 10 ^ 16 := by decide
    suffices hlt53 : plus1 < delta1 * 2 ^ 53 by
      exact Nat.lt_trans hlt53 (Nat.mul_lt_mul_of_pos_left hpow53_lt hdelta_pos)
    have hrat := Nat.mul_le_mul_right (2 ^ lz * cf) hv.hratio
    have hrat' : (d.mant + d.plus) * 2 ^ lz * cf + 2 ^ lz * cf ≤
        (d.plus + d.minus) * 2 ^ lz * cf * 2 ^ 53 := by
      calc (d.mant + d.plus) * 2 ^ lz * cf + 2 ^ lz * cf
          = (d.mant + d.plus) * (2 ^ lz * cf) + 1 * (2 ^ lz * cf) := by
              rw [Nat.one_mul, Nat.mul_assoc]
        _ = (d.mant + d.plus + 1) * (2 ^ lz * cf) := (Nat.add_mul _ _ _).symm
        _ ≤ (d.plus + d.minus) * 2 ^ 53 * (2 ^ lz * cf) := hrat
        _ = (d.plus + d.minus) * 2 ^ lz * cf * 2 ^ 53 := by
              rw [Nat.mul_right_comm (d.plus + d.minus) (2 ^ 53), ← Nat.mul_assoc]
    have hslack : 2 * 2 ^ 64 ≤ 2 ^ lz * cf := by
      have h1 : 2 ^ 9 ≤ 2 ^ lz := Nat.pow_le_pow_right (by decide) hlz_ge9
      have h2 : 2 ^ 9 * 2 ^ 63 ≤ 2 ^ lz * cf := Nat.mul_le_mul h1 hcf_lo
      have h3 : 2 * 2 ^ 64 ≤ 2 ^ 9 * 2 ^ 63 := by decide
      exact Nat.le_trans h3 h2
    have h53 : ((d.plus + d.minus) * 2 ^ lz * cf + 2 ^ 64) * 2 ^ 53 ≤ delta1 * 2 ^ 64 * 2 ^ 53 :=
      Nat.mul_le_mul_right _ hdiff_ge
    rw [Nat.add_mul] at h53
    have h1 : plus1 * 2 ^ 64 = plusF * 2 ^ 64 + 2 ^ 64 := by dsimp only [plus1]; rw [Nat.add_mul, Nat.one_mul]
    have h2 : delta1 * 2 ^ 53 * 2 ^ 64 = delta1 * 2 ^ 64 * 2 ^ 53 := by
      rw [Nat.mul_right_comm]
    have hlt64 : plus1 * 2 ^ 64 < delta1 * 2 ^ 53 * 2 ^ 64 := by
      have h2_63_lt : (2 ^ 63 : Nat) < 2 ^ 64 := by decide
      have hstep1 : plus1 * 2 ^ 64 < (d.mant + d.plus) * 2 ^ lz * cf + 2 * 2 ^ 64 := by omega
      have hstep2 : (d.mant + d.plus) * 2 ^ lz * cf + 2 * 2 ^ 64 ≤
          (d.plus + d.minus) * 2 ^ lz * cf * 2 ^ 53 :=
        Nat.le_trans (Nat.add_le_add_left hslack _) hrat'
      have hstep3 : (d.plus + d.minus) * 2 ^ lz * cf * 2 ^ 53 ≤ delta1 * 2 ^ 53 * 2 ^ 64 := by
        rw [h2]; exact Nat.le_trans (Nat.le_add_right _ _) h53
      exact Nat.lt_of_lt_of_le hstep1 (Nat.le_trans hstep2 hstep3)
    exact Nat.lt_of_mul_lt_mul_right hlt64
  exact ⟨hplusF_ge, hplus1_lt, hminus_lt_plus, hminusF_ge, hdiff_ge,
    hdelta_pos, hdelta_lt_plus1, hplus1_lt_delta1_pow16⟩

private theorem grisu_delta_gap {d : Decoded} {ck : Int} {e plus1 minus1 : Nat}
    (hv : DecodedValid d) (hmp : minus1 ≤ plus1)
    (herr_plus2 : (d.mant + d.plus) * (if d.exp ≥ 0 then 2 ^ d.exp.toNat else 1) *
      (if ck ≥ 0 then 10 ^ ck.toNat else 1) * 2 ^ e <
      plus1 * (if ck ≥ 0 then 1 else 10 ^ (-ck).toNat) * (if d.exp ≥ 0 then 1 else 2 ^ (-d.exp).toNat))
    (herr_minus1 : minus1 * (if ck ≥ 0 then 1 else 10 ^ (-ck).toNat) * (if d.exp ≥ 0 then 1 else 2 ^ (-d.exp).toNat) <
      (d.mant - d.minus) * (if d.exp ≥ 0 then 2 ^ d.exp.toNat else 1) *
      (if ck ≥ 0 then 10 ^ ck.toNat else 1) * 2 ^ e) :
    3 * (if ck ≥ 0 then 10 ^ ck.toNat else 1) * 2 ^ e <
      (plus1 - minus1) * (if ck ≥ 0 then 1 else 10 ^ (-ck).toNat) * 2 ^ 1076 := by
  let lhs2 := if d.exp ≥ 0 then 2 ^ d.exp.toNat else 1
  let rhs2 := if d.exp ≥ 0 then 1 else 2 ^ (-d.exp).toNat
  let P := if ck ≥ 0 then 10 ^ ck.toNat else 1
  let Q := if ck ≥ 0 then 1 else 10 ^ (-ck).toNat
  have hsub : (d.mant + d.plus) * lhs2 * P * 2 ^ e =
      (d.mant - d.minus) * lhs2 * P * 2 ^ e + (d.plus + d.minus) * lhs2 * P * 2 ^ e := by
    have : d.mant + d.plus = (d.mant - d.minus) + (d.plus + d.minus) := by
      have := hv.hmant_ge; have := hv.hminus_eq; omega
    rw [this, Nat.add_mul, Nat.add_mul, Nat.add_mul]
  have hgap1 : (d.plus + d.minus) * lhs2 * P * 2 ^ e < (plus1 - minus1) * Q * rhs2 := by
    have h1 : (d.mant + d.plus) * lhs2 * P * 2 ^ e < plus1 * Q * rhs2 := herr_plus2
    have h2 : minus1 * Q * rhs2 < (d.mant - d.minus) * lhs2 * P * 2 ^ e := herr_minus1
    have hdm : (plus1 - minus1) * Q * rhs2 + minus1 * Q * rhs2 = plus1 * Q * rhs2 := by
      rw [← Nat.add_mul, ← Nat.add_mul, Nat.sub_add_cancel hmp]
    omega
  have hgap1' : ((d.plus + d.minus) * lhs2) * (P * 2 ^ e) < ((plus1 - minus1) * Q) * rhs2 := by
    rw [← Nat.mul_assoc]; exact hgap1
  have hres := mul_gap_helper hgap1' hv.hgap_lo (Nat.pow_pos (by decide))
  rw [Nat.mul_assoc 3 P (2 ^ e)]; exact hres

private theorem grisu_interval_of_witness {d : Decoded} {ck expVal : Int}
    {e plusF minusF maxKappa w kRem ulpS plus1w : Nat}
    (hplusF_pos : 1 ≤ plusF) (hminusF_ge2 : 2 ≤ minusF)
    (hmp : minusF - 1 ≤ plusF + 1)
    (herr_plus1 : (plusF - 1) * (if ck ≥ 0 then 1 else 10 ^ (-ck).toNat) *
      (if d.exp ≥ 0 then 1 else 2 ^ (-d.exp).toNat) <
      (d.mant + d.plus) * (if d.exp ≥ 0 then 2 ^ d.exp.toNat else 1) *
      (if ck ≥ 0 then 10 ^ ck.toNat else 1) * 2 ^ e)
    (herr_minus2 : (d.mant - d.minus) * (if d.exp ≥ 0 then 2 ^ d.exp.toNat else 1) *
      (if ck ≥ 0 then 10 ^ ck.toNat else 1) * 2 ^ e <
      (minusF + 1) * (if ck ≥ 0 then 1 else 10 ^ (-ck).toNat) *
      (if d.exp ≥ 0 then 1 else 2 ^ (-d.exp).toNat))
    (hsc : w * (10 ^ kRem * 2 ^ e) + plus1w = (plusF + 1) * 10 ^ ulpS)
    (hsafe1 : 2 * 10 ^ ulpS ≤ plus1w)
    (hsafe2 : plus1w + 4 * 10 ^ ulpS ≤ (plusF + 1 - (minusF - 1)) * 10 ^ ulpS)
    (hexp_eq : expVal - ((maxKappa + 1 - kRem + ulpS : Nat) : Int) = (kRem : Int) - (ulpS : Int) - ck) :
    InDecodedInterval d true w (expVal - ((maxKappa + 1 - kRem + ulpS : Nat) : Int)) := by
  let lhs2 := if d.exp ≥ 0 then 2 ^ d.exp.toNat else 1
  let rhs2 := if d.exp ≥ 0 then 1 else 2 ^ (-d.exp).toNat
  let P := if ck ≥ 0 then 10 ^ ck.toNat else 1
  let Q := if ck ≥ 0 then 1 else 10 ^ (-ck).toNat
  have hQ_pos : 0 < Q := by dsimp [Q]; split <;> first | exact Nat.zero_lt_one | exact Nat.pow_pos (by decide)
  have hrhs2_pos : 0 < rhs2 := by dsimp [rhs2]; split <;> first | exact Nat.zero_lt_one | exact Nat.pow_pos (by decide)
  have h10s_pos : 0 < 10 ^ ulpS := Nat.pow_pos (by decide)
  have hup_w : w * (10 ^ kRem * 2 ^ e) ≤ (plusF - 1) * 10 ^ ulpS := by
    have : (plusF + 1) * 10 ^ ulpS = (plusF - 1) * 10 ^ ulpS + 2 * 10 ^ ulpS := by
      rw [← Nat.add_mul, show plusF - 1 + 2 = plusF + 1 by omega]
    omega
  have hlo_w : (minusF + 1) * 10 ^ ulpS < w * (10 ^ kRem * 2 ^ e) := by
    have h1 : (plusF + 1 - (minusF - 1)) * 10 ^ ulpS + (minusF - 1) * 10 ^ ulpS = (plusF + 1) * 10 ^ ulpS := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hmp]
    have h2 : (minusF + 1) * 10 ^ ulpS + 2 * 10 ^ ulpS = (minusF - 1 + 4) * 10 ^ ulpS := by
      rw [← Nat.add_mul, show minusF + 1 + 2 = minusF - 1 + 4 by omega]
    have h3 : (minusF - 1 + 4) * 10 ^ ulpS = (minusF - 1) * 10 ^ ulpS + 4 * 10 ^ ulpS :=
      Nat.add_mul _ _ _
    omega
  have hlo_s : (d.mant - d.minus) * lhs2 * P * 2 ^ e * 10 ^ ulpS <
      w * 10 ^ kRem * 2 ^ e * Q * rhs2 := by
    have a := Nat.mul_lt_mul_of_pos_right herr_minus2 h10s_pos
    have b := Nat.mul_lt_mul_of_pos_right hlo_w (Nat.mul_pos hQ_pos hrhs2_pos)
    have ha : (minusF + 1) * Q * rhs2 * 10 ^ ulpS = (minusF + 1) * 10 ^ ulpS * (Q * rhs2) := by
      rw [Nat.mul_assoc (minusF + 1) Q rhs2, Nat.mul_right_comm (minusF + 1)]
    have hb : w * (10 ^ kRem * 2 ^ e) * (Q * rhs2) = w * 10 ^ kRem * 2 ^ e * Q * rhs2 := by
      simp only [Nat.mul_assoc]
    rw [ha] at a; rw [hb] at b
    exact Nat.lt_trans a b
  have hhi_s : w * 10 ^ kRem * 2 ^ e * Q * rhs2 <
      (d.mant + d.plus) * lhs2 * P * 2 ^ e * 10 ^ ulpS := by
    have a := Nat.mul_lt_mul_of_pos_right herr_plus1 h10s_pos
    have b := Nat.mul_le_mul_right (Q * rhs2) hup_w
    have ha : (plusF - 1) * Q * rhs2 * 10 ^ ulpS = (plusF - 1) * 10 ^ ulpS * (Q * rhs2) := by
      rw [Nat.mul_assoc (plusF - 1) Q rhs2, Nat.mul_right_comm (plusF - 1)]
    have hb : w * (10 ^ kRem * 2 ^ e) * (Q * rhs2) = w * 10 ^ kRem * 2 ^ e * Q * rhs2 := by
      simp only [Nat.mul_assoc]
    rw [ha] at a; rw [hb] at b
    exact Nat.lt_of_le_of_lt b a
  have hcancel_lo : (d.mant - d.minus) * lhs2 * P * 10 ^ ulpS < w * 10 ^ kRem * Q * rhs2 := by
    apply Nat.lt_of_mul_lt_mul_right (a := 2 ^ e)
    have hl : (d.mant - d.minus) * lhs2 * P * 10 ^ ulpS * 2 ^ e =
        (d.mant - d.minus) * lhs2 * P * 2 ^ e * 10 ^ ulpS := by rw [Nat.mul_right_comm]
    have hr : w * 10 ^ kRem * Q * rhs2 * 2 ^ e = w * 10 ^ kRem * 2 ^ e * Q * rhs2 := by
      rw [Nat.mul_right_comm (w * 10 ^ kRem * Q), Nat.mul_right_comm (w * 10 ^ kRem)]
    rw [hl, hr]; exact hlo_s
  have hcancel_hi : w * 10 ^ kRem * Q * rhs2 < (d.mant + d.plus) * lhs2 * P * 10 ^ ulpS := by
    apply Nat.lt_of_mul_lt_mul_right (a := 2 ^ e)
    have hl : w * 10 ^ kRem * Q * rhs2 * 2 ^ e = w * 10 ^ kRem * 2 ^ e * Q * rhs2 := by
      rw [Nat.mul_right_comm (w * 10 ^ kRem * Q), Nat.mul_right_comm (w * 10 ^ kRem)]
    have hr : (d.mant + d.plus) * lhs2 * P * 10 ^ ulpS * 2 ^ e =
        (d.mant + d.plus) * lhs2 * P * 2 ^ e * 10 ^ ulpS := by rw [Nat.mul_right_comm]
    rw [hl, hr]; exact hhi_s
  exact grisu_to_inDecodedInterval hexp_eq hcancel_lo hcancel_hi

private theorem grisu_324_gap {ck : Int} {e delta1 j s : Nat}
    (hdelta_gap : 3 * (if ck ≥ 0 then 10 ^ ck.toNat else 1) * 2 ^ e <
      delta1 * (if ck ≥ 0 then 1 else 10 ^ (-ck).toNat) * 2 ^ 1076)
    (hle : (j : Int) - (s : Int) - ck ≤ -324) :
    10 ^ j * 2 ^ e < delta1 * 10 ^ s := by
  let P := if ck ≥ 0 then 10 ^ ck.toNat else 1
  let Q := if ck ≥ 0 then 1 else 10 ^ (-ck).toNat
  have hQ_pos : 0 < Q := by dsimp [Q]; split <;> first | exact Nat.zero_lt_one | exact Nat.pow_pos (by decide)
  have he_pos : 0 < 2 ^ e := Nat.pow_pos (by decide)
  have hpow := pow2_1076_lt_pow10_324
  have h10_ge : Q * 10 ^ j * 10 ^ 324 ≤ P * 10 ^ s := by
    dsimp only [P, Q]
    by_cases hck : ck ≥ 0
    · simp only [hck, ite_true, Nat.one_mul]
      rw [← Nat.pow_add, ← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    · simp only [hck, ite_false, Nat.one_mul]
      rw [← Nat.pow_add, ← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
  have h1 : Q * 10 ^ j * 2 ^ 1076 < P * 10 ^ s :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hpow (Nat.mul_pos hQ_pos (Nat.pow_pos (by decide)))) h10_ge
  have h2 : Q * 10 ^ j * 2 ^ 1076 * (3 * 2 ^ e) < P * 10 ^ s * (3 * 2 ^ e) :=
    Nat.mul_lt_mul_of_pos_right h1 (Nat.mul_pos (by decide) he_pos)
  have h3 : 3 * P * 2 ^ e * 10 ^ s < delta1 * Q * 2 ^ 1076 * 10 ^ s :=
    Nat.mul_lt_mul_of_pos_right hdelta_gap (Nat.pow_pos (by decide))
  have hA : P * 10 ^ s * (3 * 2 ^ e) = 3 * P * 2 ^ e * 10 ^ s := by
    rw [Nat.mul_right_comm P (10 ^ s), Nat.mul_comm P (3 * 2 ^ e), Nat.mul_assoc 3,
        Nat.mul_comm (2 ^ e) P, ← Nat.mul_assoc 3]
  have hB : Q * 10 ^ j * 2 ^ 1076 * (3 * 2 ^ e) = 3 * (10 ^ j * 2 ^ e) * (Q * 2 ^ 1076) := by
    generalize 2 ^ 1076 = p1076
    rw [Nat.mul_right_comm Q (10 ^ j) p1076, Nat.mul_assoc (Q * p1076) (10 ^ j),
        Nat.mul_comm (Q * p1076), Nat.mul_left_comm (10 ^ j) 3 (2 ^ e), Nat.mul_assoc 3]
  have hC : delta1 * Q * 2 ^ 1076 * 10 ^ s = (delta1 * 10 ^ s) * (Q * 2 ^ 1076) := by
    generalize 2 ^ 1076 = p1076
    rw [Nat.mul_assoc delta1 Q p1076, Nat.mul_right_comm delta1]
  have hlt3 : 3 * (10 ^ j * 2 ^ e) * (Q * 2 ^ 1076) < (delta1 * 10 ^ s) * (Q * 2 ^ 1076) := by
    rw [← hB, ← hC]; exact Nat.lt_trans (by rw [← hA]; exact h2) h3
  have hlt4 := Nat.lt_of_mul_lt_mul_right hlt3
  omega

private theorem grisu_exactInt_ck_nonneg {d : Decoded} {ck : Int}
    {e plus1 minus1 maxKappa N : Nat}
    (hv : DecodedValid d) (hck : ck ≥ 0) (hN_pos : 0 < N)
    (hN_eq : d.mant * (if d.exp ≥ 0 then 2 ^ d.exp.toNat else 1) =
      N * (if d.exp ≥ 0 then 1 else 2 ^ (-d.exp).toNat))
    (herr_minus1 : minus1 * (if ck ≥ 0 then 1 else 10 ^ (-ck).toNat) *
      (if d.exp ≥ 0 then 1 else 2 ^ (-d.exp).toNat) <
      (d.mant - d.minus) * (if d.exp ≥ 0 then 2 ^ d.exp.toNat else 1) *
      (if ck ≥ 0 then 10 ^ ck.toNat else 1) * 2 ^ e)
    (herr_plus2 : (d.mant + d.plus) * (if d.exp ≥ 0 then 2 ^ d.exp.toNat else 1) *
      (if ck ≥ 0 then 10 ^ ck.toNat else 1) * 2 ^ e <
      plus1 * (if ck ≥ 0 then 1 else 10 ^ (-ck).toNat) *
      (if d.exp ≥ 0 then 1 else 2 ^ (-d.exp).toNat))
    (hmk_hi : plus1 / 2 ^ e < 10 ^ (maxKappa + 1)) :
    ck.toNat ≤ maxKappa ∧ plus1 % (10 ^ ck.toNat * 2 ^ e) < plus1 - minus1 := by
  let lhs2 := if d.exp ≥ 0 then 2 ^ d.exp.toNat else 1
  let rhs2 := if d.exp ≥ 0 then 1 else 2 ^ (-d.exp).toNat
  have he_pos : 0 < 2 ^ e := Nat.pow_pos (by decide)
  have hlhs2_pos : 0 < lhs2 := by dsimp [lhs2]; split <;> first | exact Nat.zero_lt_one | exact Nat.pow_pos (by decide)
  simp only [hck, ite_true, Nat.mul_one] at herr_minus1 herr_plus2
  have hloN' : minus1 < N * (10 ^ ck.toNat * 2 ^ e) := by
    have h2 : (d.mant - d.minus) * lhs2 < d.mant * lhs2 :=
      Nat.mul_lt_mul_of_pos_right (by have := hv.hmant_ge; have := hv.hminus_eq; omega) hlhs2_pos
    have h3 := Nat.mul_lt_mul_of_pos_right h2 (Nat.mul_pos (Nat.pow_pos (a := 10) (n := ck.toNat) (by decide)) he_pos)
    rw [hN_eq] at h3
    apply Nat.lt_of_mul_lt_mul_right (a := rhs2)
    rw [Nat.mul_right_comm N (10 ^ ck.toNat * 2 ^ e) rhs2]
    rw [Nat.mul_assoc ((d.mant - d.minus) * lhs2)] at herr_minus1
    exact Nat.lt_trans herr_minus1 h3
  have hhiN' : N * (10 ^ ck.toNat * 2 ^ e) < plus1 := by
    have h2 : d.mant * lhs2 < (d.mant + d.plus) * lhs2 :=
      Nat.mul_lt_mul_of_pos_right (by have := hv.hplus_bounds; omega) hlhs2_pos
    have h3 := Nat.mul_lt_mul_of_pos_right h2 (Nat.mul_pos (Nat.pow_pos (a := 10) (n := ck.toNat) (by decide)) he_pos)
    rw [hN_eq] at h3
    apply Nat.lt_of_mul_lt_mul_right (a := rhs2)
    rw [Nat.mul_right_comm N (10 ^ ck.toNat * 2 ^ e) rhs2]
    rw [Nat.mul_assoc ((d.mant + d.plus) * lhs2)] at herr_plus2
    exact Nat.lt_trans h3 herr_plus2
  have hck_le_mk : ck.toNat ≤ maxKappa := by
    by_cases hok : ck.toNat ≤ maxKappa
    · exact hok
    · exfalso
      have h1 : 10 ^ (maxKappa + 1) ≤ 10 ^ ck.toNat := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : 10 ^ (maxKappa + 1) * 2 ^ e ≤ N * (10 ^ ck.toNat * 2 ^ e) := by
        calc 10 ^ (maxKappa + 1) * 2 ^ e ≤ 10 ^ ck.toNat * 2 ^ e := Nat.mul_le_mul_right _ h1
          _ = 1 * (10 ^ ck.toNat * 2 ^ e) := (Nat.one_mul _).symm
          _ ≤ N * (10 ^ ck.toNat * 2 ^ e) := Nat.mul_le_mul_right _ hN_pos
      have h3 : plus1 < 10 ^ (maxKappa + 1) * 2 ^ e := by
        have hdm := Nat.div_add_mod plus1 (2 ^ e)
        have hml := Nat.mod_lt plus1 he_pos
        rw [Nat.mul_comm] at hdm
        have hle := Nat.mul_le_mul_right (2 ^ e) (Nat.succ_le_of_lt hmk_hi)
        rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] at hle; omega
      omega
  have hmod_lt : plus1 % (10 ^ ck.toNat * 2 ^ e) < plus1 - minus1 := by
    have hdiv := Nat.div_add_mod plus1 (10 ^ ck.toNat * 2 ^ e)
    have hq_ge : N ≤ plus1 / (10 ^ ck.toNat * 2 ^ e) :=
      Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.pow_pos (by decide)) he_pos) |>.mpr (Nat.le_of_lt hhiN')
    have hmul_ge : N * (10 ^ ck.toNat * 2 ^ e) ≤ (plus1 / (10 ^ ck.toNat * 2 ^ e)) * (10 ^ ck.toNat * 2 ^ e) :=
      Nat.mul_le_mul_right _ hq_ge
    rw [Nat.mul_comm] at hdiv
    omega
  exact ⟨hck_le_mk, hmod_lt⟩

private theorem grisu_exactInt_ck_neg {d : Decoded} {ck : Int}
    {e plus1 minus1 N : Nat}
    (hv : DecodedValid d) (hck : ¬(ck ≥ 0))
    (hmp : minus1 ≤ plus1)
    (hN_eq : d.mant * (if d.exp ≥ 0 then 2 ^ d.exp.toNat else 1) =
      N * (if d.exp ≥ 0 then 1 else 2 ^ (-d.exp).toNat))
    (herr_minus1 : minus1 * (if ck ≥ 0 then 1 else 10 ^ (-ck).toNat) *
      (if d.exp ≥ 0 then 1 else 2 ^ (-d.exp).toNat) <
      (d.mant - d.minus) * (if d.exp ≥ 0 then 2 ^ d.exp.toNat else 1) *
      (if ck ≥ 0 then 10 ^ ck.toNat else 1) * 2 ^ e)
    (herr_plus2 : (d.mant + d.plus) * (if d.exp ≥ 0 then 2 ^ d.exp.toNat else 1) *
      (if ck ≥ 0 then 10 ^ ck.toNat else 1) * 2 ^ e <
      plus1 * (if ck ≥ 0 then 1 else 10 ^ (-ck).toNat) *
      (if d.exp ≥ 0 then 1 else 2 ^ (-d.exp).toNat)) :
    (plus1 * 10 ^ (-ck).toNat) % 2 ^ e < (plus1 - minus1) * 10 ^ (-ck).toNat := by
  let lhs2 := if d.exp ≥ 0 then 2 ^ d.exp.toNat else 1
  let rhs2 := if d.exp ≥ 0 then 1 else 2 ^ (-d.exp).toNat
  have he_pos : 0 < 2 ^ e := Nat.pow_pos (by decide)
  have hlhs2_pos : 0 < lhs2 := by dsimp [lhs2]; split <;> first | exact Nat.zero_lt_one | exact Nat.pow_pos (by decide)
  simp only [hck, ite_false, Nat.mul_one] at herr_minus1 herr_plus2
  have hloN' : minus1 * 10 ^ (-ck).toNat < N * 2 ^ e := by
    have h2 : (d.mant - d.minus) * lhs2 < d.mant * lhs2 :=
      Nat.mul_lt_mul_of_pos_right (by have := hv.hmant_ge; have := hv.hminus_eq; omega) hlhs2_pos
    have h3 := Nat.mul_lt_mul_of_pos_right h2 he_pos
    rw [hN_eq] at h3
    apply Nat.lt_of_mul_lt_mul_right (a := rhs2)
    rw [Nat.mul_right_comm N (2 ^ e) rhs2]
    exact Nat.lt_trans herr_minus1 h3
  have hhiN' : N * 2 ^ e < plus1 * 10 ^ (-ck).toNat := by
    have h2 : d.mant * lhs2 < (d.mant + d.plus) * lhs2 :=
      Nat.mul_lt_mul_of_pos_right (by have := hv.hplus_bounds; omega) hlhs2_pos
    have h3 := Nat.mul_lt_mul_of_pos_right h2 he_pos
    rw [hN_eq] at h3
    apply Nat.lt_of_mul_lt_mul_right (a := rhs2)
    rw [Nat.mul_right_comm N (2 ^ e) rhs2]
    exact Nat.lt_trans h3 herr_plus2
  have hdiv := Nat.div_add_mod (plus1 * 10 ^ (-ck).toNat) (2 ^ e)
  have hq_ge : N ≤ (plus1 * 10 ^ (-ck).toNat) / 2 ^ e :=
    Nat.le_div_iff_mul_le he_pos |>.mpr (Nat.le_of_lt hhiN')
  have hmul_ge : N * 2 ^ e ≤ ((plus1 * 10 ^ (-ck).toNat) / 2 ^ e) * 2 ^ e :=
    Nat.mul_le_mul_right _ hq_ge
  have hdm : (plus1 - minus1) * 10 ^ (-ck).toNat + minus1 * 10 ^ (-ck).toNat =
      plus1 * 10 ^ (-ck).toNat := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hmp]
  rw [Nat.mul_comm] at hdiv
  omega

private theorem grisu_inl_sound {bits : BitVec 64} {sign : Bool} {d : Decoded}
    {ck expVal : Int} {e plusF minusF vF maxKappa : Nat}
    {opt : Option (List Nat × Int)} {ds : List Nat} {exp : Int}
    (hdec : decodeF64 bits = (sign, .finite d))
    (hv : DecodedValid d)
    (hplusF_pos : 1 ≤ plusF) (hminusF_ge2 : 2 ≤ minusF)
    (hmp_le : minusF - 1 ≤ plusF + 1)
    (hdelta_lt_plus1 : plusF + 1 - (minusF - 1) < plusF + 1)
    (hmk_le : maxKappa ≤ 9)
    (hmk_hi : (plusF + 1) / 2 ^ e < 10 ^ (maxKappa + 1))
    (hexpVal : expVal = (maxKappa : Int) - ck + 1)
    (herr_plus : (plusF - 1) * (if ck ≥ 0 then 1 else 10 ^ (-ck).toNat) *
        (if d.exp ≥ 0 then 1 else 2 ^ (-d.exp).toNat) <
        (d.mant + d.plus) * (if d.exp ≥ 0 then 2 ^ d.exp.toNat else 1) *
        (if ck ≥ 0 then 10 ^ ck.toNat else 1) * 2 ^ e ∧
      (d.mant + d.plus) * (if d.exp ≥ 0 then 2 ^ d.exp.toNat else 1) *
        (if ck ≥ 0 then 10 ^ ck.toNat else 1) * 2 ^ e <
        (plusF + 1) * (if ck ≥ 0 then 1 else 10 ^ (-ck).toNat) *
        (if d.exp ≥ 0 then 1 else 2 ^ (-d.exp).toNat))
    (herr_minus : (minusF - 1) * (if ck ≥ 0 then 1 else 10 ^ (-ck).toNat) *
        (if d.exp ≥ 0 then 1 else 2 ^ (-d.exp).toNat) <
        (d.mant - d.minus) * (if d.exp ≥ 0 then 2 ^ d.exp.toNat else 1) *
        (if ck ≥ 0 then 10 ^ ck.toNat else 1) * 2 ^ e ∧
      (d.mant - d.minus) * (if d.exp ≥ 0 then 2 ^ d.exp.toNat else 1) *
        (if ck ≥ 0 then 10 ^ ck.toNat else 1) * 2 ^ e <
        (minusF + 1) * (if ck ≥ 0 then 1 else 10 ^ (-ck).toNat) *
        (if d.exp ≥ 0 then 1 else 2 ^ (-d.exp).toNat))
    (hdelta_gap : 3 * (if ck ≥ 0 then 10 ^ ck.toNat else 1) * 2 ^ e <
      (plusF + 1 - (minusF - 1)) * (if ck ≥ 0 then 1 else 10 ^ (-ck).toNat) * 2 ^ 1076)
    (hcall : grisuIntLoop expVal e ((plusF + 1) % 2 ^ e) (plusF + 1 - (minusF - 1)) (plusF + 1 - vF) maxKappa ((plusF + 1) / 2 ^ e) [] = .inl opt)
    (hgr : opt = some (ds, exp))
    (hspec1 : ∀ j ≤ maxKappa, (plusF + 1) % (10 ^ j * 2 ^ e) < plusF + 1 - (minusF - 1) →
      ∀ opt', grisuIntLoop expVal e ((plusF + 1) % 2 ^ e) (plusF + 1 - (minusF - 1)) (plusF + 1 - vF) maxKappa ((plusF + 1) / 2 ^ e) [] = .inl opt' →
      ∀ ds' exp', opt' = some (ds', exp') → ds'.length ≤ 0 + (maxKappa + 1 - j))
    (hspec2 : exp = expVal ∧
      0 + 1 ≤ ds.length ∧ ds.length ≤ 0 + (maxKappa + 1) ∧
      ds ≠ [] ∧ (∀ c ∈ ds, c < 10) ∧ 1 ≤ ds.head! ∧
      (∃ plus1w, evalDigits 10 ds * (10 ^ (0 + maxKappa + 1 - ds.length) * 2 ^ e) + plus1w = plusF + 1 ∧
        2 ≤ plus1w ∧ plus1w + 4 ≤ plusF + 1 - (minusF - 1)) ∧
      (∀ j, 0 + maxKappa + 1 - ds.length < j → j ≤ maxKappa →
        plusF + 1 - (minusF - 1) ≤ (plusF + 1) % (10 ^ j * 2 ^ e))) :
    ds ≠ [] ∧ (∀ c ∈ ds, c < 10) ∧ 1 ≤ ds.head! ∧ ds.length ≤ 17 ∧
    exp ≤ 309 ∧ (ds.length : Int) - exp ≤ 324 ∧
    InDecodedInterval d true (evalDigits 10 ds) (exp - ds.length) ∧
    (isExactIntF64 bits = true → (ds.length : Int) ≤ exp) := by
  have he_pos : 0 < 2 ^ e := Nat.pow_pos (by decide)
  rcases hspec2 with ⟨hexp_eq, hlen1, hlen2, hne, hdigs, hhead, ⟨plus1w, hsc, hlo, hhi⟩, hmod_ge⟩
  simp only [Nat.zero_add] at hlen1 hlen2 hsc hmod_ge
  let kRem := maxKappa + 1 - ds.length
  have hds_eq : ds.length = maxKappa + 1 - kRem + 0 := by omega
  have hin := grisu_interval_of_witness (expVal := expVal) (e := e) (plusF := plusF) (minusF := minusF) (maxKappa := maxKappa)
    (w := evalDigits 10 ds) (kRem := kRem) (ulpS := 0) (plus1w := plus1w)
    hplusF_pos hminusF_ge2 hmp_le herr_plus.1 herr_minus.2
    (by simpa [kRem] using hsc) (by omega) (by omega) (by dsimp [kRem]; omega)
  rw [← hds_eq] at hin
  subst exp
  have hexp_le := exp_le_309_of_inDecodedInterval hv.hhi_max hne hhead (inDecodedInterval_weaken hin)
  have h324 : (ds.length : Int) - expVal ≤ 324 := by
    by_cases hok : (ds.length : Int) - expVal ≤ 324
    · exact hok
    · exfalso
      by_cases hlen_eq1 : ds.length = 1
      · have h1 : plusF + 1 < 10 ^ (maxKappa + 1) * 2 ^ e := by
          have hdm := Nat.div_add_mod (plusF + 1) (2 ^ e)
          have hml := Nat.mod_lt (plusF + 1) he_pos
          rw [Nat.mul_comm] at hdm
          have hle := Nat.mul_le_mul_right (2 ^ e) (Nat.succ_le_of_lt hmk_hi)
          rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] at hle; omega
        have h2 : plusF + 1 - (minusF - 1) < 10 ^ (maxKappa + 1) * 2 ^ e := Nat.lt_trans hdelta_lt_plus1 h1
        have hgap := grisu_324_gap hdelta_gap (j := maxKappa + 1) (s := 0) (by omega)
        simp only [Nat.pow_zero, Nat.mul_one] at hgap
        exact Nat.lt_asymm h2 hgap
      · have hj_le : kRem + 1 ≤ maxKappa := by omega
        have hprev := hmod_ge (kRem + 1) (by omega) hj_le
        have hlt_mod : (plusF + 1) % (10 ^ (kRem + 1) * 2 ^ e) < 10 ^ (kRem + 1) * 2 ^ e :=
          Nat.mod_lt _ (Nat.mul_pos (Nat.pow_pos (by decide)) he_pos)
        have hgap := grisu_324_gap hdelta_gap (j := kRem + 1) (s := 0) (by dsimp [kRem]; omega)
        simp only [Nat.pow_zero, Nat.mul_one] at hgap
        exact Nat.not_le_of_gt (Nat.lt_trans hlt_mod hgap) hprev
  have hint_le : isExactIntF64 bits = true → (ds.length : Int) ≤ expVal := by
    intro hint
    rcases isExactIntF64_spec hdec hint with ⟨N, hN_pos, hN_eq⟩
    by_cases hck : ck ≥ 0
    · have ⟨hck_le_mk, hmod_lt⟩ := grisu_exactInt_ck_nonneg hv hck hN_pos hN_eq herr_minus.1 herr_plus.2 hmk_hi
      have hlen_le := hspec1 ck.toNat hck_le_mk hmod_lt opt hcall ds expVal hgr
      simp only [Nat.zero_add] at hlen_le
      omega
    · omega
  exact ⟨hne, hdigs, hhead, by omega, hexp_le, h324, hin, hint_le⟩

private theorem grisu_inr_sound {bits : BitVec 64} {sign : Bool} {d : Decoded}
    {ck expVal : Int} {e plusF minusF vF maxKappa : Nat}
    {rev ds : List Nat} {exp : Int}
    (hdec : decodeF64 bits = (sign, .finite d))
    (hv : DecodedValid d)
    (hplusF_pos : 1 ≤ plusF) (hminusF_ge2 : 2 ≤ minusF)
    (hmp_le : minusF - 1 ≤ plusF + 1)
    (hdelta_pos : 0 < plusF + 1 - (minusF - 1))
    (hdelta_lt_plus1 : plusF + 1 - (minusF - 1) < plusF + 1)
    (hplus1_lt_delta1_pow16 : plusF + 1 < (plusF + 1 - (minusF - 1)) * 10 ^ 16)
    (hmk_lo : 10 ^ maxKappa ≤ (plusF + 1) / 2 ^ e)
    (hmk_hi : (plusF + 1) / 2 ^ e < 10 ^ (maxKappa + 1))
    (hexpVal : expVal = (maxKappa : Int) - ck + 1)
    (herr_plus : (plusF - 1) * (if ck ≥ 0 then 1 else 10 ^ (-ck).toNat) *
        (if d.exp ≥ 0 then 1 else 2 ^ (-d.exp).toNat) <
        (d.mant + d.plus) * (if d.exp ≥ 0 then 2 ^ d.exp.toNat else 1) *
        (if ck ≥ 0 then 10 ^ ck.toNat else 1) * 2 ^ e ∧
      (d.mant + d.plus) * (if d.exp ≥ 0 then 2 ^ d.exp.toNat else 1) *
        (if ck ≥ 0 then 10 ^ ck.toNat else 1) * 2 ^ e <
        (plusF + 1) * (if ck ≥ 0 then 1 else 10 ^ (-ck).toNat) *
        (if d.exp ≥ 0 then 1 else 2 ^ (-d.exp).toNat))
    (herr_minus : (minusF - 1) * (if ck ≥ 0 then 1 else 10 ^ (-ck).toNat) *
        (if d.exp ≥ 0 then 1 else 2 ^ (-d.exp).toNat) <
        (d.mant - d.minus) * (if d.exp ≥ 0 then 2 ^ d.exp.toNat else 1) *
        (if ck ≥ 0 then 10 ^ ck.toNat else 1) * 2 ^ e ∧
      (d.mant - d.minus) * (if d.exp ≥ 0 then 2 ^ d.exp.toNat else 1) *
        (if ck ≥ 0 then 10 ^ ck.toNat else 1) * 2 ^ e <
        (minusF + 1) * (if ck ≥ 0 then 1 else 10 ^ (-ck).toNat) *
        (if d.exp ≥ 0 then 1 else 2 ^ (-d.exp).toNat))
    (hdelta_gap : 3 * (if ck ≥ 0 then 10 ^ ck.toNat else 1) * 2 ^ e <
      (plusF + 1 - (minusF - 1)) * (if ck ≥ 0 then 1 else 10 ^ (-ck).toNat) * 2 ^ 1076)
    (hgr : grisuFracLoop expVal e (plusF + 1 - vF) 20 ((plusF + 1) % 2 ^ e) ((plusF + 1 - (minusF - 1)) % 2 ^ e) 1 rev = some (ds, exp))
    (hspec2 : rev.length = 0 + (maxKappa + 1) ∧ (∀ c ∈ rev, c < 10) ∧ rev ≠ [] ∧ 1 ≤ rev.getLast! ∧
      evalDigits 10 rev.reverse * 2 ^ e + (plusF + 1) % 2 ^ e = plusF + 1 ∧
      plusF + 1 - (minusF - 1) ≤ (plusF + 1) % 2 ^ e ∧
      (∀ j ≤ maxKappa, plusF + 1 - (minusF - 1) ≤ (plusF + 1) % (10 ^ j * 2 ^ e))) :
    ds ≠ [] ∧ (∀ c ∈ ds, c < 10) ∧ 1 ≤ ds.head! ∧ ds.length ≤ 17 ∧
    exp ≤ 309 ∧ (ds.length : Int) - exp ≤ 324 ∧
    InDecodedInterval d true (evalDigits 10 ds) (exp - ds.length) ∧
    (isExactIntF64 bits = true → (ds.length : Int) ≤ exp) := by
  have he_pos : 0 < 2 ^ e := Nat.pow_pos (by decide)
  have hfrac_lt : (plusF + 1) % 2 ^ e < 2 ^ e := Nat.mod_lt _ he_pos
  rcases hspec2 with ⟨hrev_len, hrev_digs, hrev_ne, hrev_head, hrev_eval, hdelta_le_frac, hmod_ge⟩
  simp only [Nat.zero_add] at hrev_len
  have hdelta_lt_2e : plusF + 1 - (minusF - 1) < 2 ^ e := Nat.lt_of_le_of_lt hdelta_le_frac hfrac_lt
  have hdeltafrac_eq : (plusF + 1 - (minusF - 1)) % 2 ^ e = plusF + 1 - (minusF - 1) :=
    Nat.mod_eq_of_lt hdelta_lt_2e
  rw [hdeltafrac_eq] at hgr
  have hfspec := grisuFracLoop_spec expVal e (plusF + 1 - vF) (plusF + 1) (plusF + 1 - (minusF - 1)) he_pos
    hdelta_lt_plus1 hdelta_pos 20 ((plusF + 1) % 2 ^ e) (plusF + 1 - (minusF - 1)) 1 rev hfrac_lt
    (by omega) (by omega) (by simpa using hrev_eval) hrev_digs hrev_ne hrev_head (by omega) ds exp hgr
  rcases hfspec with ⟨hexp_eq, hlen1, hne, hdigs, hhead, ⟨plus1w, hsc, hlo, hhi⟩, hlt2e, hmods⟩
  let s := ds.length - rev.length
  have hds_eq : ds.length = maxKappa + 1 - 0 + s := by omega
  have hin := grisu_interval_of_witness (expVal := expVal) (e := e) (plusF := plusF) (minusF := minusF) (maxKappa := maxKappa)
    (w := evalDigits 10 ds) (kRem := 0) (ulpS := s) (plus1w := plus1w)
    hplusF_pos hminusF_ge2 hmp_le herr_plus.1 herr_minus.2
    (by simpa [s] using hsc) (by simpa [s] using hlo) (by simpa [s] using hhi) (by dsimp [s]; omega)
  rw [← hds_eq] at hin
  subst exp
  have hexp_le := exp_le_309_of_inDecodedInterval hv.hhi_max hne hhead (inDecodedInterval_weaken hin)
  have hlen17 : ds.length ≤ 17 := by
    have h1 : (plusF + 1 - (minusF - 1)) * 10 ^ (s - 1) < 2 ^ e := by simpa [s] using hlt2e
    have h2 : 10 ^ maxKappa * 2 ^ e ≤ plusF + 1 := by
      have hdm := Nat.div_add_mod (plusF + 1) (2 ^ e)
      rw [Nat.mul_comm] at hdm
      have hle := Nat.mul_le_mul_right (2 ^ e) hmk_lo
      omega
    have h3 : (plusF + 1 - (minusF - 1)) * 10 ^ (s - 1) * 10 ^ maxKappa < 2 ^ e * 10 ^ maxKappa :=
      Nat.mul_lt_mul_of_pos_right h1 (Nat.pow_pos (by decide))
    have h4 : (plusF + 1 - (minusF - 1)) * 10 ^ (ds.length - 2) < plusF + 1 := by
      have hsum_exp : (s - 1) + maxKappa = ds.length - 2 := by dsimp [s]; omega
      rw [Nat.mul_assoc, ← Nat.pow_add, hsum_exp] at h3
      rw [Nat.mul_comm (2 ^ e)] at h3
      exact Nat.lt_of_lt_of_le h3 h2
    have h5 : (plusF + 1 - (minusF - 1)) * 10 ^ (ds.length - 2) < (plusF + 1 - (minusF - 1)) * 10 ^ 16 :=
      Nat.lt_trans h4 hplus1_lt_delta1_pow16
    have h6 := Nat.lt_of_mul_lt_mul_left h5
    by_cases hok : ds.length ≤ 17
    · exact hok
    · exfalso
      have : 10 ^ 16 ≤ 10 ^ (ds.length - 2) := Nat.pow_le_pow_right (by decide) (by omega)
      exact Nat.not_le_of_gt h6 this
  have h324 : (ds.length : Int) - expVal ≤ 324 := by
    by_cases hok : (ds.length : Int) - expVal ≤ 324
    · exact hok
    · exfalso
      have hgap := grisu_324_gap hdelta_gap (j := 0) (s := s - 1) (by dsimp [s]; omega)
      simp only [Nat.pow_zero, Nat.one_mul] at hgap
      have h1 : (plusF + 1 - (minusF - 1)) * 10 ^ (s - 1) < 2 ^ e := by simpa [s] using hlt2e
      exact Nat.lt_asymm hgap h1
  have hint_le : isExactIntF64 bits = true → (ds.length : Int) ≤ expVal := by
    intro hint
    rcases isExactIntF64_spec hdec hint with ⟨N, hN_pos, hN_eq⟩
    by_cases hck : ck ≥ 0
    · have ⟨hck_le_mk, hmod_lt⟩ := grisu_exactInt_ck_nonneg hv hck hN_pos hN_eq herr_minus.1 herr_plus.2 hmk_hi
      have hge := hmod_ge ck.toNat hck_le_mk
      exact absurd hmod_lt (Nat.not_lt_of_ge hge)
    · have hmod_lt := grisu_exactInt_ck_neg hv hck hmp_le hN_eq herr_minus.1 herr_plus.2
      by_cases hok : (ds.length : Int) ≤ expVal
      · exact hok
      · exfalso
        have ht_lt : (-ck).toNat < s := by dsimp [s]; omega
        have ht_ge1 : 1 ≤ (-ck).toNat := by omega
        have hge := hmods (-ck).toNat ht_ge1 ht_lt
        simp only [Nat.one_mul] at hge
        exact Nat.not_le_of_gt hmod_lt hge
  exact ⟨hne, hdigs, hhead, hlen17, hexp_le, h324, hin, hint_le⟩

/-- Headline soundness theorem for Grisu3 (`grisuShortest`). -/
theorem grisuShortest_sound {bits : BitVec 64} {sign : Bool} {d : Decoded}
    {ds : List Nat} {exp : Int}
    (hdec : decodeF64 bits = (sign, .finite d))
    (hgr : grisuShortest d = some (ds, exp)) :
    ds ≠ [] ∧
    (∀ c ∈ ds, c < 10) ∧
    1 ≤ ds.head! ∧
    ds.length ≤ 17 ∧
    exp ≤ 309 ∧
    (ds.length : Int) - exp ≤ 324 ∧
    InDecodedInterval d true (evalDigits 10 ds) (exp - ds.length) ∧
    (isExactIntF64 bits = true → (ds.length : Int) ≤ exp) := by
  have hv := decodeF64_valid hdec
  unfold grisuShortest at hgr
  dsimp only [DiyFp.normalize, DiyFp.normalizeTo, DiyFp.mul, grisuCachedPower] at hgr
  let lz := leadingZeros64 (d.mant + d.plus)
  have hlz_bounds : 9 ≤ lz ∧ lz ≤ 62 :=
    leadingZeros64_ge_9 (by have := hv.hmant_ge; have := hv.hplus_bounds; omega) hv.hhi_lt
  have hlz_spec : lz < 64 ∧ 2 ^ 63 ≤ (d.mant + d.plus) * 2 ^ lz ∧ (d.mant + d.plus) * 2 ^ lz < 2 ^ 64 :=
    leadingZeros64_spec (n := d.mant + d.plus)
      (by have := hv.hmant_ge; have := hv.hplus_bounds; omega)
      (by have := hv.hhi_lt; omega)
  have hplusE_lo : -1138 ≤ d.exp - (lz : Int) := by have := hv.hexp_lo; omega
  have hplusE_hi : d.exp - (lz : Int) ≤ 961 := by have := hv.hexp_hi; omega
  have hcr := grisuCachedPower_in_range hplusE_lo hplusE_hi
  dsimp only at hcr
  let gamma : Int := -32 - (d.exp - (lz : Int)) - 64
  let idx := ((gamma - (-1087)) * 80 / 2126).toNat
  have hidx_lt : idx < 81 := hcr.1
  have hcb := grisuCachedPow10_bounds hidx_lt
  let cf := (grisuCachedPow10[idx]!).1
  let ce := (grisuCachedPow10[idx]!).2.1
  let ck := (grisuCachedPow10[idx]!).2.2
  have hce_lo : -60 - (d.exp - (lz : Int)) - 64 ≤ ce := hcr.2.1
  have hce_hi : ce ≤ -32 - (d.exp - (lz : Int)) - 64 := hcr.2.2
  let e : Nat := (-(d.exp - (lz : Int) + ce + 64)).toNat
  have he_lo : 32 ≤ e := by omega
  have he_hi : e ≤ 60 := by omega
  have hsum : d.exp - (lz : Int) + ce + 64 = -(e : Int) := by omega
  have he_pos : 0 < 2 ^ e := Nat.pow_pos (by decide)
  let plusF := ((d.mant + d.plus) * 2 ^ lz * cf) / 2 ^ 64 +
    (((d.mant + d.plus) * 2 ^ lz * cf) % 2 ^ 64) / 2 ^ 63
  let minusF := ((d.mant - d.minus) * 2 ^ lz * cf) / 2 ^ 64 +
    (((d.mant - d.minus) * 2 ^ lz * cf) % 2 ^ 64) / 2 ^ 63
  let vF := (d.mant * 2 ^ lz * cf) / 2 ^ 64 +
    ((d.mant * 2 ^ lz * cf) % 2 ^ 64) / 2 ^ 63
  let plus1 := plusF + 1
  let minus1 := minusF - 1
  let delta1 := plus1 - minus1
  let plus1int := plus1 / 2 ^ e
  let plus1frac := plus1 % 2 ^ e
  have hsb := grisu_scaled_bounds hv hlz_bounds.1 hlz_spec.2.1 hlz_spec.2.2 hcb.1 hcb.2.1
  dsimp only [grisuRoundMul] at hsb
  rcases hsb with ⟨hplusF_ge, hplus1_lt, hminus_lt_plus, hminusF_ge, _,
      hdelta_pos, hdelta_lt_plus1, hplus1_lt_delta1_pow16⟩
  have hmp_le : minus1 ≤ plus1 := by
    change 0 < plus1 - minus1 at hdelta_pos; omega
  have herr_plus := fp_mul_cached_scaled (x := d.mant + d.plus) (cf := cf) (lz := lz) (e := e)
    (dexp := d.exp) (ce := ce) (ck := ck)
    (by have := hv.hmant_ge; have := hv.hplus_bounds; omega) hlz_spec.2.2 hsum (by omega)
    hcb.2.2.1 hcb.2.2.2
  have herr_minus := fp_mul_cached_scaled (x := d.mant - d.minus) (cf := cf) (lz := lz) (e := e)
    (dexp := d.exp) (ce := ce) (ck := ck)
    (by have := hv.hmant_ge; have := hv.hminus_eq; omega) (Nat.lt_trans hminus_lt_plus hlz_spec.2.2)
    hsum (by omega) hcb.2.2.1 hcb.2.2.2
  dsimp only at herr_plus herr_minus
  have hdelta_gap := grisu_delta_gap hv hmp_le herr_plus.2 herr_minus.1
  have hplus1int_pos : 0 < plus1int := by
    have h1 : 2 ^ e ≤ 2 ^ 60 := Nat.pow_le_pow_right (by decide) he_hi
    have h2 : 2 ^ 60 ≤ plus1 := by
      have : (2 ^ 60 : Nat) ≤ 2 ^ 62 := by decide
      exact Nat.le_trans this (Nat.le_trans hplusF_ge (Nat.le_succ _))
    exact Nat.div_pos (Nat.le_trans h1 h2) he_pos
  have hplus1int_lt : plus1int < 2 ^ 32 := by
    have h1 : 2 ^ 32 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) he_lo
    have h2 : 2 ^ 32 * 2 ^ 32 = 2 ^ 64 := by decide
    have h3 : plus1 < 2 ^ 32 * 2 ^ e :=
      Nat.lt_of_lt_of_le hplus1_lt (by rw [← h2]; exact Nat.mul_le_mul_left (2 ^ 32) h1)
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h3)
  have hmp := maxPow10NoMoreThan_spec hplus1int_pos hplus1int_lt
  let maxKappa := (maxPow10NoMoreThan plus1int).1
  have hmk_le : maxKappa ≤ 9 := hmp.1
  have hmk_lo : 10 ^ maxKappa ≤ plus1int := hmp.2.2.1
  have hmk_hi : plus1int < 10 ^ (maxKappa + 1) := hmp.2.2.2
  have hdiv_plus1 : plus1int * 2 ^ e + plus1frac = plus1 := by
    have := Nat.div_add_mod plus1 (2 ^ e)
    rw [Nat.mul_comm] at this; exact this
  have hfrac_lt : plus1frac < 2 ^ e := Nat.mod_lt _ he_pos
  let expVal : Int := (maxKappa : Int) - ck + 1
  have hint_spec := grisuIntLoop_spec expVal e plus1frac delta1 (plus1 - vF) plus1
    hfrac_lt hdelta_lt_plus1 hdelta_pos maxKappa plus1int [] hmk_hi
    (by simpa [evalDigits] using hdiv_plus1) (by simp) (by simp) (fun _ => hmk_lo)
  have hplusF_pos : 1 ≤ plusF := Nat.le_trans (by decide) hplusF_ge
  have hminusF_ge2 : 2 ≤ minusF := Nat.le_trans (by decide) hminusF_ge
  have hed_rw : (d.exp - (d.exp - ↑(leadingZeros64 (d.mant + d.plus)))).toNat =
      leadingZeros64 (d.mant + d.plus) := by omega
  rw [hed_rw] at hgr
  change (match grisuIntLoop expVal e plus1frac delta1 (plus1 - vF) maxKappa plus1int [] with
    | .inl res => res
    | .inr rev => grisuFracLoop expVal e (plus1 - vF) 20 plus1frac (delta1 % 2 ^ e) 1 rev) =
    some (ds, exp) at hgr
  cases hcall : grisuIntLoop expVal e plus1frac delta1 (plus1 - vF) maxKappa plus1int [] with
  | inl opt =>
    rw [hcall] at hgr
    dsimp only at hgr
    have hspec := hint_spec.2
    rw [hcall] at hspec
    dsimp only at hspec
    rw [hgr] at hspec
    dsimp only [List.length_nil] at hspec
    exact grisu_inl_sound hdec hv hplusF_pos hminusF_ge2 hmp_le hdelta_lt_plus1 hmk_le hmk_hi
      rfl herr_plus herr_minus hdelta_gap hcall hgr hint_spec.1 hspec
  | inr rev =>
    rw [hcall] at hgr
    have hspec := hint_spec.2
    rw [hcall] at hspec
    dsimp only [List.length_nil] at hspec
    exact grisu_inr_sound hdec hv hplusF_pos hminusF_ge2 hmp_le hdelta_pos hdelta_lt_plus1
      hplus1_lt_delta1_pow16 hmk_lo hmk_hi rfl herr_plus herr_minus hdelta_gap hgr hspec

end VerifiedLibraries.RustStd.Pure.Float

end
