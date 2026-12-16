/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.Float.Flt2DecBignum

/-!
# Pure `dragon::format_shortest` Model & Specification
(`VerifiedLibraries.RustStd.Proofs.Float.Flt2DecDragonModel`)

Trusted-interface-free model and `AbiSpec` for `core::num::imp::flt2dec::strategy::dragon::format_shortest`:
`DragonLoadedCtx`, `DragonDecodedOwn`, executable pure mirror `dragonFormatShortestPure`,
`DragonLoopSafe`, `DragonValid`, and `dragonFormatShortestSpec`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.MuslRust

/-! ## 1. Canonical Symbol Name & Loaded Context -/

abbrev dragonFormatShortestSym : String :=
  "_RNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon15format_shortest"

/-- Combined code + `.rodata` + symbol-resolution context for `dragon::format_shortest` and all
    bignum callees (`Big32x40::{mul_pow2, mul_digits}`, `dragon::mul_pow10`). -/
@[expose] def DragonLoadedCtx (pl : LinkPlacement) : SepProp :=
  BignumLoadedCtx pl ∗
  CodeAtomLoaded rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon15format_shortestAtom pl ∗
  ⌜pl.symAddr dragonFormatShortestSym =
    pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon15format_shortestAtom.id⌝

instance instSepPersistentDragonLoadedCtx (pl : LinkPlacement) :
    SepPersistent (DragonLoadedCtx pl) := by
  unfold DragonLoadedCtx; infer_instance

/-! ## 2. `flt2dec::Decoded` Ownership & Pure `dragon::format_shortest` Mirror -/

/-- Byte layout of `core::num::imp::flt2dec::Decoded` (`27` initialized bytes read by `dragon::format_shortest`):
    - `+0x00`: `mant : u64`
    - `+0x08`: `minus : u64`
    - `+0x10`: `plus : u64`
    - `+0x18`: `exp : i16`
    - `+0x1a`: `inclusive : bool` (`0#8` or `1#8`) -/
@[expose] def dragonDecodedBytes (mant minus plus : BitVec 64) (exp : BitVec 16)
    (inclusive : Bool) : List (BitVec 8) :=
  Arm64.leBytes64 mant ++ Arm64.leBytes64 minus ++ Arm64.leBytes64 plus ++
  Arm64.leBytes16 exp ++ [if inclusive then 1#8 else 0#8]

@[expose] def DragonDecodedOwn (ptr : BitVec 64) (dq : Dfrac)
    (mant minus plus : BitVec 64) (exp : BitVec 16) (inclusive : Bool) : SepProp :=
  ⌜ptr.toNat + 27 ≤ 2 ^ 64⌝ ∗
  ptsTo ptr dq (dragonDecodedBytes mant minus plus exp inclusive)

/-- Initial base-10 exponent estimate `k0` computed in `Blk6` of `dragon::format_shortest`
    (`estimate_scaling_factor(mant + plus - 1, exp)`). -/
@[expose] def dragonInitK (mant plus : BitVec 64) (exp : BitVec 16) : Int :=
  let v32 : BitVec 64 := BitVec.ofNat 64 (Arm64.countLeadingZeros (mant + plus - 1#64))
  let v36 : BitVec 64 := exp.signExtend 64 - v32
  let v107 : BitVec 64 :=
    0x1344135080#64 + (v36.truncate 32).signExtend 64 * (0x4d104d42#32).signExtend 64
  ((v107 >>> 32).truncate 16).toInt

/-- Initial power-of-2 scaled quadruple `(svA, smlA, smhA, scA)` after `Blk8`/`Blk10`. -/
@[expose] def dragonInitPow2 (mant minus plus : BitVec 64) (exp : BitVec 16) :
    Nat × Nat × Nat × Nat :=
  if 0 ≤ exp.toInt then
    let e := exp.toInt.toNat
    (mant.toNat * 2 ^ e, minus.toNat * 2 ^ e, plus.toNat * 2 ^ e, 1)
  else
    (mant.toNat, minus.toNat, plus.toNat, 2 ^ (-exp.toInt).toNat)

/-- Scaling and `bumpK` adjustment (`Blk9..Blk46`) given precomputed `k0` and `dragonInitPow2`. -/
@[expose] def dragonInitFromPow2 (inclusive : Bool) (k0 : Int)
    (stA : Nat × Nat × Nat × Nat) : Int × Nat × Nat × Nat × Nat :=
  let (svA, smlA, smhA, scA) := stA
  let (sv0, sml0, smh0, sc0) :=
    if 0 ≤ k0 then
      (svA, smlA, smhA, scA * 10 ^ k0.toNat)
    else
      let m := 10 ^ (-k0).toNat
      (svA * m, smlA * m, smhA * m, scA)
  let bumpK := if inclusive then sc0 ≤ sv0 + smh0 else sc0 < sv0 + smh0
  if bumpK then
    (k0 + 1, sv0, sml0, smh0, sc0)
  else
    (k0, sv0 * 10, sml0 * 10, smh0 * 10, sc0)

/-- Initial scaled quadruple `(k1, sv1, sml1, smh1, sc1)` after `Blk8..Blk46`. -/
@[expose] def dragonInitState (mant minus plus : BitVec 64) (exp : BitVec 16)
    (inclusive : Bool) : Int × Nat × Nat × Nat × Nat :=
  dragonInitFromPow2 inclusive (dragonInitK mant plus exp) (dragonInitPow2 mant minus plus exp)

/-- Single binary-search digit extraction step (`Blk49..Blk92`): extracts digit `d ∈ [0, 15]`
    and updated remainder `sv' = sv - d * sc`. When `sv < 10 * sc`, `d = sv / sc` and `sv' = sv % sc`. -/
@[expose] def dragonExtractDigit (sv sc : Nat) : Nat × Nat :=
  let (sv, d) := if 8 * sc ≤ sv then (sv - 8 * sc, 8) else (sv, 0)
  let (sv, d) := if 4 * sc ≤ sv then (sv - 4 * sc, d + 4) else (sv, d)
  let (sv, d) := if 2 * sc ≤ sv then (sv - 2 * sc, d + 2) else (sv, d)
  let (sv, d) := if sc ≤ sv then (sv - sc, d + 1) else (sv, d)
  (d, sv)

/-- `round_up` carry propagation over generated ASCII digits `'0'..'9'` (`Blk138..Blk145`). -/
@[expose] def dragonRoundUpAux : List (BitVec 8) → Option (List (BitVec 8))
  | [] => none
  | d :: rest =>
    if d == 0x39#8 then (dragonRoundUpAux rest).map (0x30#8 :: ·)
    else some ((d + 1#8) :: rest)

@[expose] def dragonRoundUp (digits : List (BitVec 8)) (k : Int) : List (BitVec 8) × Int :=
  match dragonRoundUpAux digits.reverse with
  | some rev' => (rev'.reverse, k)
  | none => (0x31#8 :: List.replicate digits.length 0x30#8, k + 1)

/-- Fuel-bounded digit-generation loop (`Blk49..Blk145`). Returns `some (digits, k)` when
    terminating within `fuel` digits without overflowing `2 ^ 1280` or `bufLen`. -/
@[expose] def dragonMirrorLoop (inclusive : Bool) (sc : Nat) (k : Int) :
    Nat → Nat → Nat → Nat → List (BitVec 8) → Option (List (BitVec 8) × Int)
  | 0, _, _, _, _ => none
  | fuel + 1, sv, sml, smh, acc =>
    let (d, sv') := dragonExtractDigit sv sc
    let acc' := acc ++ [BitVec.ofNat 8 (0x30 + d)]
    let low := if inclusive then sv' ≤ sml else sv' < sml
    let high := if inclusive then sc ≤ sv' + smh else sc < sv' + smh
    if low || high then
      let needRoundUp := high && (!low || sc ≤ 2 * sv')
      if needRoundUp then some (dragonRoundUp acc' k) else some (acc', k)
    else
      dragonMirrorLoop inclusive sc k fuel (sv' * 10) (sml * 10) (smh * 10) acc'

/-- Pure digit-loop wrapper taking the precomputed initial state `(k1, sv1, sml1, smh1, sc1)`. -/
@[expose] def dragonFormatShortestFromInit (inclusive : Bool) (maxDigits : Nat)
    (st : Int × Nat × Nat × Nat × Nat) : Option (List (BitVec 8) × BitVec 16) :=
  let (k1, sv1, sml1, smh1, sc1) := st
  (dragonMirrorLoop inclusive sc1 k1 maxDigits sv1 sml1 smh1 []).map fun (ds, kFinal) =>
    (ds, BitVec.ofInt 16 kFinal)

/-- Exact executable pure mirror of `dragon::format_shortest(decoded, buf)`.
    Returns `(digits, k : BitVec 16)` matching the `(&[u8], i16)` written to `sret`. -/
@[expose] def dragonFormatShortestPure (mant minus plus : BitVec 64) (exp : BitVec 16)
    (inclusive : Bool) (maxDigits : Nat := 17) : Option (List (BitVec 8) × BitVec 16) :=
  dragonFormatShortestFromInit inclusive maxDigits (dragonInitState mant minus plus exp inclusive)

/-- Inductive trace predicate capturing that the `dragonMirrorLoop` stays within `Big32x40` capacity
    (`< 2 ^ 1280`) at every step, finishes within `rem` steps, and fits inside `bufLen`. -/
inductive DragonLoopSafe (inclusive : Bool) (sc bufLen : Nat) :
    Nat → Nat → Nat → Nat → Nat → Prop where
  | done {rem sv sml smh cur : Nat}
      (hcur : cur < bufLen)
      (hsv : sv < 2 ^ 1280) (hsml : sml < 2 ^ 1280) (hsmh : smh < 2 ^ 1280)
      (hup : (dragonExtractDigit sv sc).2 + smh < 2 ^ 1280)
      (hstop : (if inclusive then (dragonExtractDigit sv sc).2 ≤ sml else (dragonExtractDigit sv sc).2 < sml) ∨
               (if inclusive then sc ≤ (dragonExtractDigit sv sc).2 + smh else sc < (dragonExtractDigit sv sc).2 + smh))
      (hdbl : ((if inclusive then (dragonExtractDigit sv sc).2 ≤ sml else (dragonExtractDigit sv sc).2 < sml) ∧
               (if inclusive then sc ≤ (dragonExtractDigit sv sc).2 + smh else sc < (dragonExtractDigit sv sc).2 + smh)) →
               2 * (dragonExtractDigit sv sc).2 < 2 ^ 1280) :
      DragonLoopSafe inclusive sc bufLen (rem + 1) sv sml smh cur
  | step {rem sv sml smh cur : Nat}
      (hcur : cur < bufLen)
      (hsv : sv < 2 ^ 1280) (hsml : sml < 2 ^ 1280) (hsmh : smh < 2 ^ 1280)
      (hup : (dragonExtractDigit sv sc).2 + smh < 2 ^ 1280)
      (hlow : ¬ (if inclusive then (dragonExtractDigit sv sc).2 ≤ sml else (dragonExtractDigit sv sc).2 < sml))
      (hhigh : ¬ (if inclusive then sc ≤ (dragonExtractDigit sv sc).2 + smh else sc < (dragonExtractDigit sv sc).2 + smh))
      (hsv10 : (dragonExtractDigit sv sc).2 * 10 < 2 ^ 1280)
      (hsml10 : sml * 10 < 2 ^ 1280)
      (hsmh10 : smh * 10 < 2 ^ 1280)
      (hnext : DragonLoopSafe inclusive sc bufLen rem
        ((dragonExtractDigit sv sc).2 * 10) (sml * 10) (smh * 10) (cur + 1)) :
      DragonLoopSafe inclusive sc bufLen (rem + 1) sv sml smh cur

/-- Post-scaling loop safety & output-length invariants parameterized by `(k1, sv1, sml1, smh1, sc1)`. -/
@[expose] def dragonPostInitValid (mant minus plus : BitVec 64) (exp : BitVec 16)
    (inclusive : Bool) (bufLen : Nat) (st : Int × Nat × Nat × Nat × Nat) : Prop :=
  let (_, sv1, sml1, smh1, sc1) := st
  sv1 < 2 ^ 1280 ∧ sml1 < 2 ^ 1280 ∧ smh1 < 2 ^ 1280 ∧
  DragonLoopSafe inclusive sc1 bufLen bufLen sv1 sml1 smh1 0 ∧
  (∀ ds kF, dragonFormatShortestPure mant minus plus exp inclusive bufLen = some (ds, kF) →
    ds.length ≤ bufLen)

/-- Complete preconditions ensuring `dragon::format_shortest` runs without panicking and matches
    `dragonFormatShortestPure`. Holds for every nonzero finite `f64` decoded triple with `bufLen ≥ 17`. -/
@[expose] def DragonValid (mant minus plus : BitVec 64) (exp : BitVec 16)
    (inclusive : Bool) (bufLen : Nat) : Prop :=
  mant ≠ 0#64 ∧
  minus ≠ 0#64 ∧
  plus ≠ 0#64 ∧
  mant.toNat + plus.toNat < 2 ^ 64 ∧
  minus.toNat ≤ mant.toNat ∧
  17 ≤ bufLen ∧ bufLen < 2 ^ 64 ∧
  let k0 := dragonInitK mant plus exp
  (-1279 : Int) ≤ exp.toInt ∧ exp.toInt ≤ 1279 ∧
  (-511 : Int) ≤ k0 ∧ k0 ≤ 511 ∧
  let (svA, smlA, smhA, scA) := dragonInitPow2 mant minus plus exp
  svA < 2 ^ 1280 ∧ smlA < 2 ^ 1280 ∧ smhA < 2 ^ 1280 ∧ scA < 2 ^ 1280 ∧
  let (sv0, sml0, smh0, sc0) :=
    if 0 ≤ k0 then
      (svA, smlA, smhA, scA * 10 ^ k0.toNat)
    else
      let m := 10 ^ (-k0).toNat
      (svA * m, smlA * m, smhA * m, scA)
  sv0 < 2 ^ 1280 ∧ sml0 < 2 ^ 1280 ∧ smh0 < 2 ^ 1280 ∧ sc0 < 2 ^ 1280 ∧
  sv0 + smh0 < 2 ^ 1280 ∧
  8 * sc0 < 2 ^ 1280 ∧
  dragonPostInitValid mant minus plus exp inclusive bufLen (dragonInitState mant minus plus exp inclusive)

/-- ABI specification for `dragon::format_shortest(decoded: &Decoded, buf: &mut [MaybeUninit<u8>]) -> (&[u8], i16)`.
    Uses AArch64 `x8` sret convention (`sretPtr` = `x8`, `decodedPtr` = `x0`, `bufPtr` = `x1`, `bufLen` = `x2`). -/
@[expose] def dragonFormatShortestSpec (sretPtr decodedPtr bufPtr : BitVec 64) (dq : Dfrac)
    (mant minus plus : BitVec 64) (exp : BitVec 16) (inclusive : Bool) (bufLen : Nat) : AbiSpec where
  stackNeed := 1712
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧
      rb.x0 = decodedPtr ∧
      rb.x1 = bufPtr ∧
      rb.x2 = BitVec.ofNat 64 bufLen ∧
      sretPtr.toNat + 18 ≤ 2 ^ 64 ∧
      bufPtr.toNat + bufLen ≤ 2 ^ 64 ∧
      DragonValid mant minus plus exp inclusive bufLen⌝ ∗
    DragonDecodedOwn decodedPtr dq mant minus plus exp inclusive ∗
    ptsToUninit sretPtr 18 ∗
    ptsToUninit bufPtr bufLen
  post := fun _ _ =>
    DragonDecodedOwn decodedPtr dq mant minus plus exp inclusive ∗
    ∃ₛ digits : List (BitVec 8), ∃ₛ k : BitVec 16,
      ⌜dragonFormatShortestPure mant minus plus exp inclusive bufLen = some (digits, k) ∧
        digits.length ≤ bufLen⌝ ∗
      ptsToU64 sretPtr .full bufPtr ∗
      ptsToU64 (sretPtr + 8#64) .full (BitVec.ofNat 64 digits.length) ∗
      ptsTo (sretPtr + 16#64) .full (Arm64.leBytes16 k) ∗
      ptsTo bufPtr .full digits ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 digits.length) (bufLen - digits.length)


end VerifiedLibraries.RustStd

end
