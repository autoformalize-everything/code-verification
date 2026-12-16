/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base
public import LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Base

/-!
# Shared Placement, Midpoint Invariant, & Contracts for `Scalar52::mul` (`Scalar52MulBase`)

Defines `scalar52MulSym`, `Scalar52MulPlacement`, `Scalar52MulLoadedCtx`, the AAPCS64
specification `scalar52MulSpec` (`x0 = outPtr`, `x1 = aPtr`, `x2 = bPtr`, `stackNeed := 288`),
and the midpoint cut (`+0x0494`, immediately after the first `subtle::black_box::<u8>`
call at `+0x0490`) partitioning the `662`-instruction function into `Scalar52MulHalf1` and
`Scalar52MulHalf2`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52MulBase

open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec Dfrac MachineRegs Reaches SepProp SepPersistent StackBelow
  CalleeSavedAt regsOwn ptsTo ptsToU64 ptsToUninit sepExists
)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Common (edOrderL)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (subtleBlackBoxU8Sym)
open LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Base (
  Scalar52 pow2_260 scalar52Val scalar52Bytes Scalar52Limbs52 Scalar52Canonical rInvModL
)
open LibsignalBinary.Generated.Crypto (
  rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom
  rNvMs2_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u646scalarNtB5_8Scalar523mulAtom
)

/-! ## 1. Symbol, Atom, Placement, & Persistent Context -/

/-- Mangled symbol name for `Scalar52::mul`. -/
@[expose] def scalar52MulSym : String :=
  "_RNvMs2_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u646scalarNtB5_8Scalar523mul"

abbrev scalar52MulAtom : CodeAtom :=
  rNvMs2_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u646scalarNtB5_8Scalar523mulAtom

abbrev subtleBlackBoxAtom : CodeAtom :=
  rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom

/-- Static symbol-to-atom and veneer-absence placement invariants for `Scalar52::mul`. -/
structure Scalar52MulPlacement (pl : LinkPlacement) : Prop where
  sym_scalar52_mul : pl.symAddr scalar52MulSym = pl.atomAddr scalar52MulAtom.id := by decide
  sym_black_box : pl.symAddr subtleBlackBoxU8Sym = pl.atomAddr subtleBlackBoxAtom.id := by decide
  ven_mul_490 : pl.veneerAt scalar52MulAtom.id 0x0490 = none := by decide
  ven_mul_9dc : pl.veneerAt scalar52MulAtom.id 0x09dc = none := by decide

/-- Persistent loaded code context for `Scalar52::mul`. -/
@[expose] def Scalar52MulLoadedCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded scalar52MulAtom pl ∗
  CodeAtomLoaded subtleBlackBoxAtom pl

instance instSepPersistentScalar52MulLoadedCtx (pl : LinkPlacement) :
    SepPersistent (Scalar52MulLoadedCtx pl) := by
  unfold Scalar52MulLoadedCtx; infer_instance

/-! ## 2. Top-Level `AbiSpec` (`scalar52MulSpec`) -/

/-- AAPCS64 contract for `Scalar52::mul(out @ x0, a @ x1, b @ x2)`:
computes canonical `(a * b) mod edOrderL` (`montgomery_mul(montgomery_mul(a, b), RR)`).
Frame `0x110` (`272` B, `x29 = sp + 0xb0`, `outPtr` saved at `[x29, #-0x10]`) plus `16` B
for `subtle::black_box::<u8>` (`stackNeed := 288`). -/
@[expose] def scalar52MulSpec (outPtr aPtr bPtr : BitVec 64)
    (dqA dqB : Dfrac) (a b : Scalar52) : AbiSpec where
  stackNeed := 288
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ rb.x1 = aPtr ∧ rb.x2 = bPtr ∧
      Scalar52Limbs52 a ∧ Scalar52Limbs52 b ∧
      scalar52Val a * scalar52Val b < pow2_260 * edOrderL⌝ ∗
    ptsToUninit outPtr 40 ∗
    ptsTo aPtr dqA (scalar52Bytes a) ∗
    ptsTo bPtr dqB (scalar52Bytes b)
  post := fun _ _ =>
    (sepExists fun out : Scalar52 =>
      ⌜Scalar52Canonical out ∧
        scalar52Val out = (scalar52Val a * scalar52Val b) % edOrderL⌝ ∗
      ptsTo outPtr .full (scalar52Bytes out)) ∗
    ptsTo aPtr dqA (scalar52Bytes a) ∗
    ptsTo bPtr dqB (scalar52Bytes b)

#derive_abi_frames scalar52MulSpec

end LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52MulBase
