/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyDropBase -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `PolyEncoder::into_pb` Shared Definitions (`LibsignalBinary.Proofs.Spqr.PolyCodecEncIntoPbBase`)

Shared allocation-cost list (`encIntoPbReqs`), placement invariant (`EncIntoPbPlacement`),
`Gf16VecSliceOwn` bridge, and `REV16` halfword serialization lemmas for `PolyEncoder::into_pb`
in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PolyCodecEncIntoPbBase

open Arm64
open AtomSep (SepProp emp)
open AtomSep.ObjLink (LinkPlacement)
open CryptoVerification.LibsignalSpqrV1 (GF16 Poly Point PolyEncoder u16ToBeBytes)
open LibsignalBinary.Proofs.Spqr.Defs (
  SpqrFlatVecOwn gf16ListLeBytes PolyOwn PointOwn PolySliceOwn PointSliceOwn
)
open LibsignalBinary.Proofs.Spqr.PolyBase (
  polyEncoderIntoPbAtom leBytes16_rev16_eq_u16ToBeBytes
)
open LibsignalBinary.Proofs.Spqr.PolyDropBase (SpqrDropPlacement FlatVecSliceOwn)

/-- Byte lengths `2 * len` allocated by `PolyEncoder::into_pb` across the 16 `Point`s or `Poly`s. -/
@[expose] def encIntoPbReqs (enc : PolyEncoder) : List Nat :=
  match enc.s with
  | .points pts => pts.map (fun pt => pt.value.length * 2)
  | .polys polys => polys.map (fun p => p.coefficients.length * 2)

/-- Placement obligations for `PolyEncoder::into_pb` (all `by decide` on `LibsignalCliBinPlacement`). -/
structure EncIntoPbPlacement (pl : LinkPlacement) : Prop extends SpqrDropPlacement pl where
  ven_enc_into_pb : ∀ off ∈ ([0x2c, 0x38, 0x44, 0x50, 0xd8, 0xe4, 0x1dc, 0x1e8, 0x28c] : List Nat),
    pl.veneerAt polyEncoderIntoPbAtom.id off = none := by decide

/-- Uniform 24-byte-stride slice of `Vec<GF16>` headers (`elemSize = 2, align = 2`). -/
@[expose] def Gf16VecSliceOwn (block : BitVec 64 → Nat → SepProp) (basePtr : BitVec 64) :
    List (List GF16) → SepProp
  | [] => emp
  | xs :: rest =>
    SpqrFlatVecOwn block 2 2 basePtr .full (gf16ListLeBytes xs) ∗
    Gf16VecSliceOwn block (basePtr + 24#64) rest

theorem polySliceOwn_eq_gf16VecSliceOwn (block : BitVec 64 → Nat → SepProp)
    (basePtr : BitVec 64) (polys : List Poly) :
    PolySliceOwn block basePtr .full polys =
      Gf16VecSliceOwn block basePtr (polys.map Poly.coefficients) := by
  induction polys generalizing basePtr with
  | nil => rfl
  | cons p ps ih => simp only [PolySliceOwn, List.map_cons, Gf16VecSliceOwn, PolyOwn, ih]

theorem pointSliceOwn_eq_gf16VecSliceOwn (block : BitVec 64 → Nat → SepProp)
    (basePtr : BitVec 64) (pts : List Point) :
    PointSliceOwn block basePtr .full pts =
      Gf16VecSliceOwn block basePtr (pts.map Point.value) := by
  induction pts generalizing basePtr with
  | nil => rfl
  | cons p ps ih => simp only [PointSliceOwn, List.map_cons, Gf16VecSliceOwn, PointOwn, ih]

theorem flatVecSliceOwn_eq_gf16VecSliceOwn (block : BitVec 64 → Nat → SepProp)
    (basePtr : BitVec 64) (xss : List (List GF16)) :
    FlatVecSliceOwn block 2 2 basePtr (xss.map gf16ListLeBytes) =
      Gf16VecSliceOwn block basePtr xss := by
  induction xss generalizing basePtr with
  | nil => rfl
  | cons xs rest ih => simp only [List.map_cons, FlatVecSliceOwn, Gf16VecSliceOwn, ih]

/-- Big-endian byte serialization of `List GF16`. -/
@[expose] def gf16SerializeBe (xs : List GF16) : List (BitVec 8) :=
  xs.flatMap (fun g => u16ToBeBytes g.value)

theorem leBytes16_rev16_w32_eq (g : GF16) :
    leBytes16 ((((Arm64.rev16_64 (g.value.zeroExtend 64)).truncate 32).zeroExtend 64).truncate 16) =
      u16ToBeBytes g.value := by
  have ht :
      ((((Arm64.rev16_64 (g.value.zeroExtend 64)).truncate 32).zeroExtend 64).truncate 16) =
      (Arm64.rev16_64 (g.value.zeroExtend 64)).truncate 16 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi16
    simp [BitVec.truncate_eq_setWidth, hi16, show i < 64 by omega]
  have hv : (g.value.zeroExtend 64).truncate 16 = g.value := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi16
    simp [BitVec.truncate_eq_setWidth, hi16]
  rw [ht, leBytes16_rev16_eq_u16ToBeBytes, hv]

theorem leBytes16_rev16_w32_raw_eq (g : GF16) :
    leBytes16
      ((((Arm64.rev16_64 (((g.value.zeroExtend 64).truncate 32).zeroExtend 64)).truncate 32).zeroExtend 64).truncate 16) =
      u16ToBeBytes g.value := by
  have hz : ((g.value.zeroExtend 64).truncate 32).zeroExtend 64 = g.value.zeroExtend 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi64
    by_cases hi16 : i < 16
    · simp [BitVec.truncate_eq_setWidth, hi64, hi16]
    · simp [BitVec.truncate_eq_setWidth, hi64, BitVec.getLsbD_of_ge g.value i (by omega)]
  rw [hz, leBytes16_rev16_w32_eq]

end LibsignalBinary.Proofs.Spqr.PolyCodecEncIntoPbBase
