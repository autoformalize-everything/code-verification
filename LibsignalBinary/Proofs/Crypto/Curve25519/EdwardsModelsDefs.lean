/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs
import ProofLib.ABI.FrameAuto

/-!
# Curve-Model, Window-Table, & Edwards Multiplication `AbiSpec` Interfaces (`EdwardsModelsDefs`)

Defines the internal `AbiSpec` interfaces, signed scalar multiplication helper `edSignedSmul`,
lookup-table representation predicates (`AffineNielsTable8`, `ProjNielsTable8`,
`ProjNielsNafTable8`, `AffineNielsNafTable64`, `BasepointRadix16Table32`), and exported symbol
names shared across `SqrtRatio`, `EdwardsDecompCompress`, `EdwardsDecompNegMont`,
`EdwardsDecompCtEq`, `EdwardsModels`, `EdwardsTables`, `EdwardsMul`, and `Edwards` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs

open AtomSep (
  SepProp Dfrac AbiSpec ptsTo ptsToUninit emp sepExists
)
open VerifiedLibraries.Common (
  p25519 edOrderL fpMul fpSq fpPow
  EdPoint edZero edBasepoint edOnCurve edAdd edNeg edSub edSmul
  leBytesToNat
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 fe51Bytes fe51ToFp Fe51Tight Fe51Wide fe51Zero fe51One
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  Ed51Point ed51Bytes Ed51Valid
  Proj51Point proj51Bytes Proj51Valid
  Completed51Point completed51Bytes Completed51Valid
  ProjNiels51 projNiels51Bytes ProjNiels51Valid
  AffineNiels51 affineNiels51Bytes AffineNiels51Valid
)

/-! ## 1. Re-exported `Field51Base` `AbiSpec` Interfaces -/

export LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (fe51MulSpec fe51Pow22501Spec)

/-- Iterate `fpSq` `k` times (`x^(2^k) mod p25519`). -/
@[expose] def iterFpSq : Nat → Nat → Nat
  | 0, x => x % p25519
  | k + 1, x => iterFpSq k (fpSq x)

/-- AAPCS64 `sret` contract for `FieldElement51::pow2k(self, k)`. -/
@[expose] def fe51Pow2kSpec (outPtr inPtr : BitVec 64) (dqIn : Dfrac) (fe : Fe51) (k : Nat) :
    AbiSpec where
  stackNeed := 96
  pre := fun rb =>
    ⌜rb.x8 = outPtr ∧ rb.x0 = inPtr ∧ rb.x1.truncate 32 = BitVec.ofNat 32 k ∧
      0 < k ∧ k < 2 ^ 32 ∧ Fe51Wide fe ∧
      outPtr.toNat + 40 ≤ 2 ^ 64 ∧ inPtr.toNat + 40 ≤ 2 ^ 64⌝ ∗
    ptsToUninit outPtr 40 ∗ ptsTo inPtr dqIn (fe51Bytes fe)
  post := fun _ _ =>
    (sepExists fun out : Fe51 =>
      ⌜Fe51Tight out ∧ fe51ToFp out = iterFpSq k (fe51ToFp fe)⌝ ∗
      ptsTo outPtr .full (fe51Bytes out)) ∗
    ptsTo inPtr dqIn (fe51Bytes fe)

#derive_abi_frames fe51Pow2kSpec

/-! ## 2. Signed Scalar Multiplication & Window-Table Layouts -/

/-- Signed integer scalar multiplication on `EdPoint` (`|z| < 2^256`). -/
@[expose] def edSignedSmul (z : Int) (P : EdPoint) : EdPoint :=
  if z < 0 then edNeg (edSmul z.natAbs P) else edSmul z.natAbs P

/-- Concatenated byte representation of a list of 120-byte `AffineNiels51` entries. -/
@[expose] def affineNielsTableBytes (ns : List AffineNiels51) : List (BitVec 8) :=
  ns.flatMap affineNiels51Bytes

/-- Concatenated byte representation of a list of 160-byte `ProjNiels51` entries. -/
@[expose] def projNielsTableBytes (ns : List ProjNiels51) : List (BitVec 8) :=
  ns.flatMap projNiels51Bytes

/-- Concatenated 30,720-byte representation of 32 `LookupTable<AffineNielsPoint>` sub-tables. -/
@[expose] def basepointRadix16TableBytes (tabs : List (List AffineNiels51)) : List (BitVec 8) :=
  tabs.flatMap affineNielsTableBytes

/-- Identity `AffineNiels51` `(1, 1, 0)`. -/
@[expose] def fe51AffineNielsZero : AffineNiels51 :=
  ⟨fe51One, fe51One, fe51Zero⟩

/-- Identity `ProjNiels51` `(1, 1, 1, 0)`. -/
@[expose] def fe51ProjNielsZero : ProjNiels51 :=
  ⟨fe51One, fe51One, fe51One, fe51Zero⟩

/-- Radix-16 `LookupTable<AffineNielsPoint>` (`960` bytes): `[1·P, 2·P, ..., 8·P]`. -/
@[expose] def AffineNielsTable8 (ns : List AffineNiels51) (P : EdPoint) : Prop :=
  ns.length = 8 ∧
  ∀ j, j < 8 → AffineNiels51Valid (ns.getD j fe51AffineNielsZero) (edSmul (j + 1) P)

/-- Radix-16 `LookupTable<ProjectiveNielsPoint>` (`1280` bytes): `[1·P, 2·P, ..., 8·P]`. -/
@[expose] def ProjNielsTable8 (ns : List ProjNiels51) (P : EdPoint) : Prop :=
  ns.length = 8 ∧
  ∀ j, j < 8 → ProjNiels51Valid (ns.getD j fe51ProjNielsZero) (edSmul (j + 1) P)

/-- Width-5 NAF `NafLookupTable5<ProjectiveNielsPoint>` (`1280` bytes): `[1·P, 3·P, ..., 15·P]`. -/
@[expose] def ProjNielsNafTable8 (ns : List ProjNiels51) (P : EdPoint) : Prop :=
  ns.length = 8 ∧
  ∀ j, j < 8 → ProjNiels51Valid (ns.getD j fe51ProjNielsZero) (edSmul (2 * j + 1) P)

/-- Width-8 NAF `NafLookupTable8<AffineNielsPoint>` (`7680` bytes): `[1·P, 3·P, ..., 127·P]`. -/
@[expose] def AffineNielsNafTable64 (ns : List AffineNiels51) (P : EdPoint) : Prop :=
  ns.length = 64 ∧
  ∀ j, j < 64 → AffineNiels51Valid (ns.getD j fe51AffineNielsZero) (edSmul (2 * j + 1) P)

/-- `EdwardsBasepointTable` (`30,720` bytes): 32 radix-16 tables for `256^i · B`, `i ∈ [0, 32)`. -/
@[expose] def BasepointRadix16Table32 (tabs : List (List AffineNiels51)) : Prop :=
  tabs.length = 32 ∧
  ∀ i, i < 32 → AffineNielsTable8 (tabs.getD i []) (edSmul (256 ^ i) edBasepoint)

/-! ## 3. Mangled Symbol Names -/

@[expose] def decompressSym : String :=
  "_RNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_18CompressedEdwardsY10decompress"

@[expose] def edwardsCompressSym : String :=
  "_RNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint8compress"

@[expose] def edwardsToMontgomerySym : String :=
  "_RNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint13to_montgomery"

@[expose] def edwardsNegSym : String :=
  "_RNvXso_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPointNtNtNtCs2kXltWtc1W_4core3ops5arith3Neg3neg"

@[expose] def edwardsCtEqSym : String :=
  "_RNvXsd_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPointNtCs7kxhSvIOAtE_6subtle14ConstantTimeEq5ct_eq"

@[expose] def projDoubleSym : String :=
  "_RNvMsa_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsNtB5_15ProjectivePoint6double"

@[expose] def edAddProjNielsSym : String :=
  "_RNvXsb_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3AddRNtB5_20ProjectiveNielsPointE3add"

@[expose] def edSubProjNielsSym : String :=
  "_RNvXsc_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3SubRNtB5_20ProjectiveNielsPointE3sub"

@[expose] def edAddAffineNielsSym : String :=
  "_RNvXsd_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3AddRNtB5_16AffineNielsPointE3add"

@[expose] def edSubAffineNielsSym : String :=
  "_RNvXse_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3SubRNtB5_16AffineNielsPointE3sub"

@[expose] def projLookupFromSym : String :=
  "_RNvXs9_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointEINtNtCs2kXltWtc1W_4core7convert4FromRNtNtB7_7edwards12EdwardsPointE4from"

@[expose] def nafLookup5FromSym : String :=
  "_RNvXs0_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_15NafLookupTable5NtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointEINtNtCs2kXltWtc1W_4core7convert4FromRNtNtB7_7edwards12EdwardsPointE4from"

@[expose] def edwardsMulByPow2Sym : String :=
  "_RNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint12mul_by_pow_2"

@[expose] def edwardsBasepointTableMulBaseSym : String :=
  "_RNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_base"

@[expose] def edwardsMulBaseClampedSym : String :=
  "_RNvMss_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint16mul_base_clamped"

@[expose] def edwardsScalarMulBasepointTableSym : String :=
  "_RNvXsX_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtNtB7_6scalar6ScalarINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtB5_21EdwardsBasepointTableE3mul"

@[expose] def edwardsMulScalarSym : String :=
  "_RNvXsq_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtB5_12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mul"

@[expose] def edwardsIsTorsionFreeSym : String :=
  "_RNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint15is_torsion_free"

@[expose] def edwardsVartimeDoubleScalarMulSym : String :=
  "_RNvMsw_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint35vartime_double_scalar_mul_basepoint"

@[expose] def ed25519BasepointTableSym : String :=
  "_RNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants23ED25519_BASEPOINT_TABLE"

@[expose] def ed25519BasepointTableInnerSym : String :=
  "_RNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDEN"

@[expose] def decompressCallOffsets : List Nat := [0x64, 0xe4, 0x110, 0x16c, 0x210]
@[expose] def edwardsToMontgomeryCallOffsets : List Nat := [0xcc, 0x104, 0x114, 0x124]
@[expose] def edwardsCompressCallOffsets : List Nat := [0x34, 0x68, 0x78, 0x88, 0x98, 0x230]
@[expose] def edwardsCtEqCallOffsets : List Nat := [0x28, 0x38, 0x32c, 0x340, 0x350, 0x640, 0x65c]

/-! ## 4. Curve-Model, Window-Table, & Edwards `AbiSpec` Contracts -/

/-- AAPCS64 `x8`-sret contract for `curve_models::ProjectivePoint::double(out_x8, self_x0)`. -/
@[expose] def projDoubleSpec (outPtr inPtr : BitVec 64) (dqIn : Dfrac)
    (pt : Proj51Point) (P : EdPoint) : AbiSpec where
  stackNeed := 416
  pre := fun rb =>
    ⌜rb.x8 = outPtr ∧
      rb.x0 = inPtr ∧
      Proj51Valid pt P ∧
      outPtr.toNat + 160 ≤ 2 ^ 64 ∧
      inPtr.toNat + 120 ≤ 2 ^ 64⌝ ∗
    ptsToUninit outPtr 160 ∗
    ptsTo inPtr dqIn (proj51Bytes pt)
  post := fun _ _ =>
    (sepExists fun out : Completed51Point =>
      ⌜Completed51Valid out (edAdd P P)⌝ ∗
      ptsTo outPtr .full (completed51Bytes out)) ∗
    ptsTo inPtr dqIn (proj51Bytes pt)

/-- AAPCS64 `x8`-sret contract for `<&EdwardsPoint as Add<&ProjectiveNielsPoint>>::add`. -/
@[expose] def edAddProjNielsSpec (outPtr selfPtr otherPtr : BitVec 64) (dqSelf dqOther : Dfrac)
    (pt : Ed51Point) (n : ProjNiels51) (P Q : EdPoint) : AbiSpec where
  stackNeed := 576
  pre := fun rb =>
    ⌜rb.x8 = outPtr ∧
      rb.x0 = selfPtr ∧
      rb.x1 = otherPtr ∧
      Ed51Valid pt P ∧
      ProjNiels51Valid n Q ∧
      outPtr.toNat + 160 ≤ 2 ^ 64 ∧
      selfPtr.toNat + 160 ≤ 2 ^ 64 ∧
      otherPtr.toNat + 160 ≤ 2 ^ 64⌝ ∗
    ptsToUninit outPtr 160 ∗
    ptsTo selfPtr dqSelf (ed51Bytes pt) ∗
    ptsTo otherPtr dqOther (projNiels51Bytes n)
  post := fun _ _ =>
    (sepExists fun out : Completed51Point =>
      ⌜Completed51Valid out (edAdd P Q)⌝ ∗
      ptsTo outPtr .full (completed51Bytes out)) ∗
    ptsTo selfPtr dqSelf (ed51Bytes pt) ∗
    ptsTo otherPtr dqOther (projNiels51Bytes n)

#derive_abi_frames edAddProjNielsSpec

/-- AAPCS64 `x8`-sret contract for `<&EdwardsPoint as Sub<&ProjectiveNielsPoint>>::sub`. -/
@[expose] def edSubProjNielsSpec (outPtr selfPtr otherPtr : BitVec 64) (dqSelf dqOther : Dfrac)
    (pt : Ed51Point) (n : ProjNiels51) (P Q : EdPoint) : AbiSpec where
  stackNeed := 576
  pre := fun rb =>
    ⌜rb.x8 = outPtr ∧
      rb.x0 = selfPtr ∧
      rb.x1 = otherPtr ∧
      Ed51Valid pt P ∧
      ProjNiels51Valid n Q ∧
      outPtr.toNat + 160 ≤ 2 ^ 64 ∧
      selfPtr.toNat + 160 ≤ 2 ^ 64 ∧
      otherPtr.toNat + 160 ≤ 2 ^ 64⌝ ∗
    ptsToUninit outPtr 160 ∗
    ptsTo selfPtr dqSelf (ed51Bytes pt) ∗
    ptsTo otherPtr dqOther (projNiels51Bytes n)
  post := fun _ _ =>
    (sepExists fun out : Completed51Point =>
      ⌜Completed51Valid out (edSub P Q)⌝ ∗
      ptsTo outPtr .full (completed51Bytes out)) ∗
    ptsTo selfPtr dqSelf (ed51Bytes pt) ∗
    ptsTo otherPtr dqOther (projNiels51Bytes n)

#derive_abi_frames edSubProjNielsSpec

/-- AAPCS64 `x8`-sret contract for `<&EdwardsPoint as Add<&AffineNielsPoint>>::add`. -/
@[expose] def edAddAffineNielsSpec (outPtr selfPtr otherPtr : BitVec 64) (dqSelf dqOther : Dfrac)
    (pt : Ed51Point) (n : AffineNiels51) (P Q : EdPoint) : AbiSpec where
  stackNeed := 528
  pre := fun rb =>
    ⌜rb.x8 = outPtr ∧
      rb.x0 = selfPtr ∧
      rb.x1 = otherPtr ∧
      Ed51Valid pt P ∧
      AffineNiels51Valid n Q ∧
      outPtr.toNat + 160 ≤ 2 ^ 64 ∧
      selfPtr.toNat + 160 ≤ 2 ^ 64 ∧
      otherPtr.toNat + 120 ≤ 2 ^ 64⌝ ∗
    ptsToUninit outPtr 160 ∗
    ptsTo selfPtr dqSelf (ed51Bytes pt) ∗
    ptsTo otherPtr dqOther (affineNiels51Bytes n)
  post := fun _ _ =>
    (sepExists fun out : Completed51Point =>
      ⌜Completed51Valid out (edAdd P Q)⌝ ∗
      ptsTo outPtr .full (completed51Bytes out)) ∗
    ptsTo selfPtr dqSelf (ed51Bytes pt) ∗
    ptsTo otherPtr dqOther (affineNiels51Bytes n)

/-- AAPCS64 `x8`-sret contract for `<&EdwardsPoint as Sub<&AffineNielsPoint>>::sub`. -/
@[expose] def edSubAffineNielsSpec (outPtr selfPtr otherPtr : BitVec 64) (dqSelf dqOther : Dfrac)
    (pt : Ed51Point) (n : AffineNiels51) (P Q : EdPoint) : AbiSpec where
  stackNeed := 528
  pre := fun rb =>
    ⌜rb.x8 = outPtr ∧
      rb.x0 = selfPtr ∧
      rb.x1 = otherPtr ∧
      Ed51Valid pt P ∧
      AffineNiels51Valid n Q ∧
      outPtr.toNat + 160 ≤ 2 ^ 64 ∧
      selfPtr.toNat + 160 ≤ 2 ^ 64 ∧
      otherPtr.toNat + 120 ≤ 2 ^ 64⌝ ∗
    ptsToUninit outPtr 160 ∗
    ptsTo selfPtr dqSelf (ed51Bytes pt) ∗
    ptsTo otherPtr dqOther (affineNiels51Bytes n)
  post := fun _ _ =>
    (sepExists fun out : Completed51Point =>
      ⌜Completed51Valid out (edSub P Q)⌝ ∗
      ptsTo outPtr .full (completed51Bytes out)) ∗
    ptsTo selfPtr dqSelf (ed51Bytes pt) ∗
    ptsTo otherPtr dqOther (affineNiels51Bytes n)

/-- AAPCS64 contract for `LookupTable<AffineNielsPoint>::select(out_x0, table_x1, x_w2)`. -/
@[expose] def affineLookupSelectSpec (outPtr tablePtr : BitVec 64) (dqTab : Dfrac)
    (ns : List AffineNiels51) (P : EdPoint) (d : BitVec 8) : AbiSpec where
  stackNeed := 224
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧
      rb.x1 = tablePtr ∧
      rb.x2.truncate 8 = d ∧
      -8 ≤ d.toInt ∧
      d.toInt ≤ 8 ∧
      edOnCurve P = true ∧
      AffineNielsTable8 ns P ∧
      outPtr.toNat + 120 ≤ 2 ^ 64 ∧
      tablePtr.toNat + 960 ≤ 2 ^ 64⌝ ∗
    ptsToUninit outPtr 120 ∗
    ptsTo tablePtr dqTab (affineNielsTableBytes ns)
  post := fun _ _ =>
    (sepExists fun out : AffineNiels51 =>
      ⌜AffineNiels51Valid out (edSignedSmul d.toInt P)⌝ ∗
      ptsTo outPtr .full (affineNiels51Bytes out)) ∗
    ptsTo tablePtr dqTab (affineNielsTableBytes ns)

/-- AAPCS64 contract for `LookupTable<ProjectiveNielsPoint>::select(out_x0, table_x1, x_w2)`. -/
@[expose] def projLookupSelectSpec (outPtr tablePtr : BitVec 64) (dqTab : Dfrac)
    (ns : List ProjNiels51) (P : EdPoint) (d : BitVec 8) : AbiSpec where
  stackNeed := 272
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧
      rb.x1 = tablePtr ∧
      rb.x2.truncate 8 = d ∧
      -8 ≤ d.toInt ∧
      d.toInt ≤ 8 ∧
      edOnCurve P = true ∧
      ProjNielsTable8 ns P ∧
      outPtr.toNat + 160 ≤ 2 ^ 64 ∧
      tablePtr.toNat + 1280 ≤ 2 ^ 64⌝ ∗
    ptsToUninit outPtr 160 ∗
    ptsTo tablePtr dqTab (projNielsTableBytes ns)
  post := fun _ _ =>
    (sepExists fun out : ProjNiels51 =>
      ⌜ProjNiels51Valid out (edSignedSmul d.toInt P)⌝ ∗
      ptsTo outPtr .full (projNiels51Bytes out)) ∗
    ptsTo tablePtr dqTab (projNielsTableBytes ns)

/-- AAPCS64 `x8`-sret contract for `LookupTable<ProjectiveNielsPoint>::from(out_x8, pt_x0)`. -/
@[expose] def projLookupFromSpec (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac)
    (pt : Ed51Point) (P : EdPoint) : AbiSpec where
  stackNeed := 2480
  pre := fun rb =>
    ⌜rb.x8 = outPtr ∧
      rb.x0 = selfPtr ∧
      Ed51Valid pt P ∧
      outPtr.toNat + 1280 ≤ 2 ^ 64 ∧
      selfPtr.toNat + 160 ≤ 2 ^ 64⌝ ∗
    ptsToUninit outPtr 1280 ∗
    ptsTo selfPtr dqSelf (ed51Bytes pt)
  post := fun _ _ =>
    (sepExists fun ns : List ProjNiels51 =>
      ⌜ProjNielsTable8 ns P⌝ ∗
      ptsTo outPtr .full (projNielsTableBytes ns)) ∗
    ptsTo selfPtr dqSelf (ed51Bytes pt)

/-- AAPCS64 `x8`-sret contract for `NafLookupTable5<ProjectiveNielsPoint>::from(out_x8, pt_x0)`. -/
@[expose] def nafLookup5FromSpec (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac)
    (pt : Ed51Point) (P : EdPoint) : AbiSpec where
  stackNeed := 2640
  pre := fun rb =>
    ⌜rb.x8 = outPtr ∧
      rb.x0 = selfPtr ∧
      Ed51Valid pt P ∧
      outPtr.toNat + 1280 ≤ 2 ^ 64 ∧
      selfPtr.toNat + 160 ≤ 2 ^ 64⌝ ∗
    ptsToUninit outPtr 1280 ∗
    ptsTo selfPtr dqSelf (ed51Bytes pt)
  post := fun _ _ =>
    (sepExists fun ns : List ProjNiels51 =>
      ⌜ProjNielsNafTable8 ns P⌝ ∗
      ptsTo outPtr .full (projNielsTableBytes ns)) ∗
    ptsTo selfPtr dqSelf (ed51Bytes pt)

/-- AAPCS64 `x8`-sret contract for `<EdwardsPoint as Neg>::neg(out_x8, self_x0)`. -/
@[expose] def edwardsNegSpec (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac)
    (pt : Ed51Point) (P : EdPoint) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x8 = outPtr ∧
      rb.x0 = selfPtr ∧
      Ed51Valid pt P ∧
      outPtr.toNat + 160 ≤ 2 ^ 64 ∧
      selfPtr.toNat + 160 ≤ 2 ^ 64⌝ ∗
    ptsToUninit outPtr 160 ∗
    ptsTo selfPtr dqSelf (ed51Bytes pt)
  post := fun _ _ =>
    (sepExists fun out : Ed51Point =>
      ⌜Ed51Valid out (edNeg P)⌝ ∗
      ptsTo outPtr .full (ed51Bytes out)) ∗
    ptsTo selfPtr dqSelf (ed51Bytes pt)

/-- Iterated point doubling `2^k · P` on `EdPoint`. -/
@[expose] def iterEdDouble : Nat → EdPoint → EdPoint
  | 0, P => P
  | k + 1, P => iterEdDouble k (edAdd P P)

/-- AAPCS64 `x8`-sret contract for `EdwardsPoint::mul_by_pow_2(out_x8, self_x0, k_w1)`. -/
@[expose] def edwardsMulByPow2Spec (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac)
    (pt : Ed51Point) (P : EdPoint) (k : Nat) : AbiSpec where
  stackNeed := 928
  pre := fun rb =>
    ⌜rb.x8 = outPtr ∧
      rb.x0 = selfPtr ∧
      rb.x1.truncate 32 = BitVec.ofNat 32 k ∧
      0 < k ∧
      k < 2 ^ 32 ∧
      Ed51Valid pt P ∧
      outPtr.toNat + 160 ≤ 2 ^ 64 ∧
      selfPtr.toNat + 160 ≤ 2 ^ 64⌝ ∗
    ptsToUninit outPtr 160 ∗
    ptsTo selfPtr dqSelf (ed51Bytes pt)
  post := fun _ _ =>
    (sepExists fun out : Ed51Point =>
      ⌜Ed51Valid out (iterEdDouble k P)⌝ ∗
      ptsTo outPtr .full (ed51Bytes out)) ∗
    ptsTo selfPtr dqSelf (ed51Bytes pt)

/-- AAPCS64 `x8`-sret contract for `EdwardsBasepointTable::mul_base(out_x8, table_x0, scalar_x1)`
    with persistent `ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDEN` in `ctx`. -/
@[expose] def edwardsBasepointTableMulBaseSpec (tableAddr outPtr scalarPtr : BitVec 64)
    (dqScalar : Dfrac) (sBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 1696
  pre := fun rb =>
    ⌜rb.x8 = outPtr ∧
      rb.x0 = tableAddr ∧
      rb.x1 = scalarPtr ∧
      sBytes.length = 32 ∧
      leBytesToNat sBytes < 2 ^ 255 ∧
      outPtr.toNat + 160 ≤ 2 ^ 64 ∧
      scalarPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsToUninit outPtr 160 ∗
    ptsTo scalarPtr dqScalar sBytes
  post := fun _ _ =>
    (sepExists fun out : Ed51Point =>
      ⌜Ed51Valid out (edSmul (leBytesToNat sBytes) edBasepoint)⌝ ∗
      ptsTo outPtr .full (ed51Bytes out)) ∗
    ptsTo scalarPtr dqScalar sBytes

/-- AAPCS64 `x8`-sret contract for `<&Scalar as Mul<&EdwardsBasepointTable>>::mul(out_x8, scalar_x0, table_x1)`. -/
@[expose] def edwardsScalarMulBasepointTableSpec (tableAddr outPtr scalarPtr : BitVec 64)
    (dqScalar : Dfrac) (sBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 1696
  pre := fun rb =>
    ⌜rb.x8 = outPtr ∧
      rb.x0 = scalarPtr ∧
      rb.x1 = tableAddr ∧
      sBytes.length = 32 ∧
      leBytesToNat sBytes < 2 ^ 255 ∧
      outPtr.toNat + 160 ≤ 2 ^ 64 ∧
      scalarPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsToUninit outPtr 160 ∗
    ptsTo scalarPtr dqScalar sBytes
  post := fun _ _ =>
    (sepExists fun out : Ed51Point =>
      ⌜Ed51Valid out (edSmul (leBytesToNat sBytes) edBasepoint)⌝ ∗
      ptsTo outPtr .full (ed51Bytes out)) ∗
    ptsTo scalarPtr dqScalar sBytes

#derive_abi_frames edwardsScalarMulBasepointTableSpec

/-- AAPCS64 `x8`-sret contract for `<&EdwardsPoint as Mul<&Scalar>>::mul(out_x8, pt_x0, scalar_x1)`. -/
@[expose] def edwardsMulScalarSpec (outPtr ptPtr scalarPtr : BitVec 64)
    (dqPt dqScalar : Dfrac) (pt : Ed51Point) (P : EdPoint) (sBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 4496
  pre := fun rb =>
    ⌜rb.x8 = outPtr ∧
      rb.x0 = ptPtr ∧
      rb.x1 = scalarPtr ∧
      Ed51Valid pt P ∧
      sBytes.length = 32 ∧
      leBytesToNat sBytes < 2 ^ 255 ∧
      outPtr.toNat + 160 ≤ 2 ^ 64 ∧
      ptPtr.toNat + 160 ≤ 2 ^ 64 ∧
      scalarPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsToUninit outPtr 160 ∗
    ptsTo ptPtr dqPt (ed51Bytes pt) ∗
    ptsTo scalarPtr dqScalar sBytes
  post := fun _ _ =>
    (sepExists fun out : Ed51Point =>
      ⌜Ed51Valid out (edSmul (leBytesToNat sBytes) P)⌝ ∗
      ptsTo outPtr .full (ed51Bytes out)) ∗
    ptsTo ptPtr dqPt (ed51Bytes pt) ∗
    ptsTo scalarPtr dqScalar sBytes

/-- AAPCS64 contract for `EdwardsPoint::is_torsion_free(self_x0) -> bool`. -/
@[expose] def edwardsIsTorsionFreeSpec (selfPtr : BitVec 64) (dqSelf : Dfrac)
    (pt : Ed51Point) (P : EdPoint) : AbiSpec where
  stackNeed := 4848
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧
      Ed51Valid pt P ∧
      selfPtr.toNat + 160 ≤ 2 ^ 64⌝ ∗
    ptsTo selfPtr dqSelf (ed51Bytes pt)
  post := fun _ rb' =>
    ⌜rb'.x0 = if edSmul edOrderL P == edZero then 1#64 else 0#64⌝ ∗
    ptsTo selfPtr dqSelf (ed51Bytes pt)

/-- AAPCS64 `x8`-sret contract for
    `EdwardsPoint::vartime_double_scalar_mul_basepoint(out_x8, a_x0, A_x1, b_x2)`. -/
@[expose] def edwardsVartimeDoubleScalarMulSpec (outPtr aPtr ptPtr bPtr : BitVec 64)
    (dqA dqPt dqB : Dfrac) (aBytes : List (BitVec 8)) (pt : Ed51Point) (P : EdPoint)
    (bBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 5008
  pre := fun rb =>
    ⌜rb.x8 = outPtr ∧
      rb.x0 = aPtr ∧
      rb.x1 = ptPtr ∧
      rb.x2 = bPtr ∧
      Ed51Valid pt P ∧
      aBytes.length = 32 ∧
      bBytes.length = 32 ∧
      leBytesToNat aBytes < 2 ^ 255 ∧
      leBytesToNat bBytes < 2 ^ 255 ∧
      outPtr.toNat + 160 ≤ 2 ^ 64 ∧
      aPtr.toNat + 32 ≤ 2 ^ 64 ∧
      ptPtr.toNat + 160 ≤ 2 ^ 64 ∧
      bPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsToUninit outPtr 160 ∗
    ptsTo aPtr dqA aBytes ∗
    ptsTo ptPtr dqPt (ed51Bytes pt) ∗
    ptsTo bPtr dqB bBytes
  post := fun _ _ =>
    (sepExists fun out : Ed51Point =>
      ⌜Ed51Valid out
        (edAdd (edSmul (leBytesToNat aBytes) P) (edSmul (leBytesToNat bBytes) edBasepoint))⌝ ∗
      ptsTo outPtr .full (ed51Bytes out)) ∗
    ptsTo aPtr dqA aBytes ∗
    ptsTo ptPtr dqPt (ed51Bytes pt) ∗
    ptsTo bPtr dqB bBytes

end LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs
