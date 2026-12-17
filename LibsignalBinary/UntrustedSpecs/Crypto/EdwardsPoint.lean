/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.UntrustedSpecs.Crypto.EdwardsPointDefs
public import LibsignalBinary.UntrustedSpecs.Crypto.EdwardsPointLiftDefs
public import LibsignalBinary.Specifications.LibsignalE2E.PqxdhModelLink
import LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.CurveSpecs
import LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards
import LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.PointCodec
import LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational
import LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Phase4RefBridge
import LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Phase4SymbolicBridge

/-!
# Ed25519 / EdwardsPoint Algebraic & Symbolic-Bridge Interface

**Checked by Lean.** Untrusted public specification interface exposing the `Fp` algebraic
typeclass instances (`Lean.Grind.{Semiring,Ring,CommRing,Field}`), twisted Edwards group and
scalar-multiplication laws, Ed25519 point-codec roundtrips, Montgomery–Edwards birational
lemmas, and `montLiftEd` / `blockLevelPrims` / `SignalPqxdh` bridges proved under
`LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.*`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.UntrustedSpecs.Crypto.EdwardsPoint

open VerifiedLibraries.Common (
  p25519 edOrderL fpAdd fpSub fpNeg fpMul fpSq fpInv
  EdPoint EdExtPoint edZero edExtZero edExtOfAffine edBasepoint
  edOnCurve edAdd edSub edNeg edSmul edExtSmulLoop
  leBytesToNat natToLeBytes encodeEd decodeEdRfc)
open CryptoVerification.E2E (
  PEParams UnreachedPqxdhPrimitives ofU8 toU8 u8Vec vecU8 blockLevelPrims)

/-! ## `Fp` Algebraic Instances & Value Lemmas -/

instance : Lean.Grind.Semiring Fp where
  add_zero := by exact Lean.Grind.Semiring.add_zero
  add_comm := by exact Lean.Grind.Semiring.add_comm
  add_assoc := by exact Lean.Grind.Semiring.add_assoc
  mul_assoc := by exact Lean.Grind.Semiring.mul_assoc
  mul_one := by exact Lean.Grind.Semiring.mul_one
  one_mul := by exact Lean.Grind.Semiring.one_mul
  left_distrib := by exact Lean.Grind.Semiring.left_distrib
  right_distrib := by exact Lean.Grind.Semiring.right_distrib
  zero_mul := by exact Lean.Grind.Semiring.zero_mul
  mul_zero := by exact Lean.Grind.Semiring.mul_zero
  pow_zero := by exact Lean.Grind.Semiring.pow_zero
  pow_succ := by exact Lean.Grind.Semiring.pow_succ
  ofNat_succ := by exact Lean.Grind.Semiring.ofNat_succ
  ofNat_eq_natCast := by exact Lean.Grind.Semiring.ofNat_eq_natCast
  nsmul_eq_natCast_mul := by exact Lean.Grind.Semiring.nsmul_eq_natCast_mul

instance : Lean.Grind.Ring Fp where
  neg_add_cancel := by exact Lean.Grind.Ring.neg_add_cancel
  sub_eq_add_neg := by exact Lean.Grind.Ring.sub_eq_add_neg
  neg_zsmul := by exact Lean.Grind.Ring.neg_zsmul
  zsmul_natCast_eq_nsmul := by exact Lean.Grind.Ring.zsmul_natCast_eq_nsmul
  intCast_ofNat := by exact Lean.Grind.Ring.intCast_ofNat
  intCast_neg := by exact Lean.Grind.Ring.intCast_neg

instance : Lean.Grind.CommRing Fp where
  mul_comm := by exact Lean.Grind.CommRing.mul_comm

instance : Lean.Grind.Field Fp where
  div_eq_mul_inv := by exact Lean.Grind.Field.div_eq_mul_inv
  zero_ne_one := by exact Lean.Grind.Field.zero_ne_one
  inv_zero := by exact Lean.Grind.Field.inv_zero
  mul_inv_cancel := by exact Lean.Grind.Field.mul_inv_cancel
  zpow_zero := by exact Lean.Grind.Field.zpow_zero
  zpow_succ := by exact Lean.Grind.Field.zpow_succ
  zpow_neg := by exact Lean.Grind.Field.zpow_neg

@[simp] theorem Fp.val_ofNat (n : Nat) : (Fp.ofNat n).val = n % p25519 :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.Fp.val_ofNat n

@[simp] theorem Fp.ofNat_val (a : Fp) : Fp.ofNat a.val = a :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.Fp.ofNat_val a

@[simp] theorem Fp.val_mod (a : Fp) : a.val % p25519 = a.val :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.Fp.val_mod a

@[simp] theorem Fp.ofNat_mod (n : Nat) : Fp.ofNat (n % p25519) = Fp.ofNat n :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.Fp.ofNat_mod n

@[simp] theorem Fp.val_zero : (0 : Fp).val = 0 :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.Fp.val_zero

@[simp] theorem Fp.val_one : (1 : Fp).val = 1 :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.Fp.val_one

@[simp] theorem Fp.val_add (a b : Fp) : (a + b).val = fpAdd a.val b.val :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.Fp.val_add a b

@[simp] theorem Fp.val_sub (a b : Fp) : (a - b).val = fpSub a.val b.val :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.Fp.val_sub a b

@[simp] theorem Fp.val_neg (a : Fp) : (-a).val = fpNeg a.val :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.Fp.val_neg a

@[simp] theorem Fp.val_mul (a b : Fp) : (a * b).val = fpMul a.val b.val :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.Fp.val_mul a b

@[simp] theorem Fp.val_inv (a : Fp) : (a⁻¹).val = fpInv a.val :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.Fp.val_inv a

theorem Fp.mul_ne_zero {a b : Fp} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.Fp.mul_ne_zero ha hb

/-! ## Twisted Edwards Curve Group & Scalar Multiplication Laws -/

@[ext] theorem EdPoint.ext {P Q : EdPoint} (hx : P.x = Q.x) (hy : P.y = Q.y) : P = Q :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.EdPoint.ext hx hy

theorem edOnCurve_x_lt {P : EdPoint} (hP : edOnCurve P = true) : P.x < p25519 :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edOnCurve_x_lt hP

theorem edOnCurve_y_lt {P : EdPoint} (hP : edOnCurve P = true) : P.y < p25519 :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edOnCurve_y_lt hP

@[simp] theorem edOnCurve_edZero : edOnCurve edZero = true :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edOnCurve_edZero

@[simp] theorem edOnCurve_edBasepoint : edOnCurve edBasepoint = true :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edOnCurve_edBasepoint

theorem edOnCurve_edNeg {P : EdPoint} (hP : edOnCurve P = true) :
    edOnCurve (edNeg P) = true :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edOnCurve_edNeg hP

theorem edOnCurve_edAdd {P Q : EdPoint}
    (hP : edOnCurve P = true) (hQ : edOnCurve Q = true) :
    edOnCurve (edAdd P Q) = true :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edOnCurve_edAdd hP hQ

theorem edAdd_comm (P Q : EdPoint) : edAdd P Q = edAdd Q P :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edAdd_comm P Q

@[simp] theorem edAdd_edZero {P : EdPoint} (hP : edOnCurve P = true) :
    edAdd P edZero = P :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edAdd_edZero hP

@[simp] theorem edZero_edAdd {P : EdPoint} (hP : edOnCurve P = true) :
    edAdd edZero P = P :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edZero_edAdd hP

@[simp] theorem edAdd_edNeg_self {P : EdPoint} (hP : edOnCurve P = true) :
    edAdd P (edNeg P) = edZero :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edAdd_edNeg_self hP

@[simp] theorem edNeg_edZero : edNeg edZero = edZero :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edNeg_edZero

@[simp] theorem edNeg_edNeg {P : EdPoint} (hP : edOnCurve P = true) :
    edNeg (edNeg P) = P :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edNeg_edNeg hP

theorem edNeg_edAdd (P Q : EdPoint) :
    edNeg (edAdd P Q) = edAdd (edNeg P) (edNeg Q) :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edNeg_edAdd P Q

theorem edAdd_assoc {P Q R : EdPoint}
    (hP : edOnCurve P = true) (hQ : edOnCurve Q = true) (hR : edOnCurve R = true) :
    edAdd (edAdd P Q) R = edAdd P (edAdd Q R) :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edAdd_assoc hP hQ hR

@[simp] theorem edNatSmul_zero (P : EdPoint) : edNatSmul 0 P = edZero :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edNatSmul_zero P

@[simp] theorem edNatSmul_succ (n : Nat) (P : EdPoint) :
    edNatSmul (n + 1) P = edAdd P (edNatSmul n P) :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edNatSmul_succ n P

theorem edOnCurve_edNatSmul (n : Nat) {P : EdPoint} (hP : edOnCurve P = true) :
    edOnCurve (edNatSmul n P) = true :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edOnCurve_edNatSmul n hP

@[simp] theorem edNatSmul_edZero (n : Nat) : edNatSmul n edZero = edZero :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edNatSmul_edZero n

@[simp] theorem edNatSmul_one {P : EdPoint} (hP : edOnCurve P = true) :
    edNatSmul 1 P = P :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edNatSmul_one hP

theorem edNatSmul_add (m n : Nat) {P : EdPoint} (hP : edOnCurve P = true) :
    edNatSmul (m + n) P = edAdd (edNatSmul m P) (edNatSmul n P) :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edNatSmul_add m n hP

theorem edNatSmul_mul (m n : Nat) {P : EdPoint} (hP : edOnCurve P = true) :
    edNatSmul (m * n) P = edNatSmul m (edNatSmul n P) :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edNatSmul_mul m n hP

theorem edNatSmul_edAdd (n : Nat) {P Q : EdPoint}
    (hP : edOnCurve P = true) (hQ : edOnCurve Q = true) :
    edNatSmul n (edAdd P Q) = edAdd (edNatSmul n P) (edNatSmul n Q) :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edNatSmul_edAdd n hP hQ

theorem edSmul_eq_edNatSmul {n : Nat} {P : EdPoint}
    (hn : n < 2 ^ 256) (hP : edOnCurve P = true) :
    edSmul n P = edNatSmul n P :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edSmul_eq_edNatSmul hn hP

theorem edSmul_edOrderL_edBasepoint : edSmul edOrderL edBasepoint = edZero :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edSmul_edOrderL_edBasepoint

theorem edOrderL_lt_two_pow_256 : edOrderL < 2 ^ 256 :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edOrderL_lt_two_pow_256

theorem edNatSmul_edOrderL_edBasepoint : edNatSmul edOrderL edBasepoint = edZero :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edNatSmul_edOrderL_edBasepoint

theorem edNatSmul_mod_edOrderL_edBasepoint (n : Nat) :
    edNatSmul (n % edOrderL) edBasepoint = edNatSmul n edBasepoint :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edNatSmul_mod_edOrderL_edBasepoint n

/-! ## Point Codec & Little-Endian Byte Lemmas -/

@[simp] theorem encodeEd_length (P : EdPoint) :
    (encodeEd P).length = 32 :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.PointCodec.encodeEd_length P

theorem leBytesToNat_cons (b : BitVec 8) (bs : List (BitVec 8)) :
    leBytesToNat (b :: bs) = leBytesToNat bs * 256 + b.toNat :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.PointCodec.leBytesToNat_cons b bs

theorem leBytesToNat_lt (bs : List (BitVec 8)) :
    leBytesToNat bs < 256 ^ bs.length :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.PointCodec.leBytesToNat_lt bs

theorem natToLeBytes_leBytesToNat (bs : List (BitVec 8)) :
    natToLeBytes bs.length (leBytesToNat bs) = bs :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.PointCodec.natToLeBytes_leBytesToNat bs

theorem leBytesToNat_natToLeBytes_of_lt {len n : Nat} (hn : n < 256 ^ len) :
    leBytesToNat (natToLeBytes len n) = n :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.PointCodec.leBytesToNat_natToLeBytes_of_lt hn

theorem decodeEdRfc_encodeEd {P : EdPoint} (hP : edOnCurve P = true) :
    decodeEdRfc (encodeEd P) = some P :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.PointCodec.decodeEdRfc_encodeEd hP

theorem edOrderL_pos : 0 < edOrderL :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.PointCodec.edOrderL_pos

/-! ## Montgomery–Edwards Birational Lemmas -/

theorem edToMontU_edBasepoint : edToMontU edBasepoint = 9 :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.edToMontU_edBasepoint

theorem edToMontU_lt (P : EdPoint) : edToMontU P < p25519 :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.edToMontU_lt P

theorem edToMontU_edNeg (P : EdPoint) : edToMontU (edNeg P) = edToMontU P :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.edToMontU_edNeg P

theorem montToEdwards_some_onCurve {bs : List (BitVec 8)} {sign : Nat} {P : EdPoint}
    (h : montToEdwards bs sign = some P) : edOnCurve P = true :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.montToEdwards_some_onCurve h

theorem montToEdwards_some_ne_edZero {bs : List (BitVec 8)} {sign : Nat} {P : EdPoint}
    (h : montToEdwards bs sign = some P) : P ≠ edZero :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.montToEdwards_some_ne_edZero h

theorem montToEdwards_some_edToMontU {bs : List (BitVec 8)} {sign : Nat} {P : EdPoint}
    (h : montToEdwards bs sign = some P) : edToMontU P = decodeU255 bs % p25519 :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.montToEdwards_some_edToMontU h

theorem decodeU255_natToLeBytes_of_lt {u : Nat} (hu : u < 2 ^ 255) :
    decodeU255 (natToLeBytes 32 u) = u :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.decodeU255_natToLeBytes_of_lt hu

theorem decodeU255_natToLeBytes_edToMontU (P : EdPoint) :
    decodeU255 (natToLeBytes 32 (edToMontU P)) % p25519 = edToMontU P :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.decodeU255_natToLeBytes_edToMontU P

theorem montToEdwards_edToMontU {A : EdPoint} (hA : edOnCurve A = true) (hne : A ≠ edZero) :
    montToEdwards (natToLeBytes 32 (edToMontU A)) (A.x % 2) = some A :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.montToEdwards_edToMontU hA hne

theorem edBasepoint_ne_edZero : edBasepoint ≠ edZero :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.edBasepoint_ne_edZero

theorem edSmul_eight_eq_edZero_iff {P : EdPoint} (hP : edOnCurve P = true) :
    edSmul 8 P = edZero ↔
      edToMontU P ∈ [0, 1,
        325606250916557431795983626356110631294008115727848805560023387167927233504,
        39382357235489614581723060781553021112529911719440698176882885853963445705823] :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.edSmul_eight_eq_edZero_iff hP

/-! ## `montLiftEd`, `blockLevelPrims`, and Symbolic Refinement Bridges -/

theorem natToLeBytes_len (len n : Nat) : (natToLeBytes len n).length = len :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Phase4RefBridge.natToLeBytes_len len n

@[simp]
theorem ofU8_toU8 (bs : List (BitVec 8)) : ofU8 (toU8 bs) = bs :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Phase4RefBridge.ofU8_toU8 bs

@[simp]
theorem toU8_ofU8 (bs : List UInt8) : toU8 (ofU8 bs) = bs :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Phase4RefBridge.toU8_ofU8 bs

@[simp]
theorem ofU8_length (bs : List UInt8) : (ofU8 bs).length = bs.length :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Phase4RefBridge.ofU8_length bs

@[simp]
theorem toU8_length (bs : List (BitVec 8)) : (toU8 bs).length = bs.length :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Phase4RefBridge.toU8_length bs

@[simp]
theorem vecU8_length {n : Nat} (v : List.Vector (BitVec 8) n) : (vecU8 v).length = n :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Phase4RefBridge.vecU8_length v

theorem u8Vec_toList_of_length {n : Nat} {bs : List UInt8} (h : bs.length = n) :
    (u8Vec n bs).toList = ofU8 bs :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Phase4RefBridge.u8Vec_toList_of_length h

@[simp]
theorem u8Vec_vecU8 {n : Nat} (v : List.Vector (BitVec 8) n) : u8Vec n (vecU8 v) = v :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Phase4RefBridge.u8Vec_vecU8 v

theorem montLiftEd_eq_montToEdwards (u : List.Vector (BitVec 8) 32) (sign : BitVec 8) :
    montLiftEd u sign = montToEdwards u.toList sign.toNat :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Phase4RefBridge.montLiftEd_eq_montToEdwards u sign

theorem montLiftEd_some_onCurve {u : List.Vector (BitVec 8) 32} {sign : BitVec 8} {P : EdPoint}
    (h : montLiftEd u sign = some P) : edOnCurve P = true :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Phase4RefBridge.montLiftEd_some_onCurve h

theorem edSmul_edNeg {n : Nat} {P : EdPoint} (hn : n < 2 ^ 256) (hP : edOnCurve P = true) :
    edSmul n (edNeg P) = edNeg (edSmul n P) :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Phase4RefBridge.edSmul_edNeg hn hP

theorem signalMontLiftEd_eq (u : List.Vector (BitVec 8) 32) (s : BitVec 8) :
    SignalPqxdh.montLiftEd u.toList s = montLiftEd u s :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Phase4RefBridge.signalMontLiftEd_eq u s

theorem isCanonicalRef_blockLevelPrims_eq
    (X : UnreachedPqxdhPrimitives) (W : PEParams) (pk : List UInt8) :
    SignalPqxdh.isCanonicalRef (blockLevelPrims X W) pk =
      if pk.length == 32 && ((pk.getD 31 0 &&& 0x80) == 0) && SignalPqxdh.scalarIsInRange pk then
        match montLiftEd (u8Vec 32 pk) 0#8 with
        | some P => edSmul edOrderL P == edZero
        | none => false
      else false :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Phase4RefBridge.isCanonicalRef_blockLevelPrims_eq
    X W pk

theorem xeddsaVerifyRef_blockLevelPrims_eq
    (X : UnreachedPqxdhPrimitives) (W : PEParams)
    (sha512 : List UInt8 → List UInt8) (pk m sig : List UInt8) :
    SignalPqxdh.xeddsaVerifyRef ({ blockLevelPrims X W with sha512 }) pk m sig =
      if pk.length == 32 && sig.length == 64 && ((sig.getD 63 0 &&& 0x60) == 0) then
        let signBit : UInt8 := (sig.getD 63 0 &&& 0x80) >>> 7
        match montLiftEd (u8Vec 32 pk) signBit.toBitVec with
        | none => false
        | some Apt =>
          let capA := toU8 (encodeEd Apt)
          let capR := sig.take 32
          let sRaw := sig.drop 32
          let sClamped := sRaw.take 31 ++ [sRaw.getD 31 0 &&& 0x7F]
          let hNat := leBytesToNat (u8Vec 64 (sha512 (capR ++ capA ++ m))).toList % edOrderL
          let sNat := leBytesToNat (u8Vec 32 sClamped).toList % edOrderL
          let capRCheck := toU8 (encodeEd (edSub (edSmul sNat edBasepoint) (edSmul hNat Apt)))
          capRCheck == capR
      else false :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Phase4RefBridge.xeddsaVerifyRef_blockLevelPrims_eq
    X W sha512 pk m sig

theorem natToLeBytes_succ (n w : Nat) :
    natToLeBytes (n + 1) w = BitVec.ofNat 8 w :: natToLeBytes n (w / 256) :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Phase4SymbolicBridge.natToLeBytes_succ n w

theorem montLiftEd_congr_decodeU255_mod_p {u1 u2 : List.Vector (BitVec 8) 32}
    {s1 s2 : BitVec 8}
    (hu : decodeU255 u1.toList % p25519 = decodeU255 u2.toList % p25519)
    (hs : (s1 &&& 1#8) = (s2 &&& 1#8)) :
    montLiftEd u1 s1 = montLiftEd u2 s2 :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Phase4SymbolicBridge.montLiftEd_congr_decodeU255_mod_p
    hu hs

theorem montLiftEd_odd_eq_edNeg_of_even {u1 u2 : List.Vector (BitVec 8) 32}
    {s0 s1 : BitVec 8} {P : EdPoint}
    (hu : decodeU255 u1.toList % p25519 = decodeU255 u2.toList % p25519)
    (hs0 : (s0 &&& 1#8) = 0#8)
    (hs1 : (s1 &&& 1#8) = 1#8)
    (hlift : montLiftEd u1 s0 = some P) :
    montLiftEd u2 s1 = some (edNeg P) :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Phase4SymbolicBridge.montLiftEd_odd_eq_edNeg_of_even
    hu hs0 hs1 hlift

theorem montLiftEd_some_props {u : List.Vector (BitVec 8) 32} {s : BitVec 8} {P : EdPoint}
    (h : montLiftEd u s = some P) :
    edOnCurve P = true ∧ P ≠ edZero ∧ edToMontU P = decodeU255 u.toList % p25519 :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Phase4SymbolicBridge.montLiftEd_some_props h

theorem edPoint_eq_or_edNeg_of_edToMontU_eq {A B : EdPoint}
    (hA : edOnCurve A = true) (hB : edOnCurve B = true)
    (hneA : A ≠ edZero) (hneB : B ≠ edZero)
    (hu : edToMontU A = edToMontU B) :
    A = B ∨ A = edNeg B :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Phase4SymbolicBridge.edPoint_eq_or_edNeg_of_edToMontU_eq
    hA hB hneA hneB hu

theorem montLiftEd_eq_some_of_witness {uNat inv1my : Nat} {P : EdPoint}
    (hu_lt : uNat < p25519)
    (hinv_lt : inv1my < p25519)
    (hP : edOnCurve P = true)
    (hne : P ≠ edZero)
    (hpar : P.x % 2 = 0)
    (hinv : fpMul (fpSub 1 P.y) inv1my = 1)
    (hu_eq : fpMul (fpAdd 1 P.y) inv1my = uNat) :
    (∀ (u : List.Vector (BitVec 8) 32) (s : BitVec 8),
      decodeU255 u.toList % p25519 = uNat → (s &&& 1#8) = 0#8 → montLiftEd u s = some P) ∧
    (∀ (u : List.Vector (BitVec 8) 32) (s : BitVec 8),
      decodeU255 u.toList % p25519 = uNat → (s &&& 1#8) = 1#8 → montLiftEd u s = some (edNeg P)) :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Phase4SymbolicBridge.montLiftEd_eq_some_of_witness
    hu_lt hinv_lt hP hne hpar hinv hu_eq

theorem edSmul_edOrderL_eq_edZero_of_extLoop {P : EdPoint}
    (h : let Q := edExtSmulLoop 256 edOrderL (edExtOfAffine P) edExtZero
         Q.X = 0 ∧ Q.Y = Q.Z ∧ Q.Z % p25519 ≠ 0) :
    edSmul edOrderL P = edZero :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Phase4SymbolicBridge.edSmul_edOrderL_eq_edZero_of_extLoop h

theorem edSmul_edOrderL_edNeg_eq_edZero_iff {P : EdPoint} (hP : edOnCurve P = true) :
    (edSmul edOrderL (edNeg P) == edZero) = (edSmul edOrderL P == edZero) :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Phase4SymbolicBridge.edSmul_edOrderL_edNeg_eq_edZero_iff hP

theorem montLiftEd_u9_even {u : List.Vector (BitVec 8) 32} {s : BitVec 8}
    (hu : decodeU255 u.toList % p25519 = 9) (hs : (s &&& 1#8) = 0#8) :
    montLiftEd u s = some edBasepoint :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Phase4SymbolicBridge.montLiftEd_u9_even hu hs

theorem signalMontLiftEd_u9_torsionFree
    {b : List (BitVec 8)} (hb : b.length = 32)
    (hu : decodeU255 b % p25519 = 9) :
    ∃ P : EdPoint, SignalPqxdh.montLiftEd b 0#8 = some P ∧
      (edSmul edOrderL P == edZero) = true :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Phase4SymbolicBridge.signalMontLiftEd_u9_torsionFree
    hb hu

theorem signalMontLiftEd_ekAPub_torsionFree
    {b : List (BitVec 8)} (hb : b.length = 32)
    (hu : decodeU255 b % p25519 = ekAPubNat) :
    ∃ P : EdPoint, SignalPqxdh.montLiftEd b 0#8 = some P ∧
      (edSmul edOrderL P == edZero) = true :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Phase4SymbolicBridge.signalMontLiftEd_ekAPub_torsionFree
    hb hu

end LibsignalBinary.UntrustedSpecs.Crypto.EdwardsPoint
