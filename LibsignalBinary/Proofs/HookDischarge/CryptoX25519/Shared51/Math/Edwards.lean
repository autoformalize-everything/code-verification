/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Field -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards -- proof-setup: allow-public-import
public import LibsignalBinary.UntrustedSpecs.Crypto.EdwardsPointDefs

/-!
# Twisted Edwards Curve Completeness, Group Laws, & Extended Coordinates (`LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Edwards`)

Pure `0-sorry` mathematical proofs for the Ed25519 twisted Edwards curve
$-x^2 + y^2 \equiv 1 + d x^2 y^2 \pmod{p_{25519}}$ (`LibsignalBinary.Specifications.Curve25519`):
1. Prime field type `Fp` ($\mathbb{F}_{p_{25519}}$) equipped with `Lean.Grind.CommRing` and
   `Lean.Grind.Field` instances.
2. Completeness of twisted Edwards addition (`edAdd_denom_add_ne_zero` and `edAdd_denom_sub_ne_zero`)
   for all curve points `edOnCurve P = true`, `edOnCurve Q = true`, deduced from `edD_nonsquare`.
3. Curve closure and abelian group laws (`edOnCurve_edZero`, `edOnCurve_edBasepoint`,
   `edOnCurve_edNeg`, `edOnCurve_edAdd`, `edAdd_comm`, `edAdd_edZero`, `edZero_edAdd`,
   `edAdd_edNeg_self`, `edNeg_edAdd_self`, `edAdd_assoc`, `edSub_eq_iff_eq_edAdd`).
4. Homogeneous extended coordinate validity (`EdExtValid`), equivalence of `edExtAdd` with
   `edAdd` (`edExtAdd_toAffine`, `edExtValid_edExtAdd`), and `edSmul` homomorphism laws
   (`edSmul_eq_edNatSmul`, `edNatSmul_add`, `edNatSmul_mul`, `edSmul_edOrderL_edBasepoint`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Edwards

open VerifiedLibraries.Common (
  p25519 edOrderL fpAdd fpSub fpNeg fpMul fpSq fpInv sqrtM1 edD edD2 EdPoint EdExtPoint edZero
  edExtZero edExtOfAffine edExtToAffine edBasepoint edOnCurve edExtAdd edAdd edNeg edSub
  edExtSmulLoop edSmul)
open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Field (
  p25519_pos fpAdd_lt fpSub_lt fpNeg_lt fpMul_lt edD_mod_p fpAdd_mod_left fpAdd_comm fpAdd_assoc
  fpNeg_fpNeg fpSub_eq_fpAdd_fpNeg fpNeg_fpAdd_self fpMul_comm fpMul_assoc zero_fpMul fpMul_one
  fpMul_fpAdd fpAdd_fpMul fpNeg_fpMul fpInv_lt fpInv_zero fpInv_one fpMul_fpInv_cancel
  fpInv_eq_of_fpMul_eq_one edD_nonsquare fpSq_sqrtM1_eq_fpNeg_one)
attribute [local irreducible] fpInv

/-! ## 1. Prime Field Type `Fp` ($\mathbb{F}_{p_{25519}}$) with `Lean.Grind.Field` Instance -/

abbrev Fp := LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.Fp
abbrev Fp.val (x : Fp) : Nat := LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.Fp.val x
abbrev Fp.isLt (x : Fp) : x.val < p25519 := LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.Fp.isLt x
abbrev Fp.mk (val : Nat) (isLt : val < p25519) : Fp := LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.Fp.mk val isLt
@[ext] theorem Fp.ext {a b : Fp} (h : a.val = b.val) : a = b :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.Fp.ext a b h
@[expose] def Fp.ofNat (n : Nat) : Fp := ⟨n % p25519, Nat.mod_lt n p25519_pos⟩

@[simp] theorem Fp.val_ofNat (n : Nat) : (Fp.ofNat n).val = n % p25519 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.Fp.val_ofNat n
@[simp] theorem Fp.ofNat_val (a : Fp) : Fp.ofNat a.val = a :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.Fp.ofNat_val a
@[simp] theorem Fp.val_mod (a : Fp) : a.val % p25519 = a.val :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.Fp.val_mod a
@[simp] theorem Fp.ofNat_mod (n : Nat) : Fp.ofNat (n % p25519) = Fp.ofNat n :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.Fp.ofNat_mod n
theorem Fp.ofNat_eq_iff (a b : Nat) : Fp.ofNat a = Fp.ofNat b ↔ a % p25519 = b % p25519 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.Fp.ofNat_eq_iff a b
theorem Fp.eq_of_ofNat_eq {a b : Nat} (ha : a < p25519) (hb : b < p25519)
    (h : Fp.ofNat a = Fp.ofNat b) : a = b :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.Fp.eq_of_ofNat_eq a b ha hb h
abbrev Fp.npow := LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.Fp.npow
@[expose] def Fp.zpow (a : Fp) : Int → Fp
  | .ofNat n => a ^ n
  | .negSucc n => (a ^ (n + 1))⁻¹

@[simp] theorem Fp.val_zero : (0 : Fp).val = 0 :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.Fp.val_zero
@[simp] theorem Fp.val_one : (1 : Fp).val = 1 :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.Fp.val_one
@[simp] theorem Fp.val_add (a b : Fp) : (a + b).val = fpAdd a.val b.val :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.Fp.val_add a b
@[simp] theorem Fp.val_sub (a b : Fp) : (a - b).val = fpSub a.val b.val :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.Fp.val_sub a b
@[simp] theorem Fp.val_neg (a : Fp) : (-a).val = fpNeg a.val :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.Fp.val_neg a
@[simp] theorem Fp.val_mul (a b : Fp) : (a * b).val = fpMul a.val b.val :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.Fp.val_mul a b
@[simp] theorem Fp.val_inv (a : Fp) : (a⁻¹).val = fpInv a.val :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.Fp.val_inv a
@[simp] theorem Fp.ofNat_zero : Fp.ofNat 0 = 0 :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.Fp.ofNat_zero
@[simp] theorem Fp.ofNat_one : Fp.ofNat 1 = 1 :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.Fp.ofNat_one
@[simp] theorem Fp.ofNat_fpAdd (a b : Nat) : Fp.ofNat (fpAdd a b) = Fp.ofNat a + Fp.ofNat b :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.Fp.ofNat_fpAdd a b
@[simp] theorem Fp.ofNat_fpSub (a b : Nat) : Fp.ofNat (fpSub a b) = Fp.ofNat a - Fp.ofNat b :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.Fp.ofNat_fpSub a b
@[simp] theorem Fp.ofNat_fpNeg (a : Nat) : Fp.ofNat (fpNeg a) = -Fp.ofNat a :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.Fp.ofNat_fpNeg a
@[simp] theorem Fp.ofNat_fpMul (a b : Nat) : Fp.ofNat (fpMul a b) = Fp.ofNat a * Fp.ofNat b :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.Fp.ofNat_fpMul a b
@[simp] theorem Fp.ofNat_fpSq (a : Nat) : Fp.ofNat (fpSq a) = Fp.ofNat a * Fp.ofNat a :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.Fp.ofNat_fpSq a
@[simp] theorem Fp.ofNat_fpInv (a : Nat) : Fp.ofNat (fpInv a) = (Fp.ofNat a)⁻¹ :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.Fp.ofNat_fpInv a
theorem Fp.ofNat_ne_zero_iff (a : Nat) : Fp.ofNat a ≠ 0 ↔ a % p25519 ≠ 0 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.Fp.ofNat_ne_zero_iff a
theorem Fp.intCast_neg_lemma (i : Int) : (Int.cast (-i) : Fp) = -(Int.cast i : Fp) :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.Fp.intCast_neg_lemma i
theorem Fp.inv_inv (a : Fp) : (a⁻¹)⁻¹ = a :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.Fp.inv_inv a
theorem Fp.edD_nonsquare : ¬ ∃ r : Fp, r * r = Fp.ofNat edD :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.Fp.edD_nonsquare
theorem Fp.sqrtM1_sq : Fp.ofNat sqrtM1 * Fp.ofNat sqrtM1 = -1 :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.Fp.sqrtM1_sq
theorem Fp.two_ne_zero : (2 : Fp) ≠ 0 :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.Fp.two_ne_zero
/-! ## 2. Twisted Edwards Curve Equation & Completeness -/

@[ext] theorem EdPoint.ext {P Q : EdPoint} (hx : P.x = Q.x) (hy : P.y = Q.y) : P = Q :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.EdPoint.ext P Q hx hy
theorem edOnCurve_iff (P : EdPoint) :
    edOnCurve P = true ↔
      P.x < p25519 ∧ P.y < p25519 ∧
      fpAdd (fpNeg (fpSq P.x)) (fpSq P.y) =
        fpAdd 1 (fpMul edD (fpMul (fpSq P.x) (fpSq P.y))) :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edOnCurve_iff P
theorem edOnCurve_x_lt {P : EdPoint} (hP : edOnCurve P = true) : P.x < p25519 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edOnCurve_x_lt P hP
theorem edOnCurve_y_lt {P : EdPoint} (hP : edOnCurve P = true) : P.y < p25519 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edOnCurve_y_lt P hP
theorem edOnCurve_eq {P : EdPoint} (hP : edOnCurve P = true) :
    fpAdd (fpNeg (fpSq P.x)) (fpSq P.y) =
      fpAdd 1 (fpMul edD (fpMul (fpSq P.x) (fpSq P.y))) :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edOnCurve_eq P hP
theorem edOnCurve_fp_eq {P : EdPoint} (hP : edOnCurve P = true) :
    -(Fp.ofNat P.x * Fp.ofNat P.x) + Fp.ofNat P.y * Fp.ofNat P.y =
      1 + Fp.ofNat edD * ((Fp.ofNat P.x * Fp.ofNat P.x) * (Fp.ofNat P.y * Fp.ofNat P.y)) :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edOnCurve_fp_eq P hP
theorem edOnCurve_of_fp_eq {P : EdPoint} (hx : P.x < p25519) (hy : P.y < p25519)
    (h : -(Fp.ofNat P.x * Fp.ofNat P.x) + Fp.ofNat P.y * Fp.ofNat P.y =
      1 + Fp.ofNat edD * ((Fp.ofNat P.x * Fp.ofNat P.x) * (Fp.ofNat P.y * Fp.ofNat P.y))) :
    edOnCurve P = true :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edOnCurve_of_fp_eq P hx hy h
/-- Curve equation in the form $(d y^2 + 1) x^2 \equiv y^2 - 1 \pmod{p_{25519}}$ used by `recoverXEven`. -/
theorem edOnCurve_curve_eq {P : EdPoint} (hP : edOnCurve P = true) :
    fpMul (fpAdd (fpMul edD (fpSq P.y)) 1) (fpSq P.x) = fpSub (fpSq P.y) 1 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edOnCurve_curve_eq P hP
@[simp] theorem edOnCurve_edZero : edOnCurve edZero = true :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edOnCurve_edZero
@[simp] theorem edOnCurve_edBasepoint : edOnCurve edBasepoint = true :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edOnCurve_edBasepoint
theorem edOnCurve_edNeg {P : EdPoint} (hP : edOnCurve P = true) :
    edOnCurve (edNeg P) = true :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edOnCurve_edNeg P hP
/-- **Twisted Edwards Completeness (`+`)**: for any two curve points $P, Q$,
    $1 + d x_1 x_2 y_1 y_2 \not\equiv 0 \pmod{p_{25519}}$. -/
theorem edAdd_denom_add_ne_zero {P Q : EdPoint}
    (hP : edOnCurve P = true) (hQ : edOnCurve Q = true) :
    fpAdd 1 (fpMul edD (fpMul (fpMul P.x Q.x) (fpMul P.y Q.y))) ≠ 0 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edAdd_denom_add_ne_zero P Q hP hQ
/-- **Twisted Edwards Completeness (`-`)**: for any two curve points $P, Q$,
    $1 - d x_1 x_2 y_1 y_2 \not\equiv 0 \pmod{p_{25519}}$. -/
theorem edAdd_denom_sub_ne_zero {P Q : EdPoint}
    (hP : edOnCurve P = true) (hQ : edOnCurve Q = true) :
    fpSub 1 (fpMul edD (fpMul (fpMul P.x Q.x) (fpMul P.y Q.y))) ≠ 0 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edAdd_denom_sub_ne_zero P Q hP hQ
/-! ## 3. Twisted Edwards Abelian Group Laws on `EdPoint` -/

theorem edAdd_x_lt (P Q : EdPoint) : (edAdd P Q).x < p25519 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edAdd_x_lt P Q
theorem edAdd_y_lt (P Q : EdPoint) : (edAdd P Q).y < p25519 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edAdd_y_lt P Q
theorem edAdd_fp_x (P Q : EdPoint) :
    Fp.ofNat (edAdd P Q).x =
      (Fp.ofNat P.x * Fp.ofNat Q.y + Fp.ofNat P.y * Fp.ofNat Q.x) *
        (1 + Fp.ofNat edD * ((Fp.ofNat P.x * Fp.ofNat Q.x) * (Fp.ofNat P.y * Fp.ofNat Q.y)))⁻¹ :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edAdd_fp_x P Q
theorem edAdd_fp_y (P Q : EdPoint) :
    Fp.ofNat (edAdd P Q).y =
      (Fp.ofNat P.y * Fp.ofNat Q.y + Fp.ofNat P.x * Fp.ofNat Q.x) *
        (1 - Fp.ofNat edD * ((Fp.ofNat P.x * Fp.ofNat Q.x) * (Fp.ofNat P.y * Fp.ofNat Q.y)))⁻¹ :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edAdd_fp_y P Q
theorem edAdd_fp_denom_add_ne_zero {P Q : EdPoint}
    (hP : edOnCurve P = true) (hQ : edOnCurve Q = true) :
    (1 : Fp) + Fp.ofNat edD * ((Fp.ofNat P.x * Fp.ofNat Q.x) * (Fp.ofNat P.y * Fp.ofNat Q.y)) ≠ 0 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edAdd_fp_denom_add_ne_zero P Q hP hQ
theorem edAdd_fp_denom_sub_ne_zero {P Q : EdPoint}
    (hP : edOnCurve P = true) (hQ : edOnCurve Q = true) :
    (1 : Fp) - Fp.ofNat edD * ((Fp.ofNat P.x * Fp.ofNat Q.x) * (Fp.ofNat P.y * Fp.ofNat Q.y)) ≠ 0 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edAdd_fp_denom_sub_ne_zero P Q hP hQ
theorem edOnCurve_edAdd {P Q : EdPoint}
    (hP : edOnCurve P = true) (hQ : edOnCurve Q = true) :
    edOnCurve (edAdd P Q) = true :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edOnCurve_edAdd P Q hP hQ
theorem edOnCurve_edSub {P Q : EdPoint}
    (hP : edOnCurve P = true) (hQ : edOnCurve Q = true) :
    edOnCurve (edSub P Q) = true :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edOnCurve_edSub P Q hP hQ
theorem edAdd_comm (P Q : EdPoint) : edAdd P Q = edAdd Q P :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edAdd_comm P Q
@[simp] theorem edAdd_edZero {P : EdPoint} (hP : edOnCurve P = true) :
    edAdd P edZero = P :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edAdd_edZero P hP
@[simp] theorem edZero_edAdd {P : EdPoint} (hP : edOnCurve P = true) :
    edAdd edZero P = P :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edZero_edAdd P hP
@[simp] theorem edAdd_edNeg_self {P : EdPoint} (hP : edOnCurve P = true) :
    edAdd P (edNeg P) = edZero :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edAdd_edNeg_self P hP
@[simp] theorem edNeg_edAdd_self {P : EdPoint} (hP : edOnCurve P = true) :
    edAdd (edNeg P) P = edZero :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edNeg_edAdd_self P hP
@[simp] theorem edSub_self {P : EdPoint} (hP : edOnCurve P = true) :
    edSub P P = edZero :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edSub_self P hP
@[simp] theorem edNeg_edZero : edNeg edZero = edZero :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edNeg_edZero
@[simp] theorem edNeg_edNeg {P : EdPoint} (hP : edOnCurve P = true) :
    edNeg (edNeg P) = P :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edNeg_edNeg P hP
theorem edNeg_edAdd (P Q : EdPoint) :
    edNeg (edAdd P Q) = edAdd (edNeg P) (edNeg Q) :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edNeg_edAdd P Q
theorem edAdd_assoc {P Q R : EdPoint}
    (hP : edOnCurve P = true) (hQ : edOnCurve Q = true) (hR : edOnCurve R = true) :
    edAdd (edAdd P Q) R = edAdd P (edAdd Q R) :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edAdd_assoc P Q R hP hQ hR
theorem edAdd_edSub_cancel {P Q : EdPoint}
    (hP : edOnCurve P = true) (hQ : edOnCurve Q = true) :
    edSub (edAdd P Q) Q = P :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edAdd_edSub_cancel P Q hP hQ
theorem edSub_edAdd_cancel {P Q : EdPoint}
    (hP : edOnCurve P = true) (hQ : edOnCurve Q = true) :
    edAdd (edSub P Q) Q = P :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edSub_edAdd_cancel P Q hP hQ
theorem edSub_eq_iff_eq_edAdd {S R K : EdPoint}
    (hS : edOnCurve S = true) (hR : edOnCurve R = true) (hK : edOnCurve K = true) :
    edSub S K = R ↔ S = edAdd R K :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edSub_eq_iff_eq_edAdd S R K hS hR hK
/-! ## 4. Extended Coordinates (`EdExtPoint`) Equivalence & Completeness -/

@[simp] theorem Fp.ofNat_edD2 : Fp.ofNat edD2 = 2 * Fp.ofNat edD :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.Fp.ofNat_edD2
/-- Well-formedness invariant for extended twisted Edwards points $P = (X, Y, Z, T)$:
    $Z \not\equiv 0 \pmod p$, $T Z \equiv X Y \pmod p$, and the projected affine point
    $(X Z^{-1}, Y Z^{-1})$ lies on the curve. -/
abbrev EdExtValid := LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.EdExtValid
theorem edExtToAffine_x_lt (P : EdExtPoint) : (edExtToAffine P).x < p25519 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edExtToAffine_x_lt P
theorem edExtToAffine_y_lt (P : EdExtPoint) : (edExtToAffine P).y < p25519 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edExtToAffine_y_lt P
theorem edExtToAffine_fp_x (P : EdExtPoint) :
    Fp.ofNat (edExtToAffine P).x = Fp.ofNat P.X * (Fp.ofNat P.Z)⁻¹ :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edExtToAffine_fp_x P
theorem edExtToAffine_fp_y (P : EdExtPoint) :
    Fp.ofNat (edExtToAffine P).y = Fp.ofNat P.Y * (Fp.ofNat P.Z)⁻¹ :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edExtToAffine_fp_y P
@[simp] theorem edExtToAffine_edExtZero : edExtToAffine edExtZero = edZero :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edExtToAffine_edExtZero
theorem edExtValid_edExtZero : EdExtValid edExtZero :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edExtValid_edExtZero
@[simp] theorem edExtToAffine_edExtOfAffine {P : EdPoint} (hP : edOnCurve P = true) :
    edExtToAffine (edExtOfAffine P) = P :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edExtToAffine_edExtOfAffine P hP
theorem edExtValid_edExtOfAffine {P : EdPoint} (hP : edOnCurve P = true) :
    EdExtValid (edExtOfAffine P) :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edExtValid_edExtOfAffine P hP
theorem Fp.mul_ne_zero {a b : Fp} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.Fp.mul_ne_zero a b ha hb
theorem edExtAdd_toAffine {P Q : EdExtPoint}
    (hP : EdExtValid P) (hQ : EdExtValid Q) :
    edExtToAffine (edExtAdd P Q) = edAdd (edExtToAffine P) (edExtToAffine Q) :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edExtAdd_toAffine P Q hP hQ
theorem edExtValid_edExtAdd {P Q : EdExtPoint}
    (hP : EdExtValid P) (hQ : EdExtValid Q) :
    EdExtValid (edExtAdd P Q) :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edExtValid_edExtAdd P Q hP hQ
/-! ## 5. Scalar Multiplication Homomorphism & Basepoint Order ($\ell B = \mathcal{O}$) -/

export LibsignalBinary.UntrustedSpecs.Crypto.X25519 (edNatSmul)

private theorem edNatSmul_eq :
    edNatSmul = LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edNatSmul := by
  funext n P
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [edNatSmul, LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edNatSmul, ih]
@[simp] theorem edNatSmul_zero (P : EdPoint) : edNatSmul 0 P = edZero  := by
  simp only [edNatSmul_eq] at *
  exact @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edNatSmul_zero P
@[simp] theorem edNatSmul_succ (n : Nat) (P : EdPoint) :
    edNatSmul (n + 1) P = edAdd P (edNatSmul n P)  := by
  simp only [edNatSmul_eq] at *
  exact @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edNatSmul_succ n P
theorem edOnCurve_edNatSmul (n : Nat) {P : EdPoint} (hP : edOnCurve P = true) :
    edOnCurve (edNatSmul n P) = true  := by
  simp only [edNatSmul_eq] at *
  exact @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edOnCurve_edNatSmul n P hP
@[simp] theorem edNatSmul_edZero (n : Nat) : edNatSmul n edZero = edZero  := by
  simp only [edNatSmul_eq] at *
  exact @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edNatSmul_edZero n
@[simp] theorem edNatSmul_one {P : EdPoint} (hP : edOnCurve P = true) :
    edNatSmul 1 P = P  := by
  simp only [edNatSmul_eq] at *
  exact @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edNatSmul_one P hP
theorem edNatSmul_add (m n : Nat) {P : EdPoint} (hP : edOnCurve P = true) :
    edNatSmul (m + n) P = edAdd (edNatSmul m P) (edNatSmul n P)  := by
  simp only [edNatSmul_eq] at *
  exact @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edNatSmul_add m n P hP
theorem edNatSmul_two {P : EdPoint} (hP : edOnCurve P = true) :
    edNatSmul 2 P = edAdd P P  := by
  simp only [edNatSmul_eq] at *
  exact @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edNatSmul_two P hP
theorem edNatSmul_mul (m n : Nat) {P : EdPoint} (hP : edOnCurve P = true) :
    edNatSmul (m * n) P = edNatSmul m (edNatSmul n P)  := by
  simp only [edNatSmul_eq] at *
  exact @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edNatSmul_mul m n P hP
theorem edNatSmul_edAdd (n : Nat) {P Q : EdPoint}
    (hP : edOnCurve P = true) (hQ : edOnCurve Q = true) :
    edNatSmul n (edAdd P Q) = edAdd (edNatSmul n P) (edNatSmul n Q)  := by
  simp only [edNatSmul_eq] at *
  exact @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edNatSmul_edAdd n P Q hP hQ
theorem edExtSmulLoop_spec (fuel n : Nat) (P acc : EdExtPoint)
    (hn : n < 2 ^ fuel) (hP : EdExtValid P) (hacc : EdExtValid acc) :
    EdExtValid (edExtSmulLoop fuel n P acc) ∧
    edExtToAffine (edExtSmulLoop fuel n P acc) =
      edAdd (edExtToAffine acc) (edNatSmul n (edExtToAffine P))  := by
  simp only [edNatSmul_eq] at *
  exact @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edExtSmulLoop_spec fuel n P acc hn hP hacc
theorem edSmul_eq_edNatSmul {n : Nat} {P : EdPoint}
    (hn : n < 2 ^ 256) (hP : edOnCurve P = true) :
    edSmul n P = edNatSmul n P  := by
  simp only [edNatSmul_eq] at *
  exact @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edSmul_eq_edNatSmul n P hn hP
theorem edOnCurve_edSmul {n : Nat} {P : EdPoint}
    (hn : n < 2 ^ 256) (hP : edOnCurve P = true) :
    edOnCurve (edSmul n P) = true :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edOnCurve_edSmul n P hn hP
theorem edSmul_edOrderL_edBasepoint : edSmul edOrderL edBasepoint = edZero :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edSmul_edOrderL_edBasepoint
theorem edOrderL_lt_two_pow_256 : edOrderL < 2 ^ 256 :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edOrderL_lt_two_pow_256
theorem edNatSmul_edOrderL_edBasepoint : edNatSmul edOrderL edBasepoint = edZero  := by
  simp only [edNatSmul_eq] at *
  exact LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edNatSmul_edOrderL_edBasepoint
theorem edNatSmul_mul_edOrderL_edBasepoint (q : Nat) :
    edNatSmul (edOrderL * q) edBasepoint = edZero  := by
  simp only [edNatSmul_eq] at *
  exact @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edNatSmul_mul_edOrderL_edBasepoint q
theorem edNatSmul_mod_edOrderL_edBasepoint (n : Nat) :
    edNatSmul (n % edOrderL) edBasepoint = edNatSmul n edBasepoint  := by
  simp only [edNatSmul_eq] at *
  exact @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edNatSmul_mod_edOrderL_edBasepoint n

end LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Edwards
