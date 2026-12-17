/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.X25519Ref -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.PointCodec -- proof-setup: allow-public-import
public import LibsignalBinary.UntrustedSpecs.Crypto.X25519Defs
import LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational

/-!
# Montgomery–Edwards Birational Equivalence & 8-Torsion (`LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Birational`)

Pure `0-sorry` mathematical proofs connecting Montgomery Curve25519 (`Spec.X25519`) and twisted
Edwards Ed25519 (`Spec.Curve25519`, `Spec.XEdDSA`):
1. Montgomery right-hand side `montRHS`, birational map `edToMontU`, explicit square root
   `montSqrtMinusAPlus2` of $-486664 \bmod p$, rootlessness of $u^2 + 486662 u + 1 \equiv 0 \pmod p$,
   and rational birational identities over `Fp`.
2. Complete characterization of `montToEdwards`, `decodeEdDalek` bridge, and XEdDSA round-trip.
3. Full 2-, 4-, and 8-torsion characterization on $E(\mathbb{F}_p)$ (`lowOrderUs` on-curve half).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Birational

open VerifiedLibraries.Common (
  p25519 edOrderL modPowLoop modPow fpAdd fpSub fpNeg fpMul fpSq fpPow fpInv sqrtM1 edD EdPoint
  EdExtPoint edZero edExtToAffine edBasepoint edOnCurve edAdd edNeg edSmul leBytesToNat
  natToLeBytes encodeEd recoverXEven decodeEdDalek clampScalarBytes clampScalar)
open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.X25519Ref (
  decodeU255 montToEdwards lowOrderUs)
open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Field (
  p25519_pos fpAdd_lt fpSub_lt fpNeg_lt fpMul_lt fpSq_lt fpSq_eq_pow2_mod fpAdd_mod_right
  fpSub_mod_right fpSq_mod fpNeg_zero fpMul_one fpNeg_fpMul_fpNeg fpSq_one fpSq_fpNeg fpSq_fpMul
  fpPow_lt IsPrime pocklington1 pocklington2 smallPrime_of_check fpMul_eq_zero_iff
  pow_p25519_sub_one_mod fpSq_eq_fpSq_iff euler_nonsquare fpSq_sqrtM1_eq_fpNeg_one
  fpAdd_one_edD_fpSq_ne_zero fpNeg_mod_two_of_ne_zero recoverXEven_of_curve_eq)
open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Edwards (
  Fp edOnCurve_x_lt edOnCurve_y_lt edOnCurve_fp_eq edOnCurve_edZero edOnCurve_edBasepoint
  edOnCurve_edNeg edAdd_y_lt edAdd_fp_x edAdd_fp_y edAdd_fp_denom_add_ne_zero
  edAdd_fp_denom_sub_ne_zero edOnCurve_edAdd edAdd_edZero edNeg_edAdd edNatSmul
  edOnCurve_edNatSmul edNatSmul_one edNatSmul_add edNatSmul_two edNatSmul_mul
  edSmul_eq_edNatSmul edOrderL_lt_two_pow_256 edNatSmul_edOrderL_edBasepoint
  edNatSmul_mul_edOrderL_edBasepoint edNatSmul_mod_edOrderL_edBasepoint)
open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.PointCodec (
  leBytesToNat_nil leBytesToNat_cons leBytesToNat_lt leBytesToNat_natToLeBytes_of_lt
  clampScalar_lt_two_pow_256 recoverXEven_some_props edOnCurve_of_curve_eq
  decodeDalekWith decodeEdDalek_eq_with decodeDalekWith_natToLeBytes
  decodeEdDalek_encodeEd edOrderL_pos)

attribute [local irreducible] fpInv fpPow recoverXEven

private theorem decodeU255_eq :
    LibsignalBinary.Proofs.HookDischarge.CryptoX25519.X25519Ref.decodeU255 =
      LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.CurveSpecs.decodeU255 := rfl

private theorem montToEdwards_eq :
    LibsignalBinary.Proofs.HookDischarge.CryptoX25519.X25519Ref.montToEdwards =
      LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.CurveSpecs.montToEdwards := by
  funext bs sign
  unfold LibsignalBinary.Proofs.HookDischarge.CryptoX25519.X25519Ref.montToEdwards
    LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.CurveSpecs.montToEdwards
  rw [decodeU255_eq]; rfl

private theorem edNatSmul_eq :
    edNatSmul = LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edNatSmul := by
  funext n P
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [edNatSmul, LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards.edNatSmul, ih]

private theorem lowOrderUs_eq :
    LibsignalBinary.Proofs.HookDischarge.CryptoX25519.X25519Ref.lowOrderUs =
      LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.CurveSpecs.lowOrderUs := rfl

/-! ## 1. Montgomery Curve Definitions & Certified $\mathbb{F}_p$ Ground Facts -/

export LibsignalBinary.UntrustedSpecs.Crypto.X25519 (montRHS edToMontU)

/-- Quadratic factor $u^2 + 486662 u + 1 \bmod p$ of `montRHS u = u (u^2 + 486662 u + 1)`. -/
@[expose] def montQuad (u : Nat) : Nat :=
  fpAdd (fpAdd (fpSq u) (fpMul 486662 u)) 1
/-- Canonical even square root $\zeta \in \mathbb{F}_p$ of $-486664 \bmod p$
    ($\zeta^2 \equiv -486664 \pmod{p_{25519}}$). -/
@[expose] def montSqrtMinusAPlus2 : Nat :=
  6853475219497561581579357271197624642482790079785650197046958215289687604742
/-- Square root $s_0 \in \mathbb{F}_p$ of $1 + d \bmod p$ used in the 8-torsion characterization. -/
@[expose] def edSqrtOneAddD : Nat :=
  29211135797516667952872944588131720012451054005016861071534465705161565118763
/-- Positive $y$-coordinate $y_0 \in \mathbb{F}_p$ of order-8 points on $E(\mathbb{F}_p)$. -/
@[expose] def edOrder8Y0 : Nat :=
  2707385501144840649318225287225658788936804267575313519463743609750303402022
/-- Smaller order-8 Montgomery $u$-coordinate on $E(\mathbb{F}_p)[8]$. -/
abbrev montLowOrderU2 : Nat :=
  325606250916557431795983626356110631294008115727848805560023387167927233504

/-- Larger order-8 Montgomery $u$-coordinate on $E(\mathbb{F}_p)[8]$. -/
abbrev montLowOrderU3 : Nat :=
  39382357235489614581723060781553021112529911719440698176882885853963445705823

theorem montSqrtMinusAPlus2_lt : montSqrtMinusAPlus2 < p25519 :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.montSqrtMinusAPlus2_lt
theorem montSqrtMinusAPlus2_ne_zero : montSqrtMinusAPlus2 ≠ 0 :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.montSqrtMinusAPlus2_ne_zero
theorem fpSq_montSqrtMinusAPlus2 : fpSq montSqrtMinusAPlus2 = fpNeg 486664 :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.fpSq_montSqrtMinusAPlus2
theorem fpSq_edSqrtOneAddD : fpSq edSqrtOneAddD = fpAdd 1 edD :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.fpSq_edSqrtOneAddD
theorem edOrder8Y0_lt : edOrder8Y0 < p25519 :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.edOrder8Y0_lt
theorem edOrder8Y0_sq_eq : fpAdd (fpMul edD (fpSq edOrder8Y0)) 1 = edSqrtOneAddD :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.edOrder8Y0_sq_eq
section
set_option maxRecDepth 20000
theorem edToMontU_edBasepoint : edToMontU edBasepoint = 9 :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.edToMontU_edBasepoint
@[simp] theorem edToMontU_edZero : edToMontU edZero = 0 :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.edToMontU_edZero
theorem recoverXEven_p25519_sub_one : recoverXEven (p25519 - 1) = some 0 :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.recoverXEven_p25519_sub_one
theorem edTorsion8BadY2_euler :
    fpPow (fpMul (fpSub (fpNeg edSqrtOneAddD) 1) (fpInv edD)) ((p25519 - 1) / 2) = p25519 - 1 :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.edTorsion8BadY2_euler
theorem edOrder8Y0_edToMontU_pos : fpMul (fpAdd 1 edOrder8Y0) (fpInv (fpSub 1 edOrder8Y0)) = montLowOrderU3 :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.edOrder8Y0_edToMontU_pos
theorem edOrder8Y0_edToMontU_neg :
    fpMul (fpAdd 1 (fpNeg edOrder8Y0)) (fpInv (fpSub 1 (fpNeg edOrder8Y0))) = montLowOrderU2 :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.edOrder8Y0_edToMontU_neg
theorem edToMontU_order2 : edToMontU { x := 0, y := p25519 - 1 } = 0 :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.edToMontU_order2
end


/-! ## 2. Quadratic Non-Vanishing & Rational Birational Identities over `Fp` -/

theorem montRHS_lt (u : Nat) : montRHS u < p25519 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.montRHS_lt u
theorem montQuad_lt (u : Nat) : montQuad u < p25519 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.montQuad_lt u
theorem edToMontU_lt (P : EdPoint) : edToMontU P < p25519 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.edToMontU_lt P
@[simp] theorem montRHS_mod (u : Nat) : montRHS (u % p25519) = montRHS u :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.montRHS_mod u
@[simp] theorem montQuad_mod (u : Nat) : montQuad (u % p25519) = montQuad u :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.montQuad_mod u
@[simp] theorem Fp.ofNat_montRHS (u : Nat) :
    Fp.ofNat (montRHS u) = Fp.ofNat u * Fp.ofNat u * Fp.ofNat u + 486662 * (Fp.ofNat u * Fp.ofNat u) + Fp.ofNat u :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.Fp.ofNat_montRHS u
@[simp] theorem Fp.ofNat_montQuad (u : Nat) :
    Fp.ofNat (montQuad u) = Fp.ofNat u * Fp.ofNat u + 486662 * Fp.ofNat u + 1 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.Fp.ofNat_montQuad u
theorem Fp.montSqrtMinusAPlus2_sq : Fp.ofNat montSqrtMinusAPlus2 * Fp.ofNat montSqrtMinusAPlus2 = -486664 :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.Fp.montSqrtMinusAPlus2_sq
theorem Fp.montSqrtMinusAPlus2_ne_zero : Fp.ofNat montSqrtMinusAPlus2 ≠ 0 :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.Fp.montSqrtMinusAPlus2_ne_zero
/-- Over $\mathbb{F}_{p_{25519}}$, $u^2 + 486662 u + 1$ has no roots: completing the square gives
    $(u + 243331)^2 = 59209975560$, a quadratic non-residue by Euler's criterion. -/
theorem Fp.montQuad_ne_zero (u : Fp) : u * u + 486662 * u + 1 ≠ 0 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.Fp.montQuad_ne_zero u
theorem montQuad_ne_zero (u : Nat) : montQuad u ≠ 0 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.montQuad_ne_zero u
/-- The quadratic $u^2 + 486662 u + 1 \equiv 0 \pmod{p_{25519}}$ has no roots in $\mathbb{F}_p$. -/
theorem montQuad_nat_mod_ne_zero (u : Nat) : (u ^ 2 + 486662 * u + 1) % p25519 ≠ 0 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.montQuad_nat_mod_ne_zero u
theorem montRHS_eq_mul_montQuad (u : Nat) : montRHS u = fpMul u (montQuad u) :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.montRHS_eq_mul_montQuad u
/-- Because $u^2 + 486662 u + 1 \not\equiv 0 \pmod p$, `montRHS u = 0` iff `u % p25519 = 0`. -/
theorem montRHS_eq_zero_iff (u : Nat) : montRHS u = 0 ↔ u % p25519 = 0 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.montRHS_eq_zero_iff u
/-- Constructive Euler's Criterion in $\mathbb{F}_{p_{25519}}$: for $a \not\equiv 0 \pmod p$,
    $a$ is a non-square iff $a^{(p - 1)/2} \equiv p - 1 \pmod p$. -/
theorem euler_nonsquare_iff {a : Nat} (ha : a % p25519 ≠ 0) :
    (¬ ∃ r : Nat, fpSq r = a % p25519) ↔ fpPow a ((p25519 - 1) / 2) = p25519 - 1 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.euler_nonsquare_iff a ha
theorem edToMontU_edNeg (P : EdPoint) : edToMontU (edNeg P) = edToMontU P :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.edToMontU_edNeg P
theorem edToMontU_edExtToAffine {Q : EdExtPoint} (hZ : Q.Z % p25519 ≠ 0) :
    edToMontU (edExtToAffine Q) = fpMul (fpAdd Q.Z Q.Y) (fpInv (fpSub Q.Z Q.Y)) :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.edToMontU_edExtToAffine Q hZ
theorem edToMontU_ne_p25519_sub_one (P : EdPoint) : edToMontU P ≠ p25519 - 1 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.edToMontU_ne_p25519_sub_one P
theorem edOnCurve_eq_edZero_iff_y_eq_one {P : EdPoint} (hP : edOnCurve P = true) : P = edZero ↔ P.y = 1 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.edOnCurve_eq_edZero_iff_y_eq_one P hP
theorem fpAdd_one_ne_zero_of_ne_sub_one {u : Nat} (hu_lt : u < p25519) (hu_ne : u ≠ p25519 - 1) :
    fpAdd u 1 ≠ 0 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.fpAdd_one_ne_zero_of_ne_sub_one u hu_lt hu_ne
/-- For $u < p$ with $u \ne p - 1$, $y = (u - 1)/(u + 1) \bmod p$ satisfies $y \ne 1$. -/
theorem birational_y_ne_one {u : Nat} (hu_lt : u < p25519) (hu_ne : u ≠ p25519 - 1) :
    fpMul (fpSub u 1) (fpInv (fpAdd u 1)) ≠ 1 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.birational_y_ne_one u hu_lt hu_ne
/-- For $u < p$ with $u \ne p - 1$ and $y = (u - 1)/(u + 1) \bmod p$, $(1 + y)/(1 - y) \bmod p = u$. -/
theorem birational_u_of_y {u : Nat} (hu_lt : u < p25519) (hu_ne : u ≠ p25519 - 1) :
    let y := fpMul (fpSub u 1) (fpInv (fpAdd u 1))
    fpMul (fpAdd 1 y) (fpInv (fpSub 1 y)) = u :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.birational_u_of_y u hu_lt hu_ne
/-- Inverse Möbius map: for $y < p$ with $y \ne 1$ and $u = (1 + y)/(1 - y) \bmod p$, $(u - 1)/(u + 1) \bmod p = y$. -/
theorem birational_y_of_u {y : Nat} (hy_lt : y < p25519) (hy_ne : y ≠ 1) :
    let u := fpMul (fpAdd 1 y) (fpInv (fpSub 1 y))
    fpMul (fpSub u 1) (fpInv (fpAdd u 1)) = y :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.birational_y_of_u y hy_lt hy_ne
/-- For $u < p$ with $u \ne p - 1$ and $y = (u - 1)/(u + 1) \bmod p$,
    $1 + d y^2 \equiv \frac{4(u^2 + 486662 u + 1)}{486664 (u + 1)^2} \pmod p$. -/
theorem birational_one_add_edD_sq {u : Nat} (hu_lt : u < p25519) (hu_ne : u ≠ p25519 - 1) :
    let y := fpMul (fpSub u 1) (fpInv (fpAdd u 1))
    fpAdd 1 (fpMul edD (fpSq y)) = fpMul (fpMul 4 (montQuad u)) (fpInv (fpMul 486664 (fpSq (fpAdd u 1)))) :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.birational_one_add_edD_sq u hu_lt hu_ne
/-- Fundamental rational birational identity over $\mathbb{F}_p$:
    $(y^2 - 1) \cdot (1 + d y^2)^{-1} \equiv (-486664) \cdot u^2 \cdot (u^3 + 486662 u^2 + u)^{-1} \pmod p$. -/
theorem birational_ed_lhs_eq_mont_rhs {u : Nat} (hu_lt : u < p25519) (hu_ne : u ≠ p25519 - 1) :
    let y := fpMul (fpSub u 1) (fpInv (fpAdd u 1))
    fpMul (fpSub (fpSq y) 1) (fpInv (fpAdd 1 (fpMul edD (fpSq y)))) =
      fpMul (fpNeg 486664) (fpMul (fpSq u) (fpInv (montRHS u))) :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.birational_ed_lhs_eq_mont_rhs u hu_lt hu_ne
/-- For $0 < u < p$ with $u \ne p - 1$ and $y = (u - 1)/(u + 1) \bmod p$, $(d y^2 + 1) x^2 = y^2 - 1$
    is solvable in $\mathbb{F}_p$ iff `montRHS u` is a square in $\mathbb{F}_p$. -/
theorem birational_curve_eq_iff_montRHS_sq {u : Nat} (hu_pos : 0 < u) (hu_lt : u < p25519) (hu_ne : u ≠ p25519 - 1) :
    let y := fpMul (fpSub u 1) (fpInv (fpAdd u 1))
    (∃ x : Nat, fpMul (fpAdd (fpMul edD (fpSq y)) 1) (fpSq x) = fpSub (fpSq y) 1) ↔
      (∃ v : Nat, fpSq v = montRHS u) :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.birational_curve_eq_iff_montRHS_sq u hu_pos hu_lt hu_ne
/-! ## 3. Complete Characterization of `montToEdwards`, XEdDSA Bridge, & `decodeEdDalek` -/

theorem recoverXEven_eq_none_iff (y : Nat) :
    recoverXEven y = none ↔ ¬ ∃ x : Nat, fpMul (fpAdd (fpMul edD (fpSq y)) 1) (fpSq x) = fpSub (fpSq y) 1 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.recoverXEven_eq_none_iff y

theorem montToEdwards_eq_some_iff (bs : List (BitVec 8)) (sign : Nat) (P : EdPoint) :
    montToEdwards bs sign = some P ↔
      let u := decodeU255 bs % p25519; let y := fpMul (fpSub u 1) (fpInv (fpAdd u 1))
      u ≠ p25519 - 1 ∧ ∃ xEven, recoverXEven y = some xEven ∧
        P = ⟨if sign % 2 == 1 then fpNeg xEven else xEven, y⟩  := by
  simp only [montToEdwards_eq, decodeU255_eq] at *
  exact @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.montToEdwards_eq_some_iff bs sign P
theorem montToEdwards_eq_none_iff_raw (bs : List (BitVec 8)) (sign : Nat) :
    montToEdwards bs sign = none ↔
      let u := decodeU255 bs % p25519
      u = p25519 - 1 ∨ (u ≠ p25519 - 1 ∧ recoverXEven (fpMul (fpSub u 1) (fpInv (fpAdd u 1))) = none)  := by
  simp only [montToEdwards_eq, decodeU255_eq] at *
  exact @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.montToEdwards_eq_none_iff_raw bs sign

theorem montToEdwards_some_onCurve {bs : List (BitVec 8)} {sign : Nat} {P : EdPoint}
    (h : montToEdwards bs sign = some P) : edOnCurve P = true  := by
  simp only [montToEdwards_eq] at *
  exact @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.montToEdwards_some_onCurve bs sign P h
theorem montToEdwards_some_y_ne_one {bs : List (BitVec 8)} {sign : Nat} {P : EdPoint}
    (h : montToEdwards bs sign = some P) : P.y ≠ 1  := by
  simp only [montToEdwards_eq] at *
  exact @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.montToEdwards_some_y_ne_one bs sign P h
theorem montToEdwards_some_ne_edZero {bs : List (BitVec 8)} {sign : Nat} {P : EdPoint}
    (h : montToEdwards bs sign = some P) : P ≠ edZero  := by
  simp only [montToEdwards_eq] at *
  exact @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.montToEdwards_some_ne_edZero bs sign P h
theorem montToEdwards_some_edToMontU {bs : List (BitVec 8)} {sign : Nat} {P : EdPoint}
    (h : montToEdwards bs sign = some P) : edToMontU P = decodeU255 bs % p25519  := by
  simp only [montToEdwards_eq, decodeU255_eq] at *
  exact @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.montToEdwards_some_edToMontU bs sign P h
theorem montToEdwards_some_x_eq_zero_iff {bs : List (BitVec 8)} {sign : Nat} {P : EdPoint}
    (h : montToEdwards bs sign = some P) : P.x = 0 ↔ decodeU255 bs % p25519 = 0  := by
  simp only [montToEdwards_eq, decodeU255_eq] at *
  exact @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.montToEdwards_some_x_eq_zero_iff bs sign P h
theorem montToEdwards_some_sign_of_x_ne_zero {bs : List (BitVec 8)} {sign : Nat} {P : EdPoint}
    (h : montToEdwards bs sign = some P) (hx : P.x ≠ 0) : P.x % 2 = sign % 2  := by
  simp only [montToEdwards_eq] at *
  exact @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.montToEdwards_some_sign_of_x_ne_zero bs sign P h hx
theorem montToEdwards_some_sign_of_u_ne_zero {bs : List (BitVec 8)} {sign : Nat} {P : EdPoint}
    (h : montToEdwards bs sign = some P) (hu : decodeU255 bs % p25519 ≠ 0) : P.x % 2 = sign % 2  := by
  simp only [montToEdwards_eq, decodeU255_eq] at *
  exact @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.montToEdwards_some_sign_of_u_ne_zero bs sign P h hu
theorem montToEdwards_some_sign {bs : List (BitVec 8)} {sign : Nat} {P : EdPoint}
    (h : montToEdwards bs sign = some P) (h0 : P.x = 0 → sign % 2 = 0) : P.x % 2 = sign % 2  := by
  simp only [montToEdwards_eq] at *
  exact @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.montToEdwards_some_sign bs sign P h h0
theorem montToEdwards_some_sign_zero {bs : List (BitVec 8)} {P : EdPoint}
    (h : montToEdwards bs 0 = some P) : P.x % 2 = 0  := by
  simp only [montToEdwards_eq] at *
  exact @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.montToEdwards_some_sign_zero bs P h
/-- Complete characterization of `montToEdwards bs sign = none`: either $u = p - 1$, or
    $0 < u < p - 1$ and `montRHS u` is a quadratic non-residue in $\mathbb{F}_p$. -/
theorem montToEdwards_none_iff (bs : List (BitVec 8)) (sign : Nat) :
    let u := decodeU255 bs % p25519
    montToEdwards bs sign = none ↔
      u = p25519 - 1 ∨ (u ≠ 0 ∧ u ≠ p25519 - 1 ∧ fpPow (montRHS u) ((p25519 - 1) / 2) = p25519 - 1)  := by
  simp only [montToEdwards_eq, decodeU255_eq] at *
  exact @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.montToEdwards_none_iff bs sign
theorem montToEdwards_none_iff_short (bs : List (BitVec 8)) (sign : Nat) :
    let u := decodeU255 bs % p25519
    montToEdwards bs sign = none ↔ u = p25519 - 1 ∨ fpPow (montRHS u) ((p25519 - 1) / 2) = p25519 - 1  := by
  simp only [montToEdwards_eq, decodeU255_eq] at *
  exact @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.montToEdwards_none_iff_short bs sign
/-! ## 4. Bridge to `decodeEdDalek` (`MontgomeryPoint::to_edwards`) -/

/-- Set bit 255 (bit 7 of byte 31) of a 32-byte little-endian buffer to bit 0 of `sign`. -/
@[expose] def setSignBit (bs : List (BitVec 8)) (sign : BitVec 8) : List (BitVec 8) :=
  bs.take 31 ++ [((bs.getD 31 0#8) &&& 0x7f#8) ||| ((sign &&& 1#8) <<< 7)]
/-- Clear bit 255 (bit 7 of byte 31) of a 32-byte little-endian buffer. -/
@[expose] def clearSignBit (bs : List (BitVec 8)) : List (BitVec 8) :=
  bs.take 31 ++ [(bs.getD 31 0#8) &&& 0x7f#8]

private theorem setSignBit_eq :
    setSignBit = LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.setSignBit := rfl

private theorem clearSignBit_eq :
    clearSignBit = LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.clearSignBit := rfl
theorem sign_toNat_and_one (sign : BitVec 8) : sign.toNat &&& 1 = sign.toNat % 2 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.sign_toNat_and_one sign
theorem setSignBit_eq_or_of_lt {bs : List (BitVec 8)} (sign : BitVec 8) (hb : (bs.getD 31 0#8).toNat < 128) :
    setSignBit bs sign = bs.take 31 ++ [(bs.getD 31 0#8) ||| (sign <<< 7)]  := by
  simp only [setSignBit_eq] at *
  exact @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.setSignBit_eq_or_of_lt bs sign hb
theorem setSignBit_natToLeBytes_eq {y : Nat} (hy : y < 2 ^ 255) (sign : BitVec 8) :
    setSignBit (natToLeBytes 32 y) sign = natToLeBytes 32 (y + (sign.toNat % 2) * 2 ^ 255)  := by
  simp only [setSignBit_eq] at *
  exact @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.setSignBit_natToLeBytes_eq y hy sign
/-- Exact operational equivalence between `montToEdwards` and `MontgomeryPoint::to_edwards`. -/
theorem montToEdwards_eq_decodeEdDalek (bs : List (BitVec 8)) (sign : BitVec 8) :
    let u := decodeU255 bs % p25519
    let y := fpMul (fpSub u 1) (fpInv (fpAdd u 1))
    montToEdwards bs (sign.toNat &&& 1) =
      if u == p25519 - 1 then none else decodeEdDalek (setSignBit (natToLeBytes 32 y) sign)  := by
  simp only [montToEdwards_eq, decodeU255_eq, setSignBit_eq] at *
  exact @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.montToEdwards_eq_decodeEdDalek bs sign
theorem montToEdwards_sign_mod_two (bs : List (BitVec 8)) (sign : Nat) :
    montToEdwards bs (sign % 2) = montToEdwards bs sign  := by
  simp only [montToEdwards_eq] at *
  exact @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.montToEdwards_sign_mod_two bs sign
theorem decodeU255_natToLeBytes_of_lt {u : Nat} (hu : u < 2 ^ 255) : decodeU255 (natToLeBytes 32 u) = u  := by
  simp only [decodeU255_eq] at *
  exact @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.decodeU255_natToLeBytes_of_lt u hu
theorem decodeU255_natToLeBytes_edToMontU (P : EdPoint) :
    decodeU255 (natToLeBytes 32 (edToMontU P)) % p25519 = edToMontU P  := by
  simp only [decodeU255_eq] at *
  exact @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.decodeU255_natToLeBytes_edToMontU P
theorem encodeEd_eq_of_onCurve {A : EdPoint} (hA : edOnCurve A = true) :
    encodeEd A = natToLeBytes 32 (A.y + (A.x % 2) * 2 ^ 255) :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.encodeEd_eq_of_onCurve A hA
theorem encodeEd_getD_31_shr7 {A : EdPoint} (hA : edOnCurve A = true) :
    ((encodeEd A).getD 31 0#8 >>> 7).toNat = A.x % 2 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.encodeEd_getD_31_shr7 A hA
theorem encodeEd_getD_31_and80_shr7 {A : EdPoint} (hA : edOnCurve A = true) :
    (((encodeEd A).getD 31 0#8 &&& 0x80#8) >>> 7).toNat = A.x % 2 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.encodeEd_getD_31_and80_shr7 A hA
theorem clearSignBit_natToLeBytes_add {y s : Nat} (hy : y < 2 ^ 255) (hs : s < 2) :
    clearSignBit (natToLeBytes 32 (y + s * 2 ^ 255)) = natToLeBytes 32 y  := by
  simp only [clearSignBit_eq] at *
  exact @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.clearSignBit_natToLeBytes_add y s hy hs
theorem clearSignBit_encodeEd {A : EdPoint} (hA : edOnCurve A = true) :
    clearSignBit (encodeEd A) = encodeEd (if A.x % 2 == 1 then edNeg A else A)  := by
  simp only [clearSignBit_eq] at *
  exact @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.clearSignBit_encodeEd A hA
/-- XEdDSA inverse round-trip: lifting `edToMontU A` with sign `A.x % 2` recovers `A`. -/
theorem montToEdwards_edToMontU {A : EdPoint} (hA : edOnCurve A = true) (hne : A ≠ edZero) :
    montToEdwards (natToLeBytes 32 (edToMontU A)) (A.x % 2) = some A  := by
  simp only [montToEdwards_eq] at *
  exact @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.montToEdwards_edToMontU A hA hne
theorem montToEdwards_edToMontU_encodeSign {A : EdPoint} (hA : edOnCurve A = true) (hne : A ≠ edZero) :
    montToEdwards (natToLeBytes 32 (edToMontU A)) (((encodeEd A).getD 31 0#8 &&& 0x80#8) >>> 7).toNat = some A  := by
  simp only [montToEdwards_eq] at *
  exact @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.montToEdwards_edToMontU_encodeSign A hA hne
theorem edBasepoint_ne_edZero : edBasepoint ≠ edZero :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.edBasepoint_ne_edZero
theorem edNatSmul_edBasepoint_eq_edZero_iff (n : Nat) : edNatSmul n edBasepoint = edZero ↔ edOrderL ∣ n := by
  rw [edNatSmul_eq]
  exact @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.edNatSmul_edBasepoint_eq_edZero_iff n
theorem edSmul_edBasepoint_eq_edZero_iff {n : Nat} (hn : n < 2 ^ 256) :
    edSmul n edBasepoint = edZero ↔ edOrderL ∣ n :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.edSmul_edBasepoint_eq_edZero_iff n hn
theorem clampScalar_props (bs : List (BitVec 8)) :
    0 < clampScalar bs ∧ clampScalar bs < 2 ^ 255 ∧ clampScalar bs % 8 = 0 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.clampScalar_props bs
theorem not_edOrderL_dvd_clampScalar (priv : List (BitVec 8)) : ¬ (edOrderL ∣ clampScalar priv) :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.not_edOrderL_dvd_clampScalar priv
theorem edSmul_clampScalar_edBasepoint_ne_edZero (priv : List (BitVec 8)) :
    edSmul (clampScalar priv) edBasepoint ≠ edZero :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.edSmul_clampScalar_edBasepoint_ne_edZero priv
theorem edSmul_clampScalar_mod_edOrderL_edBasepoint (priv : List (BitVec 8)) :
    edSmul (clampScalar priv % edOrderL) edBasepoint = edSmul (clampScalar priv) edBasepoint :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.edSmul_clampScalar_mod_edOrderL_edBasepoint priv
theorem edSmul_clampScalar_mod_edOrderL_ne_edZero (priv : List (BitVec 8)) :
    edSmul (clampScalar priv % edOrderL) edBasepoint ≠ edZero :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.edSmul_clampScalar_mod_edOrderL_ne_edZero priv
theorem edOnCurve_order2 : edOnCurve { x := 0, y := p25519 - 1 } = true :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.edOnCurve_order2
theorem edOnCurve_order4_pos : edOnCurve { x := sqrtM1, y := 0 } = true :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.edOnCurve_order4_pos
theorem edOnCurve_order4_neg : edOnCurve { x := fpNeg sqrtM1, y := 0 } = true :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.edOnCurve_order4_neg
theorem edSmul_two_eq_edAdd {P : EdPoint} (hP : edOnCurve P = true) : edSmul 2 P = edAdd P P :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.edSmul_two_eq_edAdd P hP
theorem edSmul_four_eq_edSmul_two_edAdd {P : EdPoint} (hP : edOnCurve P = true) :
    edSmul 4 P = edSmul 2 (edAdd P P) :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.edSmul_four_eq_edSmul_two_edAdd P hP
theorem edSmul_eight_eq_edSmul_four_edAdd {P : EdPoint} (hP : edOnCurve P = true) :
    edSmul 8 P = edSmul 4 (edAdd P P) :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.edSmul_eight_eq_edSmul_four_edAdd P hP
/-- Complete 2-torsion characterization on $E(\mathbb{F}_p)$. -/
theorem edSmul_two_eq_edZero_iff {P : EdPoint} (hP : edOnCurve P = true) :
    edSmul 2 P = edZero ↔ P = edZero ∨ P = { x := 0, y := p25519 - 1 } :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.edSmul_two_eq_edZero_iff P hP
theorem edOnCurve_y_eq_zero_x {Q : EdPoint} (hQ : edOnCurve Q = true) (hy0 : Q.y = 0) :
    Q.x = sqrtM1 ∨ Q.x = fpNeg sqrtM1 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.edOnCurve_y_eq_zero_x Q hQ hy0
theorem edAdd_self_eq_order2_iff {P : EdPoint} (hP : edOnCurve P = true) :
    edAdd P P = { x := 0, y := p25519 - 1 } ↔ P.y = 0 ∧ (P.x = sqrtM1 ∨ P.x = fpNeg sqrtM1) :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.edAdd_self_eq_order2_iff P hP
/-- Complete 4-torsion characterization on $E(\mathbb{F}_p)$. -/
theorem edSmul_four_eq_edZero_iff {P : EdPoint} (hP : edOnCurve P = true) :
    edSmul 4 P = edZero ↔ edSmul 2 P = edZero ∨ (P.y = 0 ∧ (P.x = sqrtM1 ∨ P.x = fpNeg sqrtM1)) :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.edSmul_four_eq_edZero_iff P hP
theorem edAdd_self_y_eq_zero_iff {P : EdPoint} (hP : edOnCurve P = true) :
    (edAdd P P).y = 0 ↔ P.y = edOrder8Y0 ∨ P.y = fpNeg edOrder8Y0 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.edAdd_self_y_eq_zero_iff P hP
/-- Complete 8-torsion characterization on $E(\mathbb{F}_p)$ in terms of the 4 Montgomery $u$-coordinates. -/
theorem edSmul_eight_eq_edZero_iff {P : EdPoint} (hP : edOnCurve P = true) :
    edSmul 8 P = edZero ↔
      edToMontU P ∈ [0, 1,
        325606250916557431795983626356110631294008115727848805560023387167927233504,
        39382357235489614581723060781553021112529911719440698176882885853963445705823] :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.edSmul_eight_eq_edZero_iff P hP
/-- On-curve half of `X25519ZeroIffLowOrderStmt`: for $P \in E(\mathbb{F}_p)$, $[8]P = \mathcal{O}$
    iff `edToMontU P ∈ lowOrderUs`. -/
theorem edSmul_eight_eq_edZero_iff_lowOrderUs {P : EdPoint} (hP : edOnCurve P = true) :
    edSmul 8 P = edZero ↔ edToMontU P ∈ lowOrderUs  := by
  simp only [lowOrderUs_eq] at *
  exact @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Birational.edSmul_eight_eq_edZero_iff_lowOrderUs P hP

end LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Birational
