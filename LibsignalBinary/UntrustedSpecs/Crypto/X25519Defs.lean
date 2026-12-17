/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.Curve25519
public import LibsignalBinary.Specifications.CryptoGames.DH.X25519
public import LibsignalBinary.UntrustedSpecs.Crypto.EdwardsPointDefs

/-!
# X25519 / Curve25519 Montgomery & Twist Proof-Side Definitions

**Checked by Lean.** Untrusted public definitions shared between `LibsignalBinary/Proofs/` and
`Symbolic/` / `Computational/` for RFC 7748 X25519, canonicality and low-order predicates,
Montgomery–Edwards birational maps, and the quadratic twist curve $E_{\text{twist}}(\mathbb{F}_p)$.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.UntrustedSpecs.Crypto.X25519

open VerifiedLibraries.Common (
  p25519 edOrderL fpAdd fpSub fpNeg fpMul fpSq fpInv
  EdPoint edZero edAdd edNeg edSmul
  leBytesToNat recoverXEven clampScalar)

export CryptoGames.RFC7748 (a24 decodeU255 MontProjPoint montDiffAddAndDouble montLadderLoop)
export CryptoGames.RFC7748 (x25519Ladder x25519 x25519Basepoint x25519Pubkey x25519Ref)
export CryptoGames.RFC7748 (x25519PubFromSecretRef)

export LibsignalBinary.UntrustedSpecs.Crypto.EdwardsPoint (Fp Fp.val Fp.isLt Fp.mk Fp.ext Fp.ofNat)

/-! ## Primality & Quadratic Character Predicates -/

/-- Primality predicate on `Nat`: `1 < p` and the only divisors of `p` are `1` and `p`. -/
@[expose] def IsPrime (p : Nat) : Prop :=
  1 < p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Quadratic residue predicate on `Fp` ($\mathbb{F}_{p_{25519}}$). -/
@[expose] def FpIsSquare (a : Fp) : Prop :=
  ∃ r : Fp, r * r = a

/-! ## X25519 Clamping, Lift, Canonicality, & Low-Order Predicates -/

/-- Clamped X25519 scalar integer $k \in [2^{254}, 2^{255} - 8] \cap 8\mathbb{Z}$ from 32 LE bytes. -/
abbrev clampScalar25519 (bs : List (BitVec 8)) : Nat :=
  clampScalar bs

/-- Lift a 32-byte Montgomery $u$-coordinate and sign bit `sign ∈ {0, 1}` to an affine twisted
    Edwards point (`MontgomeryPoint::to_edwards`). -/
@[expose] def montToEdwards (bs : List (BitVec 8)) (sign : Nat) : Option EdPoint :=
  let u := decodeU255 bs % p25519
  if u == p25519 - 1 then none
  else
    let y := fpMul (fpSub u 1) (fpInv (fpAdd u 1))
    match recoverXEven y with
    | none => none
    | some xEven =>
      let x := if sign % 2 == 1 then fpNeg xEven else xEven
      some ⟨x, y⟩

/-- Exact `libsignal-core` `PublicKey::is_canonical` predicate (`curve.rs:165-190`). -/
@[expose] def isCanonicalX25519 (bs : List (BitVec 8)) : Bool :=
  bs.length == 32 &&
  leBytesToNat bs < p25519 &&
  match montToEdwards bs 0 with
  | none => false
  | some P => edSmul edOrderL P == edZero

/-- The 5 canonical elements $u \in \mathbb{F}_p$ for which `X25519(s, u)` produces the all-zero
    output for every clamped scalar $k \in 8\mathbb{Z}$ (RFC 7748 §6.1). -/
@[expose] def lowOrderUs : List Nat :=
  [ 0,
    1,
    325606250916557431795983626356110631294008115727848805560023387167927233504,
    39382357235489614581723060781553021112529911719440698176882885853963445705823,
    p25519 - 1 ]

/-- Low-order X25519 public key predicate on 32-byte little-endian encodings. -/
@[expose] def isLowOrderX25519 (bs : List (BitVec 8)) : Bool :=
  bs.length == 32 && lowOrderUs.contains (decodeU255 bs % p25519)

/-! ## Montgomery Curve, Twisted Edwards Peano Smul, & Quadratic Twist $E_{\text{twist}}$ -/

/-- Montgomery Curve25519 right-hand side $u^3 + 486662 u^2 + u \bmod p$. -/
@[expose] def montRHS (u : Nat) : Nat :=
  fpAdd (fpAdd (fpMul (fpSq u) u) (fpMul 486662 (fpSq u))) u

/-- Birational map $u = (1 + y) \cdot (1 - y)^{-1} \bmod p$ from twisted Edwards to Montgomery
    (maps `edZero = (0, 1)` to `0` since `fpInv 0 = 0`). -/
@[expose] def edToMontU (P : EdPoint) : Nat :=
  fpMul (fpAdd 1 P.y) (fpInv (fpSub 1 P.y))

/-- Prime subgroup order $\ell'$ of the Curve25519 quadratic twist $E'(\mathbb{F}_p)$,
    satisfying $|E'(\mathbb{F}_p)| = 4 \ell'$ and $8 \ell + 4 \ell' = 2(p_{25519} + 1)$. -/
@[expose] def twistOrderL : Nat :=
  14474011154664524427946373126085988481603263447650325797860494125407373907997

/-- Inverse twisted Edwards curve constant $d^{-1} = -121666 / 121665 \bmod p_{25519}$ defining the
    dual complete twisted Edwards model $-x^2 + y^2 = 1 + d^{-1} x^2 y^2$ of $E'(\mathbb{F}_p)$. -/
@[expose] def edDInv : Nat :=
  29203323570479832313932222820853031755424015489030106335172286495629888845891

/-- On-curve predicate for the complete quadratic-twist Edwards curve
    $E_{\text{twist}}(\mathbb{F}_p) : -x^2 + y^2 \equiv 1 + d^{-1} x^2 y^2 \pmod{p_{25519}}$. -/
@[expose] def twOnCurve (P : EdPoint) : Bool :=
  P.x < p25519 && P.y < p25519 &&
  fpAdd (fpNeg (fpSq P.x)) (fpSq P.y) ==
    fpAdd 1 (fpMul edDInv (fpMul (fpSq P.x) (fpSq P.y)))

/-- Complete affine addition on $E_{\text{twist}}(\mathbb{F}_p)$. -/
@[expose] def twAdd (P Q : EdPoint) : EdPoint :=
  let x1y2 := fpMul P.x Q.y
  let y1x2 := fpMul P.y Q.x
  let y1y2 := fpMul P.y Q.y
  let x1x2 := fpMul P.x Q.x
  let dxxyy := fpMul edDInv (fpMul x1x2 y1y2)
  let x3 := fpMul (fpAdd x1y2 y1x2) (fpInv (fpAdd 1 dxxyy))
  let y3 := fpMul (fpAdd y1y2 x1x2) (fpInv (fpSub 1 dxxyy))
  ⟨x3, y3⟩

abbrev twZero : EdPoint := edZero
abbrev twNeg (P : EdPoint) : EdPoint := edNeg P

/-- Unary Peano scalar multiplication on $E_{\text{twist}}(\mathbb{F}_p)$. -/
@[expose] def twNatSmul : Nat → EdPoint → EdPoint
  | 0, _ => twZero
  | n + 1, P => twAdd P (twNatSmul n P)

/-- Birational Kummer map $u = (y + 1) \cdot (y - 1)^{-1} \bmod p_{25519}$ from $E_{\text{twist}}(\mathbb{F}_p)$
    (maps both $(0, 1)$ and $(0, p - 1)$ to $0$). -/
@[expose] def twToMontU (P : EdPoint) : Nat :=
  fpMul (fpAdd P.y 1) (fpInv (fpSub P.y 1))

/-- Explicit cyclic generator of $E(\mathbb{F}_p)$ of order $8 \cdot \ell$. -/
@[expose] def genE : EdPoint :=
  ⟨52589339963068866056883795981360143007660399534554015914666871330345211179532,
   24812590550853470447908068216147408825700710999780120865598053715981384922836⟩

end LibsignalBinary.UntrustedSpecs.Crypto.X25519
