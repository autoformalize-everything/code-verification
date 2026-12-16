/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.Curve25519

/-!
# Ed25519 / EdwardsPoint Proof-Side Definitions

**Checked by Lean.** Untrusted public definitions shared between `LibsignalBinary/Proofs/` and
`Symbolic/` / `Computational/` for twisted Edwards Curve25519 (`Fp` with its arithmetic data
instances, `decodeU255`, `montToEdwards`, `isCanonicalX25519`, `lowOrderUs`, `edNatSmul`,
`montRHS`, `edToMontU`, `montLiftEd`, and `ekAPubNat`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.UntrustedSpecs.Crypto.EdwardsPoint

open VerifiedLibraries.Common (
  p25519 edOrderL fpAdd fpSub fpMul fpNeg fpSq fpInv fpPow modPow modPowLoop
  leBytesToNat EdPoint edZero edAdd edSmul recoverXEven)

/-! ## Field Bounds -/

theorem p25519_pos : 0 < p25519 := by unfold p25519; decide
theorem fpAdd_lt (a b : Nat) : fpAdd a b < p25519 := Nat.mod_lt _ p25519_pos
theorem fpSub_lt (a b : Nat) : fpSub a b < p25519 := Nat.mod_lt _ p25519_pos
theorem fpNeg_lt (a : Nat) : fpNeg a < p25519 := Nat.mod_lt _ p25519_pos
theorem fpMul_lt (a b : Nat) : fpMul a b < p25519 := Nat.mod_lt _ p25519_pos

theorem fpPow_lt (a e : Nat) : fpPow a e < p25519 := by
  unfold fpPow modPow
  let rec loop_lt (fuel b exp acc : Nat) : modPowLoop fuel b exp p25519 acc < p25519 := by
    cases fuel with
    | zero => unfold modPowLoop; exact Nat.mod_lt _ p25519_pos
    | succ f =>
      unfold modPowLoop
      split
      · exact Nat.mod_lt _ p25519_pos
      · exact loop_lt f _ _ _
  exact loop_lt 256 _ _ _

theorem fpInv_lt (a : Nat) : fpInv a < p25519 := fpPow_lt a (p25519 - 2)

/-! ## Prime Field Type `Fp` ($\mathbb{F}_{p_{25519}}$) -/

structure Fp where
  val : Nat
  isLt : val < p25519

@[ext] theorem Fp.ext {a b : Fp} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

instance : DecidableEq Fp := fun a b =>
  if h : a.val = b.val then isTrue (Fp.ext h) else isFalse (fun hab => h (congrArg Fp.val hab))

@[expose] def Fp.ofNat (n : Nat) : Fp := ⟨n % p25519, Nat.mod_lt n p25519_pos⟩

instance : Add Fp where
  add a b := ⟨fpAdd a.val b.val, fpAdd_lt a.val b.val⟩

instance : Sub Fp where
  sub a b := ⟨fpSub a.val b.val, fpSub_lt a.val b.val⟩

instance : Neg Fp where
  neg a := ⟨fpNeg a.val, fpNeg_lt a.val⟩

instance : Mul Fp where
  mul a b := ⟨fpMul a.val b.val, fpMul_lt a.val b.val⟩

instance : Inv Fp where
  inv a := ⟨fpInv a.val, fpInv_lt a.val⟩

instance : Div Fp where
  div a b := a * b⁻¹

instance (n : Nat) : OfNat Fp n where
  ofNat := Fp.ofNat n

instance : NatCast Fp where
  natCast := Fp.ofNat

instance : IntCast Fp where
  intCast i := if i ≥ 0 then Fp.ofNat i.toNat else -Fp.ofNat (-i).toNat

instance : SMul Nat Fp where
  smul n a := Fp.ofNat n * a

instance : SMul Int Fp where
  smul i a := (Int.cast i : Fp) * a

@[expose] def Fp.npow (a : Fp) : Nat → Fp
  | 0 => 1
  | n + 1 => Fp.npow a n * a

instance : HPow Fp Nat Fp where
  hPow := Fp.npow

@[expose] def Fp.zpow (a : Fp) : Int → Fp
  | .ofNat n => a ^ n
  | .negSucc n => (a ^ (n + 1))⁻¹

instance : HPow Fp Int Fp where
  hPow := Fp.zpow

/-! ## Curve25519 / Montgomery Lift Definitions -/

/-- Montgomery curve constant $a_{24} = (486662 - 2) / 4 = 121665$ (RFC 7748 §5). -/
abbrev a24 : Nat := 121665

/-- Decode a 32-byte little-endian Montgomery $u$-coordinate by masking bit 255
    (RFC 7748 §5 `decodeUCoordinate(u, 255)`). -/
@[expose] def decodeU255 (bs : List (BitVec 8)) : Nat :=
  leBytesToNat (bs.take 32) % (2 ^ 255)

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

/-- The 5 canonical low-order Montgomery $u$-coordinates in $\mathbb{F}_p$ (RFC 7748 §6.1). -/
@[expose] def lowOrderUs : List Nat :=
  [ 0,
    1,
    325606250916557431795983626356110631294008115727848805560023387167927233504,
    39382357235489614581723060781553021112529911719440698176882885853963445705823,
    p25519 - 1 ]

/-- Peano scalar multiplication $[n]P$ on affine twisted Edwards points for arbitrary $n \in \mathbb{N}$. -/
@[expose] def edNatSmul : Nat → EdPoint → EdPoint
  | 0, _ => edZero
  | n + 1, P => edAdd P (edNatSmul n P)

/-- Montgomery Curve25519 right-hand side $u^3 + 486662 u^2 + u \bmod p$. -/
@[expose] def montRHS (u : Nat) : Nat :=
  fpAdd (fpAdd (fpMul (fpSq u) u) (fpMul 486662 (fpSq u))) u

/-- Birational map $u = (1 + y) \cdot (1 - y)^{-1} \bmod p$ from twisted Edwards to Montgomery
    (maps `edZero = (0, 1)` to `0` since `fpInv 0 = 0`). -/
@[expose] def edToMontU (P : EdPoint) : Nat :=
  fpMul (fpAdd 1 P.y) (fpInv (fpSub 1 P.y))

/-- Alice's ephemeral public key `compEkAPub` u-coordinate. -/
@[expose] def ekAPubNat : Nat :=
  0x4dc349100e5b5e487b92852d337badcba1b1139305b83213f7868f2c4f90bbab

end LibsignalBinary.UntrustedSpecs.Crypto.EdwardsPoint

namespace LibsignalBinary.UntrustedSpecs.Crypto.X25519

open VerifiedLibraries.Common (EdPoint edZero edAdd)

/-- Peano scalar multiplication $[n]P$ on affine twisted Edwards points for the `X25519` surface.
Kept here alongside `EdwardsPointDefs` so `CryptoX25519.Shared51.Math.Edwards` and `PointCodec`
stay free of `CryptoGames` / `VCVio` imports. -/
@[expose] def edNatSmul : Nat → EdPoint → EdPoint
  | 0, _ => edZero
  | n + 1, P => edAdd P (edNatSmul n P)

end LibsignalBinary.UntrustedSpecs.Crypto.X25519
