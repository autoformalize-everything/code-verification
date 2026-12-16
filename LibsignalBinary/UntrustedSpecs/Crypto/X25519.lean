/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.UntrustedSpecs.Crypto.X25519Defs
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.X25519Ref
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.ConsumerBridges
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.MontgomeryLadder
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Field
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Edwards
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.PointCodec
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.OrderPrimality
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Birational
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Twist1
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Twist

/-!
# X25519 / Curve25519 Algebraic, Ladder, Twist, & Consumer-Bridge Interface

**Checked by Lean.** Untrusted public specification interface exposing the RFC 7748 X25519
reference laws, Montgomery ladder correctness, twisted Edwards / quadratic-twist group laws,
order primality, and symbolic/computational consumer bridges proved under
`LibsignalBinary.Proofs.HookDischarge.CryptoX25519.*`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.UntrustedSpecs.Crypto.X25519

open VerifiedLibraries.Common (
  p25519 edOrderL fpAdd fpSub fpNeg fpMul fpSq fpInv recoverXEven
  EdPoint edZero edBasepoint edOnCurve edAdd edNeg edSmul
  leBytesToNat natToLeBytes clampScalarBytes clampScalar)

/-! ## RFC 7748 Reference & Clamping Lemmas -/

theorem x25519_length (scalar uBytes : List (BitVec 8)) :
    (x25519 scalar uBytes).length = 32 :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.X25519Ref.x25519_length scalar uBytes

theorem x25519Pubkey_length (secret : List (BitVec 8)) :
    (x25519Pubkey secret).length = 32 :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.X25519Ref.x25519Pubkey_length secret

@[simp] theorem x25519Ref_toList (sec pub : List.Vector (BitVec 8) 32) :
    (x25519Ref sec pub).toList = x25519 sec.toList pub.toList :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.X25519Ref.x25519Ref_toList sec pub

@[simp] theorem x25519PubFromSecretRef_toList (sec : List.Vector (BitVec 8) 32) :
    (x25519PubFromSecretRef sec).toList = x25519Pubkey sec.toList :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.X25519Ref.x25519PubFromSecretRef_toList sec

theorem clampScalarBytes_ratchet_clampScalar (k : List.Vector (BitVec 8) 32) :
    clampScalarBytes (CryptoGames.Ratchet.clampScalar k).toList = clampScalarBytes k.toList :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.X25519Ref.clampScalarBytes_ratchet_clampScalar k

theorem clampScalar_ratchet_clampScalar (k : List.Vector (BitVec 8) 32) :
    clampScalar (CryptoGames.Ratchet.clampScalar k).toList = clampScalar k.toList :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.X25519Ref.clampScalar_ratchet_clampScalar k

/-! ## Consumer Bridges (`RealX25519Laws`) -/

theorem leBytesToNat_eq_nat_rec (bs : List (BitVec 8)) :
    leBytesToNat bs = List.rec 0 (fun x _ acc => x + 256 * acc) (bs.map BitVec.toNat) :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.ConsumerBridges.leBytesToNat_eq_nat_rec bs

theorem x25519_out_length (s p : List (BitVec 8)) : (x25519 s p).length = 32 :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.ConsumerBridges.x25519_out_length s p

theorem x25519Pubkey_out_length (s : List (BitVec 8)) : (x25519Pubkey s).length = 32 :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.ConsumerBridges.x25519Pubkey_out_length s

theorem x25519_dh_comm (a b : List (BitVec 8)) :
    x25519 a (x25519Pubkey b) = x25519 b (x25519Pubkey a) :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.ConsumerBridges.x25519_dh_comm a b

theorem x25519_congr_of_decodeU255_mod_eq (s : List (BitVec 8)) {p1 p2 : List (BitVec 8)}
    (hu : decodeU255 p1 % p25519 = decodeU255 p2 % p25519) :
    x25519 s p1 = x25519 s p2 :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.ConsumerBridges.x25519_congr_of_decodeU255_mod_eq s hu

theorem isLowOrderX25519_eq_nat_rec (bs : List (BitVec 8)) :
    isLowOrderX25519 bs =
      ((bs.map BitVec.toNat).length == 32 &&
        lowOrderUs.contains
          ((List.rec 0 (fun x _ acc => x + 256 * acc) (bs.map BitVec.toNat)) %
            (2 ^ 255) % p25519)) :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.ConsumerBridges.isLowOrderX25519_eq_nat_rec bs

theorem x25519_eq_zero_iff_isLowOrderX25519 (s : List (BitVec 8)) {pk : List (BitVec 8)}
    (hpk : pk.length = 32) :
    x25519 s pk = List.replicate 32 0#8 ↔ isLowOrderX25519 pk = true :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.ConsumerBridges.x25519_eq_zero_iff_isLowOrderX25519
    s hpk

theorem isLowOrderX25519_x25519Pubkey (s : List (BitVec 8)) :
    isLowOrderX25519 (x25519Pubkey s) = false :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.ConsumerBridges.isLowOrderX25519_x25519Pubkey s

theorem leBytesToNat_x25519Pubkey_lt_p25519 (s : List (BitVec 8)) :
    leBytesToNat (x25519Pubkey s) < p25519 :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.ConsumerBridges.leBytesToNat_x25519Pubkey_lt_p25519 s

/-! ## Montgomery Ladder Theorems -/

theorem x25519Ladder_mod (k u : Nat) :
    x25519Ladder k (u % p25519) = x25519Ladder k u :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.MontgomeryLadder.x25519Ladder_mod k u

theorem x25519Ladder_zero (k : Nat) :
    x25519Ladder k 0 = 0 :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.MontgomeryLadder.x25519Ladder_zero k

theorem x25519Ladder_edToMontU {k : Nat} {P : EdPoint}
    (hk : k < 2 ^ 255) (hP : edOnCurve P = true) :
    x25519Ladder k (edToMontU P) = edToMontU (edNatSmul k P) :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.MontgomeryLadder.x25519Ladder_edToMontU hk hP

theorem x25519Ladder_twToMontU {k : Nat} {P : EdPoint}
    (hk : k < 2 ^ 255) (hP : twOnCurve P = true) :
    x25519Ladder k (twToMontU P) = twToMontU (twNatSmul k P) :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.MontgomeryLadder.x25519Ladder_twToMontU hk hP

theorem x25519_uCoord_congr (s u u' : List (BitVec 8))
    (h : decodeU255 u % p25519 = decodeU255 u' % p25519) :
    x25519 s u = x25519 s u' :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.MontgomeryLadder.x25519_uCoord_congr s u u' h

theorem clampScalar_eight_mul (s : List (BitVec 8)) :
    ∃ m : Nat, clampScalar s = 8 * m ∧ 0 < m ∧ m < 2 ^ 252 :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.MontgomeryLadder.clampScalar_eight_mul s

theorem clampScalar_lt_two_pow_255 (s : List (BitVec 8)) :
    clampScalar s < 2 ^ 255 :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.MontgomeryLadder.clampScalar_lt_two_pow_255 s

theorem x25519Pubkey_eq_edNatSmul (s : List (BitVec 8)) :
    x25519Pubkey s = natToLeBytes 32 (edToMontU (edNatSmul (clampScalar s) edBasepoint)) :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.MontgomeryLadder.x25519Pubkey_eq_edNatSmul s

theorem x25519Ref_comm (a b : List.Vector (BitVec 8) 32) :
    x25519Ref a (x25519PubFromSecretRef b) = x25519Ref b (x25519PubFromSecretRef a) :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.MontgomeryLadder.x25519Ref_comm a b

theorem x25519_eq_zero_iff_lowOrder (s u : List (BitVec 8)) :
    x25519 s u = List.replicate 32 0#8 ↔ decodeU255 u % p25519 ∈ lowOrderUs :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.MontgomeryLadder.x25519_eq_zero_iff_lowOrder s u

theorem x25519Pubkey_not_lowOrder (s : List (BitVec 8)) :
    decodeU255 (x25519Pubkey s) % p25519 ∉ lowOrderUs :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.MontgomeryLadder.x25519Pubkey_not_lowOrder s

theorem isCanonicalX25519_x25519 {a pk : List (BitVec 8)}
    (h : isCanonicalX25519 pk = true) :
    isCanonicalX25519 (x25519 a pk) = true :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.MontgomeryLadder.isCanonicalX25519_x25519 h

theorem edToMontU_edNeg_of_onCurve {P : EdPoint} (hP : edOnCurve P = true) :
    edToMontU (edNeg P) = edToMontU P :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.MontgomeryLadder.edToMontU_edNeg_of_onCurve hP

theorem edToMontU_edSmul_edBasepoint_eq_iff {i j : Nat}
    (hi : i ≤ (edOrderL - 1) / 2) (hj : j ≤ (edOrderL - 1) / 2) :
    edToMontU (edSmul i edBasepoint) = edToMontU (edSmul j edBasepoint) ↔ i = j :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.MontgomeryLadder.edToMontU_edSmul_edBasepoint_eq_iff
    hi hj

/-! ## Field Arithmetic & Primality Lemmas -/

theorem p25519_pos : 0 < p25519 :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Field.p25519_pos

theorem fpMul_lt (a b : Nat) : fpMul a b < p25519 :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Field.fpMul_lt a b

theorem fpNeg_mod_two_of_ne_zero {a : Nat} (ha : a % p25519 ≠ 0) :
    (fpNeg a) % 2 = 1 - (a % p25519) % 2 :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Field.fpNeg_mod_two_of_ne_zero ha

theorem IsPrime.gt_one {p : Nat} (hp : IsPrime p) : 1 < p :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Field.IsPrime.gt_one hp

theorem IsPrime.pos {p : Nat} (hp : IsPrime p) : 0 < p :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Field.IsPrime.pos hp

theorem IsPrime.ne_zero {p : Nat} (hp : IsPrime p) : p ≠ 0 :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Field.IsPrime.ne_zero hp

theorem IsPrime.dvd_mul {p : Nat} (hp : IsPrime p) {a b : Nat} (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Field.IsPrime.dvd_mul hp h

/-! ## Twisted Edwards Group Laws (`X25519.edNatSmul`) -/

theorem edOnCurve_x_lt {P : EdPoint} (hP : edOnCurve P = true) : P.x < p25519 :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Edwards.edOnCurve_x_lt hP

theorem edOnCurve_y_lt {P : EdPoint} (hP : edOnCurve P = true) : P.y < p25519 :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Edwards.edOnCurve_y_lt hP

@[simp] theorem edOnCurve_edZero : edOnCurve edZero = true :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Edwards.edOnCurve_edZero

@[simp] theorem edOnCurve_edBasepoint : edOnCurve edBasepoint = true :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Edwards.edOnCurve_edBasepoint

theorem edOnCurve_edNeg {P : EdPoint} (hP : edOnCurve P = true) :
    edOnCurve (edNeg P) = true :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Edwards.edOnCurve_edNeg hP

theorem edOnCurve_edAdd {P Q : EdPoint}
    (hP : edOnCurve P = true) (hQ : edOnCurve Q = true) :
    edOnCurve (edAdd P Q) = true :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Edwards.edOnCurve_edAdd hP hQ

theorem edAdd_comm (P Q : EdPoint) : edAdd P Q = edAdd Q P :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Edwards.edAdd_comm P Q

@[simp] theorem edAdd_edZero {P : EdPoint} (hP : edOnCurve P = true) :
    edAdd P edZero = P :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Edwards.edAdd_edZero hP

@[simp] theorem edZero_edAdd {P : EdPoint} (hP : edOnCurve P = true) :
    edAdd edZero P = P :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Edwards.edZero_edAdd hP

@[simp] theorem edAdd_edNeg_self {P : EdPoint} (hP : edOnCurve P = true) :
    edAdd P (edNeg P) = edZero :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Edwards.edAdd_edNeg_self hP

@[simp] theorem edNeg_edZero : edNeg edZero = edZero :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Edwards.edNeg_edZero

@[simp] theorem edNeg_edNeg {P : EdPoint} (hP : edOnCurve P = true) :
    edNeg (edNeg P) = P :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Edwards.edNeg_edNeg hP

theorem edNeg_edAdd (P Q : EdPoint) :
    edNeg (edAdd P Q) = edAdd (edNeg P) (edNeg Q) :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Edwards.edNeg_edAdd P Q

theorem edAdd_assoc {P Q R : EdPoint}
    (hP : edOnCurve P = true) (hQ : edOnCurve Q = true) (hR : edOnCurve R = true) :
    edAdd (edAdd P Q) R = edAdd P (edAdd Q R) :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Edwards.edAdd_assoc hP hQ hR

@[simp] theorem edNatSmul_zero (P : EdPoint) : edNatSmul 0 P = edZero :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Edwards.edNatSmul_zero P

@[simp] theorem edNatSmul_succ (n : Nat) (P : EdPoint) :
    edNatSmul (n + 1) P = edAdd P (edNatSmul n P) :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Edwards.edNatSmul_succ n P

theorem edOnCurve_edNatSmul (n : Nat) {P : EdPoint} (hP : edOnCurve P = true) :
    edOnCurve (edNatSmul n P) = true :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Edwards.edOnCurve_edNatSmul n hP

@[simp] theorem edNatSmul_edZero (n : Nat) : edNatSmul n edZero = edZero :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Edwards.edNatSmul_edZero n

@[simp] theorem edNatSmul_one {P : EdPoint} (hP : edOnCurve P = true) :
    edNatSmul 1 P = P :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Edwards.edNatSmul_one hP

theorem edNatSmul_add (m n : Nat) {P : EdPoint} (hP : edOnCurve P = true) :
    edNatSmul (m + n) P = edAdd (edNatSmul m P) (edNatSmul n P) :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Edwards.edNatSmul_add m n hP

theorem edNatSmul_mul (m n : Nat) {P : EdPoint} (hP : edOnCurve P = true) :
    edNatSmul (m * n) P = edNatSmul m (edNatSmul n P) :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Edwards.edNatSmul_mul m n hP

theorem edNatSmul_edAdd (n : Nat) {P Q : EdPoint}
    (hP : edOnCurve P = true) (hQ : edOnCurve Q = true) :
    edNatSmul n (edAdd P Q) = edAdd (edNatSmul n P) (edNatSmul n Q) :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Edwards.edNatSmul_edAdd n hP hQ

theorem edSmul_eq_edNatSmul {n : Nat} {P : EdPoint}
    (hn : n < 2 ^ 256) (hP : edOnCurve P = true) :
    edSmul n P = edNatSmul n P :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Edwards.edSmul_eq_edNatSmul hn hP

theorem edOrderL_lt_two_pow_256 : edOrderL < 2 ^ 256 :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Edwards.edOrderL_lt_two_pow_256

theorem edNatSmul_edOrderL_edBasepoint : edNatSmul edOrderL edBasepoint = edZero :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Edwards.edNatSmul_edOrderL_edBasepoint

theorem edNatSmul_mod_edOrderL_edBasepoint (n : Nat) :
    edNatSmul (n % edOrderL) edBasepoint = edNatSmul n edBasepoint :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Edwards.edNatSmul_mod_edOrderL_edBasepoint n

/-! ## Little-Endian Codec Lemmas -/

theorem leBytesToNat_cons (b : BitVec 8) (bs : List (BitVec 8)) :
    leBytesToNat (b :: bs) = leBytesToNat bs * 256 + b.toNat :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.PointCodec.leBytesToNat_cons b bs

theorem leBytesToNat_lt (bs : List (BitVec 8)) :
    leBytesToNat bs < 256 ^ bs.length :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.PointCodec.leBytesToNat_lt bs

theorem natToLeBytes_leBytesToNat (bs : List (BitVec 8)) :
    natToLeBytes bs.length (leBytesToNat bs) = bs :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.PointCodec.natToLeBytes_leBytesToNat bs

theorem leBytesToNat_natToLeBytes_of_lt {len n : Nat} (hn : n < 256 ^ len) :
    leBytesToNat (natToLeBytes len n) = n :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.PointCodec.leBytesToNat_natToLeBytes_of_lt hn

theorem edOrderL_pos : 0 < edOrderL :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.PointCodec.edOrderL_pos

/-! ## Subgroup Order Primality Lemmas -/

theorem edOrderL_odd : edOrderL % 2 = 1 :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.OrderPrimality.edOrderL_odd

theorem twistOrderL_odd : twistOrderL % 2 = 1 :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.OrderPrimality.twistOrderL_odd

theorem two_pow_252_lt_edOrderL : 2 ^ 252 < edOrderL :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.OrderPrimality.two_pow_252_lt_edOrderL

theorem two_pow_252_lt_twistOrderL : 2 ^ 252 < twistOrderL :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.OrderPrimality.two_pow_252_lt_twistOrderL

theorem edOrderL_prime : IsPrime edOrderL :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.OrderPrimality.edOrderL_prime

theorem twistOrderL_prime : IsPrime twistOrderL :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.OrderPrimality.twistOrderL_prime

theorem gcd_sixteen_mul_odd_prime {p m : Nat}
    (hp : IsPrime p) (hodd : p % 2 = 1) (hm0 : 0 < m) (hmp : m < p) :
    Nat.gcd (16 * m) p = 1 :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.OrderPrimality.gcd_sixteen_mul_odd_prime
    hp hodd hm0 hmp

/-! ## Montgomery–Edwards Birational Lemmas -/

theorem edToMontU_edBasepoint : edToMontU edBasepoint = 9 :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Birational.edToMontU_edBasepoint

theorem edToMontU_lt (P : EdPoint) : edToMontU P < p25519 :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Birational.edToMontU_lt P

theorem edToMontU_edNeg (P : EdPoint) : edToMontU (edNeg P) = edToMontU P :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Birational.edToMontU_edNeg P

theorem montToEdwards_eq_some_iff (bs : List (BitVec 8)) (sign : Nat) (P : EdPoint) :
    montToEdwards bs sign = some P ↔
      let u := decodeU255 bs % p25519; let y := fpMul (fpSub u 1) (fpInv (fpAdd u 1))
      u ≠ p25519 - 1 ∧ ∃ xEven, recoverXEven y = some xEven ∧
        P = ⟨if sign % 2 == 1 then fpNeg xEven else xEven, y⟩ :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Birational.montToEdwards_eq_some_iff
    bs sign P

theorem montToEdwards_eq_none_iff_raw (bs : List (BitVec 8)) (sign : Nat) :
    montToEdwards bs sign = none ↔
      let u := decodeU255 bs % p25519
      u = p25519 - 1 ∨ (u ≠ p25519 - 1 ∧ recoverXEven (fpMul (fpSub u 1) (fpInv (fpAdd u 1))) = none) :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Birational.montToEdwards_eq_none_iff_raw
    bs sign

theorem montToEdwards_some_onCurve {bs : List (BitVec 8)} {sign : Nat} {P : EdPoint}
    (h : montToEdwards bs sign = some P) : edOnCurve P = true :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Birational.montToEdwards_some_onCurve h

theorem montToEdwards_some_ne_edZero {bs : List (BitVec 8)} {sign : Nat} {P : EdPoint}
    (h : montToEdwards bs sign = some P) : P ≠ edZero :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Birational.montToEdwards_some_ne_edZero h

theorem montToEdwards_some_edToMontU {bs : List (BitVec 8)} {sign : Nat} {P : EdPoint}
    (h : montToEdwards bs sign = some P) : edToMontU P = decodeU255 bs % p25519 :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Birational.montToEdwards_some_edToMontU h

theorem decodeU255_natToLeBytes_edToMontU (P : EdPoint) :
    decodeU255 (natToLeBytes 32 (edToMontU P)) % p25519 = edToMontU P :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Birational.decodeU255_natToLeBytes_edToMontU P

theorem montToEdwards_edToMontU {A : EdPoint} (hA : edOnCurve A = true) (hne : A ≠ edZero) :
    montToEdwards (natToLeBytes 32 (edToMontU A)) (A.x % 2) = some A :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Birational.montToEdwards_edToMontU hA hne

theorem edBasepoint_ne_edZero : edBasepoint ≠ edZero :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Birational.edBasepoint_ne_edZero

theorem edNatSmul_edBasepoint_eq_edZero_iff (n : Nat) :
    edNatSmul n edBasepoint = edZero ↔ edOrderL ∣ n :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Birational.edNatSmul_edBasepoint_eq_edZero_iff n

/-! ## Quadratic Twist Curve $E_{\text{twist}}$ & Montgomery Dichotomy Lemmas -/

theorem twOnCurve_x_lt {P : EdPoint} (hP : twOnCurve P = true) : P.x < p25519 :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Twist1.twOnCurve_x_lt hP

@[simp] theorem twOnCurve_twZero : twOnCurve twZero = true :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Twist1.twOnCurve_twZero

theorem twOnCurve_twNeg {P : EdPoint} (hP : twOnCurve P = true) :
    twOnCurve (twNeg P) = true :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Twist1.twOnCurve_twNeg hP

theorem twOnCurve_twAdd {P Q : EdPoint}
    (hP : twOnCurve P = true) (hQ : twOnCurve Q = true) :
    twOnCurve (twAdd P Q) = true :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Twist1.twOnCurve_twAdd hP hQ

theorem twAdd_comm (P Q : EdPoint) : twAdd P Q = twAdd Q P :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Twist1.twAdd_comm P Q

@[simp] theorem twAdd_twZero {P : EdPoint} (hP : twOnCurve P = true) :
    twAdd P twZero = P :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Twist1.twAdd_twZero hP

@[simp] theorem twZero_twAdd {P : EdPoint} (hP : twOnCurve P = true) :
    twAdd twZero P = P :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Twist1.twZero_twAdd hP

@[simp] theorem twAdd_twNeg_self {P : EdPoint} (hP : twOnCurve P = true) :
    twAdd P (twNeg P) = twZero :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Twist1.twAdd_twNeg_self hP

theorem twAdd_assoc {P Q R : EdPoint}
    (hP : twOnCurve P = true) (hQ : twOnCurve Q = true) (hR : twOnCurve R = true) :
    twAdd (twAdd P Q) R = twAdd P (twAdd Q R) :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Twist1.twAdd_assoc hP hQ hR

@[simp] theorem twNatSmul_zero (P : EdPoint) : twNatSmul 0 P = twZero :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Twist1.twNatSmul_zero P

@[simp] theorem twNatSmul_succ (n : Nat) (P : EdPoint) :
    twNatSmul (n + 1) P = twAdd P (twNatSmul n P) :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Twist1.twNatSmul_succ n P

theorem twOnCurve_twNatSmul (n : Nat) {P : EdPoint} (hP : twOnCurve P = true) :
    twOnCurve (twNatSmul n P) = true :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Twist1.twOnCurve_twNatSmul n hP

@[simp] theorem twNatSmul_twZero (n : Nat) : twNatSmul n twZero = twZero :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Twist1.twNatSmul_twZero n

theorem twNatSmul_add (m n : Nat) {P : EdPoint} (hP : twOnCurve P = true) :
    twNatSmul (m + n) P = twAdd (twNatSmul m P) (twNatSmul n P) :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Twist1.twNatSmul_add m n hP

theorem twNatSmul_mul (m n : Nat) {P : EdPoint} (hP : twOnCurve P = true) :
    twNatSmul (m * n) P = twNatSmul m (twNatSmul n P) :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Twist1.twNatSmul_mul m n hP

theorem twToMontU_lt (P : EdPoint) : twToMontU P < p25519 :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Twist1.twToMontU_lt P

theorem edToMontU_eq_zero_iff {P : EdPoint} (hP : edOnCurve P = true) :
    edToMontU P = 0 ↔ P.x = 0 :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Twist1.edToMontU_eq_zero_iff hP

theorem twToMontU_eq_zero_iff {P : EdPoint} (hP : twOnCurve P = true) :
    twToMontU P = 0 ↔ P.x = 0 :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Twist1.twToMontU_eq_zero_iff hP

theorem edOnCurve_montRHS_isSquare {P : EdPoint}
    (hP : edOnCurve P = true) (hx : P.x ≠ 0) :
    FpIsSquare (Fp.ofNat (montRHS (edToMontU P))) :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Twist1.edOnCurve_montRHS_isSquare hP hx

theorem twOnCurve_montRHS_not_isSquare {P : EdPoint}
    (hP : twOnCurve P = true) (hx : P.x ≠ 0) :
    ¬ FpIsSquare (Fp.ofNat (montRHS (twToMontU P))) :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Twist1.twOnCurve_montRHS_not_isSquare hP hx

theorem mont_lift_dichotomy {u : Nat} (hu0 : 0 < u) (hu : u < p25519) :
    (∃ P : EdPoint, edOnCurve P = true ∧ P.x ≠ 0 ∧ edToMontU P = u) ∨
    (∃ P' : EdPoint, twOnCurve P' = true ∧ P'.x ≠ 0 ∧ twToMontU P' = u) :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Twist1.mont_lift_dichotomy hu0 hu

/-! ## Cyclic Generators, Group Exponents, & Torsion Lemmas -/

@[simp] theorem twToMontU_twNeg (P : EdPoint) : twToMontU (twNeg P) = twToMontU P :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Twist.twToMontU_twNeg P

theorem edOnCurve_eq_of_edToMontU_eq {P Q : EdPoint}
    (hP : edOnCurve P = true) (hQ : edOnCurve Q = true)
    (hPx : P.x ≠ 0) (hQx : Q.x ≠ 0)
    (hu : edToMontU P = edToMontU Q) (hpar : P.x % 2 = Q.x % 2) :
    P = Q :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Twist.edOnCurve_eq_of_edToMontU_eq
    hP hQ hPx hQx hu hpar

theorem twOnCurve_eq_of_twToMontU_eq {P Q : EdPoint}
    (hP : twOnCurve P = true) (hQ : twOnCurve Q = true)
    (hPx : P.x ≠ 0) (hQx : Q.x ≠ 0)
    (hu : twToMontU P = twToMontU Q) (hpar : P.x % 2 = Q.x % 2) :
    P = Q :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Twist.twOnCurve_eq_of_twToMontU_eq
    hP hQ hPx hQx hu hpar

theorem edOnCurve_genE : edOnCurve genE = true :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Twist.edOnCurve_genE

theorem edNatSmul_eight_mul_edOrderL_genE : edNatSmul (8 * edOrderL) genE = edZero :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Twist.edNatSmul_eight_mul_edOrderL_genE

theorem edNatSmul_gcd_eq_zero {G : EdPoint} (hG : edOnCurve G = true)
    {a b : Nat} (ha : edNatSmul a G = edZero) (hb : edNatSmul b G = edZero) :
    edNatSmul (Nat.gcd a b) G = edZero :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Twist.edNatSmul_gcd_eq_zero hG ha hb

theorem twNatSmul_gcd_eq_zero {G : EdPoint} (hG : twOnCurve G = true)
    {a b : Nat} (ha : twNatSmul a G = twZero) (hb : twNatSmul b G = twZero) :
    twNatSmul (Nat.gcd a b) G = twZero :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Twist.twNatSmul_gcd_eq_zero hG ha hb

theorem genE_exact_order {k : Nat} (hk0 : 0 < k) (hk : k < 8 * edOrderL) :
    edNatSmul k genE ≠ edZero :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Twist.genE_exact_order hk0 hk

theorem edOnCurve_exists_genE {P : EdPoint} (hP : edOnCurve P = true) :
    ∃ i : Nat, i < 8 * edOrderL ∧ P = edNatSmul i genE :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Twist.edOnCurve_exists_genE hP

theorem edNatSmul_eight_mul_edOrderL {P : EdPoint} (hP : edOnCurve P = true) :
    edNatSmul (8 * edOrderL) P = edZero :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Twist.edNatSmul_eight_mul_edOrderL hP

theorem twNatSmul_four_mul_twistOrderL {P' : EdPoint} (hP' : twOnCurve P' = true) :
    twNatSmul (4 * twistOrderL) P' = twZero :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Twist.twNatSmul_four_mul_twistOrderL hP'

theorem edNatSmul_two_eq_zero_iff {P : EdPoint} (hP : edOnCurve P = true) :
    edNatSmul 2 P = edZero ↔ P.x = 0 :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Twist.edNatSmul_two_eq_zero_iff hP

theorem twNatSmul_two_eq_zero_iff {P : EdPoint} (hP : twOnCurve P = true) :
    twNatSmul 2 P = twZero ↔ P.x = 0 :=
  LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Twist.twNatSmul_two_eq_zero_iff hP

end LibsignalBinary.UntrustedSpecs.Crypto.X25519
