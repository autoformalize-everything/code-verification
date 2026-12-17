/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Mathlib.NumberTheory.LucasPrimality
public import LibsignalBinary.Specifications.SignalPqxdh.Model
import LibsignalBinary.UntrustedSpecs.E2E.Pqxdh
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime
import ProofLib.Solvers

/-!
# Curve25519 subgroup order primality, byte encodings, and clamping arithmetic

**Checked by Lean.** Certifies `Nat.Prime l25519` via a Lucas-Pratt primality certificate and proves
little-endian scalar encoding, XEdDSA `H_1` prefix domain separation, and RFC 7748 clamped-scalar
`±` recovery in `ZMod l25519`.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 4096

namespace Computational.Proofs.SignalPqxdh.XeddsaRom.PrimeL25519

open _root_.SignalPqxdh (Bytes clampScalar25519 fitBytesRef fitBytesRef_length scalarIsInRange)

/-- Field characteristic `2 ^ 255 - 19` of Curve25519 and Ed25519. -/
abbrev p25519 : ℕ := 2 ^ 255 - 19

/-- Prime order `2 ^ 252 + 27742317777372353535851937790883648493` of the Curve25519/Ed25519
subgroup. -/
abbrev l25519 : ℕ := 2 ^ 252 + 27742317777372353535851937790883648493

theorem two_pow_252_lt_l25519 : 2 ^ 252 < l25519 := by bound_solve [l25519]
theorem l25519_lt_two_pow_253 : l25519 < 2 ^ 253 := by bound_solve [l25519]
theorem l25519_pos : 0 < l25519 := by bound_solve [l25519]

/-! ## Lucas-Pratt primality certificate for `l25519` -/

private def fastPowModFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, p => 1 % p
  | fuel + 1, a, e, p =>
      if e = 0 then 1 % p
      else
        let h := fastPowModFuel fuel a (e / 2) p
        let sq := (h * h) % p
        if e % 2 == 1 then (sq * a) % p else sq

private def fastPowMod (a e p : ℕ) : ℕ := fastPowModFuel 255 a e p

private theorem fastPowModFuel_lt (fuel a e : ℕ) {p : ℕ} (hp : 0 < p) :
    fastPowModFuel fuel a e p < p := by
  cases fuel with
  | zero => exact Nat.mod_lt _ hp
  | succ _ =>
    unfold fastPowModFuel
    split_ifs <;> exact Nat.mod_lt _ hp

private theorem fastPowModFuel_eq_zmod_pow :
    ∀ (fuel a e p : ℕ), e < 2 ^ fuel → ((fastPowModFuel fuel a e p : ℕ) : ZMod p) = (a : ZMod p) ^ e
  | 0, a, e, p, he => by
    obtain rfl : e = 0 := by omega
    simp [fastPowModFuel]
  | fuel + 1, a, e, p, he => by
    unfold fastPowModFuel
    split_ifs with he0 hodd
    · subst he0
      simp
    · have hrec := fastPowModFuel_eq_zmod_pow fuel a (e / 2) p (by rw [Nat.pow_succ] at he; omega)
      simp only [beq_iff_eq] at hodd
      simp only [ZMod.natCast_mod, Nat.cast_mul, hrec]
      conv_rhs => rw [show e = 2 * (e / 2) + 1 by omega, pow_add, pow_one, pow_mul', sq]
    · have hrec := fastPowModFuel_eq_zmod_pow fuel a (e / 2) p (by rw [Nat.pow_succ] at he; omega)
      simp only [beq_iff_eq] at hodd
      simp only [ZMod.natCast_mod, Nat.cast_mul, hrec]
      conv_rhs => rw [show e = 2 * (e / 2) by omega, pow_mul', sq]

private theorem mem_of_prime_dvd_prod {q : ℕ} (hq : q.Prime) :
    ∀ {qs : List (ℕ × ℕ)}, (∀ qe ∈ qs, Nat.Prime qe.1) →
      q ∣ (qs.map (fun qe => qe.1 ^ qe.2)).prod → ∃ qe ∈ qs, q = qe.1
  | [], _, hdvd => absurd (Nat.eq_one_of_dvd_one (by simpa using hdvd)) hq.ne_one
  | qe :: rest, hprimes, hdvd => by
    rcases hq.dvd_mul.mp (by simpa using hdvd) with hhead | htail
    · exact ⟨qe, List.mem_cons_self,
        (Nat.prime_dvd_prime_iff_eq hq (hprimes qe List.mem_cons_self)).mp (hq.dvd_of_dvd_pow hhead)⟩
    · obtain ⟨qe', hm, heq⟩ := mem_of_prime_dvd_prod hq (fun x hx => hprimes x (List.mem_cons_of_mem qe hx)) htail
      exact ⟨qe', List.mem_cons_of_mem qe hm, heq⟩

private theorem lucas_step (p a : ℕ) (qs : List (ℕ × ℕ))
    (hp : 1 < p) (hbound : p < 2 ^ 255)
    (hprod : (qs.map (fun qe => qe.1 ^ qe.2)).prod = p - 1)
    (hqprime : ∀ qe ∈ qs, Nat.Prime qe.1)
    (hf : fastPowMod a (p - 1) p = 1)
    (hord : ∀ qe ∈ qs, fastPowMod a ((p - 1) / qe.1) p ≠ 1) : Nat.Prime p := by
  have : Fact (1 < p) := ⟨hp⟩
  refine lucas_primality p (a : ZMod p) ?_ fun q hq hqdvd => ?_
  · rw [← fastPowModFuel_eq_zmod_pow 255 a (p - 1) p (by bound_solve)]
    simpa [fastPowMod] using congrArg (Nat.cast (R := ZMod p)) hf
  · obtain ⟨qe, hmem, rfl⟩ := mem_of_prime_dvd_prod hq hqprime (hprod ▸ hqdvd)
    rw [← fastPowModFuel_eq_zmod_pow 255 a ((p - 1) / qe.1) p (by bound_solve)]
    intro heq
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (fastPowModFuel_lt 255 a _ (by omega)), ZMod.val_one] at hval
    exact hord qe hmem hval

private def lucasLeafPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 23, 41, 43, 73, 269, 307, 1361, 2551, 2851, 5879,
   30703, 82163, 132667, 137849, 409477, 531581]

private def checkLucasStep (known : List ℕ) (p a : ℕ) (qs : List (ℕ × ℕ)) : Bool :=
  decide (1 < p) && decide (p < 2 ^ 255) && ((qs.map (fun qe => qe.1 ^ qe.2)).prod == p - 1) &&
  (fastPowMod a (p - 1) p == 1) &&
  qs.all (fun qe => known.contains qe.1 && (fastPowMod a ((p - 1) / qe.1) p != 1))

private def checkLucasChain (known : List ℕ) : List (ℕ × ℕ × List (ℕ × ℕ)) → Bool
  | [] => true
  | (p, a, qs) :: rest => checkLucasStep known p a qs && checkLucasChain (p :: known) rest

private theorem primes_of_checkLucasChain :
    ∀ (steps : List (ℕ × ℕ × List (ℕ × ℕ))) (known : List ℕ),
      (∀ q ∈ known, Nat.Prime q) → checkLucasChain known steps = true →
      ∀ s ∈ steps, Nat.Prime s.1
  | [], _, _, _, _, hm => by cases hm
  | (p, a, qs) :: rest, known, hk, hc, s, hm => by
    simp only [checkLucasChain, checkLucasStep, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      List.all_eq_true, List.contains_iff_mem, bne_iff_ne] at hc
    rcases hc with ⟨⟨⟨⟨⟨hp, hb⟩, hprod⟩, hf⟩, hall⟩, hrest⟩
    have hpp := lucas_step p a qs hp hb hprod (fun qe hm => hk _ (hall qe hm).1) hf (fun qe hm => (hall qe hm).2)
    rcases List.mem_cons.mp hm with rfl | hmem
    · exact hpp
    · exact primes_of_checkLucasChain rest (p :: known)
        (fun q hq => (List.mem_cons.mp hq).elim (· ▸ hpp) (hk q)) hrest s hmem

private def l25519CertChain : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [ (14741173, 2, [(2, 2), (3, 2), (409477, 1)]),
    (58964693, 2, [(2, 2), (14741173, 1)]),
    (3044861653679985063343, 5, [(2, 1), (3, 1), (11, 1), (30703, 1), (82163, 1), (132667, 1), (137849, 1)]),
    (198211423230930754013084525763697, 5, [(2, 4), (3, 1), (23, 1), (58964693, 1), (3044861653679985063343, 1)]),
    (292386187, 2, [(2, 1), (3, 4), (307, 1), (5879, 1)]),
    (213441916511, 13, [(2, 1), (5, 1), (73, 1), (292386187, 1)]),
    (1224481, 13, [(2, 5), (3, 1), (5, 1), (2551, 1)]),
    (1257559732178653, 2, [(2, 2), (3, 1), (7, 1), (23, 1), (531581, 1), (1224481, 1)]),
    (4434155615661930479, 17, [(2, 1), (41, 1), (43, 1), (1257559732178653, 1)]),
    (172054593956031949258510691, 2, [(2, 1), (5, 1), (1361, 1), (2851, 1), (4434155615661930479, 1)]),
    (19757330305831588566944191468367130476339, 2, [(2, 1), (269, 1), (213441916511, 1),
        (172054593956031949258510691, 1)]),
    (276602624281642239937218680557139826668747, 2, [(2, 1), (7, 1),
        (19757330305831588566944191468367130476339, 1)]),
    (l25519, 2, [(2, 2), (3, 1), (11, 1), (198211423230930754013084525763697, 1),
        (276602624281642239937218680557139826668747, 1)]) ]

/-- Primality of the Curve25519/Ed25519 subgroup order `l25519`. -/
theorem prime_l25519 : Nat.Prime l25519 := by
  have hleaf : ∀ q ∈ lucasLeafPrimes, Nat.Prime q := by
    intro q hq
    simp only [lucasLeafPrimes, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;> norm_num
  exact primes_of_checkLucasChain l25519CertChain lucasLeafPrimes hleaf (by decide)
    (l25519, 2, [(2, 2), (3, 1), (11, 1), (198211423230930754013084525763697, 1),
      (276602624281642239937218680557139826668747, 1)]) (by decide)

instance instFactPrimeL25519 : Fact (Nat.Prime l25519) := ⟨prime_l25519⟩

theorem eight_ne_zero_zmod_l25519 : (8 : ZMod l25519) ≠ 0 := by
  intro h
  have hval := congrArg ZMod.val h
  rw [show (8 : ZMod l25519) = ((8 : ℕ) : ZMod l25519) from rfl,
    ZMod.val_natCast_of_lt (by bound_solve [l25519]), ZMod.val_zero] at hval
  omega

/-! ## Little-endian scalar encodings -/

/-- Little-endian natural number decoded from a byte list. -/
@[expose] def natOfBytesLE : Bytes → ℕ
  | [] => 0
  | b :: bs => b.toNat + 256 * natOfBytesLE bs

/-- `k`-byte little-endian encoding of `n mod 256 ^ k`. -/
@[expose] def bytesOfNatLE : ℕ → ℕ → Bytes
  | 0, _ => []
  | k + 1, n => UInt8.ofNat (n % 256) :: bytesOfNatLE k (n / 256)

@[simp]
theorem bytesOfNatLE_length (k n : ℕ) : (bytesOfNatLE k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [bytesOfNatLE, ih]

theorem natOfBytesLE_lt (bs : Bytes) : natOfBytesLE bs < 256 ^ bs.length := by
  induction bs with
  | nil => simp [natOfBytesLE]
  | cons b bs ih =>
    have hb : b.toNat < 256 := b.toBitVec.isLt
    simp only [natOfBytesLE, List.length_cons, Nat.pow_succ]
    omega

theorem natOfBytesLE_append (xs ys : Bytes) :
    natOfBytesLE (xs ++ ys) = natOfBytesLE xs + 256 ^ xs.length * natOfBytesLE ys := by
  induction xs with
  | nil => simp [natOfBytesLE]
  | cons x xs ih =>
    simp only [List.cons_append, natOfBytesLE, List.length_cons, ih, Nat.pow_succ]
    nat_ring

@[simp]
theorem natOfBytesLE_replicate_zero (k : ℕ) : natOfBytesLE (List.replicate k 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, natOfBytesLE, ih]

@[simp]
theorem bytesOfNatLE_zero (k : ℕ) : bytesOfNatLE k 0 = List.replicate k 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [bytesOfNatLE, ih, List.replicate_succ]

theorem natOfBytesLE_bytesOfNatLE (k n : ℕ) : natOfBytesLE (bytesOfNatLE k n) = n % 256 ^ k := by
  induction k generalizing n with
  | zero => simp [bytesOfNatLE, natOfBytesLE, Nat.mod_one]
  | succ k ih =>
    simp only [bytesOfNatLE, natOfBytesLE, ih, UInt8.toNat_ofNat_of_lt' (Nat.mod_lt n (by decide))]
    have hdiv := Nat.div_add_mod (n / 256) (256 ^ k)
    have h1 : (n / 256) % 256 ^ k + 1 ≤ 256 ^ k := Nat.mod_lt _ (Nat.pow_pos (by decide))
    have h2 : n % 256 < 256 := Nat.mod_lt _ (by decide)
    have hmod : n % 256 + 256 * (n / 256) = (256 * 256 ^ k) * ((n / 256) / 256 ^ k) +
        (n % 256 + 256 * ((n / 256) % 256 ^ k)) := by linarith
    conv_rhs => rw [Nat.pow_succ', ← Nat.mod_add_div n 256, hmod, Nat.mul_add_mod, Nat.mod_eq_of_lt (by linarith)]

theorem bytesOfNatLE_natOfBytesLE (bs : Bytes) : bytesOfNatLE bs.length (natOfBytesLE bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hb := b.toBitVec.isLt
    simp only [List.length_cons, natOfBytesLE, bytesOfNatLE]
    rw [show (b.toNat + 256 * natOfBytesLE bs) % 256 = b.toNat by nat_divmod,
      show (b.toNat + 256 * natOfBytesLE bs) / 256 = natOfBytesLE bs by nat_divmod, ih]
    exact congrArg (· :: bs) (UInt8.toNat_inj.mp (UInt8.toNat_ofNat_of_lt' hb))

theorem getD_toNat_eq_div_mod (bs : Bytes) (i : ℕ) :
    (bs.getD i 0).toNat = (natOfBytesLE bs / 256 ^ i) % 256 := by
  induction bs generalizing i with
  | nil => simp [natOfBytesLE]
  | cons b bs ih =>
    have hb : b.toNat < 256 := b.toBitVec.isLt
    cases i with
    | zero => simp only [List.getD_cons_zero, natOfBytesLE, Nat.pow_zero, Nat.div_one]; nat_divmod
    | succ i =>
      simp only [List.getD_cons_succ, natOfBytesLE, ih i, Nat.pow_succ', ← Nat.div_div_eq_div_mul]
      rw [show (b.toNat + 256 * natOfBytesLE bs) / 256 = natOfBytesLE bs by nat_divmod]

/-- Canonical 32-byte little-endian encoding of a scalar in `ZMod l25519`. -/
@[expose] def encodeScalarBytes (x : ZMod l25519) : Bytes := bytesOfNatLE 32 x.val

/-- Decode a byte list into `ZMod l25519` as a little-endian natural number modulo `l25519`. -/
@[expose] def decodeScalarBytes (bs : Bytes) : ZMod l25519 := (natOfBytesLE bs : ZMod l25519)

@[simp] theorem encodeScalarBytes_length (x : ZMod l25519) : (encodeScalarBytes x).length = 32 :=
  bytesOfNatLE_length 32 x.val
@[simp] theorem encodeScalarBytes_zero : encodeScalarBytes 0 = List.replicate 32 0 := by simp [encodeScalarBytes]

theorem natOfBytesLE_encodeScalarBytes (x : ZMod l25519) : natOfBytesLE (encodeScalarBytes x) = x.val := by
  unfold encodeScalarBytes
  rw [natOfBytesLE_bytesOfNatLE]
  have := x.val_lt; have := l25519_lt_two_pow_253
  exact Nat.mod_eq_of_lt (by omega)

@[simp]
theorem decodeScalarBytes_encodeScalarBytes (x : ZMod l25519) : decodeScalarBytes (encodeScalarBytes x) = x := by
  simp [decodeScalarBytes, natOfBytesLE_encodeScalarBytes]

theorem encodeScalarBytes_byte31_lt_32 (x : ZMod l25519) : ((encodeScalarBytes x).getD 31 0).toNat < 32 := by
  rw [getD_toNat_eq_div_mod, natOfBytesLE_encodeScalarBytes]
  have := x.val_lt; have := l25519_lt_two_pow_253
  have : x.val / 256 ^ 31 < 32 := Nat.div_lt_of_lt_mul (by omega)
  omega

private theorem uint8_ofNat_toNat_eq (b : UInt8) : UInt8.ofNat b.toNat = b :=
  UInt8.toNat_inj.mp (UInt8.toNat_ofNat_of_lt' b.toBitVec.isLt)

/-! ## XEdDSA hash-prefix domain separation -/

/-- 32-byte domain-separation prefix `0xFE || 0xFF^31` of XEdDSA's nonce hash `H_1`. -/
@[expose] def xeddsaHashPrefix : Bytes := [0xFE] ++ List.replicate 31 0xFF

@[simp] theorem xeddsaHashPrefix_length : xeddsaHashPrefix.length = 32 := by list_solve [xeddsaHashPrefix]

/-- Clears bit 7 of byte 31 of a 32-byte buffer. -/
@[expose] def clearSignBit32 (bs : Bytes) : Bytes := bs.take 31 ++ [bs.getD 31 0 &&& 0x7F]

@[simp] theorem clearSignBit32_length {bs : Bytes} (h : bs.length = 32) : (clearSignBit32 bs).length = 32 := by
  list_solve [clearSignBit32]

theorem scalarIsInRange_clearSignBit32_xeddsaHashPrefix :
    scalarIsInRange (clearSignBit32 xeddsaHashPrefix) = false := by decide

/-- Compressed Edwards points in canonical range cannot collide with `xeddsaHashPrefix`-prefixed
inputs. -/
theorem append_ne_xeddsaHashPrefix_append {capR rest1 rest2 : Bytes}
    (hlen : capR.length = 32) (hrange : scalarIsInRange (clearSignBit32 capR) = true) :
    capR ++ rest1 ≠ xeddsaHashPrefix ++ rest2 := by
  intro heq
  have htake : capR = xeddsaHashPrefix := by
    have := xeddsaHashPrefix_length
    cursor_solve
  rw [htake, scalarIsInRange_clearSignBit32_xeddsaHashPrefix] at hrange
  exact Bool.false_ne_true hrange

/-! ## Clamped scalar arithmetic and `±` recovery -/

@[simp]
theorem clampScalar25519_length (sk : Bytes) : (clampScalar25519 sk).length = 32 := by
  have := fitBytesRef_length 32 sk
  list_solve [clampScalar25519]

private theorem clampScalar25519_unfold_of_length_32 {s : Bytes} (hs : s.length = 32) :
    clampScalar25519 s = [s.getD 0 0 &&& 0xF8] ++ (s.drop 1).take 30 ++ [(s.getD 31 0 &&& 0x7F) ||| 0x40] := by
  unfold clampScalar25519
  rw [show fitBytesRef 32 s = s by simp [fitBytesRef, hs]]
  rcases s with _ | ⟨b0, rest⟩
  · simp at hs
  have hlt30 : 30 < rest.length := by simp at hs; omega
  have hdrop30 : (rest.drop 30).take 1 = [rest.getD 30 0] := by list_solve
  change [b0 &&& 0xF8] ++ rest.take 30 ++ List.map (fun b => (b &&& 0x7F) ||| 0x40) ((rest.drop 30).take 1) = _
  rw [hdrop30]; rfl

theorem natOfBytesLE_clampScalar25519_bounds (sk : Bytes) :
    ∃ k : ℕ, natOfBytesLE (clampScalar25519 sk) = 8 * k ∧ 2 ^ 251 ≤ k ∧ k < 2 ^ 252 := by
  have hfit := fitBytesRef_length 32 sk
  have hfit_idem : fitBytesRef 32 (fitBytesRef 32 sk) = fitBytesRef 32 sk := by list_solve [fitBytesRef]
  rw [show clampScalar25519 sk = clampScalar25519 (fitBytesRef 32 sk) by unfold clampScalar25519; dsimp only; rw [hfit_idem],
    clampScalar25519_unfold_of_length_32 hfit]
  set s := fitBytesRef 32 sk
  have hmid_len : ((s.drop 1).take 30).length = 30 := by list_solve
  have hmid_lt := hmid_len ▸ natOfBytesLE_lt ((s.drop 1).take 30)
  set b0 := s.getD 0 0; set b31 := s.getD 31 0
  have hb0 : (b0 &&& 0xF8).toNat % 8 = 0 ∧ (b0 &&& 0xF8).toNat < 256 :=
    ⟨by simpa [uint8_ofNat_toNat_eq b0] using
        (by decide : ∀ i : Fin 256, (UInt8.ofNat i.val &&& 0xF8).toNat % 8 = 0) ⟨b0.toNat, b0.toBitVec.isLt⟩,
     (b0 &&& 0xF8).toBitVec.isLt⟩
  have hb31 : 64 ≤ ((b31 &&& 0x7F) ||| 0x40).toNat ∧ ((b31 &&& 0x7F) ||| 0x40).toNat < 128 := by
    simpa [uint8_ofNat_toNat_eq b31] using
      (by decide : ∀ i : Fin 256, 64 ≤ ((UInt8.ofNat i.val &&& 0x7F) ||| 0x40).toNat ∧
        ((UInt8.ofNat i.val &&& 0x7F) ||| 0x40).toNat < 128) ⟨b31.toNat, b31.toBitVec.isLt⟩
  rw [List.append_assoc, List.singleton_append, natOfBytesLE, natOfBytesLE_append, hmid_len,
    show natOfBytesLE [((b31 &&& 0x7F) ||| 0x40)] = ((b31 &&& 0x7F) ||| 0x40).toNat by simp [natOfBytesLE]]
  exact ⟨((b0 &&& 0xF8).toNat + 256 *
      (natOfBytesLE ((s.drop 1).take 30) + 256 ^ 30 * ((b31 &&& 0x7F) ||| 0x40).toNat)) / 8,
    by omega, by omega, by omega⟩

private theorem clampScalar25519_bytesOfNatLE_eight_mul {k : ℕ}
    (hk_lo : 2 ^ 251 ≤ k) (hk_hi : k < 2 ^ 252) :
    clampScalar25519 (bytesOfNatLE 32 (8 * k)) = bytesOfNatLE 32 (8 * k) := by
  set bs := bytesOfNatLE 32 (8 * k)
  have hbs_len : bs.length = 32 := bytesOfNatLE_length 32 (8 * k)
  have hbs_nat : natOfBytesLE bs = 8 * k := by
    rw [show bs = bytesOfNatLE 32 (8 * k) from rfl, natOfBytesLE_bytesOfNatLE, Nat.mod_eq_of_lt (by omega)]
  rw [clampScalar25519_unfold_of_length_32 hbs_len]
  have hb0_nat : (bs.getD 0 0).toNat = (8 * k) % 256 := by rw [getD_toNat_eq_div_mod, hbs_nat]; simp
  have hb31_nat : (bs.getD 31 0).toNat = (8 * k) / 256 ^ 31 := by
    rw [getD_toNat_eq_div_mod, hbs_nat, Nat.mod_eq_of_lt (by omega)]
  have hb0_fix : bs.getD 0 0 &&& 0xF8 = bs.getD 0 0 := by
    have h0 : (bs.getD 0 0).toNat % 8 = 0 := by omega
    set b := bs.getD 0 0
    simpa [uint8_ofNat_toNat_eq b] using
      (by decide : ∀ i : Fin 256, i.val % 8 = 0 → UInt8.ofNat i.val &&& 0xF8 = UInt8.ofNat i.val)
        ⟨b.toNat, b.toBitVec.isLt⟩ h0
  have hb31_fix : ((bs.getD 31 0 &&& 0x7F) ||| 0x40) = bs.getD 31 0 := by
    have hlo : 64 ≤ (bs.getD 31 0).toNat := by omega
    have hhi : (bs.getD 31 0).toNat < 128 := by omega
    set b := bs.getD 31 0
    simpa [uint8_ofNat_toNat_eq b] using
      (by decide : ∀ i : Fin 256, 64 ≤ i.val → i.val < 128 →
        ((UInt8.ofNat i.val &&& 0x7F) ||| 0x40) = UInt8.ofNat i.val)
        ⟨b.toNat, b.toBitVec.isLt⟩ hlo hhi
  rw [hb0_fix, hb31_fix]
  list_solve

theorem clampScalar25519_idem (sk : Bytes) :
    clampScalar25519 (clampScalar25519 sk) = clampScalar25519 sk := by
  obtain ⟨k, hk_eq, hk_lo, hk_hi⟩ := natOfBytesLE_clampScalar25519_bounds sk
  rw [show clampScalar25519 sk = bytesOfNatLE 32 (8 * k) by
    rw [← bytesOfNatLE_natOfBytesLE (clampScalar25519 sk), clampScalar25519_length, hk_eq]]
  exact clampScalar25519_bytesOfNatLE_eight_mul hk_lo hk_hi

/-- Clamped X25519 private key `sk` decoded into `ZMod l25519`. -/
@[expose] def clampedScalarZMod (sk : Bytes) : ZMod l25519 :=
  decodeScalarBytes (clampScalar25519 sk)

theorem clampedScalarZMod_clamp (sk : Bytes) :
    clampedScalarZMod (clampScalar25519 sk) = clampedScalarZMod sk := by
  simp [clampedScalarZMod, clampScalar25519_idem]

theorem clampedScalarZMod_ne_zero (sk : Bytes) : clampedScalarZMod sk ≠ 0 := by
  obtain ⟨k, hk_eq, hk_lo, hk_hi⟩ := natOfBytesLE_clampScalar25519_bounds sk
  unfold clampedScalarZMod decodeScalarBytes
  rw [hk_eq, Nat.cast_mul, show ((8 : ℕ) : ZMod l25519) = (8 : ZMod l25519) from rfl]
  refine mul_ne_zero eight_ne_zero_zmod_l25519 fun hk0 => ?_
  have hval := congrArg ZMod.val hk0
  rw [ZMod.val_natCast_of_lt (lt_trans hk_hi two_pow_252_lt_l25519), ZMod.val_zero] at hval
  omega

/-- Recovers the unique 32-byte RFC 7748 clamped scalar matching `±aExt` in `ZMod l25519`. -/
def recoverClampedScalar (aExt : ZMod l25519) : Bytes :=
  let k0 : ℕ := ((8 : ZMod l25519)⁻¹ * aExt).val
  let kCand : ℕ := if 2 ^ 251 ≤ k0 ∧ k0 < 2 ^ 252 then k0 else (l25519 - k0) % l25519
  bytesOfNatLE 32 (8 * kCand)

@[simp]
theorem recoverClampedScalar_length (aExt : ZMod l25519) : (recoverClampedScalar aExt).length = 32 :=
  bytesOfNatLE_length 32 _

/-- When `aExt = ±clampedScalarZMod sk`, `recoverClampedScalar aExt` is clamped and equals
`±clampedScalarZMod sk`. -/
theorem recoverClampedScalar_spec {sk : Bytes} {aExt : ZMod l25519}
    (ha : aExt = clampedScalarZMod sk ∨ aExt = -clampedScalarZMod sk) :
    clampScalar25519 (recoverClampedScalar aExt) = recoverClampedScalar aExt ∧
      (clampedScalarZMod (recoverClampedScalar aExt) = clampedScalarZMod sk ∨
        clampedScalarZMod (recoverClampedScalar aExt) = -clampedScalarZMod sk) := by
  obtain ⟨k, hk_eq, hk_lo, hk_hi⟩ := natOfBytesLE_clampScalar25519_bounds sk
  have hk_lt_l : k < l25519 := lt_trans hk_hi two_pow_252_lt_l25519
  have ha_sk : clampedScalarZMod sk = (8 : ZMod l25519) * (k : ZMod l25519) := by
    unfold clampedScalarZMod decodeScalarBytes; rw [hk_eq, Nat.cast_mul]; rfl
  have hfin_k : ∀ {b : Bytes}, b = bytesOfNatLE 32 (8 * k) →
      clampScalar25519 b = b ∧
        (clampedScalarZMod b = clampedScalarZMod sk ∨ clampedScalarZMod b = -clampedScalarZMod sk) := by
    rintro _ rfl
    have hcl := clampScalar25519_bytesOfNatLE_eight_mul hk_lo hk_hi
    refine ⟨hcl, Or.inl ?_⟩
    unfold clampedScalarZMod decodeScalarBytes
    rw [hcl, natOfBytesLE_bytesOfNatLE, Nat.mod_eq_of_lt (by omega), hk_eq]
  rcases ha with rfl | rfl
  · refine hfin_k ?_
    have hk0 : ((8 : ZMod l25519)⁻¹ * clampedScalarZMod sk).val = k := by
      rw [ha_sk, inv_mul_cancel_left₀ eight_ne_zero_zmod_l25519, ZMod.val_natCast_of_lt hk_lt_l]
    simp only [recoverClampedScalar, hk0, hk_lo, hk_hi, and_self, ↓reduceIte]
  · have hk_ne0 : (k : ZMod l25519) ≠ 0 := fun h0 => by
      have := congrArg ZMod.val h0; rw [ZMod.val_natCast_of_lt hk_lt_l, ZMod.val_zero] at this; omega
    have hk0 : ((8 : ZMod l25519)⁻¹ * (-clampedScalarZMod sk)).val = l25519 - k := by
      rw [ha_sk, mul_neg, inv_mul_cancel_left₀ eight_ne_zero_zmod_l25519, ZMod.neg_val]
      simp [hk_ne0, ZMod.val_natCast_of_lt hk_lt_l]
    by_cases hin : 2 ^ 251 ≤ l25519 - k ∧ l25519 - k < 2 ^ 252
    · have hrec : recoverClampedScalar (-clampedScalarZMod sk) = bytesOfNatLE 32 (8 * (l25519 - k)) := by
        simp only [recoverClampedScalar, hk0, hin.1, hin.2, and_self, ↓reduceIte]
      have hcl := clampScalar25519_bytesOfNatLE_eight_mul hin.1 hin.2
      rw [hrec]
      refine ⟨hcl, Or.inr ?_⟩
      unfold clampedScalarZMod decodeScalarBytes
      rw [hcl, natOfBytesLE_bytesOfNatLE, Nat.mod_eq_of_lt (by omega), Nat.cast_mul,
        Nat.cast_sub (le_of_lt hk_lt_l), ZMod.natCast_self, zero_sub, mul_neg, hk_eq, Nat.cast_mul]
    · refine hfin_k ?_
      simp only [recoverClampedScalar, hk0, hin, ↓reduceIte, show l25519 - (l25519 - k) = k by omega,
        Nat.mod_eq_of_lt hk_lt_l]

end Computational.Proofs.SignalPqxdh.XeddsaRom.PrimeL25519
