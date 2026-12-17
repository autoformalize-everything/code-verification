/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.Curve25519
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Field
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.PointCodec

/-!
# Radix-51 `FieldElement51` Representation, Bounds, Pure Gadgets, & `AbiSpec`s (`Field51Base`)

Foundational radix-$2^{51}$ representation (`Fe51`), two-tier limb bounds (`Fe51Tight < 2^52`,
`Fe51Wide < 2^54`), canonical byte serialization (`fe51ToBytesPure = natToLeBytes 32 (fe51ToFp fe)`),
byte deserialization (`fe51FromBytes`), exponent laws (`iterFpSq`, `fpInv_of_pow22501`),
placement invariants, loaded context, and `AbiSpec` contracts for `curve25519-dalek` Layer 1
in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base

open AtomSep (
  SepProp SepPersistent Dfrac MachineRegs AbiSpec ptsTo ptsToUninit ptsToU64 emp sepConj sepExists
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Common (
  p25519 modPowLoop modPow fpAdd fpSub fpNeg fpMul fpSq fpPow fpInv sqrtM1 edD recoverXEven
  leBytesToNat natToLeBytes
)
open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Field (
  p25519_pos fpAdd_lt fpSub_lt fpNeg_lt fpMul_lt
)
open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.PointCodec (
  leBytesToNat_lt
)
open LibsignalBinary.Generated.Crypto (
  rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom
  rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtom
  rNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom
  rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2kAtom
  rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement518to_bytesAtom
  rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom
  rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement5112sqrt_ratio_iAtom
  lanon_77ec82538d828664b8f09b792e1c0ea0_8Atom
  cst16_off140Atom
)

/-! ## 1. Radix-51 `Fe51` Structure, Byte Layout, & Two-Tier Limb Bounds -/

/-- Five 64-bit limbs of `curve25519_dalek::backend::serial::u64::field::FieldElement51([u64; 5])`. -/
structure Fe51 where
  l0 : BitVec 64
  l1 : BitVec 64
  l2 : BitVec 64
  l3 : BitVec 64
  l4 : BitVec 64
  deriving DecidableEq, Repr

/-- 51-bit limb mask `0x7ffffffffffff` (`2^51 - 1`). -/
@[expose] def mask51 : BitVec 64 := 0x7ffffffffffff#64

/-- Bias constants `16 * (2^51 - 19)` and `16 * (2^51 - 1)` for radix-51 subtraction/negation. -/
@[expose] def bias16_0 : BitVec 64 := 0x007ffffffffffed0#64
@[expose] def bias16_k : BitVec 64 := 0x007ffffffffffff0#64

/-- 40-byte little-endian memory layout of a `FieldElement51` (`[u64; 5]`). -/
@[expose] def fe51Bytes (fe : Fe51) : List (BitVec 8) :=
  Arm64.leBytes64 fe.l0 ++ Arm64.leBytes64 fe.l1 ++
  Arm64.leBytes64 fe.l2 ++ Arm64.leBytes64 fe.l3 ++ Arm64.leBytes64 fe.l4

@[simp] theorem length_fe51Bytes (fe : Fe51) : (fe51Bytes fe).length = 40 := by
  simp [fe51Bytes, Arm64.leBytes64]

/-- Unfolded 5-word `ptsToU64` decomposition of `ptsTo ptr dq (fe51Bytes fe)`. -/
@[expose] def fe51PtsTo (ptr : BitVec 64) (dq : Dfrac) (fe : Fe51) : SepProp :=
  ptsToU64 ptr dq fe.l0 ∗ ptsToU64 (ptr + 8#64) dq fe.l1 ∗
  ptsToU64 (ptr + 16#64) dq fe.l2 ∗ ptsToU64 (ptr + 24#64) dq fe.l3 ∗
  ptsToU64 (ptr + 32#64) dq fe.l4

theorem ptsTo_fe51Bytes_eq (ptr : BitVec 64) (dq : Dfrac) (fe : Fe51) :
    ptsTo ptr dq (fe51Bytes fe) = fe51PtsTo ptr dq fe := by
  have hlen8 : ∀ v : BitVec 64, (Arm64.leBytes64 v).length = 8 := fun _ => by simp [Arm64.leBytes64]
  dsimp only [fe51Bytes, fe51PtsTo, ptsToU64]
  simp only [List.append_assoc]
  iterate 4 (rw [AtomSep.ptsTo_append (by simp [hlen8]), hlen8])
  simp only [BitVec.add_assoc]; rfl

/-- Unreduced natural-number evaluation $\sum_{i=0}^{4} l_i \cdot 2^{51 i}$ of `fe`. -/
@[expose] def fe51Val (fe : Fe51) : Nat :=
  fe.l0.toNat + fe.l1.toNat * 2 ^ 51 + fe.l2.toNat * 2 ^ 102 +
  fe.l3.toNat * 2 ^ 153 + fe.l4.toNat * 2 ^ 204

/-- Canonical mathematical projection of `fe` into $\mathbb{F}_{p_{25519}}$ (`0 .. p25519 - 1`). -/
@[expose] def fe51ToFp (fe : Fe51) : Nat := fe51Val fe % p25519

theorem fe51ToFp_lt (fe : Fe51) : fe51ToFp fe < p25519 := Nat.mod_lt _ p25519_pos

@[simp] theorem fe51ToFp_mod_p (fe : Fe51) : fe51ToFp fe % p25519 = fe51ToFp fe :=
  Nat.mod_eq_of_lt (fe51ToFp_lt fe)

/-- Tight limb invariant (`< 2^52`). -/
@[expose] def Fe51Tight (fe : Fe51) : Prop :=
  fe.l0.toNat < 2 ^ 52 ∧ fe.l1.toNat < 2 ^ 52 ∧ fe.l2.toNat < 2 ^ 52 ∧
  fe.l3.toNat < 2 ^ 52 ∧ fe.l4.toNat < 2 ^ 52

/-- Wide limb invariant (`< 2^54`). -/
@[expose] def Fe51Wide (fe : Fe51) : Prop :=
  fe.l0.toNat < 2 ^ 54 ∧ fe.l1.toNat < 2 ^ 54 ∧ fe.l2.toNat < 2 ^ 54 ∧
  fe.l3.toNat < 2 ^ 54 ∧ fe.l4.toNat < 2 ^ 54

theorem Fe51Tight.toWide {fe : Fe51} (h : Fe51Tight fe) : Fe51Wide fe := by
  rcases h with ⟨h0, h1, h2, h3, h4⟩
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

@[expose] def fe51Zero : Fe51 := ⟨0#64, 0#64, 0#64, 0#64, 0#64⟩
@[expose] def fe51One : Fe51 := ⟨1#64, 0#64, 0#64, 0#64, 0#64⟩
@[expose] def fe51SqrtM1 : Fe51 :=
  ⟨0x00061b274a0ea0b0#64, 0x0000d5a5fc8f189d#64, 0x0007ef5e9cbd0c60#64,
   0x00078595a6804c9e#64, 0x0002b8324804fc1d#64⟩

theorem fe51Zero_tight : Fe51Tight fe51Zero := by unfold Fe51Tight fe51Zero; decide
theorem fe51One_tight : Fe51Tight fe51One := by unfold Fe51Tight fe51One; decide
theorem fe51SqrtM1_tight : Fe51Tight fe51SqrtM1 := by unfold Fe51Tight fe51SqrtM1; decide

@[simp] theorem fe51ToFp_zero : fe51ToFp fe51Zero = 0 := by unfold fe51ToFp fe51Val fe51Zero; simp
@[simp] theorem fe51ToFp_one : fe51ToFp fe51One = 1 := by
  unfold fe51ToFp fe51Val fe51One p25519; decide +kernel
@[simp] theorem fe51ToFp_sqrtM1 : fe51ToFp fe51SqrtM1 = sqrtM1 := by
  unfold fe51ToFp fe51Val fe51SqrtM1 sqrtM1 p25519; decide +kernel

/-! ## 2. Fundamental Modular & Carry-Chain Lemmas ($2^{255} \equiv 19 \pmod{p_{25519}}$) -/

theorem bv64_and_mask51_toNat (x : BitVec 64) : (x &&& mask51).toNat = x.toNat % 2 ^ 51 := by
  rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod x.toNat 51

theorem bv64_ushr51_toNat (x : BitVec 64) : (x >>> 51).toNat = x.toNat / 2 ^ 51 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem two_pow_255_eq_p25519_add_19 : 2 ^ 255 = p25519 + 19 := by unfold p25519; omega

/-- Fold a radix-51 carry out of limb 4 (`c * 2^255 ≡ 19 * c (mod p25519)`). -/
theorem mod_p25519_fold_255 (low c : Nat) :
    (low + 19 * c) % p25519 = (low + c * 2 ^ 255) % p25519 := by
  have h255 : c * 2 ^ 255 = 19 * c + c * p25519 := by
    rw [two_pow_255_eq_p25519_add_19, Nat.mul_add, Nat.mul_comm c 19, Nat.add_comm]
  rw [h255, ← Nat.add_assoc, Nat.add_mul_mod_self_right]

/-- Pure weak reduction (`carry_4 -> limb_0 * 19`, `carry_{i} -> limb_{i+1}`). -/
@[expose] def fe51WeakReduce (d0 d1 d2 d3 d4 : BitVec 64) : Fe51 where
  l0 := (d0 &&& mask51) + (d4 >>> 51) * 19#64
  l1 := (d1 &&& mask51) + (d0 >>> 51)
  l2 := (d2 &&& mask51) + (d1 >>> 51)
  l3 := (d3 &&& mask51) + (d2 >>> 51)
  l4 := (d4 &&& mask51) + (d3 >>> 51)

private theorem weak_limb_toNat {a b : BitVec 64} (hb : b.toNat < 2 ^ 58) :
    ((a &&& mask51) + (b >>> 51)).toNat = a.toNat % 2 ^ 51 + b.toNat / 2 ^ 51 := by
  rw [BitVec.toNat_add, bv64_and_mask51_toNat, bv64_ushr51_toNat, Nat.mod_eq_of_lt (by omega)]

private theorem weak_limb0_toNat {a b : BitVec 64} (hb : b.toNat < 2 ^ 58) :
    ((a &&& mask51) + (b >>> 51) * 19#64).toNat = a.toNat % 2 ^ 51 + (b.toNat / 2 ^ 51) * 19 := by
  have hm : ((b >>> 51) * 19#64).toNat = (b.toNat / 2 ^ 51) * 19 := by
    rw [BitVec.toNat_mul, bv64_ushr51_toNat, show (19#64 : BitVec 64).toNat = 19 from rfl,
        Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_add, bv64_and_mask51_toNat, hm, Nat.mod_eq_of_lt (by omega)]

theorem fe51WeakReduce_props {d0 d1 d2 d3 d4 : BitVec 64}
    (h0 : d0.toNat < 2 ^ 58) (h1 : d1.toNat < 2 ^ 58)
    (h2 : d2.toNat < 2 ^ 58) (h3 : d3.toNat < 2 ^ 58) (h4 : d4.toNat < 2 ^ 58) :
    Fe51Tight (fe51WeakReduce d0 d1 d2 d3 d4) ∧
    fe51ToFp (fe51WeakReduce d0 d1 d2 d3 d4) =
      (d0.toNat + d1.toNat * 2 ^ 51 + d2.toNat * 2 ^ 102 +
        d3.toNat * 2 ^ 153 + d4.toNat * 2 ^ 204) % p25519 := by
  have hl0 := weak_limb0_toNat (a := d0) h4
  have hl1 := weak_limb_toNat (a := d1) h0; have hl2 := weak_limb_toNat (a := d2) h1
  have hl3 := weak_limb_toNat (a := d3) h2; have hl4 := weak_limb_toNat (a := d4) h3
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (dsimp only [fe51WeakReduce]; omega)
  unfold fe51ToFp fe51Val fe51WeakReduce; dsimp only []
  rw [hl0, hl1, hl2, hl3, hl4,
      show (d0.toNat % 2 ^ 51 + d4.toNat / 2 ^ 51 * 19) +
        (d1.toNat % 2 ^ 51 + d0.toNat / 2 ^ 51) * 2 ^ 51 +
        (d2.toNat % 2 ^ 51 + d1.toNat / 2 ^ 51) * 2 ^ 102 +
        (d3.toNat % 2 ^ 51 + d2.toNat / 2 ^ 51) * 2 ^ 153 +
        (d4.toNat % 2 ^ 51 + d3.toNat / 2 ^ 51) * 2 ^ 204 =
      (d0.toNat + d1.toNat * 2 ^ 51 + d2.toNat * 2 ^ 102 +
        d3.toNat * 2 ^ 153 + (d4.toNat % 2 ^ 51) * 2 ^ 204) + 19 * (d4.toNat / 2 ^ 51) by omega,
      mod_p25519_fold_255]
  congr 1; omega

/-- Unreduced limbwise addition `a + b`. -/
@[expose] def fe51Add (a b : Fe51) : Fe51 :=
  ⟨a.l0 + b.l0, a.l1 + b.l1, a.l2 + b.l2, a.l3 + b.l3, a.l4 + b.l4⟩

theorem fe51ToFp_fe51Add {a b : Fe51}
    (h0 : a.l0.toNat + b.l0.toNat < 2 ^ 64) (h1 : a.l1.toNat + b.l1.toNat < 2 ^ 64)
    (h2 : a.l2.toNat + b.l2.toNat < 2 ^ 64) (h3 : a.l3.toNat + b.l3.toNat < 2 ^ 64)
    (h4 : a.l4.toNat + b.l4.toNat < 2 ^ 64) :
    fe51ToFp (fe51Add a b) = fpAdd (fe51ToFp a) (fe51ToFp b) := by
  unfold fe51ToFp fe51Val fe51Add fpAdd; dsimp only []
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h0, BitVec.toNat_add, Nat.mod_eq_of_lt h1,
      BitVec.toNat_add, Nat.mod_eq_of_lt h2, BitVec.toNat_add, Nat.mod_eq_of_lt h3,
      BitVec.toNat_add, Nat.mod_eq_of_lt h4, ← Nat.add_mod]
  congr 1; omega

theorem fe51Add_wide_of_tight {a b : Fe51} (ha : Fe51Tight a) (hb : Fe51Tight b) :
    Fe51Wide (fe51Add a b) ∧ fe51ToFp (fe51Add a b) = fpAdd (fe51ToFp a) (fe51ToFp b) := by
  rcases ha with ⟨a0, a1, a2, a3, a4⟩; rcases hb with ⟨b0, b1, b2, b3, b4⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, fe51ToFp_fe51Add (by omega) (by omega) (by omega) (by omega) (by omega)⟩
  all_goals dsimp only [fe51Add]; rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega

/-- Weak-reduced negation `16 * p25519 - b`. -/
@[expose] def fe51Neg (b : Fe51) : Fe51 :=
  fe51WeakReduce
    (bias16_0 - b.l0) (bias16_k - b.l1) (bias16_k - b.l2) (bias16_k - b.l3) (bias16_k - b.l4)

/-- Weak-reduced subtraction `(a + 16 * p25519) - b`. -/
@[expose] def fe51Sub (a b : Fe51) : Fe51 :=
  fe51WeakReduce
    ((a.l0 + bias16_0) - b.l0) ((a.l1 + bias16_k) - b.l1)
    ((a.l2 + bias16_k) - b.l2) ((a.l3 + bias16_k) - b.l3) ((a.l4 + bias16_k) - b.l4)

private theorem sixteen_mul_sub_eq {V P : Nat} (hP : 0 < P) (hV : V < 15 * P) :
    16 * P - V = (P - V % P) + (15 - V / P) * P := by
  have hq : V / P < 15 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hV)
  have hdiv : (V / P) * P + V % P = V := by rw [Nat.mul_comm, Nat.div_add_mod]
  have hlt : V % P < P := Nat.mod_lt V hP
  have h15 : (15 - V / P) * P + (V / P) * P = 15 * P := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hq)]
  generalize V / P = q, V % P = r at hdiv hlt h15 ⊢; omega

private theorem bv_add_bias_sub_toNat {a c b : BitVec 64}
    (hadd : a.toNat + c.toNat < 2 ^ 64) (hle : b.toNat ≤ a.toNat + c.toNat) :
    ((a + c) - b).toNat = a.toNat + c.toNat - b.toNat := by
  have ha : (a + c).toNat = a.toNat + c.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt hadd]
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, ha]; exact hle), ha]

theorem fe51Sub_props {a b : Fe51} (ha : Fe51Wide a) (hb : Fe51Wide b) :
    Fe51Tight (fe51Sub a b) ∧ fe51ToFp (fe51Sub a b) = fpSub (fe51ToFp a) (fe51ToFp b) := by
  rcases ha with ⟨a0, a1, a2, a3, a4⟩; rcases hb with ⟨b0, b1, b2, b3, b4⟩
  have hb0_c : bias16_0.toNat = 36028797018963664 := rfl
  have hbk_c : bias16_k.toNat = 36028797018963952 := rfl
  have hd0 := bv_add_bias_sub_toNat (a := a.l0) (c := bias16_0) (b := b.l0) (by omega) (by omega)
  have hd1 := bv_add_bias_sub_toNat (a := a.l1) (c := bias16_k) (b := b.l1) (by omega) (by omega)
  have hd2 := bv_add_bias_sub_toNat (a := a.l2) (c := bias16_k) (b := b.l2) (by omega) (by omega)
  have hd3 := bv_add_bias_sub_toNat (a := a.l3) (c := bias16_k) (b := b.l3) (by omega) (by omega)
  have hd4 := bv_add_bias_sub_toNat (a := a.l4) (c := bias16_k) (b := b.l4) (by omega) (by omega)
  have hwr := fe51WeakReduce_props
    (d0 := (a.l0 + bias16_0) - b.l0) (d1 := (a.l1 + bias16_k) - b.l1)
    (d2 := (a.l2 + bias16_k) - b.l2) (d3 := (a.l3 + bias16_k) - b.l3)
    (d4 := (a.l4 + bias16_k) - b.l4) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨hwr.1, ?_⟩
  unfold fe51Sub; rw [hwr.2, hd0, hd1, hd2, hd3, hd4, hb0_c, hbk_c]
  have h16p : (a.l0.toNat + 36028797018963664 - b.l0.toNat) +
      (a.l1.toNat + 36028797018963952 - b.l1.toNat) * 2 ^ 51 +
      (a.l2.toNat + 36028797018963952 - b.l2.toNat) * 2 ^ 102 +
      (a.l3.toNat + 36028797018963952 - b.l3.toNat) * 2 ^ 153 +
      (a.l4.toNat + 36028797018963952 - b.l4.toNat) * 2 ^ 204 =
      fe51Val a + (16 * p25519 - fe51Val b) := by
    clear hwr; unfold p25519 fe51Val; omega
  have hval_lt : fe51Val b < 15 * p25519 := by clear hwr h16p; unfold fe51Val p25519; omega
  rw [h16p]; unfold fpSub fe51ToFp
  rw [sixteen_mul_sub_eq p25519_pos hval_lt, ← Nat.add_assoc, Nat.add_mul_mod_self_right,
      ← Nat.mod_add_mod, ← Nat.add_sub_assoc (Nat.le_of_lt (Nat.mod_lt _ p25519_pos)), Nat.mod_mod]

theorem fe51Neg_props {b : Fe51} (hb : Fe51Wide b) :
    Fe51Tight (fe51Neg b) ∧ fe51ToFp (fe51Neg b) = fpNeg (fe51ToFp b) := by
  have hsub : fe51Neg b = fe51Sub fe51Zero b := by
    unfold fe51Neg fe51Sub fe51Zero; simp only [BitVec.zero_add]
  have h := fe51Sub_props fe51Zero_tight.toWide hb
  rw [← hsub, fe51ToFp_zero] at h
  exact ⟨h.1, h.2.trans (by unfold fpSub fpNeg; simp [fe51ToFp_mod_p])⟩

/-! ## 3. Canonical Reduction & 32-Byte Bit-Packing (`FieldElement51::to_bytes`) -/

/-- Quotient carry `q4 = (val(r) + 19) >> 255` (`0` or `1`) in canonical reduction. -/
@[expose] def fe51Quot (r : Fe51) : BitVec 64 :=
  (r.l4 + ((r.l3 + ((r.l2 + ((r.l1 + ((r.l0 + 19#64) >>> 51)) >>> 51)) >>> 51)) >>> 51)) >>> 51

/-- Canonical 5×51-bit limbs from a weak-reduced `r`. -/
@[expose] def fe51CanonFromWeak (r : Fe51) : Fe51 :=
  let q4 := fe51Quot r
  let u0 := r.l0 + q4 * 19#64
  let u1 := r.l1 + (u0 >>> 51); let u2 := r.l2 + (u1 >>> 51)
  let u3 := r.l3 + (u2 >>> 51); let u4 := r.l4 + (u3 >>> 51)
  ⟨u0 &&& mask51, u1 &&& mask51, u2 &&& mask51, u3 &&& mask51, u4 &&& mask51⟩

/-- Canonical 5×51-bit reduced limbs produced by `FieldElement51::to_bytes` before byte packing. -/
@[expose] def fe51CanonLimbs (fe : Fe51) : Fe51 :=
  fe51CanonFromWeak (fe51WeakReduce fe.l0 fe.l1 fe.l2 fe.l3 fe.l4)

private theorem iter_div_51_step (a b k : Nat) (hk : 2 ^ k * 2 ^ 51 = 2 ^ (k + 51)) :
    (a + b / 2 ^ k) / 2 ^ 51 = (a * 2 ^ k + b) / 2 ^ (k + 51) := by
  rw [← hk, ← Nat.div_div_eq_div_mul, Nat.add_comm (a * 2 ^ k) b,
    Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), Nat.add_comm (b / 2 ^ k) a]

private theorem step_ushr51_div {x y : BitVec 64} {N k : Nat}
    (hx : x.toNat < 2 ^ 52) (hy : y.toNat = N / 2 ^ k) (hy_lt : N / 2 ^ k < 4)
    (hk : 2 ^ k * 2 ^ 51 = 2 ^ (k + 51)) :
    ((x + y) >>> 51).toNat = (x.toNat * 2 ^ k + N) / 2 ^ (k + 51) := by
  rw [bv64_ushr51_toNat, BitVec.toNat_add, Nat.mod_eq_of_lt (by rw [hy]; omega), hy,
      iter_div_51_step _ _ k hk]

private theorem fe51Quot_toNat {r : Fe51}
    (hr0 : r.l0.toNat < 2 ^ 51 + 152) (hr1 : r.l1.toNat < 2 ^ 51 + 8)
    (hr2 : r.l2.toNat < 2 ^ 51 + 8) (hr3 : r.l3.toNat < 2 ^ 51 + 8)
    (hr4 : r.l4.toNat < 2 ^ 51 + 8) :
    (fe51Quot r).toNat = (fe51Val r + 19) / 2 ^ 255 := by
  unfold fe51Quot
  have hq0 : ((r.l0 + 19#64) >>> 51).toNat = (r.l0.toNat + 19) / 2 ^ 51 := by
    rw [bv64_ushr51_toNat, BitVec.toNat_add,
        Nat.mod_eq_of_lt (by change r.l0.toNat + 19 < 2 ^ 64; omega)]; rfl
  have hq1 := step_ushr51_div (x := r.l1) (by omega) hq0 (Nat.div_lt_of_lt_mul (by omega))
    (Nat.pow_add 2 51 51).symm
  have hq2 := step_ushr51_div (x := r.l2) (by omega) hq1 (Nat.div_lt_of_lt_mul (by omega))
    (Nat.pow_add 2 102 51).symm
  have hq3 := step_ushr51_div (x := r.l3) (by omega) hq2 (Nat.div_lt_of_lt_mul (by omega))
    (Nat.pow_add 2 153 51).symm
  have hq4 := step_ushr51_div (x := r.l4) (by omega) hq3 (Nat.div_lt_of_lt_mul (by omega))
    (Nat.pow_add 2 204 51).symm
  rw [hq4]; congr 1; unfold fe51Val; omega

private theorem canon_carry_step {rl prev : BitVec 64}
    (hrl : rl.toNat < 2 ^ 51 + 8) (hp : prev.toNat < 2 ^ 52) :
    (rl + (prev >>> 51)).toNat = rl.toNat + prev.toNat / 2 ^ 51 ∧
    (rl + (prev >>> 51)).toNat < 2 ^ 52 := by
  have hs : prev.toNat / 2 ^ 51 < 2 := Nat.div_lt_of_lt_mul (by omega)
  have heq : (rl + (prev >>> 51)).toNat = rl.toNat + prev.toNat / 2 ^ 51 := by
    rw [BitVec.toNat_add, bv64_ushr51_toNat, Nat.mod_eq_of_lt (by omega)]
  exact ⟨heq, by omega⟩

theorem fe51CanonFromWeak_spec (r : Fe51)
    (hr0 : r.l0.toNat < 2 ^ 51 + 152) (hr1 : r.l1.toNat < 2 ^ 51 + 8)
    (hr2 : r.l2.toNat < 2 ^ 51 + 8) (hr3 : r.l3.toNat < 2 ^ 51 + 8)
    (hr4 : r.l4.toNat < 2 ^ 51 + 8) :
    let c := fe51CanonFromWeak r
    c.l0.toNat < 2 ^ 51 ∧ c.l1.toNat < 2 ^ 51 ∧ c.l2.toNat < 2 ^ 51 ∧
    c.l3.toNat < 2 ^ 51 ∧ c.l4.toNat < 2 ^ 51 ∧ fe51Val c = fe51ToFp r := by
  dsimp only [fe51CanonFromWeak]
  generalize hq4_e : fe51Quot r = q4
  generalize hu0_e : r.l0 + q4 * 19#64 = u0
  generalize hu1_e : r.l1 + (u0 >>> 51) = u1
  generalize hu2_e : r.l2 + (u1 >>> 51) = u2
  generalize hu3_e : r.l3 + (u2 >>> 51) = u3
  generalize hu4_e : r.l4 + (u3 >>> 51) = u4
  have hq4 : q4.toNat = (fe51Val r + 19) / 2 ^ 255 := hq4_e ▸ fe51Quot_toNat hr0 hr1 hr2 hr3 hr4
  have hpos51 := Nat.two_pow_pos 51
  have hr_val_lt : fe51Val r + 38 < 2 * 2 ^ 255 := by clear hq4; unfold fe51Val; omega
  have hq4_cases : (q4.toNat = 0 ∧ fe51Val r < p25519) ∨
      (q4.toNat = 1 ∧ p25519 ≤ fe51Val r ∧ fe51Val r - p25519 < p25519) := by
    have ha (V P two255 : Nat) (hp : P + 19 = two255) (hV : V + 38 < 2 * two255) :
        (V + 19 < two255 → V < P) ∧
        (¬(V + 19 < two255) → V + 19 - two255 < two255 ∧
          V + 19 = (V + 19 - two255) + 1 * two255 ∧ P ≤ V ∧ V - P < P) := by omega
    obtain ⟨ha0, ha1⟩ := ha (fe51Val r) p25519 (2 ^ 255) two_pow_255_eq_p25519_add_19.symm hr_val_lt
    by_cases hlt : fe51Val r + 19 < 2 ^ 255
    · exact Or.inl ⟨by rw [hq4, Nat.div_eq_of_lt hlt], ha0 hlt⟩
    · obtain ⟨hsub_lt, heq, hge, hvp_lt⟩ := ha1 hlt
      exact Or.inr ⟨by rw [hq4, heq, Nat.add_mul_div_right _ _ (Nat.two_pow_pos 255),
        Nat.div_eq_of_lt hsub_lt], hge, hvp_lt⟩
  have hq4_le : q4.toNat ≤ 1 := by clear hq4; rcases hq4_cases with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have hu0 : u0.toNat = r.l0.toNat + q4.toNat * 19 := by
    clear hq4 hq4_cases hr_val_lt
    have hm : (q4 * 19#64).toNat = q4.toNat * 19 := by
      rw [BitVec.toNat_mul, show (19#64 : BitVec 64).toNat = 19 from rfl, Nat.mod_eq_of_lt (by omega)]
    rw [← hu0_e, BitVec.toNat_add, hm, Nat.mod_eq_of_lt (by omega)]
  have hu0_lt : u0.toNat < 2 ^ 52 := by clear hq4 hq4_cases hr_val_lt; omega
  have ⟨hu1, hu1_lt⟩ := hu1_e ▸ canon_carry_step hr1 hu0_lt
  have ⟨hu2, hu2_lt⟩ := hu2_e ▸ canon_carry_step hr2 hu1_lt
  have ⟨hu3, hu3_lt⟩ := hu3_e ▸ canon_carry_step hr3 hu2_lt
  have ⟨hu4, _⟩ := hu4_e ▸ canon_carry_step hr4 hu3_lt
  clear hq4_e hu0_e hu1_e hu2_e hu3_e hu4_e
  have hu4_div : u4.toNat / 2 ^ 51 = (fe51Val r + q4.toNat * 19) / 2 ^ 255 := by
    rw [hu4, hu3, hu2, hu1, hu0,
        iter_div_51_step r.l1.toNat _ 51 (Nat.pow_add 2 51 51).symm,
        iter_div_51_step r.l2.toNat _ 102 (Nat.pow_add 2 102 51).symm,
        iter_div_51_step r.l3.toNat _ 153 (Nat.pow_add 2 153 51).symm,
        iter_div_51_step r.l4.toNat _ 204 (Nat.pow_add 2 204 51).symm]
    congr 1; clear hq4 hq4_cases hr_val_lt hu0 hu1 hu2 hu3 hu4; unfold fe51Val; omega
  have hcarry_alg (a0 a1 a2 a3 a4 q m0 m1 m2 m3 m4 c0 c1 c2 c3 c4 : Nat)
      (d0 : m0 + c0 * 2 ^ 51 = a0 + q * 19) (d1 : m1 + c1 * 2 ^ 51 = a1 + c0)
      (d2 : m2 + c2 * 2 ^ 51 = a2 + c1) (d3 : m3 + c3 * 2 ^ 51 = a3 + c2)
      (d4 : m4 + c4 * 2 ^ 51 = a4 + c3) :
      m0 + m1 * 2 ^ 51 + m2 * 2 ^ 102 + m3 * 2 ^ 153 + m4 * 2 ^ 204 + c4 * 2 ^ 255 =
        (a0 + a1 * 2 ^ 51 + a2 * 2 ^ 102 + a3 * 2 ^ 153 + a4 * 2 ^ 204) + q * 19 := by omega
  have hdm (x : Nat) : x % 2 ^ 51 + (x / 2 ^ 51) * 2 ^ 51 = x := by rw [Nat.mul_comm, Nat.mod_add_div]
  have hcarry_id :
      (u0.toNat % 2 ^ 51) + (u1.toNat % 2 ^ 51) * 2 ^ 51 + (u2.toNat % 2 ^ 51) * 2 ^ 102 +
        (u3.toNat % 2 ^ 51) * 2 ^ 153 + (u4.toNat % 2 ^ 51) * 2 ^ 204 +
        (u4.toNat / 2 ^ 51) * 2 ^ 255 = fe51Val r + q4.toNat * 19 :=
    hcarry_alg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      ((hdm u0.toNat).trans hu0) ((hdm u1.toNat).trans hu1) ((hdm u2.toNat).trans hu2)
      ((hdm u3.toNat).trans hu3) ((hdm u4.toNat).trans hu4)
  have hlt51 (x : BitVec 64) : (x &&& mask51).toNat < 2 ^ 51 := by
    rw [bv64_and_mask51_toNat]; exact Nat.mod_lt _ hpos51
  refine ⟨hlt51 u0, hlt51 u1, hlt51 u2, hlt51 u3, hlt51 u4, ?_⟩
  unfold fe51Val fe51ToFp; dsimp only []
  rw [bv64_and_mask51_toNat u0, bv64_and_mask51_toNat u1, bv64_and_mask51_toNat u2,
      bv64_and_mask51_toNat u3, bv64_and_mask51_toNat u4]
  have hfin0 (lhs v : Nat) (hlt : v < p25519) (hid : lhs + 0 * 2 ^ 255 = v + 0 * 19) :
      lhs = v % p25519 := by rw [Nat.mod_eq_of_lt hlt]; omega
  have hfin1 (lhs v : Nat) (hge : p25519 ≤ v) (hsub : v - p25519 < p25519)
      (hid : lhs + 1 * 2 ^ 255 = v + 1 * 19) : lhs = v % p25519 := by
    have hp : p25519 = 2 ^ 255 - 19 := rfl
    rw [show v = (v - p25519) + 1 * p25519 by omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsub]
    omega
  rcases hq4_cases with ⟨hq4_0, hr_lt_p⟩ | ⟨hq4_1, hr_ge_p, hr_sub_lt⟩
  · have hu4_0 : u4.toNat / 2 ^ 51 = 0 := by
      rw [hu4_div, hq4_0, Nat.zero_mul, Nat.add_zero]
      exact Nat.div_eq_of_lt (Nat.lt_trans hr_lt_p (by unfold p25519; omega))
    rw [hu4_0, hq4_0] at hcarry_id; exact hfin0 _ _ hr_lt_p hcarry_id
  · have hu4_1 : u4.toNat / 2 ^ 51 = 1 := by rw [hu4_div, hq4_1, Nat.one_mul, ← hq4, hq4_1]
    rw [hu4_1, hq4_1] at hcarry_id; exact hfin1 _ _ hr_ge_p hr_sub_lt hcarry_id

/-- Under `Fe51Wide fe` (`< 2^54`), `fe51CanonLimbs fe` produces the unique canonical radix-51
    limbs (`< 2^51`) whose value equals `fe51ToFp fe` (`fe51Val fe % p25519`). -/
theorem fe51CanonLimbs_spec {fe : Fe51} (hw : Fe51Wide fe) :
    let c := fe51CanonLimbs fe
    c.l0.toNat < 2 ^ 51 ∧ c.l1.toNat < 2 ^ 51 ∧ c.l2.toNat < 2 ^ 51 ∧
    c.l3.toNat < 2 ^ 51 ∧ c.l4.toNat < 2 ^ 51 ∧ fe51Val c = fe51ToFp fe := by
  rcases hw with ⟨hw0, hw1, hw2, hw3, hw4⟩
  have hfp : fe51ToFp (fe51WeakReduce fe.l0 fe.l1 fe.l2 fe.l3 fe.l4) = fe51ToFp fe :=
    (fe51WeakReduce_props (by omega) (by omega) (by omega) (by omega) (by omega)).2
  have hl0 := weak_limb0_toNat (a := fe.l0) (by omega : fe.l4.toNat < 2 ^ 58)
  have hl1 := weak_limb_toNat (a := fe.l1) (by omega : fe.l0.toNat < 2 ^ 58)
  have hl2 := weak_limb_toNat (a := fe.l2) (by omega : fe.l1.toNat < 2 ^ 58)
  have hl3 := weak_limb_toNat (a := fe.l3) (by omega : fe.l2.toNat < 2 ^ 58)
  have hl4 := weak_limb_toNat (a := fe.l4) (by omega : fe.l3.toNat < 2 ^ 58)
  have hspec := fe51CanonFromWeak_spec (fe51WeakReduce fe.l0 fe.l1 fe.l2 fe.l3 fe.l4)
    (by dsimp only [fe51WeakReduce]; omega) (by dsimp only [fe51WeakReduce]; omega)
    (by dsimp only [fe51WeakReduce]; omega) (by dsimp only [fe51WeakReduce]; omega)
    (by dsimp only [fe51WeakReduce]; omega)
  dsimp only [fe51CanonLimbs] at hspec ⊢; rw [← hfp]; exact hspec

/-- Exact 32-byte bit-packing gadget of `FieldElement51::to_bytes` from five `< 2^51` limbs. -/
@[expose] def packLimbs51ToBytes32 (c : Fe51) : List (BitVec 8) :=
  [ c.l0.truncate 8, (c.l0 >>> 8).truncate 8, (c.l0 >>> 16).truncate 8, (c.l0 >>> 24).truncate 8,
    (c.l0 >>> 32).truncate 8, (c.l0 >>> 40).truncate 8, ((c.l0 >>> 48) ||| (c.l1 <<< 3)).truncate 8,
    (c.l1 >>> 5).truncate 8, (c.l1 >>> 13).truncate 8, (c.l1 >>> 21).truncate 8,
    (c.l1 >>> 29).truncate 8, (c.l1 >>> 37).truncate 8, ((c.l1 >>> 45) ||| (c.l2 <<< 6)).truncate 8,
    (c.l2 >>> 2).truncate 8, (c.l2 >>> 10).truncate 8, (c.l2 >>> 18).truncate 8,
    (c.l2 >>> 26).truncate 8, (c.l2 >>> 34).truncate 8, (c.l2 >>> 42).truncate 8,
    ((c.l2 >>> 50) ||| (c.l3 <<< 1)).truncate 8, (c.l3 >>> 7).truncate 8, (c.l3 >>> 15).truncate 8,
    (c.l3 >>> 23).truncate 8, (c.l3 >>> 31).truncate 8, (c.l3 >>> 39).truncate 8,
    ((c.l3 >>> 47) ||| (c.l4 <<< 4)).truncate 8, (c.l4 >>> 4).truncate 8, (c.l4 >>> 12).truncate 8,
    (c.l4 >>> 20).truncate 8, (c.l4 >>> 28).truncate 8, (c.l4 >>> 36).truncate 8,
    (c.l4 >>> 44).truncate 8 ]

@[simp] theorem length_packLimbs51ToBytes32 (c : Fe51) : (packLimbs51ToBytes32 c).length = 32 := rfl

private theorem add_mul_two_pow_testBit {a b k : Nat} (ha : a < 2 ^ k) (i : Nat) :
    (a + b * 2 ^ k).testBit i = if i < k then a.testBit i else b.testBit (i - k) := by
  by_cases hi : i < k
  · simp only [hi, ↓reduceIte]
    have hmod : (a + b * 2 ^ k) % 2 ^ k = a := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
    have h := congrArg (fun x => x.testBit i) hmod.symm
    rw [Nat.testBit_mod_two_pow] at h
    simpa [hi] using h.symm
  · simp only [hi, ↓reduceIte]
    have hdiv : (a + b * 2 ^ k) / 2 ^ k = b := by
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt ha, Nat.zero_add]
    calc (a + b * 2 ^ k).testBit i
      _ = (a + b * 2 ^ k).testBit ((i - k) + k) := by rw [Nat.sub_add_cancel (Nat.le_of_not_lt hi)]
      _ = ((a + b * 2 ^ k) / 2 ^ k).testBit (i - k) := (Nat.testBit_div_two_pow ..).symm
      _ = b.testBit (i - k) := by rw [hdiv]

theorem fe51Val_testBit_of_lt51 {c : Fe51}
    (h0 : c.l0.toNat < 2 ^ 51) (h1 : c.l1.toNat < 2 ^ 51) (h2 : c.l2.toNat < 2 ^ 51)
    (h3 : c.l3.toNat < 2 ^ 51) (h4 : c.l4.toNat < 2 ^ 51) (i : Nat) :
    (fe51Val c).testBit i =
      if i < 51 then c.l0.toNat.testBit i
      else if i < 102 then c.l1.toNat.testBit (i - 51)
      else if i < 153 then c.l2.toNat.testBit (i - 102)
      else if i < 204 then c.l3.toNat.testBit (i - 153)
      else if i < 255 then c.l4.toNat.testBit (i - 204)
      else false := by
  have heq : fe51Val c =
      c.l0.toNat + (c.l1.toNat + (c.l2.toNat + (c.l3.toNat + c.l4.toNat * 2 ^ 51) * 2 ^ 51) * 2 ^ 51) * 2 ^ 51 := by
    unfold fe51Val
    simp only [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add, Nat.add_assoc]
  rw [heq, add_mul_two_pow_testBit h0]
  by_cases hi51 : i < 51
  · simp [hi51]
  · simp only [hi51, ↓reduceIte]; rw [add_mul_two_pow_testBit h1]
    by_cases hi102 : i < 102
    · simp [hi102, show i - 51 < 51 by omega]
    · simp only [hi102, show ¬(i - 51 < 51) by omega, ↓reduceIte, show i - 51 - 51 = i - 102 by omega]
      rw [add_mul_two_pow_testBit h2]
      by_cases hi153 : i < 153
      · simp [hi153, show i - 102 < 51 by omega]
      · simp only [hi153, show ¬(i - 102 < 51) by omega, ↓reduceIte, show i - 102 - 51 = i - 153 by omega]
        rw [add_mul_two_pow_testBit h3]
        by_cases hi204 : i < 204
        · simp [hi204, show i - 153 < 51 by omega]
        · simp only [hi204, show ¬(i - 153 < 51) by omega, ↓reduceIte, show i - 153 - 51 = i - 204 by omega]
          by_cases hi255 : i < 255
          · simp [hi255]
          · simp only [hi255, ↓reduceIte]
            exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h4 (Nat.pow_le_pow_right (by omega) (by omega)))

private theorem bv_getLsbD_eq_testBit {w : Nat} (x : BitVec w) (i : Nat) :
    x.getLsbD i = x.toNat.testBit i := rfl

private theorem list_cons_congr {α : Type} {a a' : α} {xs xs' : List α}
    (h1 : a = a') (h2 : xs = xs') : a :: xs = a' :: xs' := by subst h1 h2; rfl

private theorem ofNat8_div_256_pow_getLsbD (n j b : Nat) (hb : b < 8) :
    (BitVec.ofNat 8 ((n / 256 ^ j) % 256)).getLsbD b = n.testBit (8 * j + b) := by
  rw [BitVec.getLsbD_ofNat]
  simp only [hb, decide_true, Bool.true_and, show (256 : Nat) = 2 ^ 8 by decide,
    Nat.testBit_mod_two_pow, ← Nat.pow_mul, Nat.testBit_div_two_pow, Nat.add_comm]

private theorem bv8_shift_eq_byte {x : BitVec 64} {n : Nat} (s j : Nat)
    (htb : ∀ b : Nat, b < 8 → x.toNat.testBit (s + b) = n.testBit (8 * j + b)) :
    (x >>> s).truncate 8 = BitVec.ofNat 8 ((n / 256 ^ j) % 256) := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  rw [ofNat8_div_256_pow_getLsbD n j b hb, BitVec.truncate_eq_setWidth,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  simp only [hb, decide_true, Bool.true_and, bv_getLsbD_eq_testBit]; exact htb b hb

private theorem bv8_seam_eq_byte {x y : BitVec 64} {n : Nat} (s k j : Nat)
    (hk : k = 51 - s) (hx : x.toNat < 2 ^ 51)
    (htbx : ∀ b : Nat, b < k → x.toNat.testBit (s + b) = n.testBit (8 * j + b))
    (htby : ∀ b : Nat, k ≤ b → b < 8 → y.toNat.testBit (b - k) = n.testBit (8 * j + b)) :
    ((x >>> s) ||| (y <<< k)).truncate 8 = BitVec.ofNat 8 ((n / 256 ^ j) % 256) := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  rw [ofNat8_div_256_pow_getLsbD n j b hb, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
  simp only [hb, show b < 64 by omega, decide_true, Bool.true_and, bv_getLsbD_eq_testBit]
  by_cases hbk : b < k
  · simp only [hbk, decide_true, Bool.not_true, Bool.false_and, Bool.or_false]; exact htbx b hbk
  · have hx0 : x.toNat.testBit (s + b) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hbk, decide_false, Bool.not_false, Bool.true_and, hx0, Bool.false_or]
    exact htby b (by omega) hb

local macro "pack_b " s:num j:num h:ident : tactic =>
  `(tactic| refine list_cons_congr (bv8_shift_eq_byte $s $j fun b hb => $h ($s + b) (8 * $j + b) (by omega) (by omega)) ?_)

local macro "pack_s " s:num k:num j:num hl:ident h1:ident h2:ident : tactic =>
  `(tactic| refine list_cons_congr (bv8_seam_eq_byte $s $k $j rfl $hl
    (fun b hb => $h1 ($s + b) (8 * $j + b) (by omega) (by omega))
    (fun b hkb hb => $h2 (b - $k) (8 * $j + b) (by omega) (by omega))) ?_)

/-- When all 5 limbs of `c` are `< 2^51`, `packLimbs51ToBytes32 c` equals `natToLeBytes 32 (fe51Val c)`. -/
theorem packLimbs51ToBytes32_eq_natToLeBytes {c : Fe51}
    (h0 : c.l0.toNat < 2 ^ 51) (h1 : c.l1.toNat < 2 ^ 51)
    (h2 : c.l2.toNat < 2 ^ 51) (h3 : c.l3.toNat < 2 ^ 51) (h4 : c.l4.toNat < 2 ^ 51) :
    packLimbs51ToBytes32 c = natToLeBytes 32 (fe51Val c) := by
  have htb := fe51Val_testBit_of_lt51 h0 h1 h2 h3 h4
  have htb0 (k i : Nat) (hk : k < 51) (heq : k = i) : c.l0.toNat.testBit k = (fe51Val c).testBit i := by
    subst heq; rw [htb]; simp only [hk, ↓reduceIte]
  have htb1 (k i : Nat) (hk : k < 51) (heq : 51 + k = i) : c.l1.toNat.testBit k = (fe51Val c).testBit i := by
    subst heq; rw [htb]; simp only [show ¬(51 + k < 51) by omega, show 51 + k < 102 by omega, ↓reduceIte, Nat.add_sub_cancel_left]
  have htb2 (k i : Nat) (hk : k < 51) (heq : 102 + k = i) : c.l2.toNat.testBit k = (fe51Val c).testBit i := by
    subst heq; rw [htb]; simp only [show ¬(102 + k < 51) by omega, show ¬(102 + k < 102) by omega,
      show 102 + k < 153 by omega, ↓reduceIte, Nat.add_sub_cancel_left]
  have htb3 (k i : Nat) (hk : k < 51) (heq : 153 + k = i) : c.l3.toNat.testBit k = (fe51Val c).testBit i := by
    subst heq; rw [htb]; simp only [show ¬(153 + k < 51) by omega, show ¬(153 + k < 102) by omega,
      show ¬(153 + k < 153) by omega, show 153 + k < 204 by omega, ↓reduceIte, Nat.add_sub_cancel_left]
  have htb4 (k i : Nat) (hk : k < 51) (heq : 204 + k = i) : c.l4.toNat.testBit k = (fe51Val c).testBit i := by
    subst heq; rw [htb]; simp only [show ¬(204 + k < 51) by omega, show ¬(204 + k < 102) by omega,
      show ¬(204 + k < 153) by omega, show ¬(204 + k < 204) by omega, show 204 + k < 255 by omega,
      ↓reduceIte, Nat.add_sub_cancel_left]
  unfold packLimbs51ToBytes32
  change _ = (List.range 32).map (fun i => BitVec.ofNat 8 ((fe51Val c / 256 ^ i) % 256))
  dsimp only [List.range, List.range.loop, List.map]
  rw [show c.l0.truncate 8 = (c.l0 >>> 0).truncate 8 by simp]
  pack_b 0 0 htb0; pack_b 8 1 htb0; pack_b 16 2 htb0; pack_b 24 3 htb0; pack_b 32 4 htb0; pack_b 40 5 htb0
  pack_s 48 3 6 h0 htb0 htb1
  pack_b 5 7 htb1; pack_b 13 8 htb1; pack_b 21 9 htb1; pack_b 29 10 htb1; pack_b 37 11 htb1
  pack_s 45 6 12 h1 htb1 htb2
  pack_b 2 13 htb2; pack_b 10 14 htb2; pack_b 18 15 htb2; pack_b 26 16 htb2; pack_b 34 17 htb2; pack_b 42 18 htb2
  pack_s 50 1 19 h2 htb2 htb3
  pack_b 7 20 htb3; pack_b 15 21 htb3; pack_b 23 22 htb3; pack_b 31 23 htb3; pack_b 39 24 htb3
  pack_s 47 4 25 h3 htb3 htb4
  pack_b 4 26 htb4; pack_b 12 27 htb4; pack_b 20 28 htb4; pack_b 28 29 htb4; pack_b 36 30 htb4
  exact list_cons_congr (bv8_shift_eq_byte 44 31 fun b hb => by
    by_cases hb7 : b < 7
    · exact htb4 (44 + b) (8 * 31 + b) (by omega) (by omega)
    · have : b = 7 := by omega
      subst this; rw [htb]
      simp only [show ¬(8 * 31 + 7 < 51) by omega, show ¬(8 * 31 + 7 < 102) by omega,
        show ¬(8 * 31 + 7 < 153) by omega, show ¬(8 * 31 + 7 < 204) by omega,
        show ¬(8 * 31 + 7 < 255) by omega, ↓reduceIte]
      exact Nat.testBit_lt_two_pow h4) rfl

/-- Pure canonical 32-byte encoding of `fe` (`FieldElement51::to_bytes`). -/
@[expose] def fe51ToBytesPure (fe : Fe51) : List (BitVec 8) := packLimbs51ToBytes32 (fe51CanonLimbs fe)

@[simp] theorem length_fe51ToBytesPure (fe : Fe51) : (fe51ToBytesPure fe).length = 32 := rfl

theorem fe51ToBytesPure_eq_natToLeBytes {fe : Fe51} (hw : Fe51Wide fe) :
    fe51ToBytesPure fe = natToLeBytes 32 (fe51ToFp fe) := by
  rcases fe51CanonLimbs_spec hw with ⟨h0, h1, h2, h3, h4, hval⟩
  unfold fe51ToBytesPure; rw [packLimbs51ToBytes32_eq_natToLeBytes h0 h1 h2 h3 h4, hval]

/-! ## 4. 32-Byte Deserialization (`FieldElement51::from_bytes`) -/

/-- Exact 5-limb unpacking of `FieldElement51::from_bytes` from a 32-byte little-endian buffer. -/
@[expose] def fe51FromBytes (bs : List (BitVec 8)) : Fe51 where
  l0 := Arm64.word64OfBytesLE bs 0 &&& mask51
  l1 := (Arm64.word64OfBytesLE bs 6 >>> 3) &&& mask51
  l2 := (Arm64.word64OfBytesLE bs 12 >>> 6) &&& mask51
  l3 := (Arm64.word64OfBytesLE bs 19 >>> 1) &&& mask51
  l4 := (Arm64.word64OfBytesLE bs 24 >>> 12) &&& mask51

theorem fe51FromBytes_tight (bs : List (BitVec 8)) : Fe51Tight (fe51FromBytes bs) := by
  have hlt52 : (2 ^ 51 : Nat) < 2 ^ 52 := Nat.pow_lt_pow_right (by omega) (by omega)
  unfold Fe51Tight fe51FromBytes; dsimp only []
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals rw [bv64_and_mask51_toNat]; exact Nat.lt_trans (Nat.mod_lt _ (Nat.two_pow_pos 51)) hlt52

private theorem getElem_toNat_eq_div_mod {bs : List (BitVec 8)} (i : Nat) (hi : i < bs.length) :
    (bs[i]'hi).toNat = (leBytesToNat bs / 256 ^ i) % 256 := by
  induction bs generalizing i with
  | nil => contradiction
  | cons b bs ih =>
    have hb := b.isLt
    cases i with
    | zero => change b.toNat = ((leBytesToNat bs * 256 + b.toNat) / 1) % 256; omega
    | succ j =>
      simp only [List.getElem_cons_succ, ih j (Nat.lt_of_succ_lt_succ hi), Nat.pow_succ']
      change (leBytesToNat bs / 256 ^ j) % 256 =
        ((leBytesToNat bs * 256 + b.toNat) / (256 * 256 ^ j)) % 256
      rw [← Nat.div_div_eq_div_mul, show (leBytesToNat bs * 256 + b.toNat) / 256 = leBytesToNat bs by omega]

private theorem word32OfBytesLE_getLsbD (bs : List (BitVec 8)) (off i : Nat) :
    (Arm64.word32OfBytesLE bs off).getLsbD i =
      if i < 8 then (bs.getD off 0#8).getLsbD i
      else if i < 16 then (bs.getD (off + 1) 0#8).getLsbD (i - 8)
      else if i < 24 then (bs.getD (off + 2) 0#8).getLsbD (i - 16)
      else (bs.getD (off + 3) 0#8).getLsbD (i - 24) := by
  unfold Arm64.word32OfBytesLE
  rw [BitVec.getLsbD_append, BitVec.getLsbD_append, BitVec.getLsbD_append]
  by_cases h8 : i < 8
  · simp [h8]
  · by_cases h16 : i < 16
    · simp [h8, h16, show i - 8 < 8 by omega]
    · by_cases h24 : i < 24
      · simp [h8, h16, h24, show ¬(i - 8 < 8) by omega, show i - 8 - 8 = i - 16 by omega,
          show i - 16 < 8 by omega]
      · simp [h8, h16, h24, show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega,
          show i - 8 - 8 - 8 = i - 24 by omega]

private theorem word32OfBytesLE_getLsbD_div (bs : List (BitVec 8)) (off i : Nat) (hi : i < 32) :
    (Arm64.word32OfBytesLE bs off).getLsbD i = (bs.getD (off + i / 8) 0#8).getLsbD (i % 8) := by
  rw [word32OfBytesLE_getLsbD]
  by_cases h8 : i < 8
  · simp [h8, show i / 8 = 0 by omega, show i % 8 = i by omega]
  · by_cases h16 : i < 16
    · simp [h8, h16, show i / 8 = 1 by omega, show i % 8 = i - 8 by omega]
    · by_cases h24 : i < 24
      · simp [h8, h16, h24, show i / 8 = 2 by omega, show i % 8 = i - 16 by omega]
      · simp [h8, h16, h24, show i / 8 = 3 by omega, show i % 8 = i - 24 by omega]

theorem word64OfBytesLE_testBit_of_lt64 {bs : List (BitVec 8)} (off i : Nat)
    (hoff : off + 8 ≤ bs.length) (hi : i < 64) :
    (Arm64.word64OfBytesLE bs off).toNat.testBit i = (leBytesToNat bs).testBit (8 * off + i) := by
  have hlt : off + i / 8 < bs.length := by omega
  have hbyte : (bs.getD (off + i / 8) 0#8).toNat = (leBytesToNat bs / 256 ^ (off + i / 8)) % 256 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
        getElem_toNat_eq_div_mod _ hlt]
  have hpow_b : (256 : Nat) ^ (off + i / 8) = 2 ^ (8 * off + 8 * (i / 8)) := by
    rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]; congr 1; omega
  have htb_byte : ((bs.getD (off + i / 8) 0#8).toNat).testBit (i % 8) =
      (leBytesToNat bs).testBit (8 * off + i) := by
    rw [hbyte, hpow_b, show (256 : Nat) = 2 ^ 8 by decide, Nat.testBit_mod_two_pow]
    simp only [show i % 8 < 8 by omega, decide_true, Bool.true_and, Nat.testBit_div_two_pow]
    congr 1; omega
  rw [← htb_byte, ← bv_getLsbD_eq_testBit, ← bv_getLsbD_eq_testBit]
  unfold Arm64.word64OfBytesLE
  rw [BitVec.getLsbD_append]
  by_cases h32 : i < 32
  · simp only [h32, ↓reduceIte]
    exact word32OfBytesLE_getLsbD_div bs off i h32
  · simp only [h32, ↓reduceIte]
    rw [word32OfBytesLE_getLsbD_div bs (off + 4) (i - 32) (by omega)]
    rw [show off + 4 + (i - 32) / 8 = off + i / 8 by omega, show (i - 32) % 8 = i % 8 by omega]

private theorem fromBytes_limb_tb {bs : List (BitVec 8)} (hlen : bs.length = 32)
    (off s base i : Nat) (hoff : off + 8 ≤ 32) (hk : i - base < 51) (hs : i - base + s < 64)
    (hbit : 8 * off + (i - base + s) = i) :
    ((Arm64.word64OfBytesLE bs off >>> s) &&& mask51).toNat.testBit (i - base) =
      (leBytesToNat bs).testBit i := by
  simp only [bv64_and_mask51_toNat, Nat.testBit_mod_two_pow, hk, decide_true, Bool.true_and,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.testBit_div_two_pow]
  rw [word64OfBytesLE_testBit_of_lt64 off (i - base + s) (by omega) hs, hbit]

/-- `fe51Val (fe51FromBytes bs)` equals the low 255 bits of `bs` (`leBytesToNat bs % 2^255`). -/
theorem fe51Val_fe51FromBytes {bs : List (BitVec 8)} (hlen : bs.length = 32) :
    fe51Val (fe51FromBytes bs) = leBytesToNat bs % 2 ^ 255 := by
  have hlt : ∀ x : BitVec 64, (x &&& mask51).toNat < 2 ^ 51 := fun x => by
    rw [bv64_and_mask51_toNat]; exact Nat.mod_lt _ (Nat.two_pow_pos 51)
  apply Nat.eq_of_testBit_eq; intro i
  rw [fe51Val_testBit_of_lt51 (hlt _) (hlt _) (hlt _) (hlt _) (hlt _), Nat.testBit_mod_two_pow]
  by_cases hi51 : i < 51
  · simp only [hi51, show i < 255 by omega, decide_true, Bool.true_and, ↓reduceIte, fe51FromBytes,
      bv64_and_mask51_toNat, Nat.testBit_mod_two_pow]
    rw [word64OfBytesLE_testBit_of_lt64 0 i (by omega) (by omega), Nat.mul_zero, Nat.zero_add]
  · by_cases hi102 : i < 102
    · simp only [hi51, hi102, show i < 255 by omega, decide_true, Bool.true_and, ↓reduceIte, fe51FromBytes]
      exact fromBytes_limb_tb hlen 6 3 51 i (by omega) (by omega) (by omega) (by omega)
    · by_cases hi153 : i < 153
      · simp only [hi51, hi102, hi153, show i < 255 by omega, decide_true, Bool.true_and, ↓reduceIte, fe51FromBytes]
        exact fromBytes_limb_tb hlen 12 6 102 i (by omega) (by omega) (by omega) (by omega)
      · by_cases hi204 : i < 204
        · simp only [hi51, hi102, hi153, hi204, show i < 255 by omega, decide_true, Bool.true_and, ↓reduceIte, fe51FromBytes]
          exact fromBytes_limb_tb hlen 19 1 153 i (by omega) (by omega) (by omega) (by omega)
        · by_cases hi255 : i < 255
          · simp only [hi51, hi102, hi153, hi204, hi255, decide_true, Bool.true_and, ↓reduceIte, fe51FromBytes]
            exact fromBytes_limb_tb hlen 24 12 204 i (by omega) (by omega) (by omega) (by omega)
          · simp [hi51, hi102, hi153, hi204, hi255]

theorem fe51ToFp_fe51FromBytes {bs : List (BitVec 8)} (hlen : bs.length = 32) :
    fe51ToFp (fe51FromBytes bs) = (leBytesToNat bs % 2 ^ 255) % p25519 := by
  unfold fe51ToFp; rw [fe51Val_fe51FromBytes hlen]

/-! ## 5. Exported Symbol Names, Placement Invariants, and Loaded Context -/

@[expose] def subtleBlackBoxU8Sym : String :=
  "_RINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalek"

@[expose] def fe51MulSym : String :=
  "_RNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mul"

@[expose] def fe51Pow2kSym : String :=
  "_RNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2k"

@[expose] def fe51ToBytesSym : String :=
  "_RNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement518to_bytes"

@[expose] def ctEqCallOffsets : List Nat :=
  [ 0x28, 0x40, 0x58, 0x70, 0x8c, 0xa4, 0xbc, 0xd8,
    0xf0, 0x108, 0x120, 0x13c, 0x154, 0x16c, 0x184, 0x19c,
    0x1b8, 0x1d0, 0x1e8, 0x200, 0x218, 0x230, 0x24c, 0x264,
    0x27c, 0x294, 0x2ac, 0x2c4, 0x2dc, 0x2f8, 0x310, 0x328, 0x344 ]

@[expose] def pow22501CallOffsets : List Nat :=
  [ 0x28, 0x38, 0x48, 0x58, 0x68, 0x78, 0x88, 0x98, 0xa8, 0xb8, 0xc8,
    0xd8, 0xe8, 0xf8, 0x108, 0x118, 0x128, 0x138, 0x148, 0x158, 0x168 ]

@[expose] def sqrtRatioICallOffsets : List Nat :=
  [ 0x38, 0x48, 0x58, 0x68, 0x78, 0x88, 0x94, 0xb4, 0xc4, 0xd4, 0xe4, 0xf4,
    0x2bc, 0x2c8, 0x568, 0x590, 0x888, 0x89c, 0x8a4, 0x95c, 0xa0c ]

/-- Static symbol-to-atom and veneer-absence placement conditions for `Field51` Layer 1. -/
structure Field51Placement (pl : LinkPlacement) : Prop where
  sym_black_box : pl.symAddr subtleBlackBoxU8Sym =
    pl.atomAddr rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom.id := by decide
  sym_mul : pl.symAddr fe51MulSym =
    pl.atomAddr rNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom.id := by decide
  sym_pow2k : pl.symAddr fe51Pow2kSym =
    pl.atomAddr rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2kAtom.id := by decide
  sym_to_bytes : pl.symAddr fe51ToBytesSym =
    pl.atomAddr rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement518to_bytesAtom.id := by decide
  ven_ct_eq : ∀ off ∈ ctEqCallOffsets,
    pl.veneerAt rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtom.id off = none := by decide
  ven_pow22501 : ∀ off ∈ pow22501CallOffsets,
    pl.veneerAt rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom.id off = none := by decide
  ven_sqrt_ratio_i : ∀ off ∈ sqrtRatioICallOffsets,
    pl.veneerAt rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement5112sqrt_ratio_iAtom.id off = none := by decide

/-- Persistent loaded `.text` and `.rodata` atoms for `Field51` Layer 1. -/
@[expose] def Field51LoadedCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom pl ∗
  CodeAtomLoaded rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtom pl ∗
  CodeAtomLoaded rNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom pl ∗
  CodeAtomLoaded rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2kAtom pl ∗
  CodeAtomLoaded rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement518to_bytesAtom pl ∗
  CodeAtomLoaded rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom pl ∗
  CodeAtomLoaded rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement5112sqrt_ratio_iAtom pl ∗
  RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_8Atom pl ∗
  RODataAtomLoaded cst16_off140Atom pl

instance instSepPersistentField51LoadedCtx (pl : LinkPlacement) :
    SepPersistent (Field51LoadedCtx pl) := by unfold Field51LoadedCtx; infer_instance

/-! ## 6. Iterated Squaring, `fpPow` Exponent Laws, & Layer 1 `AbiSpec` Contracts -/

/-- Iterate `fpSq` `k` times (`x^(2^k) mod p25519` without the `256`-bit fuel cap of `fpPow`). -/
@[expose] def iterFpSq : Nat → Nat → Nat
  | 0, x => x % p25519
  | k + 1, x => iterFpSq k (fpSq x)

private theorem modPowLoop_eq (fuel : Nat) :
    ∀ (base exp m acc : Nat), exp < 2 ^ fuel →
      modPowLoop fuel base exp m acc = (acc * base ^ exp) % m := by
  induction fuel with
  | zero =>
    intro _ exp _ _ hexp
    obtain rfl : exp = 0 := by omega
    simp [modPowLoop]
  | succ fuel ih =>
    intro base exp m acc hexp; unfold modPowLoop
    by_cases h0 : exp = 0
    · subst h0; simp
    · have hne : (exp == 0) = false := Bool.eq_false_iff.mpr fun h => h0 (beq_iff_eq.mp h)
      have hdiv : exp / 2 < 2 ^ fuel := by rw [Nat.pow_succ] at hexp; omega
      have hsq : ((base * base) % m) ^ (exp / 2) % m = base ^ (2 * (exp / 2)) % m := by
        rw [← Nat.pow_mod, ← Nat.pow_two, ← Nat.pow_mul]
      rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
      rcases Nat.mod_two_eq_zero_or_one exp with heven | hodd
      · rw [show (exp % 2 == 1) = false by rw [heven]; rfl]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ih _ _ _ _ hdiv, Nat.mul_mod, hsq, show 2 * (exp / 2) = exp by omega, ← Nat.mul_mod]
      · rw [show (exp % 2 == 1) = true by rw [hodd]; rfl]; simp only [↓reduceIte]
        rw [ih _ _ _ _ hdiv, Nat.mul_mod ((acc * base) % m), Nat.mod_mod, hsq, ← Nat.mul_mod,
            Nat.mul_assoc acc, ← Nat.pow_succ', show (2 * (exp / 2)).succ = exp by omega]

theorem fpPow_eq_pow_mod (a e : Nat) (he : e < 2 ^ 256) : fpPow a e = a ^ e % p25519 := by
  unfold fpPow modPow
  rw [modPowLoop_eq 256 (a % p25519) e p25519 1 he, Nat.one_mul, ← Nat.pow_mod a e p25519]

theorem iterFpSq_eq_pow_mod (k : Nat) : ∀ x : Nat, iterFpSq k x = x ^ (2 ^ k) % p25519 := by
  induction k with
  | zero => intro x; simp [iterFpSq]
  | succ k ih =>
    intro x; unfold iterFpSq fpSq fpMul
    rw [ih, ← Nat.pow_mod (x % p25519 * (x % p25519)), ← Nat.pow_two, ← Nat.pow_mul,
        ← Nat.pow_mod, show 2 * 2 ^ k = 2 ^ (k + 1) by rw [Nat.pow_succ, Nat.mul_comm]]

theorem fpMul_fpPow_add {x a b : Nat} (hab : a + b < 2 ^ 256) :
    fpMul (fpPow x a) (fpPow x b) = fpPow x (a + b) := by
  rw [fpPow_eq_pow_mod x a (by omega), fpPow_eq_pow_mod x b (by omega), fpPow_eq_pow_mod x (a + b) hab]
  unfold fpMul; rw [Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.pow_add]

theorem iterFpSq_fpPow {x e k : Nat} (hk : e * 2 ^ k < 2 ^ 256) :
    iterFpSq k (fpPow x e) = fpPow x (e * 2 ^ k) := by
  have he : e < 2 ^ 256 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right e (Nat.one_le_pow k 2 (by decide))) hk
  rw [iterFpSq_eq_pow_mod, fpPow_eq_pow_mod x e he, fpPow_eq_pow_mod x (e * 2 ^ k) hk,
      ← Nat.pow_mod, ← Nat.pow_mul]

/-- Fermat inversion identity: $(x^{2^{250} - 1})^{2^5} \cdot x^{11} = x^{p - 2} \pmod p$. -/
theorem fpInv_of_pow22501 (x : Nat) :
    fpMul (iterFpSq 5 (fpPow x (2 ^ 250 - 1))) (fpPow x 11) = fpInv x := by
  rw [iterFpSq_fpPow (by decide), fpMul_fpPow_add (by decide)]; unfold fpInv p25519; rfl

/-- AAPCS64 contract for `subtle::black_box::<u8>(x: u8) -> u8`. -/
@[expose] def subtleBlackBoxU8Spec : AbiSpec where
  stackNeed := 16
  pre := fun _ => emp
  post := fun rb rb' => ⌜rb'.x0 = (rb.x0.truncate 8).zeroExtend 64⌝

#derive_abi_frames subtleBlackBoxU8Spec

/-- Specialized 32-byte slice comparison `<[u8] as ConstantTimeEq>::ct_eq` (`x0 = ptrA`, `x1 = ptrB`). -/
@[expose] def subtleCtEq32Spec (ptrA ptrB : BitVec 64) (dqA dqB : Dfrac)
    (bsA bsB : List (BitVec 8)) : AbiSpec where
  stackNeed := 64
  pre := fun rb =>
    ⌜rb.x0 = ptrA ∧ rb.x1 = ptrB ∧ bsA.length = 32 ∧ bsB.length = 32 ∧
      ptrA.toNat + 32 ≤ 2 ^ 64 ∧ ptrB.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsTo ptrA dqA bsA ∗ ptsTo ptrB dqB bsB
  post := fun _ rb' =>
    ⌜rb'.x0 = if bsA == bsB then 1#64 else 0#64⌝ ∗ ptsTo ptrA dqA bsA ∗ ptsTo ptrB dqB bsB

#derive_abi_frames subtleCtEq32Spec

/-- AAPCS64 `x8`-sret contract for `FieldElement51::to_bytes(out_x8, in_x0)`. -/
@[expose] def fe51ToBytesSpec (outPtr inPtr : BitVec 64) (dqIn : Dfrac) (fe : Fe51) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x8 = outPtr ∧ rb.x0 = inPtr ∧ Fe51Wide fe ∧
      outPtr.toNat + 32 ≤ 2 ^ 64 ∧ inPtr.toNat + 40 ≤ 2 ^ 64⌝ ∗
    ptsToUninit outPtr 32 ∗ ptsTo inPtr dqIn (fe51Bytes fe)
  post := fun _ _ =>
    ptsTo outPtr .full (natToLeBytes 32 (fe51ToFp fe)) ∗ ptsTo inPtr dqIn (fe51Bytes fe)

#derive_abi_frames fe51ToBytesSpec

/-- AAPCS64 `x8`-sret contract for `<&FieldElement51 as Mul>::mul(out_x8, a_x0, b_x1)`. -/
@[expose] def fe51MulSpec (outPtr ptrA ptrB : BitVec 64) (dqA dqB : Dfrac) (a b : Fe51) : AbiSpec where
  stackNeed := 224
  pre := fun rb =>
    ⌜rb.x8 = outPtr ∧ rb.x0 = ptrA ∧ rb.x1 = ptrB ∧ Fe51Wide a ∧ Fe51Wide b ∧
      outPtr.toNat + 40 ≤ 2 ^ 64 ∧ ptrA.toNat + 40 ≤ 2 ^ 64 ∧ ptrB.toNat + 40 ≤ 2 ^ 64⌝ ∗
    ptsToUninit outPtr 40 ∗ ptsTo ptrA dqA (fe51Bytes a) ∗ ptsTo ptrB dqB (fe51Bytes b)
  post := fun _ _ =>
    (sepExists fun out : Fe51 =>
      ⌜Fe51Tight out ∧ fe51ToFp out = fpMul (fe51ToFp a) (fe51ToFp b)⌝ ∗
      ptsTo outPtr .full (fe51Bytes out)) ∗
    ptsTo ptrA dqA (fe51Bytes a) ∗ ptsTo ptrB dqB (fe51Bytes b)

#derive_abi_frames fe51MulSpec

/-- AAPCS64 `x8`-sret contract for `FieldElement51::pow2k(out_x8, in_x0, k_w1)`. -/
@[expose] def fe51Pow2kSpec (outPtr inPtr : BitVec 64) (dqIn : Dfrac) (fe : Fe51) (k : Nat) :
    AbiSpec where
  stackNeed := 96
  pre := fun rb =>
    ⌜rb.x8 = outPtr ∧ rb.x0 = inPtr ∧ rb.x1.truncate 32 = BitVec.ofNat 32 k ∧
      0 < k ∧ k < 2 ^ 32 ∧ Fe51Wide fe ∧ outPtr.toNat + 40 ≤ 2 ^ 64 ∧ inPtr.toNat + 40 ≤ 2 ^ 64⌝ ∗
    ptsToUninit outPtr 40 ∗ ptsTo inPtr dqIn (fe51Bytes fe)
  post := fun _ _ =>
    (sepExists fun out : Fe51 =>
      ⌜Fe51Tight out ∧ fe51ToFp out = iterFpSq k (fe51ToFp fe)⌝ ∗
      ptsTo outPtr .full (fe51Bytes out)) ∗ ptsTo inPtr dqIn (fe51Bytes fe)

#derive_abi_frames fe51Pow2kSpec

/-- AAPCS64 contract for `FieldElement51::pow22501(out_x0, in_x1)`. -/
@[expose] def fe51Pow22501Spec (outPtr inPtr : BitVec 64) (dqIn : Dfrac) (fe : Fe51) : AbiSpec where
  stackNeed := 1040
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ rb.x1 = inPtr ∧ Fe51Wide fe ∧
      outPtr.toNat + 80 ≤ 2 ^ 64 ∧ inPtr.toNat + 40 ≤ 2 ^ 64⌝ ∗
    ptsToUninit outPtr 80 ∗ ptsTo inPtr dqIn (fe51Bytes fe)
  post := fun _ _ =>
    (sepExists fun t19 : Fe51 => sepExists fun t3 : Fe51 =>
      ⌜Fe51Tight t19 ∧ Fe51Tight t3 ∧ fe51ToFp t19 = fpPow (fe51ToFp fe) (2 ^ 250 - 1) ∧
        fe51ToFp t3 = fpPow (fe51ToFp fe) 11⌝ ∗
      ptsTo outPtr .full (fe51Bytes t19) ∗ ptsTo (outPtr + 40#64) .full (fe51Bytes t3)) ∗
    ptsTo inPtr dqIn (fe51Bytes fe)

#derive_abi_frames fe51Pow22501Spec

end LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base
