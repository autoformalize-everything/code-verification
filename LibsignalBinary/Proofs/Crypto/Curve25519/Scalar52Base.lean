/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.Curve25519
import LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.PointCodec

/-!
# Shared Radix-$2^{52}$ `Scalar52` Representation, Carry-Chain, & CIOS Math (`Scalar52Base`)

Pure `0-sorry` radix-$2^{52}$ representation invariants, 64×64→128 carry-chain lemmas (`pair128`),
9-column CIOS Montgomery reduction mod `edOrderL`, constant-time conditional subtraction
(`condSubL_spec`), and byte/NEON packing bridges for `curve25519-dalek` scalar arithmetic
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Base

open AtomSep (SepProp Dfrac ptsTo ptsToU64)
open VerifiedLibraries.Common (edOrderL)
open LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.PointCodec (
  edOrderL_pos
)

/-! ## 1. Radix-$2^{52}$ `Scalar52` Representation, Constants, & Byte Bridges -/

/-- Five 64-bit limbs of `curve25519_dalek::backend::serial::u64::scalar::Scalar52` in radix $2^{52}$. -/
structure Scalar52 where
  l0 : BitVec 64
  l1 : BitVec 64
  l2 : BitVec 64
  l3 : BitVec 64
  l4 : BitVec 64
  deriving DecidableEq, Repr

/-- 52-bit limb mask `2^52 - 1 = 0x000f_ffff_ffff_ffff`. -/
@[expose] def mask52 : BitVec 64 := 0x000f_ffff_ffff_ffff#64

/-- `2^260` factored as `2^52 * 2^208` so all literal exponents stay `<= 208 <= 256` (GMP fast path). -/
@[expose] def pow2_260 : Nat := 2 ^ 52 * 2 ^ 208

set_option exponentiation.threshold 600 in
theorem pow2_260_eq : pow2_260 = 2 ^ 260 := by unfold pow2_260; decide

/-- Unreduced natural-number value $\sum_{i=0}^{4} l_i \cdot 2^{52 i}$ of `s`. -/
@[expose] def scalar52Val (s : Scalar52) : Nat :=
  s.l0.toNat + s.l1.toNat * 2 ^ 52 + s.l2.toNat * 2 ^ 104 +
    s.l3.toNat * 2 ^ 156 + s.l4.toNat * 2 ^ 208

/-- 40-byte little-endian memory layout of `Scalar52` (`[u64; 5]`). -/
@[expose] def scalar52Bytes (s : Scalar52) : List (BitVec 8) :=
  Arm64.leBytes64 s.l0 ++ Arm64.leBytes64 s.l1 ++ Arm64.leBytes64 s.l2 ++
    Arm64.leBytes64 s.l3 ++ Arm64.leBytes64 s.l4

theorem length_scalar52Bytes (s : Scalar52) : (scalar52Bytes s).length = 40 := by
  simp [scalar52Bytes, Arm64.leBytes64]

/-- Unfolded 5-word `ptsToU64` decomposition of `ptsTo ptr dq (scalar52Bytes s)`. -/
@[expose] def scalar52PtsTo (ptr : BitVec 64) (dq : Dfrac) (s : Scalar52) : SepProp :=
  ptsToU64 ptr dq s.l0 ∗ ptsToU64 (ptr + 8#64) dq s.l1 ∗
  ptsToU64 (ptr + 16#64) dq s.l2 ∗ ptsToU64 (ptr + 24#64) dq s.l3 ∗
  ptsToU64 (ptr + 32#64) dq s.l4

theorem ptsTo_scalar52Bytes_eq (ptr : BitVec 64) (dq : Dfrac) (s : Scalar52) :
    ptsTo ptr dq (scalar52Bytes s) = scalar52PtsTo ptr dq s := by
  have hlen8 : ∀ v : BitVec 64, (Arm64.leBytes64 v).length = 8 := fun _ => by simp [Arm64.leBytes64]
  dsimp only [scalar52Bytes, scalar52PtsTo, ptsToU64]; simp only [List.append_assoc]
  rw [AtomSep.ptsTo_append (by simp [hlen8]), hlen8, AtomSep.ptsTo_append (by simp [hlen8]), hlen8,
      AtomSep.ptsTo_append (by simp [hlen8]), hlen8, AtomSep.ptsTo_append (by simp [hlen8]), hlen8]
  simp only [BitVec.add_assoc]; rfl

/-- All 5 limbs `< 2^52` (up to 260-bit value, e.g. low 260-bit half of `from_bytes_mod_order_wide`). -/
@[expose] def Scalar52Limbs52 (s : Scalar52) : Prop :=
  s.l0.toNat < 2 ^ 52 ∧ s.l1.toNat < 2 ^ 52 ∧ s.l2.toNat < 2 ^ 52 ∧
    s.l3.toNat < 2 ^ 52 ∧ s.l4.toNat < 2 ^ 52

/-- 256-bit limb bound (`l0..l3 < 2^52 ∧ l4 < 2^48`, covering any unpacked 32-byte input). -/
@[expose] def Scalar52Bounded (s : Scalar52) : Prop :=
  s.l0.toNat < 2 ^ 52 ∧ s.l1.toNat < 2 ^ 52 ∧ s.l2.toNat < 2 ^ 52 ∧
    s.l3.toNat < 2 ^ 52 ∧ s.l4.toNat < 2 ^ 48

/-- Canonical reduced `Scalar52`: limbs `< 2^52` (`l4 < 2^48`) and `scalar52Val s < edOrderL`. -/
@[expose] def Scalar52Canonical (s : Scalar52) : Prop :=
  Scalar52Bounded s ∧ scalar52Val s < edOrderL

theorem Scalar52Bounded.toLimbs52 {s : Scalar52} (h : Scalar52Bounded s) : Scalar52Limbs52 s :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, Nat.lt_trans h.2.2.2.2 (by decide)⟩

private theorem limb_step_lt {a b B C : Nat} (ha : a < B) (hb : b < C) : a + b * B < C * B := by
  calc a + b * B < B + b * B := Nat.add_lt_add_right ha _
    _ = (1 + b) * B := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ C * B := Nat.mul_le_mul_right B (by omega)

private theorem scalar52Val_lt_of_limbs {s : Scalar52} {C : Nat}
    (h0 : s.l0.toNat < 2 ^ 52) (h1 : s.l1.toNat < 2 ^ 52)
    (h2 : s.l2.toNat < 2 ^ 52) (h3 : s.l3.toNat < 2 ^ 52) (h4 : s.l4.toNat < C) :
    scalar52Val s < C * 2 ^ 208 := by
  unfold scalar52Val
  have p1 : s.l0.toNat + s.l1.toNat * 2 ^ 52 < 2 ^ 104 := by
    simpa [show (2 ^ 52 * 2 ^ 52 : Nat) = 2 ^ 104 by decide] using limb_step_lt h0 h1
  have p2 : s.l0.toNat + s.l1.toNat * 2 ^ 52 + s.l2.toNat * 2 ^ 104 < 2 ^ 156 := by
    simpa [show (2 ^ 52 * 2 ^ 104 : Nat) = 2 ^ 156 by decide] using limb_step_lt p1 h2
  have p3 : s.l0.toNat + s.l1.toNat * 2 ^ 52 + s.l2.toNat * 2 ^ 104 +
      s.l3.toNat * 2 ^ 156 < 2 ^ 208 := by
    simpa [show (2 ^ 52 * 2 ^ 156 : Nat) = 2 ^ 208 by decide] using limb_step_lt p2 h3
  exact limb_step_lt p3 h4

theorem scalar52Val_lt_pow2_260 {s : Scalar52} (h : Scalar52Limbs52 s) :
    scalar52Val s < pow2_260 := by
  rcases h with ⟨h0, h1, h2, h3, h4⟩
  exact scalar52Val_lt_of_limbs h0 h1 h2 h3 h4

theorem scalar52Val_lt_two_pow_256 {s : Scalar52} (h : Scalar52Bounded s) :
    scalar52Val s < 2 ^ 256 := by
  rcases h with ⟨h0, h1, h2, h3, h4⟩
  simpa [show (2 ^ 48 * 2 ^ 208 : Nat) = 2 ^ 256 by decide] using
    scalar52Val_lt_of_limbs h0 h1 h2 h3 h4

theorem mul_lt_pow2_260_edOrderL_of_canonical_right {a b : Scalar52}
    (ha : Scalar52Limbs52 a) (hb : Scalar52Canonical b) :
    scalar52Val a * scalar52Val b < pow2_260 * edOrderL :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt hb.2))
    (Nat.mul_lt_mul_of_pos_right (scalar52Val_lt_pow2_260 ha) edOrderL_pos)

/-- Montgomery constant `RR = 2^520 mod edOrderL` (`.rodata..Lanon...16`). -/
@[expose] def scalar52RR : Scalar52 :=
  ⟨0x9d265e952d13b#64, 0xd63c715bea69f#64, 0x5be65cb687604#64,
   0x3dceec73d217f#64, 0x009411b7c309a#64⟩

/-- Montgomery constant `R = 2^260 mod edOrderL` (`.rodata..Lanon...17`). -/
@[expose] def scalar52RModL : Scalar52 :=
  ⟨0xf48bd6721e6ed#64, 0x3bab5ac67e45a#64, 0xfffffeb35e51b#64,
   0xfffffffffffff#64, 0x0fffffffffff#64⟩

/-- Multiplicative inverse of `R = 2^260` modulo `edOrderL`. -/
@[expose] def rInvModL : Nat :=
  0xc9db6c6f26fe9183614e75438ffa36bfb2697cda3adacf58e84371e098e4fc4

theorem rInvModL_spec : (pow2_260 * rInvModL) % edOrderL = 1 := by
  unfold pow2_260 rInvModL edOrderL; decide

theorem scalar52RR_canonical : Scalar52Canonical scalar52RR := by
  unfold Scalar52Canonical Scalar52Bounded scalar52Val scalar52RR edOrderL; decide

theorem scalar52RModL_canonical : Scalar52Canonical scalar52RModL := by
  unfold Scalar52Canonical Scalar52Bounded scalar52Val scalar52RModL edOrderL; decide

theorem pow2_520_mod_L : (pow2_260 * pow2_260) % edOrderL = scalar52Val scalar52RR := by
  unfold pow2_260 edOrderL scalar52Val scalar52RR; decide

theorem pow2_260_mod_L : pow2_260 % edOrderL = scalar52Val scalar52RModL := by
  unfold pow2_260 edOrderL scalar52Val scalar52RModL; decide

theorem scalar52Val_testBit_of_limbs52 {s : Scalar52} (h : Scalar52Limbs52 s) (i : Nat) :
    (scalar52Val s).testBit i =
      if i < 52 then s.l0.getLsbD i
      else if i < 104 then s.l1.getLsbD (i - 52)
      else if i < 156 then s.l2.getLsbD (i - 104)
      else if i < 208 then s.l3.getLsbD (i - 156)
      else s.l4.getLsbD (i - 208) := by
  rcases h with ⟨h0, h1, h2, h3, h4⟩
  have hadd_tb : ∀ (a b k i : Nat), a < 2 ^ k →
      (a + b * 2 ^ k).testBit i = if i < k then a.testBit i else b.testBit (i - k) := by
    intro a b k j ha
    by_cases hjk : j < k
    · simp only [hjk, ↓reduceIte]
      have h1' := Nat.testBit_mod_two_pow (a + b * 2 ^ k) k j
      have h2' := Nat.testBit_mod_two_pow a k j
      simp only [hjk, decide_true, Bool.true_and] at h1' h2'
      rw [← h1', ← h2', Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
    · simp only [hjk, ↓reduceIte]
      have hj_eq : j = k + (j - k) := by omega
      conv => lhs; rw [hj_eq, Nat.add_comm k (j - k)]
      rw [← Nat.testBit_div_two_pow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k),
          Nat.div_eq_of_lt ha, Nat.zero_add]
  have hr1 : s.l0.toNat + s.l1.toNat * 2 ^ 52 < 2 ^ 104 := by
    simpa [show (2 ^ 52 * 2 ^ 52 : Nat) = 2 ^ 104 by decide] using limb_step_lt h0 h1
  have hr2 : s.l0.toNat + s.l1.toNat * 2 ^ 52 + s.l2.toNat * 2 ^ 104 < 2 ^ 156 := by
    simpa [show (2 ^ 52 * 2 ^ 104 : Nat) = 2 ^ 156 by decide] using limb_step_lt hr1 h2
  have hr3 : s.l0.toNat + s.l1.toNat * 2 ^ 52 + s.l2.toNat * 2 ^ 104 + s.l3.toNat * 2 ^ 156 < 2 ^ 208 := by
    simpa [show (2 ^ 52 * 2 ^ 156 : Nat) = 2 ^ 208 by decide] using limb_step_lt hr2 h3
  unfold scalar52Val
  rw [hadd_tb _ s.l4.toNat 208 i hr3, hadd_tb _ s.l3.toNat 156 i hr2,
      hadd_tb _ s.l2.toNat 104 i hr1, hadd_tb s.l0.toNat s.l1.toNat 52 i h0]
  by_cases hi52 : i < 52
  · simp [hi52, show i < 104 by omega, show i < 156 by omega, show i < 208 by omega, BitVec.getLsbD]
  · by_cases hi104 : i < 104
    · simp [hi52, hi104, show i < 156 by omega, show i < 208 by omega, BitVec.getLsbD]
    · by_cases hi156 : i < 156
      · simp [hi52, hi104, hi156, show i < 208 by omega, BitVec.getLsbD]
      · by_cases hi208 : i < 208
        · simp [hi52, hi104, hi156, hi208, BitVec.getLsbD]
        · simp only [hi52, hi104, hi156, hi208, ↓reduceIte]
          by_cases hi272 : i - 208 < 64
          · simp [BitVec.getLsbD]
          · rw [BitVec.getLsbD_of_ge _ _ (by omega)]
            exact Nat.testBit_lt_two_pow (Nat.lt_trans h4 (Nat.pow_lt_pow_right (by decide) (by omega)))

/-! ## 2. 64×64→128 Carry-Chain (`pair128`) Lemmas -/

/-- Unsigned 128-bit value represented by `(hi, lo)` 64-bit registers. -/
@[expose] def pair128 (hi lo : BitVec 64) : Nat := hi.toNat * 2 ^ 64 + lo.toNat

theorem bv64_and_mask52_toNat (x : BitVec 64) :
    (x &&& 0x000f_ffff_ffff_ffff#64).toNat = x.toNat % 2 ^ 52 := by
  rw [BitVec.toNat_and]
  change x.toNat &&& (2 ^ 52 - 1) = x.toNat % 2 ^ 52
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 52

theorem mask52_lt (x : BitVec 64) : (x &&& 0x000f_ffff_ffff_ffff#64).toNat < 2 ^ 52 := by
  rw [bv64_and_mask52_toNat]; exact Nat.mod_lt _ (by decide)

theorem bv64_ushr52_toNat (x : BitVec 64) : (x >>> 52).toNat = x.toNat / 2 ^ 52 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem uxtb_uxtb_eq (x : BitVec 64) :
    (((x.truncate 8).zeroExtend 64).truncate 8).zeroExtend 64 = (x.truncate 8).zeroExtend 64 := by
  bv_bits

theorem scalar52_cells_eq (p : BitVec 64) (dq : Dfrac) (s : Scalar52) :
    (ptsToU64 p dq s.l0 ∗ ptsToU64 (p + 8#64) dq s.l1 ∗ ptsToU64 (p + 16#64) dq s.l2 ∗
     ptsToU64 (p + 24#64) dq s.l3 ∗ ptsToU64 (p + 32#64) dq s.l4) =
      ptsTo p dq (scalar52Bytes s) := by
  rw [ptsTo_scalar52Bytes_eq]; rfl

theorem scalar52Bytes_eq_pair64 (p : BitVec 64) (dq : Dfrac) (s : Scalar52) :
    ptsTo p dq (scalar52Bytes s) =
      (ptsTo p dq (Arm64.leBytes64 s.l0) ∗ ptsTo (p + 8#64) dq (Arm64.leBytes64 s.l1) ∗
       ptsTo (p + 16#64) dq (Arm64.leBytes64 s.l2) ∗
       ptsTo ((p + 16#64) + 8#64) dq (Arm64.leBytes64 s.l3) ∗
       ptsTo (p + 32#64) dq (Arm64.leBytes64 s.l4)) := by
  rw [ptsTo_scalar52Bytes_eq, BitVec.add_assoc]; rfl

theorem pair128_mul_umulh (x y : BitVec 64) :
    pair128 (((x.zeroExtend 128 * y.zeroExtend 128) >>> 64).truncate 64) (x * y) =
      x.toNat * y.toNat := by
  unfold pair128
  have hx := x.isLt; have hy := y.isLt
  have hle128 : (2 ^ 64 : Nat) ≤ 2 ^ 128 := by decide
  have hprod : x.toNat * y.toNat < 2 ^ 128 := by
    simpa [← Nat.pow_add] using Nat.mul_lt_mul'' hx hy
  have h128 : (x.zeroExtend 128 * y.zeroExtend 128).toNat = x.toNat * y.toNat := by
    rw [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hx hle128),
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hy hle128), Nat.mod_eq_of_lt hprod]
  have hhi : (((x.zeroExtend 128 * y.zeroExtend 128) >>> 64).truncate 64).toNat =
      (x.toNat * y.toNat) / 2 ^ 64 := by
    rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
        h128, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (by rw [Nat.div_lt_iff_lt_mul (by decide)]; simpa [← Nat.pow_add] using hprod)
  rw [hhi, BitVec.toNat_mul, Nat.mul_comm _ (2 ^ 64), Nat.div_add_mod]

theorem pair128_adds_adc (hi1 lo1 hi2 lo2 : BitVec 64)
    (hbnd : pair128 hi1 lo1 + pair128 hi2 lo2 < 2 ^ 128) :
    pair128 (Arm64.AddWithCarry64 hi1 hi2 (AtomSep.addPState lo1 lo2).c).1 (lo1 + lo2) =
      pair128 hi1 lo1 + pair128 hi2 lo2 := by
  unfold pair128 at hbnd ⊢
  have hlo1 := lo1.isLt; have hlo2 := lo2.isLt; have hhi1 := hi1.isLt; have hhi2 := hi2.isLt
  have hc : (AtomSep.addPState lo1 lo2).c = decide (2 ^ 64 ≤ lo1.toNat + lo2.toNat) :=
    AtomSep.conditionHolds_CS_addPState lo1 lo2
  have hawc : (Arm64.AddWithCarry64 hi1 hi2 (AtomSep.addPState lo1 lo2).c).1.toNat =
      ((if (AtomSep.addPState lo1 lo2).c then 1 else 0) + (hi2.toNat + hi1.toNat)) % 2 ^ 64 := by
    rw [AtomSep.AddWithCarry64_eq]; unfold AtomSep.AddWithCarry; dsimp only
    rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
    have h64 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
    have h65 : (2 ^ (64 + 1) : Nat) = 36893488147419103232 := by decide
    cases (AtomSep.addPState lo1 lo2).c
    · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_add, BitVec.toNat_setWidth,
        BitVec.toNat_ofNat, h64, h65]; omega
    · simp only [↓reduceIte, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat, h64, h65]; omega
  rw [hawc, hc, BitVec.toNat_add]
  have h64 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  have h128 : (2 ^ 128 : Nat) = 340282366920938463463374607431768211456 := by decide
  by_cases hge : 2 ^ 64 ≤ lo1.toNat + lo2.toNat
  · simp only [hge, decide_true, ↓reduceIte]; omega
  · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

/-- Cross-paired `adds lo1, lo2` + `adc hi1, hi2` where `(hi2, lo1)` and `(hi1, lo2)` are the pairs (e.g. `S43`). -/
theorem pair128_adds_adc_cross (hi1 lo1 hi2 lo2 : BitVec 64)
    (hbnd : pair128 hi2 lo1 + pair128 hi1 lo2 < 2 ^ 128) :
    pair128 (Arm64.AddWithCarry64 hi1 hi2 (AtomSep.addPState lo1 lo2).c).1 (lo1 + lo2) =
      pair128 hi2 lo1 + pair128 hi1 lo2 := by
  have hswap : pair128 hi1 lo1 + pair128 hi2 lo2 = pair128 hi2 lo1 + pair128 hi1 lo2 := by
    unfold pair128; omega
  rw [pair128_adds_adc hi1 lo1 hi2 lo2 (by rw [hswap]; exact hbnd), hswap]

theorem pair128_adds_cinc (hi1 lo1 c : BitVec 64)
    (hbnd : pair128 hi1 lo1 + c.toNat < 2 ^ 128) :
    pair128 (if Arm64.ConditionHolds .CC (AtomSep.addPState lo1 c) then hi1 else hi1 + 1#64)
      (lo1 + c) = pair128 hi1 lo1 + c.toNat := by
  unfold pair128 at hbnd ⊢
  have hlo1 := lo1.isLt; have hc_lt := c.isLt; have hhi1 := hi1.isLt
  rw [AtomSep.conditionHolds_CC_addPState, BitVec.toNat_add]
  have h64 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  have h128 : (2 ^ 128 : Nat) = 340282366920938463463374607431768211456 := by decide
  by_cases hlt : lo1.toNat + c.toNat < 2 ^ 64
  · simp only [hlt, decide_true, ↓reduceIte]; omega
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- `ubfx #20, #32` + `lsl #44` computes `(x &&& mask52) * 2^44` as a 128-bit `(hi, lo)` pair. -/
theorem pair128_ubfx20_lsl44 (x : BitVec 64) :
    pair128 ((x >>> 20) &&& 0xffff_ffff#64) (x <<< 44) =
      (x &&& 0x000f_ffff_ffff_ffff#64).toNat * 2 ^ 44 := by
  unfold pair128
  rw [bv64_and_mask52_toNat, BitVec.toNat_and, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have h32 : (0xffff_ffff#64 : BitVec 64).toNat = 2 ^ 32 - 1 := by decide
  rw [h32, Nat.and_two_pow_sub_one_eq_mod]
  have hx := x.isLt
  have h64 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  have h52 : (2 ^ 52 : Nat) = 4503599627370496 := by decide
  have h44 : (2 ^ 44 : Nat) = 17592186044416 := by decide
  have h20 : (2 ^ 20 : Nat) = 1048576 := by decide
  have h32' : (2 ^ 32 : Nat) = 4294967296 := by decide
  omega

private theorem append64_toNat_eq_pair128 (hi lo : BitVec 64) :
    (hi ++ lo : BitVec 128).toNat = pair128 hi lo := by
  apply Nat.eq_of_testBit_eq; intro i
  change (hi ++ lo : BitVec 128).getLsbD i = (pair128 hi lo).testBit i
  rw [BitVec.getLsbD_append]; unfold pair128
  by_cases hi64 : i < 64
  · simp only [hi64, ↓reduceIte]
    have ht := Nat.testBit_mod_two_pow (hi.toNat * 2 ^ 64 + lo.toNat) 64 i
    simp only [hi64, decide_true, Bool.true_and] at ht
    rw [← ht, Nat.add_comm (hi.toNat * 2 ^ 64) lo.toNat, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt lo.isLt]; rfl
  · simp only [hi64, ↓reduceIte]
    have hik : i = 64 + (i - 64) := by omega
    conv => rhs; rw [hik, Nat.add_comm 64 (i - 64), ← Nat.testBit_div_two_pow,
      Nat.add_comm, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt lo.isLt, Nat.zero_add]
    rfl

/-- `extr dst, hi, lo, #52` + `lsr hi', hi, #52` shifts a 128-bit `(hi, lo)` pair right by 52 bits. -/
theorem pair128_extr52_lsr52 (hi lo : BitVec 64) :
    pair128 (hi >>> 52) (((hi ++ lo : BitVec 128) >>> 52).truncate 64) = pair128 hi lo / 2 ^ 52 := by
  unfold pair128
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      append64_toNat_eq_pair128, Nat.shiftRight_eq_div_pow]
  unfold pair128
  have hhi := hi.isLt; have hlo := lo.isLt
  have h64 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  have h52 : (2 ^ 52 : Nat) = 4503599627370496 := by decide
  omega

theorem extr52_toNat_of_lt (hi lo : BitVec 64) (hbnd : pair128 hi lo < 2 ^ 116) :
    (((hi ++ lo : BitVec 128) >>> 52).truncate 64).toNat = pair128 hi lo / 2 ^ 52 := by
  rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      append64_toNat_eq_pair128, Nat.shiftRight_eq_div_pow]
  have hd : pair128 hi lo / 2 ^ 52 < 2 ^ 64 := by
    rw [Nat.div_lt_iff_lt_mul (by decide)]
    simpa [show (2 ^ 64 * 2 ^ 52 : Nat) = 2 ^ 116 by decide] using hbnd
  exact Nat.mod_eq_of_lt hd

theorem and52_pair128 (hi lo : BitVec 64) :
    (lo &&& 0x000f_ffff_ffff_ffff#64).toNat = pair128 hi lo % 2 ^ 52 := by
  rw [bv64_and_mask52_toNat]; unfold pair128
  have hdiv : (2 ^ 64 : Nat) = 2 ^ 12 * 2 ^ 52 := by decide
  rw [hdiv, ← Nat.mul_assoc, Nat.add_comm _ lo.toNat, Nat.add_mul_mod_self_right]

theorem pair128_eq_mod52_add_div52 (hi lo : BitVec 64) :
    pair128 hi lo = (lo &&& 0x000f_ffff_ffff_ffff#64).toNat + (pair128 hi lo / 2 ^ 52) * 2 ^ 52 := by
  rw [and52_pair128, Nat.mul_comm _ (2 ^ 52), Nat.mod_add_div]

/-- Key Montgomery step: for any `c = pair128 hi lo`, `n = (lo * lfactor) & mask52` makes `(c + n * L0) % 2^52 = 0`. -/
theorem montgomery_limb_zero_mod52 (hi lo : BitVec 64) :
    let n := ((lo * 0x51da312547e1b#64) &&& 0x000f_ffff_ffff_ffff#64).toNat
    (pair128 hi lo + n * 0x2631a5cf5d3ed) % 2 ^ 52 = 0 := by
  intro n
  have hn : n = (lo.toNat * 0x51da312547e1b) % 2 ^ 52 := by
    dsimp only [n]; rw [bv64_and_mask52_toNat, BitVec.toNat_mul]
    rw [BitVec.toNat_ofNat, show (0x51da312547e1b : Nat) % 2 ^ 64 = 0x51da312547e1b by decide,
        Nat.mod_mod_of_dvd _ ⟨2 ^ 12, by decide⟩]
  have hlo52 : pair128 hi lo % 2 ^ 52 = lo.toNat % 2 ^ 52 := by
    rw [← and52_pair128 hi lo, bv64_and_mask52_toNat]
  have hinv : (1 + 0x51da312547e1b * 0x2631a5cf5d3ed) % 2 ^ 52 = 0 := by decide
  calc (pair128 hi lo + n * 0x2631a5cf5d3ed) % 2 ^ 52
      = (pair128 hi lo % 2 ^ 52 + (n * 0x2631a5cf5d3ed) % 2 ^ 52) % 2 ^ 52 := Nat.add_mod _ _ _
    _ = (lo.toNat % 2 ^ 52 + (((lo.toNat * 0x51da312547e1b) % 2 ^ 52) * 0x2631a5cf5d3ed) % 2 ^ 52) % 2 ^ 52 := by
        rw [hlo52, hn]
    _ = (lo.toNat % 2 ^ 52 + (lo.toNat * 0x51da312547e1b * 0x2631a5cf5d3ed) % 2 ^ 52) % 2 ^ 52 := by
        rw [Nat.mod_mul_mod]
    _ = (lo.toNat + lo.toNat * (0x51da312547e1b * 0x2631a5cf5d3ed)) % 2 ^ 52 := by
        rw [← Nat.add_mod, Nat.mul_assoc]
    _ = (lo.toNat * (1 + 0x51da312547e1b * 0x2631a5cf5d3ed)) % 2 ^ 52 := by
        rw [Nat.mul_add, Nat.mul_one]
    _ = 0 := by rw [Nat.mul_mod, hinv, Nat.mul_zero, Nat.zero_mod]

/-! ### Shared CIOS Column Step Helpers -/

theorem pair128_mul_lt {hi lo x y : BitVec 64}
    (hx : x.toNat < 2 ^ 52) (hy : y.toNat < 2 ^ 52)
    (hhi : hi = ((x.zeroExtend 128 * y.zeroExtend 128) >>> 64).truncate 64) (hlo : lo = x * y) :
    pair128 hi lo = x.toNat * y.toNat ∧ x.toNat * y.toNat < 2 ^ 104 :=
  ⟨by subst hhi hlo; exact pair128_mul_umulh x y,
   Nat.lt_of_lt_of_eq (Nat.mul_lt_mul_of_lt_of_lt hx hy) (by decide)⟩

theorem pair128_mul_comm_lt {hi lo x y : BitVec 64}
    (hx : x.toNat < 2 ^ 52) (hy : y.toNat < 2 ^ 52)
    (hhi : hi = ((y.zeroExtend 128 * x.zeroExtend 128) >>> 64).truncate 64) (hlo : lo = y * x) :
    pair128 hi lo = x.toNat * y.toNat ∧ x.toNat * y.toNat < 2 ^ 104 := by
  have ⟨h, b⟩ := pair128_mul_lt hy hx hhi hlo
  rw [Nat.mul_comm] at h b; exact ⟨h, b⟩

theorem pair128_mul_const_lt {hi lo x c : BitVec 64} {cN : Nat}
    (hx : x.toNat < 2 ^ 52)
    (hhi : hi = ((x.zeroExtend 128 * c.zeroExtend 128) >>> 64).truncate 64) (hlo : lo = x * c)
    (hc : c.toNat = cN := by decide) (hcb : cN < 2 ^ 52 := by decide) :
    pair128 hi lo = x.toNat * cN ∧ x.toNat * cN < 2 ^ 104 :=
  ⟨by subst hhi hlo; rw [pair128_mul_umulh, hc],
   Nat.lt_of_lt_of_eq (Nat.mul_lt_mul_of_lt_of_lt hx hcb) (by decide)⟩

theorem pair128_ubfx20_lsl44_lt {hi lo n w : BitVec 64}
    (hn : n = w &&& 0x000f_ffff_ffff_ffff#64)
    (hhi : hi = (w >>> 20) &&& 0xffff_ffff#64) (hlo : lo = w <<< 44) :
    pair128 hi lo = n.toNat * 0x100000000000 ∧ n.toNat * 0x100000000000 < 2 ^ 104 := by
  have hlt : n.toNat < 2 ^ 52 := by rw [hn]; exact mask52_lt _
  refine ⟨by rw [hhi, hlo, hn]; exact pair128_ubfx20_lsl44 w, ?_⟩
  exact Nat.lt_of_lt_of_eq (Nat.mul_lt_mul_of_lt_of_lt hlt (by decide : (0x100000000000 : Nat) < 2 ^ 52)) (by decide)

theorem adc_step_lt {hi lo hi1 lo1 hi2 lo2 : BitVec 64} {A B M1 M2 : Nat}
    (h1 : pair128 hi1 lo1 = A) (h2 : pair128 hi2 lo2 = B)
    (hb1 : A < M1) (hb2 : B < M2) (hm : M1 + M2 ≤ 2 ^ 128 := by decide)
    (hs : hi = AtomSep.adcVal hi1 hi2 (AtomSep.addPState lo1 lo2).c) (hl : lo = lo1 + lo2) :
    pair128 hi lo = A + B ∧ A + B < M1 + M2 := by
  have hlt : A + B < M1 + M2 := Nat.add_lt_add hb1 hb2
  refine ⟨?_, hlt⟩; subst hs hl; rw [← h1, ← h2]
  exact pair128_adds_adc hi1 lo1 hi2 lo2 (by rw [h1, h2]; exact Nat.lt_of_lt_of_le hlt hm)

theorem adc_step_cross_lt {hi lo hi1 lo1 hi2 lo2 : BitVec 64} {A B M1 M2 : Nat}
    (h1 : pair128 hi2 lo1 = A) (h2 : pair128 hi1 lo2 = B)
    (hb1 : A < M1) (hb2 : B < M2) (hm : M1 + M2 ≤ 2 ^ 128 := by decide)
    (hs : hi = AtomSep.adcVal hi1 hi2 (AtomSep.addPState lo1 lo2).c) (hl : lo = lo1 + lo2) :
    pair128 hi lo = A + B ∧ A + B < M1 + M2 := by
  have hlt : A + B < M1 + M2 := Nat.add_lt_add hb1 hb2
  refine ⟨?_, hlt⟩; subst hs hl; rw [← h1, ← h2]
  exact pair128_adds_adc_cross hi1 lo1 hi2 lo2 (by rw [h1, h2]; exact Nat.lt_of_lt_of_le hlt hm)

theorem cinc_step_lt {hi lo hi1 lo1 c : BitVec 64} {A C M1 M2 : Nat}
    (h1 : pair128 hi1 lo1 = A) (hc : c.toNat = C)
    (hb1 : A < M1) (hb2 : C < M2) (hm : M1 + M2 ≤ 2 ^ 128 := by decide)
    (hs : hi = if Arm64.ConditionHolds .CC (AtomSep.addPState lo1 c) = true then hi1 else hi1 + 1#64)
    (hl : lo = lo1 + c) :
    pair128 hi lo = A + C ∧ A + C < M1 + M2 := by
  have hlt : A + C < M1 + M2 := Nat.add_lt_add hb1 hb2
  refine ⟨?_, hlt⟩; subst hs hl; rw [← h1, ← hc]
  exact pair128_adds_cinc hi1 lo1 c (by rw [h1, hc]; exact Nat.lt_of_lt_of_le hlt hm)

theorem mont_div52_col {hi0 lo0 hiS loS qhi qlo n w : BitVec 64} {A M1 M2 : Nat}
    (hA : pair128 hi0 lo0 = A) (hn : n = w &&& 0x000f_ffff_ffff_ffff#64)
    (hw : w = lo0 * 0x51da312547e1b#64)
    (hqhi : qhi = hiS >>> 52) (hqlo : qlo = ((hiS ++ loS : BitVec 128) >>> 52).truncate 64)
    (hS : pair128 hiS loS = n.toNat * 0x2631a5cf5d3ed + A)
    (hb1 : A < M1) (hb2 : n.toNat * 0x2631a5cf5d3ed < M2) (hm : M1 + M2 ≤ 2 ^ 108 := by decide) :
    pair128 qhi qlo * 2 ^ 52 = A + n.toNat * 0x2631a5cf5d3ed ∧ pair128 qhi qlo < 2 ^ 56 := by
  subst hqhi hqlo
  have hmod := montgomery_limb_zero_mod52 hi0 lo0
  have hsum : pair128 hiS loS =
      pair128 hi0 lo0 +
        ((lo0 * 0x51da312547e1b#64) &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x2631a5cf5d3ed := by
    rw [hA, ← hw, ← hn]; omega
  have heq : pair128 (hiS >>> 52) (((hiS ++ loS : BitVec 128) >>> 52).truncate 64) * 2 ^ 52 =
      A + n.toNat * 0x2631a5cf5d3ed := by
    rw [pair128_extr52_lsr52, hsum, hA, ← hw, ← hn]; omega
  exact ⟨heq, by have := Nat.add_lt_add hb1 hb2; omega⟩

theorem mont_div52_col0 {hi0 lo0 hiS loS qlo n w : BitVec 64} {A M1 M2 : Nat}
    (hA : pair128 hi0 lo0 = A) (hn : n = w &&& 0x000f_ffff_ffff_ffff#64)
    (hw : w = lo0 * 0x51da312547e1b#64)
    (hqlo : qlo = ((hiS ++ loS : BitVec 128) >>> 52).truncate 64)
    (hS : pair128 hiS loS = n.toNat * 0x2631a5cf5d3ed + A)
    (hb1 : A < M1) (hb2 : n.toNat * 0x2631a5cf5d3ed < M2) (hm : M1 + M2 ≤ 2 ^ 108 := by decide) :
    pair128 0#64 qlo * 2 ^ 52 = A + n.toNat * 0x2631a5cf5d3ed ∧ pair128 0#64 qlo < 2 ^ 56 := by
  have ⟨heq, hlt⟩ := mont_div52_col hA hn hw rfl hqlo hS hb1 hb2 hm
  have hhi0 : hiS >>> 52 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    have hp : pair128 hiS loS < 2 ^ 108 := by have := Nat.add_lt_add hb1 hb2; omega
    unfold pair128 at hp; omega
  rw [hhi0] at heq hlt; exact ⟨heq, hlt⟩

theorem mont_div52_col_lo {hi0 lo0 hiS loS qlo n w : BitVec 64} {A M1 M2 : Nat}
    (hA : pair128 hi0 lo0 = A) (hn : n = w &&& 0x000f_ffff_ffff_ffff#64)
    (hw : w = lo0 * 0x51da312547e1b#64)
    (hqlo : qlo = ((hiS ++ loS : BitVec 128) >>> 52).truncate 64)
    (hS : pair128 hiS loS = n.toNat * 0x2631a5cf5d3ed + A)
    (hb1 : A < M1) (hb2 : n.toNat * 0x2631a5cf5d3ed < M2) (hm : M1 + M2 ≤ 2 ^ 108 := by decide) :
    qlo.toNat * 2 ^ 52 = A + n.toNat * 0x2631a5cf5d3ed ∧ qlo.toNat < 2 ^ 56 := by
  have ⟨heq, hlt⟩ := mont_div52_col0 hA hn hw hqlo hS hb1 hb2 hm
  simpa [pair128] using And.intro heq hlt

theorem split52_col {hi lo u qhi qlo : BitVec 64} {A M : Nat}
    (hA : pair128 hi lo = A) (hu : u = lo &&& 0x000f_ffff_ffff_ffff#64)
    (hqhi : qhi = hi >>> 52) (hqlo : qlo = ((hi ++ lo : BitVec 128) >>> 52).truncate 64)
    (hb : A < M) (hm : M ≤ 2 ^ 108 := by decide) :
    u.toNat + pair128 qhi qlo * 2 ^ 52 = A ∧ pair128 qhi qlo < 2 ^ 56 := by
  have heq : u.toNat + pair128 qhi qlo * 2 ^ 52 = A := by
    subst hu hqhi hqlo
    rw [pair128_extr52_lsr52, ← pair128_eq_mod52_add_div52, hA]
  exact ⟨heq, by omega⟩

theorem split52_col_lo {hi lo u qlo : BitVec 64} {A M : Nat}
    (hA : pair128 hi lo = A) (hu : u = lo &&& 0x000f_ffff_ffff_ffff#64)
    (hqlo : qlo = ((hi ++ lo : BitVec 128) >>> 52).truncate 64)
    (hb : A < M) (hm : M ≤ 2 ^ 108 := by decide) :
    u.toNat + qlo.toNat * 2 ^ 52 = A ∧ qlo.toNat < 2 ^ 56 := by
  have hlt116 : pair128 hi lo < 2 ^ 116 := by
    have : 2 ^ 108 ≤ 2 ^ 116 := by decide
    omega
  have heq : u.toNat + qlo.toNat * 2 ^ 52 = A := by
    subst hu hqlo; rw [extr52_toNat_of_lt hi lo hlt116, ← pair128_eq_mod52_add_div52, hA]
  exact ⟨heq, by omega⟩

theorem pair128_split52_last {hi lo u3 u4 : BitVec 64}
    (hu3 : u3 = lo &&& 0x000f_ffff_ffff_ffff#64)
    (hu4 : u4 = ((hi ++ lo : BitVec 128) >>> 52).truncate 64)
    (hbnd : pair128 hi lo < 2 ^ 116) : u3.toNat + u4.toNat * 2 ^ 52 = pair128 hi lo := by
  subst hu3 hu4; rw [extr52_toNat_of_lt hi lo hbnd, ← pair128_eq_mod52_add_div52]

/-! ## 3. 9-Column CIOS Montgomery Polynomial & Modular Reduction Spec -/

private theorem mul5_horner_expand (B x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 : Nat) :
    (x0 + (x1 + (x2 + (x3 + x4 * B) * B) * B) * B) *
      (y0 + (y1 + (y2 + (y3 + y4 * B) * B) * B) * B) =
    x0 * y0 +
    ((x0 * y1 + x1 * y0) +
     ((x0 * y2 + x1 * y1 + x2 * y0) +
      ((x0 * y3 + x1 * y2 + x2 * y1 + x3 * y0) +
       ((x0 * y4 + x1 * y3 + x2 * y2 + x3 * y1 + x4 * y0) +
        ((x1 * y4 + x2 * y3 + x3 * y2 + x4 * y1) +
         ((x2 * y4 + x3 * y3 + x4 * y2) +
          ((x3 * y4 + x4 * y3) + (x4 * y4) * B) * B) * B) * B) * B) * B) * B) * B := by
  have houter : ∀ Y : Nat,
      (x0 + (x1 + (x2 + (x3 + x4 * B) * B) * B) * B) * Y =
      x0 * Y + (x1 * Y + (x2 * Y + (x3 * Y + (x4 * Y) * B) * B) * B) * B := fun Y => by
    simp only [Nat.add_mul, Nat.mul_right_comm _ B Y]
  rw [houter]; simp only [Nat.mul_add, Nat.add_mul, ← Nat.mul_assoc]; omega

private theorem horner5_eq_flat (B x0 x1 x2 x3 x4 : Nat) :
    x0 + x1 * B + x2 * (B * B) + x3 * (B * (B * B)) + x4 * (B * (B * (B * B))) =
      x0 + (x1 + (x2 + (x3 + x4 * B) * B) * B) * B := by
  simp only [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

private theorem cios_poly_chain
    {B a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 n0 n1 n2 n3 n4 L0 L1 L2 L4
     q0 q1 q2 q3 q4 q5 q6 q7 u0 u1 u2 u3 u4 : Nat}
    (e0 : q0 * B = a0 * b0 + n0 * L0)
    (e1 : q1 * B = a1 * b0 + a0 * b1 + n0 * L1 + q0 + n1 * L0)
    (e2 : q2 * B = a0 * b2 + a1 * b1 + a2 * b0 + n0 * L2 + n1 * L1 + q1 + n2 * L0)
    (e3 : q3 * B = a2 * b1 + a1 * b2 + a0 * b3 + a3 * b0 + n1 * L2 + n2 * L1 + q2 + n3 * L0)
    (e4 : q4 * B = a1 * b3 + a2 * b2 + n0 * L4 + a3 * b1 + a0 * b4 + a4 * b0 + n2 * L2 + n3 * L1 + q3 + n4 * L0)
    (e5 : u0 + q5 * B = a3 * b2 + a2 * b3 + a1 * b4 + a4 * b1 + n1 * L4 + n3 * L2 + n4 * L1 + q4)
    (e6 : u1 + q6 * B = a2 * b4 + a3 * b3 + a4 * b2 + n2 * L4 + n4 * L2 + q5)
    (e7 : u2 + q7 * B = a4 * b3 + a3 * b4 + n3 * L4 + q6)
    (e8 : u3 + u4 * B = a4 * b4 + n4 * L4 + q7) :
    (u0 + (u1 + (u2 + (u3 + u4 * B) * B) * B) * B) * (B * B * B * B * B) =
      (a0 + (a1 + (a2 + (a3 + a4 * B) * B) * B) * B) *
        (b0 + (b1 + (b2 + (b3 + b4 * B) * B) * B) * B) +
      (n0 + (n1 + (n2 + (n3 + n4 * B) * B) * B) * B) *
        (L0 + (L1 + (L2 + (0 + L4 * B) * B) * B) * B) := by
  rw [mul5_horner_expand B a0 a1 a2 a3 a4 b0 b1 b2 b3 b4,
      mul5_horner_expand B n0 n1 n2 n3 n4 L0 L1 L2 0 L4]
  simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add]
  have c1 := congrArg (· * B) e1; have c2 := congrArg (· * B * B) e2
  have c3 := congrArg (· * B * B * B) e3; have c4 := congrArg (· * B * B * B * B) e4
  have c5 := congrArg (· * B * B * B * B * B) e5; have c6 := congrArg (· * B * B * B * B * B * B) e6
  have c7 := congrArg (· * B * B * B * B * B * B * B) e7
  have c8 := congrArg (· * B * B * B * B * B * B * B * B) e8
  simp only [Nat.add_mul, ← Nat.mul_assoc] at e0 c1 c2 c3 c4 c5 c6 c7 c8 ⊢; omega

/-- Complete 9-column CIOS Montgomery pre-reduction theorem. -/
theorem cios_montgomery_mod_spec
    {a b : Scalar52} {n0 n1 n2 n3 n4 q0 q1 q2 q3 q4 q5 q6 q7 : Nat}
    {u0 u1 u2 u3 u4 : BitVec 64}
    (hn0 : n0 < 2 ^ 52) (hn1 : n1 < 2 ^ 52) (hn2 : n2 < 2 ^ 52)
    (hn3 : n3 < 2 ^ 52) (hn4 : n4 < 2 ^ 52)
    (hab : scalar52Val a * scalar52Val b < pow2_260 * edOrderL)
    (e0 : q0 * 2 ^ 52 = a.l0.toNat * b.l0.toNat + n0 * 0x2631a5cf5d3ed)
    (e1 : q1 * 2 ^ 52 = a.l1.toNat * b.l0.toNat + a.l0.toNat * b.l1.toNat + n0 * 0xdea2f79cd6581 + q0 + n1 * 0x2631a5cf5d3ed)
    (e2 : q2 * 2 ^ 52 = a.l0.toNat * b.l2.toNat + a.l1.toNat * b.l1.toNat + a.l2.toNat * b.l0.toNat + n0 * 0x14def9 + n1 * 0xdea2f79cd6581 + q1 + n2 * 0x2631a5cf5d3ed)
    (e3 : q3 * 2 ^ 52 = a.l2.toNat * b.l1.toNat + a.l1.toNat * b.l2.toNat + a.l0.toNat * b.l3.toNat + a.l3.toNat * b.l0.toNat + n1 * 0x14def9 + n2 * 0xdea2f79cd6581 + q2 + n3 * 0x2631a5cf5d3ed)
    (e4 : q4 * 2 ^ 52 = a.l1.toNat * b.l3.toNat + a.l2.toNat * b.l2.toNat + n0 * 0x100000000000 + a.l3.toNat * b.l1.toNat + a.l0.toNat * b.l4.toNat + a.l4.toNat * b.l0.toNat + n2 * 0x14def9 + n3 * 0xdea2f79cd6581 + q3 + n4 * 0x2631a5cf5d3ed)
    (e5 : u0.toNat + q5 * 2 ^ 52 = a.l3.toNat * b.l2.toNat + a.l2.toNat * b.l3.toNat + a.l1.toNat * b.l4.toNat + a.l4.toNat * b.l1.toNat + n1 * 0x100000000000 + n3 * 0x14def9 + n4 * 0xdea2f79cd6581 + q4)
    (e6 : u1.toNat + q6 * 2 ^ 52 = a.l2.toNat * b.l4.toNat + a.l3.toNat * b.l3.toNat + a.l4.toNat * b.l2.toNat + n2 * 0x100000000000 + n4 * 0x14def9 + q5)
    (e7 : u2.toNat + q7 * 2 ^ 52 = a.l4.toNat * b.l3.toNat + a.l3.toNat * b.l4.toNat + n3 * 0x100000000000 + q6)
    (e8 : u3.toNat + u4.toNat * 2 ^ 52 = a.l4.toNat * b.l4.toNat + n4 * 0x100000000000 + q7) :
    u4.toNat < 2 ^ 46 ∧
    scalar52Val ⟨u0, u1, u2, u3, u4⟩ < 2 * edOrderL ∧
    (scalar52Val ⟨u0, u1, u2, u3, u4⟩ * pow2_260) % edOrderL =
      (scalar52Val a * scalar52Val b) % edOrderL := by
  have hp1 : 2 ^ 52 * 2 ^ 52 = (2 ^ 104 : Nat) := by decide
  have hp2 : 2 ^ 52 * (2 ^ 52 * 2 ^ 52) = (2 ^ 156 : Nat) := by decide
  have hp3 : 2 ^ 52 * (2 ^ 52 * (2 ^ 52 * 2 ^ 52)) = (2 ^ 208 : Nat) := by decide
  have hp5 : 2 ^ 52 * 2 ^ 52 * 2 ^ 52 * 2 ^ 52 * 2 ^ 52 = pow2_260 := by unfold pow2_260; decide
  have hval_h : ∀ x : Scalar52, scalar52Val x =
      x.l0.toNat + (x.l1.toNat + (x.l2.toNat + (x.l3.toNat + x.l4.toNat * 2 ^ 52) * 2 ^ 52) * 2 ^ 52) * 2 ^ 52 := by
    intro x; unfold scalar52Val; rw [← hp1, ← hp2, ← hp3]; exact horner5_eq_flat (2 ^ 52) _ _ _ _ _
  have hL : (0x2631a5cf5d3ed + (0xdea2f79cd6581 + (0x14def9 + (0 + 0x100000000000 * 2 ^ 52) * 2 ^ 52) * 2 ^ 52) * 2 ^ 52 : Nat) =
      edOrderL := by unfold edOrderL; decide
  let nS : Scalar52 := ⟨BitVec.ofNat 64 n0, BitVec.ofNat 64 n1, BitVec.ofNat 64 n2, BitVec.ofNat 64 n3, BitVec.ofNat 64 n4⟩
  have hn_eq : ∀ (x : Nat), x < 2 ^ 52 → (BitVec.ofNat 64 x).toNat = x := fun x hx => by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hx (by decide))]
  have hn_horner : n0 + (n1 + (n2 + (n3 + n4 * 2 ^ 52) * 2 ^ 52) * 2 ^ 52) * 2 ^ 52 = scalar52Val nS := by
    rw [hval_h nS]; dsimp only [nS]
    rw [hn_eq n0 hn0, hn_eq n1 hn1, hn_eq n2 hn2, hn_eq n3 hn3, hn_eq n4 hn4]
  have hn_lt : scalar52Val nS < pow2_260 := scalar52Val_lt_pow2_260
    ⟨by dsimp [nS]; rw [hn_eq _ hn0]; exact hn0, by dsimp [nS]; rw [hn_eq _ hn1]; exact hn1,
     by dsimp [nS]; rw [hn_eq _ hn2]; exact hn2, by dsimp [nS]; rw [hn_eq _ hn3]; exact hn3,
     by dsimp [nS]; rw [hn_eq _ hn4]; exact hn4⟩
  have hpoly := cios_poly_chain (B := 2 ^ 52) e0 e1 e2 e3 e4 e5 e6 e7 e8
  rw [← hval_h ⟨u0, u1, u2, u3, u4⟩, hp5, ← hval_h a, ← hval_h b, hn_horner, hL] at hpoly
  have hU_mul_lt : scalar52Val ⟨u0, u1, u2, u3, u4⟩ * pow2_260 < (2 * edOrderL) * pow2_260 := by
    rw [hpoly, Nat.two_mul, Nat.add_mul, Nat.mul_comm edOrderL pow2_260]
    exact Nat.add_lt_add_of_lt_of_le hab (Nat.mul_le_mul_right edOrderL (Nat.le_of_lt hn_lt))
  have hU_lt : scalar52Val ⟨u0, u1, u2, u3, u4⟩ < 2 * edOrderL :=
    Nat.lt_of_mul_lt_mul_right hU_mul_lt
  have hu4_lt : u4.toNat < 2 ^ 46 := by
    have h2L_lt : 2 * edOrderL < 2 ^ 46 * 2 ^ 208 := by unfold edOrderL; decide
    have hle : u4.toNat * 2 ^ 208 ≤ scalar52Val ⟨u0, u1, u2, u3, u4⟩ := Nat.le_add_left _ _
    exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt hle (Nat.lt_trans hU_lt h2L_lt))
  exact ⟨hu4_lt, hU_lt, by rw [hpoly, Nat.add_mul_mod_self_right]⟩

/-- Deduce `scalar52Val out = (A * B * rInvModL) % edOrderL` and `(scalar52Val out * 2^260) % edOrderL = (A * B) % edOrderL`
    from `Scalar52Canonical out` and `(scalar52Val out * pow2_260) % edOrderL = (A * B) % edOrderL`. -/
theorem montgomery_out_eq_mod {out : Scalar52} {ab : Nat}
    (hcan : Scalar52Canonical out)
    (hmod : (scalar52Val out * pow2_260) % edOrderL = ab % edOrderL) :
    scalar52Val out = (ab * rInvModL) % edOrderL ∧
    (scalar52Val out * 2 ^ 260) % edOrderL = ab % edOrderL := by
  refine ⟨?_, by rwa [← pow2_260_eq]⟩
  calc scalar52Val out
      = scalar52Val out % edOrderL := (Nat.mod_eq_of_lt hcan.2).symm
    _ = (scalar52Val out * 1) % edOrderL := by rw [Nat.mul_one]
    _ = (scalar52Val out * ((pow2_260 * rInvModL) % edOrderL)) % edOrderL := by rw [rInvModL_spec]
    _ = (scalar52Val out * (pow2_260 * rInvModL)) % edOrderL := by rw [Nat.mul_mod_mod]
    _ = ((scalar52Val out * pow2_260) * rInvModL) % edOrderL := by rw [Nat.mul_assoc]
    _ = (((scalar52Val out * pow2_260) % edOrderL) * rInvModL) % edOrderL := by rw [Nat.mod_mul_mod]
    _ = ((ab % edOrderL) * rInvModL) % edOrderL := by rw [hmod]
    _ = (ab * rInvModL) % edOrderL := by rw [Nat.mod_mul_mod]

/-! ## 4. Constant-Time Conditional Subtraction Mod `edOrderL` (`condSubL_spec`) -/

private theorem sshiftRight63_eq_neg_ushr63 (d : BitVec 64) :
    d.sshiftRight 63 = 0#64 - (d >>> 63) ∧ (d >>> 63).toNat ≤ 1 := by
  have hd := d.isLt
  have hu : (d >>> 63).toNat = d.toNat / 2 ^ 63 := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have h64 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  have h63 : (2 ^ 63 : Nat) = 9223372036854775808 := by decide
  refine ⟨?_, by omega⟩
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_sshiftRight]
  have hni : ¬(64 ≤ i) := by omega
  simp only [hni, decide_false, Bool.not_false, Bool.true_and]
  have hlhs : (if 63 + i < 64 then d.getLsbD (63 + i) else d.msb) = d.msb := by
    by_cases h0 : i = 0
    · subst h0; simp [BitVec.msb_eq_getLsbD_last]
    · simp [show ¬(63 + i < 64) by omega]
  rw [hlhs]
  have hmsb : d.msb = decide (2 ^ 63 ≤ d.toNat) := by
    rw [BitVec.msb_eq_getLsbD_last]; change d.toNat.testBit 63 = decide (2 ^ 63 ≤ d.toNat)
    rw [Nat.testBit_eq_decide_div_mod_eq, show d.toNat / 2 ^ 63 % 2 = d.toNat / 2 ^ 63 by omega]
    by_cases h63' : 2 ^ 63 ≤ d.toNat
    · have hdv : d.toNat / 2 ^ 63 = 1 := by rw [h63] at h63' ⊢; rw [h64] at hd; omega
      simp [h63', hdv]
    · have hdv : d.toNat / 2 ^ 63 = 0 := by rw [h63] at h63' ⊢; omega
      simp [h63', hdv]
  by_cases h63' : 2 ^ 63 ≤ d.toNat
  · have hd1 : d >>> 63 = 1#64 := BitVec.eq_of_toNat_eq (by
      rw [hu]; change d.toNat / 2 ^ 63 = 1; rw [h63] at h63' ⊢; rw [h64] at hd; omega)
    rw [hmsb, hd1, show (0#64 - 1#64 : BitVec 64) = BitVec.allOnes 64 by decide, BitVec.getLsbD_allOnes]
    simp [h63', hi]
  · have hd0 : d >>> 63 = 0#64 := BitVec.eq_of_toNat_eq (by
      rw [hu]; change d.toNat / 2 ^ 63 = 0; rw [h63] at h63' ⊢; omega)
    rw [hmsb, hd0]; simp [h63', hi]

private theorem subL_limb_step {u d : BitVec 64} {b Lk : Nat} (hu : u.toNat < 2 ^ 52)
    (hb : b ≤ 1) (hLk : Lk < 2 ^ 52)
    (hd : d = (u + (0#64 - BitVec.ofNat 64 b)) + (0#64 - BitVec.ofNat 64 Lk)) :
    d.sshiftRight 63 = 0#64 - BitVec.ofNat 64 (d >>> 63).toNat ∧
    (d >>> 63).toNat ≤ 1 ∧ (d &&& 0x000f_ffff_ffff_ffff#64).toNat < 2 ^ 52 ∧
    u.toNat + (d >>> 63).toNat * 2 ^ 52 = (d &&& 0x000f_ffff_ffff_ffff#64).toNat + b + Lk := by
  obtain ⟨hasr, hb'⟩ := sshiftRight63_eq_neg_ushr63 d
  have hd_eq : d >>> 63 = BitVec.ofNat 64 (d >>> 63).toNat :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hb' (by decide))])
  have hr_lt : (d &&& 0x000f_ffff_ffff_ffff#64).toNat < 2 ^ 52 := by
    rw [bv64_and_mask52_toNat]; exact Nat.mod_lt _ (by decide)
  have hb_bv : (BitVec.ofNat 64 b).toNat = b := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hb (by decide))]
  have hLk_bv : (BitVec.ofNat 64 Lk).toNat = Lk := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hLk (by decide))]
  have h64 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  have h63 : (2 ^ 63 : Nat) = 9223372036854775808 := by decide
  have h52 : (2 ^ 52 : Nat) = 4503599627370496 := by decide
  have hd_nat : d.toNat =
      if b + Lk ≤ u.toNat then u.toNat - b - Lk else 2 ^ 64 + u.toNat - b - Lk := by
    rw [hd, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_sub,
        hb_bv, hLk_bv, show (0#64 : BitVec 64).toNat = 0 from rfl]
    by_cases hge : b + Lk ≤ u.toNat <;> simp only [hge, ↓reduceIte] <;> omega
  have hb'_val : (d >>> 63).toNat = if b + Lk ≤ u.toNat then 0 else 1 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hd_nat]
    by_cases hge : b + Lk ≤ u.toNat <;> simp only [hge, ↓reduceIte] <;> omega
  have hr_val : (d &&& 0x000f_ffff_ffff_ffff#64).toNat =
      if b + Lk ≤ u.toNat then u.toNat - b - Lk else 2 ^ 52 + u.toNat - b - Lk := by
    rw [bv64_and_mask52_toNat, hd_nat]
    by_cases hge : b + Lk ≤ u.toNat <;> simp only [hge, ↓reduceIte] <;> omega
  refine ⟨by rwa [← hd_eq], hb', hr_lt, ?_⟩
  rw [hb'_val, hr_val]; by_cases hge : b + Lk ≤ u.toNat <;> simp only [hge, ↓reduceIte] <;> omega

private theorem radix_sub_chain {B u0 u1 u2 u3 u4 r0 r1 r2 r3 r4 b1 b2 b3 b4 b5 L0 L1 L2 L4 : Nat}
    (h0 : u0 + b1 * B = r0 + 0 + L0) (h1 : u1 + b2 * B = r1 + b1 + L1)
    (h2 : u2 + b3 * B = r2 + b2 + L2) (h3 : u3 + b4 * B = r3 + b3 + 0)
    (h4 : u4 + b5 * B = r4 + b4 + L4) :
    (u0 + u1 * B + u2 * (B * B) + u3 * (B * (B * B)) + u4 * (B * (B * (B * B)))) +
      b5 * (B * (B * (B * (B * B)))) =
    (r0 + r1 * B + r2 * (B * B) + r3 * (B * (B * B)) + r4 * (B * (B * (B * B)))) +
      (L0 + L1 * B + L2 * (B * B) + L4 * (B * (B * (B * B)))) := by
  have e1 := congrArg (· * B) h1; have e2 := congrArg (· * (B * B)) h2
  have e3 := congrArg (· * (B * (B * B))) h3; have e4 := congrArg (· * (B * (B * (B * B)))) h4
  simp only [Nat.add_mul, Nat.mul_assoc, Nat.add_zero] at h0 e1 e2 e3 e4 ⊢; omega

/-- Universal constant-time conditional subtraction mod `edOrderL` (`u - L` + `black_box` + masked add-back),
    expressed with opaque variables and equality hypotheses (defaulted `:= rfl`) so zero `let` expansion occurs. -/
theorem condSubL_spec
    {u0 u1 u2 u3 u4 d0 d1 d2 d3 d4 r0 r1 r2 r3 mask s0 s1 s2 s3 s4 : BitVec 64}
    {out : Scalar52}
    (hu0 : u0.toNat < 2 ^ 52) (hu1 : u1.toNat < 2 ^ 52) (hu2 : u2.toNat < 2 ^ 52)
    (hu3 : u3.toNat < 2 ^ 52) (hu4 : u4.toNat < 2 ^ 46)
    (hU : scalar52Val ⟨u0, u1, u2, u3, u4⟩ < 2 * edOrderL)
    (hd0 : d0 = u0 + 0xfffd9ce5a30a2c13#64 := by rfl)
    (hd1 : d1 = (u1 + d0.sshiftRight 63) + 0xfff215d086329a7f#64 := by rfl)
    (hd2 : d2 = (u2 + d1.sshiftRight 63) + 0xffffffffffeb2107#64 := by rfl)
    (hd3 : d3 = u3 + d2.sshiftRight 63 := by rfl)
    (hd4 : d4 = (u4 + d3.sshiftRight 63) + 0xfffff00000000000#64 := by rfl)
    (hr0 : r0 = d0 &&& 0x000f_ffff_ffff_ffff#64 := by rfl)
    (hr1 : r1 = d1 &&& 0x000f_ffff_ffff_ffff#64 := by rfl)
    (hr2 : r2 = d2 &&& 0x000f_ffff_ffff_ffff#64 := by rfl)
    (hr3 : r3 = d3 &&& 0x000f_ffff_ffff_ffff#64 := by rfl)
    (hmask : mask = 0#64 - (((d4 >>> 63).truncate 8).zeroExtend 64) := by rfl)
    (hs0_def : s0 = r0 + (mask &&& 0x2631a5cf5d3ed#64) := by rfl)
    (hs1_def : s1 = (mask &&& 0xdea2f79cd6581#64) + (s0 >>> 52) + r1 := by rfl)
    (hs2_def : s2 = (r2 + (mask &&& 0x14def9#64)) + (s1 >>> 52) := by rfl)
    (hs3_def : s3 = r3 + (s2 >>> 52) := by rfl)
    (hs4_def : s4 = (d4 + (mask &&& 0x100000000000#64)) + (s3 >>> 52) := by rfl)
    (hout_def : out = ⟨s0 &&& 0x000f_ffff_ffff_ffff#64, s1 &&& 0x000f_ffff_ffff_ffff#64,
      s2 &&& 0x000f_ffff_ffff_ffff#64, s3 &&& 0x000f_ffff_ffff_ffff#64,
      s4 &&& 0x000f_ffff_ffff_ffff#64⟩ := by rfl) :
    Scalar52Canonical out ∧
    scalar52Val out = scalar52Val ⟨u0, u1, u2, u3, u4⟩ % edOrderL ∧
    s0.toNat % 2 ^ 52 = out.l0.toNat ∧ s1.toNat % 2 ^ 52 = out.l1.toNat ∧
    s2.toNat % 2 ^ 52 = out.l2.toNat ∧ s3.toNat % 2 ^ 52 = out.l3.toNat ∧
    s4 = out.l4 := by
  have hd0_eq : d0 = (u0 + (0#64 - BitVec.ofNat 64 0)) + (0#64 - BitVec.ofNat 64 0x2631a5cf5d3ed) := by
    rw [hd0, show (0#64 - BitVec.ofNat 64 0 : BitVec 64) = 0#64 by decide,
        show (0#64 - BitVec.ofNat 64 0x2631a5cf5d3ed : BitVec 64) = 0xfffd9ce5a30a2c13#64 by decide,
        BitVec.add_zero]
  obtain ⟨hasr0, hb1, hr0_lt, heq0⟩ := subL_limb_step hu0 (by decide) (by decide) hd0_eq
  rw [← hr0] at hr0_lt heq0
  have hd1_eq : d1 = (u1 + (0#64 - BitVec.ofNat 64 (d0 >>> 63).toNat)) + (0#64 - BitVec.ofNat 64 0xdea2f79cd6581) := by
    rw [hd1, hasr0, show (0#64 - BitVec.ofNat 64 0xdea2f79cd6581 : BitVec 64) = 0xfff215d086329a7f#64 by decide]
  obtain ⟨hasr1, hb2, hr1_lt, heq1⟩ := subL_limb_step hu1 hb1 (by decide) hd1_eq
  rw [← hr1] at hr1_lt heq1
  have hd2_eq : d2 = (u2 + (0#64 - BitVec.ofNat 64 (d1 >>> 63).toNat)) + (0#64 - BitVec.ofNat 64 0x14def9) := by
    rw [hd2, hasr1, show (0#64 - BitVec.ofNat 64 0x14def9 : BitVec 64) = 0xffffffffffeb2107#64 by decide]
  obtain ⟨hasr2, hb3, hr2_lt, heq2⟩ := subL_limb_step hu2 hb2 (by decide) hd2_eq
  rw [← hr2] at hr2_lt heq2
  have hd3_eq : d3 = (u3 + (0#64 - BitVec.ofNat 64 (d2 >>> 63).toNat)) + (0#64 - BitVec.ofNat 64 0) := by
    rw [hd3, hasr2]; simp
  obtain ⟨hasr3, hb4, hr3_lt, heq3⟩ := subL_limb_step hu3 hb3 (by decide) hd3_eq
  rw [← hr3] at hr3_lt heq3
  have hd4_eq : d4 = (u4 + (0#64 - BitVec.ofNat 64 (d3 >>> 63).toNat)) + (0#64 - BitVec.ofNat 64 0x100000000000) := by
    rw [hd4, hasr3, show (0#64 - BitVec.ofNat 64 0x100000000000 : BitVec 64) = 0xfffff00000000000#64 by decide]
  have hu4_52 : u4.toNat < 2 ^ 52 := Nat.lt_trans hu4 (by decide)
  obtain ⟨_, hb5, hr4_lt, heq4⟩ := subL_limb_step hu4_52 hb4 (by decide) hd4_eq
  generalize hr4_def : (d4 &&& 0x000f_ffff_ffff_ffff#64) = r4 at hr4_lt heq4
  have hchain : scalar52Val ⟨u0, u1, u2, u3, u4⟩ + (d4 >>> 63).toNat * pow2_260 =
      scalar52Val ⟨r0, r1, r2, r3, r4⟩ + edOrderL := by
    have hc := radix_sub_chain (B := 2 ^ 52) heq0 heq1 heq2 heq3 heq4
    have hL : (0x2631a5cf5d3ed + 0xdea2f79cd6581 * 2 ^ 52 +
        0x14def9 * (2 ^ 52 * 2 ^ 52) +
        0x100000000000 * (2 ^ 52 * (2 ^ 52 * (2 ^ 52 * 2 ^ 52))) : Nat) = edOrderL := by
      unfold edOrderL; decide
    have hp1 : 2 ^ 52 * 2 ^ 52 = (2 ^ 104 : Nat) := by decide
    have hp2 : 2 ^ 52 * (2 ^ 52 * 2 ^ 52) = (2 ^ 156 : Nat) := by decide
    have hp3 : 2 ^ 52 * (2 ^ 52 * (2 ^ 52 * 2 ^ 52)) = (2 ^ 208 : Nat) := by decide
    have hp4 : 2 ^ 52 * (2 ^ 52 * (2 ^ 52 * (2 ^ 52 * 2 ^ 52))) = pow2_260 := by
      unfold pow2_260; decide
    rw [hL, hp1, hp2, hp3, hp4] at hc
    exact hc
  have hb5_cases : (d4 >>> 63).toNat = 0 ∨ (d4 >>> 63).toNat = 1 := by omega
  rcases hb5_cases with hb5_0 | hb5_1
  · -- Case `U >= edOrderL`: borrow `(d4 >>> 63) = 0`, `mask = 0`
    have hd4_bv0 : d4 >>> 63 = 0#64 := BitVec.eq_of_toNat_eq (by simpa using hb5_0)
    have hmask0 : mask = 0#64 := by rw [hmask, hd4_bv0]; decide
    have hs0 : s0 = r0 := by rw [hs0_def, hmask0]; simp
    have hs0_shr : s0 >>> 52 = 0#64 := BitVec.eq_of_toNat_eq (by
      rw [hs0, bv64_ushr52_toNat]; exact Nat.div_eq_of_lt hr0_lt)
    have hs1 : s1 = r1 := by rw [hs1_def, hmask0, hs0_shr]; simp
    have hs1_shr : s1 >>> 52 = 0#64 := BitVec.eq_of_toNat_eq (by
      rw [hs1, bv64_ushr52_toNat]; exact Nat.div_eq_of_lt hr1_lt)
    have hs2 : s2 = r2 := by rw [hs2_def, hmask0, hs1_shr]; simp
    have hs2_shr : s2 >>> 52 = 0#64 := BitVec.eq_of_toNat_eq (by
      rw [hs2, bv64_ushr52_toNat]; exact Nat.div_eq_of_lt hr2_lt)
    have hs3 : s3 = r3 := by rw [hs3_def, hs2_shr]; simp
    have hs3_shr : s3 >>> 52 = 0#64 := BitVec.eq_of_toNat_eq (by
      rw [hs3, bv64_ushr52_toNat]; exact Nat.div_eq_of_lt hr3_lt)
    have hs4 : s4 = d4 := by rw [hs4_def, hmask0, hs3_shr]; simp
    have heq4' : u4.toNat = r4.toNat + (d3 >>> 63).toNat + 0x100000000000 := by
      have h := heq4; rw [hb5_0, Nat.zero_mul, Nat.add_zero] at h; exact h
    have hr4_lt46 : r4.toNat < 2 ^ 46 :=
      Nat.lt_of_le_of_lt (Nat.le.intro (k := (d3 >>> 63).toNat + 0x100000000000) (by rw [← Nat.add_assoc]; exact heq4'.symm)) hu4
    have hd4_eq_r4 : d4 = r4 := by
      have hge_u4 : (d3 >>> 63).toNat + 0x100000000000 ≤ u4.toNat :=
        Nat.le.intro (k := r4.toNat) (by rw [Nat.add_comm _ r4.toNat, ← Nat.add_assoc]; exact heq4'.symm)
      apply BitVec.eq_of_toNat_eq
      have hd4_nat : d4.toNat = u4.toNat - (d3 >>> 63).toNat - 0x100000000000 := by
        rw [hd4_eq, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_sub]
        simp only [BitVec.toNat_ofNat]
        generalize (u4.toNat) = U4, ((d3 >>> 63).toNat) = B3 at hu4 hb4 hge_u4 ⊢
        have h64 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
        have h46 : (2 ^ 46 : Nat) = 70368744177664 := by decide
        have hc44 : (17592186044416 : Nat) % 18446744073709551616 = 17592186044416 := by decide
        have hc0 : (0 : Nat) % 18446744073709551616 = 0 := rfl
        simp only [h64, h46, hc44, hc0] at hu4 ⊢
        omega
      have hsub_lt : u4.toNat - (d3 >>> 63).toNat - 0x100000000000 < 2 ^ 52 :=
        Nat.lt_of_le_of_lt (Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _)) hu4_52
      rw [← hr4_def, bv64_and_mask52_toNat, hd4_nat, Nat.mod_eq_of_lt hsub_lt]
    have hmask_id : ∀ (x : BitVec 64), x.toNat < 2 ^ 52 → x &&& 0x000f_ffff_ffff_ffff#64 = x := fun x hx =>
      BitVec.eq_of_toNat_eq (by rw [bv64_and_mask52_toNat, Nat.mod_eq_of_lt hx])
    have hout_eq_r : out = ⟨r0, r1, r2, r3, r4⟩ := by
      rw [hout_def, hs0, hs1, hs2, hs3, hs4, hd4_eq_r4,
          hmask_id r0 hr0_lt, hmask_id r1 hr1_lt, hmask_id r2 hr2_lt, hmask_id r3 hr3_lt, hmask_id r4 hr4_lt]
    have hout_val : scalar52Val out + edOrderL = scalar52Val ⟨u0, u1, u2, u3, u4⟩ := by
      rw [hout_eq_r, ← hchain, hb5_0, Nat.zero_mul, Nat.add_zero]
    have hout_lt_L : scalar52Val out < edOrderL :=
      Nat.lt_of_add_lt_add_right (by rw [hout_val, ← Nat.two_mul]; exact hU)
    have hout_mod : scalar52Val out = scalar52Val ⟨u0, u1, u2, u3, u4⟩ % edOrderL := by
      rw [← hout_val, Nat.add_mod_right, Nat.mod_eq_of_lt hout_lt_L]
    rw [hout_eq_r] at hout_lt_L hout_mod ⊢
    exact ⟨⟨⟨hr0_lt, hr1_lt, hr2_lt, hr3_lt, Nat.lt_trans hr4_lt46 (by decide)⟩, hout_lt_L⟩, hout_mod,
      by rw [hs0]; exact Nat.mod_eq_of_lt hr0_lt, by rw [hs1]; exact Nat.mod_eq_of_lt hr1_lt,
      by rw [hs2]; exact Nat.mod_eq_of_lt hr2_lt, by rw [hs3]; exact Nat.mod_eq_of_lt hr3_lt,
      by rw [hs4, hd4_eq_r4]⟩
  · -- Case `U < edOrderL`: borrow `(d4 >>> 63) = 1`, `mask = all-ones`, limbs recover `u0..u4`!
    have hd4_bv1 : d4 >>> 63 = 1#64 := BitVec.eq_of_toNat_eq (by simpa using hb5_1)
    have hmask1 : mask = 0xffff_ffff_ffff_ffff#64 := by rw [hmask, hd4_bv1]; decide
    have hand_all : ∀ c : BitVec 64, 0xffff_ffff_ffff_ffff#64 &&& c = c := fun c => by
      rw [BitVec.and_comm]; exact BitVec.and_allOnes
    have h64 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
    have h52 : (2 ^ 52 : Nat) = 4503599627370496 := by decide
    have hs0_nat : s0.toNat = u0.toNat + (d0 >>> 63).toNat * 2 ^ 52 := by
      rw [hs0_def, hmask1, hand_all, BitVec.toNat_add, show (0x2631a5cf5d3ed#64 : BitVec 64).toNat = 0x2631a5cf5d3ed by decide]
      simp only [h64, h52] at hr0_lt hu0 heq0 ⊢; omega
    have hs0_shr : (s0 >>> 52).toNat = (d0 >>> 63).toNat := by
      rw [bv64_ushr52_toNat, hs0_nat, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt hu0, Nat.zero_add]
    have hs1_nat : s1.toNat = u1.toNat + (d1 >>> 63).toNat * 2 ^ 52 := by
      rw [hs1_def, hmask1, hand_all, BitVec.toNat_add, BitVec.toNat_add, hs0_shr,
          show (0xdea2f79cd6581#64 : BitVec 64).toNat = 0xdea2f79cd6581 by decide]
      simp only [h64, h52] at hr1_lt hu1 heq1 ⊢; omega
    have hs1_shr : (s1 >>> 52).toNat = (d1 >>> 63).toNat := by
      rw [bv64_ushr52_toNat, hs1_nat, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt hu1, Nat.zero_add]
    have hs2_nat : s2.toNat = u2.toNat + (d2 >>> 63).toNat * 2 ^ 52 := by
      rw [hs2_def, hmask1, hand_all, BitVec.toNat_add, BitVec.toNat_add, hs1_shr,
          show (0x14def9#64 : BitVec 64).toNat = 0x14def9 by decide]
      simp only [h64, h52] at hr2_lt hu2 heq2 ⊢; omega
    have hs2_shr : (s2 >>> 52).toNat = (d2 >>> 63).toNat := by
      rw [bv64_ushr52_toNat, hs2_nat, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt hu2, Nat.zero_add]
    have hs3_nat : s3.toNat = u3.toNat + (d3 >>> 63).toNat * 2 ^ 52 := by
      rw [hs3_def, BitVec.toNat_add, hs2_shr]; simp only [h64, h52] at hr3_lt hu3 heq3 ⊢; omega
    have hs3_shr : s3 >>> 52 = BitVec.ofNat 64 (d3 >>> 63).toNat :=
      BitVec.eq_of_toNat_eq (by
        rw [bv64_ushr52_toNat, hs3_nat, Nat.add_mul_div_right _ _ (by decide),
            Nat.div_eq_of_lt hu3, Nat.zero_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hb4 (by decide))])
    have hs4_eq : s4 = u4 := by
      rw [hs4_def, hmask1, hand_all, hs3_shr, hd4_eq]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_sub]
      simp only [BitVec.toNat_ofNat]
      have h46 : (2 ^ 46 : Nat) = 70368744177664 := by decide
      have hc44 : (17592186044416 : Nat) % 18446744073709551616 = 17592186044416 := by decide
      simp only [h64, h46, hc44, show (0 : Nat) % 18446744073709551616 = 0 from rfl] at hu4 ⊢; omega
    have hm_add : ∀ (x c : Nat), x < 2 ^ 52 → (x + c * 2 ^ 52) % 2 ^ 52 = x := fun x c hx => by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]
    have hm_bv : ∀ (s u : BitVec 64) (c : Nat), u.toNat < 2 ^ 52 → s.toNat = u.toNat + c * 2 ^ 52 →
        s &&& 0x000f_ffff_ffff_ffff#64 = u := fun s u c hu hs =>
      BitVec.eq_of_toNat_eq (by rw [bv64_and_mask52_toNat, hs, hm_add _ _ hu])
    have hm4 : s4 &&& 0x000f_ffff_ffff_ffff#64 = u4 := by
      rw [hs4_eq]; exact BitVec.eq_of_toNat_eq (by rw [bv64_and_mask52_toNat, Nat.mod_eq_of_lt hu4_52])
    have hout_eq : out = ⟨u0, u1, u2, u3, u4⟩ := by
      rw [hout_def, hm_bv s0 u0 _ hu0 hs0_nat, hm_bv s1 u1 _ hu1 hs1_nat,
          hm_bv s2 u2 _ hu2 hs2_nat, hm_bv s3 u3 _ hu3 hs3_nat, hm4]
    have hR_lt : scalar52Val ⟨r0, r1, r2, r3, r4⟩ < pow2_260 :=
      scalar52Val_lt_pow2_260 ⟨hr0_lt, hr1_lt, hr2_lt, hr3_lt, hr4_lt⟩
    have hU_lt_L : scalar52Val ⟨u0, u1, u2, u3, u4⟩ < edOrderL := by
      have hc1 := hchain; rw [hb5_1, Nat.one_mul] at hc1
      exact Nat.lt_of_add_lt_add_right (by rw [hc1, Nat.add_comm edOrderL pow2_260]; exact Nat.add_lt_add_right hR_lt edOrderL)
    rw [hout_eq]
    exact ⟨⟨⟨hu0, hu1, hu2, hu3, Nat.lt_trans hu4 (by decide)⟩, hU_lt_L⟩, (Nat.mod_eq_of_lt hU_lt_L).symm,
      by rw [hs0_nat]; exact hm_add _ _ hu0, by rw [hs1_nat]; exact hm_add _ _ hu1,
      by rw [hs2_nat]; exact hm_add _ _ hu2, by rw [hs3_nat]; exact hm_add _ _ hu3, hs4_eq⟩

theorem d2_sub_norm (x : BitVec 64) :
    x - 0x14d000#64 - 0xef9#64 = x + 0xffffffffffeb2107#64 := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl

end LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Base
