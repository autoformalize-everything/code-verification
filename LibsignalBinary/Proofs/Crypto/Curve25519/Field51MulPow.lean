/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base
import GeneratedLean.VDec.Field51MulDecomp
import ProofLib.IPM
import ProofLib.VDec.V2
import LibsignalBinary.Proofs.Crypto.Curve25519.CurveV2Defs

/-!
# Verification of `FieldElement51::mul` and Carry-Chain Helpers (`Field51MulPow`)

Proves `0-sorry` `AbiCallOk` contracts (`fe51_mul_atom_ok`, `fe51_mul_sym_ok`) and 64×64→128
radix-51 carry-chain helpers shared with `Field51Pow` in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.Field51MulPow

open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp Dfrac AbiCallOk ptsTo ptsToUninit ptsToU64 ptsToU128 sepExists
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Common (p25519 fpMul)
open LibsignalBinary.Generated.Crypto (
  rNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 mask51 fe51Bytes fe51PtsTo ptsTo_fe51Bytes_eq fe51Val fe51ToFp Fe51Tight Fe51Wide
  bv64_and_mask51_toNat mod_p25519_fold_255 fe51MulSpec
)
open AtomSep.ABI.V2 (CallSig CallSpec FnSpecAt abiCallOk_of_fnSpecAt_conseq)
open LibsignalBinary.Proofs.Crypto.Curve25519.CurveV2Defs (
  fe51PtsToPair64 fe51Bytes_eq_ptsToPair64 fe51Bytes_split_pair64 fe51Uninit40_pair64 sret2_readArgs
)

export LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (iterFpSq fe51Pow2kSpec)

/-! ## 1. 64×64→128 Limb-Arithmetic & Schoolbook Carry-Chain Lemmas -/

@[expose] def pair128 (hi lo : BitVec 64) : Nat := hi.toNat * 2 ^ 64 + lo.toNat

abbrev umh (x y : BitVec 64) : BitVec 64 :=
  ((x.zeroExtend 128 * y.zeroExtend 128) >>> 64).truncate 64

@[expose] def colStep (hi lo c : BitVec 64) : BitVec 64 × BitVec 64 :=
  let t := lo + c
  ((((if Arm64.ConditionHolds .CC (AtomSep.addPState lo c) then hi else hi + 1#64) ++ t) >>> 51).truncate 64, t)

theorem mul19_toNat {b : BitVec 64} (hb : b.toNat < 2 ^ 54) : (b * 19#64).toNat = 19 * b.toNat := by
  rw [BitVec.toNat_mul, show (19#64 : BitVec 64).toNat = 19 from rfl, Nat.mul_comm, Nat.mod_eq_of_lt]
  have : (2 ^ 54 : Nat) = 18014398509481984 := by decide
  have : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  omega

theorem pair128_mul_umulh (x y : BitVec 64) : pair128 (umh x y) (x * y) = x.toNat * y.toNat := by
  unfold pair128 umh
  have hle128 : (2 ^ 64 : Nat) ≤ 2 ^ 128 := by decide
  have hprod : x.toNat * y.toNat < 2 ^ 128 := by
    simpa [← Nat.pow_add] using Nat.mul_lt_mul'' x.isLt y.isLt
  have h128 : (x.zeroExtend 128 * y.zeroExtend 128).toNat = x.toNat * y.toNat := by
    rw [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.isLt hle128),
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le y.isLt hle128), Nat.mod_eq_of_lt hprod]
  have hhi : (((x.zeroExtend 128 * y.zeroExtend 128) >>> 64).truncate 64).toNat =
      (x.toNat * y.toNat) / 2 ^ 64 := by
    rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
        h128, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (by rw [Nat.div_lt_iff_lt_mul (by decide)]; simpa [← Nat.pow_add] using hprod)
  rw [hhi, BitVec.toNat_mul x y, Nat.mul_comm _ (2 ^ 64), Nat.div_add_mod]

theorem pair128_adds_adc (hi1 lo1 hi2 lo2 : BitVec 64)
    (hbnd : pair128 hi1 lo1 + pair128 hi2 lo2 < 2 ^ 128) :
    pair128 (Arm64.AddWithCarry64 hi1 hi2 (AtomSep.addPState lo1 lo2).c).1 (lo1 + lo2) =
      pair128 hi1 lo1 + pair128 hi2 lo2 := by
  unfold pair128 at hbnd ⊢
  have hlo1 := lo1.isLt; have hlo2 := lo2.isLt; have hhi1 := hi1.isLt; have hhi2 := hi2.isLt
  have h64 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  have h65 : (2 ^ 65 : Nat) = 36893488147419103232 := by decide
  have h128 : (2 ^ 128 : Nat) = 340282366920938463463374607431768211456 := by decide
  have hawc : (Arm64.AddWithCarry64 hi1 hi2 (AtomSep.addPState lo1 lo2).c).1.toNat =
      ((if (AtomSep.addPState lo1 lo2).c then 1 else 0) + (hi2.toNat + hi1.toNat)) % 2 ^ 64 := by
    rw [AtomSep.AddWithCarry64_eq]; unfold AtomSep.AddWithCarry; dsimp only
    rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
    cases (AtomSep.addPState lo1 lo2).c <;>
      simp only [↓reduceIte, Bool.false_eq_true, BitVec.toNat_add, BitVec.toNat_setWidth,
        BitVec.toNat_ofNat] <;> omega
  have hcs : (AtomSep.addPState lo1 lo2).c = decide (2 ^ 64 ≤ lo1.toNat + lo2.toNat) :=
    AtomSep.conditionHolds_CS_addPState lo1 lo2
  rw [hawc, hcs, BitVec.toNat_add]
  by_cases hge : 2 ^ 64 ≤ lo1.toNat + lo2.toNat <;>
    simp only [hge, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true] <;> omega

theorem pair128_adds_cinc (hi1 lo1 c : BitVec 64) (hbnd : pair128 hi1 lo1 + c.toNat < 2 ^ 128) :
    pair128 (if Arm64.ConditionHolds .CC (AtomSep.addPState lo1 c) then hi1 else hi1 + 1#64)
      (lo1 + c) = pair128 hi1 lo1 + c.toNat := by
  unfold pair128 at hbnd ⊢
  have hlo1 := lo1.isLt; have hc_lt := c.isLt; have hhi1 := hi1.isLt
  have h64 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  have h128 : (2 ^ 128 : Nat) = 340282366920938463463374607431768211456 := by decide
  rw [AtomSep.conditionHolds_CC_addPState, BitVec.toNat_add]
  by_cases hlt : lo1.toNat + c.toNat < 2 ^ 64
  · simp only [hlt, decide_true, ↓reduceIte]; omega
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem append64_toNat_eq_pair128 (hi lo : BitVec 64) :
    (hi ++ lo : BitVec 128).toNat = pair128 hi lo := by
  apply Nat.eq_of_testBit_eq; intro i
  change (hi ++ lo : BitVec 128).getLsbD i = (pair128 hi lo).testBit i
  rw [BitVec.getLsbD_append]; unfold pair128
  by_cases hi64 : i < 64
  · simp only [hi64, ↓reduceIte]
    have hmod : (hi.toNat * 2 ^ 64 + lo.toNat) % 2 ^ 64 = lo.toNat := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt lo.isLt]
    have h := congrArg (fun x => x.testBit i) hmod.symm
    rw [Nat.testBit_mod_two_pow] at h
    simpa [BitVec.getLsbD, hi64] using h
  · simp only [hi64, ↓reduceIte]
    have hdiv : (hi.toNat * 2 ^ 64 + lo.toNat) / 2 ^ 64 = hi.toNat := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt lo.isLt, Nat.zero_add]
    have h := congrArg (fun x => x.testBit (i - 64)) hdiv.symm
    rw [Nat.testBit_div_two_pow, show (i - 64) + 64 = i by omega] at h
    exact h

theorem extr_toNat_of_lt (hi lo : BitVec 64) (s : Nat) (hbnd : pair128 hi lo < 2 ^ (s + 64)) :
    (((hi ++ lo : BitVec 128) >>> s).truncate 64).toNat = pair128 hi lo / 2 ^ s := by
  rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      append64_toNat_eq_pair128, Nat.shiftRight_eq_div_pow]
  exact Nat.mod_eq_of_lt (by rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s), Nat.mul_comm, ← Nat.pow_add]; exact hbnd)

theorem extr51_toNat (hi lo : BitVec 64) (hbnd : pair128 hi lo < 2 ^ 115) :
    (((hi ++ lo : BitVec 128) >>> 51).truncate 64).toNat = pair128 hi lo / 2 ^ 51 :=
  extr_toNat_of_lt hi lo 51 hbnd

theorem and51_pair128 (hi lo : BitVec 64) : (lo &&& 0x7ffffffffffff#64).toNat = pair128 hi lo % 2 ^ 51 := by
  change (lo &&& mask51).toNat = pair128 hi lo % 2 ^ 51
  rw [bv64_and_mask51_toNat lo]; unfold pair128
  rw [show (2 ^ 64 : Nat) = 2 ^ 13 * 2 ^ 51 by decide, ← Nat.mul_assoc,
      Nat.add_comm _ lo.toNat, Nat.add_mul_mod_self_right]

theorem colStep_props {hi lo c : BitVec 64} {S C : Nat}
    (hS : pair128 hi lo = S) (hC : c.toNat = C) (hb : S + C < 2 ^ 115) :
    (colStep hi lo c).1.toNat = (S + C) / 2 ^ 51 ∧
    ((colStep hi lo c).2 &&& 0x7ffffffffffff#64).toNat = (S + C) % 2 ^ 51 := by
  have hp : pair128 (if Arm64.ConditionHolds .CC (AtomSep.addPState lo c) then hi else hi + 1#64)
      (lo + c) = S + C := by
    rw [pair128_adds_cinc hi lo c (by rw [hS, hC]; exact Nat.lt_trans hb (by decide)), hS, hC]
  exact ⟨by dsimp only [colStep]; rw [extr51_toNat _ _ (by rw [hp]; exact hb), hp],
    by dsimp only [colStep]; rw [and51_pair128 (if Arm64.ConditionHolds .CC (AtomSep.addPState lo c) then hi else hi + 1#64), hp]⟩

theorem extr63_lsl1_pair128 (hi lo : BitVec 64) (hbnd : pair128 hi lo < 2 ^ 127) :
    pair128 (((hi ++ lo : BitVec 128) >>> 63).truncate 64) (Arm64.shift64 lo .LSL 1) = 2 * pair128 hi lo := by
  have hhi := extr_toNat_of_lt hi lo 63 hbnd
  have hlo : (Arm64.shift64 lo .LSL 1).toNat = (2 * lo.toNat) % 2 ^ 64 := by
    change (lo <<< 1).toNat = (2 * lo.toNat) % 2 ^ 64
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; simp [Nat.mul_comm]
  unfold pair128 at hbnd hhi ⊢; rw [hhi, hlo]
  have h63 : (2 ^ 63 : Nat) = 9223372036854775808 := by decide
  have h64 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  omega

/-- Five pre-folded radix-51 schoolbook column sums of `a * b`. -/
@[expose] def mulCol0 (a b : Fe51) : Nat :=
  a.l4.toNat * (19 * b.l1.toNat) + a.l3.toNat * (19 * b.l2.toNat) +
  a.l2.toNat * (19 * b.l3.toNat) + a.l1.toNat * (19 * b.l4.toNat) + a.l0.toNat * b.l0.toNat
@[expose] def mulCol1 (a b : Fe51) : Nat :=
  a.l4.toNat * (19 * b.l2.toNat) + a.l3.toNat * (19 * b.l3.toNat) +
  a.l2.toNat * (19 * b.l4.toNat) + a.l1.toNat * b.l0.toNat + a.l0.toNat * b.l1.toNat
@[expose] def mulCol2 (a b : Fe51) : Nat :=
  a.l4.toNat * (19 * b.l3.toNat) + a.l3.toNat * (19 * b.l4.toNat) +
  a.l2.toNat * b.l0.toNat + a.l1.toNat * b.l1.toNat + a.l0.toNat * b.l2.toNat
@[expose] def mulCol3 (a b : Fe51) : Nat :=
  a.l4.toNat * (19 * b.l4.toNat) + a.l3.toNat * b.l0.toNat +
  a.l2.toNat * b.l1.toNat + a.l1.toNat * b.l2.toNat + a.l0.toNat * b.l3.toNat
@[expose] def mulCol4 (a b : Fe51) : Nat :=
  a.l4.toNat * b.l0.toNat + a.l3.toNat * b.l1.toNat +
  a.l2.toNat * b.l2.toNat + a.l1.toNat * b.l3.toNat + a.l0.toNat * b.l4.toNat

private theorem mul_pow_term (x c1 y c2 : Nat) : (x * c1) * (y * c2) = (x * y) * (c1 * c2) := by
  rw [Nat.mul_assoc, ← Nat.mul_assoc c1 y c2, Nat.mul_comm c1 y, Nat.mul_assoc y c1 c2, ← Nat.mul_assoc]

private theorem expand_five_by_five (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : Nat) :
    (a0 + a1 * 2 ^ 51 + a2 * 2 ^ 102 + a3 * 2 ^ 153 + a4 * 2 ^ 204) *
      (b0 + b1 * 2 ^ 51 + b2 * 2 ^ 102 + b3 * 2 ^ 153 + b4 * 2 ^ 204) =
    (a0 * b0 + (a1 * b0 + a0 * b1) * 2 ^ 51 + (a2 * b0 + a1 * b1 + a0 * b2) * 2 ^ 102 +
      (a3 * b0 + a2 * b1 + a1 * b2 + a0 * b3) * 2 ^ 153 +
      (a4 * b0 + a3 * b1 + a2 * b2 + a1 * b3 + a0 * b4) * 2 ^ 204) +
    ((a4 * b1 + a3 * b2 + a2 * b3 + a1 * b4) + (a4 * b2 + a3 * b3 + a2 * b4) * 2 ^ 51 +
      (a4 * b3 + a3 * b4) * 2 ^ 102 + (a4 * b4) * 2 ^ 153) * 2 ^ 255 := by
  conv =>
    lhs
    rw [show a0 = a0 * 1 from (Nat.mul_one a0).symm, show b0 = b0 * 1 from (Nat.mul_one b0).symm]
    simp only [Nat.add_mul, Nat.mul_add, mul_pow_term]
  generalize a0 * b0 = p00, a0 * b1 = p01, a0 * b2 = p02, a0 * b3 = p03, a0 * b4 = p04,
    a1 * b0 = p10, a1 * b1 = p11, a1 * b2 = p12, a1 * b3 = p13, a1 * b4 = p14,
    a2 * b0 = p20, a2 * b1 = p21, a2 * b2 = p22, a2 * b3 = p23, a2 * b4 = p24,
    a3 * b0 = p30, a3 * b1 = p31, a3 * b2 = p32, a3 * b3 = p33, a3 * b4 = p34,
    a4 * b0 = p40, a4 * b1 = p41, a4 * b2 = p42, a4 * b3 = p43, a4 * b4 = p44
  omega

theorem mulCols_mod_p25519 (a b : Fe51) :
    (mulCol0 a b + mulCol1 a b * 2 ^ 51 + mulCol2 a b * 2 ^ 102 +
      mulCol3 a b * 2 ^ 153 + mulCol4 a b * 2 ^ 204) % p25519 = fpMul (fe51ToFp a) (fe51ToFp b) := by
  unfold fpMul fe51ToFp; rw [Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod]
  unfold fe51Val; rw [expand_five_by_five, ← mod_p25519_fold_255]
  congr 1; unfold mulCol0 mulCol1 mulCol2 mulCol3 mulCol4
  have hm19 : ∀ x y : Nat, x * (19 * y) = 19 * (x * y) := fun x y => by
    rw [← Nat.mul_assoc, Nat.mul_comm x 19, Nat.mul_assoc]
  simp only [hm19]
  generalize a.l0.toNat * b.l0.toNat = p00, a.l0.toNat * b.l1.toNat = p01,
    a.l0.toNat * b.l2.toNat = p02, a.l0.toNat * b.l3.toNat = p03, a.l0.toNat * b.l4.toNat = p04,
    a.l1.toNat * b.l0.toNat = p10, a.l1.toNat * b.l1.toNat = p11, a.l1.toNat * b.l2.toNat = p12,
    a.l1.toNat * b.l3.toNat = p13, a.l1.toNat * b.l4.toNat = p14, a.l2.toNat * b.l0.toNat = p20,
    a.l2.toNat * b.l1.toNat = p21, a.l2.toNat * b.l2.toNat = p22, a.l2.toNat * b.l3.toNat = p23,
    a.l2.toNat * b.l4.toNat = p24, a.l3.toNat * b.l0.toNat = p30, a.l3.toNat * b.l1.toNat = p31,
    a.l3.toNat * b.l2.toNat = p32, a.l3.toNat * b.l3.toNat = p33, a.l3.toNat * b.l4.toNat = p34,
    a.l4.toNat * b.l0.toNat = p40, a.l4.toNat * b.l1.toNat = p41, a.l4.toNat * b.l2.toNat = p42,
    a.l4.toNat * b.l3.toNat = p43, a.l4.toNat * b.l4.toNat = p44
  omega

/-- Master carry-chain soundness lemma shared by `FieldElement51::mul` and `FieldElement51::pow2k`. -/
theorem radix51_carry_chain {S0 S1 S2 S3 S4 : Nat} {out : Fe51}
    (hS0 : S0 < 2 ^ 115) (hS1 : S1 < 2 ^ 115) (hS2 : S2 < 2 ^ 115)
    (hS3 : S3 < 2 ^ 115) (hS4 : S4 < 6 * 2 ^ 108) {q4 r0 r1 : BitVec 64}
    (hr0 : r0.toNat = S0 % 2 ^ 51) (hr1 : r1.toNat = (S1 + S0 / 2 ^ 51) % 2 ^ 51)
    (hl2 : out.l2.toNat = (S2 + (S1 + S0 / 2 ^ 51) / 2 ^ 51) % 2 ^ 51)
    (hl3 : out.l3.toNat = (S3 + (S2 + (S1 + S0 / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) % 2 ^ 51)
    (hl4 : out.l4.toNat =
      (S4 + (S3 + (S2 + (S1 + S0 / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) % 2 ^ 51)
    (hq4 : q4.toNat =
      (S4 + (S3 + (S2 + (S1 + S0 / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) / 2 ^ 51)
    (hl0 : out.l0 = (r0 + q4 * 19#64) &&& 0x7ffffffffffff#64)
    (hl1 : out.l1 = r1 + ((r0 + q4 * 19#64) >>> 51)) :
    Fe51Tight out ∧
      fe51ToFp out = (S0 + S1 * 2 ^ 51 + S2 * 2 ^ 102 + S3 * 2 ^ 153 + S4 * 2 ^ 204) % p25519 := by
  have hw_val : (r0 + q4 * 19#64).toNat = r0.toNat + 19 * q4.toNat := by
    have hm19 : (19 * q4.toNat) % 2 ^ 64 = 19 * q4.toNat := Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toNat_add, BitVec.toNat_mul, show (19#64 : BitVec 64).toNat = 19 from rfl,
        Nat.mul_comm q4.toNat 19, hm19, Nat.mod_eq_of_lt (by omega)]
  have hl0_nat : out.l0.toNat = (r0.toNat + 19 * q4.toNat) % 2 ^ 51 := by
    rw [hl0]; change ((r0 + q4 * 19#64) &&& mask51).toNat = _; rw [bv64_and_mask51_toNat, hw_val]
  have hl1_nat : out.l1.toNat = r1.toNat + (r0.toNat + 19 * q4.toNat) / 2 ^ 51 := by
    rw [hl1, BitVec.toNat_add, BitVec.toNat_ushiftRight, hw_val, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega⟩, ?_⟩
  unfold fe51ToFp fe51Val
  rw [show out.l0.toNat + out.l1.toNat * 2 ^ 51 + out.l2.toNat * 2 ^ 102 +
        out.l3.toNat * 2 ^ 153 + out.l4.toNat * 2 ^ 204 =
      (r0.toNat + r1.toNat * 2 ^ 51 + out.l2.toNat * 2 ^ 102 +
        out.l3.toNat * 2 ^ 153 + out.l4.toNat * 2 ^ 204) + 19 * q4.toNat by omega,
      mod_p25519_fold_255]
  congr 1; omega

/-- Reinterpret `ptsTo ptr dq (fe51Bytes fe)` as two 128-bit `q`-register words plus limb 4. -/
theorem fe51Bytes_ptsToU128_eq (ptr : BitVec 64) (dq : Dfrac) (fe : Fe51) :
    ptsTo ptr dq (fe51Bytes fe) =
      (ptsToU128 ptr dq (fe.l1 ++ fe.l0) ∗ ptsToU128 (ptr + 16#64) dq (fe.l3 ++ fe.l2) ∗
       ptsToU64 (ptr + 32#64) dq fe.l4) := by
  have hex0 : ∀ hi lo : BitVec 64, (hi ++ lo : BitVec 128).extractLsb' 0 64 = lo := fun hi lo => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi64
    change (BitVec.extractLsb' 0 64 (hi ++ lo)).getLsbD i = lo.getLsbD i
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]; simp [hi64]
  have hex64 : ∀ hi lo : BitVec 64, (hi ++ lo : BitVec 128).extractLsb' 64 64 = hi := fun hi lo => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi64
    change (BitVec.extractLsb' 64 64 (hi ++ lo)).getLsbD i = hi.getLsbD i
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]; simp [hi64, show ¬(64 + i < 64) by omega]
  rw [ptsTo_fe51Bytes_eq, AtomSep.ptsToU128_split64 ptr, AtomSep.ptsToU128_split64 (ptr + 16#64),
      hex0, hex64, hex0, hex64]
  dsimp only [fe51PtsTo]; simp only [BitVec.add_assoc]; sep_perm

/-- 3-product `d + 2*(p + q)` 128-bit accumulator template matching each column of `pow2k`. -/
theorem sqCol_sum {xd yd xp yp xq yq : BitVec 64}
    (hpq : xp.toNat * yp.toNat + xq.toNat * yq.toNat < 2 ^ 127)
    (hbnd : xd.toNat * yd.toNat + 2 * (xp.toNat * yp.toNat + xq.toNat * yq.toNat) < 2 ^ 128) :
    let dlo := xd * yd; let dhi := umh xd yd
    let plo := xp * yp; let phi := umh xp yp
    let qlo := xq * yq; let qhi := umh xq yq
    let pqlo := plo + qlo
    let pqhi := (Arm64.evalAddSub .W64 .ADD phi qhi (some (AtomSep.addPState plo qlo).c)).1
    let pqhi2 := (((pqhi ++ pqlo : BitVec 128) >>> 63).truncate 64)
    let pqlo2 := pqlo <<< 1; let rlo := dlo + pqlo2
    let rhi := (Arm64.evalAddSub .W64 .ADD pqhi2 dhi (some (AtomSep.addPState dlo pqlo2).c)).1
    pair128 rhi rlo = xd.toNat * yd.toNat + 2 * (xp.toNat * yp.toNat + xq.toNat * yq.toNat) := by
  intro dlo dhi plo phi qlo qhi pqlo pqhi pqhi2 pqlo2 rlo rhi
  have pd := pair128_mul_umulh xd yd; have pp := pair128_mul_umulh xp yp; have pq := pair128_mul_umulh xq yq
  have hpq128 : pair128 pqhi pqlo = xp.toNat * yp.toNat + xq.toNat * yq.toNat := by
    have : (2 ^ 127 : Nat) ≤ 2 ^ 128 := by decide
    change pair128 (Arm64.AddWithCarry64 phi qhi (AtomSep.addPState plo qlo).c).1 (plo + qlo) = _
    rw [pair128_adds_adc phi plo qhi qlo (by rw [pp, pq]; omega), pp, pq]
  have hdbl : pair128 pqhi2 pqlo2 = 2 * (xp.toNat * yp.toNat + xq.toNat * yq.toNat) := by
    have h := extr63_lsl1_pair128 pqhi pqlo (by rw [hpq128]; exact hpq); rwa [hpq128] at h
  have hcomm : (Arm64.AddWithCarry64 pqhi2 dhi (AtomSep.addPState dlo pqlo2).c).1 =
      (Arm64.AddWithCarry64 dhi pqhi2 (AtomSep.addPState dlo pqlo2).c).1 := by
    rw [AtomSep.AddWithCarry64_eq, AtomSep.AddWithCarry64_eq]; unfold AtomSep.AddWithCarry; dsimp only
    rw [BitVec.add_comm (BitVec.zeroExtend (64 + 1) dhi) (BitVec.zeroExtend (64 + 1) pqhi2)]
  change pair128 (Arm64.AddWithCarry64 pqhi2 dhi (AtomSep.addPState dlo pqlo2).c).1 (dlo + pqlo2) = _
  rw [hcomm, pair128_adds_adc dhi dlo pqhi2 pqlo2 (by rw [pd, hdbl]; omega), pd, hdbl]

theorem ptsTo_pair64_split (p : BitVec 64) (dq : Dfrac) (a b : BitVec 64) :
    ptsTo p dq (Arm64.leBytes64 a ++ Arm64.leBytes64 b) = (ptsToU64 p dq a ∗ ptsToU64 (p + 8#64) dq b) := by
  rw [AtomSep.ptsTo_append (by simp [Arm64.leBytes64]),
      show (Arm64.leBytes64 a).length = 8 by simp [Arm64.leBytes64]]; rfl

/-! ## 2. `<&FieldElement51 as Mul>::mul` (`fe51_mul_atom_ok`, `fe51_mul_sym_ok`) -/

private abbrev acc128 (p q : BitVec 64 × BitVec 64) : BitVec 64 × BitVec 64 :=
  (AtomSep.adcVal p.1 q.1 (AtomSep.addPState p.2 q.2).c, p.2 + q.2)

private def sum5Adc (x0 y0 x1 y1 x2 y2 x3 y3 x4 y4 : BitVec 64) : BitVec 64 × BitVec 64 :=
  acc128 (acc128 (acc128 (acc128 (umh x0 y0, x0 * y0) (umh x1 y1, x1 * y1))
    (umh x2 y2, x2 * y2)) (umh x3 y3, x3 * y3)) (umh x4 y4, x4 * y4)

private def fe51MulOut (a b : Fe51) : Fe51 :=
  let s0 := sum5Adc a.l4 (b.l1 * 19#64) b.l0 a.l0 a.l3 (b.l2 * 19#64) a.l2 (b.l3 * 19#64) a.l1 (b.l4 * 19#64)
  let s1 := sum5Adc a.l4 (b.l2 * 19#64) a.l0 b.l1 a.l3 (b.l3 * 19#64) a.l2 (b.l4 * 19#64) a.l1 b.l0
  let p1 := colStep s1.1 s1.2 (((s0.1 ++ s0.2) >>> 51).truncate 64)
  let s2 := sum5Adc a.l4 (b.l3 * 19#64) a.l0 b.l2 a.l3 (b.l4 * 19#64) a.l2 b.l0 a.l1 b.l1
  let p2 := colStep s2.1 s2.2 p1.1
  let s3 := sum5Adc a.l4 (b.l4 * 19#64) a.l0 b.l3 a.l3 b.l0 a.l2 b.l1 a.l1 b.l2
  let p3 := colStep s3.1 s3.2 p2.1
  let s4 := sum5Adc a.l4 b.l0 a.l0 b.l4 a.l3 b.l1 a.l2 b.l2 a.l1 b.l3
  let p4 := colStep s4.1 s4.2 p3.1
  let w := (s0.2 &&& 0x7ffffffffffff#64) + p4.1 * 19#64
  ⟨w &&& 0x7ffffffffffff#64, (p1.2 &&& 0x7ffffffffffff#64) + (w >>> 51),
   p2.2 &&& 0x7ffffffffffff#64, p3.2 &&& 0x7ffffffffffff#64, p4.2 &&& 0x7ffffffffffff#64⟩

private theorem pair128_acc128 {h1 l1 h2 l2 : BitVec 64} {P Q : Nat}
    (hp : pair128 h1 l1 = P) (hq : pair128 h2 l2 = Q) (hb : P + Q < 2 ^ 128) :
    pair128 (AtomSep.adcVal h1 h2 (AtomSep.addPState l1 l2).c) (l1 + l2) = P + Q := by
  have h := pair128_adds_adc h1 l1 h2 l2 (by rw [hp, hq]; exact hb)
  rw [AtomSep.AddWithCarry64_eq, hp, hq] at h; exact h

private theorem pair128_sum5Adc {x0 y0 x1 y1 x2 y2 x3 y3 x4 y4 : BitVec 64}
    (hb : x0.toNat * y0.toNat + x1.toNat * y1.toNat + x2.toNat * y2.toNat +
          x3.toNat * y3.toNat + x4.toNat * y4.toNat < 2 ^ 128) :
    pair128 (sum5Adc x0 y0 x1 y1 x2 y2 x3 y3 x4 y4).1 (sum5Adc x0 y0 x1 y1 x2 y2 x3 y3 x4 y4).2 =
      x0.toNat * y0.toNat + x1.toNat * y1.toNat + x2.toNat * y2.toNat +
      x3.toNat * y3.toNat + x4.toNat * y4.toNat := by
  dsimp only [sum5Adc, acc128]
  have h1 := pair128_acc128 (pair128_mul_umulh x0 y0) (pair128_mul_umulh x1 y1) (by omega)
  have h2 := pair128_acc128 h1 (pair128_mul_umulh x2 y2) (by omega)
  have h3 := pair128_acc128 h2 (pair128_mul_umulh x3 y3) (by omega)
  exact pair128_acc128 h3 (pair128_mul_umulh x4 y4) hb

private theorem fe51MulOut_sound {a b : Fe51} (ha : Fe51Wide a) (hb : Fe51Wide b) :
    Fe51Tight (fe51MulOut a b) ∧ fe51ToFp (fe51MulOut a b) = fpMul (fe51ToFp a) (fe51ToFp b) := by
  rcases ha with ⟨ha0, ha1, ha2, ha3, ha4⟩; rcases hb with ⟨hb0, hb1, hb2, hb3, hb4⟩
  have hm1 := mul19_toNat hb1; have hm2 := mul19_toNat hb2
  have hm3 := mul19_toNat hb3; have hm4 := mul19_toNat hb4
  have hml : ∀ {u v : Nat}, u < 2 ^ 54 → v < 2 ^ 54 → u * v < 2 ^ 108 := fun {_ _} hu hv => by
    simpa [← Nat.pow_add] using Nat.mul_lt_mul'' hu hv
  have hm19 : ∀ {u v : Nat}, u < 2 ^ 54 → v < 2 ^ 54 → u * (19 * v) < 19 * 2 ^ 108 :=
    fun {u _} hu hv => by have h := hml hu hv; rw [← Nat.mul_assoc, Nat.mul_comm u 19, Nat.mul_assoc]; omega
  have h108 : (2 ^ 108 : Nat) = 324518553658426726783156020576256 := by decide
  have h115 : (2 ^ 115 : Nat) = 41538374868278621028243970633760768 := by decide
  have h128 : (2 ^ 128 : Nat) = 340282366920938463463374607431768211456 := by decide
  have hS0_b : mulCol0 a b < 77 * 2 ^ 108 := by have := hm19 ha4 hb1; have := hml ha0 hb0; have := hm19 ha3 hb2; have := hm19 ha2 hb3; have := hm19 ha1 hb4; unfold mulCol0; omega
  have hS1_b : mulCol1 a b < 59 * 2 ^ 108 := by have := hm19 ha4 hb2; have := hml ha0 hb1; have := hm19 ha3 hb3; have := hm19 ha2 hb4; have := hml ha1 hb0; unfold mulCol1; omega
  have hS2_b : mulCol2 a b < 41 * 2 ^ 108 := by have := hm19 ha4 hb3; have := hml ha0 hb2; have := hm19 ha3 hb4; have := hml ha2 hb0; have := hml ha1 hb1; unfold mulCol2; omega
  have hS3_b : mulCol3 a b < 23 * 2 ^ 108 := by have := hm19 ha4 hb4; have := hml ha0 hb3; have := hml ha3 hb0; have := hml ha2 hb1; have := hml ha1 hb2; unfold mulCol3; omega
  have hS4_b : mulCol4 a b < 5 * 2 ^ 108 := by have := hml ha4 hb0; have := hml ha0 hb4; have := hml ha3 hb1; have := hml ha2 hb2; have := hml ha1 hb3; unfold mulCol4; omega
  let s0 := sum5Adc a.l4 (b.l1 * 19#64) b.l0 a.l0 a.l3 (b.l2 * 19#64) a.l2 (b.l3 * 19#64) a.l1 (b.l4 * 19#64)
  let s1 := sum5Adc a.l4 (b.l2 * 19#64) a.l0 b.l1 a.l3 (b.l3 * 19#64) a.l2 (b.l4 * 19#64) a.l1 b.l0
  let s2 := sum5Adc a.l4 (b.l3 * 19#64) a.l0 b.l2 a.l3 (b.l4 * 19#64) a.l2 b.l0 a.l1 b.l1
  let s3 := sum5Adc a.l4 (b.l4 * 19#64) a.l0 b.l3 a.l3 b.l0 a.l2 b.l1 a.l1 b.l2
  let s4 := sum5Adc a.l4 b.l0 a.l0 b.l4 a.l3 b.l1 a.l2 b.l2 a.l1 b.l3
  have hs0 : pair128 s0.1 s0.2 = mulCol0 a b := by
    rw [pair128_sum5Adc (by rw [hm1, hm2, hm3, hm4, Nat.mul_comm b.l0.toNat]; unfold mulCol0 at hS0_b; omega),
      hm1, hm2, hm3, hm4, Nat.mul_comm b.l0.toNat]; unfold mulCol0; omega
  have hc0 : (((s0.1 ++ s0.2) >>> 51).truncate 64).toNat = mulCol0 a b / 2 ^ 51 := by
    rw [extr51_toNat _ _ (by rw [hs0]; omega), hs0]
  have hr0 : (s0.2 &&& 0x7ffffffffffff#64).toNat = mulCol0 a b % 2 ^ 51 := by rw [and51_pair128 s0.1, hs0]
  have ⟨hc1, hr1⟩ := colStep_props (hi := s1.1) (lo := s1.2) (S := mulCol1 a b)
    (by rw [pair128_sum5Adc (by rw [hm2, hm3, hm4]; unfold mulCol1 at hS1_b; omega), hm2, hm3, hm4]; unfold mulCol1; omega) hc0 (by omega)
  have ⟨hc2, hl2⟩ := colStep_props (hi := s2.1) (lo := s2.2) (S := mulCol2 a b)
    (by rw [pair128_sum5Adc (by rw [hm3, hm4]; unfold mulCol2 at hS2_b; omega), hm3, hm4]; unfold mulCol2; omega) hc1 (by omega)
  have ⟨hc3, hl3⟩ := colStep_props (hi := s3.1) (lo := s3.2) (S := mulCol3 a b)
    (by rw [pair128_sum5Adc (by rw [hm4]; unfold mulCol3 at hS3_b; omega), hm4]; unfold mulCol3; omega) hc2 (by omega)
  have ⟨hc4, hl4⟩ := colStep_props (hi := s4.1) (lo := s4.2) (S := mulCol4 a b)
    (by rw [pair128_sum5Adc (by unfold mulCol4 at hS4_b; omega)]; unfold mulCol4; omega) hc3 (by omega)
  have hcc := radix51_carry_chain (out := fe51MulOut a b) (by omega) (by omega) (by omega) (by omega) (by omega)
    hr0 hr1 hl2 hl3 hl4 hc4 rfl rfl
  exact ⟨hcc.1, by rw [hcc.2, mulCols_mod_p25519]⟩

private def fe51MulCallSpec (outPtr ptrA ptrB : BitVec 64) (dqA dqB : Dfrac) (a b : Fe51) : CallSpec :=
  CallSpec.sret2 (stackNeed := 224)
    (pre := fun x8 x0 x1 =>
      ⌜x8 = outPtr ∧ x0 = ptrA ∧ x1 = ptrB ∧ Fe51Wide a ∧ Fe51Wide b⌝ ∗
      ptsToUninit outPtr 40 ∗ ptsTo ptrA dqA (fe51Bytes a) ∗ ptsTo ptrB dqB (fe51Bytes b))
    (post := fun _ _ _ =>
      (sepExists fun out : Fe51 =>
        ⌜Fe51Tight out ∧ fe51ToFp out = fpMul (fe51ToFp a) (fe51ToFp b)⌝ ∗
        ptsTo outPtr .full (fe51Bytes out)) ∗
      ptsTo ptrA dqA (fe51Bytes a) ∗ ptsTo ptrB dqB (fe51Bytes b))

private theorem fe51Mul_chkSpec :
    VDec.V2.checkFnCallSpec
      GeneratedLean.VDec.Field51MulDecomp.field51MulMachCFG
      GeneratedLean.VDec.Field51MulDecomp.field51MulHints
      GeneratedLean.VDec.Field51MulDecomp.field51MulIR (CallSig.sret 2 224 .sysv) = true := by decide

private abbrev mulAtom :=
  rNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom

private theorem fe51_mul_v2_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (outPtr ptrA ptrB : BitVec 64) (dqA dqB : Dfrac) (a b : Fe51) :
    CodeAtomLoaded mulAtom pl ⊢
      FnSpecAt onExit (pl.atomAddr mulAtom.id) (fe51MulCallSpec outPtr ptrA ptrB dqA dqB a b) := by
  refine VDec.V2.liftFn_sound_decompiled_noRelocs mulAtom
    GeneratedLean.VDec.Field51MulDecomp.field51MulMachCFG
    GeneratedLean.VDec.Field51MulDecomp.field51MulHints
    GeneratedLean.VDec.Field51MulDecomp.field51MulIR
    (fe51MulCallSpec outPtr ptrA ptrB dqA dqB a b) AtomSep.Entails.rfl
    GeneratedLean.VDec.Field51MulDecomp.field51Mul_decompiled ?_ (hchkSpec := fe51Mul_chkSpec)
  dsimp only [fe51MulCallSpec]
  v2_start as [#hctx [%hp [hout [hA hB]]]]
  rcases hp with ⟨rfl, rfl, rfl, ha, hb⟩
  iDestruct (AtomSep.Entails.of_eq (fe51Uninit40_pair64 a0)) with [hout] as [ho0 [ho16 ho32]]
  iDestruct (fe51Bytes_split_pair64 a1 dqA a) with [hA] as [ha0 [ha8 [ha16 [ha24 ha32]]]]
  iDestruct (fe51Bytes_split_pair64 a2 dqB b) with [hB] as [hb0 [hb8 [hb16 [hb24 hb32]]]]
  wp_steps_dag
  rw [show a2 + BitVec.ofNat 64 (16 + 8) = (a2 + 16#64) + 8#64 by rw [BitVec.add_assoc]; rfl]
  wp_steps_dag
  rw [show a1 + BitVec.ofNat 64 (16 + 8) = (a1 + 16#64) + 8#64 by rw [BitVec.add_assoc]; rfl]
  wp_steps_dag
  dsimp only [GeneratedLean.VDec.Field51MulDecomp.field51Mul_ir_0]; wp_jump; wp_steps_dag
  dsimp only [GeneratedLean.VDec.Field51MulDecomp.field51Mul_ir_1]; wp_jump; wp_steps_dag
  dsimp only [GeneratedLean.VDec.Field51MulDecomp.field51Mul_ir_2]; wp_jump; wp_steps_dag
  dsimp only [GeneratedLean.VDec.Field51MulDecomp.field51Mul_ir_3]; wp_jump; wp_steps_dag
  dsimp only [GeneratedLean.VDec.Field51MulDecomp.field51Mul_ir_4]; wp_jump; wp_steps_dag; wp_ret
  have h19 : BitVec.zeroExtend 64 (19#32 : BitVec 32) = 19#64 := rfl
  have h51 : (51 % 64 : Nat) = 51 := rfl
  have hs0 : (d48, d47) = sum5Adc a.l4 (b.l1 * 19#64) b.l0 a.l0 a.l3 (b.l2 * 19#64)
      a.l2 (b.l3 * 19#64) a.l1 (b.l4 * 19#64) := by
    simp only [sum5Adc, hd48, hd46, hd43, hd40, hd47, hd44, hd41, hd39,
      hd4, hd28, hd8, hd9, hd6, hd5, hd36, hd14, hd22, hd7, hd0, hd1, hd2, hd3, h19]
  have hs1 : (d60, d59) = sum5Adc a.l4 (b.l2 * 19#64) a.l0 b.l1 a.l3 (b.l3 * 19#64)
      a.l2 (b.l4 * 19#64) a.l1 b.l0 := by
    simp only [sum5Adc, hd60, hd58, hd56, hd53, hd59, hd57, hd54, hd49,
      hd12, hd13, hd16, hd29, hd15, hd38, hd18, hd11, hd23, hd1, hd2, hd3, h19]
  have hs2 : (d75, d73) = sum5Adc a.l4 (b.l3 * 19#64) a.l0 b.l2 a.l3 (b.l4 * 19#64)
      a.l2 b.l0 a.l1 b.l1 := by
    simp only [sum5Adc, hd75, hd72, hd70, hd65, hd73, hd71, hd68, hd63,
      hd17, hd55, hd10, hd25, hd32, hd20, hd42, hd21, hd26, hd37, hd2, hd3, h19]
  have hs3 : (d90, d88) = sum5Adc a.l4 (b.l4 * 19#64) a.l0 b.l3 a.l3 b.l0
      a.l2 b.l1 a.l1 b.l2 := by
    simp only [sum5Adc, hd90, hd87, hd85, hd82, hd88, hd86, hd83, hd80,
      hd24, hd34, hd45, hd69, hd27, hd64, hd19, hd50, hd79, hd3, h19]
  have hs4 : (d101, d100) = sum5Adc a.l4 b.l0 a.l0 b.l4 a.l3 b.l1 a.l2 b.l2 a.l1 b.l3 := by
    simp only [sum5Adc, hd101, hd99, hd97, hd95, hd100, hd98, hd96, hd94,
      hd30, hd31, hd74, hd33, hd84, hd35, hd76, hd89]
  have houtEq : Fe51.mk (d105 &&& 0x7ffffffffffff#64) (d67 + (d105 >>> 51)) d106
      (d91 &&& 0x7ffffffffffff#64) (d102 &&& 0x7ffffffffffff#64) = fe51MulOut a b := by
    have hc1 : (d66, d61) = colStep d60 d59 d51 := by simp only [colStep, hd66, hd62, hd61, h51]
    have hc2 : (d81, d77) = colStep d75 d73 d66 := by simp only [colStep, hd81, hd78, hd77, h51]
    have hc3 : (d93, d91) = colStep d90 d88 d81 := by simp only [colStep, hd93, hd92, hd91, h51]
    have hc4 : (d104, d102) = colStep d101 d100 d93 := by simp only [colStep, hd104, hd103, hd102, h51]
    dsimp only [fe51MulOut]; rw [← hs0, ← hs1, ← hs2, ← hs3, ← hs4]; dsimp only
    rw [← h51, ← hd51, ← hd52, ← hc1, ← hc2, ← hc3, ← hc4]; dsimp only
    rw [← h19, ← hd105, ← hd67, ← hd106]
  have hp24 (p : BitVec 64) : (p + 16#64) + 8#64 = p + BitVec.ofNat 64 (16 + 8) := by
    rw [BitVec.add_assoc]; rfl
  iSplitR [ha0 ha8 ha16 ha24 ha32 hb0 hb8 hb16 hb24 hb32]
  · iExists (Fe51.mk (d105 &&& 0x7ffffffffffff#64) (d67 + (d105 >>> 51)) d106
      (d91 &&& 0x7ffffffffffff#64) (d102 &&& 0x7ffffffffffff#64))
    iSplitL []; · iPureIntro; rw [houtEq]; exact fe51MulOut_sound ha hb
    rw [fe51Bytes_eq_ptsToPair64]; dsimp only [fe51PtsToPair64]; rw [hp24 a0]; iFrame
  · rw [fe51Bytes_eq_ptsToPair64, fe51Bytes_eq_ptsToPair64]; dsimp only [fe51PtsToPair64]
    rw [hp24 a1, hp24 a2]; iFrame

theorem fe51_mul_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (outPtr ptrA ptrB : BitVec 64) (dqA dqB : Dfrac) (a b : Fe51) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom.id)
      (CodeAtomLoaded
        rNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom
        pl)
      (fe51MulSpec outPtr ptrA ptrB dqA dqB a b) := by
  refine abiCallOk_of_fnSpecAt_conseq (Nat.le_refl _) (fun rb => ?_) (fun _ _ _ => AtomSep.Entails.rfl)
    (fe51_mul_v2_ok onExit pl outPtr ptrA ptrB dqA dqB a b)
  dsimp only [fe51MulSpec, fe51MulCallSpec, CallSpec.sret2]; rw [sret2_readArgs]
  dsimp only [CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
  iStart as [%hp [hout [hA hB]]]; rcases hp with ⟨hx8, hx0, hx1, ha, hb, _, _, _⟩
  iSplitL []; · iPureIntro; exact ⟨hx8, hx0, hx1, ha, hb⟩
  iFrame!

#derive_fn_specs sym "_RNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mul"
  from fe51_mul_atom_ok as fe51_mul_sym_ok

end LibsignalBinary.Proofs.Crypto.Curve25519.Field51MulPow
