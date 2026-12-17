/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs
import LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field
import LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards

/-!
# Pure Curve, Bitfield, & AdvSIMD Helpers for `LookupTable::select` (`EdwardsTablesSelectMath`)

Proves pure Niels identity/negation lemmas, 8-bit constant-time signed index arithmetic, AdvSIMD
128-bit lane identities (`sub v.2d`, `usra`, `dup.2d`), and memory layout splits for
`LookupTable<AffineNielsPoint>::select` and `LookupTable<ProjectiveNielsPoint>::select` in
`LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesSelectMath

open AtomSep (SepProp Dfrac ptsTo ptsToUninit)
open VerifiedLibraries.Common (
  p25519 fpAdd fpSub fpMul edD2
  EdPoint edZero edOnCurve edNeg edSmul
)
open LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field (
  fpAdd_lt fpSub_lt fpMul_lt
)
open LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards (
  Fp edOnCurve_edZero edOnCurve_edNeg edNatSmul_zero edSmul_eq_edNatSmul
)
open LibsignalBinary.Generated.Crypto (
  cst16_off1b0Atom cst16_off1c0Atom cst16_off1d0Atom cst16_off1e0Atom
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 mask51 bias16_0 bias16_k fe51Bytes fe51ToFp fe51ToFp_lt
  Fe51Tight fe51Zero fe51One fe51Zero_tight fe51One_tight fe51ToFp_zero fe51ToFp_one
  fe51Sub fe51Sub_props fe51WeakReduce
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  Fe51Med AffineNiels51 affineNiels51Bytes AffineNiels51Valid
  ProjNiels51 projNiels51Bytes ProjNiels51Valid
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  edSignedSmul affineNielsTableBytes projNielsTableBytes
  fe51AffineNielsZero fe51ProjNielsZero AffineNielsTable8 ProjNielsTable8
)

/-! ## 1. Pure Niels Identity, Negation, & Signed Scalar Multiplication Lemmas -/

theorem edSmul_zero_eq_edZero {P : EdPoint} (hP : edOnCurve P = true) :
    edSmul 0 P = edZero :=
  (edSmul_eq_edNatSmul (by decide : 0 < 2 ^ 256) hP).trans (edNatSmul_zero P)

theorem fe51AffineNielsZero_valid : AffineNiels51Valid fe51AffineNielsZero edZero := by
  refine ⟨⟨fe51One_tight, fe51One_tight, fe51Zero_tight⟩, edOnCurve_edZero, ?_, ?_, ?_⟩ <;>
    (dsimp only [fe51AffineNielsZero]; simp only [fe51ToFp_one, fe51ToFp_zero]; decide)

theorem fe51ProjNielsZero_valid : ProjNiels51Valid fe51ProjNielsZero edZero := by
  refine ⟨⟨EdwardsDefs.Fe51Tight.toMed fe51One_tight, EdwardsDefs.Fe51Tight.toMed fe51One_tight,
      fe51One_tight, fe51Zero_tight⟩, edOnCurve_edZero, ?_, ?_, ?_, ?_⟩ <;>
    (dsimp only [fe51ProjNielsZero]; simp only [fe51ToFp_one, fe51ToFp_zero]; decide)

@[expose] def affineNielsNeg (n : AffineNiels51) : AffineNiels51 :=
  ⟨n.y_minus_x, n.y_plus_x, fe51Sub fe51Zero n.xy2d⟩

@[expose] def projNielsNeg (n : ProjNiels51) : ProjNiels51 :=
  ⟨n.Y_minus_X, n.Y_plus_X, n.Z, fe51Sub fe51Zero n.T2d⟩

theorem affineNielsNeg_valid {n : AffineNiels51} {Q : EdPoint}
    (hn : AffineNiels51Valid n Q) :
    AffineNiels51Valid (affineNielsNeg n) (edNeg Q) := by
  rcases hn with ⟨⟨ht1, ht2, ht3⟩, hQ, hypx, hymx, hxy2d⟩
  have hsub := fe51Sub_props (Fe51Tight.toWide fe51Zero_tight) (Fe51Tight.toWide ht3)
  refine ⟨⟨ht2, ht1, hsub.1⟩, edOnCurve_edNeg hQ, ?_, ?_, ?_⟩
  all_goals
    dsimp only [affineNielsNeg]
    first | rw [hymx] | rw [hypx] | rw [hsub.2, fe51ToFp_zero, hxy2d]
    apply Fp.eq_of_ofNat_eq (by first | exact fpSub_lt _ _ | exact fpAdd_lt _ _)
      (by first | exact fpAdd_lt _ _ | exact fpSub_lt _ _ | exact fpMul_lt _ _)
    simp only [edNeg, Fp.ofNat_fpAdd, Fp.ofNat_fpSub, Fp.ofNat_fpMul, Fp.ofNat_fpNeg,
      Fp.ofNat_mod, Fp.ofNat_zero]; grind

theorem projNielsNeg_valid {n : ProjNiels51} {Q : EdPoint}
    (hn : ProjNiels51Valid n Q) :
    ProjNiels51Valid (projNielsNeg n) (edNeg Q) := by
  rcases hn with ⟨⟨hm1, hm2, hz_t, ht2d_t⟩, hQ, hz_nz, hypx, hymx, ht2d⟩
  have hsub := fe51Sub_props (Fe51Tight.toWide fe51Zero_tight) (Fe51Tight.toWide ht2d_t)
  refine ⟨⟨hm2, hm1, hz_t, hsub.1⟩, edOnCurve_edNeg hQ, hz_nz, ?_, ?_, ?_⟩
  all_goals
    dsimp only [projNielsNeg]
    first | rw [← hymx] | rw [← hypx] | rw [hsub.2, fe51ToFp_zero, ← ht2d]
    apply Fp.eq_of_ofNat_eq (fpMul_lt _ _) (by first | exact fpMul_lt _ _ | exact fpSub_lt _ _)
    simp only [edNeg, Fp.ofNat_fpAdd, Fp.ofNat_fpSub, Fp.ofNat_fpMul, Fp.ofNat_fpNeg,
      Fp.ofNat_mod, Fp.ofNat_zero]; grind

@[expose] def selectStep {α : Type} (d : BitVec 8) (k : Nat) (acc nk : α) : α :=
  if d.toInt.natAbs == k then nk else acc

@[expose] def select8 {α : Type} (d : BitVec 8) (z n0 n1 n2 n3 n4 n5 n6 n7 : α) : α :=
  selectStep d 8 (selectStep d 7 (selectStep d 6 (selectStep d 5
    (selectStep d 4 (selectStep d 3 (selectStep d 2 (selectStep d 1 z n0) n1) n2) n3) n4) n5) n6) n7

private theorem select8_valid_gen {α : Type} {Valid : α → EdPoint → Prop} {d : BitVec 8}
    {P : EdPoint} {z n0 n1 n2 n3 n4 n5 n6 n7 : α}
    (hd_lo : -8 ≤ d.toInt) (hd_hi : d.toInt ≤ 8) (hP : edOnCurve P = true)
    (hz : Valid z edZero)
    (htab : ∀ i : Nat, (hi : i < 8) → Valid ([n0, n1, n2, n3, n4, n5, n6, n7].getD i z) (edSmul (i + 1) P)) :
    Valid (select8 d z n0 n1 n2 n3 n4 n5 n6 n7) (edSmul d.toInt.natAbs P) := by
  have habs : d.toInt.natAbs ≤ 8 := by omega
  rcases Nat.eq_zero_or_pos d.toInt.natAbs with h0 | hpos
  · rw [h0, edSmul_zero_eq_edZero hP]; simpa [select8, selectStep, h0] using hz
  · have hsel : select8 d z n0 n1 n2 n3 n4 n5 n6 n7 =
        [n0, n1, n2, n3, n4, n5, n6, n7].getD (d.toInt.natAbs - 1) z := by
      rcases (by omega : d.toInt.natAbs = 1 ∨ d.toInt.natAbs = 2 ∨ d.toInt.natAbs = 3 ∨
          d.toInt.natAbs = 4 ∨ d.toInt.natAbs = 5 ∨ d.toInt.natAbs = 6 ∨
          d.toInt.natAbs = 7 ∨ d.toInt.natAbs = 8) with h | h | h | h | h | h | h | h <;>
        simp [select8, selectStep, h]
    rw [hsel]; simpa [Nat.sub_add_cancel hpos] using htab (d.toInt.natAbs - 1) (by omega)

theorem selectAffine8_valid {d : BitVec 8} {P : EdPoint}
    {n0 n1 n2 n3 n4 n5 n6 n7 : AffineNiels51}
    (hd_lo : -8 ≤ d.toInt) (hd_hi : d.toInt ≤ 8) (hP : edOnCurve P = true)
    (htab : AffineNielsTable8 [n0, n1, n2, n3, n4, n5, n6, n7] P) :
    AffineNiels51Valid (select8 d fe51AffineNielsZero n0 n1 n2 n3 n4 n5 n6 n7)
      (edSmul d.toInt.natAbs P) :=
  select8_valid_gen hd_lo hd_hi hP fe51AffineNielsZero_valid htab.2

theorem selectProj8_valid {d : BitVec 8} {P : EdPoint}
    {n0 n1 n2 n3 n4 n5 n6 n7 : ProjNiels51}
    (hd_lo : -8 ≤ d.toInt) (hd_hi : d.toInt ≤ 8) (hP : edOnCurve P = true)
    (htab : ProjNielsTable8 [n0, n1, n2, n3, n4, n5, n6, n7] P) :
    ProjNiels51Valid (select8 d fe51ProjNielsZero n0 n1 n2 n3 n4 n5 n6 n7)
      (edSmul d.toInt.natAbs P) :=
  select8_valid_gen hd_lo hd_hi hP fe51ProjNielsZero_valid htab.2

@[expose] def selectOutAffine (d : BitVec 8) (acc : AffineNiels51) : AffineNiels51 :=
  if d.toInt < 0 then affineNielsNeg acc else acc

@[expose] def selectOutProj (d : BitVec 8) (acc : ProjNiels51) : ProjNiels51 :=
  if d.toInt < 0 then projNielsNeg acc else acc

theorem selectOutAffine_valid {d : BitVec 8} {acc : AffineNiels51} {P : EdPoint}
    (hacc : AffineNiels51Valid acc (edSmul d.toInt.natAbs P)) :
    AffineNiels51Valid (selectOutAffine d acc) (edSignedSmul d.toInt P) := by
  dsimp only [selectOutAffine, edSignedSmul]
  split; · exact affineNielsNeg_valid hacc
  · exact hacc

theorem selectOutProj_valid {d : BitVec 8} {acc : ProjNiels51} {P : EdPoint}
    (hacc : ProjNiels51Valid acc (edSmul d.toInt.natAbs P)) :
    ProjNiels51Valid (selectOutProj d acc) (edSignedSmul d.toInt P) := by
  dsimp only [selectOutProj, edSignedSmul]
  split; · exact projNielsNeg_valid hacc
  · exact hacc

/-! ## 2. 8-Bit Window-Select Arithmetic & Bitfield Lemmas -/

@[expose] def w22OfByte (d : BitVec 8) : BitVec 64 :=
  Arm64.evalBitfield .W32 .SBFM 0#64 (d.zeroExtend 64) 0 7

@[expose] def w23OfByte (d : BitVec 8) : BitVec 64 :=
  Arm64.evalBitfield .W32 .SBFM 0#64 (d.zeroExtend 64) 7 7

@[expose] def w24OfByte (d : BitVec 8) : BitVec 64 :=
  (AtomSep.evalAddSubNoCarry .W32 .ADD (w23OfByte d) (w22OfByte d)).1

private theorem evalBitfield_sbfm_byte (r : Nat) (hr : r = 0 ∨ r = 7)
    (dst x2 : BitVec 64) (d : BitVec 8) (hx2 : x2.truncate 8 = d) :
    Arm64.evalBitfield .W32 .SBFM dst x2 r 7 = Arm64.evalBitfield .W32 .SBFM 0#64 (d.zeroExtend 64) r 7 := by
  subst hx2; rcases hr with rfl | rfl <;> (
    unfold Arm64.evalBitfield
    simp only [show (Arm64.BitfieldOp.SBFM == Arm64.BitfieldOp.UBFM) = false from rfl,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      show (Arm64.BitfieldOp.SBFM == Arm64.BitfieldOp.SBFM && 7 % 32 + 1 == 32) = false by decide,
      show 7 % 32 ≥ 0 % 32 by decide, show 7 % 32 ≥ 7 % 32 by decide,
      show 0 % 32 = 0 from rfl, show 7 % 32 = 7 from rfl, Nat.sub_zero, Nat.sub_self,
      show BitVec.ofNat 64 (Nat.shiftLeft 1 (7 + 1) - 1) = 255#64 from rfl,
      show BitVec.ofNat 64 (Nat.shiftLeft 1 (0 + 1) - 1) = 1#64 from rfl]
    have hb : ((x2.truncate 32).zeroExtend 64).getLsbD 7 =
        ((((x2.truncate 8).zeroExtend 64).truncate 32).zeroExtend 64).getLsbD 7 := by
      simp [BitVec.zeroExtend, BitVec.truncate]
    rw [hb]; congr 2; bv_bits)

theorem evalBitfield_sxtb_byte (dst x2 : BitVec 64) (d : BitVec 8) (hx2 : x2.truncate 8 = d) :
    Arm64.evalBitfield .W32 .SBFM dst x2 0 7 = w22OfByte d :=
  evalBitfield_sbfm_byte 0 (Or.inl rfl) dst x2 d hx2

theorem evalBitfield_sbfx7_byte (dst x2 : BitVec 64) (d : BitVec 8) (hx2 : x2.truncate 8 = d) :
    Arm64.evalBitfield .W32 .SBFM dst x2 7 7 = w23OfByte d :=
  evalBitfield_sbfm_byte 7 (Or.inr rfl) dst x2 d hx2

/-! ## 3. `.rodata` Constants & 128-Bit AdvSIMD Helpers -/

theorem cst16_off1b0_eq : cst16_off1b0Atom.bytes = Arm64.leBytes128 (0#64 ++ 1#64) := by decide
theorem cst16_off1d0_eq : cst16_off1d0Atom.bytes = Arm64.leBytes128 (0#64 ++ 1#64) := by decide
theorem cst16_off1c0_eq : cst16_off1c0Atom.bytes = Arm64.leBytes128 (bias16_k ++ bias16_0) := by decide
theorem cst16_off1e0_eq : cst16_off1e0Atom.bytes = Arm64.leBytes128 (bias16_k ++ bias16_0) := by decide

theorem leBytes128_append64 (hi lo : BitVec 64) :
    Arm64.leBytes128 (hi ++ lo) = Arm64.leBytes64 lo ++ Arm64.leBytes64 hi := by
  unfold Arm64.leBytes128
  rw [show (hi ++ lo : BitVec 128).extractLsb' 0 64 = lo by bv_bits,
      show (hi ++ lo : BitVec 128).extractLsb' 64 64 = hi by bv_bits]

@[simp] theorem bv128_lo64 (hi lo : BitVec 64) : (hi ++ lo : BitVec 128).truncate 64 = lo := by bv_bits
theorem bv128_zext64 (x : BitVec 64) : x.zeroExtend 128 = 0#64 ++ x := by bv_bits
@[simp] theorem bv128_and_pair (a1 a0 b1 b0 : BitVec 64) :
    (a1 ++ a0 : BitVec 128) &&& (b1 ++ b0) = (a1 &&& b1) ++ (a0 &&& b0) := by bv_bits
@[simp] theorem bv128_xor_pair (a1 a0 b1 b0 : BitVec 64) :
    (a1 ++ a0 : BitVec 128) ^^^ (b1 ++ b0) = (a1 ^^^ b1) ++ (a0 ^^^ b0) := by bv_bits
@[simp] theorem bv64_xor_cancel_left (a b : BitVec 64) : (a ^^^ b) ^^^ a = b := by bv_bits
@[simp] theorem bv64_xor_cancel_right (a b : BitVec 64) : (a ^^^ b) ^^^ b = a := by bv_bits

@[expose] def mask64In128 : BitVec 128 := (1#128 <<< 64) - 1#128

private theorem mask64In128_eq : mask64In128 = 0xffffffffffffffff#128 := rfl

private theorem bv128_lo_mask (hi lo : BitVec 64) :
    ((hi ++ lo : BitVec 128) >>> 0) &&& mask64In128 = lo.zeroExtend 128 := by
  rw [mask64In128_eq]; bv_bits

private theorem bv128_hi_mask (hi lo : BitVec 64) :
    ((hi ++ lo : BitVec 128) >>> 64) &&& mask64In128 = hi.zeroExtend 128 := by
  rw [mask64In128_eq]; bv_bits

private theorem bv128_pack_lanes (c0 c1 : BitVec 64) :
    ((0#128 ||| (c0.zeroExtend 128 <<< 0)) ||| (c1.zeroExtend 128 <<< 64)) = c1 ++ c0 := by bv_bits

private theorem bv128_zext_sub_mask (a b : BitVec 64) :
    (a.zeroExtend 128 - b.zeroExtend 128) &&& mask64In128 = (a - b).zeroExtend 128 := by
  apply BitVec.eq_of_toNat_eq
  have ha := a.isLt; have hb := b.isLt
  have hm : mask64In128.toNat = 2 ^ 64 - 1 := by decide
  simp only [BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod, BitVec.zeroExtend,
    BitVec.toNat_sub, BitVec.toNat_setWidth_of_le (by decide : 64 ≤ 128)]
  have hdvd : (2 ^ 64 : Nat) ∣ 2 ^ 128 := ⟨2 ^ 64, by decide⟩
  rw [Nat.mod_mod_of_dvd _ hdvd]
  have hk : 2 ^ 128 - b.toNat + a.toNat = (2 ^ 64 - b.toNat + a.toNat) + 2 ^ 64 * (2 ^ 64 - 1) := by
    have : (2 ^ 64 : Nat) * (2 ^ 64 - 1) + 2 ^ 64 = 2 ^ 128 := by decide
    omega
  rw [hk, Nat.add_mul_mod_self_left]

theorem zipSimdLanes_sub_2d (a1 a0 b1 b0 : BitVec 64) :
    Arm64.zipSimdLanes true 64 (a1 ++ a0) (b1 ++ b0) (fun a b => a - b) =
      (a1 - b1) ++ (a0 - b0) := by
  have hunf : Arm64.zipSimdLanes true 64 (a1 ++ a0) (b1 ++ b0) (fun a b => a - b) =
      ((0#128 ||| (((((a1 ++ a0) >>> 0) &&& mask64In128) -
          (((b1 ++ b0) >>> 0) &&& mask64In128)) &&& mask64In128) <<< 0) |||
        (((((a1 ++ a0) >>> 64) &&& mask64In128) -
          (((b1 ++ b0) >>> 64) &&& mask64In128)) &&& mask64In128) <<< 64) := by
    dsimp only [Arm64.zipSimdLanes]; simp only [Std.Legacy.Range.forIn_eq_forIn_range']; rfl
  rw [hunf, bv128_lo_mask, bv128_lo_mask, bv128_hi_mask, bv128_hi_mask,
      bv128_zext_sub_mask, bv128_zext_sub_mask, bv128_pack_lanes]

private theorem usra51_lane_eq (n d : BitVec 64) :
    (d.zeroExtend 128 + Arm64.intToSimdLane 64
      (Arm64.aslRShr (Arm64.simdLaneUInt 64 (n.zeroExtend 128)) 51 false)) &&& mask64In128 =
    (d + (n >>> 51)).zeroExtend 128 := by
  have hm : mask64In128.toNat = 2 ^ 64 - 1 := by decide
  have hsh : Arm64.intToSimdLane 64
      (Arm64.aslRShr (Arm64.simdLaneUInt 64 (n.zeroExtend 128)) 51 false) =
      (n >>> 51).zeroExtend 128 := by
    have hlt := n.isLt
    have hmn : n.zeroExtend 128 &&& mask64In128 = n.zeroExtend 128 := by rw [mask64In128_eq]; bv_bits
    unfold Arm64.simdLaneUInt Arm64.aslRShr Arm64.intToSimdLane
    change BitVec.ofInt 128 (Int.ofNat (n.zeroExtend 128 &&& mask64In128).toNat / Int.ofNat (1 <<< 51)) &&&
        mask64In128 = (n >>> 51).zeroExtend 128
    rw [hmn]
    apply BitVec.eq_of_toNat_eq
    have h64_128 : (2 ^ 64 : Nat) < 2 ^ 128 := by decide
    simp only [BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod, BitVec.zeroExtend,
      BitVec.toNat_setWidth_of_le (by decide : 64 ≤ 128), BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, BitVec.toNat_ofInt, show (1 <<< 51 : Nat) = 2 ^ 51 from rfl]
    rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, ← Int.natCast_ediv, ← Int.natCast_emod,
        Int.toNat_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hsh]; apply BitVec.eq_of_toNat_eq
  have hd := d.isLt; have hn := (n >>> 51).isLt
  have hsum : d.toNat + (n >>> 51).toNat < 2 ^ 128 := by
    have : (2 ^ 64 : Nat) + 2 ^ 64 < 2 ^ 128 := by decide
    omega
  simp only [BitVec.zeroExtend, BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod,
    BitVec.toNat_add, BitVec.toNat_setWidth_of_le (by decide : 64 ≤ 128), Nat.mod_eq_of_lt hsum]

theorem zipSimdLanes_usra51_2d (n1 n0 d1 d0 : BitVec 64) :
    Arm64.zipSimdLanes true 64 (n1 ++ n0) (d1 ++ d0)
      (fun lane acc => acc + Arm64.intToSimdLane 64
        (Arm64.aslRShr (Arm64.simdLaneUInt 64 lane) 51 false)) =
      (d1 + (n1 >>> 51)) ++ (d0 + (n0 >>> 51)) := by
  have hunf : Arm64.zipSimdLanes true 64 (n1 ++ n0) (d1 ++ d0)
      (fun lane acc => acc + Arm64.intToSimdLane 64
        (Arm64.aslRShr (Arm64.simdLaneUInt 64 lane) 51 false)) =
      ((0#128 ||| (((((d1 ++ d0) >>> 0) &&& mask64In128) +
          Arm64.intToSimdLane 64
            (Arm64.aslRShr (Arm64.simdLaneUInt 64 (((n1 ++ n0) >>> 0) &&& mask64In128)) 51 false)) &&&
            mask64In128) <<< 0) |||
        (((((d1 ++ d0) >>> 64) &&& mask64In128) +
          Arm64.intToSimdLane 64
            (Arm64.aslRShr (Arm64.simdLaneUInt 64 (((n1 ++ n0) >>> 64) &&& mask64In128)) 51 false)) &&&
            mask64In128) <<< 64) := by
    dsimp only [Arm64.zipSimdLanes]; simp only [Std.Legacy.Range.forIn_eq_forIn_range']; rfl
  rw [hunf, bv128_lo_mask, bv128_lo_mask, bv128_hi_mask, bv128_hi_mask,
      usra51_lane_eq, usra51_lane_eq, bv128_pack_lanes]

@[simp] theorem dup_2d_const (x : BitVec 64) :
    Arm64.mapSimdLanes true 64 0#128 (fun _ => x.zeroExtend 128 &&& mask64In128) = x ++ x := by
  have hunf : Arm64.mapSimdLanes true 64 0#128 (fun _ => x.zeroExtend 128 &&& mask64In128) =
      ((0#128 ||| (((x.zeroExtend 128 &&& mask64In128) &&& mask64In128) <<< 0)) |||
        (((x.zeroExtend 128 &&& mask64In128) &&& mask64In128) <<< 64)) := by
    dsimp only [Arm64.mapSimdLanes]; simp only [Std.Legacy.Range.forIn_eq_forIn_range']; rfl
  have hm : x.zeroExtend 128 &&& mask64In128 = x.zeroExtend 128 := by rw [mask64In128_eq]; bv_bits
  rw [hunf, hm, hm, bv128_pack_lanes]

/-! ## 4. Stack, Table, & Output `ptsTo` Decomposition Lemmas -/

theorem ptsTo_affineNiels51Bytes_3 (ptr : BitVec 64) (dq : Dfrac) (n : AffineNiels51) :
    ptsTo ptr dq (affineNiels51Bytes n) =
      (ptsTo ptr dq (fe51Bytes n.y_plus_x) ∗
       ptsTo (ptr + 40#64) dq (fe51Bytes n.y_minus_x) ∗
       ptsTo (ptr + 80#64) dq (fe51Bytes n.xy2d)) := by
  dsimp only [affineNiels51Bytes]; simp only [List.append_assoc]
  rw [AtomSep.ptsTo_append (by simp), AtomSep.ptsTo_append (by simp)]
  simp only [Field51Base.length_fe51Bytes, BitVec.add_assoc]; rfl

theorem ptsTo_projNiels51Bytes_4 (ptr : BitVec 64) (dq : Dfrac) (n : ProjNiels51) :
    ptsTo ptr dq (projNiels51Bytes n) =
      (ptsTo ptr dq (fe51Bytes n.Y_plus_X) ∗
       ptsTo (ptr + 40#64) dq (fe51Bytes n.Y_minus_X) ∗
       ptsTo (ptr + 80#64) dq (fe51Bytes n.Z) ∗
       ptsTo (ptr + 120#64) dq (fe51Bytes n.T2d)) := by
  dsimp only [projNiels51Bytes]; simp only [List.append_assoc]
  rw [AtomSep.ptsTo_append (by simp), AtomSep.ptsTo_append (by simp), AtomSep.ptsTo_append (by simp)]
  simp only [Field51Base.length_fe51Bytes, BitVec.add_assoc]; rfl

private theorem fe51_split_32_8 (p : BitVec 64) (dq : Dfrac) (fe : Fe51) :
    ptsTo p dq (fe51Bytes fe) =
      (ptsTo p dq ((Arm64.leBytes64 fe.l0 ++ Arm64.leBytes64 fe.l1) ++
          (Arm64.leBytes64 fe.l2 ++ Arm64.leBytes64 fe.l3)) ∗
       ptsTo (p + 32#64) dq (Arm64.leBytes64 fe.l4)) := by
  have hg : fe51Bytes fe = ((Arm64.leBytes64 fe.l0 ++ Arm64.leBytes64 fe.l1) ++
      (Arm64.leBytes64 fe.l2 ++ Arm64.leBytes64 fe.l3)) ++ Arm64.leBytes64 fe.l4 := by
    simp [fe51Bytes, List.append_assoc]
  rw [hg, AtomSep.ptsTo_append (by simp)]
  simp

private theorem fe51_split_8_32 (p : BitVec 64) (dq : Dfrac) (fe : Fe51) :
    ptsTo p dq (fe51Bytes fe) =
      (ptsTo p dq (Arm64.leBytes64 fe.l0) ∗
       ptsTo (p + 8#64) dq ((Arm64.leBytes64 fe.l1 ++ Arm64.leBytes64 fe.l2) ++
          (Arm64.leBytes64 fe.l3 ++ Arm64.leBytes64 fe.l4))) := by
  have hg : fe51Bytes fe = Arm64.leBytes64 fe.l0 ++
      ((Arm64.leBytes64 fe.l1 ++ Arm64.leBytes64 fe.l2) ++
        (Arm64.leBytes64 fe.l3 ++ Arm64.leBytes64 fe.l4)) := by
    simp [fe51Bytes, List.append_assoc]
  rw [hg, AtomSep.ptsTo_append (by simp), AtomSep.length_leBytes64]

theorem ptsTo_affineNiels51Bytes_select (ptr : BitVec 64) (dq : Dfrac) (n : AffineNiels51) :
    ptsTo ptr dq (affineNiels51Bytes n) =
      (ptsTo ptr dq (Arm64.leBytes128 (n.y_plus_x.l1 ++ n.y_plus_x.l0) ++
          Arm64.leBytes128 (n.y_plus_x.l3 ++ n.y_plus_x.l2)) ∗
       ptsTo (ptr + 32#64) dq (Arm64.leBytes64 n.y_plus_x.l4) ∗
       ptsTo (ptr + 40#64) dq (Arm64.leBytes64 n.y_minus_x.l0) ∗
       ptsTo (ptr + 48#64) dq (Arm64.leBytes128 (n.y_minus_x.l2 ++ n.y_minus_x.l1) ++
          Arm64.leBytes128 (n.y_minus_x.l4 ++ n.y_minus_x.l3)) ∗
       ptsTo (ptr + 80#64) dq (Arm64.leBytes64 n.xy2d.l0) ∗
       ptsTo (ptr + 88#64) dq (Arm64.leBytes128 (n.xy2d.l2 ++ n.xy2d.l1)) ∗
       ptsTo (ptr + 104#64) dq (Arm64.leBytes128 (n.xy2d.l4 ++ n.xy2d.l3))) := by
  have hxy : ptsTo (ptr + 80#64 + 8#64) dq
      ((Arm64.leBytes64 n.xy2d.l1 ++ Arm64.leBytes64 n.xy2d.l2) ++
        (Arm64.leBytes64 n.xy2d.l3 ++ Arm64.leBytes64 n.xy2d.l4)) =
      (ptsTo (ptr + 88#64) dq (Arm64.leBytes64 n.xy2d.l1 ++ Arm64.leBytes64 n.xy2d.l2) ∗
       ptsTo (ptr + 104#64) dq (Arm64.leBytes64 n.xy2d.l3 ++ Arm64.leBytes64 n.xy2d.l4)) := by
    rw [AtomSep.ptsTo_append (by simp)]
    simp only [List.length_append, AtomSep.length_leBytes64, BitVec.add_assoc]; rfl
  rw [ptsTo_affineNiels51Bytes_3, fe51_split_32_8 ptr, fe51_split_8_32 (ptr + 40#64),
      fe51_split_8_32 (ptr + 80#64), hxy]
  simp only [leBytes128_append64, AtomSep.sepConj_assoc, BitVec.add_assoc]; rfl

theorem ptsTo_projNiels51Bytes_select (ptr : BitVec 64) (dq : Dfrac) (n : ProjNiels51) :
    ptsTo ptr dq (projNiels51Bytes n) =
      (ptsTo ptr dq (Arm64.leBytes128 (n.Y_plus_X.l1 ++ n.Y_plus_X.l0) ++
          Arm64.leBytes128 (n.Y_plus_X.l3 ++ n.Y_plus_X.l2)) ∗
       ptsTo (ptr + 32#64) dq (Arm64.leBytes64 n.Y_plus_X.l4) ∗
       ptsTo (ptr + 40#64) dq (Arm64.leBytes64 n.Y_minus_X.l0) ∗
       ptsTo (ptr + 48#64) dq (Arm64.leBytes128 (n.Y_minus_X.l2 ++ n.Y_minus_X.l1) ++
          Arm64.leBytes128 (n.Y_minus_X.l4 ++ n.Y_minus_X.l3)) ∗
       ptsTo (ptr + 80#64) dq (Arm64.leBytes128 (n.Z.l1 ++ n.Z.l0) ++
          Arm64.leBytes128 (n.Z.l3 ++ n.Z.l2)) ∗
       ptsTo (ptr + 112#64) dq (Arm64.leBytes64 n.Z.l4 ++ Arm64.leBytes64 n.T2d.l0) ∗
       ptsTo (ptr + 128#64) dq (Arm64.leBytes128 (n.T2d.l2 ++ n.T2d.l1) ++
          Arm64.leBytes128 (n.T2d.l4 ++ n.T2d.l3))) := by
  rw [ptsTo_projNiels51Bytes_4, fe51_split_32_8 ptr, fe51_split_8_32 (ptr + 40#64),
      fe51_split_32_8 (ptr + 80#64), fe51_split_8_32 (ptr + 120#64)]
  simp only [leBytes128_append64, BitVec.add_assoc, BitVec.reduceAdd, AtomSep.sepConj_assoc]
  have hmrg : (ptsTo (ptr + 112#64) dq (Arm64.leBytes64 n.Z.l4) ∗
      ptsTo (ptr + 120#64) dq (Arm64.leBytes64 n.T2d.l0)) =
      ptsTo (ptr + 112#64) dq (Arm64.leBytes64 n.Z.l4 ++ Arm64.leBytes64 n.T2d.l0) := by
    rw [AtomSep.ptsTo_append (by simp), AtomSep.length_leBytes64]; simp only [BitVec.add_assoc]; rfl
  rw [← AtomSep.sepConj_assoc (ptsTo (ptr + 112#64) dq _), hmrg]

theorem ptsToUninit_120_select (ptr : BitVec 64) :
    ptsToUninit ptr 120 =
      (ptsToUninit ptr 32 ∗ ptsToUninit (ptr + 32#64) 8 ∗ ptsToUninit (ptr + 40#64) 8 ∗
       ptsToUninit (ptr + 48#64) 32 ∗ ptsToUninit (ptr + 80#64) 8 ∗
       ptsToUninit (ptr + 88#64) 16 ∗ ptsToUninit (ptr + 104#64) 16) := by
  have u := @AtomSep.ptsToUninit_add ptr
  rw [u (by decide : 104 + 16 ≤ _), u (by decide : 88 + 16 ≤ _), u (by decide : 80 + 8 ≤ _),
      u (by decide : 48 + 32 ≤ _), u (by decide : 40 + 8 ≤ _), u (by decide : 32 + 8 ≤ _)]
  simp only [AtomSep.sepConj_assoc]

theorem ptsToUninit_160_select (ptr : BitVec 64) :
    ptsToUninit ptr 160 =
      (ptsToUninit ptr 32 ∗ ptsToUninit (ptr + 32#64) 8 ∗ ptsToUninit (ptr + 40#64) 8 ∗
       ptsToUninit (ptr + 48#64) 32 ∗ ptsToUninit (ptr + 80#64) 32 ∗
       ptsToUninit (ptr + 112#64) 16 ∗ ptsToUninit (ptr + 128#64) 32) := by
  have u := @AtomSep.ptsToUninit_add ptr
  rw [u (by decide : 128 + 32 ≤ _), u (by decide : 112 + 16 ≤ _), u (by decide : 80 + 32 ≤ _),
      u (by decide : 48 + 32 ≤ _), u (by decide : 40 + 8 ≤ _), u (by decide : 32 + 8 ≤ _)]
  simp only [AtomSep.sepConj_assoc]

end LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesSelectMath
