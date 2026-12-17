/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Base
import LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.PointCodec

/-!
# Shared `.rodata`, AdvSIMD NEON Packing, `u64×4`/`u64×8` Unpacking, & Framing Helpers (`ScalarPackBase`)

Shared foundation for `ScalarReduce`, `ScalarWide`, `ScalarAdd`, `ScalarMul`, and `ScalarLowIR`:
1. Persistent `RODataAtomLoaded` extractors (`ro_u128`, `ro_s52`, `with_roData_u128`).
2. 2×64-bit AdvSIMD (`dup`, `ins`, `ushl.2d`, `uzp1`) packing bridges to `natToLeBytes 32`.
3. `u64×4` / `u64×8` 32/64-byte unpacking (`wideLoW64`, `wideHiW64`, `hwUnpack32_l0..l4`),
   `lsl`-sub identities, and limbwise modular addition (`scalar52_add_limbs_spec`).
4. Shared SymExec chunk-framing & callee-saved (`UpperCS`) helpers for `ScalarAdd` & `ScalarMul`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.ScalarPackBase

open Arm64 (mapSimdLanes zipSimdLanes getSimdLane)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac MachineRegs CalleeSavedPreserved Reaches ReachesAt Entails emp
  regsOwn ptsTo ptsToU64 ptsToU128 sepExists pure_sepConj_elim_left pure_sepConj_intro_left
  sepExists_elim sepConj_mono sepConj_mono_left sepConj_mono_right pers_dup
)
open AtomSep.ObjLink (
  LinkPlacement ObjDataAtom RODataAtomLoaded
  roDataAtomLoaded_noRelocs dataAtomRealizesSlice_bounds
)
open VerifiedLibraries.Common (edOrderL leBytesToNat natToLeBytes)
open LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.PointCodec (
  leBytesToNat_cons
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Base (
  Scalar52 mask52 pow2_260 scalar52Val scalar52Bytes
  Scalar52Limbs52 Scalar52Bounded Scalar52Canonical
  scalar52Val_testBit_of_limbs52 bv64_and_mask52_toNat bv64_ushr52_toNat mask52_lt
)

/-! ## 1. Persistent `RODataAtomLoaded` Extractors -/

abbrev Ro16Ok (pl : LinkPlacement) (a : ObjDataAtom) : Prop :=
  (pl.atomAddr a.id).toNat % 16 = 0 ∧ (pl.atomAddr a.id).toNat + 16 ≤ 2 ^ 48

theorem ro_u128 {pl : LinkPlacement} (a : ObjDataAtom) (v : BitVec 128)
    (hnorel : a.relocs = [] := by rfl) (hlen : a.bytes.length = a.size := by decide)
    (hb : a.bytes = Arm64.leBytes128 v := by decide) :
    RODataAtomLoaded a pl ⊢ ptsToU128 (pl.atomAddr a.id) .discarded v := by
  unfold ptsToU128; rw [← hb]; exact roDataAtomLoaded_noRelocs hnorel hlen

theorem ro_s52 {pl : LinkPlacement} (a : ObjDataAtom) (s : Scalar52)
    (hnorel : a.relocs = [] := by rfl) (hlen : a.bytes.length = a.size := by decide)
    (hb : a.bytes = scalar52Bytes s := by decide) :
    RODataAtomLoaded a pl ⊢ ptsTo (pl.atomAddr a.id) .discarded (scalar52Bytes s) := by
  rw [← hb]; exact roDataAtomLoaded_noRelocs hnorel hlen

/-- Extract persistent `ptsTo`, alignment, and 48-bit address bounds from a relocation-free
    `RODataAtomLoaded`. -/
theorem roDataAtomLoaded_ptsTo_bounds {atom : ObjDataAtom} {pl : LinkPlacement}
    (hnorel : atom.relocs = [] := by rfl)
    (hlen : atom.bytes.length = atom.size := by decide) :
    RODataAtomLoaded atom pl ⊢
      ⌜(pl.atomAddr atom.id).toNat % Nat.max atom.align 1 = 0 ∧
        (pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 48⌝ ∗
      ptsTo (pl.atomAddr atom.id) .discarded atom.bytes := by
  refine Entails.trans (Entails.of_eq (pers_dup (RODataAtomLoaded atom pl))) ?_
  refine sepConj_mono ?_ (roDataAtomLoaded_noRelocs (hnorel := hnorel) (hlen := hlen))
  unfold RODataAtomLoaded
  apply sepExists_elim; intro slice
  apply pure_sepConj_elim_left; intro hreal
  have hb := dataAtomRealizesSlice_bounds hreal
  exact Entails.trans (by sep_cancel : ptsTo (pl.atomAddr atom.id) .discarded slice ⊢ emp)
    (by simpa using pure_sepConj_intro_left hb.2 (Entails.rfl (P := emp)))

theorem roData_u128_ent {pl : LinkPlacement} (atom : ObjDataAtom) (val : BitVec 128)
    (hnorel : atom.relocs = [] := by rfl) (hlen : atom.bytes.length = atom.size := by decide)
    (haln : Nat.max atom.align 1 = 16 := by rfl) (hsz : atom.size = 16 := by rfl)
    (hb : atom.bytes = Arm64.leBytes128 val := by decide) :
    RODataAtomLoaded atom pl ⊢
      ⌜Ro16Ok pl atom⌝ ∗ ptsToU128 (pl.atomAddr atom.id) .discarded val := by
  have h := roDataAtomLoaded_ptsTo_bounds (atom := atom) (pl := pl) hnorel hlen
  rw [haln, hsz, hb] at h; exact h

theorem with_roData_u128 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {pc : BitVec 64}
    (atom : ObjDataAtom) (val : BitVec 128) {post : BitVec 64 → SepProp}
    (hro : ctx ⊢ RODataAtomLoaded atom pl)
    (hnorel : atom.relocs = [] := by rfl) (hlen : atom.bytes.length = atom.size := by decide)
    (haln : Nat.max atom.align 1 = 16 := by rfl) (hsz : atom.size = 16 := by rfl)
    (hb : atom.bytes = Arm64.leBytes128 val := by decide)
    (hk : Ro16Ok pl atom →
      Reaches onExit pc (ctx ∗ ptsToU128 (pl.atomAddr atom.id) .discarded val ∗ R) post) :
    Reaches onExit pc (ctx ∗ R) post := by
  have hdup : (ctx ∗ R) ⊢ (ctx ∗ RODataAtomLoaded atom pl ∗ R) := by
    refine Entails.trans (sepConj_mono_left R (Entails.of_eq (pers_dup ctx))) ?_
    rw [AtomSep.sepConj_assoc]; exact sepConj_mono_right ctx (sepConj_mono_left R hro)
  have hb' := roData_u128_ent (pl := pl) atom val hnorel hlen haln hsz hb
  refine Reaches.mono_pre hdup ?_
  refine Reaches.mono_pre (sepConj_mono_right ctx (sepConj_mono_left R hb')) ?_
  refine Reaches.mono_pre
    (show _ ⊢ (⌜Ro16Ok pl atom⌝ ∗ (ctx ∗ ptsToU128 (pl.atomAddr atom.id) .discarded val ∗ R)) by
      sep_perm) ?_
  exact Reaches.pure_left hk

/-! ## 2. 2×64-Bit AdvSIMD (`dup`, `ins`, `ushl`, `uzp1`) & 32-Byte Packing -/

theorem lane64_append64_0 (hi lo : BitVec 64) : AtomSep.Pure.lane64 (hi ++ lo) 0 = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [AtomSep.Pure.getLsbD_lane64 _ 0 k hk, Nat.zero_mul, Nat.zero_add, BitVec.getLsbD_append]
  simp [hk]

theorem lane64_append64_1 (hi lo : BitVec 64) : AtomSep.Pure.lane64 (hi ++ lo) 1 = hi := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [AtomSep.Pure.getLsbD_lane64 _ 1 k hk, Nat.one_mul, BitVec.getLsbD_append]
  simp [show ¬(64 + k < 64) by omega]

theorem eq_append_of_lane64 {v : BitVec 128} {hi lo : BitVec 64}
    (h0 : AtomSep.Pure.lane64 v 0 = lo) (h1 : AtomSep.Pure.lane64 v 1 = hi) :
    v = hi ++ lo := by
  apply AtomSep.Pure.eq_of_lane64_eq; intro i hi2
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · rw [h0, lane64_append64_0]
  · rw [h1, lane64_append64_1]

private theorem mask_lo128 (x y : BitVec 64) :
    (x ++ y : BitVec 128) &&& 0xffffffffffffffff#128 = y.zeroExtend 128 := by bv_bits

private theorem mask_hi128 (x y : BitVec 64) :
    ((x ++ y : BitVec 128) >>> 64) &&& 0xffffffffffffffff#128 = x.zeroExtend 128 := by bv_bits

private theorem lane8_even_eq_lane16 (v : BitVec 128) (j : Nat) :
    AtomSep.Pure.lane8 v (2 * j) = (AtomSep.Pure.lane16 v j).truncate 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [AtomSep.Pure.getLsbD_lane8 v (2 * j) k hk]
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and]
  rw [AtomSep.Pure.getLsbD_lane16 v j k (by omega)]; congr 1; omega

private theorem lane16_even_eq_lane32 (v : BitVec 128) (j : Nat) :
    AtomSep.Pure.lane16 v (2 * j) = (AtomSep.Pure.lane32 v j).truncate 16 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [AtomSep.Pure.getLsbD_lane16 v (2 * j) k hk]
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and]
  rw [AtomSep.Pure.getLsbD_lane32 v j k (by omega)]; congr 1; omega

private theorem lane32_even_eq_lane64 (v : BitVec 128) (j : Nat) :
    AtomSep.Pure.lane32 v (2 * j) = (AtomSep.Pure.lane64 v j).truncate 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [AtomSep.Pure.getLsbD_lane32 v (2 * j) k hk]
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and]
  rw [AtomSep.Pure.getLsbD_lane64 v j k (by omega)]; congr 1; omega

private theorem trunc8_trunc16_trunc32 (x : BitVec 64) :
    ((x.truncate 32).truncate 16).truncate 8 = x.truncate 8 := by bv_bits

/-- A 3-level `uzp1.4s -> uzp1.8h -> uzp1.16b` tree extracts the low byte of each of the 16
    64-bit lanes across `U0 .. U7` in order. -/
theorem uzp1_tree_leBytes128 (U0 U1 U2 U3 U4 U5 U6 U7 : BitVec 128) :
    Arm64.leBytes128
      (AtomSep.Pure.simdUzp1_8
        (AtomSep.Pure.simdUzp1_16
          (AtomSep.Pure.simdUzp1_32 U0 U1)
          (AtomSep.Pure.simdUzp1_32 U2 U3))
        (AtomSep.Pure.simdUzp1_16
          (AtomSep.Pure.simdUzp1_32 U4 U5)
          (AtomSep.Pure.simdUzp1_32 U6 U7))) =
      [(AtomSep.Pure.lane64 U0 0).truncate 8, (AtomSep.Pure.lane64 U0 1).truncate 8,
       (AtomSep.Pure.lane64 U1 0).truncate 8, (AtomSep.Pure.lane64 U1 1).truncate 8,
       (AtomSep.Pure.lane64 U2 0).truncate 8, (AtomSep.Pure.lane64 U2 1).truncate 8,
       (AtomSep.Pure.lane64 U3 0).truncate 8, (AtomSep.Pure.lane64 U3 1).truncate 8,
       (AtomSep.Pure.lane64 U4 0).truncate 8, (AtomSep.Pure.lane64 U4 1).truncate 8,
       (AtomSep.Pure.lane64 U5 0).truncate 8, (AtomSep.Pure.lane64 U5 1).truncate 8,
       (AtomSep.Pure.lane64 U6 0).truncate 8, (AtomSep.Pure.lane64 U6 1).truncate 8,
       (AtomSep.Pure.lane64 U7 0).truncate 8, (AtomSep.Pure.lane64 U7 1).truncate 8] := by
  have hr16 : List.range 16 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] := rfl
  rw [AtomSep.Pure.leBytes128_eq_lanes8, AtomSep.Pure.lanes8, hr16]
  dsimp only [List.map]
  simp (config := { decide := true }) only [AtomSep.Pure.lane8_uzp1, lane8_even_eq_lane16,
    AtomSep.Pure.lane16_uzp1, lane16_even_eq_lane32, AtomSep.Pure.lane32_uzp1,
    lane32_even_eq_lane64, ↓reduceIte, trunc8_trunc16_trunc32]

@[simp] theorem dup2d_eq_append (x : BitVec 64) :
    mapSimdLanes true 64 0#128 (fun _ => x.zeroExtend 128 &&& ((1#128 <<< 64) - 1#128)) =
      (x ++ x) := by
  dsimp only [mapSimdLanes]
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  change (List.range 2).foldl (fun acc i =>
      acc ||| ((((x.zeroExtend 128 &&& 0xffffffffffffffff#128) &&& 0xffffffffffffffff#128) <<<
        (i * 64)))) 0#128 = x ++ x
  simp only [List.range, List.range.loop, List.foldl, Nat.zero_mul, Nat.one_mul,
    BitVec.shiftLeft_zero, BitVec.zero_or, BitVec.and_assoc, BitVec.and_self]
  bv_bits

@[simp] theorem zext128_eq_append (x : BitVec 64) : x.zeroExtend 128 = (0#64 ++ x) := by bv_bits

theorem dup2d_append_zero (x : BitVec 64) :
    mapSimdLanes true 64 0#128 (fun _ => (0#64 ++ x : BitVec 128) &&& 0xffffffffffffffff#128) =
      x ++ x := by
  rw [← zext128_eq_append]; exact dup2d_eq_append x

@[simp] theorem dup2d_lane0_append (a1 a0 : BitVec 64) :
    mapSimdLanes true 64 0#128 (fun _ => getSimdLane (a1 ++ a0) 64 0) = (a0 ++ a0) := by
  have hg : getSimdLane (a1 ++ a0) 64 0 = (0#64 ++ a0) &&& 0xffffffffffffffff#128 := by
    unfold getSimdLane
    have hm : ((1#128 <<< 64) - 1#128) = 0xffffffffffffffff#128 := rfl
    rw [Nat.zero_mul, BitVec.ushiftRight_zero, hm, mask_lo128 a1 a0, ← mask_lo128 0#64 a0]
  rw [hg]; exact dup2d_append_zero a0

@[simp] theorem dup2d_lane1_append (a1 a0 : BitVec 64) :
    mapSimdLanes true 64 0#128 (fun _ => getSimdLane (a1 ++ a0) 64 1) = (a1 ++ a1) := by
  have hg : getSimdLane (a1 ++ a0) 64 1 = (0#64 ++ a1) &&& 0xffffffffffffffff#128 := by
    unfold getSimdLane
    have hm : ((1#128 <<< 64) - 1#128) = 0xffffffffffffffff#128 := rfl
    rw [Nat.one_mul, hm, mask_hi128 a1 a0, ← mask_lo128 0#64 a1]
  rw [hg]; exact dup2d_append_zero a1

@[simp] theorem ins2d_1_append (a1 a0 x : BitVec 64) :
    (((a1 ++ a0 : BitVec 128) &&& 0xffffffffffffffff#128) |||
      (((0#64 ++ x : BitVec 128) &&& 0xffffffffffffffff#128) <<< 64)) = (x ++ a0) := by bv_bits

@[simp] theorem ins2d_1_append_zext (a1 a0 x : BitVec 64) :
    (((a1 ++ a0 : BitVec 128) &&& 0xffffffffffffffff#128) |||
      (((x.zeroExtend 128) &&& 0xffffffffffffffff#128) <<< 64)) = (x ++ a0) := by bv_bits

@[simp] theorem zip1_2d_append (a1 a0 b1 b0 : BitVec 64) :
    AtomSep.Pure.simdZip1_64 (a1 ++ a0) (b1 ++ b0) = (b0 ++ a0) := by
  apply AtomSep.Pure.eq_of_lane64_eq; intro i hi
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp

@[simp] theorem ext128_8_append (b1 b0 a1 a0 : BitVec 64) :
    (((b1 ++ b0 : BitVec 128) ++ (a1 ++ a0 : BitVec 128) : BitVec 256) >>> 64).truncate 128 =
      (b0 ++ a1) := by bv_bits

private theorem mask64_or_shift64 (u v : BitVec 128) :
    ((u &&& 0xffffffffffffffff#128) ||| ((v &&& 0xffffffffffffffff#128) <<< 64)) =
      (v.truncate 64 ++ u.truncate 64) := by bv_bits

@[simp] theorem lane64_zipSimdLanes_64 (a1 a0 b1 b0 : BitVec 64)
    (f : BitVec 128 → BitVec 128 → BitVec 128) {i : Nat} (hi : i < 2) :
    AtomSep.Pure.lane64 (zipSimdLanes true 64 (a1 ++ a0) (b1 ++ b0) f) i =
      if i = 0 then (f (0#64 ++ a0) (0#64 ++ b0)).truncate 64
      else (f (0#64 ++ a1) (0#64 ++ b1)).truncate 64 := by
  have hzip : zipSimdLanes true 64 (a1 ++ a0) (b1 ++ b0) f =
      ((f (0#64 ++ a1) (0#64 ++ b1)).truncate 64 ++ (f (0#64 ++ a0) (0#64 ++ b0)).truncate 64) := by
    unfold zipSimdLanes
    have hm128 : ((1#128 <<< 64) - 1#128) = 0xffffffffffffffff#128 := rfl
    have hr2 : List.range 2 = [0, 1] := rfl
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', hm128]
    change (List.range 2).foldl (fun acc j =>
        acc ||| (((f (((a1 ++ a0) >>> (j * 64)) &&& 0xffffffffffffffff#128)
                     (((b1 ++ b0) >>> (j * 64)) &&& 0xffffffffffffffff#128)) &&&
                  0xffffffffffffffff#128) <<< (j * 64))) 0#128 = _
    rw [hr2]; dsimp only [List.foldl]
    simp only [Nat.zero_mul, Nat.one_mul, BitVec.ushiftRight_zero, BitVec.shiftLeft_zero,
      BitVec.zero_or, mask_lo128, mask_hi128, zext128_eq_append]
    exact mask64_or_shift64 _ _
  rw [hzip]
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp

@[simp] theorem append_zero64_ushr_trunc64 (x : BitVec 64) (sh : Nat) :
    ((0#64 ++ x : BitVec 128) >>> sh).truncate 64 = x >>> sh := by bv_bits

private theorem append_zero64_mask64_trunc64 (x : BitVec 64) :
    (((0#64 ++ x : BitVec 128) <<< 0) &&& 18446744073709551615#128).truncate 64 = x := by bv_bits

/-- Generic `Arm64.zipSimdLanes` `ushl.2d` evaluator for constant right-shift vector `c`. -/
theorem ushl2d_sym_eq (a1 a0 : BitVec 64) (c : BitVec 128) (sh1 sh0 : Nat)
    (h0 : ((0#64 ++ c.truncate 64 : BitVec 128).truncate 8).toInt = -(sh0 : Int) := by decide)
    (h1 : ((0#64 ++ (c >>> 64).truncate 64 : BitVec 128).truncate 8).toInt = -(sh1 : Int) := by decide)
    (hs0 : sh0 < 64 := by decide) (hs1 : sh1 < 64 := by decide) :
    zipSimdLanes true 64 (a1 ++ a0) c
      (fun a b =>
        if 0 ≤ (BitVec.truncate 8 b).toInt then
          if 64 ≤ (BitVec.truncate 8 b).toInt.toNat then 0#128
          else a <<< (BitVec.truncate 8 b).toInt.toNat &&& 18446744073709551615#128
        else if 64 ≤ (-(BitVec.truncate 8 b).toInt).toNat then 0#128
          else a >>> (-(BitVec.truncate 8 b).toInt).toNat) =
      (a1 >>> sh1) ++ (a0 >>> sh0) := by
  have hc : c = (c >>> 64).truncate 64 ++ c.truncate 64 := by bv_bits
  have hl : ∀ (a k : BitVec 64) (sh : Nat),
      ((0#64 ++ k : BitVec 128).truncate 8).toInt = -(sh : Int) → sh < 64 →
      (if 0 ≤ (BitVec.truncate 8 (0#64 ++ k)).toInt then
        if 64 ≤ (BitVec.truncate 8 (0#64 ++ k)).toInt.toNat then 0#128
        else (0#64 ++ a) <<< (BitVec.truncate 8 (0#64 ++ k)).toInt.toNat &&& 18446744073709551615#128
      else if 64 ≤ (-(BitVec.truncate 8 (0#64 ++ k)).toInt).toNat then 0#128
        else (0#64 ++ a) >>> (-(BitVec.truncate 8 (0#64 ++ k)).toInt).toNat).truncate 64 =
      a >>> sh := by
    intro a k sh hk hlt; rw [hk]
    by_cases hsh0 : sh = 0
    · subst hsh0
      have hz : (-((0 : Nat) : Int)) = 0 := rfl
      rw [hz]; simp only [Int.le_refl, ↓reduceIte, Int.toNat_zero, show ¬(64 ≤ 0) by omega,
        BitVec.ushiftRight_zero, append_zero64_mask64_trunc64]
    · have hneg : ¬(0 ≤ -(sh : Int)) := by omega
      have hnat : (- -(sh : Int)).toNat = sh := by omega
      simp only [hneg, ↓reduceIte, hnat, show ¬(64 ≤ sh) by omega, append_zero64_ushr_trunc64]
  rw [hc]; refine eq_append_of_lane64 ?_ ?_
  · rw [lane64_zipSimdLanes_64 _ _ _ _ _ (by omega)]; simpa using hl a0 _ sh0 h0 hs0
  · rw [lane64_zipSimdLanes_64 _ _ _ _ _ (by omega)]; simpa using hl a1 _ sh1 h1 hs1

abbrev symUshlOp (a b : BitVec 128) : BitVec 128 :=
  if 0 ≤ (BitVec.truncate 8 b).toInt then
    if 64 ≤ (BitVec.truncate 8 b).toInt.toNat then 0#128
    else a <<< (BitVec.truncate 8 b).toInt.toNat &&& 18446744073709551615#128
  else if 64 ≤ (-(BitVec.truncate 8 b).toInt).toNat then 0#128
    else a >>> (-(BitVec.truncate 8 b).toInt).toNat

theorem ushl2d_sym_4_0 (a1 a0 : BitVec 64) :
    zipSimdLanes true 64 (a1 ++ a0) 0xfffffffffffffffc0000000000000000#128 symUshlOp = (a1 >>> 4) ++ a0 := by
  simpa only [BitVec.ushiftRight_zero] using ushl2d_sym_eq a1 a0 _ 4 0
theorem ushl2d_sym_0_44 (a1 a0 : BitVec 64) :
    zipSimdLanes true 64 (a1 ++ a0) 0x0000000000000000ffffffffffffffd4#128 symUshlOp = a1 ++ (a0 >>> 44) := by
  simpa only [BitVec.ushiftRight_zero] using ushl2d_sym_eq a1 a0 _ 0 44
theorem ushl2d_sym_16_8 (a1 a0 : BitVec 64) :
    zipSimdLanes true 64 (a1 ++ a0) 0xfffffffffffffff0fffffffffffffff8#128 symUshlOp = (a1 >>> 16) ++ (a0 >>> 8) :=
  ushl2d_sym_eq a1 a0 _ 16 8
theorem ushl2d_sym_36_28 (a1 a0 : BitVec 64) :
    zipSimdLanes true 64 (a1 ++ a0) 0xffffffffffffffdcffffffffffffffe4#128 symUshlOp = (a1 >>> 36) ++ (a0 >>> 28) :=
  ushl2d_sym_eq a1 a0 _ 36 28
theorem ushl2d_sym_20_12 (a1 a0 : BitVec 64) :
    zipSimdLanes true 64 (a1 ++ a0) 0xffffffffffffffecfffffffffffffff4#128 symUshlOp = (a1 >>> 20) ++ (a0 >>> 12) :=
  ushl2d_sym_eq a1 a0 _ 20 12
theorem ushl2d_sym_24_16 (a1 a0 : BitVec 64) :
    zipSimdLanes true 64 (a1 ++ a0) 0xffffffffffffffe8fffffffffffffff0#128 symUshlOp = (a1 >>> 24) ++ (a0 >>> 16) :=
  ushl2d_sym_eq a1 a0 _ 24 16
theorem ushl2d_sym_8_0 (a1 a0 : BitVec 64) :
    zipSimdLanes true 64 (a1 ++ a0) 0xfffffffffffffff80000000000000000#128 symUshlOp = (a1 >>> 8) ++ a0 := by
  simpa only [BitVec.ushiftRight_zero] using ushl2d_sym_eq a1 a0 _ 8 0
theorem ushl2d_sym_40_32 (a1 a0 : BitVec 64) :
    zipSimdLanes true 64 (a1 ++ a0) 0xffffffffffffffd8ffffffffffffffe0#128 symUshlOp = (a1 >>> 40) ++ (a0 >>> 32) :=
  ushl2d_sym_eq a1 a0 _ 40 32
theorem ushl2d_sym_0_40 (a1 a0 : BitVec 64) :
    zipSimdLanes true 64 (a1 ++ a0) 0x0000000000000000ffffffffffffffd8#128 symUshlOp = a1 ++ (a0 >>> 40) := by
  simpa only [BitVec.ushiftRight_zero] using ushl2d_sym_eq a1 a0 _ 0 40
theorem ushl2d_sym_32_24 (a1 a0 : BitVec 64) :
    zipSimdLanes true 64 (a1 ++ a0) 0xffffffffffffffe0ffffffffffffffe8#128 symUshlOp = (a1 >>> 32) ++ (a0 >>> 24) :=
  ushl2d_sym_eq a1 a0 _ 32 24
theorem ushl2d_sym_28_20 (a1 a0 : BitVec 64) :
    zipSimdLanes true 64 (a1 ++ a0) 0xffffffffffffffe4ffffffffffffffec#128 symUshlOp = (a1 >>> 28) ++ (a0 >>> 20) :=
  ushl2d_sym_eq a1 a0 _ 28 20
theorem ushl2d_sym_12_4 (a1 a0 : BitVec 64) :
    zipSimdLanes true 64 (a1 ++ a0) 0xfffffffffffffff4fffffffffffffffc#128 symUshlOp = (a1 >>> 12) ++ (a0 >>> 4) :=
  ushl2d_sym_eq a1 a0 _ 12 4
theorem ushl2d_sym_44_36 (a1 a0 : BitVec 64) :
    zipSimdLanes true 64 (a1 ++ a0) 0xffffffffffffffd4ffffffffffffffdc#128 symUshlOp = (a1 >>> 44) ++ (a0 >>> 36) :=
  ushl2d_sym_eq a1 a0 _ 44 36

/-- Canonical 32-byte list emitted by all Scalar NEON `ushl` + `uzp1` packing blocks. -/
@[expose] def scalar52PackedList (s : Scalar52) : List (BitVec 8) :=
  [s.l0.truncate 8, (s.l0 >>> 8).truncate 8, (s.l0 >>> 16).truncate 8,
   (s.l0 >>> 24).truncate 8, (s.l0 >>> 32).truncate 8, (s.l0 >>> 40).truncate 8,
   (((s.l0 >>> 48 &&& 15#64) ||| (s.l1 <<< 4))).truncate 8,
   (s.l1 >>> 4).truncate 8, (s.l1 >>> 12).truncate 8, (s.l1 >>> 20).truncate 8,
   (s.l1 >>> 28).truncate 8, (s.l1 >>> 36).truncate 8, (s.l1 >>> 44).truncate 8,
   s.l2.truncate 8, (s.l2 >>> 8).truncate 8, (s.l2 >>> 16).truncate 8,
   (s.l2 >>> 24).truncate 8, (s.l2 >>> 32).truncate 8, (s.l2 >>> 40).truncate 8,
   (((s.l2 >>> 48 &&& 15#64) ||| (s.l3 <<< 4))).truncate 8,
   (s.l3 >>> 4).truncate 8, (s.l3 >>> 12).truncate 8, (s.l3 >>> 20).truncate 8,
   (s.l3 >>> 28).truncate 8, (s.l3 >>> 36).truncate 8, (s.l3 >>> 44).truncate 8,
   s.l4.truncate 8, (s.l4 >>> 8).truncate 8, (s.l4 >>> 16).truncate 8,
   (s.l4 >>> 24).truncate 8, (s.l4 >>> 32).truncate 8, (s.l4 >>> 40).truncate 8]

theorem wide_uzp1_trees_eq_packedList (s0 s1 s2 s3 s4 : BitVec 64) :
    let seam01 := ((s0 >>> 48 &&& 15#64) ||| (s1 <<< 4))
    let seam23 := ((s2 >>> 48 &&& 15#64) ||| (s3 <<< 4))
    Arm64.leBytes128
      (AtomSep.Pure.simdUzp1_8
        (AtomSep.Pure.simdUzp1_16
          (AtomSep.Pure.simdUzp1_32 ((s0 >>> 8) ++ s0) ((s0 >>> 24) ++ (s0 >>> 16)))
          (AtomSep.Pure.simdUzp1_32 ((s0 >>> 40) ++ (s0 >>> 32)) ((s1 >>> 4) ++ seam01)))
        (AtomSep.Pure.simdUzp1_16
          (AtomSep.Pure.simdUzp1_32 ((s1 >>> 20) ++ (s1 >>> 12)) ((s1 >>> 36) ++ (s1 >>> 28)))
          (AtomSep.Pure.simdUzp1_32 (s2 ++ (s1 >>> 44)) ((s2 >>> 16) ++ (s2 >>> 8))))) ++
    Arm64.leBytes128
      (AtomSep.Pure.simdUzp1_8
        (AtomSep.Pure.simdUzp1_16
          (AtomSep.Pure.simdUzp1_32 ((s2 >>> 32) ++ (s2 >>> 24)) (seam23 ++ (s2 >>> 40)))
          (AtomSep.Pure.simdUzp1_32 ((s3 >>> 12) ++ (s3 >>> 4)) ((s3 >>> 28) ++ (s3 >>> 20))))
        (AtomSep.Pure.simdUzp1_16
          (AtomSep.Pure.simdUzp1_32 ((s3 >>> 44) ++ (s3 >>> 36)) ((s4 >>> 8) ++ s4))
          (AtomSep.Pure.simdUzp1_32 ((s4 >>> 24) ++ (s4 >>> 16)) ((s4 >>> 40) ++ (s4 >>> 32))))) =
    scalar52PackedList ⟨s0, s1, s2, s3, s4⟩ := by
  intro seam01 seam23
  rw [uzp1_tree_leBytes128, uzp1_tree_leBytes128]
  simp only [lane64_append64_0, lane64_append64_1]; rfl

theorem ubfx_48_4_norm (x : BitVec 64) :
    (x >>> 48 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1)) = (x >>> 48 &&& 15#64) := rfl

private theorem pack_limb_byte_eq (x : BitVec 64) (sh idx n : Nat)
    (hbits : ∀ b < 8, n.testBit (8 * idx + b) = x.getLsbD (sh + b)) :
    (x >>> sh).truncate 8 = BitVec.ofNat 8 ((n / 256 ^ idx) % 256) := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  rw [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat]
  simp only [hb, decide_true, Bool.true_and, show (256 : Nat) = 2 ^ 8 by decide,
    Nat.testBit_mod_two_pow, ← Nat.pow_mul, Nat.testBit_div_two_pow]
  rw [Nat.add_comm b (8 * idx)]; exact (hbits b hb).symm

private theorem pack_seam_byte_eq (x y : BitVec 64) (idx n : Nat)
    (hlo : ∀ b < 4, n.testBit (8 * idx + b) = x.getLsbD (48 + b))
    (hhi : ∀ b : Nat, 4 ≤ b → b < 8 → n.testBit (8 * idx + b) = y.getLsbD (b - 4)) :
    (((x >>> 48 &&& 15#64) ||| (y <<< 4))).truncate 8 =
      BitVec.ofNat 8 ((n / 256 ^ idx) % 256) := by
  have h15 : ∀ b : Fin 8, (15#64).getLsbD b.val = decide (b.val < 4) := by decide
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  rw [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_shiftLeft, h15 ⟨b, hb⟩, BitVec.getLsbD_ofNat]
  simp only [hb, show b < 64 by omega, decide_true, Bool.true_and,
    show (256 : Nat) = 2 ^ 8 by decide, Nat.testBit_mod_two_pow, ← Nat.pow_mul,
    Nat.testBit_div_two_pow]
  rw [Nat.add_comm b (8 * idx)]
  by_cases hb4 : b < 4
  · simp [hb4]; exact (hlo b hb4).symm
  · simp [hb4]; exact (hhi b (Nat.le_of_not_lt hb4) hb).symm

private theorem pack_chunk6_eq {n base sh0 : Nat} {x : BitVec 64}
    (hb : ∀ k < 6, ∀ b < 8, n.testBit (8 * (base + k) + b) = x.getLsbD ((sh0 + 8 * k) + b)) :
    [(x >>> sh0).truncate 8, (x >>> (sh0 + 8)).truncate 8, (x >>> (sh0 + 16)).truncate 8,
     (x >>> (sh0 + 24)).truncate 8, (x >>> (sh0 + 32)).truncate 8, (x >>> (sh0 + 40)).truncate 8] =
      [BitVec.ofNat 8 ((n / 256 ^ base) % 256), BitVec.ofNat 8 ((n / 256 ^ (base + 1)) % 256),
       BitVec.ofNat 8 ((n / 256 ^ (base + 2)) % 256), BitVec.ofNat 8 ((n / 256 ^ (base + 3)) % 256),
       BitVec.ofNat 8 ((n / 256 ^ (base + 4)) % 256), BitVec.ofNat 8 ((n / 256 ^ (base + 5)) % 256)] := by
  simp only [List.cons.injEq, and_true]
  exact ⟨pack_limb_byte_eq x sh0 base n (hb 0 (by decide)),
         pack_limb_byte_eq x (sh0 + 8) (base + 1) n (hb 1 (by decide)),
         pack_limb_byte_eq x (sh0 + 16) (base + 2) n (hb 2 (by decide)),
         pack_limb_byte_eq x (sh0 + 24) (base + 3) n (hb 3 (by decide)),
         pack_limb_byte_eq x (sh0 + 32) (base + 4) n (hb 4 (by decide)),
         pack_limb_byte_eq x (sh0 + 40) (base + 5) n (hb 5 (by decide))⟩

/-- When `Scalar52Bounded s`, `scalar52PackedList s` equals `natToLeBytes 32 (scalar52Val s)`. -/
theorem scalar52PackedList_eq_natToLeBytes32 {s : Scalar52} (hs : Scalar52Bounded s) :
    scalar52PackedList s = natToLeBytes 32 (scalar52Val s) := by
  have hl := hs.toLimbs52
  have hc0 := pack_chunk6_eq (n := scalar52Val s) (base := 0) (sh0 := 0) (x := s.l0) fun k hk b hb => by
    rw [scalar52Val_testBit_of_limbs52 hl]; simp [show 8 * k + b < 52 by omega]
  have hc1 := pack_chunk6_eq (n := scalar52Val s) (base := 7) (sh0 := 4) (x := s.l1) fun k hk b hb => by
    rw [scalar52Val_testBit_of_limbs52 hl]
    simp only [show ¬(8 * (7 + k) + b < 52) by omega, show 8 * (7 + k) + b < 104 by omega, ↓reduceIte]
    rw [show 8 * (7 + k) + b - 52 = 4 + 8 * k + b by omega]
  have hc2 := pack_chunk6_eq (n := scalar52Val s) (base := 13) (sh0 := 0) (x := s.l2) fun k hk b hb => by
    rw [scalar52Val_testBit_of_limbs52 hl]
    simp only [show ¬(8 * (13 + k) + b < 52) by omega, show ¬(8 * (13 + k) + b < 104) by omega,
      show 8 * (13 + k) + b < 156 by omega, ↓reduceIte]
    rw [show 8 * (13 + k) + b - 104 = 0 + 8 * k + b by omega]
  have hc3 := pack_chunk6_eq (n := scalar52Val s) (base := 20) (sh0 := 4) (x := s.l3) fun k hk b hb => by
    rw [scalar52Val_testBit_of_limbs52 hl]
    simp only [show ¬(8 * (20 + k) + b < 52) by omega, show ¬(8 * (20 + k) + b < 104) by omega,
      show ¬(8 * (20 + k) + b < 156) by omega, show 8 * (20 + k) + b < 208 by omega, ↓reduceIte]
    rw [show 8 * (20 + k) + b - 156 = 4 + 8 * k + b by omega]
  have hc4 := pack_chunk6_eq (n := scalar52Val s) (base := 26) (sh0 := 0) (x := s.l4) fun k hk b hb => by
    rw [scalar52Val_testBit_of_limbs52 hl]
    simp only [show ¬(8 * (26 + k) + b < 52) by omega, show ¬(8 * (26 + k) + b < 104) by omega,
      show ¬(8 * (26 + k) + b < 156) by omega, show ¬(8 * (26 + k) + b < 208) by omega, ↓reduceIte]
    rw [show 8 * (26 + k) + b - 208 = 0 + 8 * k + b by omega]
  have hs01 : (((s.l0 >>> 48 &&& 15#64) ||| (s.l1 <<< 4))).truncate 8 =
      BitVec.ofNat 8 ((scalar52Val s / 256 ^ 6) % 256) := by
    refine pack_seam_byte_eq s.l0 s.l1 6 (scalar52Val s) (fun b hb => ?_) (fun b _ hb2 => ?_)
    · rw [scalar52Val_testBit_of_limbs52 hl]; simp [show 8 * 6 + b < 52 by omega]
    · rw [scalar52Val_testBit_of_limbs52 hl]
      simp only [show ¬(8 * 6 + b < 52) by omega, show 8 * 6 + b < 104 by omega, ↓reduceIte]
      rw [show 8 * 6 + b - 52 = b - 4 by omega]
  have hs23 : (((s.l2 >>> 48 &&& 15#64) ||| (s.l3 <<< 4))).truncate 8 =
      BitVec.ofNat 8 ((scalar52Val s / 256 ^ 19) % 256) := by
    refine pack_seam_byte_eq s.l2 s.l3 19 (scalar52Val s) (fun b hb => ?_) (fun b _ hb2 => ?_)
    · rw [scalar52Val_testBit_of_limbs52 hl]
      simp only [show ¬(8 * 19 + b < 52) by omega, show ¬(8 * 19 + b < 104) by omega,
        show 8 * 19 + b < 156 by omega, ↓reduceIte]
      rw [show 8 * 19 + b - 104 = 48 + b by omega]
    · rw [scalar52Val_testBit_of_limbs52 hl]
      simp only [show ¬(8 * 19 + b < 52) by omega, show ¬(8 * 19 + b < 104) by omega,
        show ¬(8 * 19 + b < 156) by omega, show 8 * 19 + b < 208 by omega, ↓reduceIte]
      rw [show 8 * 19 + b - 156 = b - 4 by omega]
  simp only [BitVec.ushiftRight_zero] at hc0 hc2 hc4
  have hlhs : scalar52PackedList s =
      [s.l0.truncate 8, (s.l0 >>> 8).truncate 8, (s.l0 >>> 16).truncate 8,
       (s.l0 >>> 24).truncate 8, (s.l0 >>> 32).truncate 8, (s.l0 >>> 40).truncate 8] ++
      ((((s.l0 >>> 48 &&& 15#64) ||| (s.l1 <<< 4))).truncate 8 ::
      [(s.l1 >>> 4).truncate 8, (s.l1 >>> 12).truncate 8, (s.l1 >>> 20).truncate 8,
       (s.l1 >>> 28).truncate 8, (s.l1 >>> 36).truncate 8, (s.l1 >>> 44).truncate 8]) ++
      [s.l2.truncate 8, (s.l2 >>> 8).truncate 8, (s.l2 >>> 16).truncate 8,
       (s.l2 >>> 24).truncate 8, (s.l2 >>> 32).truncate 8, (s.l2 >>> 40).truncate 8] ++
      ((((s.l2 >>> 48 &&& 15#64) ||| (s.l3 <<< 4))).truncate 8 ::
      [(s.l3 >>> 4).truncate 8, (s.l3 >>> 12).truncate 8, (s.l3 >>> 20).truncate 8,
       (s.l3 >>> 28).truncate 8, (s.l3 >>> 36).truncate 8, (s.l3 >>> 44).truncate 8]) ++
      [s.l4.truncate 8, (s.l4 >>> 8).truncate 8, (s.l4 >>> 16).truncate 8,
       (s.l4 >>> 24).truncate 8, (s.l4 >>> 32).truncate 8, (s.l4 >>> 40).truncate 8] := rfl
  rw [hlhs, hc0, hs01, hc1, hc2, hs23, hc3, hc4]; rfl

theorem scalar52PackedList_unmasked_eq_natToLeBytes32
    {s0 s1 s2 s3 s4 : BitVec 64} {out : Scalar52} (hcan : Scalar52Canonical out)
    (hs0 : s0.toNat % 2 ^ 52 = out.l0.toNat) (hs1 : s1.toNat % 2 ^ 52 = out.l1.toNat)
    (hs2 : s2.toNat % 2 ^ 52 = out.l2.toNat) (hs3 : s3.toNat % 2 ^ 52 = out.l3.toNat)
    (hs4 : s4 = out.l4) :
    scalar52PackedList ⟨s0, s1, s2, s3, s4⟩ = natToLeBytes 32 (scalar52Val out) := by
  have hmk : ∀ (s l : BitVec 64), s.toNat % 2 ^ 52 = l.toNat →
      s &&& 0x000f_ffff_ffff_ffff#64 = l := fun s l h =>
    BitVec.eq_of_toNat_eq (by rw [bv64_and_mask52_toNat, h])
  have hm0 := hmk s0 out.l0 hs0; have hm1 := hmk s1 out.l1 hs1
  have hm2 := hmk s2 out.l2 hs2; have hm3 := hmk s3 out.l3 hs3
  have ht : ∀ {s l : BitVec 64} (sh : Nat), s &&& 0x000f_ffff_ffff_ffff#64 = l → sh ≤ 44 →
      (s >>> sh).truncate 8 = (l >>> sh).truncate 8 := by intro s l sh heq _; subst heq; bv_bits
  have hs : ∀ {a0 l0 a1 l1 : BitVec 64}, a0 &&& 0x000f_ffff_ffff_ffff#64 = l0 →
      a1 &&& 0x000f_ffff_ffff_ffff#64 = l1 →
      (((a0 >>> 48 &&& 15#64) ||| (a1 <<< 4))).truncate 8 =
        (((l0 >>> 48 &&& 15#64) ||| (l1 <<< 4))).truncate 8 := by
    intro a0 l0 a1 l1 h0 h1; subst h0 h1; bv_bits
  rw [← scalar52PackedList_eq_natToLeBytes32 hcan.1]; dsimp only [scalar52PackedList]
  rw [hs4, show s0.truncate 8 = out.l0.truncate 8 from by simpa using ht 0 hm0 (by omega),
      ht 8 hm0 (by omega), ht 16 hm0 (by omega), ht 24 hm0 (by omega), ht 32 hm0 (by omega),
      ht 40 hm0 (by omega), hs hm0 hm1, ht 4 hm1 (by omega), ht 12 hm1 (by omega),
      ht 20 hm1 (by omega), ht 28 hm1 (by omega), ht 36 hm1 (by omega), ht 44 hm1 (by omega),
      show s2.truncate 8 = out.l2.truncate 8 from by simpa using ht 0 hm2 (by omega),
      ht 8 hm2 (by omega), ht 16 hm2 (by omega), ht 24 hm2 (by omega), ht 32 hm2 (by omega),
      ht 40 hm2 (by omega), hs hm2 hm3, ht 4 hm3 (by omega), ht 12 hm3 (by omega),
      ht 20 hm3 (by omega), ht 28 hm3 (by omega), ht 36 hm3 (by omega), ht 44 hm3 (by omega)]

/-! ## 3. Shared `u64×4` / `u64×8` Byte Unpacking & Modular Arithmetic -/

theorem append_toNat {m n : Nat} (hi : BitVec m) (lo : BitVec n) :
    (hi ++ lo).toNat = lo.toNat + hi.toNat * 2 ^ n := by
  apply Nat.eq_of_testBit_eq; intro i
  change (hi ++ lo).getLsbD i = (lo.toNat + hi.toNat * 2 ^ n).testBit i
  rw [BitVec.getLsbD_append]
  by_cases hin : i < n
  · simp only [hin, ↓reduceIte]
    have ht := Nat.testBit_mod_two_pow (lo.toNat + hi.toNat * 2 ^ n) n i
    simp only [hin, decide_true, Bool.true_and] at ht
    rw [← ht, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt lo.isLt]; rfl
  · simp only [hin, ↓reduceIte]
    have hik : i = n + (i - n) := by omega
    conv => rhs; rw [hik, Nat.add_comm n (i - n), ← Nat.testBit_div_two_pow,
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos n), Nat.div_eq_of_lt lo.isLt, Nat.zero_add]
    rfl

theorem leBytesToNat_append (xs ys : List (BitVec 8)) :
    leBytesToNat (xs ++ ys) = leBytesToNat xs + leBytesToNat ys * 256 ^ xs.length := by
  induction xs with
  | nil => simp [leBytesToNat]
  | cons x xs ih =>
    simp only [List.cons_append, leBytesToNat_cons, ih, List.length_cons, Nat.pow_succ',
      Nat.add_mul, ← Nat.mul_assoc, Nat.mul_right_comm (leBytesToNat ys) 256]; omega

theorem leBytes64_word64_of_len8 {xs : List (BitVec 8)} (h : xs.length = 8) :
    ∃ w : BitVec 64, xs = Arm64.leBytes64 w := by
  rcases xs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try simp at h
  refine ⟨b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0, ?_⟩
  dsimp only [Arm64.leBytes64]; simp only [List.cons.injEq, and_true]
  exact ⟨by bv_bits, by bv_bits, by bv_bits, by bv_bits, by bv_bits, by bv_bits, by bv_bits, by bv_bits⟩

theorem exists_u64x4_of_len32 {bs : List (BitVec 8)} (hlen : bs.length = 32) :
    ∃ w0 w1 w2 w3 : BitVec 64,
      bs = Arm64.leBytes64 w0 ++ (Arm64.leBytes64 w1 ++ (Arm64.leBytes64 w2 ++ Arm64.leBytes64 w3)) := by
  have hd : ∀ (m n k : Nat), m + n = k → bs.drop m = (bs.drop m).take n ++ bs.drop k :=
    fun m n k h => by subst h; rw [← List.drop_drop, List.take_append_drop]
  obtain ⟨w0, hw0⟩ := leBytes64_word64_of_len8 (xs := bs.take 8) (by simp [hlen])
  obtain ⟨w1, hw1⟩ := leBytes64_word64_of_len8 (xs := (bs.drop 8).take 8) (by simp [hlen])
  obtain ⟨w2, hw2⟩ := leBytes64_word64_of_len8 (xs := (bs.drop 16).take 8) (by simp [hlen])
  obtain ⟨w3, hw3⟩ := leBytes64_word64_of_len8 (xs := bs.drop 24) (by simp [hlen])
  refine ⟨w0, w1, w2, w3, ?_⟩
  rw [← hw0, ← hw1, ← hw2, ← hw3, ← hd 16 8 24 rfl, ← hd 8 8 16 rfl, List.take_append_drop]

theorem exists_u64x8_of_len64 {bs : List (BitVec 8)} (hlen : bs.length = 64) :
    ∃ w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64,
      bs = Arm64.leBytes64 w0 ++ (Arm64.leBytes64 w1 ++ (Arm64.leBytes64 w2 ++
        (Arm64.leBytes64 w3 ++ (Arm64.leBytes64 w4 ++ (Arm64.leBytes64 w5 ++
        (Arm64.leBytes64 w6 ++ Arm64.leBytes64 w7)))))) := by
  obtain ⟨w0, w1, w2, w3, hlo⟩ := exists_u64x4_of_len32 (bs := bs.take 32) (by simp [hlen])
  obtain ⟨w4, w5, w6, w7, hhi⟩ := exists_u64x4_of_len32 (bs := bs.drop 32) (by simp [hlen])
  refine ⟨w0, w1, w2, w3, w4, w5, w6, w7, ?_⟩
  rw [← List.take_append_drop 32 bs, hlo, hhi]; simp only [List.append_assoc]

theorem len_leBytes64 (v : BitVec 64) : (Arm64.leBytes64 v).length = 8 := rfl

theorem ptsTo_pair64_split (p : BitVec 64) (dq : Dfrac) (x y : BitVec 64) :
    ptsTo p dq (Arm64.leBytes64 x ++ Arm64.leBytes64 y) =
      (ptsToU64 p dq x ∗ ptsToU64 (p + 8#64) dq y) := by
  rw [AtomSep.ptsTo_append (by simp), len_leBytes64]; rfl

theorem ptsTo_leBytes64_x4 (ptr : BitVec 64) (dq : Dfrac) (w0 w1 w2 w3 : BitVec 64) :
    ptsTo ptr dq (Arm64.leBytes64 w0 ++ (Arm64.leBytes64 w1 ++ (Arm64.leBytes64 w2 ++ Arm64.leBytes64 w3))) =
      (ptsToU64 ptr dq w0 ∗ ptsToU64 (ptr + 8#64) dq w1 ∗
       ptsToU64 (ptr + 16#64) dq w2 ∗ ptsToU64 (ptr + 24#64) dq w3) := by
  dsimp only [ptsToU64]
  iterate 3 rw [AtomSep.ptsTo_append (by simp), len_leBytes64]
  simp only [BitVec.add_assoc]; rfl

theorem leBytesToNat_leBytes64 (w : BitVec 64) : leBytesToNat (Arm64.leBytes64 w) = w.toNat := by
  have he : ∀ s : Nat, (BitVec.extractLsb' s 8 w).toNat = (w.toNat / 2 ^ s) % 256 := fun s => by
    have h : BitVec.extractLsb' s 8 w = BitVec.truncate 8 (w >>> s) := by bv_bits
    rw [h, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
        Nat.shiftRight_eq_div_pow]
  dsimp only [Arm64.leBytes64]
  simp only [leBytesToNat_cons, show leBytesToNat [] = 0 from rfl, he]
  have hw := w.isLt
  have : (2 ^ 0 : Nat) = 1 ∧ (2 ^ 8 : Nat) = 256 ∧ (2 ^ 16 : Nat) = 65536 ∧
      (2 ^ 24 : Nat) = 16777216 ∧ (2 ^ 32 : Nat) = 4294967296 ∧ (2 ^ 40 : Nat) = 1099511627776 ∧
      (2 ^ 48 : Nat) = 281474976710656 ∧ (2 ^ 56 : Nat) = 72057594037927936 ∧
      (2 ^ 64 : Nat) = 18446744073709551616 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  omega

theorem extr_mask52_toNat (hi lo : BitVec 64) (sh : Nat) (hsh : 12 ≤ sh) (hle : sh ≤ 64) :
    ((((hi ++ lo : BitVec 128) >>> sh).truncate 64) &&& 0x000f_ffff_ffff_ffff#64).toNat =
      lo.toNat / 2 ^ sh + (hi.toNat % 2 ^ (sh - 12)) * 2 ^ (64 - sh) := by
  rw [bv64_and_mask52_toNat, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, append_toNat]
  have hp64 : 2 ^ 64 = 2 ^ sh * 2 ^ (64 - sh) := by
    rw [← Nat.pow_add, show sh + (64 - sh) = 64 by omega]
  have hp52 : 2 ^ 52 = 2 ^ (64 - sh) * 2 ^ (sh - 12) := by
    rw [← Nat.pow_add, show (64 - sh) + (sh - 12) = 52 by omega]
  have hdiv : (lo.toNat + hi.toNat * 2 ^ 64) / 2 ^ sh = lo.toNat / 2 ^ sh + hi.toNat * 2 ^ (64 - sh) := by
    rw [hp64, ← Nat.mul_assoc, Nat.mul_comm hi.toNat (2 ^ sh), Nat.mul_assoc,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos sh)]
  have hlt : lo.toNat / 2 ^ sh < 2 ^ (64 - sh) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos sh), Nat.mul_comm, ← hp64]; exact lo.isLt
  rw [hdiv, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega)), hp52]
  have hms : hi.toNat = hi.toNat % 2 ^ (sh - 12) + (hi.toNat / 2 ^ (sh - 12)) * 2 ^ (sh - 12) :=
    (Nat.mod_add_div' hi.toNat _).symm
  conv => lhs; rw [hms, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ (sh - 12)) (2 ^ (64 - sh)),
    ← Nat.add_assoc, Nat.add_mul_mod_self_right]
  exact Nat.mod_eq_of_lt (by
    have hmul := Nat.mul_le_mul_right (2 ^ (64 - sh))
      (Nat.succ_le_of_lt (Nat.mod_lt hi.toNat (Nat.two_pow_pos (sh - 12))))
    rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul,
        Nat.mul_comm (2 ^ (sh - 12)) (2 ^ (64 - sh))] at hmul
    omega)

@[expose] def wideLoW64 (w0 w1 w2 w3 w4 : BitVec 64) : Scalar52 where
  l0 := w0 &&& 0x000f_ffff_ffff_ffff#64
  l1 := (((w1 ++ w0 : BitVec 128) >>> 52).truncate 64) &&& 0x000f_ffff_ffff_ffff#64
  l2 := (((w2 ++ w1 : BitVec 128) >>> 40).truncate 64) &&& 0x000f_ffff_ffff_ffff#64
  l3 := (((w3 ++ w2 : BitVec 128) >>> 28).truncate 64) &&& 0x000f_ffff_ffff_ffff#64
  l4 := (((w4 ++ w3 : BitVec 128) >>> 16).truncate 64) &&& 0x000f_ffff_ffff_ffff#64

@[expose] def wideHiW64 (w4 w5 w6 w7 : BitVec 64) : Scalar52 where
  l0 := (w4 >>> 4) &&& 0x000f_ffff_ffff_ffff#64
  l1 := (((w5 ++ w4 : BitVec 128) >>> 56).truncate 64) &&& 0x000f_ffff_ffff_ffff#64
  l2 := (((w6 ++ w5 : BitVec 128) >>> 44).truncate 64) &&& 0x000f_ffff_ffff_ffff#64
  l3 := (((w7 ++ w6 : BitVec 128) >>> 32).truncate 64) &&& 0x000f_ffff_ffff_ffff#64
  l4 := w7 >>> 20

theorem wideLoW64_limbs52 (w0 w1 w2 w3 w4 : BitVec 64) :
    Scalar52Limbs52 (wideLoW64 w0 w1 w2 w3 w4) :=
  ⟨mask52_lt _, mask52_lt _, mask52_lt _, mask52_lt _, mask52_lt _⟩

theorem wideLoW64_zero_l4 (w0 w1 w2 w3 : BitVec 64) :
    (wideLoW64 w0 w1 w2 w3 0#64).l4 = w3 >>> 16 := by dsimp only [wideLoW64]; bv_bits

theorem wideLoW64_zero_bounded (w0 w1 w2 w3 : BitVec 64) :
    Scalar52Bounded (wideLoW64 w0 w1 w2 w3 0#64) := by
  refine ⟨mask52_lt _, mask52_lt _, mask52_lt _, mask52_lt _, ?_⟩
  rw [wideLoW64_zero_l4, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hw3 := w3.isLt
  have : (2 ^ 16 : Nat) = 65536 ∧ (2 ^ 48 : Nat) = 281474976710656 ∧
      (2 ^ 64 : Nat) = 18446744073709551616 := ⟨rfl, rfl, rfl⟩
  omega

theorem wideHiW64_bounded (w4 w5 w6 w7 : BitVec 64) :
    Scalar52Bounded (wideHiW64 w4 w5 w6 w7) := by
  refine ⟨mask52_lt _, mask52_lt _, mask52_lt _, mask52_lt _, ?_⟩
  dsimp only [wideHiW64]; rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hw7 := w7.isLt
  have : (2 ^ 20 : Nat) = 1048576 ∧ (2 ^ 48 : Nat) = 281474976710656 ∧
      (2 ^ 64 : Nat) = 18446744073709551616 := ⟨rfl, rfl, rfl⟩
  omega

theorem scalar52Val_wideLoW64 (w0 w1 w2 w3 w4 : BitVec 64) :
    scalar52Val (wideLoW64 w0 w1 w2 w3 w4) =
      w0.toNat + w1.toNat * 2 ^ 64 + w2.toNat * 2 ^ 128 + w3.toNat * 2 ^ 192 +
        (w4.toNat % 16) * 2 ^ 256 := by
  have hsplit : ∀ n a b : Nat, (n % 2 ^ a) * 2 ^ b + (n / 2 ^ a) * 2 ^ (a + b) = n * 2 ^ b :=
    fun n a b => by rw [Nat.pow_add, ← Nat.mul_assoc, ← Nat.add_mul, Nat.mod_add_div']
  unfold scalar52Val wideLoW64; dsimp only
  rw [bv64_and_mask52_toNat, extr_mask52_toNat w1 w0 52 (by omega) (by omega),
      extr_mask52_toNat w2 w1 40 (by omega) (by omega), extr_mask52_toNat w3 w2 28 (by omega) (by omega),
      extr_mask52_toNat w4 w3 16 (by omega) (by omega)]
  have d0 := Nat.mod_add_div' w0.toNat (2 ^ 52)
  have d1 := hsplit w1.toNat 40 64; have d2 := hsplit w2.toNat 28 128; have d3 := hsplit w3.toNat 16 192
  simp only [Nat.add_mul, Nat.mul_assoc, show (2 ^ 4 : Nat) = 16 from rfl, ← Nat.pow_add,
    Nat.reduceAdd] at d1 d2 d3 ⊢
  simp only [Nat.add_assoc]
  rw [← Nat.add_assoc (w0.toNat % 2 ^ 52), d0]
  refine congrArg (w0.toNat + ·) ?_
  rw [← Nat.add_assoc (w1.toNat % 2 ^ 40 * 2 ^ 64), d1]
  refine congrArg (w1.toNat * 2 ^ 64 + ·) ?_
  rw [← Nat.add_assoc (w2.toNat % 2 ^ 28 * 2 ^ 128), d2]
  refine congrArg (w2.toNat * 2 ^ 128 + ·) ?_
  rw [← Nat.add_assoc (w3.toNat % 2 ^ 16 * 2 ^ 192), d3]

theorem leBytesToNat_leBytes64_x4_eq (w0 w1 w2 w3 : BitVec 64) :
    leBytesToNat (Arm64.leBytes64 w0 ++ (Arm64.leBytes64 w1 ++
        (Arm64.leBytes64 w2 ++ Arm64.leBytes64 w3))) =
      scalar52Val (wideLoW64 w0 w1 w2 w3 0#64) := by
  have hz : (0#64).toNat = 0 := rfl
  have h256 : (256 ^ 8 : Nat) = 2 ^ 64 := by rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]
  rw [scalar52Val_wideLoW64, hz, Nat.zero_mod, Nat.zero_mul, Nat.add_zero,
      leBytesToNat_append, leBytesToNat_append, leBytesToNat_append,
      leBytesToNat_leBytes64, leBytesToNat_leBytes64, leBytesToNat_leBytes64, leBytesToNat_leBytes64,
      len_leBytes64, len_leBytes64, len_leBytes64, h256]
  simp only [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add, Nat.reduceAdd, Nat.add_assoc]

theorem leBytesToNat_leBytes64_x8_eq (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64) :
    leBytesToNat (Arm64.leBytes64 w0 ++ (Arm64.leBytes64 w1 ++ (Arm64.leBytes64 w2 ++
      (Arm64.leBytes64 w3 ++ (Arm64.leBytes64 w4 ++ (Arm64.leBytes64 w5 ++
      (Arm64.leBytes64 w6 ++ Arm64.leBytes64 w7))))))) =
    scalar52Val (wideLoW64 w0 w1 w2 w3 w4) + scalar52Val (wideHiW64 w4 w5 w6 w7) * pow2_260 := by
  have hsplit : ∀ n a b : Nat, (n % 2 ^ a) * 2 ^ b + (n / 2 ^ a) * 2 ^ (a + b) = n * 2 ^ b :=
    fun n a b => by rw [Nat.pow_add, ← Nat.mul_assoc, ← Nat.add_mul, Nat.mod_add_div']
  have hhi : scalar52Val (wideHiW64 w4 w5 w6 w7) =
      w4.toNat / 16 + w5.toNat * 2 ^ 60 + w6.toNat * 2 ^ 124 + w7.toNat * 2 ^ 188 := by
    unfold scalar52Val wideHiW64; dsimp only
    rw [bv64_and_mask52_toNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
        extr_mask52_toNat w5 w4 56 (by omega) (by omega), extr_mask52_toNat w6 w5 44 (by omega) (by omega),
        extr_mask52_toNat w7 w6 32 (by omega) (by omega), BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have d4 : (w4.toNat / 16) % 2 ^ 52 + (w4.toNat / 2 ^ 56) * 2 ^ 52 = w4.toNat / 16 := by
      rw [show w4.toNat / 2 ^ 56 = (w4.toNat / 16) / 2 ^ 52 by
        rw [Nat.div_div_eq_div_mul, show (16 : Nat) = 2 ^ 4 from rfl, ← Nat.pow_add]]
      exact Nat.mod_add_div' _ _
    have d5 := hsplit w5.toNat 44 60; have d6 := hsplit w6.toNat 32 124; have d7 := hsplit w7.toNat 20 188
    simp only [Nat.add_mul, Nat.mul_assoc, show (2 ^ 4 : Nat) = 16 from rfl, ← Nat.pow_add,
      Nat.reduceAdd] at d5 d6 d7 ⊢
    simp only [Nat.add_assoc]
    rw [← Nat.add_assoc ((w4.toNat / 16) % 2 ^ 52), d4]
    refine congrArg (w4.toNat / 16 + ·) ?_
    rw [← Nat.add_assoc (w5.toNat % 2 ^ 44 * 2 ^ 60), d5]
    refine congrArg (w5.toNat * 2 ^ 60 + ·) ?_
    rw [← Nat.add_assoc (w6.toNat % 2 ^ 32 * 2 ^ 124), d6]
    exact congrArg (w6.toNat * 2 ^ 124 + ·) d7
  have h256 : (256 ^ 8 : Nat) = 2 ^ 64 := by rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]
  have hw4 : (w4.toNat % 16) * 2 ^ 256 + (w4.toNat / 16) * pow2_260 = w4.toNat * 2 ^ 256 := by
    rw [show pow2_260 = 16 * 2 ^ 256 by unfold pow2_260; rw [show (16 : Nat) = 2 ^ 4 from rfl, ← Nat.pow_add],
        ← Nat.mul_assoc, ← Nat.add_mul, Nat.mod_add_div']
  rw [scalar52Val_wideLoW64, hhi,
      leBytesToNat_append, leBytesToNat_append, leBytesToNat_append, leBytesToNat_append,
      leBytesToNat_append, leBytesToNat_append, leBytesToNat_append,
      leBytesToNat_leBytes64, leBytesToNat_leBytes64, leBytesToNat_leBytes64, leBytesToNat_leBytes64,
      leBytesToNat_leBytes64, leBytesToNat_leBytes64, leBytesToNat_leBytes64, leBytesToNat_leBytes64,
      len_leBytes64, len_leBytes64, len_leBytes64, len_leBytes64,
      len_leBytes64, len_leBytes64, len_leBytes64, h256]
  simp only [Nat.add_mul, Nat.mul_assoc, pow2_260, ← Nat.pow_add, Nat.reduceAdd, Nat.add_assoc] at hw4 ⊢
  refine congrArg (w0.toNat + ·) (congrArg (w1.toNat * 2 ^ 64 + ·)
    (congrArg (w2.toNat * 2 ^ 128 + ·) (congrArg (w3.toNat * 2 ^ 192 + ·) ?_)))
  rw [← Nat.add_assoc (w4.toNat % 16 * 2 ^ 256), hw4]

/-- Hardware 32-byte `u64×4` unpacking into `wideLoW64 w0 w1 w2 w3 0#64` (used by `ScalarAdd` & `ScalarMul`). -/
theorem hwUnpack32_l0 (w0 w1 w2 w3 : BitVec 64) :
    ((BitVec.zeroExtend 64 (Arm64.word32OfBytesLE (AtomSep.Pure.readSlice (Arm64.leBytes64 w0) 0 4) 0) |||
      BitVec.zeroExtend 64 ((AtomSep.Pure.readSlice (Arm64.leBytes64 w0) 4 1).getD 0 0#8) <<< 32 |||
      BitVec.zeroExtend 64 ((AtomSep.Pure.readSlice (Arm64.leBytes64 w0) 5 1).getD 0 0#8) <<< 40 |||
      BitVec.zeroExtend 64 ((AtomSep.Pure.readSlice (Arm64.leBytes64 w0) 6 1).getD 0 0#8) <<< 48) &&&
      4503599627370495#64) = (wideLoW64 w0 w1 w2 w3 0#64).l0 := by
  dsimp only [wideLoW64, AtomSep.Pure.readSlice, Arm64.leBytes64, Arm64.word32OfBytesLE,
    List.drop, List.take, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some]
  bv_bits

theorem hwUnpack32_l1 (w0 w1 w2 w3 : BitVec 64) :
    BitVec.truncate 64
      (((BitVec.zeroExtend 64 (Arm64.word32OfBytesLE (AtomSep.Pure.readSlice (Arm64.leBytes64 w1) 0 4) 0) |||
         BitVec.zeroExtend 64 ((AtomSep.Pure.readSlice (Arm64.leBytes64 w1) 4 1).getD 0 0#8) <<< 32) ++
        (BitVec.zeroExtend 64 (Arm64.word32OfBytesLE (AtomSep.Pure.readSlice (Arm64.leBytes64 w0) 0 4) 0) |||
         BitVec.zeroExtend 64 ((AtomSep.Pure.readSlice (Arm64.leBytes64 w0) 4 1).getD 0 0#8) <<< 32 |||
         BitVec.zeroExtend 64 ((AtomSep.Pure.readSlice (Arm64.leBytes64 w0) 5 1).getD 0 0#8) <<< 40 |||
         BitVec.zeroExtend 64 ((AtomSep.Pure.readSlice (Arm64.leBytes64 w0) 6 1).getD 0 0#8) <<< 48 |||
         BitVec.zeroExtend 64 ((AtomSep.Pure.readSlice (Arm64.leBytes64 w0) 7 1).getD 0 0#8) <<< 56)) >>> 52) =
      (wideLoW64 w0 w1 w2 w3 0#64).l1 := by
  dsimp only [wideLoW64, AtomSep.Pure.readSlice, Arm64.leBytes64, Arm64.word32OfBytesLE,
    List.drop, List.take, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some]
  bv_bits

theorem hwUnpack32_l2 (w0 w1 w2 w3 : BitVec 64) :
    (BitVec.truncate 64
      ((BitVec.zeroExtend 64 (Arm64.word32OfBytesLE (Arm64.leBytes64 w2) 0) ++
        (BitVec.zeroExtend 64 ((AtomSep.Pure.readSlice (Arm64.leBytes64 w1) 5 1).getD 0 0#8) <<< 40 |||
         BitVec.zeroExtend 64 ((AtomSep.Pure.readSlice (Arm64.leBytes64 w1) 6 1).getD 0 0#8) <<< 48 |||
         BitVec.zeroExtend 64 ((AtomSep.Pure.readSlice (Arm64.leBytes64 w1) 7 1).getD 0 0#8) <<< 56)) >>> 40) &&&
      4503599627370495#64) = (wideLoW64 w0 w1 w2 w3 0#64).l2 := by
  dsimp only [wideLoW64, AtomSep.Pure.readSlice, Arm64.leBytes64, Arm64.word32OfBytesLE,
    List.drop, List.take, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some]
  bv_bits

theorem hwUnpack32_l3 (w0 w1 w2 w3 : BitVec 64) :
    BitVec.truncate 64
      ((BitVec.zeroExtend 64 (Arm64.word16OfBytesLE (AtomSep.Pure.readSlice (Arm64.leBytes64 w3) 0 2) 0) ++
        (BitVec.zeroExtend 64 (Arm64.word32OfBytesLE (Arm64.leBytes64 w2) 0) |||
         BitVec.zeroExtend 64 (Arm64.word32OfBytesLE (Arm64.leBytes64 w2) 4) <<< 32)) >>> 28) =
      (wideLoW64 w0 w1 w2 w3 0#64).l3 := by
  dsimp only [wideLoW64, AtomSep.Pure.readSlice, Arm64.leBytes64, Arm64.word32OfBytesLE,
    Arm64.word16OfBytesLE, List.drop, List.take, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some]
  bv_bits

theorem hwUnpack32_l4 (w0 w1 w2 w3 : BitVec 64) :
    (BitVec.zeroExtend 64 (Arm64.word32OfBytesLE (AtomSep.Pure.readSlice (Arm64.leBytes64 w3) 2 4) 0) |||
     BitVec.zeroExtend 64 ((AtomSep.Pure.readSlice (Arm64.leBytes64 w3) 6 1).getD 0 0#8) <<< 32 |||
     BitVec.zeroExtend 64 ((AtomSep.Pure.readSlice (Arm64.leBytes64 w3) 7 1).getD 0 0#8) <<< 40) =
      (wideLoW64 w0 w1 w2 w3 0#64).l4 := by
  dsimp only [wideLoW64, AtomSep.Pure.readSlice, Arm64.leBytes64, Arm64.word32OfBytesLE,
    List.drop, List.take, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some]
  bv_bits

/-- Low-64-bit identity `(raw <<< 52) - a = a * (2^52 - 1)` when `raw` agrees with `a` on bits `0..11`. -/
theorem lsl52_sub_eq_mul_mask52 (raw a : BitVec 64) (h12 : raw.truncate 12 = a.truncate 12) :
    (raw <<< 52) - a = a * 0x000f_ffff_ffff_ffff#64 := by
  have hlsl : raw <<< 52 = a <<< 52 := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft]
    by_cases hk52 : k < 52
    · simp [hk52]
    · have heq := congrArg (fun v => v.getLsbD (k - 52)) h12
      simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, show k - 52 < 12 by omega,
        decide_true, Bool.true_and] at heq
      simp [hk, hk52, heq]
  have hm : (0x000f_ffff_ffff_ffff#64 : BitVec 64) = 0x0010_0000_0000_0000#64 - 1#64 := rfl
  have hsh : a <<< 52 = a * 0x0010_0000_0000_0000#64 := by
    apply BitVec.eq_of_toNat_eq
    have hp : (2 ^ 52 : Nat) = 0x0010_0000_0000_0000 := by decide
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hp, BitVec.toNat_mul]; rfl
  rw [hlsl, hm, BitVec.mul_sub, BitVec.mul_one, hsh]

/-- Low-64-bit identity `(raw <<< 44) - a = a * (2^44 - 1)` when `raw` agrees with `a` on bits `0..19`. -/
theorem lsl44_sub_eq_mul_mask44 (raw a : BitVec 64) (h20 : raw.truncate 20 = a.truncate 20) :
    (raw <<< 44) - a = a * 0x0000_0fff_ffff_ffff#64 := by
  have hlsl : raw <<< 44 = a <<< 44 := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft]
    by_cases hk44 : k < 44
    · simp [hk44]
    · have heq := congrArg (fun v => v.getLsbD (k - 44)) h20
      simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, show k - 44 < 20 by omega,
        decide_true, Bool.true_and] at heq
      simp [hk, hk44, heq]
  have hm : (0x0000_0fff_ffff_ffff#64 : BitVec 64) = 0x0000_1000_0000_0000#64 - 1#64 := rfl
  have hsh : a <<< 44 = a * 0x0000_1000_0000_0000#64 := by
    apply BitVec.eq_of_toNat_eq
    have hp : (2 ^ 44 : Nat) = 0x0000_1000_0000_0000 := by decide
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hp, BitVec.toNat_mul]; rfl
  rw [hlsl, hm, BitVec.mul_sub, BitVec.mul_one, hsh]

/-- Pure carry-propagation specification for limbwise addition of two canonical `Scalar52` values. -/
theorem scalar52_add_carry_spec {a b : Scalar52}
    (ha : Scalar52Bounded a) (hb : Scalar52Bounded b)
    (haL : scalar52Val a < edOrderL) (hbL : scalar52Val b < edOrderL)
    {t0 t1 t2 t3 t4 : BitVec 64}
    (ht0 : t0.toNat = a.l0.toNat + b.l0.toNat)
    (ht1 : t1.toNat = a.l1.toNat + b.l1.toNat + (t0 >>> 52).toNat)
    (ht2 : t2.toNat = a.l2.toNat + b.l2.toNat + (t1 >>> 52).toNat)
    (ht3 : t3.toNat = a.l3.toNat + b.l3.toNat + (t2 >>> 52).toNat)
    (ht4 : t4.toNat = a.l4.toNat + b.l4.toNat + (t3 >>> 52).toNat) :
    let u : Scalar52 := ⟨t0 &&& mask52, t1 &&& mask52, t2 &&& mask52, t3 &&& mask52, t4 &&& mask52⟩
    u.l0.toNat < 2 ^ 52 ∧ u.l1.toNat < 2 ^ 52 ∧ u.l2.toNat < 2 ^ 52 ∧ u.l3.toNat < 2 ^ 52 ∧
      u.l4.toNat < 2 ^ 46 ∧ scalar52Val u = scalar52Val a + scalar52Val b ∧
      scalar52Val u < 2 * edOrderL := by
  rcases ha with ⟨ha0, ha1, ha2, ha3, ha4⟩; rcases hb with ⟨hb0, hb1, hb2, hb3, hb4⟩
  have h52 : (2 ^ 52 : Nat) = 4503599627370496 := by decide
  have h46 : (2 ^ 46 : Nat) = 70368744177664 := by decide
  have h2L : 2 * edOrderL < 2 ^ 46 * 2 ^ 208 := by unfold edOrderL; decide
  intro u
  have hu0 : u.l0.toNat = t0.toNat % 2 ^ 52 := bv64_and_mask52_toNat t0
  have hu1 : u.l1.toNat = t1.toNat % 2 ^ 52 := bv64_and_mask52_toNat t1
  have hu2 : u.l2.toNat = t2.toNat % 2 ^ 52 := bv64_and_mask52_toNat t2
  have hu3 : u.l3.toNat = t3.toNat % 2 ^ 52 := bv64_and_mask52_toNat t3
  have hu4 : u.l4.toNat = t4.toNat % 2 ^ 52 := bv64_and_mask52_toNat t4
  rw [bv64_ushr52_toNat] at ht1 ht2 ht3 ht4
  have hp104 : (2 ^ 52 * 2 ^ 52 : Nat) = 2 ^ 104 := by decide
  have hp156 : (2 ^ 52 * 2 ^ 104 : Nat) = 2 ^ 156 := by decide
  have hp208 : (2 ^ 52 * 2 ^ 156 : Nat) = 2 ^ 208 := by decide
  have ht4_lt52 : t4.toNat < 2 ^ 52 := by
    have hsum : scalar52Val a + scalar52Val b < 2 * edOrderL := by omega
    unfold scalar52Val at hsum; omega
  have hu4_eq : u.l4.toNat = t4.toNat := by rw [hu4, Nat.mod_eq_of_lt ht4_lt52]
  have hval : scalar52Val u = scalar52Val a + scalar52Val b := by
    unfold scalar52Val; rw [hu0, hu1, hu2, hu3, hu4_eq]; omega
  have hu_lt2L : scalar52Val u < 2 * edOrderL := by rw [hval]; omega
  have hu4_lt46 : u.l4.toNat < 2 ^ 46 := by
    have hle : u.l4.toNat * 2 ^ 208 ≤ scalar52Val u := by unfold scalar52Val; omega
    exact (Nat.mul_lt_mul_right (by decide)).mp (Nat.lt_of_le_of_lt hle (Nat.lt_trans hu_lt2L h2L))
  exact ⟨by rw [hu0]; exact Nat.mod_lt _ (by decide), by rw [hu1]; exact Nat.mod_lt _ (by decide),
         by rw [hu2]; exact Nat.mod_lt _ (by decide), by rw [hu3]; exact Nat.mod_lt _ (by decide),
         hu4_lt46, hval, hu_lt2L⟩

/-- Direct `BitVec 64` wrapper around `scalar52_add_carry_spec` discharging all 5 no-overflow
    `toNat` obligations (plus `t4 &&& mask52 = t4`). -/
theorem scalar52_add_limbs_spec {a b : Scalar52}
    (ha : Scalar52Bounded a) (hb : Scalar52Bounded b)
    (haL : scalar52Val a < edOrderL) (hbL : scalar52Val b < edOrderL)
    {t0 t1 t2 t3 t4 : BitVec 64}
    (ht0 : t0 = a.l0 + b.l0)
    (ht1 : t1 = a.l1 + b.l1 + (t0 >>> 52))
    (ht2 : t2 = a.l2 + b.l2 + (t1 >>> 52))
    (ht3 : t3 = a.l3 + b.l3 + (t2 >>> 52))
    (ht4 : t4 = a.l4 + b.l4 + (t3 >>> 52)) :
    let u : Scalar52 := ⟨t0 &&& mask52, t1 &&& mask52, t2 &&& mask52, t3 &&& mask52, t4 &&& mask52⟩
    u.l0.toNat < 2 ^ 52 ∧ u.l1.toNat < 2 ^ 52 ∧ u.l2.toNat < 2 ^ 52 ∧ u.l3.toNat < 2 ^ 52 ∧
      u.l4.toNat < 2 ^ 46 ∧ scalar52Val u = scalar52Val a + scalar52Val b ∧
      scalar52Val u < 2 * edOrderL ∧ t4 &&& mask52 = t4 := by
  have h52 : (2 ^ 52 : Nat) = 4503599627370496 ∧ (2 ^ 48 : Nat) = 281474976710656 ∧
      (2 ^ 64 : Nat) = 18446744073709551616 := ⟨rfl, rfl, rfl⟩
  have hadd : ∀ x y : BitVec 64, x.toNat + y.toNat < 2 ^ 64 → (x + y).toNat = x.toNat + y.toNat :=
    fun x y h => by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
  have hadd3 : ∀ x y c : BitVec 64, x.toNat < 2 ^ 52 → y.toNat < 2 ^ 52 →
      (x + y + (c >>> 52)).toNat = x.toNat + y.toNat + (c >>> 52).toNat := fun x y c hx hy => by
    have hc : (c >>> 52).toNat < 2 ^ 12 := by
      rw [bv64_ushr52_toNat]; have := c.isLt; omega
    have hxy := hadd x y (by omega)
    rw [hadd (x + y) (c >>> 52) (by omega), hxy]
  rcases ha with ⟨ha0, ha1, ha2, ha3, ha4⟩; rcases hb with ⟨hb0, hb1, hb2, hb3, hb4⟩
  have ht0n : t0.toNat = a.l0.toNat + b.l0.toNat := by rw [ht0]; exact hadd _ _ (by omega)
  have ht1n : t1.toNat = a.l1.toNat + b.l1.toNat + (t0 >>> 52).toNat := by rw [ht1]; exact hadd3 _ _ _ ha1 hb1
  have ht2n : t2.toNat = a.l2.toNat + b.l2.toNat + (t1 >>> 52).toNat := by rw [ht2]; exact hadd3 _ _ _ ha2 hb2
  have ht3n : t3.toNat = a.l3.toNat + b.l3.toNat + (t2 >>> 52).toNat := by rw [ht3]; exact hadd3 _ _ _ ha3 hb3
  have ht4n : t4.toNat = a.l4.toNat + b.l4.toNat + (t3 >>> 52).toNat := by
    rw [ht4]; exact hadd3 _ _ _ (by omega) (by omega)
  have ht4m : t4 &&& mask52 = t4 := by
    have hc : (t3 >>> 52).toNat < 2 ^ 12 := by rw [bv64_ushr52_toNat]; have := t3.isLt; omega
    exact BitVec.eq_of_toNat_eq (by dsimp only [mask52]; rw [bv64_and_mask52_toNat, Nat.mod_eq_of_lt (by omega)])
  obtain ⟨u0, u1, u2, u3, u4, uv, uL⟩ :=
    scalar52_add_carry_spec ⟨ha0, ha1, ha2, ha3, ha4⟩ ⟨hb0, hb1, hb2, hb3, hb4⟩ haL hbL
      ht0n ht1n ht2n ht3n ht4n
  exact ⟨u0, u1, u2, u3, u4, uv, uL, ht4m⟩

/-! ## 4. Shared SymExec Chunk-Framing & `UpperCS` Helpers (`ScalarAdd` & `ScalarMul`) -/

structure UpperCS25 (a b : MachineRegs) : Prop where
  x25_eq : b.x25 = a.x25 := by rfl
  x26_eq : b.x26 = a.x26 := by rfl
  x27_eq : b.x27 = a.x27 := by rfl
  x28_eq : b.x28 = a.x28 := by rfl
  d8_eq : b.simd.v8.truncate 64 = a.simd.v8.truncate 64 := by rfl
  d9_eq : b.simd.v9.truncate 64 = a.simd.v9.truncate 64 := by rfl
  d10_eq : b.simd.v10.truncate 64 = a.simd.v10.truncate 64 := by rfl
  d11_eq : b.simd.v11.truncate 64 = a.simd.v11.truncate 64 := by rfl
  d12_eq : b.simd.v12.truncate 64 = a.simd.v12.truncate 64 := by rfl
  d13_eq : b.simd.v13.truncate 64 = a.simd.v13.truncate 64 := by rfl
  d14_eq : b.simd.v14.truncate 64 = a.simd.v14.truncate 64 := by rfl
  d15_eq : b.simd.v15.truncate 64 = a.simd.v15.truncate 64 := by rfl

theorem UpperCS25.trans {a b c : MachineRegs} (h1 : UpperCS25 a b) (h2 : UpperCS25 b c) :
    UpperCS25 a c :=
  { x25_eq := h2.x25_eq.trans h1.x25_eq, x26_eq := h2.x26_eq.trans h1.x26_eq,
    x27_eq := h2.x27_eq.trans h1.x27_eq, x28_eq := h2.x28_eq.trans h1.x28_eq,
    d8_eq := h2.d8_eq.trans h1.d8_eq, d9_eq := h2.d9_eq.trans h1.d9_eq,
    d10_eq := h2.d10_eq.trans h1.d10_eq, d11_eq := h2.d11_eq.trans h1.d11_eq,
    d12_eq := h2.d12_eq.trans h1.d12_eq, d13_eq := h2.d13_eq.trans h1.d13_eq,
    d14_eq := h2.d14_eq.trans h1.d14_eq, d15_eq := h2.d15_eq.trans h1.d15_eq }

theorem UpperCS25.of_calleeSaved {a b : MachineRegs} (h : CalleeSavedPreserved a b) :
    UpperCS25 a b :=
  { x25_eq := h.x25_eq, x26_eq := h.x26_eq, x27_eq := h.x27_eq, x28_eq := h.x28_eq,
    d8_eq := h.d8_eq, d9_eq := h.d9_eq, d10_eq := h.d10_eq, d11_eq := h.d11_eq,
    d12_eq := h.d12_eq, d13_eq := h.d13_eq, d14_eq := h.d14_eq, d15_eq := h.d15_eq }

theorem UpperCS25.to_calleeSaved {a b : MachineRegs} (h : UpperCS25 a b)
    (h19 : b.x19 = a.x19) (h20 : b.x20 = a.x20) (h21 : b.x21 = a.x21) (h22 : b.x22 = a.x22)
    (h23 : b.x23 = a.x23) (h24 : b.x24 = a.x24) (h29 : b.x29 = a.x29) (hsp : b.sp = a.sp) :
    CalleeSavedPreserved a b :=
  { x19_eq := h19, x20_eq := h20, x21_eq := h21, x22_eq := h22, x23_eq := h23, x24_eq := h24,
    x25_eq := h.x25_eq, x26_eq := h.x26_eq, x27_eq := h.x27_eq, x28_eq := h.x28_eq,
    x29_eq := h29, sp_eq := hsp, d8_eq := h.d8_eq, d9_eq := h.d9_eq, d10_eq := h.d10_eq,
    d11_eq := h.d11_eq, d12_eq := h.d12_eq, d13_eq := h.d13_eq, d14_eq := h.d14_eq,
    d15_eq := h.d15_eq }

structure UpperCS20 (a b : MachineRegs) : Prop extends UpperCS25 a b where
  x20_eq : b.x20 = a.x20 := by rfl
  x21_eq : b.x21 = a.x21 := by rfl
  x22_eq : b.x22 = a.x22 := by rfl
  x23_eq : b.x23 = a.x23 := by rfl
  x24_eq : b.x24 = a.x24 := by rfl

theorem UpperCS20.trans {a b c : MachineRegs} (h1 : UpperCS20 a b) (h2 : UpperCS20 b c) :
    UpperCS20 a c :=
  { toUpperCS25 := h1.toUpperCS25.trans h2.toUpperCS25,
    x20_eq := h2.x20_eq.trans h1.x20_eq, x21_eq := h2.x21_eq.trans h1.x21_eq,
    x22_eq := h2.x22_eq.trans h1.x22_eq, x23_eq := h2.x23_eq.trans h1.x23_eq,
    x24_eq := h2.x24_eq.trans h1.x24_eq }

theorem UpperCS20.of_calleeSaved {a b : MachineRegs} (h : CalleeSavedPreserved a b) :
    UpperCS20 a b :=
  { toUpperCS25 := UpperCS25.of_calleeSaved h,
    x20_eq := h.x20_eq, x21_eq := h.x21_eq, x22_eq := h.x22_eq,
    x23_eq := h.x23_eq, x24_eq := h.x24_eq }

theorem UpperCS20.to_calleeSaved {a b : MachineRegs} (h : UpperCS20 a b)
    (h19 : b.x19 = a.x19) (h29 : b.x29 = a.x29) (hsp : b.sp = a.sp) :
    CalleeSavedPreserved a b :=
  h.toUpperCS25.to_calleeSaved h19 h.x20_eq h.x21_eq h.x22_eq h.x23_eq h.x24_eq h29 hsp

theorem apply_chunk {onExit : ProcessOutcome → Prop} {pc midPc : BitVec 64}
    {P Q F Cur : SepProp} {post : BitVec 64 → SepProp} (hchunk : ReachesAt onExit pc midPc P Q)
    (hsplit : Cur ⊢ P ∗ F) (hcont : Reaches onExit midPc (Q ∗ F) post) : Reaches onExit pc Cur post :=
  ReachesAt.to_reaches (ReachesAt.conseq hsplit Entails.rfl (ReachesAt.frame F hchunk)) hcont

theorem close_chunk_rb {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Pre : SepProp} {R : MachineRegs → SepProp} (rb : MachineRegs) (hR : Pre ⊢ R rb) :
    ReachesAt onExit pc pc Pre (sepExists R) :=
  Reaches.mono_post
    (fun _ => AtomSep.sepConj_mono_right _ (Entails.trans hR (AtomSep.sepExists_intro R rb)))
    (Reaches.refl onExit pc Pre)

theorem close_chunk {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx rest : SepProp} {rb : MachineRegs} {R : MachineRegs → SepProp}
    (hR : (ctx ∗ regsOwn rb ∗ rest) ⊢ R rb) :
    ReachesAt onExit pc pc (ctx ∗ regsOwn rb ∗ rest) (sepExists R) :=
  close_chunk_rb rb hR

end LibsignalBinary.Proofs.Crypto.Curve25519.ScalarPackBase
