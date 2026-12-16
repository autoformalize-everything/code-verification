/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.Float.Flt2DecBignumModel

import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import ProofLib.Arm64.V4.Arm64Raw
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import VerifiedLibraries.RustStd.Proofs.Float.Flt2DecV4Common
import VerifiedLibraries.RustStd.Proofs.Float.Flt2DecBigMulPow2V4
import VerifiedLibraries.RustStd.Proofs.Float.Flt2DecBigMulPow2V4Wp

/-!
# `Big32x40::mul_pow2` Verification (`VerifiedLibraries.RustStd.Proofs.Float.Flt2DecBigMulPow2`)

ProofLib V4 (`wpBlockTerm`) proof of `core::num::imp::bignum::Big32x40::mul_pow2`
(`Flt2DecBigMulPow2V4` + `Flt2DecBigMulPow2V4Wp`), including the NEON 8-limb vectorized shift loop.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.MuslRust
open VerifiedLibraries.RustStd.FloatV4

/-- `Big32x40::mul_pow2(self, n)` ABI contract (`stackNeed := 48`) on canonical `Big32x40Own`. -/
@[expose] def big32x40MulPow2Spec (ptr : BitVec 64) (v n : Nat) : AbiSpec where
  stackNeed := 48
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧
      rb.x1 = BitVec.ofNat 64 n ∧
      n < 1280 ∧
      (0 < v ∨ n = 0) ∧
      v * 2 ^ n < 2 ^ 1280⌝ ∗
    Big32x40Own ptr v
  post := fun _ rb' =>
    ⌜rb'.x0 = ptr⌝ ∗
    Big32x40Own ptr (v * 2 ^ n)

/-- `Big32x40::mul_pow2(self, n)` ABI contract (`stackNeed := 48`) on non-canonical zero-padded
    `Big32x40RawOwn` (used at `Blk133` of `dragon::format_shortest` after `Big32x40::sub`). -/
@[expose] def big32x40MulPow2RawSpec (ptr : BitVec 64) (v sz n : Nat) : AbiSpec where
  stackNeed := 48
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧
      rb.x1 = BitVec.ofNat 64 n ∧
      n < 1280 ∧
      sz + n / 32 ≤ 40 ∧
      (0 < sz ∨ n = 0) ∧
      v * 2 ^ n < 2 ^ 1280⌝ ∗
    Big32x40RawOwn ptr v sz
  post := fun _ rb' =>
    ⌜rb'.x0 = ptr⌝ ∗
    ∃ₛ sz' : Nat, ⌜sz' ≤ 40⌝ ∗ Big32x40RawOwn ptr (v * 2 ^ n) sz'

@[simp] theorem big32x40MulPow2Spec_frameX16 (ptr : BitVec 64) (v n : Nat) :
    (big32x40MulPow2Spec ptr v n).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem big32x40MulPow2Spec_frameX30 (ptr : BitVec 64) (v n : Nat) :
    (big32x40MulPow2Spec ptr v n).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem pack4u32_eq (a0 a1 a2 a3 : BitVec 32) :
    pack4u32 a0 a1 a2 a3 =
      a0.zeroExtend 128 ||| (a1.zeroExtend 128 <<< 32) |||
      (a2.zeroExtend 128 <<< 64) ||| (a3.zeroExtend 128 <<< 96) := by
  unfold pack4u32 u32ListBytes Arm64.word128OfBytesLE Arm64.word64OfBytesLE Arm64.word32OfBytesLE Arm64.leBytes32
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
    List.nil_append, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some]
  bv_solve

private theorem rawId_dup4s : (SimdRawKey.insDup true false 4#5 1#4).toRawId = 5185 := by decide
private theorem rawId_neg4s : (SimdRawKey.twoRegMisc true true 2#2 11#5).toRawId = 1483 := by decide
private theorem rawId_ushl4s : (SimdRawKey.threeSame true true 2#2 8#5).toRawId = 968 := by decide
private theorem rawId_orr16b : (SimdRawKey.threeSame true false 2#2 3#5).toRawId = 835 := by decide

private theorem simd_ushl_pos_lane (a : BitVec 32) (r : Nat) (hr1 : 1 ≤ r) (hr31 : r ≤ 31) :
    let sh : Int := ((BitVec.ofNat 32 r).zeroExtend 128).truncate 8 |>.toInt
    (if sh ≥ 0 then
      if sh.toNat ≥ 32 then 0#128 else (a.zeroExtend 128 <<< sh.toNat) &&& ((1#128 <<< 32) - 1#128)
     else
      if (-sh).toNat ≥ 32 then 0#128 else a.zeroExtend 128 >>> (-sh).toNat) =
      (a <<< r).zeroExtend 128 := by
  have hsh : (((BitVec.ofNat 32 r).zeroExtend 128).truncate 8).toInt = (r : Int) := by
    have htr : ((BitVec.ofNat 32 r).zeroExtend 128).truncate 8 = BitVec.ofNat 8 r := by bv_solve
    rw [htr, BitVec.toInt_eq_toNat_cond]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show r < 256 by omega)]
    split <;> omega
  dsimp only
  rw [hsh]
  have hge : (r : Int) ≥ 0 := by omega
  have hlt : ¬ r ≥ 32 := by omega
  simp only [hge, ↓reduceIte, Int.toNat_natCast, hlt]
  apply BitVec.eq_of_toNat_eq
  have hmask : ((1#128 <<< 32) - 1#128 : BitVec 128).toNat = 2 ^ 32 - 1 := by decide
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_and, hmask, BitVec.toNat_shiftLeft,
    BitVec.toNat_setWidth, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (Nat.lt_trans a.isLt (by decide)),
      Nat.mod_mod_of_dvd _ (by decide),
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))]

private theorem simd_ushl_neg_lane (b : BitVec 32) (r : Nat) (hr1 : 1 ≤ r) (hr31 : r ≤ 31) :
    let sh : Int := (((0#32 - BitVec.ofNat 32 (32 - r)).zeroExtend 128).truncate 8).toInt
    (if sh ≥ 0 then
      if sh.toNat ≥ 32 then 0#128 else (b.zeroExtend 128 <<< sh.toNat) &&& ((1#128 <<< 32) - 1#128)
     else
      if (-sh).toNat ≥ 32 then 0#128 else b.zeroExtend 128 >>> (-sh).toNat) =
      (b >>> (32 - r)).zeroExtend 128 := by
  have hsh : (((0#32 - BitVec.ofNat 32 (32 - r)).zeroExtend 128).truncate 8).toInt = -((32 - r : Nat) : Int) := by
    have htr : ((0#32 - BitVec.ofNat 32 (32 - r)).zeroExtend 128).truncate 8 =
        BitVec.ofNat 8 (256 - (32 - r)) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
        BitVec.toNat_sub, BitVec.toNat_ofNat]
      have hlt : 32 - r < 2 ^ 32 := by omega
      rw [Nat.mod_eq_of_lt hlt,
          Nat.mod_eq_of_lt (show 256 - (32 - r) < 256 by omega),
          Nat.mod_eq_of_lt (show (2 ^ 32 - (32 - r) + 0) % 2 ^ 32 < 2 ^ 128 by omega)]
      have h1 : (2 ^ 32 - (32 - r) + 0) % 2 ^ 32 = 2 ^ 32 - (32 - r) := by
        rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
      rw [h1]
      have h2 : 2 ^ 32 - (32 - r) = (2 ^ 24 - 1) * 256 + (256 - (32 - r)) := by omega
      rw [h2, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rw [htr, BitVec.toInt_eq_toNat_cond]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 256 - (32 - r) < 256 by omega)]
    split <;> omega
  dsimp only
  rw [hsh]
  have hneg : ¬ (-((32 - r : Nat) : Int) ≥ 0) := by omega
  have hto : (- -((32 - r : Nat) : Int)).toNat = 32 - r := by omega
  have hlt : ¬ (32 - r) ≥ 32 := by omega
  simp only [hneg, ↓reduceIte, hto, hlt]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_setWidth,
    Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (Nat.lt_trans b.isLt (by decide)),
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) b.isLt) (by decide))]

private theorem simd_neg32_lane (c : BitVec 32) :
    AsmCore.intToSimdLane 32 (-AsmCore.simdLaneSInt 32 (c.zeroExtend 128)) &&& 0xffffffff#128 =
      (0#32 - c).zeroExtend 128 := by
  unfold AsmCore.intToSimdLane AsmCore.simdLaneSInt AsmCore.simdLaneUInt
  apply BitVec.eq_of_toNat_eq
  have hc : c.toNat < 2 ^ 32 := c.isLt
  have hmask : ((1#128 <<< 32) - 1#128 : BitVec 128) = 0xffffffff#128 := by decide
  have hm_nat : (0xffffffff#128 : BitVec 128).toNat = 2 ^ 32 - 1 := by decide
  have h0 : (0#32 : BitVec 32).toNat = 0 := rfl
  have h1s : (1 <<< 32 : Nat) = 2 ^ 32 := by decide
  rw [hmask]
  simp only [BitVec.toNat_and, BitVec.toNat_ofInt, BitVec.toNat_setWidth, BitVec.toNat_sub,
    hm_nat, h0, h1s, Nat.add_zero, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod,
    Int.ofNat_eq_natCast,
    Nat.mod_eq_of_lt (show c.toNat < 2 ^ 128 by omega),
    Nat.mod_eq_of_lt hc,
    Nat.mod_eq_of_lt (show (2 ^ 32 - c.toNat) % 2 ^ 32 < 2 ^ 128 by omega)]
  split <;> omega

private theorem bigMulPow2SimdRel_holds (cfg : Arm64CallCfg) : BigMulPow2SimdRel cfg where
  dup := fun x outs h => by
    rw [arm64V4Arch_rawRel, ← rawId_dup4s, arm64RawRel_insDup] at h
    simp only [show simdInsDupKind? true false 4#5 1#4 = some .dupGpr by decide,
      show simdInsDupEsize 4#5 = 32 by decide] at h
    rcases h with ⟨xn, heq, rfl⟩
    cases heq
    congr 1; congr 1
    rw [pack4u32_eq, AtomSep.mapSimdLanes_true_32]
    simp only [List.range, List.range.loop, List.foldl_cons, List.foldl_nil]
    bv_solve
  neg := fun c outs h => by
    rw [arm64V4Arch_rawRel, ← rawId_neg4s, arm64RawRel_twoRegMisc] at h
    rcases h with ⟨_, hrest⟩
    have hnr : simdTwoRegMiscReadsRd true 11#5 = false := by decide
    rw [hnr] at hrest
    simp only [Bool.false_eq_true, ↓reduceIte] at hrest
    rcases hrest with ⟨vn, res, hvn, heval, rfl⟩
    cases hvn
    congr 1; congr 1
    rw [pack4u32_eq] at heval ⊢
    unfold ProofLib.Arm64.V4.evalSimdTwoRegMiscVal at heval
    simp only [show (!true && 11#5 == 0#5 && 2#2 != 3#2) = false by decide,
      show (true && 11#5 == 0#5 && decide ((2#2).toNat < 2)) = false by decide,
      show (!true && 11#5 == 8#5 && !(2#2 == 3#2 && !true)) = false by decide,
      show (true && 11#5 == 8#5 && !(2#2 == 3#2 && !true)) = false by decide,
      show (!true && 11#5 == 9#5 && !(2#2 == 3#2 && !true)) = false by decide,
      show (true && 11#5 == 9#5 && !(2#2 == 3#2 && !true)) = false by decide,
      show (!true && 11#5 == 10#5 && !(2#2 == 3#2 && !true)) = false by decide,
      show (true && 11#5 == 5#5 && 2#2 == 0#2) = false by decide,
      show (!true && 11#5 == 5#5 && 2#2 == 0#2) = false by decide,
      Bool.false_eq_true, ↓reduceIte] at heval
    unfold AsmCore.evalSimdTwoRegMiscExt at heval
    simp only [show (2#2 : BitVec 2).toNat = 2 by decide,
      show (8 <<< 2 : Nat) = 32 by decide,
      show (11#5 == 11#5) = true by decide,
      show (11#5 == 1#5) = false by decide, show (11#5 == 2#5) = false by decide,
      show (11#5 == 3#5 && true) = false by decide,
      show (11#5 == 4#5 && 2#2 != 3#2) = false by decide,
      show (11#5 == 5#5 && 2#2 == 1#2) = false by decide,
      show (11#5 == 6#5) = false by decide,
      show (11#5 == 7#5 && true) = false by decide,
      show (!(2#2 == 3#2 && !true)) = true by decide,
      show (!true && false && 2#2 == 0#2) = false by decide,
      show ((false || false) && 2#2 != 3#2) = false by decide,
      Bool.false_eq_true, Bool.true_and, ↓reduceIte,
      Except.toOption, Option.some.injEq] at heval
    subst heval
    have hl :
        let v := c.zeroExtend 128 ||| (c.zeroExtend 128 <<< 32) |||
          (c.zeroExtend 128 <<< 64) ||| (c.zeroExtend 128 <<< 96)
        (v &&& 0xffffffff#128 = c.zeroExtend 128) ∧
        ((v >>> 32) &&& 0xffffffff#128 = c.zeroExtend 128) ∧
        ((v >>> 64) &&& 0xffffffff#128 = c.zeroExtend 128) ∧
        ((v >>> 96) &&& 0xffffffff#128 = c.zeroExtend 128) :=
      ⟨by bv_solve, by bv_solve, by bv_solve, by bv_solve⟩
    rcases hl with ⟨hc0, hc1, hc2, hc3⟩
    rw [AtomSep.mapSimdLanes_true_32]
    simp only [List.range, List.range.loop, List.foldl_cons, List.foldl_nil,
      Nat.zero_mul, Nat.one_mul, BitVec.ushiftRight_zero, BitVec.shiftLeft_zero,
      BitVec.zero_or, hc0, hc1, hc2, hc3, simd_neg32_lane]
  ushl_pos := fun a0 a1 a2 a3 r hr1 hr31 outs h => by
    rw [arm64V4Arch_rawRel, ← rawId_ushl4s, arm64RawRel_threeSame] at h
    rcases h with ⟨_, hrest⟩
    have hnr : simdThreeSameReadsRd true 2#2 8#5 = false := by decide
    have hne5 : (8#5 == 0b00101#5) = false := by decide
    rw [hnr, hne5] at hrest
    simp only [Bool.false_eq_true, ↓reduceIte] at hrest
    rcases hrest with ⟨vn, vm, res, hargs, heval, rfl⟩
    cases hargs
    congr 1
    rw [pack4u32_eq, pack4u32_eq] at heval
    rw [pack4u32_eq]
    unfold ProofLib.Arm64.V4.evalSimdThreeSameVal at heval
    simp only [show (8#5 == 3#5) = false by decide,
      show (2#2 == 3#2 && !true) = false by decide,
      show (8#5 == 16#5) = false by decide, show (8#5 == 17#5) = false by decide,
      show (8#5 == 7#5) = false by decide, show (8#5 == 6#5) = false by decide,
      show (8#5 == 8#5) = true by decide,
      Bool.false_eq_true, ↓reduceIte, Bool.true_or,
      show (8 <<< (2#2 : BitVec 2).toNat) = 32 by decide,
      Option.some.injEq] at heval
    subst heval
    have h0 := simd_ushl_pos_lane a0 r hr1 hr31
    have h1 := simd_ushl_pos_lane a1 r hr1 hr31
    have h2 := simd_ushl_pos_lane a2 r hr1 hr31
    have h3 := simd_ushl_pos_lane a3 r hr1 hr31
    have hl : ∀ (x0 x1 x2 x3 : BitVec 32),
        let v := x0.zeroExtend 128 ||| (x1.zeroExtend 128 <<< 32) |||
          (x2.zeroExtend 128 <<< 64) ||| (x3.zeroExtend 128 <<< 96)
        (v &&& 0xffffffff#128 = x0.zeroExtend 128) ∧
        ((v >>> 32) &&& 0xffffffff#128 = x1.zeroExtend 128) ∧
        ((v >>> 64) &&& 0xffffffff#128 = x2.zeroExtend 128) ∧
        ((v >>> 96) &&& 0xffffffff#128 = x3.zeroExtend 128) := by
      intro x0 x1 x2 x3; refine ⟨by bv_solve, by bv_solve, by bv_solve, by bv_solve⟩
    rcases hl a0 a1 a2 a3 with ⟨ha0, ha1, ha2, ha3⟩
    rcases hl (BitVec.ofNat 32 r) (BitVec.ofNat 32 r) (BitVec.ofNat 32 r) (BitVec.ofNat 32 r) with ⟨hs0, hs1, hs2, hs3⟩
    rw [AtomSep.zipSimdLanes_true_32]
    simp only [List.range, List.range.loop, List.foldl_cons, List.foldl_nil,
      Nat.zero_mul, Nat.one_mul, BitVec.ushiftRight_zero, BitVec.shiftLeft_zero,
      BitVec.zero_or, ha0, ha1, ha2, ha3, hs0, hs1, hs2, hs3]
    dsimp only at h0 h1 h2 h3
    rw [h0, h1, h2, h3]
    have hmask : ∀ x : BitVec 32, x.zeroExtend 128 &&& 0xffffffff#128 = x.zeroExtend 128 := by
      intro x; bv_solve
    rw [hmask, hmask, hmask, hmask]
  ushl_neg := fun b0 b1 b2 b3 r hr1 hr31 outs h => by
    rw [arm64V4Arch_rawRel, ← rawId_ushl4s, arm64RawRel_threeSame] at h
    rcases h with ⟨_, hrest⟩
    have hnr : simdThreeSameReadsRd true 2#2 8#5 = false := by decide
    have hne5 : (8#5 == 0b00101#5) = false := by decide
    rw [hnr, hne5] at hrest
    simp only [Bool.false_eq_true, ↓reduceIte] at hrest
    rcases hrest with ⟨vn, vm, res, hargs, heval, rfl⟩
    cases hargs
    congr 1; congr 1
    rw [pack4u32_eq, pack4u32_eq] at heval
    rw [pack4u32_eq]
    unfold ProofLib.Arm64.V4.evalSimdThreeSameVal at heval
    simp only [show (8#5 == 3#5) = false by decide,
      show (2#2 == 3#2 && !true) = false by decide,
      show (8#5 == 16#5) = false by decide, show (8#5 == 17#5) = false by decide,
      show (8#5 == 7#5) = false by decide, show (8#5 == 6#5) = false by decide,
      show (8#5 == 8#5) = true by decide,
      Bool.false_eq_true, ↓reduceIte, Bool.true_or,
      show (8 <<< (2#2 : BitVec 2).toNat) = 32 by decide,
      Option.some.injEq] at heval
    subst heval
    have h0 := simd_ushl_neg_lane b0 r hr1 hr31
    have h1 := simd_ushl_neg_lane b1 r hr1 hr31
    have h2 := simd_ushl_neg_lane b2 r hr1 hr31
    have h3 := simd_ushl_neg_lane b3 r hr1 hr31
    have hl : ∀ (x0 x1 x2 x3 : BitVec 32),
        let v := x0.zeroExtend 128 ||| (x1.zeroExtend 128 <<< 32) |||
          (x2.zeroExtend 128 <<< 64) ||| (x3.zeroExtend 128 <<< 96)
        (v &&& 0xffffffff#128 = x0.zeroExtend 128) ∧
        ((v >>> 32) &&& 0xffffffff#128 = x1.zeroExtend 128) ∧
        ((v >>> 64) &&& 0xffffffff#128 = x2.zeroExtend 128) ∧
        ((v >>> 96) &&& 0xffffffff#128 = x3.zeroExtend 128) := by
      intro x0 x1 x2 x3; refine ⟨by bv_solve, by bv_solve, by bv_solve, by bv_solve⟩
    rcases hl b0 b1 b2 b3 with ⟨hb0, hb1, hb2, hb3⟩
    rcases hl (0#32 - BitVec.ofNat 32 (32 - r)) (0#32 - BitVec.ofNat 32 (32 - r))
              (0#32 - BitVec.ofNat 32 (32 - r)) (0#32 - BitVec.ofNat 32 (32 - r)) with ⟨hs0, hs1, hs2, hs3⟩
    rw [AtomSep.zipSimdLanes_true_32]
    simp only [List.range, List.range.loop, List.foldl_cons, List.foldl_nil,
      Nat.zero_mul, Nat.one_mul, BitVec.ushiftRight_zero, BitVec.shiftLeft_zero,
      BitVec.zero_or, hb0, hb1, hb2, hb3, hs0, hs1, hs2, hs3]
    dsimp only at h0 h1 h2 h3
    rw [h0, h1, h2, h3]
    have hmask : ∀ x : BitVec 32, x.zeroExtend 128 &&& 0xffffffff#128 = x.zeroExtend 128 := by
      intro x; bv_solve
    rw [hmask, hmask, hmask, hmask]
  orr := fun a b outs h => by
    rw [arm64V4Arch_rawRel, ← rawId_orr16b, arm64RawRel_threeSame] at h
    rcases h with ⟨_, hrest⟩
    have hnr : simdThreeSameReadsRd false 2#2 3#5 = false := by decide
    have hne5 : (3#5 == 0b00101#5) = false := by decide
    rw [hnr, hne5] at hrest
    simp only [Bool.false_eq_true, ↓reduceIte] at hrest
    rcases hrest with ⟨vn, vm, res, hargs, heval, rfl⟩
    cases hargs
    congr 1; congr 1
    unfold ProofLib.Arm64.V4.evalSimdThreeSameVal at heval
    simp only [show (3#5 == 3#5) = true by decide, ↓reduceIte, Option.some.injEq] at heval
    exact heval.symm

private def memsetZeroAbiSpec (dst : BitVec 64) (oldBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = dst ∧ rb.x1 = 0#64 ∧ rb.x2 = BitVec.ofNat 64 oldBs.length ∧
      dst.toNat + oldBs.length ≤ 2 ^ 64 ∧ oldBs.length < 2 ^ 64⌝ ∗
    ptsTo dst .full oldBs
  post := fun _ rb' =>
    ⌜rb'.x0 = dst⌝ ∗
    ptsTo dst .full (List.replicate oldBs.length 0#8)

private theorem memsetZeroAbiSpec_ok {onExit : ProcessOutcome → Prop} {addr : BitVec 64}
    {Ctx : SepProp} [SepPersistent Ctx] {dst : BitVec 64} {oldBs : List (BitVec 8)}
    (h : AbiCallOk onExit addr Ctx (memsetSpec oldBs)) :
    AbiCallOk onExit addr Ctx (memsetZeroAbiSpec dst oldBs) := by
  intro rb cap hsp hcap
  dsimp only [memsetZeroAbiSpec]
  refine Reaches.mono_pre (by sep_perm :
    Ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
      (⌜rb.x0 = dst ∧ rb.x1 = 0#64 ∧ rb.x2 = BitVec.ofNat 64 oldBs.length ∧
        dst.toNat + oldBs.length ≤ 2 ^ 64 ∧ oldBs.length < 2 ^ 64⌝ ∗ ptsTo dst .full oldBs) ⊢
    ⌜rb.x0 = dst ∧ rb.x1 = 0#64 ∧ rb.x2 = BitVec.ofNat 64 oldBs.length ∧
      dst.toNat + oldBs.length ≤ 2 ^ 64 ∧ oldBs.length < 2 ^ 64⌝ ∗
      (Ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsTo dst .full oldBs)) ?_
  apply Reaches.pure_left; rintro ⟨hx0, hx1, hx2, hbnd, hlt⟩
  have hx2_nat : rb.x2.toNat = oldBs.length := by
    rw [hx2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hcall := h rb cap hsp hcap
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hcall)
  · dsimp only [memsetSpec]
    rw [hx0, hx2_nat]
    have hpur : emp ⊢ ⌜oldBs.length = oldBs.length ∧ dst.toNat + oldBs.length ≤ 2 ^ 64⌝ :=
      pure_intro ⟨rfl, hbnd⟩
    refine Entails.trans (by sep_perm :
      Ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsTo dst .full oldBs ⊢
      emp ∗ (Ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsTo dst .full oldBs)) ?_
    refine Entails.trans (sepConj_mono hpur Entails.rfl) (by sep_perm)
  · intro pc'
    refine sepConj_mono Entails.rfl (sepExists_mono fun rb' => ?_)
    dsimp only [memsetSpec]
    rw [hx0, hx1, hx2_nat]
    have h0 : (0#64 : BitVec 64).truncate 8 = 0#8 := rfl
    rw [h0]
    sep_perm

private def big32x40MulPow2LimbsV4Spec (ptr : BitVec 64) (ds : List (BitVec 32)) (n : Nat) :
    V4CallSpec SepProp where
  cc := ccId_gpr 2 1
  pre := fun args =>
    ⌜args = [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 n)] ∧
      ptr.toNat + 168 ≤ 2 ^ 64 ∧
      ds.length ≤ 40 ∧
      n < 1280 ∧
      n / 32 + ds.length ≤ 40 ∧
      (0 < ds.length ∨ n = 0) ∧
      bigVal ds * 2 ^ n < 2 ^ 1280⌝ ∗
    ptsTo ptr .full (u32ListBytes (ds ++ List.replicate (40 - ds.length) 0#32)) ∗
    ptsToU64 (ptr + 0xa0#64) .full (BitVec.ofNat 64 ds.length)
  post := fun _ rets =>
    ⌜rets = [.int .w64 ptr]⌝ ∗
    ptsTo ptr .full (u32ListBytes (bigMulPow2Limbs ds n ++ List.replicate (40 - (bigMulPow2Limbs ds n).length) 0#32)) ∗
    ptsToU64 (ptr + 0xa0#64) .full (BitVec.ofNat 64 (bigMulPow2Limbs ds n).length)

private instance (ptr : BitVec 64) (ds : List (BitVec 32)) (n : Nat) (args : List Val) :
    SepNoTpidr ((big32x40MulPow2LimbsV4Spec ptr ds n).pre args) := by
  dsimp only [big32x40MulPow2LimbsV4Spec]; infer_instance

private instance (ptr : BitVec 64) (ds : List (BitVec 32)) (n : Nat) (args rets : List Val) :
    SepNoTpidr ((big32x40MulPow2LimbsV4Spec ptr ds n).post args rets) := by
  dsimp only [big32x40MulPow2LimbsV4Spec]; infer_instance

private def big32x40MulPow2LimbsSpec (ptr : BitVec 64) (ds : List (BitVec 32)) (n : Nat) : AbiSpec where
  stackNeed := 48
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧
      rb.x1 = BitVec.ofNat 64 n ∧
      ptr.toNat + 168 ≤ 2 ^ 64 ∧
      ds.length ≤ 40 ∧
      n < 1280 ∧
      n / 32 + ds.length ≤ 40 ∧
      (0 < ds.length ∨ n = 0) ∧
      bigVal ds * 2 ^ n < 2 ^ 1280⌝ ∗
    ptsTo ptr .full (u32ListBytes (ds ++ List.replicate (40 - ds.length) 0#32)) ∗
    ptsToU64 (ptr + 0xa0#64) .full (BitVec.ofNat 64 ds.length)
  post := fun _ rb' =>
    ⌜rb'.x0 = ptr⌝ ∗
    ptsTo ptr .full (u32ListBytes (bigMulPow2Limbs ds n ++ List.replicate (40 - (bigMulPow2Limbs ds n).length) 0#32)) ∗
    ptsToU64 (ptr + 0xa0#64) .full (BitVec.ofNat 64 (bigMulPow2Limbs ds n).length)

private theorem big_mul_pow2_limbs_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {Ctx : SepProp} [SepPersistent Ctx]
    (hven_mp2 : pl.veneerAt rNvMs2_NtNtNtCs2kXltWtc1W_4core3num3imp6bignumNtB5_8Big32x408mul_pow2Atom.id 0x74 = none)
    (hctx_code : Ctx ⊢ CodeAtomLoaded rNvMs2_NtNtNtCs2kXltWtc1W_4core3num3imp6bignumNtB5_8Big32x408mul_pow2Atom pl)
    (hmemset : ∀ oldBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memset") Ctx (memsetSpec oldBs))
    (ptr : BitVec 64) (ds : List (BitVec 32)) (n : Nat) :
    AbiCallOk onExit (pl.atomAddr rNvMs2_NtNtNtCs2kXltWtc1W_4core3num3imp6bignumNtB5_8Big32x408mul_pow2Atom.id) Ctx
      (big32x40MulPow2LimbsSpec ptr ds n) := by
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym ccId spec =>
        sym = 0 ∧ ccId = ccId_gpr 3 1 ∧
        ∃ (dst : BitVec 64) (oldBs : List (BitVec 8)), spec = memsetZeroV4Spec dst oldBs
      callsInd := fun _ _ _ => False }
  have hCodeLive : Ctx ⊢ CodeAtomLoaded
      (sliceCodeAtomPrefix rNvMs2_NtNtNtCs2kXltWtc1W_4core3num3imp6bignumNtB5_8Big32x408mul_pow2Atom 428) pl :=
    Entails.trans hctx_code (codeAtomLoaded_prefix (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have hVenLive : Ctx ⊢ AtomVeneersLoaded
      (sliceCodeAtomPrefix rNvMs2_NtNtNtCs2kXltWtc1W_4core3num3imp6bignumNtB5_8Big32x408mul_pow2Atom 428) pl := by
    refine Entails.trans (Entails.trans (by sep_perm : Ctx ⊢ emp ∗ Ctx) (sepConj_elim_left _ _)) ?_
    refine atomVeneersLoaded_of_relocs ?_
    intro r hr hkind
    have hrels : (sliceCodeAtomPrefix rNvMs2_NtNtNtCs2kXltWtc1W_4core3num3imp6bignumNtB5_8Big32x408mul_pow2Atom 428).relocs.all
        (fun r => (r.kind != .call26 && r.kind != .jump26) || r.offset == 0x74) = true := by
      decide +kernel
    have hall := List.all_eq_true.mp hrels r hr
    simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hall
    rcases hall with ⟨h1, h2⟩ | hoff
    · rcases hkind with h | h
      · exact absurd h h1
      · exact absurd h h2
    · rw [hoff]; exact hven_mp2
  have hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
      (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ bigMulPow2_callees →
      rustStdCallConvTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc desc.stackNeed desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (Ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)) := by
    intro desc calleeCc sig spec hmem hcc hsig hcall
    simp only [bigMulPow2_callees, List.mem_singleton] at hmem
    subst hmem
    rcases hcall with ⟨_, _, dst, oldBs, rfl⟩
    refine ⟨rfl, ?_⟩
    have hccEq : calleeCc = cc3_1 := by
      have : rustStdCallConvTable.lookup 16 = some cc3_1 := rfl
      rw [this] at hcc; exact Option.some.inj hcc.symm
    subst hccEq
    change Ctx ⊢ FnSpecAt onExit (pl.symAddr "memset" + 0#64) (V4CallSpec.toCallSpec sig (memsetZeroV4Spec dst oldBs))
    rw [BitVec.add_zero]
    refine fnSpecAt_of_abiCallOk_v4 (cc := cc3_1) (stackNeed := 0) (flavor := .sysv)
      hsig (Nat.le_refl 0) ?_ ?_ (memsetZeroAbiSpec_ok (dst := dst) (hmemset oldBs))
    · intro rb
      dsimp only [memsetZeroV4Spec, memsetZeroAbiSpec]
      refine pure_sepConj_elim_left fun ⟨hargs, hbnd, hlt⟩ => ?_
      change [Val.int .w64 rb.x0, Val.int .w64 rb.x1, Val.int .w64 rb.x2] =
        [Val.int .w64 dst, Val.int .w64 0#64, Val.int .w64 (BitVec.ofNat 64 oldBs.length)] at hargs
      injection hargs with h0 hrest
      injection hrest with h1 hrest2
      injection hrest2 with h2 _
      injection h0 with _ hx0
      injection h1 with _ hx1
      injection h2 with _ hx2
      refine Entails.trans (by sep_perm : ptsTo dst .full oldBs ⊢ emp ∗ ptsTo dst .full oldBs) ?_
      exact sepConj_mono (pure_intro ⟨hx0, hx1, hx2, hbnd, hlt⟩) Entails.rfl
    · intro rb rb'
      dsimp only [memsetZeroV4Spec, memsetZeroAbiSpec]
      refine pure_sepConj_elim_left fun hx0 => ?_
      have hret : readCallConvRets cc3_1 rb' = [.int .w64 dst] := by
        change [Val.int .w64 rb'.x0] = _; rw [hx0]
      refine Entails.trans (by sep_perm :
        ptsTo dst .full (List.replicate oldBs.length 0#8) ⊢
        emp ∗ ptsTo dst .full (List.replicate oldBs.length 0#8)) ?_
      exact sepConj_mono (pure_intro hret) Entails.rfl
  have hLower := bigMulPow2_lower_l2 onExit pl Ctx envCtx hCodeLive hVenLive hCalls
  refine abiCallOk_of_v4_tpidr (cc := cc2_1) (stackNeed := 48)
    (v4Spec := big32x40MulPow2LimbsV4Spec ptr ds n)
    (Nat.le_refl 48) ?_ ?_ hLower ?_
  · intro rb
    dsimp only [big32x40MulPow2LimbsSpec, big32x40MulPow2LimbsV4Spec]
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hbnd, hsz, hn, hq, h0, hfit⟩ => ?_
    have hargs : readCallConvArgs cc2_1 rb = [Val.int .w64 ptr, Val.int .w64 (BitVec.ofNat 64 n)] := by
      change [Val.int .w64 rb.x0, Val.int .w64 rb.x1] = _
      rw [hx0, hx1]
    refine Entails.trans (by sep_perm :
      ptsTo ptr .full (u32ListBytes (ds ++ List.replicate (40 - ds.length) 0#32)) ∗
      ptsToU64 (ptr + 0xa0#64) .full (BitVec.ofNat 64 ds.length) ⊢
      emp ∗ (ptsTo ptr .full (u32ListBytes (ds ++ List.replicate (40 - ds.length) 0#32)) ∗
             ptsToU64 (ptr + 0xa0#64) .full (BitVec.ofNat 64 ds.length))) ?_
    exact sepConj_mono (pure_intro ⟨hargs, hbnd, hsz, hn, hq, h0, hfit⟩) Entails.rfl
  · intro rb rb'
    dsimp only [big32x40MulPow2LimbsSpec, big32x40MulPow2LimbsV4Spec]
    refine pure_sepConj_elim_left fun hret => ?_
    have hx0 : rb'.x0 = ptr := by
      change [Val.int .w64 rb'.x0] = [Val.int .w64 ptr] at hret
      cases hret; rfl
    refine Entails.trans (by sep_perm :
      ptsTo ptr .full (u32ListBytes (bigMulPow2Limbs ds n ++ List.replicate (40 - (bigMulPow2Limbs ds n).length) 0#32)) ∗
      ptsToU64 (ptr + 0xa0#64) .full (BitVec.ofNat 64 (bigMulPow2Limbs ds n).length) ⊢
      emp ∗ (ptsTo ptr .full (u32ListBytes (bigMulPow2Limbs ds n ++ List.replicate (40 - (bigMulPow2Limbs ds n).length) 0#32)) ∗
             ptsToU64 (ptr + 0xa0#64) .full (BitVec.ofNat 64 (bigMulPow2Limbs ds n).length))) ?_
    exact sepConj_mono (pure_intro hx0) Entails.rfl
  · intro tp args ab
    dsimp only [big32x40MulPow2LimbsV4Spec]
    refine Entails.trans (by sep_perm :
      (⌜args = [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 n)] ∧
        ptr.toNat + 168 ≤ 2 ^ 64 ∧ ds.length ≤ 40 ∧ n < 1280 ∧ n / 32 + ds.length ≤ 40 ∧
        (0 < ds.length ∨ n = 0) ∧ bigVal ds * 2 ^ n < 2 ^ 1280⌝ ∗
        ptsTo ptr .full (u32ListBytes (ds ++ List.replicate (40 - ds.length) 0#32)) ∗
        ptsToU64 (ptr + 0xa0#64) .full (BitVec.ofNat 64 ds.length)) ∗
      allocaRes bigMulPow2_l2.allocas ab ⊢
      ⌜args = [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 n)] ∧
        ptr.toNat + 168 ≤ 2 ^ 64 ∧ ds.length ≤ 40 ∧ n < 1280 ∧ n / 32 + ds.length ≤ 40 ∧
        (0 < ds.length ∨ n = 0) ∧ bigVal ds * 2 ^ n < 2 ^ 1280⌝ ∗
      (ptsTo ptr .full (u32ListBytes (ds ++ List.replicate (40 - ds.length) 0#32)) ∗
       ptsToU64 (ptr + 0xa0#64) .full (BitVec.ofNat 64 ds.length) ∗
       allocaRes bigMulPow2_l2.allocas ab)) ?_
    refine pure_sepConj_elim_left fun ⟨hargs, hptr_bnd, hsz_le, hn, hq_ds_le, hds0_or, hfit⟩ => ?_
    subst hargs
    have halloc : allocaRes bigMulPow2_l2.allocas ab = emp := rfl
    rw [halloc]
    refine Entails.trans (by sep_perm) ?_
    unfold wpFnTerm
    refine bigMulPow2_v4_wp (envCtx := envCtx) (bigMulPow2SimdRel_holds { tlsBase := tp })
      (fun dst oldBs => ⟨rfl, rfl, dst, oldBs, rfl⟩)
      hptr_bnd hsz_le hn hq_ds_le hds0_or hfit ?_
    refine Entails.trans ?_ (bupd_intro _)
    refine Entails.trans (by sep_perm :
      ptsTo ptr .full (u32ListBytes (bigMulPow2Limbs ds n ++ List.replicate (40 - (bigMulPow2Limbs ds n).length) 0#32)) ∗
      ptsToU64 (ptr + 0xa0#64) .full (BitVec.ofNat 64 (bigMulPow2Limbs ds n).length) ⊢
      emp ∗ (emp ∗
        ptsTo ptr .full (u32ListBytes (bigMulPow2Limbs ds n ++ List.replicate (40 - (bigMulPow2Limbs ds n).length) 0#32)) ∗
        ptsToU64 (ptr + 0xa0#64) .full (BitVec.ofNat 64 (bigMulPow2Limbs ds n).length))) ?_
    exact sepConj_mono Entails.rfl (sepConj_mono (pure_intro rfl) Entails.rfl)

/-- `Big32x40::mul_pow2(self, n)` shifts a non-canonical zero-padded `Big32x40RawOwn` left by `n` bits. -/
theorem big32x40_mul_pow2_raw_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {Ctx : SepProp} [SepPersistent Ctx]
    (hven_mp2 : pl.veneerAt rNvMs2_NtNtNtCs2kXltWtc1W_4core3num3imp6bignumNtB5_8Big32x408mul_pow2Atom.id 0x74 = none)
    (hctx_code : Ctx ⊢ CodeAtomLoaded rNvMs2_NtNtNtCs2kXltWtc1W_4core3num3imp6bignumNtB5_8Big32x408mul_pow2Atom pl)
    (hmemset : ∀ oldBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memset") Ctx (memsetSpec oldBs))
    (ptr : BitVec 64) (v sz n : Nat) :
    AbiCallOk onExit (pl.atomAddr rNvMs2_NtNtNtCs2kXltWtc1W_4core3num3imp6bignumNtB5_8Big32x408mul_pow2Atom.id) Ctx (big32x40MulPow2RawSpec ptr v sz n) := by
  intro rb cap hsp hcap
  dsimp only [big32x40MulPow2RawSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb.x0 = ptr ∧ rb.x1 = BitVec.ofNat 64 n ∧ n < 1280 ∧ sz + n / 32 ≤ 40 ∧
            (0 < sz ∨ n = 0) ∧ v * 2 ^ n < 2 ^ 1280⌝ ∗
           (Big32x40RawOwn ptr v sz ∗ Ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap)) (by sep_perm) ?_
  apply Reaches.pure_left; rintro ⟨hx0, hx1, hn, hq_le, hsz0, hfit⟩
  unfold Big32x40RawOwn
  refine Reaches.mono_pre
    (P' := sepExists fun limbs : List (BitVec 32) =>
      ⌜ptr.toNat + 168 ≤ 2 ^ 64 ∧ limbs.length = sz ∧ sz ≤ 40 ∧ bigVal limbs = v⌝ ∗
      ptsTo ptr .full (u32ListBytes (limbs ++ List.replicate (40 - sz) 0#32)) ∗
      ptsToU64 (ptr + 0xa0#64) .full (BitVec.ofNat 64 sz) ∗
      Ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap)
    (by
      refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) ?_
      refine sepExists_mono fun limbs => by sep_perm) ?_
  apply Reaches.exists_left; intro limbs
  apply Reaches.pure_left; rintro ⟨hptr_bnd, hlen, hsz40, hval⟩
  subst hlen hval
  have hcall := big_mul_pow2_limbs_atom_ok hven_mp2 hctx_code hmemset ptr limbs n rb cap hsp hcap
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hcall)
  · dsimp only [big32x40MulPow2LimbsSpec]
    have hp : rb.x0 = ptr ∧ rb.x1 = BitVec.ofNat 64 n ∧ ptr.toNat + 168 ≤ 2 ^ 64 ∧
        limbs.length ≤ 40 ∧ n < 1280 ∧ n / 32 + limbs.length ≤ 40 ∧
        (0 < limbs.length ∨ n = 0) ∧ bigVal limbs * 2 ^ n < 2 ^ 1280 :=
      ⟨hx0, hx1, hptr_bnd, hsz40, hn, by clear hfit; omega, hsz0, hfit⟩
    refine Entails.trans (by sep_perm :
      ptsTo ptr .full (u32ListBytes (limbs ++ List.replicate (40 - limbs.length) 0#32)) ∗
      ptsToU64 (ptr + 0xa0#64) .full (BitVec.ofNat 64 limbs.length) ∗
      Ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ⊢
      emp ∗
      (Ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
       ptsTo ptr .full (u32ListBytes (limbs ++ List.replicate (40 - limbs.length) 0#32)) ∗
       ptsToU64 (ptr + 0xa0#64) .full (BitVec.ofNat 64 limbs.length))) ?_
    refine Entails.trans (sepConj_mono (pure_intro hp) Entails.rfl) (by sep_perm)
  · intro pc'
    refine sepConj_mono Entails.rfl (sepExists_mono fun rb' => ?_)
    have hres_le : (bigMulPow2Limbs limbs n).length ≤ 40 := by
      by_cases hne : limbs = []
      · simp [bigMulPow2Limbs, hne]
      · exact bigMulPow2Limbs_len_le hne (by clear hfit; omega) hfit
    dsimp only [big32x40MulPow2LimbsSpec]
    refine Entails.trans (by sep_perm :
      ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗
      ⌜rb'.x0 = ptr⌝ ∗
      ptsTo ptr .full (u32ListBytes (bigMulPow2Limbs limbs n ++ List.replicate (40 - (bigMulPow2Limbs limbs n).length) 0#32)) ∗
      ptsToU64 (ptr + 0xa0#64) .full (BitVec.ofNat 64 (bigMulPow2Limbs limbs n).length) ⊢
      (⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗ ⌜rb'.x0 = ptr⌝) ∗
      (ptsTo ptr .full (u32ListBytes (bigMulPow2Limbs limbs n ++ List.replicate (40 - (bigMulPow2Limbs limbs n).length) 0#32)) ∗
       ptsToU64 (ptr + 0xa0#64) .full (BitVec.ofNat 64 (bigMulPow2Limbs limbs n).length))) ?_
    refine Entails.trans
      (Q := (⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗ ⌜rb'.x0 = ptr⌝) ∗
            (∃ₛ sz' : Nat, ⌜sz' ≤ 40⌝ ∗ Big32x40RawOwn ptr (bigVal limbs * 2 ^ n) sz'))
      (sepConj_mono Entails.rfl ?_) (by unfold Big32x40RawOwn; sep_perm)
    refine Entails.trans ?_
      (sepExists_intro (Φ := fun sz' : Nat => ⌜sz' ≤ 40⌝ ∗ Big32x40RawOwn ptr (bigVal limbs * 2 ^ n) sz')
        (bigMulPow2Limbs limbs n).length)
    unfold Big32x40RawOwn
    refine Entails.trans (by sep_perm :
      ptsTo ptr .full (u32ListBytes (bigMulPow2Limbs limbs n ++ List.replicate (40 - (bigMulPow2Limbs limbs n).length) 0#32)) ∗
      ptsToU64 (ptr + 0xa0#64) .full (BitVec.ofNat 64 (bigMulPow2Limbs limbs n).length) ⊢
      emp ∗
      (emp ∗
       ptsTo ptr .full (u32ListBytes (bigMulPow2Limbs limbs n ++ List.replicate (40 - (bigMulPow2Limbs limbs n).length) 0#32)) ∗
       ptsToU64 (ptr + 0xa0#64) .full (BitVec.ofNat 64 (bigMulPow2Limbs limbs n).length))) ?_
    refine sepConj_mono (pure_intro hres_le) ?_
    refine Entails.trans ?_
      (sepExists_intro (Φ := fun ls : List (BitVec 32) =>
        ⌜ptr.toNat + 168 ≤ 2 ^ 64 ∧ ls.length = (bigMulPow2Limbs limbs n).length ∧
         (bigMulPow2Limbs limbs n).length ≤ 40 ∧ bigVal ls = bigVal limbs * 2 ^ n⌝ ∗
        ptsTo ptr .full (u32ListBytes (ls ++ List.replicate (40 - (bigMulPow2Limbs limbs n).length) 0#32)) ∗
        ptsToU64 (ptr + 0xa0#64) .full (BitVec.ofNat 64 (bigMulPow2Limbs limbs n).length))
        (bigMulPow2Limbs limbs n))
    exact sepConj_mono (pure_intro ⟨hptr_bnd, rfl, hres_le, bigMulPow2Limbs_val limbs n⟩) Entails.rfl

/-- `Big32x40::mul_pow2(self, n)` shifts canonical `Big32x40Own` `v` left by `n` bits (`v * 2^n < 2^1280`). -/
theorem big32x40_mul_pow2_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {Ctx : SepProp} [SepPersistent Ctx]
    (hven_mp2 : pl.veneerAt rNvMs2_NtNtNtCs2kXltWtc1W_4core3num3imp6bignumNtB5_8Big32x408mul_pow2Atom.id 0x74 = none)
    (hctx_code : Ctx ⊢ CodeAtomLoaded rNvMs2_NtNtNtCs2kXltWtc1W_4core3num3imp6bignumNtB5_8Big32x408mul_pow2Atom pl)
    (hmemset : ∀ oldBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memset") Ctx (memsetSpec oldBs))
    (ptr : BitVec 64) (v n : Nat) :
    AbiCallOk onExit (pl.atomAddr rNvMs2_NtNtNtCs2kXltWtc1W_4core3num3imp6bignumNtB5_8Big32x408mul_pow2Atom.id) Ctx (big32x40MulPow2Spec ptr v n) := by
  intro rb cap hsp hcap
  dsimp only [big32x40MulPow2Spec]
  refine Reaches.mono_pre
    (P' := ⌜rb.x0 = ptr ∧ rb.x1 = BitVec.ofNat 64 n ∧ n < 1280 ∧ (0 < v ∨ n = 0) ∧ v * 2 ^ n < 2 ^ 1280⌝ ∗
           (Big32x40Own ptr v ∗ Ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap)) (by sep_perm) ?_
  apply Reaches.pure_left; rintro ⟨hx0, hx1, hn, hv0, hfit⟩
  unfold Big32x40Own
  refine Reaches.mono_pre
    (P' := ⌜ptr.toNat + 168 ≤ 2 ^ 64 ∧ (bigOfNat v).length ≤ 40⌝ ∗
           (ptsTo ptr .full (u32ListBytes (bigOfNat v ++ List.replicate (40 - (bigOfNat v).length) 0#32)) ∗
            ptsToU64 (ptr + 0xa0#64) .full (BitVec.ofNat 64 (bigOfNat v).length) ∗
            Ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap)) (by sep_perm) ?_
  apply Reaches.pure_left; rintro ⟨hptr_bnd, hsz_le⟩
  have hq_ds_le : n / 32 + (bigOfNat v).length ≤ 40 := by
    by_cases hv : v = 0
    · have hn0 : n = 0 := by omega
      simp [hv, hn0, bigOfNat_zero]
    · have hv_pos : 0 < v := Nat.pos_of_ne_zero hv
      have hne : bigOfNat v ≠ [] := by rw [bigOfNat_pos hv_pos]; exact List.cons_ne_nil _ _
      have hge := bigCanon_val_ge_pow (bigCanon_bigOfNat v) hne
      rw [bigVal_bigOfNat] at hge
      have hmul : 2 ^ (32 * ((bigOfNat v).length - 1)) * 2 ^ (32 * (n / 32)) ≤ v * 2 ^ n :=
        Nat.mul_le_mul hge (Nat.pow_le_pow_right (by decide) (by omega))
      rw [← Nat.pow_add] at hmul
      by_cases hle : n / 32 + (bigOfNat v).length ≤ 40
      · exact hle
      · have hge1280 : 1280 ≤ 32 * ((bigOfNat v).length - 1) + 32 * (n / 32) := by
          have hpos : 1 ≤ (bigOfNat v).length := by
            cases h0 : bigOfNat v with | nil => exact absurd h0 hne | cons _ _ => simp
          omega
        exact absurd (Nat.le_trans (Nat.pow_le_pow_right (by decide) hge1280) hmul)
          (Nat.not_le_of_gt hfit)
  have hlen_or : 0 < (bigOfNat v).length ∨ n = 0 := by
    rcases hv0 with hv_pos | hn0
    · left; rw [bigOfNat_pos hv_pos]; simp
    · right; exact hn0
  have hres_eq : bigMulPow2Limbs (bigOfNat v) n = bigOfNat (v * 2 ^ n) :=
    bigMulPow2Limbs_bigOfNat v n hv0
  have hres_le : (bigOfNat (v * 2 ^ n)).length ≤ 40 := by
    refine (bigOfNat_length_le_iff (v := v * 2 ^ n) (k := 40)).mpr ?_
    have h32 : 32 * 40 = 1280 := rfl
    rw [h32]; exact hfit
  have hcall := big_mul_pow2_limbs_atom_ok hven_mp2 hctx_code hmemset ptr (bigOfNat v) n rb cap hsp hcap
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hcall)
  · dsimp only [big32x40MulPow2LimbsSpec]
    have hp : rb.x0 = ptr ∧ rb.x1 = BitVec.ofNat 64 n ∧ ptr.toNat + 168 ≤ 2 ^ 64 ∧
        (bigOfNat v).length ≤ 40 ∧ n < 1280 ∧ n / 32 + (bigOfNat v).length ≤ 40 ∧
        (0 < (bigOfNat v).length ∨ n = 0) ∧ bigVal (bigOfNat v) * 2 ^ n < 2 ^ 1280 :=
      ⟨hx0, hx1, hptr_bnd, hsz_le, hn, hq_ds_le, hlen_or, by rw [bigVal_bigOfNat]; exact hfit⟩
    refine Entails.trans (by sep_perm :
      ptsTo ptr .full (u32ListBytes (bigOfNat v ++ List.replicate (40 - (bigOfNat v).length) 0#32)) ∗
      ptsToU64 (ptr + 0xa0#64) .full (BitVec.ofNat 64 (bigOfNat v).length) ∗
      Ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ⊢
      emp ∗
      (Ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
       ptsTo ptr .full (u32ListBytes (bigOfNat v ++ List.replicate (40 - (bigOfNat v).length) 0#32)) ∗
       ptsToU64 (ptr + 0xa0#64) .full (BitVec.ofNat 64 (bigOfNat v).length))) ?_
    refine Entails.trans (sepConj_mono (pure_intro hp) Entails.rfl) (by sep_perm)
  · intro pc'
    refine sepConj_mono Entails.rfl (sepExists_mono fun rb' => ?_)
    dsimp only [big32x40MulPow2LimbsSpec]
    rw [hres_eq]
    have hp' : ptr.toNat + 168 ≤ 2 ^ 64 ∧ (bigOfNat (v * 2 ^ n)).length ≤ 40 := ⟨hptr_bnd, hres_le⟩
    refine Entails.trans (by sep_perm :
      ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗ ⌜rb'.x0 = ptr⌝ ∗
      ptsTo ptr .full (u32ListBytes (bigOfNat (v * 2 ^ n) ++ List.replicate (40 - (bigOfNat (v * 2 ^ n)).length) 0#32)) ∗
      ptsToU64 (ptr + 0xa0#64) .full (BitVec.ofNat 64 (bigOfNat (v * 2 ^ n)).length) ⊢
      emp ∗
      (⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗ ⌜rb'.x0 = ptr⌝ ∗
       ptsTo ptr .full (u32ListBytes (bigOfNat (v * 2 ^ n) ++ List.replicate (40 - (bigOfNat (v * 2 ^ n)).length) 0#32)) ∗
       ptsToU64 (ptr + 0xa0#64) .full (BitVec.ofNat 64 (bigOfNat (v * 2 ^ n)).length))) ?_
    refine Entails.trans (sepConj_mono (pure_intro hp') Entails.rfl) (by sep_perm)

end VerifiedLibraries.RustStd

end
