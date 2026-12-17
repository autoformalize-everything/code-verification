/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Proofs.Floatscan.ScanFloatPure

set_option autoImplicit false
set_option maxHeartbeats 600000

/-!
# Pure Invariants, Termination Measures, & Arithmetic Lemmas for Musl `decfloat`

Provides pure Lean lemmas consumed by `DecfloatRound`, `DecfloatShift`, and `Decfloat`:
- Stack `ptsToUninit` -> `ptsToWords32` unpacking and ring-buffer `ptsTo_focus_u32_ring`
- Exact AArch64 magic-multiplier division identities (`2^29 / 10^9` and `tmod 9`)
- `ScanexpHasStop` from NUL termination (`0#8 ∈ bs`)
- Inductive invariants (`ParseInv`, `RingInv`, `Good2047`) across parse, pad, strip, align,
  shift-left, and shift-right
- Exact fuel termination bounds for `decfloatShiftLeftFuel` (`≤ 3840 < 6000`) and
  `decfloatShiftRightFuel` (`≤ 29300 < 60000`)
- Congruence theorems proving that arbitrary initial contents of `x[1..2047]` yield the exact
  same output as `List.replicate 2048 0#32`.
-/

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure

namespace VerifiedLibraries.MuslRust

public section

/-! ## 1. Stack Word-Array & Ring-Buffer Helpers -/

/-- Decode a byte list of length `4 * n` into `n` little-endian 32-bit words. -/
@[expose] def words32OfBytesLE : List (BitVec 8) → List (BitVec 32)
  | b0 :: b1 :: b2 :: b3 :: rest =>
      (BitVec.zeroExtend 32 b0 |||
       (BitVec.zeroExtend 32 b1 <<< 8) |||
       (BitVec.zeroExtend 32 b2 <<< 16) |||
       (BitVec.zeroExtend 32 b3 <<< 24)) :: words32OfBytesLE rest
  | _ => []

private theorem leBytes32_of_four (b0 b1 b2 b3 : BitVec 8) :
    leBytes32
      (BitVec.zeroExtend 32 b0 |||
       (BitVec.zeroExtend 32 b1 <<< 8) |||
       (BitVec.zeroExtend 32 b2 <<< 16) |||
       (BitVec.zeroExtend 32 b3 <<< 24)) = [b0, b1, b2, b3] := by
  simp only [leBytes32, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)

theorem words32OfBytesLE_length (bs : List (BitVec 8)) (n : Nat) (h : bs.length = 4 * n) :
    (words32OfBytesLE bs).length = n := by
  induction n generalizing bs with
  | zero =>
    cases bs with
    | nil => rfl
    | cons _ _ => simp at h
  | succ n ih =>
    match bs with
    | b0 :: b1 :: b2 :: b3 :: rest =>
      simp only [words32OfBytesLE, List.length_cons]
      have hrest : rest.length = 4 * n := by simp at h; omega
      rw [ih rest hrest]
    | [] | [_] | [_, _] | [_, _, _] => simp at h; try omega

theorem words32OfBytesLE_flatMap (bs : List (BitVec 8)) (n : Nat) (h : bs.length = 4 * n) :
    (words32OfBytesLE bs).flatMap leBytes32 = bs := by
  induction n generalizing bs with
  | zero =>
    cases bs with
    | nil => rfl
    | cons _ _ => simp at h
  | succ n ih =>
    match bs with
    | b0 :: b1 :: b2 :: b3 :: rest =>
      simp only [words32OfBytesLE, List.flatMap_cons]
      have hrest : rest.length = 4 * n := by simp at h; omega
      rw [leBytes32_of_four, ih rest hrest]
      rfl
    | [] | [_] | [_, _] | [_, _, _] => simp at h; try omega

/-- Materialize `ptsToUninit base (4 * n)` into `ptsToWords32 base arr` for an arbitrary `arr` of length `n`. -/
theorem reaches_materialize_words32 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp} (base : BitVec 64) (n : Nat)
    (h : ∀ arr : List (BitVec 32), arr.length = n → Reaches onExit pc (ptsToWords32 base arr ∗ R) post) :
    Reaches onExit pc (ptsToUninit base (4 * n) ∗ R) post := by
  refine Reaches.materialize_uninit base (4 * n) fun bs hlen => ?_
  have hEq : ptsTo base .full bs = ptsToWords32 base (words32OfBytesLE bs) := by
    unfold ptsToWords32; rw [words32OfBytesLE_flatMap bs n hlen]
  rw [hEq]
  exact h (words32OfBytesLE bs) (words32OfBytesLE_length bs n hlen)

theorem ringSet_length (arr : List (BitVec 32)) (i : Nat) (v : BitVec 32) :
    (ringSet arr i v).length = arr.length := by
  simp [ringSet]

theorem ringGet_ringSet_eq (arr : List (BitVec 32)) (hlen : arr.length = 2048)
    (i : Nat) (v : BitVec 32) :
    ringGet (ringSet arr i v) i = v := by
  unfold ringGet ringSet
  have hlt : i % 2048 < arr.length := by omega
  simp [List.getD, List.getElem?_set_self hlt]

theorem ringGet_ringSet_ne (arr : List (BitVec 32)) (i j : Nat) (v : BitVec 32)
    (hne : i % 2048 ≠ j % 2048) :
    ringGet (ringSet arr i v) j = ringGet arr j := by
  unfold ringGet ringSet
  simp [List.getD, List.getElem?_set_ne hne]

theorem ringGet_mod (arr : List (BitVec 32)) (i : Nat) :
    ringGet arr (i % 2048) = ringGet arr i := by
  simp [ringGet]

theorem ringSet_mod (arr : List (BitVec 32)) (i : Nat) (v : BitVec 32) :
    ringSet arr (i % 2048) v = ringSet arr i v := by
  simp [ringSet]

theorem ptsTo_focus_u32_ring {base : BitVec 64} {arr : List (BitVec 32)}
    (idx : Nat) (hlen : arr.length = 2048) (hbd : base.toNat + 8192 ≤ 2 ^ 64) :
    ptsToWords32 base arr ⊢
      ptsTo (base + BitVec.ofNat 64 (4 * (idx % 2048))) .full (leBytes32 (ringGet arr idx)) ∗
      sepExists fun R => R ∗
        ⌜∀ v : BitVec 32,
          ptsTo (base + BitVec.ofNat 64 (4 * (idx % 2048))) .full (leBytes32 v) ∗ R ⊢
            ptsToWords32 base (ringSet arr idx v)⌝ := by
  have hlt : idx % 2048 < arr.length := by omega
  have hget : arr[idx % 2048]'hlt = ringGet arr idx := by
    simp [ringGet, List.getD, List.getElem?_eq_getElem hlt]
  simpa [hget, ringSet] using ptsTo_focus_u32_at (idx % 2048) hlt (by omega)

/-! ## 2. Exact AArch64 Arithmetic & BitVec Identities -/

theorem nat_or_one_eq (m : Nat) :
    m ||| 1 = if m % 2 = 0 then m + 1 else m := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero =>
    simp only [Nat.testBit_zero]
    split <;> simp [Nat.add_mod] <;> omega
  | succ k =>
    rw [Nat.testBit_or]
    have h1 : (1 : Nat).testBit (k + 1) = false := by
      rw [Nat.testBit_succ]; exact Nat.zero_testBit k
    rw [h1, Bool.or_false, Nat.testBit_succ, Nat.testBit_succ]
    split <;> (congr 1; try omega)

private theorem decfloat_mul29_arith (u : Nat) (hult : u < 2 ^ 51) :
    (u * 0x44b82fa09b5a53) / 2 ^ 75 = u / 1953125 := by
  let q := u / 1953125
  let r := u % 1953125
  have huEq : u = 1953125 * q + r := (Nat.div_add_mod u 1953125).symm
  have hqLe : q ≤ 1152921504 := by dsimp only [q]; omega
  have hrLe : r ≤ 1953124 := by dsimp only [r]; omega
  have h2_75 : 2 ^ 75 = 37778931862957161709568 := by
    have h25 : 2 ^ 25 = 33554432 := by decide
    calc 2 ^ 75 = 2 ^ (25 + (25 + 25)) := congrArg (2 ^ ·) (by decide)
      _ = 2 ^ 25 * (2 ^ 25 * 2 ^ 25) := by rw [Nat.pow_add, Nat.pow_add]
      _ = 33554432 * (33554432 * 33554432) := by rw [h25]
      _ = 37778931862957161709568 := by decide
  have hConst : 1953125 * 0x44b82fa09b5a53 = 2 ^ 75 + 399807 := by
    rw [h2_75]
  have hDecomp : u * 0x44b82fa09b5a53 = 2 ^ 75 * q + (399807 * q + r * 0x44b82fa09b5a53) := by
    calc u * 0x44b82fa09b5a53
        = (1953125 * q + r) * 0x44b82fa09b5a53 := by rw [← huEq]
      _ = q * (1953125 * 0x44b82fa09b5a53) + r * 0x44b82fa09b5a53 := by
            rw [Nat.add_mul, Nat.mul_comm 1953125 q, Nat.mul_assoc]
      _ = q * (2 ^ 75 + 399807) + r * 0x44b82fa09b5a53 := by rw [hConst]
      _ = 2 ^ 75 * q + (399807 * q + r * 0x44b82fa09b5a53) := by
            rw [Nat.mul_add, Nat.mul_comm q (2 ^ 75), Nat.mul_comm q 399807, Nat.add_assoc]
  have hRemLt : 399807 * q + r * 0x44b82fa09b5a53 < 2 ^ 75 := by
    calc 399807 * q + r * 0x44b82fa09b5a53
        ≤ 399807 * 1152921504 + 1953124 * 0x44b82fa09b5a53 :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hqLe) (Nat.mul_le_mul_right _ hrLe)
      _ < 2 ^ 75 := by rw [h2_75]; omega
  rw [hDecomp, Nat.mul_add_div (Nat.pow_pos (by omega)), Nat.div_eq_of_lt hRemLt, Nat.add_zero]

/-- High 64 bits of unsigned 64×64-bit multiplication (`UMULH`). -/
private theorem umulh64_toNat (a b : BitVec 64) :
    (((a.zeroExtend 128 * b.zeroExtend 128) >>> 64).truncate 64).toNat =
      (a.toNat * b.toNat) / 2 ^ 64 := by
  have ha := a.isLt; have hb := b.isLt
  have hpow : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := by decide
  have hprod : a.toNat * b.toNat < 2 ^ 128 := by
    rw [hpow]; exact Nat.mul_lt_mul_of_lt_of_lt ha hb
  have hdiv : (a.toNat * b.toNat) / 2 ^ 64 < 2 ^ 64 :=
    Nat.div_lt_of_lt_mul (by rw [← hpow]; exact hprod)
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, BitVec.toNat_mul, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 128),
      Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 128),
      Nat.mod_eq_of_lt hprod, Nat.mod_eq_of_lt hdiv]

/-- Exact magic-multiplier division by `10^9` used in `decfloat` shift-left (`+0470..+0484`):
    for any `tmp < 2^60`, `((tmp >>> 9) * 0x44b82fa09b5a53 / 2^64) / 2^11 = tmp / 10^9`. -/
theorem decfloat_mul29_umulh_eq (tmp : BitVec 64) (hbd : tmp.toNat < 2 ^ 60) :
    (((BitVec.zeroExtend 128 (tmp >>> 9) * BitVec.zeroExtend 128 (0x0044b82fa09b5a53#64)) >>> 64).truncate 64 >>> 11) =
    BitVec.ofNat 64 (tmp.toNat / 1000000000) := by
  apply BitVec.eq_of_toNat_eq
  have hu : (tmp >>> 9).toNat = tmp.toNat / 512 := by
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hult : tmp.toNat / 512 < 2 ^ 51 := by omega
  have h64 : (0x0044b82fa09b5a53#64 : BitVec 64).toNat = 0x44b82fa09b5a53 :=
    (BitVec.toNat_ofNat 0x44b82fa09b5a53 64).trans (Nat.mod_eq_of_lt (by omega))
  have hlhs :
      (((BitVec.zeroExtend 128 (tmp >>> 9) * BitVec.zeroExtend 128 (0x0044b82fa09b5a53#64)) >>> 64).truncate 64 >>> 11).toNat =
      ((tmp.toNat / 512) * 0x44b82fa09b5a53) / 2 ^ 75 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
        umulh64_toNat, hu, h64,
        Nat.div_div_eq_div_mul, ← Nat.pow_add, congrArg (2 ^ ·) (by decide : 64 + 11 = 75)]
  rw [hlhs]
  have hrhs : (BitVec.ofNat 64 (tmp.toNat / 1000000000)).toNat = tmp.toNat / 1000000000 :=
    (BitVec.toNat_ofNat (tmp.toNat / 1000000000) 64).trans (Nat.mod_eq_of_lt (by omega))
  rw [hrhs]
  have hdiv : tmp.toNat / 1000000000 = (tmp.toNat / 512) / 1953125 := by
    rw [Nat.div_div_eq_div_mul]
  rw [hdiv]
  exact decfloat_mul29_arith (tmp.toNat / 512) hult

/-- Exact `smull` remainder mod 9 used in `decfloatAlign9` (`+0c40..+0c58`):
    for `-17226 ≤ rp.toInt ≤ 8500`, `smull` by `0x38e38e39` yields `rp.toInt.tmod 9`. -/
theorem decfloat_rem9_smull_eq (rp : BitVec 32) (hlo : -17226 ≤ rp.toInt) (hhi : rp.toInt ≤ 8500) :
    let prod : BitVec 64 := BitVec.signExtend 64 rp * BitVec.signExtend 64 (0x38e38e39#32)
    let q : BitVec 32 := BitVec.truncate 32 (prod.sshiftRight 33) - rp.sshiftRight 31
    rp - (q + (q <<< 3)) = BitVec.ofInt 32 (rp.toInt.tmod 9) := by
  intro prod q
  have hq : q.toInt = rp.toInt.tdiv 9 := by
    have hprod : prod.toInt = rp.toInt * 0x38e38e39 := by
      dsimp only [prod]
      rw [BitVec.toInt_mul, BitVec.toInt_signExtend_of_le (by omega),
          BitVec.toInt_signExtend_of_le (by omega)]
      have hconst : (0x38e38e39#32 : BitVec 32).toInt = 0x38e38e39 := by decide
      rw [hconst, Int.bmod_eq_of_le (by omega) (by omega)]
    have hshr33 : (prod.sshiftRight 33).toInt = prod.toInt / 2 ^ 33 := by
      rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]; rfl
    have htr : (BitVec.truncate 32 (prod.sshiftRight 33)).toInt = prod.toInt / 2 ^ 33 := by
      have hbd : -2 ^ 31 ≤ (prod.sshiftRight 33).toInt ∧ (prod.sshiftRight 33).toInt < 2 ^ 31 := by
        rw [hshr33, hprod]; omega
      rw [BitVec.truncate, BitVec.toInt_setWidth]
      have h2 : ((prod.sshiftRight 33).toNat : Int).bmod (2 ^ 32) = (prod.sshiftRight 33).toInt := by
        rw [BitVec.toInt_eq_toNat_cond] at hbd ⊢
        split at hbd <;> simp_all only []
        · exact Int.bmod_eq_of_le (by omega) (by omega)
        · have hlt : ((prod.sshiftRight 33).toNat : Int) < ((2 ^ 64 : Nat) : Int) :=
            Int.ofNat_lt.mpr (prod.sshiftRight 33).isLt
          have h32 : ((2 ^ 32 : Nat) : Int) = 4294967296 := rfl
          have h64 : ((2 ^ 64 : Nat) : Int) = 18446744073709551616 := by
            have h16 : 2 ^ 16 = 65536 := by decide
            have h32n : 2 ^ 32 = 4294967296 := by
              calc 2 ^ 32 = 2 ^ (16 + 16) := congrArg (2 ^ ·) (by decide)
                _ = 2 ^ 16 * 2 ^ 16 := Nat.pow_add 2 16 16
                _ = 65536 * 65536 := by rw [h16]
                _ = 4294967296 := by decide
            have h64n : 2 ^ 64 = 18446744073709551616 := by
              calc 2 ^ 64 = 2 ^ (32 + 32) := congrArg (2 ^ ·) (by decide)
                _ = 2 ^ 32 * 2 ^ 32 := Nat.pow_add 2 32 32
                _ = 4294967296 * 4294967296 := by rw [h32n]
                _ = 18446744073709551616 := by decide
            rw [h64n]; rfl
          rw [h64] at hlt hbd ⊢
          rw [Int.bmod_def, h32]
          have hmod : ((prod.sshiftRight 33).toNat : Int) % 4294967296 =
              ((prod.sshiftRight 33).toNat : Int) - 18446744073709551616 + 4294967296 := by
            have hmul : ((prod.sshiftRight 33).toNat : Int) =
                4294967295 * 4294967296 + (((prod.sshiftRight 33).toNat : Int) - 18446744073709551616 + 4294967296) := by omega
            conv => lhs; rw [hmul]
            rw [Int.mul_add_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
          rw [hmod]
          simp only [show ¬ (((prod.sshiftRight 33).toNat : Int) - 18446744073709551616 + 4294967296 < (4294967296 + 1) / 2) by omega, ↓reduceIte]
          omega
      rw [h2, hshr33]
    have hsgn : (rp.sshiftRight 31).toInt = if rp.toInt < 0 then -1 else 0 := by
      rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
      have hpow : ((2 ^ 31 : Nat) : Int) = 2147483648 := by decide
      rw [hpow]; split <;> omega
    have htdiv : rp.toInt.tdiv 9 = rp.toInt / 9 + if 0 ≤ rp.toInt ∨ rp.toInt % 9 = 0 then 0 else 1 := by
      simp only [Int.tdiv_eq_ediv, Int.dvd_iff_emod_eq_zero]; rfl
    dsimp only [q]
    rw [BitVec.toInt_sub, htr, hsgn, hprod, htdiv]
    split
    · rw [Int.bmod_eq_of_le (by omega) (by omega)]; split <;> omega
    · rw [Int.bmod_eq_of_le (by omega) (by omega)]; split <;> omega
  have htdivBd : -1914 ≤ rp.toInt.tdiv 9 ∧ rp.toInt.tdiv 9 ≤ 944 := by
    simp only [Int.tdiv_eq_ediv, Int.dvd_iff_emod_eq_zero, show Int.sign 9 = 1 from rfl]; split <;> omega
  have htmodEq : rp.toInt.tmod 9 = rp.toInt - 9 * rp.toInt.tdiv 9 := by
    simp only [Int.tmod_eq_emod, Int.tdiv_eq_ediv, Int.dvd_iff_emod_eq_zero,
      show Int.sign 9 = 1 from rfl, show (9 : Int).natAbs = 9 from rfl]
    split <;> omega
  apply BitVec.eq_of_toInt_eq
  have hq9 : (q + (q <<< 3)).toInt = 9 * rp.toInt.tdiv 9 := by
    have hqMul : q + (q <<< 3) = q * 9#32 := by bv_omega
    rw [hqMul, BitVec.toInt_mul, hq]
    have h9 : (9#32 : BitVec 32).toInt = 9 := by decide
    rw [h9, Int.bmod_eq_of_le (by omega) (by omega)]; omega
  rw [BitVec.toInt_sub, hq9, BitVec.toInt_ofInt, htmodEq,
      Int.bmod_eq_of_le (by omega) (by omega)]

/-- Exact `-(emin.toInt.tdiv 2)` computed by `add w0, w19, w19, lsr #31; neg w0, w0, asr #1`
    at `+0b30..+0b34` for `-17000 ≤ emin.toInt ≤ 0`. -/
theorem decfloat_neg_tdiv2_eq (emin : BitVec 32) (hlo : -17000 ≤ emin.toInt) (hhi : emin.toInt ≤ 0) :
    (0#32 - (emin + (emin >>> 31)).sshiftRight 1).toInt = -(emin.toInt.tdiv 2) := by
  have hshr31 : (emin >>> 31).toInt = if emin.toInt < 0 then 1 else 0 := by
    have h1 : (emin >>> 31).toNat = if emin.toInt < 0 then 1 else 0 := by
      have hlt := emin.isLt
      simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toInt_eq_toNat_cond]
      split <;> split <;> omega
    rw [BitVec.toInt_eq_toNat_cond, h1]
    split <;> omega
  have hadd : (emin + (emin >>> 31)).toInt = emin.toInt + (if emin.toInt < 0 then 1 else 0) := by
    rw [BitVec.toInt_add, hshr31]
    split <;> exact Int.bmod_eq_of_le (by omega) (by omega)
  have htdiv2 : emin.toInt.tdiv 2 = emin.toInt / 2 + if 0 ≤ emin.toInt ∨ emin.toInt % 2 = 0 then 0 else 1 := by
    simp only [Int.tdiv_eq_ediv, Int.dvd_iff_emod_eq_zero]; rfl
  have htdiv2Bd : -8500 ≤ emin.toInt.tdiv 2 ∧ emin.toInt.tdiv 2 ≤ 0 := by
    rw [htdiv2]; split <;> omega
  have hdiv : ((emin + (emin >>> 31)).sshiftRight 1).toInt = emin.toInt.tdiv 2 := by
    rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow, hadd, htdiv2]
    have hpow : ((2 ^ 1 : Nat) : Int) = 2 := by decide
    rw [hpow]
    split <;> (split <;> omega)
  rw [BitVec.toInt_sub, hdiv]
  have : (0#32 : BitVec 32).toInt = 0 := rfl
  rw [this, Int.bmod_eq_of_le (by omega) (by omega)]
  omega

/-- Any NUL-terminated buffer satisfies `ScanexpHasStop`. -/
theorem scanexpHasStop_of_mem_zero (bs : List (BitVec 8)) (h : 0#8 ∈ bs) :
    ScanexpHasStop bs := by
  have hnotdig : isAsciiDigitByte 0#8 = false := by decide
  cases bs with
  | nil => cases h
  | cons b rest =>
    dsimp only [ScanexpHasStop]
    by_cases hsign : b = 0x2b#8 ∨ b = 0x2d#8
    · simp only [hsign, ↓reduceIte]
      rcases List.mem_cons.mp h with heq | hmem
      · exfalso; rcases hsign with rfl | rfl <;> exact absurd heq (by decide)
      · exact ⟨0#8, hmem, hnotdig⟩
    · simp only [hsign, ↓reduceIte]
      exact ⟨0#8, h, hnotdig⟩

/-! ## 3. Parse-Phase Invariant & Congruence -/

/-- Number of initialized words in `st.arr` during `decfloatParseDigits`. -/
@[expose] def parseUsed (st : DecParseState) : Nat :=
  if st.j = 0 then max 1 st.k else st.k + 1

/-- Inductive invariant of `DecParseState` maintained by `decfloatParseDigits`. -/
structure ParseInv (st : DecParseState) (maxLen : Nat) : Prop where
  hlen    : st.arr.length = 2048
  hk      : st.k ≤ 2045
  hj      : st.j ≤ 8
  hkFull  : st.k = 2045 → st.j = 0
  hlEq    : st.k ≤ 2044 → st.l.toNat = 9 * st.k + st.j
  hlBd    : st.l.toNat ≤ maxLen
  hlastLo : 0 ≤ st.lastrp.toInt
  hlastHi : st.lastrp.toInt ≤ 18405
  hWords  : ∀ i < parseUsed st, (st.arr.getD i 0#32).toNat < 10 ^ 9
  hCurJ   : st.j > 0 → (st.arr.getD st.k 0#32).toNat < 10 ^ st.j
  hEmpty0 : st.k = 0 → st.j = 0 → st.arr.getD 0 0#32 = 0#32
  hNzLast : st.arr.getD 0 0#32 ≠ 0#32 → 1 ≤ st.lastrp.toInt
  hNzUsed : st.arr.getD 0 0#32 ≠ 0#32 → 0 < st.k ∨ 0 < st.j
  hPosGot : 0 < st.k → st.gotdig = true

theorem parseInv_init (arr0 : List (BitVec 32)) (hlen : arr0.length = 2048)
    (rp0 : BitVec 64) (gd gr : Bool) (c : BitVec 8) (cons maxLen : Nat) :
    ParseInv
      { arr := arr0.set 0 0#32, k := 0, j := 0, l := 0#64, rp := rp0,
        lastrp := 0#32, gotdig := gd, gotrad := gr, c := c, consumed := cons }
      maxLen := by
  have h0 : (arr0.set 0 0#32).getD 0 0#32 = 0#32 := by
    simp [List.getD, List.getElem?_set_self (by omega : 0 < arr0.length)]
  refine ⟨by simp [hlen], by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
    by simp, by simp, by dsimp only; decide, by dsimp only; decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    dsimp only [parseUsed] at hi
    simp only [↓reduceIte] at hi
    have : i = 0 := by omega
    subst this; dsimp only; rw [h0]; decide
  · intro h; dsimp only at h; omega
  · intro _ _; exact h0
  · intro h; exact absurd h0 h
  · intro h; exact absurd h0 h
  · intro h; dsimp only at h; omega

private theorem getD_set_eq (arr : List (BitVec 32)) (i : Nat) (v : BitVec 32) (hi : i < arr.length) :
    (arr.set i v).getD i 0#32 = v := by
  simp [List.getD, List.getElem?_set_self hi]

private theorem getD_set_ne (arr : List (BitVec 32)) (i j : Nat) (v : BitVec 32) (hne : i ≠ j) :
    (arr.set i v).getD j 0#32 = arr.getD j 0#32 := by
  simp [List.getD, List.getElem?_set_ne hne]

private theorem decfloatParseDigits_inv_aux (maxLen : Nat) (hMax : maxLen < 2 ^ 62) :
    ∀ (bs : List (BitVec 8)) (st : DecParseState),
      ParseInv st maxLen →
      st.l.toNat + bs.length ≤ maxLen →
      ParseInv (decfloatParseDigits st bs) maxLen := by
  intro bs
  induction bs with
  | nil => intro st hInv _; exact hInv
  | cons b rest ih =>
    intro st hInv hLen
    unfold decfloatParseDigits
    by_cases hdot : st.c = 0x2e#8
    · simp only [hdot, ↓reduceIte]
      by_cases hgr : st.gotrad
      · simp only [hgr, ↓reduceIte]; exact hInv
      · simp only [hgr, Bool.false_eq_true, ↓reduceIte]
        exact ih _ ⟨hInv.hlen, hInv.hk, hInv.hj, hInv.hkFull, hInv.hlEq, hInv.hlBd,
          hInv.hlastLo, hInv.hlastHi, hInv.hWords, hInv.hCurJ, hInv.hEmpty0,
          hInv.hNzLast, hInv.hNzUsed, hInv.hPosGot⟩ (by simp at hLen ⊢; omega)
    · simp only [hdot, ↓reduceIte]
      by_cases hdig : isAsciiDigitByte st.c
      · simp only [hdig, ↓reduceIte]
        have hdLt : (BitVec.zeroExtend 32 (st.c - 0x30#8)).toNat < 10 := by
          have h1 : (st.c - 0x30#8).toNat ≤ 9 := by
            unfold isAsciiDigitByte at hdig
            exact of_decide_eq_true hdig
          simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]; omega
        have hl' : (st.l + 1#64).toNat = st.l.toNat + 1 := by
          have := hInv.hlBd; simp at hLen; bv_omega
        by_cases hk : st.k ≤ 2044
        · simp only [hk, ↓reduceIte]
          have hlEq := hInv.hlEq hk
          have hlSmall : st.l.toNat + 1 ≤ 18405 := by have := hInv.hj; omega
          have htrInt : (BitVec.truncate 32 (st.l + 1#64)).toInt = (st.l.toNat + 1 : Int) := by
            have h1 : (BitVec.truncate 32 (st.l + 1#64)).toNat = st.l.toNat + 1 := by
              simp [BitVec.truncate, BitVec.toNat_setWidth, hl']; omega
            rw [BitVec.toInt_eq_toNat_cond, h1]; split <;> omega
          have hlastLo' : 0 ≤ (if st.c = 0x30#8 then st.lastrp else BitVec.truncate 32 (st.l + 1#64)).toInt := by
            split
            · exact hInv.hlastLo
            · omega
          have hlastHi' : (if st.c = 0x30#8 then st.lastrp else BitVec.truncate 32 (st.l + 1#64)).toInt ≤ 18405 := by
            split
            · exact hInv.hlastHi
            · omega
          by_cases hj0 : st.j = 0
          · simp only [hj0, ↓reduceIte]
            refine ih _ ?_ (by simp at hLen ⊢; omega)
            have hsetLen : (st.arr.set st.k (BitVec.zeroExtend 32 (st.c - 0x30#8))).length = 2048 := by
              simp [hInv.hlen]
            refine ⟨hsetLen, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
              fun _ => by dsimp only; simp [hl', hlEq, hj0],
              by dsimp only; simp at hLen ⊢; omega, hlastLo', hlastHi', ?_, ?_,
              by dsimp only; omega, ?_, by dsimp only; omega, fun _ => rfl⟩
            · intro i hi
              dsimp only [parseUsed] at hi
              simp only [show (1 : Nat) ≠ 0 by omega, ↓reduceIte] at hi
              by_cases hik : i = st.k
              · subst hik; dsimp only; rw [getD_set_eq _ _ _ (by have := hInv.hlen; omega)]; omega
              · dsimp only; rw [getD_set_ne _ _ _ _ (Ne.symm hik)]
                exact hInv.hWords i (by simp only [parseUsed, hj0, ↓reduceIte]; omega)
            · intro _
              dsimp only; rw [getD_set_eq _ _ _ (by have := hInv.hlen; omega)]; simpa using hdLt
            · intro hnz
              dsimp only at hnz ⊢
              by_cases hk0 : st.k = 0
              · rw [hk0, getD_set_eq _ _ _ (by have := hInv.hlen; omega)] at hnz
                have hcne : st.c ≠ 0x30#8 := by
                  intro heq; rw [heq] at hnz; exact hnz (by decide)
                simp only [hcne, ↓reduceIte]; omega
              · rw [getD_set_ne _ _ _ _ hk0] at hnz
                split
                · exact hInv.hNzLast hnz
                · omega
          · simp only [hj0, ↓reduceIte]
            have hCurLt := hInv.hCurJ (by omega)
            have hPowLe : 10 ^ st.j ≤ 10 ^ 8 := Nat.pow_le_pow_right (by omega) hInv.hj
            have hnvNat : (st.arr.getD st.k 0#32 * 10#32 + BitVec.zeroExtend 32 (st.c - 0x30#8)).toNat =
                (st.arr.getD st.k 0#32).toNat * 10 + (BitVec.zeroExtend 32 (st.c - 0x30#8)).toNat := by
              have hmul : (st.arr.getD st.k 0#32 * 10#32).toNat = (st.arr.getD st.k 0#32).toNat * 10 := by
                rw [BitVec.toNat_mul]; simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
                exact Nat.mod_eq_of_lt (by omega)
              rw [BitVec.toNat_add, hmul]
              exact Nat.mod_eq_of_lt (by omega)
            have hnvLtPow : (st.arr.getD st.k 0#32 * 10#32 + BitVec.zeroExtend 32 (st.c - 0x30#8)).toNat < 10 ^ (st.j + 1) := by
              rw [hnvNat, Nat.pow_succ]; omega
            have hnvLt1e9 : (st.arr.getD st.k 0#32 * 10#32 + BitVec.zeroExtend 32 (st.c - 0x30#8)).toNat < 10 ^ 9 := by
              have : 10 ^ (st.j + 1) ≤ 10 ^ 9 := Nat.pow_le_pow_right (by omega) (by have := hInv.hj; omega)
              omega
            have hNzLast' : (st.arr.set st.k (st.arr.getD st.k 0#32 * 10#32 + BitVec.zeroExtend 32 (st.c - 0x30#8))).getD 0 0#32 ≠ 0#32 →
                1 ≤ (if st.c = 0x30#8 then st.lastrp else BitVec.truncate 32 (st.l + 1#64)).toInt := by
              intro hnz
              by_cases hc : st.c = 0x30#8
              · simp only [hc, ↓reduceIte]
                by_cases hk0 : st.k = 0
                · rw [hk0, getD_set_eq _ _ _ (by have := hInv.hlen; omega)] at hnz
                  have holdNz : st.arr.getD 0 0#32 ≠ 0#32 := by
                    intro h0; apply hnz; rw [h0, hc]; decide
                  exact hInv.hNzLast holdNz
                · rw [getD_set_ne _ _ _ _ hk0] at hnz
                  exact hInv.hNzLast hnz
              · simp only [hc, ↓reduceIte]; omega
            by_cases hj9 : st.j + 1 = 9
            · simp only [hj9, ↓reduceIte]
              refine ih _ ?_ (by simp at hLen ⊢; omega)
              refine ⟨by simp [hInv.hlen], by dsimp only; omega, by dsimp only; omega, fun _ => rfl,
                fun _ => by dsimp only; simp [hl', hlEq]; omega, by dsimp only; simp at hLen ⊢; omega, hlastLo', hlastHi',
                ?_, by dsimp only; omega, by dsimp only; omega, hNzLast', by dsimp only; omega, fun _ => rfl⟩
              intro i hi
              dsimp only [parseUsed] at hi
              simp only [↓reduceIte] at hi
              by_cases hik : i = st.k
              · subst hik; dsimp only; rw [getD_set_eq _ _ _ (by have := hInv.hlen; omega)]; exact hnvLt1e9
              · dsimp only; rw [getD_set_ne _ _ _ _ (Ne.symm hik)]
                exact hInv.hWords i (by simp only [parseUsed, hj0, ↓reduceIte]; omega)
            · simp only [hj9, ↓reduceIte]
              refine ih _ ?_ (by simp at hLen ⊢; omega)
              refine ⟨by simp [hInv.hlen], by dsimp only; omega, by dsimp only; have := hInv.hj; omega,
                by dsimp only; omega, fun _ => by dsimp only; simp [hl', hlEq]; omega,
                by dsimp only; simp at hLen ⊢; omega, hlastLo', hlastHi',
                ?_, ?_, by dsimp only; omega, hNzLast', by dsimp only; omega, fun _ => rfl⟩
              · intro i hi
                dsimp only [parseUsed] at hi
                simp only [show st.j + 1 ≠ 0 by omega, ↓reduceIte] at hi
                by_cases hik : i = st.k
                · subst hik; dsimp only; rw [getD_set_eq _ _ _ (by have := hInv.hlen; omega)]; exact hnvLt1e9
                · dsimp only; rw [getD_set_ne _ _ _ _ (Ne.symm hik)]
                  exact hInv.hWords i (by simp only [parseUsed, hj0, ↓reduceIte]; omega)
              · intro _
                dsimp only; rw [getD_set_eq _ _ _ (by have := hInv.hlen; omega)]; exact hnvLtPow
        · simp only [hk, ↓reduceIte]
          have hk2045 : st.k = 2045 := by have := hInv.hk; omega
          have hj0 : st.j = 0 := hInv.hkFull hk2045
          by_cases hc : st.c = 0x30#8
          · simp only [hc, ↓reduceIte]
            refine ih _ ?_ (by simp at hLen ⊢; omega)
            refine ⟨hInv.hlen, hInv.hk, hInv.hj, hInv.hkFull, fun h => absurd h hk,
              by simp at hLen ⊢; omega, hInv.hlastLo, hInv.hlastHi, hInv.hWords, hInv.hCurJ,
              hInv.hEmpty0, hInv.hNzLast, hInv.hNzUsed, hInv.hPosGot⟩
          · simp only [hc, ↓reduceIte]
            refine ih _ ?_ (by simp at hLen ⊢; omega)
            have h2044 : (st.arr.getD 2044 0#32 ||| 1#32).toNat < 10 ^ 9 := by
              have hcur := hInv.hWords 2044 (by simp only [parseUsed, hk2045, hj0, ↓reduceIte]; omega)
              rw [BitVec.toNat_or]
              simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
              rw [nat_or_one_eq]; split <;> omega
            refine ⟨by simp [hInv.hlen], hInv.hk, hInv.hj, hInv.hkFull, fun h => absurd h hk,
              by dsimp only; simp at hLen ⊢; omega, by dsimp only; decide, by dsimp only; decide,
              ?_, fun h => absurd h (by dsimp only; omega), by dsimp only; omega, fun _ => by dsimp only; decide,
              by dsimp only; omega, hInv.hPosGot⟩
            intro i hi
            dsimp only [parseUsed] at hi ⊢
            by_cases hi44 : i = 2044
            · subst hi44; rw [getD_set_eq _ _ _ (by have := hInv.hlen; omega)]; exact h2044
            · rw [getD_set_ne _ _ _ _ (Ne.symm hi44)]; exact hInv.hWords i hi
      · simp only [hdig, Bool.false_eq_true, ↓reduceIte]; exact hInv

theorem decfloatParseDigits_inv {st : DecParseState} {bs : List (BitVec 8)} {maxLen : Nat}
    (hInv : ParseInv st maxLen) (hMax : maxLen < 2 ^ 62) (hLen : st.l.toNat + bs.length ≤ maxLen) :
    ParseInv (decfloatParseDigits st bs) maxLen :=
  decfloatParseDigits_inv_aux maxLen hMax bs st hInv hLen

/-- Two arrays of length 2048 agree on the prefix `[0, n)`. -/
@[expose] def PrefixAgree (n : Nat) (a b : List (BitVec 32)) : Prop :=
  a.length = 2048 ∧ b.length = 2048 ∧ ∀ i < n, a.getD i 0#32 = b.getD i 0#32

/-- Two `DecParseState`s agree on all scalar fields and on the initialized prefix of `arr`. -/
@[expose] def ParseStateAgree (s1 s2 : DecParseState) : Prop :=
  PrefixAgree (parseUsed s1) s1.arr s2.arr ∧
  s1.k = s2.k ∧ s1.j = s2.j ∧ s1.l = s2.l ∧ s1.rp = s2.rp ∧
  s1.lastrp = s2.lastrp ∧ s1.gotdig = s2.gotdig ∧ s1.gotrad = s2.gotrad ∧
  s1.c = s2.c ∧ s1.consumed = s2.consumed

theorem decfloatParseDigits_congr :
    ∀ (bs : List (BitVec 8)) (s1 s2 : DecParseState),
      ParseStateAgree s1 s2 →
      s1.k ≤ 2045 → (s1.k = 2045 → s1.j = 0) →
      ParseStateAgree (decfloatParseDigits s1 bs) (decfloatParseDigits s2 bs) := by
  intro bs
  induction bs with
  | nil => intro s1 s2 hA _ _; exact hA
  | cons b rest ih =>
    intro s1 s2 ⟨⟨hl1, hl2, hPref⟩, hk, hj, hl, hrp, hlr, hgd, hgr, hc, hcons⟩ hkBd hkFull
    unfold decfloatParseDigits
    rw [← hc, ← hgr, ← hl, ← hrp, ← hk, ← hj, ← hlr, ← hgd, ← hcons]
    by_cases hdot : s1.c = 0x2e#8
    · simp only [hdot, ↓reduceIte]
      by_cases hgrT : s1.gotrad
      · simp only [hgrT, ↓reduceIte]
        exact ⟨⟨hl1, hl2, hPref⟩, hk, hj, hl, hrp, hlr, hgd, hgr, hc, hcons⟩
      · simp only [hgrT, Bool.false_eq_true, ↓reduceIte]
        exact ih _ _ ⟨⟨hl1, hl2, hPref⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hkBd hkFull
    · simp only [hdot, ↓reduceIte]
      by_cases hdig : isAsciiDigitByte s1.c
      · simp only [hdig, ↓reduceIte]
        by_cases hk44 : s1.k ≤ 2044
        · simp only [hk44, ↓reduceIte]
          by_cases hj0 : s1.j = 0
          · simp only [hj0, ↓reduceIte]
            refine ih _ _ ?_ hkBd (by dsimp only; omega)
            refine ⟨⟨by simp [hl1], by simp [hl2], ?_⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            intro i hi
            dsimp only [parseUsed] at hi
            simp only [show (1 : Nat) ≠ 0 by omega, ↓reduceIte] at hi
            by_cases hik : i = s1.k
            · subst hik; rw [getD_set_eq _ _ _ (by omega), getD_set_eq _ _ _ (by omega)]
            · rw [getD_set_ne _ _ _ _ (Ne.symm hik), getD_set_ne _ _ _ _ (Ne.symm hik)]
              exact hPref i (by simp only [parseUsed, hj0, ↓reduceIte]; omega)
          · simp only [hj0, ↓reduceIte]
            have hEqK : s1.arr.getD s1.k 0#32 = s2.arr.getD s1.k 0#32 :=
              hPref s1.k (by simp only [parseUsed, hj0, ↓reduceIte]; omega)
            rw [← hEqK]
            by_cases hj9 : s1.j + 1 = 9
            · simp only [hj9, ↓reduceIte]
              refine ih _ _ ?_ (by dsimp only; omega) (fun _ => rfl)
              refine ⟨⟨by simp [hl1], by simp [hl2], ?_⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
              intro i hi
              dsimp only [parseUsed] at hi
              simp only [↓reduceIte] at hi
              by_cases hik : i = s1.k
              · subst hik; rw [getD_set_eq _ _ _ (by omega), getD_set_eq _ _ _ (by omega)]
              · rw [getD_set_ne _ _ _ _ (Ne.symm hik), getD_set_ne _ _ _ _ (Ne.symm hik)]
                exact hPref i (by simp only [parseUsed, hj0, ↓reduceIte]; omega)
            · simp only [hj9, ↓reduceIte]
              refine ih _ _ ?_ hkBd (by dsimp only; omega)
              refine ⟨⟨by simp [hl1], by simp [hl2], ?_⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
              intro i hi
              dsimp only [parseUsed] at hi
              simp only [show s1.j + 1 ≠ 0 by omega, ↓reduceIte] at hi
              by_cases hik : i = s1.k
              · subst hik; rw [getD_set_eq _ _ _ (by omega), getD_set_eq _ _ _ (by omega)]
              · rw [getD_set_ne _ _ _ _ (Ne.symm hik), getD_set_ne _ _ _ _ (Ne.symm hik)]
                exact hPref i (by simp only [parseUsed, hj0, ↓reduceIte]; omega)
        · simp only [hk44, ↓reduceIte]
          have hk2045 : s1.k = 2045 := by omega
          have hj0 : s1.j = 0 := hkFull hk2045
          by_cases hc0 : s1.c = 0x30#8
          · simp only [hc0, ↓reduceIte]
            exact ih _ _ ⟨⟨hl1, hl2, hPref⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hkBd hkFull
          · simp only [hc0, ↓reduceIte]
            have hEq44 : s1.arr.getD 2044 0#32 = s2.arr.getD 2044 0#32 :=
              hPref 2044 (by simp only [parseUsed, hk2045, hj0, ↓reduceIte]; omega)
            rw [← hEq44]
            refine ih _ _ ?_ hkBd hkFull
            refine ⟨⟨by simp [hl1], by simp [hl2], ?_⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            intro i hi
            by_cases hi44 : i = 2044
            · subst hi44; rw [getD_set_eq _ _ _ (by omega), getD_set_eq _ _ _ (by omega)]
            · rw [getD_set_ne _ _ _ _ (Ne.symm hi44), getD_set_ne _ _ _ _ (Ne.symm hi44)]
              exact hPref i hi
      · simp only [hdig, Bool.false_eq_true, ↓reduceIte]
        exact ⟨⟨hl1, hl2, hPref⟩, hk, hj, hl, hrp, hlr, hgd, hgr, hc, hcons⟩

/-! ## 4. Pad, Strip, & Align-9 Invariants & Congruence -/

/-- Ring-buffer agreement on `[a, z)` modulo 2048. -/
@[expose] def RingAgree (a z : Nat) (arr1 arr2 : List (BitVec 32)) : Prop :=
  arr1.length = 2048 ∧ arr2.length = 2048 ∧
  ∀ i, inRing2048 a z i → ringGet arr1 i = ringGet arr2 i

/-- Auxiliary invariant justifying musl's `x[(z=(z+1 & 2047))-1] = 0` at `+078c..+07c4`:
    whenever `z = 2047` with `< 4` active limbs at `+069c`, `arr[2047]` is already `0`. -/
@[expose] def Good2047 (arr : List (BitVec 32)) (a z : Nat) (rp : BitVec 32) : Prop :=
  (a % 2048 < 1500 ∧ a % 2048 + (rp.toInt - 36).toNat / 9 < 1500) ∨
  inRing2048 a z 2047 ∨
  arr.getD 2047 0#32 = 0#32

theorem good2047_zero_when_short {arr : List (BitVec 32)} {a : Nat}
    (hg : Good2047 arr a 2047 36#32) (hshort : (2047 + 2048 - a % 2048) % 2048 < 4) :
    arr.getD 2047 0#32 = 0#32 := by
  rcases hg with ⟨ha, _⟩ | hin | hz
  · omega
  · unfold inRing2048 at hin; omega
  · exact hz

/-- Inductive ring-buffer invariant maintained across `Align9`, `ShiftLeft`, and `ShiftRight`. -/
structure RingInv (arr : List (BitVec 32)) (a z : Nat) (rp : BitVec 32) : Prop where
  hlen   : arr.length = 2048
  ha     : a < 2048
  hz     : z < 2048
  hne    : a ≠ z
  htop   : 0 < (ringGet arr a).toNat
  hLimbs : ∀ i, inRing2048 a z i → (ringGet arr i).toNat < 2 ^ 30
  hMod9  : rp.toInt % 9 = 0
  hRpLo  : -17235 ≤ rp.toInt
  hRpHi  : rp.toInt ≤ 8518
  h2047  : Good2047 arr a z rp

theorem decfloatPadPartial_inv {st : DecParseState} {maxLen : Nat}
    (hInv : ParseInv st maxLen) (hnz : st.arr.getD 0 0#32 ≠ 0#32) :
    let (arrP, kP) := decfloatPadPartial st.arr st.k st.j
    arrP.length = 2048 ∧ 1 ≤ kP ∧ kP ≤ 2045 ∧ arrP.getD 0 0#32 ≠ 0#32 ∧
    ∀ i < kP, (arrP.getD i 0#32).toNat < 10 ^ 9 := by
  unfold decfloatPadPartial
  have hUsed := hInv.hNzUsed hnz
  by_cases hj0 : st.j = 0
  · simp only [hj0, ↓reduceIte]
    have hkPos : 1 ≤ st.k := by omega
    refine ⟨hInv.hlen, hkPos, hInv.hk, hnz, fun i hi =>
      hInv.hWords i (by simp only [parseUsed, hj0, ↓reduceIte]; omega)⟩
  · have hjLe8 : st.j ≤ 8 := hInv.hj
    simp only [hj0, hjLe8, ↓reduceIte]
    have hk44 : st.k ≤ 2044 := by
      have := hInv.hk; have := hInv.hkFull; omega
    have hCurLt := hInv.hCurJ (by omega)
    have hMulEq : (decfloatP10s (8 - st.j)).toNat = 10 ^ (9 - st.j) := by
      have : st.j = 1 ∨ st.j = 2 ∨ st.j = 3 ∨ st.j = 4 ∨ st.j = 5 ∨ st.j = 6 ∨ st.j = 7 ∨ st.j = 8 := by omega
      rcases this with h | h | h | h | h | h | h | h <;> rw [h] <;> decide
    have hProdLt : (st.arr.getD st.k 0#32).toNat * 10 ^ (9 - st.j) < 10 ^ 9 := by
      have h1 : 10 ^ st.j * 10 ^ (9 - st.j) = 10 ^ 9 := by
        rw [← Nat.pow_add, show st.j + (9 - st.j) = 9 by omega]
      calc (st.arr.getD st.k 0#32).toNat * 10 ^ (9 - st.j)
          < 10 ^ st.j * 10 ^ (9 - st.j) := Nat.mul_lt_mul_of_pos_right hCurLt (Nat.pow_pos (by omega))
        _ = 10 ^ 9 := h1
    have hProdNat : (st.arr.getD st.k 0#32 * decfloatP10s (8 - st.j)).toNat =
        (st.arr.getD st.k 0#32).toNat * 10 ^ (9 - st.j) := by
      rw [BitVec.toNat_mul, hMulEq]
      exact Nat.mod_eq_of_lt (by omega)
    refine ⟨by simp [hInv.hlen], by omega, by omega, ?_, ?_⟩
    · by_cases hk0 : st.k = 0
      · rw [hk0, getD_set_eq _ _ _ (by have := hInv.hlen; omega)]
        intro h0
        have h0' := congrArg BitVec.toNat h0
        have hProdNat0 := hProdNat; rw [hk0] at hProdNat0
        rw [hProdNat0] at h0'
        have hpos : 0 < (st.arr.getD 0 0#32).toNat :=
          Nat.pos_of_ne_zero fun h => hnz (BitVec.eq_of_toNat_eq h)
        have hpow : 0 < 10 ^ (9 - st.j) := Nat.pow_pos (by omega)
        have := Nat.mul_pos hpos hpow
        simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at h0'
        omega
      · rw [getD_set_ne _ _ _ _ hk0]; exact hnz
    · intro i hi
      by_cases hik : i = st.k
      · subst hik; rw [getD_set_eq _ _ _ (by have := hInv.hlen; omega), hProdNat]; exact hProdLt
      · rw [getD_set_ne _ _ _ _ (Ne.symm hik)]
        exact hInv.hWords i (by simp only [parseUsed, hj0, ↓reduceIte]; omega)

theorem decfloatPadPartial_congr {arr1 arr2 : List (BitVec 32)} {k j : Nat}
    (hAgree : PrefixAgree (if j = 0 then max 1 k else k + 1) arr1 arr2) (hk : k ≤ 2045)
    (hkFull : k = 2045 → j = 0) (hj : j ≤ 8) :
    let (a1, k1) := decfloatPadPartial arr1 k j
    let (a2, k2) := decfloatPadPartial arr2 k j
    k1 = k2 ∧ PrefixAgree k1 a1 a2 := by
  rcases hAgree with ⟨hl1, hl2, hPref⟩
  unfold decfloatPadPartial
  by_cases hj0 : j = 0
  · simp only [hj0, ↓reduceIte] at hPref ⊢
    refine ⟨trivial, hl1, hl2, fun i hi => hPref i (by omega)⟩
  · simp only [hj0, hj, ↓reduceIte] at hPref ⊢
    have hk44 : k ≤ 2044 := by omega
    have hEqK : arr1.getD k 0#32 = arr2.getD k 0#32 := hPref k (by omega)
    refine ⟨trivial, by simp [hl1], by simp [hl2], fun i hi => ?_⟩
    by_cases hik : i = k
    · subst hik; rw [getD_set_eq _ _ _ (by omega), getD_set_eq _ _ _ (by omega), hEqK]
    · rw [getD_set_ne _ _ _ _ (Ne.symm hik), getD_set_ne _ _ _ _ (Ne.symm hik)]
      exact hPref i (by omega)

theorem decfloatStripZeros_inv (arr : List (BitVec 32)) (k : Nat)
    (hk : 1 ≤ k) (hnz : arr.getD 0 0#32 ≠ 0#32) :
    1 ≤ decfloatStripZeros arr k ∧ decfloatStripZeros arr k ≤ k ∧
    arr.getD (decfloatStripZeros arr k - 1) 0#32 ≠ 0#32 := by
  induction k with
  | zero => omega
  | succ k ih =>
    unfold decfloatStripZeros
    by_cases h0 : arr.getD k 0#32 = 0#32
    · simp only [h0, ↓reduceIte]
      have hkPos : 1 ≤ k := by
        cases k with
        | zero => exact absurd h0 hnz
        | succ _ => omega
      have ⟨h1, h2, h3⟩ := ih hkPos
      exact ⟨h1, by omega, h3⟩
    · simp only [h0, ↓reduceIte]
      exact ⟨by omega, by omega, h0⟩

theorem decfloatStripZeros_congr (arr1 arr2 : List (BitVec 32)) (k : Nat)
    (hPref : ∀ i < k, arr1.getD i 0#32 = arr2.getD i 0#32) :
    decfloatStripZeros arr1 k = decfloatStripZeros arr2 k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold decfloatStripZeros
    rw [hPref k (by omega)]
    split
    · exact ih (fun i hi => hPref i (by omega))
    · rfl

private theorem decfloatP10s_pos_div (idx : Nat) (hidx : idx ≤ 7) :
    let p10 := decfloatP10s idx
    0 < p10.toNat ∧ p10.toNat < 10 ^ 9 ∧ 10 ^ 9 % p10.toNat = 0 ∧
    (BitVec.sdiv 1000000000#32 p10).toNat = 10 ^ 9 / p10.toNat := by
  have : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6 ∨ idx = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem decfloatAlign9Loop_inv (p10 : BitVec 32) (z : Nat)
    (hp10Pos : 0 < p10.toNat) (_hp10Lt : p10.toNat < 10 ^ 9)
    (hp10Div : 10 ^ 9 % p10.toNat = 0)
    (hmul : (BitVec.sdiv 1000000000#32 p10).toNat = 10 ^ 9 / p10.toNat)
    (hz1 : 1 ≤ z) (hzMax : z ≤ 2045) :
    ∀ (rem : Nat) (arr : List (BitVec 32)) (idx a : Nat) (rp carry : BitVec 32),
      z - idx = rem →
      arr.length = 2048 →
      a ≤ idx → idx ≤ z →
      (a = 0 ∨ a = 1) →
      (a = idx → carry = 0#32 → idx = 0 ∧ arr.getD 0 0#32 ≠ 0#32) →
      (a < idx → 0 < (arr.getD a 0#32).toNat) →
      (∀ i, a ≤ i → i < z → (arr.getD i 0#32).toNat < 10 ^ 9) →
      carry.toNat < 10 ^ 9 →
      carry.toNat % (10 ^ 9 / p10.toNat) = 0 →
      (a = idx → carry ≠ 0#32 → 0 < carry.toNat) →
      -17226 - 9 * (a : Int) ≤ rp.toInt → rp.toInt ≤ 8500 - 9 * (a : Int) →
      let (arr', a', z', rp') := decfloatAlign9Loop arr p10 z idx a rp carry
      arr'.length = 2048 ∧ (a' = 0 ∨ a' = 1) ∧ a' < z' ∧ z' ≤ z + 1 ∧
      0 < (arr'.getD a' 0#32).toNat ∧
      (∀ i, a' ≤ i → i < z' → (arr'.getD i 0#32).toNat < 10 ^ 9) ∧
      -17235 ≤ rp'.toInt ∧ rp'.toInt ≤ 8500 ∧
      rp'.toInt = rp.toInt - 9 * ((a' : Int) - (a : Int)) := by
  intro rem
  induction rem with
  | zero =>
    intro arr idx a rp carry hRem hlen haLe hidxLe ha01 haEq0 haLt hLimbs hCarryLt _ hCarryNz hRpLo hRpHi
    have hidxEq : idx = z := by omega
    unfold decfloatAlign9Loop
    simp only [show ¬ (idx < z) by omega, ↓reduceIte]
    by_cases hc0 : carry = 0#32
    · simp only [hc0, ↓reduceIte]
      have haLtZ : a < z := by
        exact Classical.byContradiction fun hge => by
          have haEqIdx : a = idx := by omega
          have ⟨h0, _⟩ := haEq0 haEqIdx hc0
          omega
      refine ⟨hlen, ha01, haLtZ, by omega, haLt (by omega), hLimbs, by omega, by omega, by omega⟩
    · simp only [hc0, ↓reduceIte]
      have hCarryPos : 0 < carry.toNat := Nat.pos_of_ne_zero fun h0 => hc0 (BitVec.eq_of_toNat_eq h0)
      refine ⟨by simp [hlen], ha01, by omega, by omega, ?_, ?_, by omega, by omega, by omega⟩
      · by_cases haz : a = z
        · subst haz; rw [getD_set_eq _ _ _ (by omega)]; exact hCarryPos
        · rw [getD_set_ne _ _ _ _ (Ne.symm haz)]; exact haLt (by omega)
      · intro i hi1 hi2
        by_cases hiz : i = z
        · subst hiz; rw [getD_set_eq _ _ _ (by omega)]; exact hCarryLt
        · rw [getD_set_ne _ _ _ _ (Ne.symm hiz)]; exact hLimbs i hi1 (by omega)
  | succ rem ih =>
    intro arr idx a rp carry hRem hlen haLe hidxLe ha01 haEq0 haLt hLimbs hCarryLt hCarryMod hCarryNz hRpLo hRpHi
    have hidxLt : idx < z := by omega
    unfold decfloatAlign9Loop
    simp only [hidxLt, ↓reduceIte]
    let cur := arr.getD idx 0#32
    let mul := BitVec.sdiv 1000000000#32 p10
    let q := BitVec.udiv cur p10
    let r := cur - q * p10
    let nv := q + carry
    let carry' := mul * r
    have hCurLt : cur.toNat < 10 ^ 9 := hLimbs idx haLe hidxLt
    have hqNat : q.toNat = cur.toNat / p10.toNat := by simp [q, BitVec.toNat_udiv]
    have hqLt : q.toNat < 10 ^ 9 / p10.toNat := by
      have : cur.toNat < (10 ^ 9 / p10.toNat) * p10.toNat := by
        rw [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hp10Div)]; exact hCurLt
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact this)
    have hrNat : r.toNat = cur.toNat % p10.toNat := by
      have hqp : (q * p10).toNat = q.toNat * p10.toNat := by
        rw [BitVec.toNat_mul]; exact Nat.mod_eq_of_lt (by
          have := Nat.div_mul_le_self cur.toNat p10.toNat; rw [hqNat]; omega)
      have hle : q.toNat * p10.toNat ≤ cur.toNat := by
        rw [hqNat]; exact Nat.div_mul_le_self cur.toNat p10.toNat
      have hsub : r.toNat = cur.toNat - q.toNat * p10.toNat := by
        dsimp only [r]; rw [BitVec.toNat_sub, hqp]
        have : cur.toNat < 2 ^ 32 := by omega
        omega
      rw [hsub, hqNat, Nat.mul_comm (cur.toNat / p10.toNat) p10.toNat]
      have := Nat.div_add_mod cur.toNat p10.toNat
      omega
    have hrLt : r.toNat < p10.toNat := by rw [hrNat]; exact Nat.mod_lt _ hp10Pos
    have hMulEq : mul.toNat = 10 ^ 9 / p10.toNat := hmul
    have hMulP10 : mul.toNat * p10.toNat = 10 ^ 9 := by
      rw [hMulEq]; exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hp10Div)
    have hCarry'Nat : carry'.toNat = mul.toNat * r.toNat := by
      dsimp only [carry']; rw [BitVec.toNat_mul]
      have : mul.toNat * r.toNat < 10 ^ 9 := by
        calc mul.toNat * r.toNat < mul.toNat * p10.toNat :=
              Nat.mul_lt_mul_of_pos_left hrLt (by omega)
          _ = 10 ^ 9 := hMulP10
      exact Nat.mod_eq_of_lt (by omega)
    have hCarry'Lt : carry'.toNat < 10 ^ 9 := by
      rw [hCarry'Nat]
      calc mul.toNat * r.toNat < mul.toNat * p10.toNat :=
            Nat.mul_lt_mul_of_pos_left hrLt (by omega)
        _ = 10 ^ 9 := hMulP10
    have hCarry'Mod : carry'.toNat % (10 ^ 9 / p10.toNat) = 0 := by
      rw [hCarry'Nat, hMulEq, Nat.mul_mod_right]
    have hqLt1e9 : q.toNat < 10 ^ 9 := Nat.lt_of_lt_of_le hqLt (Nat.div_le_self _ _)
    have hnvNat : nv.toNat = q.toNat + carry.toNat := by
      dsimp only [nv]; rw [BitVec.toNat_add]
      exact Nat.mod_eq_of_lt (by omega)
    have hnvLt : nv.toNat < 10 ^ 9 := by
      -- Since `carry.toNat` is a multiple of `mul.toNat` and `< 10^9`, `carry.toNat ≤ 10^9 - mul.toNat`
      have hdiv := Nat.dvd_of_mod_eq_zero hCarryMod
      rcases hdiv with ⟨k, hk⟩
      have hkLt : k < p10.toNat := Classical.byContradiction fun hge => by
        have hge' : p10.toNat ≤ k := by omega
        have : (10 ^ 9 / p10.toNat) * p10.toNat ≤ (10 ^ 9 / p10.toNat) * k :=
          Nat.mul_le_mul_left _ hge'
        rw [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hp10Div)] at this
        omega
      have hCMax : carry.toNat + 10 ^ 9 / p10.toNat ≤ 10 ^ 9 := by
        have h1 : (10 ^ 9 / p10.toNat) * (k + 1) ≤ (10 ^ 9 / p10.toNat) * p10.toNat :=
          Nat.mul_le_mul_left _ (by omega)
        rw [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hp10Div), Nat.mul_add, Nat.mul_one] at h1
        rw [hk]; exact h1
      omega
    split
    · rename_i hAdv0
      have hAdv : nv = 0#32 ∧ idx = a := hAdv0
      rcases hAdv with ⟨hnv0, hidxEqA⟩
      have hCarry0 : carry = 0#32 := by
        have h1 := congrArg BitVec.toNat hnv0
        rw [hnvNat] at h1
        exact BitVec.eq_of_toNat_eq (by simp at h1 ⊢; omega)
      have ⟨hIdx0, hCurNz⟩ := haEq0 hidxEqA.symm hCarry0
      have ha0 : a = 0 := by omega
      have hq0 : q.toNat = 0 := by
        have h1 := congrArg BitVec.toNat hnv0
        rw [hnvNat] at h1; simp at h1; omega
      have hrPos : 0 < r.toNat := by
        rw [hrNat]
        have hcur0 : cur = arr.getD 0 0#32 := by dsimp only [cur]; rw [hIdx0]
        have : cur.toNat ≠ 0 := fun hc =>
          hCurNz (by rw [← hcur0]; exact BitVec.eq_of_toNat_eq hc)
        have hdiv0 : cur.toNat / p10.toNat = 0 := by rw [← hqNat]; exact hq0
        have := Nat.div_add_mod cur.toNat p10.toNat
        rw [hdiv0, Nat.mul_zero, Nat.zero_add] at this
        omega
      have hCarry'Pos : 0 < carry'.toNat := by
        rw [hCarry'Nat]; exact Nat.mul_pos (by omega) hrPos
      have hrp9 : (rp - 9#32).toInt = rp.toInt - 9 := by
        rw [BitVec.toInt_sub]; have : (9#32 : BitVec 32).toInt = 9 := by decide
        rw [this, Int.bmod_eq_of_le (by omega) (by omega)]
      have hRes := ih (arr.set idx nv) (idx + 1) ((a + 1) % 2048) (rp - 9#32) carry'
        (by omega) (by simp [hlen]) (by omega) (by omega) (Or.inr (by omega))
        (fun _ hc => absurd hc (fun hc0 => by have := congrArg BitVec.toNat hc0; simp at this; omega))
        (by omega)
        (fun i hi1 hi2 => by
          rw [getD_set_ne _ _ _ _ (by omega)]
          exact hLimbs i (by omega) hi2)
        hCarry'Lt hCarry'Mod (fun _ _ => hCarry'Pos)
        (by rw [hrp9]; omega) (by rw [hrp9]; omega)
      have ha'Eq : ((a + 1) % 2048 : Nat) = 1 := by omega
      rw [ha'Eq] at hRes ⊢
      rcases hL : decfloatAlign9Loop (arr.set idx nv) p10 z (idx + 1) 1 (rp - 9#32) carry' with ⟨aF, aaF, zF, rpF⟩
      rw [hL] at hRes
      rcases hRes with ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩
      exact ⟨r1, r2, r3, r4, r5, r6, r7, r8, by dsimp only; rw [hrp9] at r9; rw [ha0]; omega⟩
    · rename_i hAdv0
      have hAdv : ¬ (nv = 0#32 ∧ idx = a) := hAdv0
      have haLtNext : a < idx + 1 := by omega
      have hRes := ih (arr.set idx nv) (idx + 1) a rp carry'
        (by omega) (by simp [hlen]) (by omega) (by omega) ha01
        (by omega)
        (fun _ => by
          by_cases hia : idx = a
          · subst hia
            rw [getD_set_eq _ _ _ (by omega)]
            have hnvNz : nv ≠ 0#32 := fun h0 => hAdv ⟨h0, rfl⟩
            exact Nat.pos_of_ne_zero fun hc => hnvNz (BitVec.eq_of_toNat_eq hc)
          · rw [getD_set_ne _ _ _ _ hia]
            exact haLt (by omega))
        (fun i hi1 hi2 => by
          by_cases hii : i = idx
          · subst hii; rw [getD_set_eq _ _ _ (by omega)]; exact hnvLt
          · rw [getD_set_ne _ _ _ _ (Ne.symm hii)]; exact hLimbs i hi1 hi2)
        hCarry'Lt hCarry'Mod (by omega) hRpLo hRpHi
      exact hRes

theorem decfloatAlign9_inv (arr : List (BitVec 32)) (z : Nat) (rp : BitVec 32)
    (hlen : arr.length = 2048) (hz1 : 1 ≤ z) (hzMax : z ≤ 2045)
    (hnz : arr.getD 0 0#32 ≠ 0#32)
    (hLimbs : ∀ i < z, (arr.getD i 0#32).toNat < 10 ^ 9)
    (hRpLo : -17226 ≤ rp.toInt) (hRpHi : rp.toInt ≤ 8500) :
    let (arrA, aA, zA, rpA) := decfloatAlign9 arr z rp
    RingInv arrA aA zA rpA ∧ rpA.toInt ≤ 8509 := by
  unfold decfloatAlign9
  by_cases hrem : rp.toInt.tmod 9 = 0
  · simp only [hrem, ↓reduceIte]
    have hMod : rp.toInt % 9 = 0 := by
      simp only [Int.tmod_eq_emod, Int.dvd_iff_emod_eq_zero, show (9 : Int).natAbs = 9 from rfl] at hrem
      split at hrem <;> omega
    have h0Pos : 0 < (ringGet arr 0).toNat := by
      simp only [ringGet, Nat.zero_mod]
      exact Nat.pos_of_ne_zero fun hc => hnz (BitVec.eq_of_toNat_eq hc)
    refine ⟨⟨hlen, by omega, by omega, by omega, h0Pos, ?_, hMod, by omega, by omega,
      Or.inl ⟨by omega, by omega⟩⟩, by omega⟩
    intro i hin
    unfold inRing2048 at hin
    simp only [Nat.zero_mod, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hin.1,
      Nat.mod_eq_of_lt (by omega : z < 2048)] at hin
    simp only [ringGet, Nat.mod_eq_of_lt hin.1]
    have := hLimbs i hin.2; omega
  · simp only [hrem, ↓reduceIte]
    let remSigned := rp.toInt.tmod 9
    let remAdj : Int := if rp.toInt < 0 then remSigned + 9 else remSigned
    have hRemSigned : remSigned = rp.toInt % 9 - if 0 ≤ rp.toInt ∨ rp.toInt % 9 = 0 then 0 else 9 := by
      dsimp only [remSigned]
      simp only [Int.tmod_eq_emod, Int.dvd_iff_emod_eq_zero]
      split <;> rfl
    have hModNz : rp.toInt % 9 ≠ 0 := by
      intro h0; apply hrem
      rw [Int.tmod_eq_emod]
      simp [Int.dvd_iff_emod_eq_zero, h0]
    have hRemBd : 1 ≤ remAdj ∧ remAdj ≤ 8 := by
      dsimp only [remAdj]; rw [hRemSigned]; split <;> (split <;> omega)
    have hRemMod : remAdj = rp.toInt % 9 := by
      dsimp only [remAdj]; rw [hRemSigned]; split <;> (split <;> omega)
    have hIdxBd : (8 - remAdj).toNat ≤ 7 := by omega
    have ⟨hpPos, hpLt, hpDiv, hpMul⟩ := decfloatP10s_pos_div (8 - remAdj).toNat hIdxBd
    have hLoop := decfloatAlign9Loop_inv (decfloatP10s (8 - remAdj).toNat) z
      hpPos hpLt hpDiv hpMul hz1 hzMax z arr 0 0 rp 0#32
      (by omega) hlen (by omega) (by omega) (Or.inl rfl)
      (fun _ _ => ⟨rfl, hnz⟩) (by omega) (fun i _ hi => hLimbs i hi)
      (by decide) (by simp) (fun _ hc => absurd rfl hc) (by simp; omega) (by simp; omega)
    rcases hLoopEq : decfloatAlign9Loop arr (decfloatP10s (8 - remAdj).toNat) z 0 0 rp 0#32 with ⟨arr', a', z', rp'⟩
    rw [hLoopEq] at hLoop
    rcases hLoop with ⟨hlen', ha01, haLtZ, hzLe, htop', hLimbs', hRpLo', hRpHi', hRpEq'⟩
    have hRpFin : (rp' - BitVec.ofInt 32 remAdj + 9#32).toInt = rp'.toInt - remAdj + 9 := by
      have hRemInt : (BitVec.ofInt 32 remAdj).toInt = remAdj := by
        rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
      have h1 : (rp' - BitVec.ofInt 32 remAdj).toInt = rp'.toInt - remAdj := by
        rw [BitVec.toInt_sub, hRemInt, Int.bmod_eq_of_le (by omega) (by omega)]
      rw [BitVec.toInt_add, h1]
      have : (9#32 : BitVec 32).toInt = 9 := by decide
      rw [this, Int.bmod_eq_of_le (by omega) (by omega)]
    have hModFin : (rp' - BitVec.ofInt 32 remAdj + 9#32).toInt % 9 = 0 := by
      rw [hRpFin, hRpEq', hRemMod]; omega
    have haMod' : a' % 2048 = a' := Nat.mod_eq_of_lt (by omega)
    dsimp only
    refine ⟨⟨hlen', by omega, by omega, by omega, ?_, ?_, hModFin, by rw [hRpFin]; omega, by rw [hRpFin]; omega,
      Or.inl ⟨by rw [haMod']; omega, by rw [haMod', hRpFin]; omega⟩⟩, by rw [hRpFin]; omega⟩
    · simp only [ringGet, haMod']; exact htop'
    · intro i hin
      unfold inRing2048 at hin
      have hiMod : i % 2048 = i := Nat.mod_eq_of_lt hin.1
      have hRange : a' ≤ i ∧ i < z' := by
        rw [haMod'] at hin
        omega
      simp only [ringGet, hiMod]
      have := hLimbs' i hRange.1 hRange.2; omega

theorem decfloatAlign9Loop_congr (p10 : BitVec 32) (z : Nat) (hz : z ≤ 2045) :
    ∀ (rem : Nat) (arr1 arr2 : List (BitVec 32)) (idx a : Nat) (rp carry : BitVec 32),
      z - idx = rem →
      PrefixAgree z arr1 arr2 →
      a ≤ idx → idx ≤ z →
      let (a1', aa1, z1', rp1') := decfloatAlign9Loop arr1 p10 z idx a rp carry
      let (a2', aa2, z2', rp2') := decfloatAlign9Loop arr2 p10 z idx a rp carry
      aa1 = aa2 ∧ z1' = z2' ∧ rp1' = rp2' ∧ PrefixAgree z1' a1' a2' := by
  intro rem
  induction rem with
  | zero =>
    intro arr1 arr2 idx a rp carry hRem ⟨hl1, hl2, hPref⟩ _ hidxLe
    unfold decfloatAlign9Loop
    simp only [show ¬ (idx < z) by omega, ↓reduceIte]
    by_cases hc : carry = 0#32
    · simp only [hc, ↓reduceIte]; exact ⟨trivial, trivial, trivial, hl1, hl2, hPref⟩
    · simp only [hc, ↓reduceIte]
      refine ⟨trivial, trivial, trivial, by simp [hl1], by simp [hl2], fun i hi => ?_⟩
      by_cases hiz : i = z
      · subst hiz; rw [getD_set_eq _ _ _ (by omega), getD_set_eq _ _ _ (by omega)]
      · rw [getD_set_ne _ _ _ _ (Ne.symm hiz), getD_set_ne _ _ _ _ (Ne.symm hiz)]
        exact hPref i (by omega)
  | succ rem ih =>
    intro arr1 arr2 idx a rp carry hRem ⟨hl1, hl2, hPref⟩ haLe hidxLe
    have hidxLt : idx < z := by omega
    unfold decfloatAlign9Loop
    simp only [hidxLt, ↓reduceIte]
    rw [← hPref idx hidxLt]
    refine ih _ _ (idx + 1) _ _ _ (by omega) ?_ (by split <;> omega) (by omega)
    refine ⟨by simp [hl1], by simp [hl2], fun i hi => ?_⟩
    by_cases hii : i = idx
    · subst hii; rw [getD_set_eq _ _ _ (by omega), getD_set_eq _ _ _ (by omega)]
    · rw [getD_set_ne _ _ _ _ (Ne.symm hii), getD_set_ne _ _ _ _ (Ne.symm hii)]
      exact hPref i hi

theorem decfloatAlign9_congr (arr1 arr2 : List (BitVec 32)) (z : Nat) (rp : BitVec 32)
    (hz : z ≤ 2045) (hPref : PrefixAgree z arr1 arr2) :
    let (a1', aa1, z1', rp1') := decfloatAlign9 arr1 z rp
    let (a2', aa2, z2', rp2') := decfloatAlign9 arr2 z rp
    aa1 = aa2 ∧ z1' = z2' ∧ rp1' = rp2' ∧
    (aa1 < 2048 → z1' < 2048 → aa1 ≤ z1' → RingAgree aa1 z1' a1' a2') := by
  unfold decfloatAlign9
  by_cases hrem : rp.toInt.tmod 9 = 0
  · simp only [hrem, ↓reduceIte]
    refine ⟨trivial, trivial, trivial, fun _ hz' _ => ⟨hPref.1, hPref.2.1, fun i hin => ?_⟩⟩
    unfold inRing2048 at hin
    rw [Nat.zero_mod] at hin
    simp only [ringGet, Nat.mod_eq_of_lt hin.1]
    exact hPref.2.2 i (by omega)
  · simp only [hrem, ↓reduceIte]
    have hLoop := decfloatAlign9Loop_congr
      (decfloatP10s (8 - if rp.toInt < 0 then rp.toInt.tmod 9 + 9 else rp.toInt.tmod 9).toNat)
      z hz z arr1 arr2 0 0 rp 0#32 (by omega) hPref (by omega) (by omega)
    rcases hL1 : decfloatAlign9Loop arr1 _ z 0 0 rp 0#32 with ⟨a1', aa1, z1', rp1'⟩
    rcases hL2 : decfloatAlign9Loop arr2 _ z 0 0 rp 0#32 with ⟨a2', aa2, z2', rp2'⟩
    rw [hL1, hL2] at hLoop
    rcases hLoop with ⟨rfl, rfl, rfl, hl1, hl2, hP'⟩
    refine ⟨rfl, rfl, rfl, fun ha hz' hale => ⟨hl1, hl2, fun i hin => ?_⟩⟩
    unfold inRing2048 at hin
    dsimp only at ha hz' hale hin ⊢
    rw [Nat.mod_eq_of_lt ha] at hin
    simp only [ringGet, Nat.mod_eq_of_lt hin.1]
    exact hP' i (by omega)

end

end VerifiedLibraries.MuslRust
