/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Upper
public import ProofLib.Core.V4.Tactics
public import VerifiedLibraries.RustStd.Proofs.CcTable
public import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
public import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltBase
public import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltV4
public import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltV4Ops
public import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltLeftShiftV4

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.RustStd.Pure.Float
open VerifiedLibraries.RustStd.Pure.Float.Dec2Flt

/-! ## Rodata Table Certificates & Pure Arithmetic Helpers for `DecimalSeq::left_shift` -/

set_option maxRecDepth 20000 in
private theorem leftShiftOffs270_len : leftShiftOffs270Atom.bytes.length = 130 := rfl

private theorem leftShiftOffs270_slice_fin :
    ∀ k : Fin 61,
      (leftShiftOffs270Atom.bytes.drop (2 * (k.val + 1))).take 2 =
        leBytes16 (leftShiftOff (k.val + 1)) := by
  decide +kernel

private theorem leftShiftOffs270_slice {s : Nat} (hs1 : 1 ≤ s) (hs61 : s ≤ 61) :
    (leftShiftOffs270Atom.bytes.drop (2 * s)).take 2 = leBytes16 (leftShiftOff s) := by
  simpa [show s - 1 + 1 = s by omega] using leftShiftOffs270_slice_fin ⟨s - 1, by omega⟩

private theorem leftShiftStart_mono_succ {s : Nat} (hs : s ≤ 60) :
    leftShiftStart s ≤ leftShiftStart (s + 1) := by
  cases s with
  | zero => exact Nat.zero_le _
  | succ k =>
    have hspan := leftShift_span_len (s := k + 1) (by omega) hs
    have h0 := leftShiftOff_lo11 (s := k + 1) (by omega) (by omega)
    have h1 := leftShiftOff_lo11 (s := k + 1 + 1) (by omega) (by omega)
    rw [h0, h1] at hspan
    have hpos : 0 < (base10Digits (5 ^ (k + 1))).length := by rw [base10Digits_length]; omega
    omega

private theorem leftShiftStart_le_1308 {s : Nat} (hs : s ≤ 61) : leftShiftStart s ≤ 1308 := by
  suffices h : ∀ d, leftShiftStart (61 - d) ≤ 1308 by
    simpa [show 61 - (61 - s) = s by omega] using h (61 - s)
  intro d
  induction d with
  | zero => rw [Nat.sub_zero, leftShiftStart_61]; exact Nat.le_refl _
  | succ d ih =>
    by_cases hd : d < 61
    · have hstep := leftShiftStart_mono_succ (s := 61 - (d + 1)) (by omega)
      rw [show 61 - (d + 1) + 1 = 61 - d by omega] at hstep
      exact Nat.le_trans hstep ih
    · rw [show 61 - (d + 1) = 0 by omega]; decide

set_option maxRecDepth 20000 in
private theorem leftShiftDigits271_len : leftShiftDigits271Atom.bytes.length = 1308 := rfl

private def checkPrefix : List (BitVec 8) → List (BitVec 8) → Option (List (BitVec 8))
  | [], bs => some bs
  | d :: ds, b :: bs => if d == b then checkPrefix ds bs else none
  | _ :: _, [] => none

private theorem checkPrefix_eq_some {pre bs rest : List (BitVec 8)}
    (h : checkPrefix pre bs = some rest) : bs = pre ++ rest := by
  induction pre generalizing bs with
  | nil => simp [checkPrefix] at h; exact h
  | cons d ds ih =>
    cases bs with
    | nil => simp [checkPrefix] at h
    | cons b bs' =>
      simp only [checkPrefix] at h
      split at h
      · next hdb => rw [beq_iff_eq.mp hdb, ih h]; rfl
      · cases h

private def checkLeftShiftDigitsWalk : Nat → Nat → List (BitVec 8) → Bool
  | 0, _, _ => true
  | rem + 1, p5, bs =>
    match checkPrefix ((base10Digits p5).map (BitVec.ofNat 8)) bs with
    | some rest => checkLeftShiftDigitsWalk rem (p5 * 5) rest
    | none => false

private theorem checkLeftShiftDigitsWalk_ok :
    checkLeftShiftDigitsWalk 60 5 leftShiftDigits271Atom.bytes = true := by
  decide +kernel

private theorem checkLeftShiftDigitsWalk_sound (rem : Nat) :
    ∀ (s k : Nat) (bs : List (BitVec 8)),
      1 ≤ s → s + rem ≤ 61 → k < rem →
      checkLeftShiftDigitsWalk rem (5 ^ s) bs = true →
      (bs.drop (leftShiftStart (s + k) - leftShiftStart s)).take (base10Digits (5 ^ (s + k))).length =
        leftShiftDigitsFor (s + k) := by
  induction rem with
  | zero => intro _ _ _ _ _ hk; exact absurd hk (Nat.not_lt_zero _)
  | succ rem' ih =>
    intro s k bs hs1 hsr hk hchk
    dsimp only [checkLeftShiftDigitsWalk] at hchk
    cases hpre : checkPrefix ((base10Digits (5 ^ s)).map (BitVec.ofNat 8)) bs with
    | none => rw [hpre] at hchk; cases hchk
    | some rest =>
      rw [hpre] at hchk
      have hbs : bs = leftShiftDigitsFor s ++ rest := checkPrefix_eq_some hpre
      rcases k with _ | k'
      · simp only [Nat.add_zero, Nat.sub_self, List.drop_zero, hbs]
        have hlen : (leftShiftDigitsFor s).length = (base10Digits (5 ^ s)).length := by
          simp [leftShiftDigitsFor]
        rw [← hlen, List.take_left]
      · have hspan := leftShift_span_len (s := s) hs1 (by omega)
        have h0 := leftShiftOff_lo11 hs1 (by omega)
        have h1 := leftShiftOff_lo11 (s := s + 1) (by omega) (by omega)
        rw [h0, h1] at hspan
        have hmono0 : leftShiftStart s ≤ leftShiftStart (s + 1) := leftShiftStart_mono_succ (by omega)
        have hmono1 : leftShiftStart (s + 1) ≤ leftShiftStart (s + (k' + 1)) := by
          clear hchk hpre hbs hspan h0 h1 hmono0 ih
          induction k' with
          | zero => exact Nat.le_refl _
          | succ m ihm => exact Nat.le_trans (ihm (by omega)) (leftShiftStart_mono_succ (by omega))
        have hdiff : leftShiftStart (s + (k' + 1)) - leftShiftStart s =
            (leftShiftDigitsFor s).length + (leftShiftStart ((s + 1) + k') - leftShiftStart (s + 1)) := by
          have hlen : (leftShiftDigitsFor s).length = (base10Digits (5 ^ s)).length := by
            simp [leftShiftDigitsFor]
          rw [show (s + 1) + k' = s + (k' + 1) by omega]; omega
        rw [hdiff, hbs, ← List.drop_drop, List.drop_left, show s + (k' + 1) = (s + 1) + k' by omega]
        rw [← Nat.pow_succ] at hchk
        exact ih (s + 1) k' rest (by omega) (by omega) (by omega) hchk

private theorem leftShiftDigits271_getD {s i : Nat} (hs1 : 1 ≤ s) (hs60 : s ≤ 60)
    (hi : i < (base10Digits (5 ^ s)).length) :
    leftShiftDigits271Atom.bytes.getD (leftShiftStart s + i) 0#8 =
      BitVec.ofNat 8 ((base10Digits (5 ^ s)).getD i 0) := by
  have hslice :
      (leftShiftDigits271Atom.bytes.drop (leftShiftStart s)).take (base10Digits (5 ^ s)).length =
      leftShiftDigitsFor s := by
    have h := checkLeftShiftDigitsWalk_sound 60 1 (s - 1) leftShiftDigits271Atom.bytes
      (by omega) (by omega) (by omega) checkLeftShiftDigitsWalk_ok
    have hs_eq : 1 + (s - 1) = s := by omega
    have h0 : leftShiftStart 1 = 0 := rfl
    rw [hs_eq, h0, Nat.sub_zero] at h
    exact h
  have h1 :
      ((leftShiftDigits271Atom.bytes.drop (leftShiftStart s)).take (base10Digits (5 ^ s)).length)[i]? =
      (leftShiftDigitsFor s)[i]? := by rw [hslice]
  rw [List.getElem?_take_of_lt hi, List.getElem?_drop] at h1
  unfold leftShiftDigitsFor at h1
  rw [List.getElem?_map] at h1
  simp only [List.getD_eq_getElem?_getD, h1, List.getElem?_eq_getElem hi,
    Option.map_some, Option.getD_some]

private theorem bv64_and_63_of_lt64 {s : Nat} (hs : s < 64) :
    (BitVec.ofNat 64 s &&& 0x3f#64) = BitVec.ofNat 64 s := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : s < 2 ^ 64)]
  change (s &&& 63) = s
  have h63 : (63 : Nat) = 2 ^ 6 - 1 := rfl
  rw [h63, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hs]

private theorem zext16_and_0x7ff {v : BitVec 16} :
    (BitVec.zeroExtend 64 v &&& 0x7ff#64) = BitVec.ofNat 64 (v &&& 0x7ff#16).toNat := by
  apply BitVec.eq_of_toNat_eq
  have hv := v.isLt
  simp only [BitVec.toNat_and, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  change (v.toNat % 18446744073709551616 &&& 2047) = (v.toNat &&& 2047) % 18446744073709551616
  rw [Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_right (by decide))]

private theorem zext16_lsr_11 {v : BitVec 16} :
    (BitVec.zeroExtend 64 v >>> ((11#64 : BitVec 64).toNat % 64)) = BitVec.ofNat 64 (v >>> 11).toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by omega : v.toNat < 2 ^ 64), BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
  change v.toNat >>> 11 = (v.toNat >>> 11) % 2 ^ 64
  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) (by omega : v.toNat < 2 ^ 64))]

private theorem stepper_umulh_magic10_lsr3 (x : BitVec 64) :
    BitVec.truncate 64
      ((BitVec.zeroExtend 128 x * (0xcccccccccccccccd#64 : BitVec 64).zeroExtend 128) >>> 64) >>>
        ((3#64 : BitVec 64).toNat % 64) =
    BitVec.ofNat 64 (x.toNat / 10) := by
  have h1 :
      BitVec.truncate 64
        ((BitVec.zeroExtend 128 x * (0xcccccccccccccccd#64 : BitVec 64).zeroExtend 128) >>> 64) =
      BitVec.ofNat 64 ((x.toNat * 14757395258967641293) / 2 ^ 64) := by
    apply BitVec.eq_of_toNat_eq
    have hx : x.toNat < 18446744073709551616 := x.isLt
    have hzext : (BitVec.zeroExtend 128 x).toNat = x.toNat := by
      rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth_of_le (by decide)]
    have hc_toNat : ((0xcccccccccccccccd#64 : BitVec 64).zeroExtend 128).toNat = 14757395258967641293 := by decide
    have hmul_lt : x.toNat * 14757395258967641293 < 2 ^ 128 := by
      have hpow : (2 ^ 64 : Nat) * 2 ^ 64 = 2 ^ 128 := by rw [← Nat.pow_add]
      rw [← hpow]
      exact Nat.mul_lt_mul'' x.isLt (show 14757395258967641293 < 18446744073709551616 by omega)
    rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
        Nat.shiftRight_eq_div_pow, BitVec.toNat_mul, hzext, hc_toNat,
        Nat.mod_eq_of_lt hmul_lt, BitVec.toNat_ofNat]
  rw [h1]
  exact umulh_magic10_lsr3 x

private theorem bv64_madd_neg10_mod {v : Nat} (hv : v < 2 ^ 64) :
    BitVec.ofNat 64 v + BitVec.ofNat 64 (v / 10) * 0xfffffffffffffff6#64 =
      BitVec.ofNat 64 (v % 10) := by
  have hneg : (0xfffffffffffffff6#64 : BitVec 64) = -(BitVec.ofNat 64 10) := by decide
  rw [hneg, BitVec.mul_neg, ← BitVec.ofNat_mul, ← BitVec.sub_eq_add_neg]
  apply BitVec.eq_of_toNat_eq
  have hle : (v / 10) * 10 ≤ v := by have := Nat.div_add_mod v 10; omega
  rw [BitVec.toNat_sub_of_le]
  · rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have := Nat.div_add_mod v 10; omega
  · rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hv]
    exact hle

private theorem bv64_lsl_of_lt {a s : Nat} (ha : a * 2 ^ s < 2 ^ 64) (hs : s < 64) :
    (BitVec.ofNat 64 a <<< ((BitVec.ofNat 64 s).toNat % 64)) = BitVec.ofNat 64 (a * 2 ^ s) := by
  have ha0 : a < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right a (Nat.pow_pos (by decide))) ha
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ha0, Nat.mod_eq_of_lt (by omega : s < 2 ^ 64), Nat.mod_eq_of_lt hs,
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt ha]

private theorem bv64_sub1_of_pos {n : Nat} (hpos : 1 ≤ n) (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n - 1#64 = BitVec.ofNat 64 (n - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le]
  · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : n - 1 < 2 ^ 64)]
  · simp only [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; exact hpos

private theorem bv64_add_sub1_7 (ptr : BitVec 64) (w : Nat) (hw : 1 ≤ w) (hw_le : w ≤ 768) :
    ptr + BitVec.ofNat 64 w + 7#64 = ptr + 8#64 + BitVec.ofNat 64 (w - 1) := by
  rw [BitVec.add_assoc, BitVec.add_assoc]
  refine congrArg (ptr + ·) ?_
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : w < 2 ^ 64), Nat.mod_eq_of_lt (by omega : w - 1 < 2 ^ 64)]
  omega

private theorem bv64_add7_add1_eq (ptr : BitVec 64) (i : Nat) :
    ptr + 7#64 + BitVec.ofNat 64 i + 1#64 = ptr + 8#64 + BitVec.ofNat 64 i := by bv_omega

private theorem bv64_add7_delta_add1_eq (ptr : BitVec 64) (delta i : Nat) :
    ptr + 7#64 + BitVec.ofNat 64 delta + BitVec.ofNat 64 i + 1#64 =
      ptr + 8#64 + BitVec.ofNat 64 (i + delta) := by
  rw [BitVec.ofNat_add]; bv_omega

private theorem bv64_flush_addr_eq (ptr : BitVec 64) (pos : Nat) :
    ptr + 7#64 + BitVec.ofNat 64 (pos + 1) = ptr + 8#64 + BitVec.ofNat 64 pos := by
  rw [BitVec.ofNat_add]; bv_omega

private theorem bv64_sub1_ptr_eq (ptr : BitVec 64) (pos : Nat) :
    ptr + 7#64 + BitVec.ofNat 64 (pos + 1) - 1#64 = ptr + 7#64 + BitVec.ofNat 64 pos := by
  rw [BitVec.ofNat_add]; bv_omega

private theorem bv64_delta_add_ptr_add7 (ptr : BitVec 64) (delta : Nat) :
    BitVec.ofNat 64 delta + ptr + 7#64 = ptr + 7#64 + BitVec.ofNat 64 delta := by bv_omega

private theorem bv64_insertBits_magic10 :
    bvInsertBits 0 16 (0xcccccccccccccccc#64 : BitVec 64) 0x000000000000cccd#64 =
      0xcccccccccccccccd#64 := by decide

private theorem bv64_neg_add_sub1308_eq (a b : BitVec 64) :
    (0#64 - b + (a - 0x51c#64) + 0x51c#64 == 0#64) = (a == b) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  constructor <;> intro h <;> bv_omega

private theorem bv64_sub1308_add_540 (a : BitVec 64) :
    (a - 0x51c#64 + 0x21c#64 == 0#64) = (a == 0x300#64) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  constructor <;> intro h <;> bv_omega

private theorem bv64_base_sub1308_add (base a b : BitVec 64) :
    base + a + (b - 0x51c#64) + 0x51c#64 = base + (a + b) := by bv_omega

private theorem bv64_base_sub1308_add1 (base b : BitVec 64) :
    base + (b - 0x51c#64) + 0x51c#64 = base + b := by bv_omega

private theorem bv64_sub1308_add1 (a : BitVec 64) :
    a - 0x51c#64 + 1#64 = (a + BitVec.ofNat 64 1) - 0x51c#64 := by bv_omega

private theorem bv64_sub1308_eq_neg_iff (a b : BitVec 64) :
    (0#64 - a == b - 0x51c#64) = (a + b == 0x51c#64) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  constructor <;> intro h <;> bv_omega

private theorem bv64_sub_add_cancel_neg (a b : BitVec 64) : a - (a + b) = 0#64 - b := by bv_omega

private theorem bv64_sbb_delta (d0 : Nat) (uge : Bool) (hd0_pos : 1 ≤ d0) (hd0_lt : d0 < 20) :
    evalSbb .w64 (BitVec.ofNat 64 d0) 0#64 (!uge) =
      BitVec.ofNat 64 (if uge then d0 else d0 - 1) := by
  have hfin : ∀ (k : Fin 19) (u : Bool),
      evalSbb .w64 (BitVec.ofNat 64 (k.val + 1)) 0#64 (!u) =
      BitVec.ofNat 64 (if u then k.val + 1 else k.val) := by decide +kernel
  simpa [show d0 - 1 + 1 = d0 by omega] using hfin ⟨d0 - 1, by omega⟩ uge

private theorem bv64_shl1_eq_mul2 {s : Nat} (_hs : s ≤ 60) :
    BitVec.ofNat 64 s <<< ((1#64 : BitVec 64).toNat % 64) = BitVec.ofNat 64 (2 * s) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  change (s % 2 ^ 64 * 2) % 2 ^ 64 = (2 * s) % 2 ^ 64
  omega

private theorem bv64_add2_mul2 {offs : BitVec 64} {s : Nat} (_hs : s ≤ 60) :
    offs + BitVec.ofNat 64 (2 * s) + 2#64 = offs + BitVec.ofNat 64 (2 * (s + 1)) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem bv64_sub_of_le {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le]
  · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : a - b < 2 ^ 64)]
  · simp only [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
      Nat.mod_eq_of_lt (by omega : b < 2 ^ 64)]
    exact hle

private theorem buf_getD_digit {buf : List (BitVec 8)} {digits : List Nat} {i : Nat}
    (hbuf : buf.take digits.length = digits.map (BitVec.ofNat 8)) (hi : i < digits.length) :
    buf.getD i 0#8 = BitVec.ofNat 8 (digits.getD i 0) := by
  have hlen_take : i < (buf.take digits.length).length := by rw [hbuf, List.length_map]; exact hi
  have hle_buf : digits.length ≤ buf.length := by
    have h := congrArg List.length hbuf; rw [List.length_take, List.length_map] at h; omega
  have h1 : (buf.take digits.length)[i]'hlen_take = (digits.map (BitVec.ofNat 8))[i]'(by simp [hi]) := by
    congr 1
  rw [List.getElem_take] at h1
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < buf.length),
      Option.getD_some, h1, List.getElem_map,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem buf_set_getD_ne {α : Type} (buf : List α) (k j : Nat) (v d : α) (hne : k ≠ j) :
    (buf.set k v).getD j d = buf.getD j d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]

private theorem buf_set_getD_eq {α : Type} (buf : List α) (k : Nat) (v d : α) (hk : k < buf.length) :
    (buf.set k v).getD k d = v := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_self hk, Option.getD_some]

private theorem take_eq_map_of_getD {buf : List (BitVec 8)} {out : List Nat}
    (hle : out.length ≤ buf.length)
    (hget : ∀ k < out.length, buf.getD k 0#8 = BitVec.ofNat 8 (out.getD k 0)) :
    buf.take out.length = out.map (BitVec.ofNat 8) := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left hle]
  · intro k hk1 hk2
    have hk : k < out.length := by simpa using hk2
    have hg := hget k hk
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hk hle),
        Option.getD_some, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
        Option.getD_some] at hg
    rw [List.getElem_take, List.getElem_map, hg]

private theorem trimTrailingZeros_snoc_nz (xs : List Nat) {d : Nat} (hd : d ≠ 0) :
    trimTrailingZeros (xs ++ [d]) = xs ++ [d] := by
  induction xs with
  | nil => simp [trimTrailingZeros, beq_false_of_ne hd]
  | cons x rest ih => simp only [List.cons_append, trimTrailingZeros, ih]; simp

private theorem take_succ_eq_take_append_getD (xs : List Nat) {k : Nat} (hk : k < xs.length) :
    xs.take (k + 1) = xs.take k ++ [xs.getD k 0] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hk, Option.getD_some, Option.toList_some]

private theorem lsMulPass_val_prop (digits : List Nat) (shift delta : Nat) (trunc0 : Bool)
    (hdigs_lt : ∀ x ∈ digits, x < 10) :
    let p := lsMulPass digits.reverse shift delta (digits.length - 1) 0 [] trunc0
    (∀ x ∈ p.2.1, x < 10) ∧
    ∃ dc1 dr1,
      p.2.1.length + dc1 = digits.length ∧
      dr1 < 10 ^ dc1 ∧
      p.1 * 10 ^ digits.length + (decDigitsVal p.2.1 * 10 ^ dc1 + dr1) =
        decDigitsVal digits * 2 ^ shift := by
  have aux : ∀ (rev : List Nat) (c dc dr : Nat) (o : List Nat) (tr : Bool),
      (∀ x ∈ rev, x < 10) → (∀ x ∈ o, x < 10) → dr < 10 ^ dc →
      (rev.length + delta ≥ 768 → o = []) →
      (∀ x ∈ (lsMulPass rev shift delta (rev.length - 1) c o tr).2.1, x < 10) ∧
      ∃ dc' dr',
        (lsMulPass rev shift delta (rev.length - 1) c o tr).2.1.length + dc' =
          o.length + dc + rev.length ∧
        dr' < 10 ^ dc' ∧
        (lsMulPass rev shift delta (rev.length - 1) c o tr).1 *
            10 ^ ((lsMulPass rev shift delta (rev.length - 1) c o tr).2.1.length + dc') +
          (decDigitsVal (lsMulPass rev shift delta (rev.length - 1) c o tr).2.1 * 10 ^ dc' + dr') =
          (decDigitsVal rev.reverse * 2 ^ shift + c) * 10 ^ (o.length + dc) +
          (decDigitsVal o * 10 ^ dc + dr) := by
    intro rev
    induction rev with
    | nil =>
      intro c dc dr o tr _ ho hdr _
      have hnil_v : decDigitsVal [] = 0 := rfl
      exact ⟨ho, dc, dr, by simp [lsMulPass], hdr, by simp [lsMulPass, hnil_v]⟩
    | cons x xs ihx =>
      intro c dc dr o tr hrev ho hdr hge
      have hx_lt : x < 10 := hrev x (List.mem_cons_self ..)
      have hxs_lt : ∀ y ∈ xs, y < 10 := fun y hy => hrev y (List.mem_cons_of_mem _ hy)
      dsimp only [lsMulPass]
      rw [show (x :: xs).length - 1 = xs.length by simp]
      let vx := x * 2 ^ shift + c
      have hrem_lt : vx % 10 < 10 := Nat.mod_lt vx (by decide)
      have hstep : decDigitsVal (x :: xs).reverse * 2 ^ shift + c =
          (decDigitsVal xs.reverse * 2 ^ shift + vx / 10) * 10 + vx % 10 := by
        have hsing : decDigitsVal [x] = x := by dsimp [decDigitsVal]; omega
        rw [List.reverse_cons, decDigitsVal_append, hsing, List.length_singleton, Nat.pow_one]
        have h1 : (decDigitsVal xs.reverse * 10 + x) * 2 ^ shift + c =
            decDigitsVal xs.reverse * 2 ^ shift * 10 + vx := by
          dsimp only [vx]; rw [Nat.add_mul, Nat.mul_right_comm, Nat.add_assoc]
        have h2 : decDigitsVal xs.reverse * 2 ^ shift * 10 + vx =
            (decDigitsVal xs.reverse * 2 ^ shift + vx / 10) * 10 + vx % 10 := by
          have := Nat.div_add_mod vx 10; omega
        exact h1.trans h2
      by_cases hlt_xs : xs.length + delta < 768
      · simp only [hlt_xs, ↓reduceIte]
        have ho' : ∀ y ∈ (vx % 10 :: o), y < 10 := by
          intro y hy; rcases List.mem_cons.mp hy with rfl | hy'; exact hrem_lt; exact ho y hy'
        rcases ihx (vx / 10) dc dr (vx % 10 :: o) tr hxs_lt ho' hdr (fun h => by omega) with
          ⟨h1, dc', dr', h2, h3, h4⟩
        dsimp only [vx] at h1 h2 h4
        refine ⟨h1, dc', dr', by simp only [List.length_cons] at h2 ⊢; omega, h3, ?_⟩
        rw [h4]; dsimp only [vx] at hstep
        rw [hstep, decDigitsVal_cons]; simp only [List.length_cons]
        rw [show o.length + 1 + dc = (o.length + dc) + 1 by omega, Nat.pow_succ']
        have ha : (decDigitsVal xs.reverse * 2 ^ shift + (x * 2 ^ shift + c) / 10) * (10 * 10 ^ (o.length + dc)) =
            (decDigitsVal xs.reverse * 2 ^ shift + (x * 2 ^ shift + c) / 10) * 10 * 10 ^ (o.length + dc) := by ac_rfl
        have hb : (x * 2 ^ shift + c) % 10 * 10 ^ o.length * 10 ^ dc =
            (x * 2 ^ shift + c) % 10 * 10 ^ (o.length + dc) := by rw [Nat.mul_assoc, ← Nat.pow_add]
        rw [ha, Nat.add_mul ((x * 2 ^ shift + c) % 10 * 10 ^ o.length), hb,
            Nat.add_mul ((decDigitsVal xs.reverse * 2 ^ shift + (x * 2 ^ shift + c) / 10) * 10),
            Nat.add_assoc, Nat.add_assoc]
      · simp only [hlt_xs, ↓reduceIte]
        have ho0 : o = [] := hge (by simp; omega)
        subst ho0
        have hdr' : vx % 10 * 10 ^ dc + dr < 10 ^ (dc + 1) := by
          rw [Nat.pow_succ']
          have hm : (vx % 10 + 1) * 10 ^ dc ≤ 10 * 10 ^ dc := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul] at hm; omega
        rcases ihx (vx / 10) (dc + 1) (vx % 10 * 10 ^ dc + dr) [] (tr || (vx % 10 != 0))
            hxs_lt (by simp) hdr' (fun _ => rfl) with ⟨h1, dc', dr', h2, h3, h4⟩
        dsimp only [vx] at h1 h2 h4
        refine ⟨h1, dc', dr', by simp only [List.length_nil, List.length_cons, Nat.zero_add] at h2 ⊢; omega, h3, ?_⟩
        have hnil_v : decDigitsVal [] = 0 := rfl
        rw [h4]; dsimp only [vx] at hstep
        rw [hstep]; simp only [List.length_nil, Nat.zero_add, hnil_v, Nat.zero_mul]
        rw [Nat.pow_succ']
        have ha : (decDigitsVal xs.reverse * 2 ^ shift + (x * 2 ^ shift + c) / 10) * (10 * 10 ^ dc) =
            (decDigitsVal xs.reverse * 2 ^ shift + (x * 2 ^ shift + c) / 10) * 10 * 10 ^ dc := by ac_rfl
        rw [ha, Nat.add_mul ((decDigitsVal xs.reverse * 2 ^ shift + (x * 2 ^ shift + c) / 10) * 10), Nat.add_assoc]
  have hres := aux digits.reverse 0 0 0 [] trunc0
    (fun x hx => hdigs_lt x (List.mem_reverse.mp hx)) (by simp) (by decide) (fun _ => rfl)
  rw [List.length_reverse, List.reverse_reverse] at hres
  rcases hres with ⟨ho_lt, dc1, dr1, hlen1, hdr1, hval1⟩
  have hnil_v : decDigitsVal [] = 0 := rfl
  simp only [List.length_nil, Nat.zero_add, Nat.add_zero, hnil_v, Nat.pow_zero, Nat.mul_one] at hlen1 hval1
  rw [hlen1] at hval1
  exact ⟨ho_lt, dc1, dr1, hlen1, hdr1, hval1⟩

/-! ## Phase 4: Trim Loop & Tail (Blocks 17..21) -/

private theorem ls_trim_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (ptr : BitVec 64) (dp' : BitVec 32) (trunc : Bool) (padTail : List (BitVec 8))
    (hpad_len : padTail.length = 3) (hva : ptr.toNat + 784 ≤ 2 ^ 64)
    (out : List Nat) (buf : List (BitVec 8))
    (hbuf_len : buf.length = 768) (hout_le : out.length ≤ 768)
    (hout_lt10 : ∀ d ∈ out, d < 10)
    (hbuf_take : buf.take out.length = out.map (BitVec.ofNat 8))
    (hPost :
      DecimalSeqAt ptr .full { digits := trimTrailingZeros out, dp := dp', truncated := trunc } ⊢
        post []) :
    ∀ (k : Nat),
      k + 1 ≤ out.length →
      trimTrailingZeros (out.take (k + 1)) = trimTrailingZeros out →
      (ptsToU64 ptr .full (BitVec.ofNat 64 (k + 1)) ∗
       ptsTo (ptr + 8#64) .full buf ∗
       ptsToU32 (ptr + 776#64) .full dp' ∗
       ptsToU8 (ptr + 780#64) .full (if trunc then 1#8 else 0#8) ∗
       ptsTo (ptr + 781#64) .full padTail) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg decSeqLeftShift_l2 ab post tailPost onExit 18
        [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 (k + 1))] := by
  intro k
  induction k with
  | zero =>
    intro hle htrim
    refine wpBlockTerm_enter envCtx cfg decSeqLeftShift_l2 ab post tailPost onExit 18 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
    refine wpBlockTerm_enter envCtx cfg decSeqLeftShift_l2 ab post tailPost onExit 19 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_; v4_eval
    refine Entails.trans (by sep_perm)
      (wpOps_load_byte_at_erased _ _ _ _ _ _ _ _ _ (ptr + 8#64) .full buf 0
        (by v4_eval; simp) (by omega) ?_)
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToU64 ptr .full (BitVec.ofNat 64 1) ∗
       ptsTo (ptr + 8#64) .full buf ∗
       ptsToU32 (ptr + 776#64) .full dp' ∗
       ptsToU8 (ptr + 780#64) .full (if trunc then 1#8 else 0#8) ∗
       ptsTo (ptr + 781#64) .full padTail)) ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
    have hdig : buf.getD 0 0#8 = BitVec.ofNat 8 (out.getD 0 0) := buf_getD_digit hbuf_take (by omega)
    have hd_lt10 : out.getD 0 0 < 10 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      exact hout_lt10 _ (List.getElem_mem ..)
    rw [hdig]
    have hne0 : ((BitVec.ofNat 8 (out.getD 0 0)).zeroExtend 32 != 0#32) = decide (out.getD 0 0 ≠ 0) := by
      have hfin : ∀ j : Fin 10, ((BitVec.ofNat 8 j.val).zeroExtend 32 != 0#32) = decide (j.val ≠ 0) := by decide
      exact hfin ⟨_, hd_lt10⟩
    rw [hne0]
    by_cases hdz : out.getD 0 0 = 0
    · simp only [hdz, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      refine wpBlockTerm_enter envCtx cfg decSeqLeftShift_l2 ab post tailPost onExit 20 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_; v4_eval
      refine wpOps_store_u64_erased _ _ _ _ _ _ _ _ _ _ ptr (BitVec.ofNat 64 1) 0#64 rfl rfl ?_
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
      refine wpBlockTerm_enter envCtx cfg decSeqLeftShift_l2 ab post tailPost onExit 21 _ _ _ _ rfl _ ?_
      apply wpOps_nil_erased; apply wpTerm_ret_erased; v4_eval
      have hnil : trimTrailingZeros out = [] := by
        rw [← htrim, take_succ_eq_take_append_getD out (by omega), hdz]; rfl
      refine Entails.trans ?_ hPost
      rw [decimalSeqAt_def]
      refine Entails.trans ?_ (sepExists_intro _ buf)
      refine Entails.trans ?_ (sepExists_intro _ padTail)
      refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
        (sepConj_mono (AtomSep.pure_intro ⟨by simp [hnil], hbuf_len, by simp [hnil], hpad_len, hva⟩) ?_)
      simp only [hnil, List.length_nil]; exact Entails.refl _
    · simp only [hdz, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
      refine wpBlockTerm_enter envCtx cfg decSeqLeftShift_l2 ab post tailPost onExit 21 _ _ _ _ rfl _ ?_
      apply wpOps_nil_erased; apply wpTerm_ret_erased; v4_eval
      have htrim_eq : trimTrailingZeros out = out.take 1 := by
        rw [← htrim, take_succ_eq_take_append_getD out (by omega), trimTrailingZeros_snoc_nz _ hdz]
      have hlen_eq : (trimTrailingZeros out).length = 1 := by rw [htrim_eq, List.length_take]; omega
      have htake_eq : buf.take (trimTrailingZeros out).length = (trimTrailingZeros out).map (BitVec.ofNat 8) := by
        rw [hlen_eq, htrim_eq]
        have h1 : buf.take 1 = (buf.take out.length).take 1 := by rw [List.take_take, Nat.min_eq_left hle]
        rw [h1, hbuf_take, List.map_take]
      refine Entails.trans ?_ hPost
      rw [decimalSeqAt_def]
      refine Entails.trans ?_ (sepExists_intro _ buf)
      refine Entails.trans ?_ (sepExists_intro _ padTail)
      refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
        (sepConj_mono (AtomSep.pure_intro ⟨by rw [hlen_eq]; omega, hbuf_len, htake_eq, hpad_len, hva⟩) ?_)
      rw [hlen_eq]; exact Entails.refl _
  | succ k' ih =>
    intro hle htrim
    refine wpBlockTerm_enter envCtx cfg decSeqLeftShift_l2 ab post tailPost onExit 18 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
    have hnotgt : BitVec.ult 0x300#64 (BitVec.ofNat 64 (k' + 2)) = false := by
      simp [BitVec.ult, Nat.mod_eq_of_lt (by omega : k' + 2 < 2 ^ 64)]; omega
    rw [hnotgt]; simp only [Bool.false_eq_true, ↓reduceIte]
    refine wpBlockTerm_enter envCtx cfg decSeqLeftShift_l2 ab post tailPost onExit 19 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_; v4_eval
    refine Entails.trans (by sep_perm)
      (wpOps_load_byte_at_erased _ _ _ _ _ _ _ _ _ (ptr + 8#64) .full buf (k' + 1)
        (by v4_eval; simpa using bv64_add_sub1_7 ptr (k' + 2) (by omega) (by omega)) (by omega) ?_)
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToU64 ptr .full (BitVec.ofNat 64 (k' + 2)) ∗
       ptsTo (ptr + 8#64) .full buf ∗
       ptsToU32 (ptr + 776#64) .full dp' ∗
       ptsToU8 (ptr + 780#64) .full (if trunc then 1#8 else 0#8) ∗
       ptsTo (ptr + 781#64) .full padTail)) ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
    have hdig : buf.getD (k' + 1) 0#8 = BitVec.ofNat 8 (out.getD (k' + 1) 0) := buf_getD_digit hbuf_take (by omega)
    have hd_lt10 : out.getD (k' + 1) 0 < 10 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      exact hout_lt10 _ (List.getElem_mem ..)
    rw [hdig]
    have hne0 : ((BitVec.ofNat 8 (out.getD (k' + 1) 0)).zeroExtend 32 != 0#32) =
        decide (out.getD (k' + 1) 0 ≠ 0) := by
      have hfin : ∀ j : Fin 10, ((BitVec.ofNat 8 j.val).zeroExtend 32 != 0#32) = decide (j.val ≠ 0) := by decide
      exact hfin ⟨_, hd_lt10⟩
    rw [hne0]
    by_cases hdz : out.getD (k' + 1) 0 = 0
    · simp only [hdz, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [bv64_sub1_of_pos (by omega) (by omega : k' + 2 < 2 ^ 64), show k' + 2 - 1 = k' + 1 by omega]
      refine wpBlockTerm_enter envCtx cfg decSeqLeftShift_l2 ab post tailPost onExit 20 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_; v4_eval
      rw [BitVec.zero_or]
      refine wpOps_store_u64_erased _ _ _ _ _ _ _ _ _ _ ptr (BitVec.ofNat 64 (k' + 2)) (BitVec.ofNat 64 (k' + 1)) rfl rfl ?_
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
      have hne0_k : (BitVec.ofNat 64 (k' + 1) != 0#64) = true := by
        rw [bne_iff_ne]; intro h
        have ht := congrArg BitVec.toNat h
        simp [Nat.mod_eq_of_lt (by omega : k' + 1 < 2 ^ 64)] at ht
      rw [hne0_k]; simp only [↓reduceIte]
      have htrim' : trimTrailingZeros (out.take (k' + 1)) = trimTrailingZeros out := by
        rw [← htrim, take_succ_eq_take_append_getD out (k := k' + 1) (by omega), hdz]
        have hdrop0 : ∀ xs : List Nat, trimTrailingZeros (xs ++ [0]) = trimTrailingZeros xs := by
          intro xs; induction xs with
          | nil => rfl
          | cons x r ihr => simp [trimTrailingZeros, ihr]
        exact (hdrop0 _).symm
      exact ih (by omega) htrim'
    · simp only [hdz, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
      refine wpBlockTerm_enter envCtx cfg decSeqLeftShift_l2 ab post tailPost onExit 21 _ _ _ _ rfl _ ?_
      apply wpOps_nil_erased; apply wpTerm_ret_erased; v4_eval
      have htrim_eq : trimTrailingZeros out = out.take (k' + 2) := by
        rw [← htrim, take_succ_eq_take_append_getD out (by omega), trimTrailingZeros_snoc_nz _ hdz]
      have hlen_eq : (trimTrailingZeros out).length = k' + 2 := by rw [htrim_eq, List.length_take]; omega
      have htake_eq : buf.take (trimTrailingZeros out).length = (trimTrailingZeros out).map (BitVec.ofNat 8) := by
        rw [hlen_eq, htrim_eq]
        have h1 : buf.take (k' + 2) = (buf.take out.length).take (k' + 2) := by
          rw [List.take_take, Nat.min_eq_left hle]
        rw [h1, hbuf_take, List.map_take]
      refine Entails.trans ?_ hPost
      rw [decimalSeqAt_def]
      refine Entails.trans ?_ (sepExists_intro _ buf)
      refine Entails.trans ?_ (sepExists_intro _ padTail)
      refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
        (sepConj_mono (AtomSep.pure_intro ⟨by rw [hlen_eq]; omega, hbuf_len, htake_eq, hpad_len, hva⟩) ?_)
      rw [hlen_eq]; exact Entails.refl _

private theorem ls_tail_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (ptr : BitVec 64) (ds : PureDecSeq) (padTail : List (BitVec 8))
    (delta : Nat) (out : List Nat) (trunc : Bool) (buf : List (BitVec 8))
    (hwf : ds.WF) (hne : ds.digits ≠ []) (hdelta : delta ≤ 19)
    (hpad_len : padTail.length = 3) (hva : ptr.toNat + 784 ≤ 2 ^ 64)
    (hbuf_len : buf.length = 768)
    (hout_len : out.length = min (ds.digits.length + delta) 768)
    (hout_lt10 : ∀ d ∈ out, d < 10)
    (hbuf_take : buf.take out.length = out.map (BitVec.ofNat 8))
    (hPost :
      DecimalSeqAt ptr .full
        { digits := trimTrailingZeros out, dp := ds.dp + BitVec.ofNat 32 delta, truncated := trunc } ⊢
        post []) :
    (ptsToU64 ptr .full (BitVec.ofNat 64 ds.digits.length) ∗
     ptsTo (ptr + 8#64) .full buf ∗
     ptsToU32 (ptr + 776#64) .full ds.dp ∗
     ptsToU8 (ptr + 780#64) .full (if trunc then 1#8 else 0#8) ∗
     ptsTo (ptr + 781#64) .full padTail) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg decSeqLeftShift_l2 ab post tailPost onExit 17
      [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 delta)] := by
  have hlen_pos : 1 ≤ ds.digits.length := by
    cases hd : ds.digits with
    | nil => exact absurd hd hne
    | cons _ _ => simp
  have hlen_le : ds.digits.length ≤ 768 := hwf.len_le
  refine wpBlockTerm_enter envCtx cfg decSeqLeftShift_l2 ab post tailPost onExit 17 _ _ _ _ rfl _ ?_
  refine wpOps_load_u64_erased _ _ _ _ _ _ _ _ _ ptr .full (BitVec.ofNat 64 ds.digits.length) rfl ?_
  refine wpOps_skipPure_direct rfl ?_; v4_eval
  refine Entails.trans (by sep_perm)
    (wpOps_load_u32_erased _ _ _ _ _ _ _ _ _ (ptr + 776#64) .full ds.dp rfl ?_)
  refine wpOps_skipPure_direct rfl ?_; v4_eval
  have htr32 : BitVec.truncate 32 (BitVec.ofNat 64 delta) = BitVec.ofNat 32 delta := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate_eq_setWidth]
  refine wpOps_store_u32_erased _ _ _ _ _ _ _ _ _ _ (ptr + 776#64) ds.dp (ds.dp + BitVec.ofNat 32 delta)
    rfl (by v4_eval; rw [htr32]) ?_
  refine wpOps_skipPure_direct rfl ?_; v4_eval
  rw [← BitVec.ofNat_add]
  have hmin_eq :
      (if BitVec.ult (BitVec.ofNat 64 (ds.digits.length + delta)) 0x300#64 = true then
         Val.int .w64 (BitVec.ofNat 64 (ds.digits.length + delta))
       else Val.int .w64 0x300#64) =
      Val.int .w64 (BitVec.ofNat 64 out.length) := by
    rw [hout_len]
    have hult : BitVec.ult (BitVec.ofNat 64 (ds.digits.length + delta)) 0x300#64 =
        decide (ds.digits.length + delta < 768) := by
      simp [BitVec.ult, Nat.mod_eq_of_lt (by omega : ds.digits.length + delta < 2 ^ 64)]
    rw [hult]
    by_cases hlt : ds.digits.length + delta < 768
    · simp [hlt, Nat.min_eq_left (by omega : ds.digits.length + delta ≤ 768)]
    · simp [hlt, Nat.min_eq_right (by omega : 768 ≤ ds.digits.length + delta)]
  refine Entails.trans (by sep_perm)
    (wpOps_store_u64_erased _ _ _ _ _ _ _ _ _ _ ptr (BitVec.ofNat 64 ds.digits.length)
      (BitVec.ofNat 64 out.length) rfl (by v4_eval; rw [hmin_eq]; simp [Val.ty]) ?_)
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToU64 ptr .full (BitVec.ofNat 64 out.length) ∗
     ptsTo (ptr + 8#64) .full buf ∗
     ptsToU32 (ptr + 776#64) .full (ds.dp + BitVec.ofNat 32 delta) ∗
     ptsToU8 (ptr + 780#64) .full (if trunc then 1#8 else 0#8) ∗
     ptsTo (ptr + 781#64) .full padTail)) ?_
  refine wpOps_skipPure_direct rfl ?_
  apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
  have hne0 : (BitVec.ofNat 64 (ds.digits.length + delta) == 0#64) = false := by
    rw [beq_eq_false_iff_ne]; intro h
    have ht := congrArg BitVec.toNat h
    have hz : (0#64 : BitVec 64).toNat = 0 := rfl
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : ds.digits.length + delta < 2 ^ 64), hz] at ht
    omega
  rw [hne0]; simp only [Bool.false_eq_true, ↓reduceIte, hmin_eq, Val.ty]
  have hout_pos : 1 ≤ out.length := by rw [hout_len]; omega
  have hsucc : out.length = (out.length - 1) + 1 := by omega
  simpa [← hsucc] using
    ls_trim_wp envCtx cfg ab post tailPost onExit ptr (ds.dp + BitVec.ofNat 32 delta) trunc padTail
      hpad_len hva out buf hbuf_len (by omega) hout_lt10 hbuf_take hPost (out.length - 1)
      (by omega) (by rw [← hsucc]; simp)

/-! ## Phase 3: Carry-Flush Loop (Blocks 22..27) -/

private theorem ls_flush_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (ptr : BitVec 64) (ds : PureDecSeq) (padTail : List (BitVec 8)) (delta : Nat)
    (hwf : ds.WF) (hne : ds.digits ≠ []) (hdelta : delta ≤ 19)
    (hpad_len : padTail.length = 3) (hva : ptr.toNat + 784 ≤ 2 ^ 64) :
    ∀ (pos fuel carry : Nat) (out : List Nat) (trunc : Bool) (buf : List (BitVec 8)),
      pos < 19 →
      pos + 1 ≤ fuel →
      10 ^ pos ≤ carry →
      carry < 10 ^ (pos + 1) →
      buf.length = 768 →
      pos + 1 + out.length = min (ds.digits.length + delta) 768 →
      (∀ d ∈ out, d < 10) →
      (∀ k, pos + 1 ≤ k → k < pos + 1 + out.length →
        buf.getD k 0#8 = BitVec.ofNat 8 (out.getD (k - (pos + 1)) 0)) →
      (let p := lsFlushCarry fuel pos carry out trunc
       DecimalSeqAt ptr .full
         { digits := trimTrailingZeros p.1, dp := ds.dp + BitVec.ofNat 32 delta, truncated := p.2 } ⊢
         post []) →
      (ptsToU64 ptr .full (BitVec.ofNat 64 ds.digits.length) ∗
       ptsTo (ptr + 8#64) .full buf ∗
       ptsToU32 (ptr + 776#64) .full ds.dp ∗
       ptsToU8 (ptr + 780#64) .full (if trunc then 1#8 else 0#8) ∗
       ptsTo (ptr + 781#64) .full padTail) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg decSeqLeftShift_l2 ab post tailPost onExit 25
        [.int .w64 ptr,
         .int .w64 (BitVec.ofNat 64 pos),
         .int .w64 (BitVec.ofNat 64 delta),
         .int .w64 (ptr + 7#64 + BitVec.ofNat 64 (pos + 1)),
         .int .w64 (BitVec.ofNat 64 carry),
         .int .w64 0xcccccccccccccccd#64,
         .int .w64 0xfffffffffffffff6#64,
         .int .w64 1#64] := by
  intro pos
  induction pos with
  | zero =>
    intro fuel carry out trunc buf _ hfuel hlo hhi hbuf_len hout_len hout_lt10 hbuf_read hPost
    have hcarry_lt10 : carry < 10 := by simpa using hhi
    have hcarry_pos : 1 ≤ carry := by simpa using hlo
    have hcarry_lt64 : carry < 2 ^ 64 := by omega
    have hdiv0 : carry / 10 = 0 := Nat.div_eq_of_lt hcarry_lt10
    have hmod_eq : carry % 10 = carry := Nat.mod_eq_of_lt hcarry_lt10
    refine wpBlockTerm_enter envCtx cfg decSeqLeftShift_l2 ab post tailPost onExit 25 _ _ _ _ rfl _ ?_
    refine wpOps_umulh_erased _ _ _ _ _ _ _ _ _ _ (BitVec.ofNat 64 carry) 0xcccccccccccccccd#64 rfl ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
    rw [stepper_umulh_magic10_lsr3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcarry_lt64,
        bv64_madd_neg10_mod hcarry_lt64, hdiv0, hmod_eq]
    refine wpBlockTerm_enter envCtx cfg decSeqLeftShift_l2 ab post tailPost onExit 23 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_; v4_eval
    have htr8 : BitVec.truncate 8 (BitVec.ofNat 64 carry) = BitVec.ofNat 8 carry := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate_eq_setWidth]
    refine Entails.trans (by sep_perm)
      (wpOps_store_byte_at_erased _ _ _ _ _ _ _ _ _ _ (ptr + 8#64) buf 0 (BitVec.ofNat 8 carry)
        (by v4_eval; exact bv64_flush_addr_eq ptr 0)
        (by v4_eval; exact congrArg (Val.int .w8) htr8) (by omega) ?_)
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToU64 ptr .full (BitVec.ofNat 64 ds.digits.length) ∗
       ptsTo (ptr + 8#64) .full (buf.set 0 (BitVec.ofNat 8 carry)) ∗
       ptsToU32 (ptr + 776#64) .full ds.dp ∗
       ptsToU8 (ptr + 780#64) .full (if trunc then 1#8 else 0#8) ∗
       ptsTo (ptr + 781#64) .full padTail)) ?_
    apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
    refine wpBlockTerm_enter envCtx cfg decSeqLeftShift_l2 ab post tailPost onExit 24 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
    have hult10 : BitVec.ult (BitVec.ofNat 64 carry) 10#64 = true := by
      simp [BitVec.ult, Nat.mod_eq_of_lt hcarry_lt64]; exact hcarry_lt10
    rw [hult10]; simp only [↓reduceIte]
    have hfl : lsFlushCarry fuel 0 carry out trunc = (carry :: out, trunc) := by
      rcases fuel with _ | f'
      · omega
      · simp only [lsFlushCarry, beq_false_of_ne (by omega : carry ≠ 0), Bool.false_eq_true, ↓reduceIte,
                   show (0 : Nat) < 768 by decide, hdiv0, hmod_eq]
        cases f' with
        | zero => rfl
        | succ _ => simp [lsFlushCarry]
    have hbuf_take' : (buf.set 0 (BitVec.ofNat 8 carry)).take (carry :: out).length =
        (carry :: out).map (BitVec.ofNat 8) := by
      apply take_eq_map_of_getD (by simp [hbuf_len]; omega)
      intro k hk
      cases k with
      | zero => rw [buf_set_getD_eq _ _ _ _ (by omega)]; rfl
      | succ k' =>
        rw [buf_set_getD_ne _ _ _ _ _ (by omega)]
        have hr := hbuf_read (k' + 1) (by omega) (by simp at hk; omega)
        simpa [Nat.add_sub_cancel] using hr
    exact ls_tail_wp envCtx cfg ab post tailPost onExit ptr ds padTail delta (carry :: out) trunc
      (buf.set 0 (BitVec.ofNat 8 carry)) hwf hne hdelta hpad_len hva (by simp [hbuf_len])
      (by simp; omega)
      (by intro d hd; simp at hd; rcases hd with rfl | hd; exact hcarry_lt10; exact hout_lt10 d hd)
      hbuf_take' (by simpa [hfl] using hPost)
  | succ p' ih =>
    intro fuel carry out trunc buf hp hfuel hlo hhi hbuf_len hout_len hout_lt10 hbuf_read hPost
    have h10_19 : 10 ^ 19 < 2 ^ 64 := by decide
    have hpow_le : 10 ^ (p' + 1 + 1) ≤ 10 ^ 19 := Nat.pow_le_pow_right (by decide) (by omega)
    have hcarry_lt64 : carry < 2 ^ 64 := Nat.lt_of_lt_of_le hhi (Nat.le_trans hpow_le (Nat.le_of_lt h10_19))
    have hcarry_ge10 : 10 ≤ carry := by
      have h10_1 : 10 ≤ 10 ^ (p' + 1) := by
        calc 10 = 10 ^ 1 := by decide
          _ ≤ 10 ^ (p' + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    refine wpBlockTerm_enter envCtx cfg decSeqLeftShift_l2 ab post tailPost onExit 25 _ _ _ _ rfl _ ?_
    refine wpOps_umulh_erased _ _ _ _ _ _ _ _ _ _ (BitVec.ofNat 64 carry) 0xcccccccccccccccd#64 rfl ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
    rw [stepper_umulh_magic10_lsr3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcarry_lt64,
        bv64_madd_neg10_mod hcarry_lt64]
    have hult768 : BitVec.ult (BitVec.ofNat 64 (p' + 1)) 0x300#64 = true := by
      simp [BitVec.ult, Nat.mod_eq_of_lt (by omega : p' + 1 < 2 ^ 64)]; omega
    rw [hult768]; simp only [↓reduceIte]
    refine wpBlockTerm_enter envCtx cfg decSeqLeftShift_l2 ab post tailPost onExit 23 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_; v4_eval
    have htr8 : BitVec.truncate 8 (BitVec.ofNat 64 (carry % 10)) = BitVec.ofNat 8 (carry % 10) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate_eq_setWidth]
    refine Entails.trans (by sep_perm)
      (wpOps_store_byte_at_erased _ _ _ _ _ _ _ _ _ _ (ptr + 8#64) buf (p' + 1) (BitVec.ofNat 8 (carry % 10))
        (by v4_eval; exact bv64_flush_addr_eq ptr (p' + 1))
        (by v4_eval; exact congrArg (Val.int .w8) htr8) (by omega) ?_)
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToU64 ptr .full (BitVec.ofNat 64 ds.digits.length) ∗
       ptsTo (ptr + 8#64) .full (buf.set (p' + 1) (BitVec.ofNat 8 (carry % 10))) ∗
       ptsToU32 (ptr + 776#64) .full ds.dp ∗
       ptsToU8 (ptr + 780#64) .full (if trunc then 1#8 else 0#8) ∗
       ptsTo (ptr + 781#64) .full padTail)) ?_
    apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
    refine wpBlockTerm_enter envCtx cfg decSeqLeftShift_l2 ab post tailPost onExit 24 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
    have hnotult10 : BitVec.ult (BitVec.ofNat 64 carry) 10#64 = false := by
      simp [BitVec.ult, Nat.mod_eq_of_lt hcarry_lt64]; omega
    rw [hnotult10]; simp only [Bool.false_eq_true, ↓reduceIte, BitVec.zero_or]
    rw [bv64_sub1_of_pos (by omega) (by omega : p' + 1 < 2 ^ 64), Nat.add_sub_cancel,
        bv64_sub1_ptr_eq ptr (p' + 1)]
    rcases fuel with _ | f'
    · omega
    · have hfl_step : lsFlushCarry (f' + 1) (p' + 1) carry out trunc =
          lsFlushCarry f' p' (carry / 10) ((carry % 10) :: out) trunc := by
        simp [lsFlushCarry, beq_false_of_ne (by omega : carry ≠ 0), show p' + 1 < 768 by omega]
      have hlo' : 10 ^ p' ≤ carry / 10 := by
        rw [Nat.pow_succ] at hlo; exact (Nat.le_div_iff_mul_le (by decide)).mpr hlo
      have hhi' : carry / 10 < 10 ^ (p' + 1) := by
        rw [Nat.pow_succ] at hhi; exact Nat.div_lt_of_lt_mul (by omega)
      have hread' : ∀ k, p' + 1 ≤ k → k < p' + 1 + ((carry % 10) :: out).length →
          (buf.set (p' + 1) (BitVec.ofNat 8 (carry % 10))).getD k 0#8 =
            BitVec.ofNat 8 (((carry % 10) :: out).getD (k - (p' + 1)) 0) := by
        intro k hk1 hk2
        by_cases hkeq : k = p' + 1
        · subst hkeq; rw [buf_set_getD_eq _ _ _ _ (by omega)]; simp
        · rw [buf_set_getD_ne _ _ _ _ _ (by omega)]
          have hr := hbuf_read k (by omega) (by simp at hk2; omega)
          have hsub : k - (p' + 1) = (k - (p' + 2)) + 1 := by omega
          rw [hsub]; simpa using hr
      exact ih f' (carry / 10) ((carry % 10) :: out) trunc
        (buf.set (p' + 1) (BitVec.ofNat 8 (carry % 10)))
        (by omega) (by omega) hlo' hhi' (by simp [hbuf_len]) (by simp; omega)
        (by intro d hd; simp at hd; rcases hd with rfl | hd; omega; exact hout_lt10 d hd)
        hread' (by simpa [hfl_step] using hPost)

/-! ## Phase 2: Right-to-Left Multiply-by-`2^s` Loop (Blocks 10..15) -/

private theorem ls_mul_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (ptr : BitVec 64) (ds : PureDecSeq) (padTail : List (BitVec 8)) (s delta : Nat)
    (hwf : ds.WF) (hs1 : 1 ≤ s) (hs60 : s ≤ 60) (hdelta : delta ≤ 19) :
    ∀ (rest : List Nat) (d carry : Nat) (out : List Nat) (trunc : Bool) (buf : List (BitVec 8)),
      d < 10 →
      (∀ x ∈ rest, x < 10) →
      rest.length < ds.digits.length →
      carry < 2 ^ s →
      buf.length = 768 →
      out.length = min (ds.digits.length + delta) 768 - min (rest.length + 1 + delta) 768 →
      (∀ x ∈ out, x < 10) →
      (∀ k, k ≤ rest.length → buf.getD k 0#8 = BitVec.ofNat 8 (ds.digits.getD k 0)) →
      ds.digits.take (rest.length + 1) = (d :: rest).reverse →
      (∀ j, rest.length + 1 + delta ≤ j → j < min (ds.digits.length + delta) 768 →
        buf.getD j 0#8 = BitVec.ofNat 8 (out.getD (j - (rest.length + 1 + delta)) 0)) →
      (∀ (vLast : Nat) (out1 : List Nat) (trunc1 : Bool) (buf1 : List (BitVec 8)),
        lsMulPass (d :: rest) s delta rest.length carry out trunc = (vLast / 10, out1, trunc1) →
        vLast < 10 * 2 ^ s →
        buf1.length = 768 →
        out1.length = min (ds.digits.length + delta) 768 - delta →
        (∀ x ∈ out1, x < 10) →
        (∀ j, delta ≤ j → j < min (ds.digits.length + delta) 768 →
          buf1.getD j 0#8 = BitVec.ofNat 8 (out1.getD (j - delta) 0)) →
        (ptsToU64 ptr .full (BitVec.ofNat 64 ds.digits.length) ∗
         ptsTo (ptr + 8#64) .full buf1 ∗
         ptsToU32 (ptr + 776#64) .full ds.dp ∗
         ptsToU8 (ptr + 780#64) .full (if trunc1 then 1#8 else 0#8) ∗
         ptsTo (ptr + 781#64) .full padTail) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg decSeqLeftShift_l2 ab post tailPost onExit 16
          [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 delta),
           .int .w64 (BitVec.ofNat 64 (vLast / 10)), .int .w64 (BitVec.ofNat 64 vLast)]) →
      (ptsToU64 ptr .full (BitVec.ofNat 64 ds.digits.length) ∗
       ptsTo (ptr + 8#64) .full buf ∗
       ptsToU32 (ptr + 776#64) .full ds.dp ∗
       ptsToU8 (ptr + 780#64) .full (if trunc then 1#8 else 0#8) ∗
       ptsTo (ptr + 781#64) .full padTail) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg decSeqLeftShift_l2 ab post tailPost onExit 12
        [.int .w64 ptr,
         .int .w64 (BitVec.ofNat 64 rest.length),
         .int .w64 (BitVec.ofNat 64 delta),
         .int .w64 (BitVec.ofNat 64 s),
         .int .w64 (BitVec.ofNat 64 carry),
         .int .w64 (ptr + 7#64),
         .int .w64 (ptr + 7#64 + BitVec.ofNat 64 delta),
         .int .w64 0xcccccccccccccccd#64,
         .int .w64 0xfffffffffffffff6#64,
         .int .w64 1#64] := by
  intro rest
  induction rest with
  | nil =>
    intro d carry out trunc buf hd _ hlen_lt hcarry_lt hbuf_len hout_len hout_lt10 hread_in hd_eq hread_out hExit
    have h10_2pow : 10 * 2 ^ s < 2 ^ 64 := by
      have hp : 2 ^ s ≤ 2 ^ 60 := Nat.pow_le_pow_right (by decide) hs60
      have h60 : 10 * 2 ^ 60 < 2 ^ 64 := by decide
      omega
    have hv_lt : d * 2 ^ s + carry < 10 * 2 ^ s := by
      have hm : d * 2 ^ s ≤ 9 * 2 ^ s := Nat.mul_le_mul_right _ (by omega)
      omega
    have hv_lt64 : d * 2 ^ s + carry < 2 ^ 64 := Nat.lt_trans hv_lt h10_2pow
    -- Block 12 -> Block 13
    refine wpBlockTerm_enter envCtx cfg decSeqLeftShift_l2 ab post tailPost onExit 12 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
    refine wpBlockTerm_enter envCtx cfg decSeqLeftShift_l2 ab post tailPost onExit 13 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_; v4_eval
    refine Entails.trans (by sep_perm)
      (wpOps_load_byte_at_erased _ _ _ _ _ _ _ _ _ (ptr + 8#64) .full buf 0
        (by v4_eval; simp) (by omega) ?_)
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToU64 ptr .full (BitVec.ofNat 64 ds.digits.length) ∗
       ptsTo (ptr + 8#64) .full buf ∗
       ptsToU32 (ptr + 776#64) .full ds.dp ∗
       ptsToU8 (ptr + 780#64) .full (if trunc then 1#8 else 0#8) ∗
       ptsTo (ptr + 781#64) .full padTail)) ?_
    refine wpOps_skipPure_direct rfl ?_; v4_eval
    have hbuf0 : buf.getD 0 0#8 = BitVec.ofNat 8 d := by
      rw [hread_in 0 (Nat.le_refl _)]
      have hd0 : ds.digits.getD 0 0 = d := by
        simp only [List.length_nil, Nat.zero_add, List.reverse_singleton] at hd_eq
        have h1 : (ds.digits.take 1)[0]? = some d := by rw [hd_eq]; rfl
        rw [List.getElem?_take_of_lt (by decide)] at h1
        rw [List.getD_eq_getElem?_getD, h1]; rfl
      rw [hd0]
    have hv_eq :
        ((buf.getD 0 0#8).zeroExtend 64 <<< ((BitVec.ofNat 64 s).toNat % 64)) + BitVec.ofNat 64 carry =
          BitVec.ofNat 64 (d * 2 ^ s + carry) := by
      rw [hbuf0]
      have hz : (BitVec.ofNat 8 d).zeroExtend 64 = BitVec.ofNat 64 d := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
      rw [hz, bv64_lsl_of_lt (by omega) (by omega), ← BitVec.ofNat_add]
    refine wpOps_umulh_erased _ _ _ _ _ _ _ _ _ _ (BitVec.ofNat 64 (d * 2 ^ s + carry)) 0xcccccccccccccccd#64
      (by v4_eval; rw [hv_eq]) ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
    rw [hv_eq, stepper_umulh_magic10_lsr3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv_lt64,
        bv64_madd_neg10_mod hv_lt64]
    have huge_f : BitVec.ule 0x300#64 (BitVec.ofNat 64 delta + BitVec.ofNat 64 ([] : List Nat).length) = false := by
      rw [show BitVec.ofNat 64 ([] : List Nat).length = 0#64 from rfl, BitVec.add_zero]
      simp [BitVec.ule, Nat.mod_eq_of_lt (by omega : delta < 2 ^ 64)]; omega
    rw [huge_f]; simp only [Bool.false_eq_true, ↓reduceIte]
    -- Block 10: store rem at buf[delta]
    refine wpBlockTerm_enter envCtx cfg decSeqLeftShift_l2 ab post tailPost onExit 10 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_; v4_eval
    have htr8 : BitVec.truncate 8 (BitVec.ofNat 64 ((d * 2 ^ s + carry) % 10)) =
        BitVec.ofNat 8 ((d * 2 ^ s + carry) % 10) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate_eq_setWidth]
    refine Entails.trans (by sep_perm)
      (wpOps_store_byte_at_erased _ _ _ _ _ _ _ _ _ _ (ptr + 8#64) buf delta
        (BitVec.ofNat 8 ((d * 2 ^ s + carry) % 10))
        (by v4_eval; simpa using bv64_add7_delta_add1_eq ptr delta 0)
        (by v4_eval; exact congrArg (Val.int .w8) htr8) (by omega) ?_)
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToU64 ptr .full (BitVec.ofNat 64 ds.digits.length) ∗
       ptsTo (ptr + 8#64) .full (buf.set delta (BitVec.ofNat 8 ((d * 2 ^ s + carry) % 10))) ∗
       ptsToU32 (ptr + 776#64) .full ds.dp ∗
       ptsToU8 (ptr + 780#64) .full (if trunc then 1#8 else 0#8) ∗
       ptsTo (ptr + 781#64) .full padTail)) ?_
    apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
    -- Block 11: idx = 0 -> exit to Block 16
    refine wpBlockTerm_enter envCtx cfg decSeqLeftShift_l2 ab post tailPost onExit 11 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
    exact hExit (d * 2 ^ s + carry) (((d * 2 ^ s + carry) % 10) :: out) trunc
      (buf.set delta (BitVec.ofNat 8 ((d * 2 ^ s + carry) % 10)))
      (by simp [lsMulPass, show delta < 768 by omega]) hv_lt (by simp [hbuf_len])
      (by simp only [List.length_cons, List.length_nil] at hout_len ⊢; omega)
      (by intro x hx; simp at hx; rcases hx with rfl | hx; omega; exact hout_lt10 x hx)
      (by
        intro j hj1 hj2
        by_cases hjeq : j = delta
        · subst hjeq; rw [buf_set_getD_eq _ _ _ _ (by omega)]; simp
        · rw [buf_set_getD_ne _ _ _ _ _ (by omega)]
          have hr := hread_out j (by simp; omega) hj2
          have hsub : j - delta = (j - (delta + 1)) + 1 := by omega
          have hr' : buf.getD j 0#8 = BitVec.ofNat 8 (out.getD (j - (delta + 1)) 0) := by
            simpa [List.length_nil, Nat.zero_add, Nat.add_comm] using hr
          rw [hsub, hr']; rfl)
  | cons d2 rest2 ih =>
    intro d carry out trunc buf hd hrest hlen_lt hcarry_lt hbuf_len hout_len hout_lt10 hread_in hd_eq hread_out hExit
    have hlen_le : ds.digits.length ≤ 768 := hwf.len_le
    have hk_lt : rest2.length + 1 < ds.digits.length := by simpa using hlen_lt
    have h10_2pow : 10 * 2 ^ s < 2 ^ 64 := by
      have hp : 2 ^ s ≤ 2 ^ 60 := Nat.pow_le_pow_right (by decide) hs60
      have h60 : 10 * 2 ^ 60 < 2 ^ 64 := by decide
      omega
    have hv_lt : d * 2 ^ s + carry < 10 * 2 ^ s := by
      have hm : d * 2 ^ s ≤ 9 * 2 ^ s := Nat.mul_le_mul_right _ (by omega)
      omega
    have hv_lt64 : d * 2 ^ s + carry < 2 ^ 64 := Nat.lt_trans hv_lt h10_2pow
    have hq_lt : (d * 2 ^ s + carry) / 10 < 2 ^ s := Nat.div_lt_of_lt_mul (by omega)
    let k := rest2.length + 1
    -- Block 12: k + 1 < 769 (true -> Block 13)
    refine wpBlockTerm_enter envCtx cfg decSeqLeftShift_l2 ab post tailPost onExit 12 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
    have hnotuge : BitVec.ule 0x301#64 (BitVec.ofNat 64 k + 1#64) = false := by
      rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      simp [BitVec.ule, Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64)]; omega
    rw [show (d2 :: rest2).length = k from rfl, hnotuge]; simp only [Bool.false_eq_true, ↓reduceIte]
    -- Block 13: load buf[k], compute v, q, rem
    refine wpBlockTerm_enter envCtx cfg decSeqLeftShift_l2 ab post tailPost onExit 13 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_; v4_eval
    refine Entails.trans (by sep_perm)
      (wpOps_load_byte_at_erased _ _ _ _ _ _ _ _ _ (ptr + 8#64) .full buf k
        (by v4_eval; simpa using bv64_add7_add1_eq ptr k) (by omega) ?_)
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToU64 ptr .full (BitVec.ofNat 64 ds.digits.length) ∗
       ptsTo (ptr + 8#64) .full buf ∗
       ptsToU32 (ptr + 776#64) .full ds.dp ∗
       ptsToU8 (ptr + 780#64) .full (if trunc then 1#8 else 0#8) ∗
       ptsTo (ptr + 781#64) .full padTail)) ?_
    refine wpOps_skipPure_direct rfl ?_; v4_eval
    have hbufk : buf.getD k 0#8 = BitVec.ofNat 8 d := by
      rw [hread_in k (by simp [k])]
      have hdk : ds.digits.getD k 0 = d := by
        have h1 : (ds.digits.take (k + 1))[k]? = some d := by
          have hrev := congrArg (·[k]?) hd_eq
          have hle_rev : (d2 :: rest2).reverse.length ≤ k := by simp [k]
          rw [List.reverse_cons, List.getElem?_append_right hle_rev,
              List.length_reverse, show k - (d2 :: rest2).length = 0 by simp [k],
              List.getElem?_cons_zero] at hrev
          exact hrev
        rw [List.getElem?_take_of_lt (by omega)] at h1
        rw [List.getD_eq_getElem?_getD, h1]; rfl
      rw [hdk]
    have hv_eq :
        ((buf.getD k 0#8).zeroExtend 64 <<< ((BitVec.ofNat 64 s).toNat % 64)) + BitVec.ofNat 64 carry =
          BitVec.ofNat 64 (d * 2 ^ s + carry) := by
      rw [hbufk]
      have hz : (BitVec.ofNat 8 d).zeroExtend 64 = BitVec.ofNat 64 d := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
      rw [hz, bv64_lsl_of_lt (by omega) (by omega), ← BitVec.ofNat_add]
    refine wpOps_umulh_erased _ _ _ _ _ _ _ _ _ _ (BitVec.ofNat 64 (d * 2 ^ s + carry)) 0xcccccccccccccccd#64
      (by v4_eval; rw [hv_eq]) ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
    rw [hv_eq, stepper_umulh_magic10_lsr3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv_lt64,
        bv64_madd_neg10_mod hv_lt64]
    -- Helper for Block 11 -> recurse to Block 12 with rest2, d2
    have h11 : ∀ (out' : List Nat) (trunc' : Bool) (buf' : List (BitVec 8)),
        buf'.length = 768 →
        out'.length = min (ds.digits.length + delta) 768 - min (rest2.length + 1 + delta) 768 →
        (∀ x ∈ out', x < 10) →
        (∀ j, j ≤ rest2.length → buf'.getD j 0#8 = BitVec.ofNat 8 (ds.digits.getD j 0)) →
        (∀ j, rest2.length + 1 + delta ≤ j → j < min (ds.digits.length + delta) 768 →
          buf'.getD j 0#8 = BitVec.ofNat 8 (out'.getD (j - (rest2.length + 1 + delta)) 0)) →
        (lsMulPass (d2 :: rest2) s delta rest2.length ((d * 2 ^ s + carry) / 10) out' trunc' =
          lsMulPass (d :: d2 :: rest2) s delta k carry out trunc) →
        (ptsToU64 ptr .full (BitVec.ofNat 64 ds.digits.length) ∗
         ptsTo (ptr + 8#64) .full buf' ∗
         ptsToU32 (ptr + 776#64) .full ds.dp ∗
         ptsToU8 (ptr + 780#64) .full (if trunc' then 1#8 else 0#8) ∗
         ptsTo (ptr + 781#64) .full padTail) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg decSeqLeftShift_l2 ab post tailPost onExit 11
          [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 k), .int .w64 (BitVec.ofNat 64 delta),
           .int .w64 (BitVec.ofNat 64 s), .int .w64 (BitVec.ofNat 64 ((d * 2 ^ s + carry) / 10)),
           .int .w64 (ptr + 7#64), .int .w64 (ptr + 7#64 + BitVec.ofNat 64 delta),
           .int .w64 0xcccccccccccccccd#64, .int .w64 0xfffffffffffffff6#64,
           .int .w64 1#64, .int .w64 (BitVec.ofNat 64 (d * 2 ^ s + carry))] := by
      intro out' trunc' buf' hb' ho' hlt' hri' hro' hstep
      refine wpBlockTerm_enter envCtx cfg decSeqLeftShift_l2 ab post tailPost onExit 11 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
      rw [bv64_sub1_of_pos (by omega : 1 ≤ k) (by omega : k < 2 ^ 64)]
      have hne0_k : (BitVec.ofNat 64 (k - 1) + 1#64 == 0#64) = false := by
        rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add,
            beq_eq_false_iff_ne]
        intro h; have ht := congrArg BitVec.toNat h
        simp [Nat.mod_eq_of_lt (by omega : k - 1 + 1 < 2 ^ 64)] at ht
      rw [hne0_k]; simp only [Bool.false_eq_true, ↓reduceIte, show k - 1 = rest2.length by omega]
      have htake2 : ds.digits.take (rest2.length + 1) = (d2 :: rest2).reverse := by
        have h1 : (ds.digits.take (k + 1)).take (rest2.length + 1) = (d :: d2 :: rest2).reverse.take (rest2.length + 1) :=
          congrArg (List.take (rest2.length + 1)) hd_eq
        rw [List.take_take, Nat.min_eq_left (by simp [k]), List.reverse_cons,
            List.take_left' (by simp)] at h1
        exact h1
      exact ih d2 ((d * 2 ^ s + carry) / 10) out' trunc' buf'
        (hrest d2 (List.mem_cons_self ..)) (fun x hx => hrest x (List.mem_cons_of_mem _ hx))
        (by omega) hq_lt hb' ho' hlt' hri' htake2 hro'
        (fun vL o1 t1 b1 hm1 => hExit vL o1 t1 b1 (by change lsMulPass (d :: d2 :: rest2) s delta k carry out trunc = _; rw [← hstep]; exact hm1))
    have huge_eq : BitVec.ule 0x300#64 (BitVec.ofNat 64 delta + BitVec.ofNat 64 k) =
        decide (768 ≤ k + delta) := by
      rw [← BitVec.ofNat_add]
      simp [BitVec.ule, Nat.mod_eq_of_lt (by omega : delta + k < 2 ^ 64), Nat.add_comm]
    rw [huge_eq]
    by_cases hge768 : 768 ≤ k + delta
    · simp only [hge768, decide_true, ↓reduceIte]
      -- Block 14: check rem == 0
      refine wpBlockTerm_enter envCtx cfg decSeqLeftShift_l2 ab post tailPost onExit 14 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
      have hrem0_eq : (BitVec.ofNat 64 ((d * 2 ^ s + carry) % 10) == 0#64) =
          decide ((d * 2 ^ s + carry) % 10 = 0) := by
        have hfin : ∀ j : Fin 10, (BitVec.ofNat 64 j.val == 0#64) = decide (j.val = 0) := by decide
        exact hfin ⟨_, Nat.mod_lt _ (by decide)⟩
      rw [hrem0_eq]
      have hnotlt : ¬(k + delta < 768) := by omega
      by_cases hrz : (d * 2 ^ s + carry) % 10 = 0
      · simp only [hrz, decide_true, ↓reduceIte]
        exact h11 out trunc buf hbuf_len
          (by simp only [List.length_cons] at hout_len; omega) hout_lt10
          (fun j hj => hread_in j (by simp; omega))
          (fun j hj1 hj2 => by omega)
          (by simp [lsMulPass, hnotlt, hrz, show k - 1 = rest2.length by omega])
      · simp only [hrz, decide_false, Bool.false_eq_true, ↓reduceIte]
        -- Block 15: store 1#8 to truncated
        refine wpBlockTerm_enter envCtx cfg decSeqLeftShift_l2 ab post tailPost onExit 15 _ _ _ _ rfl _ ?_
        refine wpOps_skipPure_direct rfl ?_; v4_eval
        refine Entails.trans (by sep_perm)
          (wpOps_store_u8_erased _ _ _ _ _ _ _ _ _ _ (ptr + 780#64) (if trunc then 1#8 else 0#8) 1#8
            rfl (by v4_eval; rfl) ?_)
        refine Entails.trans (by sep_perm : _ ⊢
          (ptsToU64 ptr .full (BitVec.ofNat 64 ds.digits.length) ∗
           ptsTo (ptr + 8#64) .full buf ∗
           ptsToU32 (ptr + 776#64) .full ds.dp ∗
           ptsToU8 (ptr + 780#64) .full (if true then 1#8 else 0#8) ∗
           ptsTo (ptr + 781#64) .full padTail)) ?_
        apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
        exact h11 out true buf hbuf_len
          (by simp only [List.length_cons] at hout_len; omega) hout_lt10
          (fun j hj => hread_in j (by simp; omega))
          (fun j hj1 hj2 => by omega)
          (by
            have hne0 : ((d * 2 ^ s + carry) % 10 != 0) = true := bne_iff_ne.mpr hrz
            simp [lsMulPass, hnotlt, hne0, show k - 1 = rest2.length by omega])
    · simp only [hge768, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hlt768 : k + delta < 768 := by omega
      -- Block 10: store rem at buf[k + delta]
      refine wpBlockTerm_enter envCtx cfg decSeqLeftShift_l2 ab post tailPost onExit 10 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_; v4_eval
      have htr8 : BitVec.truncate 8 (BitVec.ofNat 64 ((d * 2 ^ s + carry) % 10)) =
          BitVec.ofNat 8 ((d * 2 ^ s + carry) % 10) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate_eq_setWidth]
      refine Entails.trans (by sep_perm)
        (wpOps_store_byte_at_erased _ _ _ _ _ _ _ _ _ _ (ptr + 8#64) buf (k + delta)
          (BitVec.ofNat 8 ((d * 2 ^ s + carry) % 10))
          (by v4_eval; simpa using bv64_add7_delta_add1_eq ptr delta k)
          (by v4_eval; exact congrArg (Val.int .w8) htr8) (by omega) ?_)
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsToU64 ptr .full (BitVec.ofNat 64 ds.digits.length) ∗
         ptsTo (ptr + 8#64) .full (buf.set (k + delta) (BitVec.ofNat 8 ((d * 2 ^ s + carry) % 10))) ∗
         ptsToU32 (ptr + 776#64) .full ds.dp ∗
         ptsToU8 (ptr + 780#64) .full (if trunc then 1#8 else 0#8) ∗
         ptsTo (ptr + 781#64) .full padTail)) ?_
      apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
      exact h11 (((d * 2 ^ s + carry) % 10) :: out) trunc
        (buf.set (k + delta) (BitVec.ofNat 8 ((d * 2 ^ s + carry) % 10)))
        (by simp [hbuf_len]) (by simp only [List.length_cons] at hout_len ⊢; omega)
        (by intro x hx; simp at hx; rcases hx with rfl | hx; omega; exact hout_lt10 x hx)
        (by intro j hj; rw [buf_set_getD_ne _ _ _ _ _ (by omega)]; exact hread_in j (by simp; omega))
        (by
          intro j hj1 hj2
          by_cases hjeq : j = k + delta
          · subst hjeq; rw [buf_set_getD_eq _ _ _ _ (by omega)]; simp [k]
          · rw [buf_set_getD_ne _ _ _ _ _ (by omega)]
            have hr := hread_out j (by simp at hj1 ⊢; omega) hj2
            have hsub : j - (rest2.length + 1 + delta) = (j - (k + 1 + delta)) + 1 := by omega
            rw [hsub]; simpa using hr)
        (by simp [lsMulPass, hlt768, show k - 1 = rest2.length by omega])

/-! ## Phase 1: Lexicographic Comparison Loop (Blocks 2..8) -/

private theorem ls_lex_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (ptr digsPtr : BitVec 64) (ds : PureDecSeq) (buf padTail : List (BitVec 8)) (s : Nat)
    (hwf : ds.WF) (hs1 : 1 ≤ s) (hs60 : s ≤ 60)
    (hbuf_len : buf.length = 768)
    (hbuf_take : buf.take ds.digits.length = ds.digits.map (BitVec.ofNat 8)) :
    ∀ (remP5 : List Nat) (i : Nat),
      (base10Digits (5 ^ s)).drop i = remP5 →
      i + remP5.length = (base10Digits (5 ^ s)).length →
      i ≤ ds.digits.length →
      (let d0 := log10 (2 ^ s) + 1
       let delta := if digitsLtLex (ds.digits.drop i) remP5 then d0 - 1 else d0
       (ptsTo digsPtr .discarded leftShiftDigits271Atom.bytes ∗
        ptsToU64 ptr .full (BitVec.ofNat 64 ds.digits.length) ∗
        ptsTo (ptr + 8#64) .full buf ∗
        ptsToU32 (ptr + 776#64) .full ds.dp ∗
        ptsToU8 (ptr + 780#64) .full (if ds.truncated then 1#8 else 0#8) ∗
        ptsTo (ptr + 781#64) .full padTail) ⊢
       wpBlockTerm arm64V4Arch .erased envCtx cfg decSeqLeftShift_l2 ab post tailPost onExit 9
         [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 ds.digits.length),
          .int .w64 (BitVec.ofNat 64 delta), .int .w64 (BitVec.ofNat 64 s)]) →
      (ptsTo digsPtr .discarded leftShiftDigits271Atom.bytes ∗
       ptsToU64 ptr .full (BitVec.ofNat 64 ds.digits.length) ∗
       ptsTo (ptr + 8#64) .full buf ∗
       ptsToU32 (ptr + 776#64) .full ds.dp ∗
       ptsToU8 (ptr + 780#64) .full (if ds.truncated then 1#8 else 0#8) ∗
       ptsTo (ptr + 781#64) .full padTail) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg decSeqLeftShift_l2 ab post tailPost onExit 2
        [.int .w64 ptr,
         .int .w64 (BitVec.ofNat 64 ds.digits.length),
         .int .w64 (BitVec.ofNat 64 (log10 (2 ^ s) + 1)),
         .int .w64 (BitVec.ofNat 64 s),
         .int .w64 (ptr + 8#64),
         .int .w64 (0#64 - BitVec.ofNat 64 ds.digits.length),
         .int .w64 (0#64 - BitVec.ofNat 64 (base10Digits (5 ^ s)).length),
         .int .w64 (0#64 - BitVec.ofNat 64 (leftShiftStart s)),
         .int .w64 (digsPtr + BitVec.ofNat 64 (leftShiftStart s)),
         .int .w64 (BitVec.ofNat 64 i - 0x51c#64)] := by
  intro remP5
  induction remP5 with
  | nil =>
    intro i _ hsum _ hCont
    have hi_eq : i = (base10Digits (5 ^ s)).length := by simp at hsum; exact hsum
    refine wpBlockTerm_enter envCtx cfg decSeqLeftShift_l2 ab post tailPost onExit 2 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
    rw [bv64_neg_add_sub1308_eq, hi_eq, beq_self_eq_true]; simp only [↓reduceIte]
    simpa [digitsLtLex] using hCont
  | cons b restB ih =>
    intro i hdrop hsum hi_le hCont
    have hlen_le : ds.digits.length ≤ 768 := hwf.len_le
    have hspan_len := leftShift_span_len hs1 hs60
    have hlo0 := leftShiftOff_lo11 hs1 (by omega)
    have hlo1 := leftShiftOff_lo11 (by omega : 1 ≤ s + 1) (by omega : s + 1 ≤ 61)
    have hle1308 := leftShiftStart_le_1308 (s := s + 1) (by omega)
    have hmono := leftShiftStart_mono_succ hs60
    have hi_lt_span : i < (base10Digits (5 ^ s)).length := by simp at hsum; omega
    have hsi_lt1308 : leftShiftStart s + i < 1308 := by rw [hlo0, hlo1] at hspan_len; omega
    have hd0_pos : 1 ≤ log10 (2 ^ s) + 1 := by omega
    have hd0_lt : log10 (2 ^ s) + 1 < 20 := by
      have hfin : ∀ j : Fin 60, log10 (2 ^ (j.val + 1)) + 1 < 20 := by decide +kernel
      simpa [show s - 1 + 1 = s by omega] using hfin ⟨s - 1, by omega⟩
    -- Block 2: i != span -> Block 3
    refine wpBlockTerm_enter envCtx cfg decSeqLeftShift_l2 ab post tailPost onExit 2 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
    rw [bv64_neg_add_sub1308_eq]
    have hne_span : (BitVec.ofNat 64 i == BitVec.ofNat 64 (base10Digits (5 ^ s)).length) = false := by
      rw [beq_eq_false_iff_ne]; intro h
      have ht := congrArg BitVec.toNat h
      simp [Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : (base10Digits (5 ^ s)).length < 2 ^ 64)] at ht
      omega
    rw [hne_span]; simp only [Bool.false_eq_true, ↓reduceIte]
    -- Block 3: -start != i - 1308 -> Block 4
    refine wpBlockTerm_enter envCtx cfg decSeqLeftShift_l2 ab post tailPost onExit 3 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
    rw [bv64_sub1308_eq_neg_iff, ← BitVec.ofNat_add]
    have hne_1308 : (BitVec.ofNat 64 (leftShiftStart s + i) == 0x51c#64) = false := by
      rw [beq_eq_false_iff_ne]; intro h
      have ht := congrArg BitVec.toNat h
      simp [Nat.mod_eq_of_lt (by omega : leftShiftStart s + i < 2 ^ 64)] at ht
      omega
    rw [hne_1308]; simp only [Bool.false_eq_true, ↓reduceIte]
    -- Block 4: check i == len
    refine wpBlockTerm_enter envCtx cfg decSeqLeftShift_l2 ab post tailPost onExit 4 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
    rw [bv64_neg_add_sub1308_eq]
    have heq_len : (BitVec.ofNat 64 i == BitVec.ofNat 64 ds.digits.length) = decide (i = ds.digits.length) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
      constructor
      · intro h; have ht := congrArg BitVec.toNat h
        simp [Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : ds.digits.length < 2 ^ 64)] at ht; exact ht
      · intro h; rw [h]
    rw [heq_len]
    by_cases hi_eq : i = ds.digits.length
    · simp only [hi_eq, decide_true, ↓reduceIte]
      -- Block 8: d0 - 1 -> Block 9
      refine wpBlockTerm_enter envCtx cfg decSeqLeftShift_l2 ab post tailPost onExit 8 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
      rw [bv64_sub1_of_pos hd0_pos (by omega : log10 (2 ^ s) + 1 < 2 ^ 64)]
      have hdrop_nil : ds.digits.drop i = [] := List.drop_eq_nil_of_le (by omega)
      simpa [hdrop_nil, digitsLtLex] using hCont
    · simp only [hi_eq, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hi_lt : i < ds.digits.length := by omega
      -- Block 5: i != 768 -> Block 6
      refine wpBlockTerm_enter envCtx cfg decSeqLeftShift_l2 ab post tailPost onExit 5 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
      rw [bv64_sub1308_add_540]
      have hne_768 : (BitVec.ofNat 64 i == 0x300#64) = false := by
        rw [beq_eq_false_iff_ne]; intro h
        have ht := congrArg BitVec.toNat h
        simp [Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)] at ht; omega
      rw [hne_768]; simp only [Bool.false_eq_true, ↓reduceIte]
      -- Block 6: load digs[start + i] first, then buf[i], compare
      refine wpBlockTerm_enter envCtx cfg decSeqLeftShift_l2 ab post tailPost onExit 6 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_; v4_eval
      refine wpOps_load_byte_at_erased _ _ _ _ _ _ _ _ _ digsPtr .discarded leftShiftDigits271Atom.bytes
        (leftShiftStart s + i)
        (by v4_eval; rw [bv64_base_sub1308_add, ← BitVec.ofNat_add])
        (by rw [leftShiftDigits271_len]; exact hsi_lt1308) ?_
      refine wpOps_skipPure_direct rfl ?_; v4_eval
      refine Entails.trans (by sep_perm)
        (wpOps_load_byte_at_erased _ _ _ _ _ _ _ _ _ (ptr + 8#64) .full buf i
          (by v4_eval; exact bv64_base_sub1308_add1 (ptr + 8#64) (BitVec.ofNat 64 i)) (by omega) ?_)
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsTo digsPtr .discarded leftShiftDigits271Atom.bytes ∗
         ptsToU64 ptr .full (BitVec.ofNat 64 ds.digits.length) ∗
         ptsTo (ptr + 8#64) .full buf ∗
         ptsToU32 (ptr + 776#64) .full ds.dp ∗
         ptsToU8 (ptr + 780#64) .full (if ds.truncated then 1#8 else 0#8) ∗
         ptsTo (ptr + 781#64) .full padTail)) ?_
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
      have ha_eq : buf.getD i 0#8 = BitVec.ofNat 8 (ds.digits.getD i 0) := buf_getD_digit hbuf_take hi_lt
      have hb_eq : leftShiftDigits271Atom.bytes.getD (leftShiftStart s + i) 0#8 = BitVec.ofNat 8 b := by
        rw [leftShiftDigits271_getD hs1 hs60 hi_lt_span]
        have h1 : ((base10Digits (5 ^ s)).drop i).head? = some b := by rw [hdrop]; rfl
        rw [List.head?_drop] at h1
        rw [List.getD_eq_getElem?_getD, h1]; rfl
      have ha_lt10 : ds.digits.getD i 0 < 10 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt, Option.getD_some]
        exact hwf.lt10 _ (List.getElem_mem ..)
      have hb_lt10 : b < 10 := by
        have hmem : b ∈ base10Digits (5 ^ s) := by
          have h1 : b ∈ (base10Digits (5 ^ s)).drop i := by rw [hdrop]; exact List.mem_cons_self ..
          exact List.mem_of_mem_drop h1
        exact base10Digits_lt10 (5 ^ s) b hmem
      rw [ha_eq, hb_eq]
      have hdrop_ds : ds.digits.drop i = ds.digits.getD i 0 :: ds.digits.drop (i + 1) := by
        rw [List.drop_eq_getElem_cons hi_lt, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hi_lt, Option.getD_some]
      have heq_ab : ((BitVec.ofNat 8 (ds.digits.getD i 0)).zeroExtend 32 == (BitVec.ofNat 8 b).zeroExtend 32) =
          decide (ds.digits.getD i 0 = b) := by
        have hfin : ∀ ka kb : Fin 10,
            ((BitVec.ofNat 8 ka.val).zeroExtend 32 == (BitVec.ofNat 8 kb.val).zeroExtend 32) =
              decide (ka.val = kb.val) := by decide +kernel
        exact hfin ⟨_, ha_lt10⟩ ⟨_, hb_lt10⟩
      rw [heq_ab]
      by_cases hab : ds.digits.getD i 0 = b
      · simp only [hab, decide_true, ↓reduceIte]
        rw [bv64_sub1308_add1, ← BitVec.ofNat_add]
        have hdrop' : (base10Digits (5 ^ s)).drop (i + 1) = restB := by
          rw [← List.drop_drop, hdrop]; rfl
        have hCont' :
            (let d0 := log10 (2 ^ s) + 1
             let delta := if digitsLtLex (ds.digits.drop (i + 1)) restB then d0 - 1 else d0
             (ptsTo digsPtr .discarded leftShiftDigits271Atom.bytes ∗
              ptsToU64 ptr .full (BitVec.ofNat 64 ds.digits.length) ∗
              ptsTo (ptr + 8#64) .full buf ∗
              ptsToU32 (ptr + 776#64) .full ds.dp ∗
              ptsToU8 (ptr + 780#64) .full (if ds.truncated then 1#8 else 0#8) ∗
              ptsTo (ptr + 781#64) .full padTail) ⊢
             wpBlockTerm arm64V4Arch .erased envCtx cfg decSeqLeftShift_l2 ab post tailPost onExit 9
               [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 ds.digits.length),
                .int .w64 (BitVec.ofNat 64 delta), .int .w64 (BitVec.ofNat 64 s)]) := by
          dsimp only at hCont ⊢
          rw [hdrop_ds] at hCont
          simp only [digitsLtLex, hab, beq_self_eq_true, ↓reduceIte] at hCont
          exact hCont
        exact ih (i + 1) hdrop' (by simp at hsum; omega) (by omega) hCont'
      · simp only [hab, decide_false, Bool.false_eq_true, ↓reduceIte]
        -- Block 7: sbb d0 0 (!uge(a, b)) -> Block 9
        refine wpBlockTerm_enter envCtx cfg decSeqLeftShift_l2 ab post tailPost onExit 7 _ _ _ _ rfl _ ?_
        refine wpOps_skipPure_direct rfl ?_
        apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
        have huge_ab : BitVec.ule ((BitVec.ofNat 8 b).zeroExtend 32) ((BitVec.ofNat 8 (ds.digits.getD i 0)).zeroExtend 32) =
            decide (b ≤ ds.digits.getD i 0) := by
          have hfin : ∀ ka kb : Fin 10,
              BitVec.ule ((BitVec.ofNat 8 kb.val).zeroExtend 32) ((BitVec.ofNat 8 ka.val).zeroExtend 32) =
                decide (kb.val ≤ ka.val) := by decide +kernel
          exact hfin ⟨_, ha_lt10⟩ ⟨_, hb_lt10⟩
        rw [huge_ab, bv64_sbb_delta (log10 (2 ^ s) + 1) (decide (b ≤ ds.digits.getD i 0)) hd0_pos hd0_lt]
        have hlt_eq : (if decide (b ≤ ds.digits.getD i 0) = true then log10 (2 ^ s) + 1 else log10 (2 ^ s) + 1 - 1) =
            if digitsLtLex (ds.digits.drop i) (b :: restB) = true then log10 (2 ^ s) + 1 - 1 else log10 (2 ^ s) + 1 := by
          rw [hdrop_ds]; simp only [digitsLtLex, beq_false_of_ne hab, Bool.false_eq_true, ↓reduceIte]
          by_cases hlt : ds.digits.getD i 0 < b
          · have hnotle : ¬(b ≤ ds.digits.getD i 0) := by omega
            simp only [hlt, hnotle, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
          · have hle : b ≤ ds.digits.getD i 0 := by omega
            simp only [hlt, hle, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [hlt_eq]
        exact hCont

/-! ## Top-Level Entry WP for `DecimalSeq::left_shift` -/

theorem decSeqLeftShift_wp_ok
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (pl : LinkPlacement) (ptr : BitVec 64) (ds : PureDecSeq) (shift : Nat)
    (hs1 : 1 ≤ shift) (hs60 : shift ≤ 60) (hwf : ds.WF)
    (hOffs : envCtx.symAddr 0 = pl.atomAddr leftShiftOffs270Atom.id)
    (hDigs : envCtx.symAddr 1 = pl.atomAddr leftShiftDigits271Atom.id) :
    (RODataAtomLoaded leftShiftOffs270Atom pl ∗ RODataAtomLoaded leftShiftDigits271Atom pl ∗
     DecimalSeqAt ptr .full ds) ⊢
      wpFnTerm arm64V4Arch .erased envCtx cfg decSeqLeftShift_l2 ab
        (fun rets => |==> (allocaRes decSeqLeftShift_l2.allocas ab ∗
          (⌜rets = []⌝ ∗ (DecimalSeqAt ptr .full (pureDecimalLeftShift ds shift) ∗
            ⌜(pureDecimalLeftShift ds shift).WF⌝))))
        (fun _ => ⌜False⌝) onExit [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 shift)] := by
  dsimp only [wpFnTerm]
  have hwf_res : (pureDecimalLeftShift ds shift).WF := pureDecimalLeftShift_wf hwf hs1 hs60
  -- Unpack RODataAtomLoaded and DecimalSeqAt
  refine Entails.trans (sepConj_mono
    (roDataAtomLoaded_noRelocs (atom := leftShiftOffs270Atom) (pl := pl) (hlen := leftShiftOffs270_len))
    (sepConj_mono
      (roDataAtomLoaded_noRelocs (atom := leftShiftDigits271Atom) (pl := pl) (hlen := leftShiftDigits271_len))
      (by rw [decimalSeqAt_def]; exact Entails.refl _))) ?_
  rw [sepConj_comm (ptsTo (pl.atomAddr leftShiftOffs270Atom.id) .discarded _),
      sepConj_comm (ptsTo (pl.atomAddr leftShiftDigits271Atom.id) .discarded _),
      sepConj_assoc]
  apply sepImp_elim; apply sepExists_elim; intro buf
  apply sepExists_elim; intro padTail
  apply sepImp_intro
  refine Entails.trans (by sep_perm) ?_
  apply sepImp_elim; apply AtomSep.pure_elim
  rintro ⟨hlen_le, hbuf_len, hbuf_take, hpad_len, hva⟩
  apply sepImp_intro
  refine Entails.trans (by sep_perm : emp ∗ _ ⊢ _) ?_
  have hPost :
      DecimalSeqAt ptr .full (pureDecimalLeftShift ds shift) ⊢
        |==> (allocaRes decSeqLeftShift_l2.allocas ab ∗
          (⌜([] : List Val) = []⌝ ∗ (DecimalSeqAt ptr .full (pureDecimalLeftShift ds shift) ∗
            ⌜(pureDecimalLeftShift ds shift).WF⌝))) := by
    refine Entails.trans ?_ (AtomSep.bupd_intro _)
    dsimp only [allocaRes, decSeqLeftShift_l2, List.foldr]
    refine Entails.trans (by sep_perm : _ ⊢ emp ∗ (emp ∗ (_ ∗ emp)))
      (sepConj_mono_right _ (sepConj_mono (AtomSep.pure_intro rfl)
        (sepConj_mono (Entails.refl _) (AtomSep.pure_intro hwf_res))))
  -- Block 0: load len, check len == 0
  change _ ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg decSeqLeftShift_l2 ab _ _ onExit 0 _
  refine wpBlockTerm_enter envCtx cfg decSeqLeftShift_l2 ab _ _ onExit 0 _ _ _ _ rfl _ ?_
  refine Entails.trans (by sep_perm)
    (wpOps_load_u64_erased _ _ _ _ _ _ _ _ _ ptr .full (BitVec.ofNat 64 ds.digits.length) rfl ?_)
  refine wpOps_skipPure_direct rfl ?_
  apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
  have hlen0 : (BitVec.ofNat 64 ds.digits.length == 0#64) = ds.digits.isEmpty := by
    cases hd : ds.digits with
    | nil => rfl
    | cons _ rest =>
      simp only [List.length_cons, List.isEmpty_cons, beq_eq_false_iff_ne]
      intro h; have ht := congrArg BitVec.toNat h
      rw [hd] at hlen_le; simp at hlen_le
      simp [Nat.mod_eq_of_lt (by omega : rest.length + 1 < 2 ^ 64)] at ht
  rw [hlen0]
  cases hne : ds.digits.isEmpty
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hne_digs : ds.digits ≠ [] := by cases hd : ds.digits <;> simp [hd] at hne ⊢
    -- Block 1: load leftShiftOff s and leftShiftOff (s + 1)
    refine wpBlockTerm_enter envCtx cfg decSeqLeftShift_l2 ab _ _ onExit 1 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_; v4_eval
    rw [bv64_and_63_of_lt64 (by omega), hOffs, hDigs, bv64_shl1_eq_mul2 hs60]
    simp only [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    refine Entails.trans (by sep_perm)
      (wpOps_load_u16_at_erased _ _ _ _ _ _ _ _ _ (pl.atomAddr leftShiftOffs270Atom.id) .discarded
        leftShiftOffs270Atom.bytes (2 * shift) (leftShiftOff shift) (by v4_eval)
        (by rw [leftShiftOffs270_len]; omega) (leftShiftOffs270_slice hs1 (by omega)) ?_)
    refine wpOps_skipPure_direct rfl ?_; v4_eval
    refine wpOps_load_u16_at_erased _ _ _ _ _ _ _ _ _ (pl.atomAddr leftShiftOffs270Atom.id) .discarded
      leftShiftOffs270Atom.bytes (2 * (shift + 1)) (leftShiftOff (shift + 1))
      (by v4_eval; exact bv64_add2_mul2 hs60)
      (by rw [leftShiftOffs270_len]; omega) (leftShiftOffs270_slice (by omega) (by omega)) ?_
    -- Drop leftShiftOffs270Atom.bytes (no longer needed after Block 1!)
    refine Entails.trans (by sep_perm : _ ⊢
      ptsTo (pl.atomAddr leftShiftDigits271Atom.id) .discarded leftShiftDigits271Atom.bytes ∗
      ptsToU64 ptr .full (BitVec.ofNat 64 ds.digits.length) ∗
      ptsTo (ptr + 8#64) .full buf ∗
      ptsToU32 (ptr + 776#64) .full ds.dp ∗
      ptsToU8 (ptr + 780#64) .full (if ds.truncated then 1#8 else 0#8) ∗
      ptsTo (ptr + 781#64) .full padTail) ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
    have hlo0 := leftShiftOff_lo11 hs1 (by omega)
    have hlo1 := leftShiftOff_lo11 (by omega : 1 ≤ shift + 1) (by omega : shift + 1 ≤ 61)
    have hhi0 := leftShiftOff_hi5 hs1 hs60
    have hspan := leftShift_span_len hs1 hs60
    rw [zext16_and_0x7ff, zext16_and_0x7ff, zext16_lsr_11, hlo0, hlo1, hhi0]
    have hsub_span : BitVec.ofNat 64 (leftShiftStart shift) - BitVec.ofNat 64 (leftShiftStart (shift + 1)) =
        0#64 - BitVec.ofNat 64 (base10Digits (5 ^ shift)).length := by
      have hle := leftShiftStart_mono_succ hs60
      have hlen_eq : leftShiftStart (shift + 1) = leftShiftStart shift + (base10Digits (5 ^ shift)).length := by
        rw [hlo0, hlo1] at hspan; omega
      rw [hlen_eq, BitVec.ofNat_add]
      exact bv64_sub_add_cancel_neg _ _
    rw [hsub_span]
    have hinit_i : (0xfffffffffffffae4#64 : BitVec 64) = BitVec.ofNat 64 0 - 0x51c#64 := by decide
    rw [hinit_i]
    -- Phase 1 (`ls_lex_wp`) -> Block 9 -> Phase 2 (`ls_mul_wp`) -> Block 16 -> Phase 3/4
    refine ls_lex_wp envCtx cfg ab _ _ onExit ptr (pl.atomAddr leftShiftDigits271Atom.id)
      ds buf padTail shift hwf hs1 hs60 hbuf_len hbuf_take
      (base10Digits (5 ^ shift)) 0 rfl (by simp) (by omega) ?_
    -- Drop leftShiftDigits271Atom.bytes at Block 9
    dsimp only
    rw [List.drop_zero]
    let delta := lsDelta ds.digits shift
    refine Entails.trans (by sep_perm : _ ⊢
      ptsToU64 ptr .full (BitVec.ofNat 64 ds.digits.length) ∗
      ptsTo (ptr + 8#64) .full buf ∗
      ptsToU32 (ptr + 776#64) .full ds.dp ∗
      ptsToU8 (ptr + 780#64) .full (if ds.truncated then 1#8 else 0#8) ∗
      ptsTo (ptr + 781#64) .full padTail) ?_
    have hhead_nz : ds.digits.getD 0 0 ≠ 0 := hwf.head_nz hne_digs
    have hd_spec : delta ≤ shift ∧ delta ≤ 19 ∧
        10 ^ (ds.digits.length + delta - 1) ≤ decDigitsVal ds.digits * 2 ^ shift ∧
        decDigitsVal ds.digits * 2 ^ shift < 10 ^ (ds.digits.length + delta) :=
      lsDelta_spec hne_digs hwf.lt10 hhead_nz hs1 hs60
    have hdelta_le : delta ≤ 19 := hd_spec.2.1
    -- Block 9: setup for `ls_mul_wp` -> Block 12
    refine wpBlockTerm_enter envCtx cfg decSeqLeftShift_l2 ab _ _ onExit 9 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
    rw [bv64_insertBits_magic10]
    have hrev_ne : ds.digits.reverse ≠ [] := by simp [hne_digs]
    rcases hrev_eq : ds.digits.reverse with _ | ⟨dLast, restRev⟩
    · exact absurd hrev_eq hrev_ne
    have hrestRev_len : restRev.length = ds.digits.length - 1 := by
      have hl := congrArg List.length hrev_eq; simp at hl; omega
    have hlen_pos : 1 ≤ ds.digits.length := by
      cases hd : ds.digits with | nil => exact absurd hd hne_digs | cons _ _ => simp
    rw [bv64_sub1_of_pos hlen_pos (by omega : ds.digits.length < 2 ^ 64), ← hrestRev_len]
    have hdLast_lt : dLast < 10 := hwf.lt10 dLast (List.mem_reverse.mp (by rw [hrev_eq]; exact List.mem_cons_self ..))
    have hrestRev_lt : ∀ x ∈ restRev, x < 10 := fun x hx =>
      hwf.lt10 x (List.mem_reverse.mp (by rw [hrev_eq]; exact List.mem_cons_of_mem _ hx))
    have htake_all : ds.digits.take (restRev.length + 1) = (dLast :: restRev).reverse := by
      rw [show restRev.length + 1 = ds.digits.length by omega, List.take_length, ← hrev_eq, List.reverse_reverse]
    refine ls_mul_wp envCtx cfg ab _ _ onExit ptr ds padTail shift delta hwf hs1 hs60 hdelta_le
      restRev dLast 0 [] ds.truncated buf hdLast_lt hrestRev_lt (by omega)
      (Nat.pow_pos (by decide)) hbuf_len (by simp [show restRev.length + 1 = ds.digits.length by omega])
      (by simp) (fun k hk => buf_getD_digit hbuf_take (by omega)) htake_all
      (fun j hj1 hj2 => by omega) ?_
    -- Continuation at Block 16
    intro vLast out1 trunc1 buf1 hmul1 hv1 hbuf1_len hout1_len hout1_lt10 hread1_out
    have hmul_full :
        lsMulPass ds.digits.reverse shift delta (ds.digits.length - 1) 0 [] ds.truncated =
          (vLast / 10, out1, trunc1) := by
      rwa [hrev_eq, ← hrestRev_len]
    have hmp := lsMulPass_val_prop ds.digits shift delta ds.truncated hwf.lt10
    dsimp only at hmp
    rw [hmul_full] at hmp
    rcases hmp with ⟨_, dc1, dr1, hlen_dc1, hdr1_lt, hval1⟩
    dsimp only at hlen_dc1 hval1
    have hrem_lt_powL : decDigitsVal out1 * 10 ^ dc1 + dr1 < 10 ^ ds.digits.length := by
      have ho := decDigitsVal_lt_pow10 hout1_lt10
      have h1 : (decDigitsVal out1 + 1) * 10 ^ dc1 ≤ 10 ^ out1.length * 10 ^ dc1 :=
        Nat.mul_le_mul_right _ ho
      rw [← Nat.pow_add, hlen_dc1, Nat.add_mul, Nat.one_mul] at h1; omega
    have h10_2pow : 10 * 2 ^ shift < 2 ^ 64 := by
      have hp : 2 ^ shift ≤ 2 ^ 60 := Nat.pow_le_pow_right (by decide) hs60
      have h60 : 10 * 2 ^ 60 < 2 ^ 64 := by decide
      omega
    have hv1_lt64 : vLast < 2 ^ 64 := Nat.lt_trans hv1 h10_2pow
    -- Block 16: check vLast ≥ 10
    refine wpBlockTerm_enter envCtx cfg decSeqLeftShift_l2 ab _ _ onExit 16 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
    have hge10 : BitVec.ule 10#64 (BitVec.ofNat 64 vLast) = decide (10 ≤ vLast) := by
      simp [BitVec.ule, Nat.mod_eq_of_lt hv1_lt64]
    rw [hge10]
    have hs_mod : shift % 64 = shift := Nat.mod_eq_of_lt (by omega)
    by_cases h10 : 10 ≤ vLast
    · simp only [h10, decide_true, ↓reduceIte]
      have hc1_pos : 1 ≤ vLast / 10 := by omega
      have hdelta_pos : 1 ≤ delta := by
        cases hd0 : delta with
        | zero =>
          rw [hd0, Nat.add_zero] at hd_spec
          have h1 : 1 * 10 ^ ds.digits.length ≤ (vLast / 10) * 10 ^ ds.digits.length :=
            Nat.mul_le_mul_right _ hc1_pos
          omega
        | succ _ => omega
      have hc1_lo : 10 ^ (delta - 1) ≤ vLast / 10 := by
        apply Nat.le_of_not_lt; intro hlt_c
        have h1 : (vLast / 10 + 1) * 10 ^ ds.digits.length ≤ 10 ^ (delta - 1) * 10 ^ ds.digits.length :=
          Nat.mul_le_mul_right _ hlt_c
        rw [← Nat.pow_add, show delta - 1 + ds.digits.length = ds.digits.length + delta - 1 by omega,
            Nat.add_mul, Nat.one_mul] at h1
        omega
      have hc1_hi : vLast / 10 < 10 ^ ((delta - 1) + 1) := by
        rw [show delta - 1 + 1 = delta by omega]
        apply Nat.lt_of_not_ge; intro hge_c
        have h1 : 10 ^ delta * 10 ^ ds.digits.length ≤ (vLast / 10) * 10 ^ ds.digits.length :=
          Nat.mul_le_mul_right _ hge_c
        rw [← Nat.pow_add, Nat.add_comm delta ds.digits.length] at h1
        omega
      -- Block 22: setup for `ls_flush_wp` -> Block 25
      refine wpBlockTerm_enter envCtx cfg decSeqLeftShift_l2 ab _ _ onExit 22 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
      rw [bv64_insertBits_magic10, bv64_delta_add_ptr_add7,
          bv64_sub1_of_pos hdelta_pos (by omega : delta < 2 ^ 64)]
      have hls_eq : pureDecimalLeftShift ds shift =
          let p := lsFlushCarry (delta + 25) (delta - 1) (vLast / 10) out1 trunc1
          { digits := trimTrailingZeros p.1, dp := ds.dp + BitVec.ofNat 32 delta, truncated := p.2 } := by
        unfold pureDecimalLeftShift
        simp only [hs_mod, hne, Bool.false_eq_true, ↓reduceIte]
        change (let (c, o1, t1) := lsMulPass ds.digits.reverse shift delta (ds.digits.length - 1) 0 [] ds.truncated
          let (o2, t2) := if c == 0 then (o1, t1) else lsFlushCarry (delta + 25) (delta - 1) c o1 t1
          ({ digits := trimTrailingZeros o2, dp := ds.dp + BitVec.ofNat 32 delta, truncated := t2 } : PureDecSeq)) = _
        rw [hmul_full]
        simp [beq_false_of_ne (by omega : vLast / 10 ≠ 0)]
      have hsucc_d : delta - 1 + 1 = delta := by omega
      simpa [hsucc_d] using
        ls_flush_wp envCtx cfg ab _ _ onExit ptr ds padTail delta hwf hne_digs hdelta_le hpad_len hva
          (delta - 1) (delta + 25) (vLast / 10) out1 trunc1 buf1
          (by omega) (by omega) hc1_lo hc1_hi hbuf1_len (by omega) hout1_lt10
          (fun j hj1 hj2 => by simpa [hsucc_d] using hread1_out j (by omega) (by omega))
          (by simpa [hsucc_d, ← hls_eq] using hPost)
    · simp only [h10, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hc1_zero : vLast / 10 = 0 := by omega
      have hdelta0 : delta = 0 := by
        rw [hc1_zero, Nat.zero_mul, Nat.zero_add] at hval1
        cases hd0 : delta with
        | zero => rfl
        | succ d' =>
          have hge1 : 10 ^ ds.digits.length ≤ 10 ^ (ds.digits.length + (d' + 1) - 1) :=
            Nat.pow_le_pow_right (by decide) (by omega)
          rw [hd0] at hd_spec; omega
      have hbuf1_take : buf1.take out1.length = out1.map (BitVec.ofNat 8) :=
        take_eq_map_of_getD (by omega) (fun k hk => by simpa [hdelta0] using hread1_out k (by omega) (by omega))
      have hls_eq : pureDecimalLeftShift ds shift =
          { digits := trimTrailingZeros out1, dp := ds.dp + BitVec.ofNat 32 delta, truncated := trunc1 } := by
        unfold pureDecimalLeftShift
        simp only [hs_mod, hne, Bool.false_eq_true, ↓reduceIte]
        change (let (c, o1, t1) := lsMulPass ds.digits.reverse shift delta (ds.digits.length - 1) 0 [] ds.truncated
          let (o2, t2) := if c == 0 then (o1, t1) else lsFlushCarry (delta + 25) (delta - 1) c o1 t1
          ({ digits := trimTrailingZeros o2, dp := ds.dp + BitVec.ofNat 32 delta, truncated := t2 } : PureDecSeq)) = _
        rw [hmul_full, hc1_zero]; rfl
      exact ls_tail_wp envCtx cfg ab _ _ onExit ptr ds padTail delta out1 trunc1 buf1
        hwf hne_digs hdelta_le hpad_len hva hbuf1_len (by omega) hout1_lt10 hbuf1_take
        (by rw [← hls_eq]; exact hPost)
  · simp only [↓reduceIte]
    -- Block 21: ds.digits.isEmpty = true -> ret [] (unchanged)
    refine wpBlockTerm_enter envCtx cfg decSeqLeftShift_l2 ab _ _ onExit 21 _ _ _ _ rfl _ ?_
    apply wpOps_nil_erased; apply wpTerm_ret_erased; v4_eval
    have hls_eq : pureDecimalLeftShift ds shift = ds := by unfold pureDecimalLeftShift; simp [hne]
    refine Entails.trans (by sep_perm : _ ⊢
      ptsToU64 ptr .full (BitVec.ofNat 64 ds.digits.length) ∗
      ptsTo (ptr + 8#64) .full buf ∗
      ptsToU32 (ptr + 776#64) .full ds.dp ∗
      ptsToU8 (ptr + 780#64) .full (if ds.truncated then 1#8 else 0#8) ∗
      ptsTo (ptr + 781#64) .full padTail) ?_
    refine Entails.trans ?_ (by simpa [hls_eq] using hPost)
    rw [decimalSeqAt_def]
    refine Entails.trans ?_ (sepExists_intro _ buf)
    refine Entails.trans ?_ (sepExists_intro _ padTail)
    refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
      (sepConj_mono (AtomSep.pure_intro ⟨hlen_le, hbuf_len, hbuf_take, hpad_len, hva⟩) (Entails.refl _))

end VerifiedLibraries.RustStd
