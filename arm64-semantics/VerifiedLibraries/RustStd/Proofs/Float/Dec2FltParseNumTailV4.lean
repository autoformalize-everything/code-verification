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
public import VerifiedLibraries.RustStd.Proofs.Pure.Float.Dec2FltModel
public import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltBase
public import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltV4
public import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltV4Ops
public import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltParseNumV4

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.RustStd.Pure.Float.Dec2Flt

/-! ## 1. `Option<Number>` Separation-Logic Layout (Definitionally Equal to `OptionNumberAt`) -/

@[expose] def PnOptionAt (ptr : BitVec 64) (opt : Option PureNumber) : SepProp :=
  match opt with
  | some num =>
    ptsToU64 ptr .full num.exponent ∗
    ptsToU64 (ptr + 8#64) .full num.mantissa ∗
    ptsToU8 (ptr + 16#64) .full 0#8 ∗
    ptsToU8 (ptr + 17#64) .full (if num.manyDigits then 1#8 else 0#8) ∗
    ptsToUninit (ptr + 18#64) 6
  | none =>
    ptsToUninit ptr 17 ∗
    ptsToU8 (ptr + 17#64) .full 2#8 ∗
    ptsToUninit (ptr + 18#64) 6

/-! ## 2. Standalone BitVec & Pure Arithmetic Lemmas -/

theorem pn_bv8_sub48_eq_ofNat {b : BitVec 8} (hd : isAsciiDigitB b = true) :
    BitVec.zeroExtend 64 (b - 0x30#8) = BitVec.ofNat 64 (b.toNat - 0x30) := by
  revert b hd; decide

theorem pn_bv8_sub48_gt9_iff (b : BitVec 8) :
    BitVec.ult 9#32 (BitVec.zeroExtend 32 b - 0x30#32) = !isAsciiDigitB b := by
  revert b; decide

theorem pn_bv8_sub48_le9_iff (b : BitVec 8) :
    (!BitVec.ult 9#32 (BitVec.zeroExtend 32 b - 0x30#32)) = isAsciiDigitB b := by
  revert b; decide

theorem pn_bv8_sub48_trunc8_zext64 {b : BitVec 8} (hd : isAsciiDigitB b = true) :
    BitVec.zeroExtend 64 (BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b - 0x30#32))) =
      BitVec.zeroExtend 64 (b - 0x30#8) := by
  revert b hd; decide

theorem pn_bv8_sub48_zext64 {b : BitVec 8} (hd : isAsciiDigitB b = true) :
    BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b - 0x30#32) =
      BitVec.ofNat 64 (b.toNat - 0x30) := by
  revert b hd; decide

theorem pn_bv8_zext32_eq_iff (b c : BitVec 8) :
    (BitVec.zeroExtend 32 b == BitVec.zeroExtend 32 c) = (b == c) := by
  cases h : (b == c)
  · have hne : b ≠ c := ne_of_beq_false h
    apply beq_false_of_ne
    intro heq
    apply hne
    apply BitVec.eq_of_toNat_eq
    have ht := congrArg BitVec.toNat heq
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth] at ht
    have hb := b.isLt; have hc := c.isLt
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht
    exact ht
  · rw [beq_iff_eq.mp h]; simp

theorem pn_bv8_zext64_trunc32 (b : BitVec 8) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 b) = BitVec.zeroExtend 32 b := by
  revert b; decide

theorem pn_bv64_eq_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a == BitVec.ofNat 64 b) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · have hne : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun heq => by
      have ht := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at ht
      exact h ht
    simp [beq_false_of_ne hne, h]

theorem pn_bv64_add_ofNat_succ (p : BitVec 64) (a : Nat) :
    p + BitVec.ofNat 64 a + 1#64 = p + BitVec.ofNat 64 (a + 1) := by
  rw [BitVec.ofNat_add]; bv_omega

theorem pn_bv64_sub1_of_pos {n : Nat} (h1 : 1 ≤ n) (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n - 1#64 = BitVec.ofNat 64 (n - 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : n - 1 < 2 ^ 64)]
  change (18446744073709551616 - 1 + n) % 18446744073709551616 = n - 1
  have hlt' : n < 18446744073709551616 := hlt
  omega

theorem pn_bv64_ofNat_add_zero (p : BitVec 64) : p + 0#64 = p := BitVec.add_zero p

theorem pn_bv64_add_assoc_ofNat (p : BitVec 64) (a b : Nat) :
    p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.ofNat_add]; bv_omega

private theorem pn_bv64_sret_16_1 (sret : BitVec 64) : sret + 16#64 + 1#64 = sret + 17#64 := by bv_omega
private theorem pn_bv64_sret_17_1 (sret : BitVec 64) : sret + 17#64 + 1#64 = sret + 18#64 := by bv_omega
private theorem pn_bv64_sret_8_8 (sret : BitVec 64) : sret + 8#64 + 8#64 = sret + 16#64 := by bv_omega
private theorem pn_bv64_sret_16_2 (sret : BitVec 64) : sret + 16#64 + 2#64 = sret + 18#64 := by bv_omega

private theorem pn_bv64_sge20_iff (n : Nat) (hn : n < 2 ^ 62) :
    BitVec.sle 20#64 (BitVec.ofNat 64 n) = decide (20 ≤ n) := by
  rw [BitVec.sle_eq_decide]
  have hto : (BitVec.ofNat 64 n).toInt = (n : Int) := by
    rw [← BitVec.ofInt_natCast, BitVec.toInt_ofInt]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  rw [hto, show (20#64 : BitVec 64).toInt = 20 from rfl]
  simp only [show ((20 : Int) ≤ (n : Int)) ↔ 20 ≤ n by omega]

private theorem pn_bv64_cap_const :
    bvInsertBits 48 16 (bvInsertBits 32 16 0xffffffffa763ffff#64 0x000000000000b6b3#64)
      0x0000000000000de0#64 = BitVec.ofNat 64 999999999999999999 := by
  decide

private theorem pn_bv64_ule_cap_iff (n : Nat) (hn : n < 2 ^ 64) :
    BitVec.ule (BitVec.ofNat 64 n) (BitVec.ofNat 64 999999999999999999) =
      decide (n ≤ 999999999999999999) := by
  rw [BitVec.ule_eq_decide]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt (by decide : 999999999999999999 < 2 ^ 64)]

private theorem pn_bv64_ofInt_slt1_iff {z : Int} (hlo : -(2 ^ 63 : Int) ≤ z) (hhi : z < 2 ^ 63) :
    BitVec.slt (BitVec.ofInt 64 z) 1#64 = decide (z ≤ 0) := by
  rw [BitVec.slt_eq_decide]
  have hto : (BitVec.ofInt 64 z).toInt = z := by
    rw [BitVec.toInt_ofInt]
    rw [Int.bmod_eq_of_le (by simpa using hlo) (by simpa using hhi)]
  rw [hto, show (1#64 : BitVec 64).toInt = 1 from rfl]
  by_cases h : z ≤ 0 <;> simp [h, show (z < 1) ↔ (z ≤ 0) by omega]

private theorem pn_bv64_ofInt_sle0_iff {z : Int} (hlo : -(2 ^ 63 : Int) ≤ z) (hhi : z < 2 ^ 63) :
    BitVec.sle (BitVec.ofInt 64 z) 0#64 = decide (z ≤ 0) := by
  rw [BitVec.sle_eq_decide]
  have hto : (BitVec.ofInt 64 z).toInt = z := by
    rw [BitVec.toInt_ofInt]
    rw [Int.bmod_eq_of_le (by simpa using hlo) (by simpa using hhi)]
  rw [hto, show (0#64 : BitVec 64).toInt = 0 from rfl]

private theorem pn_bv64_ofNat_sub_19 (n : Nat) :
    BitVec.ofNat 64 n - 19#64 = BitVec.ofInt 64 ((n : Int) - 19) := by
  rw [show (19#64 : BitVec 64) = -BitVec.ofInt 64 (-19) from rfl,
      BitVec.sub_neg, ← BitVec.ofInt_natCast, ← BitVec.ofInt_add]
  congr 1

private theorem pn_bv64_ofInt_sub_one (z : Int) :
    BitVec.ofInt 64 z - 1#64 = BitVec.ofInt 64 (z - 1) := by
  rw [show (1#64 : BitVec 64) = -BitVec.ofInt 64 (-1) from rfl,
      BitVec.sub_neg, ← BitVec.ofInt_add]
  congr 1

private theorem pn_bv64_sub_zero (x : BitVec 64) : x - 0#64 = x := BitVec.sub_zero x

private theorem pn_bv64_zero_sub (x : BitVec 64) : 0#64 - x = -x := by bv_omega

private theorem pn_bv64_add_neg_sub_neg (a b : BitVec 64) :
    0#64 - a - (0#64 - b) = b - a := by bv_omega

private theorem pn_bv64_neg_add_one (n : Nat) (h1 : 1 ≤ n) (hlt : n < 2 ^ 64) :
    (0#64 - BitVec.ofNat 64 n) + 1#64 = 0#64 - BitVec.ofNat 64 (n - 1) := by
  rw [← pn_bv64_sub1_of_pos h1 hlt]; bv_omega

private theorem pn_bv64_ovf_addU_neg (n : Nat) (h1 : 1 ≤ n) (hlt : n < 2 ^ 64) :
    decide (2 ^ 64 ≤ (0#64 - BitVec.ofNat 64 n).toNat + (1#64).toNat) = decide (n = 1) := by
  by_cases h : n = 1
  · subst h; decide
  · have hpos : (0#64 - BitVec.ofNat 64 n).toNat = 2 ^ 64 - n := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      have hlt' : n < 18446744073709551616 := hlt
      change (18446744073709551616 - n + 0) % 18446744073709551616 = 18446744073709551616 - n
      omega
    simp only [h, decide_false, decide_eq_false_iff_not]
    rw [hpos, show (1#64 : BitVec 64).toNat = 1 from rfl]
    omega

private theorem pn_bv64_sub_of_le {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : a - b < 2 ^ 64)]
  have ha' : a < 18446744073709551616 := ha
  omega

private theorem pn_bv64_sub_neg_eq_neg (a b : Nat) (hle : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 (a - b) - BitVec.ofNat 64 a = -BitVec.ofNat 64 b := by
  rw [← pn_bv64_sub_of_le hle ha]; bv_omega

private theorem pn_val_select_w32 (c : Bool) (a b : BitVec W.w32.bits) :
    Val.asInt .w32
      (if (if c = true then Val.int .w32 a else Val.int .w32 b).ty = .int .w32
       then (if c = true then Val.int .w32 a else Val.int .w32 b)
       else Val.default (.int .w32)) =
      if c = true then a else b := by
  cases c <;> simp [Val.ty, Val.asInt]

private theorem pn_val_select_bool (c a b : Bool) :
    (if (if c = true then Val.bool a else Val.bool b).ty = .bool
     then (if c = true then Val.bool a else Val.bool b)
     else Val.default .bool) = Val.bool (if c = true then a else b) := by
  cases c <;> simp [Val.ty]

private theorem pn_pack_w16 (many : Bool) :
    Val.encodeLE .w16
      (.int .w16 (bvInsertBits 8 8 (BitVec.zeroExtend 16 (0#8 : BitVec 8))
        (BitVec.zeroExtend 16 (BitVec.truncate 8 (if many then 1#64 else 0#64))))) =
      [0#8, if many then 1#8 else 0#8] := by
  cases many <;> decide

theorem foldDigits64_append (acc : BitVec 64) (xs ys : List (BitVec 8)) :
    foldDigits64 acc (xs ++ ys) = foldDigits64 (foldDigits64 acc xs) ys :=
  List.foldl_append

theorem foldDigits64_step_digit {b : BitVec 8} (hd : isAsciiDigitB b = true) (n : Nat) :
    BitVec.ofNat 64 n * 10#64 + BitVec.zeroExtend 64 (b - 0x30#8) =
      BitVec.ofNat 64 (n * 10 + (b.toNat - 0x30)) := by
  rw [pn_bv8_sub48_eq_ofNat hd,
      show (10#64 : BitVec 64) = BitVec.ofNat 64 10 from rfl,
      ← BitVec.ofNat_mul, ← BitVec.ofNat_add]

theorem foldDigits64_eight_swar (acc : BitVec 64) (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8)
    (d0 : isAsciiDigitB b0 = true) (d1 : isAsciiDigitB b1 = true)
    (d2 : isAsciiDigitB b2 = true) (d3 : isAsciiDigitB b3 = true)
    (d4 : isAsciiDigitB b4 = true) (d5 : isAsciiDigitB b5 = true)
    (d6 : isAsciiDigitB b6 = true) (d7 : isAsciiDigitB b7 = true) :
    let u := Arm64.word64OfBytesLE [b0, b1, b2, b3, b4, b5, b6, b7] 0 + 0xcfcfcfcfcfcfcfd0#64
    let p1 := (u * 10#64) + (u >>> 8)
    let m := ((p1 &&& 0xff000000ff#64) * 0x000f424000000064#64) +
             (((p1 >>> 16) &&& 0xff000000ff#64) * 0x0000271000000001#64)
    acc * 100000000#64 + (m >>> 32) = foldDigits64 acc [b0, b1, b2, b3, b4, b5, b6, b7] := by
  intro u p1 m
  have hm_comm : m =
      (((p1 >>> 16) &&& 0xff000000ff#64) * 0x0000271000000001#64) +
      ((p1 &&& 0xff000000ff#64) * 0x000f424000000064#64) := BitVec.add_comm _ _
  have hpack := swar8_pack_val b0 b1 b2 b3 b4 b5 b6 b7 d0 d1 d2 d3 d4 d5 d6 d7
  dsimp only at hpack
  have hacc : acc = BitVec.ofNat 64 acc.toNat := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [hm_comm, hpack]
  conv => lhs; rw [hacc, show (100000000#64 : BitVec 64) = BitVec.ofNat 64 100000000 from rfl,
    ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  dsimp only [foldDigits64, List.foldl_cons, List.foldl_nil]
  rw [show acc * 10#64 = BitVec.ofNat 64 acc.toNat * 10#64 by rw [← hacc],
      foldDigits64_step_digit d0, foldDigits64_step_digit d1,
      foldDigits64_step_digit d2, foldDigits64_step_digit d3,
      foldDigits64_step_digit d4, foldDigits64_step_digit d5,
      foldDigits64_step_digit d6, foldDigits64_step_digit d7]
  congr 1; dsimp only [decDigitsVal, List.map, List.foldl]; omega

theorem pn_spanBytes_eq_append (p : BitVec 8 → Bool) (xs : List (BitVec 8)) :
    (spanBytes p xs).1 ++ (spanBytes p xs).2 = xs := by
  induction xs with
  | nil => rfl
  | cons b rest ih =>
    simp only [spanBytes]
    split
    · simp only [List.cons_append]; exact congrArg (b :: ·) ih
    · rfl

private theorem pn_digits_le_len {bs intBytes afterInt fracBytes : List (BitVec 8)}
    (hsp : spanBytes isAsciiDigitB bs = (intBytes, afterInt))
    (hfrac : fracBytes =
      (match afterInt with | 0x2e#8 :: afterDot => spanBytes isAsciiDigitB afterDot | _ => ([], afterInt)).1) :
    intBytes.length + fracBytes.length ≤ bs.length := by
  have hbs_len : intBytes.length + afterInt.length = bs.length := by
    have h := congrArg List.length (pn_spanBytes_eq_append isAsciiDigitB bs)
    rw [hsp, List.length_append] at h; exact h
  rw [hfrac]
  cases afterInt with
  | nil => simp at hbs_len ⊢; omega
  | cons c ad =>
    by_cases hc : c = 0x2e#8
    · subst hc
      have hlen := congrArg List.length (pn_spanBytes_eq_append isAsciiDigitB ad)
      rw [List.length_append] at hlen
      simp at hbs_len ⊢; omega
    · have hnil : (match c :: ad with | 0x2e#8 :: afterDot => spanBytes isAsciiDigitB afterDot | _ => ([], c :: ad)).1 = [] := by
        split
        · next _ h => injection h with h1 _; exact absurd h1 hc
        · rfl
      rw [hnil]; simp at hbs_len ⊢; omega

theorem pn_spanBytes_fst_all (p : BitVec 8 → Bool) (xs : List (BitVec 8)) :
    ∀ b ∈ (spanBytes p xs).1, p b = true := by
  induction xs with
  | nil => intro _ h; cases h
  | cons x rest ih =>
    simp only [spanBytes]
    split
    · next hx =>
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact hx
      · exact ih b hb'
    · intro _ h; cases h

theorem pn_spanBytes_snd_head_false (p : BitVec 8 → Bool) (xs : List (BitVec 8)) :
    ∀ b tail, (spanBytes p xs).2 = b :: tail → p b = false := by
  induction xs with
  | nil => intro _ _ h; cases h
  | cons x rest ih =>
    simp only [spanBytes]
    split
    · exact ih
    · next hx =>
      intro b tail h
      injection h with h1 _; subst h1
      exact Bool.eq_false_iff.mpr hx

private theorem pn_leadZeros_le_lzDot (bs : List (BitVec 8)) :
    let (intBytes, afterInt) := spanBytes isAsciiDigitB bs
    let (fracBytes, _) :=
      match afterInt with
      | 0x2e#8 :: afterDot => spanBytes isAsciiDigitB afterDot
      | _ => ([], afterInt)
    let (lzDot, _) := spanBytes (fun b => b == 0x2e#8 || b == 0x30#8) bs
    (spanBytes (· == 0x30#8) (intBytes ++ fracBytes)).1.length ≤
      (lzDot.filter (· == 0x30#8)).length := by
  have auxFrac : ∀ afterDot : List (BitVec 8),
      (spanBytes (· == 0x30#8) (spanBytes isAsciiDigitB afterDot).1).1.length ≤
        ((spanBytes (fun b => b == 0x2e#8 || b == 0x30#8) afterDot).1.filter (· == 0x30#8)).length := by
    intro afterDot
    induction afterDot with
    | nil => simp [spanBytes]
    | cons c cs ih =>
      by_cases hc0 : c = 0x30#8
      · subst hc0
        have hd0 : isAsciiDigitB 0x30#8 = true := by decide
        simp only [spanBytes, hd0, beq_self_eq_true, Bool.or_true, ↓reduceIte,
          List.filter_cons_of_pos, List.length_cons]
        omega
      · by_cases hcd : isAsciiDigitB c = true
        · have hndot : (c == 0x2e#8) = false := by
            apply beq_false_of_ne; intro h; subst h; revert hcd; decide
          have hn0 : (c == 0x30#8) = false := beq_false_of_ne hc0
          simp [spanBytes, hcd, hndot, hn0]
        · have hcdF : isAsciiDigitB c = false := Bool.eq_false_iff.mpr hcd
          simp [spanBytes, hcdF]
  induction bs with
  | nil => simp [spanBytes]
  | cons b rest ih =>
    by_cases hb0 : b = 0x30#8
    · subst hb0
      have hd0 : isAsciiDigitB 0x30#8 = true := by decide
      simp only [spanBytes, hd0, beq_self_eq_true, Bool.or_true, ↓reduceIte,
        List.cons_append, List.filter_cons_of_pos, List.length_cons]
      exact Nat.succ_le_succ ih
    · by_cases hbd : isAsciiDigitB b = true
      · have hndot : (b == 0x2e#8) = false := by
          apply beq_false_of_ne; intro h; subst h; revert hbd; decide
        have hn0 : (b == 0x30#8) = false := beq_false_of_ne hb0
        simp [spanBytes, hbd, hndot, hn0]
      · have hbdF : isAsciiDigitB b = false := Bool.eq_false_iff.mpr hbd
        by_cases hdot : b = 0x2e#8
        · subst hdot
          have hfil : List.filter (· == 0x30#8)
              (0x2e#8 :: (spanBytes (fun b => b == 0x2e#8 || b == 0x30#8) rest).1) =
              List.filter (· == 0x30#8) (spanBytes (fun b => b == 0x2e#8 || b == 0x30#8) rest).1 := by
            simp [List.filter]
          simp only [spanBytes, hbdF, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.true_or,
            List.nil_append, hfil]
          exact auxFrac rest
        · have hbf : (b == 0x2e#8 || b == 0x30#8) = false := by
            simp [beq_false_of_ne hdot, beq_false_of_ne hb0]
          have hm : (match b :: rest with
              | 0x2e#8 :: afterDot => spanBytes isAsciiDigitB afterDot
              | _ => ([], b :: rest)).1 = [] := by
            split
            · next _ heq => injection heq with h1 _; exact absurd h1 hdot
            · rfl
          simp only [spanBytes, hbdF, hbf, Bool.false_eq_true, ↓reduceIte, List.nil_append, hm,
            List.filter_nil, List.length_nil]
          exact Nat.zero_le _

private theorem pn_parseCappedDigits_zeros (zs rest : List (BitVec 8))
    (hz : ∀ b ∈ zs, b = 0x30#8) :
    parseCappedDigits (zs ++ rest) 0 =
      let (fa, c) := parseCappedDigits rest 0
      (fa, zs.length + c) := by
  induction zs with
  | nil => simp
  | cons b zs ih =>
    have hb : b = 0x30#8 := hz b (List.mem_cons_self ..)
    subst hb
    have h0 : ¬(0 > 999999999999999999) := by decide
    have hv : 0 * 10 + ((0x30#8 : BitVec 8).toNat - 0x30) = 0 := rfl
    rw [List.cons_append]
    dsimp only [parseCappedDigits]
    rw [hv]; simp only [h0, ↓reduceIte]
    rw [ih (fun x hx => hz x (List.mem_cons_of_mem _ hx))]
    dsimp only [List.length_cons]
    exact congrArg (Prod.mk _) (by omega)

private theorem pn_parseCappedDigits_exceeds_of_pos (ds : List (BitVec 8))
    (hall : ∀ b ∈ ds, isAsciiDigitB b = true) :
    ∀ (k : Nat) (acc : Nat),
      k ≤ 18 → 10 ^ k ≤ acc → acc ≤ 999999999999999999 → 18 - k ≤ ds.length →
      (parseCappedDigits ds acc).1 > 999999999999999999 ∧
      1 ≤ (parseCappedDigits ds acc).2 ∧ (parseCappedDigits ds acc).2 ≤ 18 - k := by
  induction ds with
  | nil =>
    intro k acc hk hlo hhi hlen
    simp only [List.length_nil] at hlen
    have hk18 : k = 18 := by omega
    subst hk18
    rw [show 10 ^ 18 = 1000000000000000000 from rfl] at hlo
    omega
  | cons b rest ih =>
    intro k acc hk hlo hhi hlen
    have hbd : isAsciiDigitB b = true := hall b (List.mem_cons_self ..)
    have hd_bnd : b.toNat - 0x30 < 10 := by
      simp only [isAsciiDigitB, Bool.and_eq_true, decide_eq_true_eq] at hbd; omega
    have hk_lt18 : k < 18 := by
      by_cases h17 : k < 18
      · exact h17
      · exfalso
        have hk18 : k = 18 := by omega
        subst hk18; rw [show 10 ^ 18 = 1000000000000000000 from rfl] at hlo; omega
    let acc' := acc * 10 + (b.toNat - 0x30)
    have hacc'_ge : 10 ^ (k + 1) ≤ acc' := by
      dsimp only [acc']; rw [Nat.pow_succ]
      have := Nat.mul_le_mul_right 10 hlo; omega
    dsimp only [parseCappedDigits]
    by_cases hgt : acc * 10 + (b.toNat - 0x30) > 999999999999999999
    · simp only [hgt, ↓reduceIte]; exact ⟨trivial, by omega, by omega⟩
    · simp only [hgt, ↓reduceIte]
      have hrec := ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))
        (k + 1) acc' (by omega) hacc'_ge (by dsimp only [acc']; omega)
        (by simp only [List.length_cons] at hlen; omega)
      dsimp only [acc'] at hrec ⊢
      exact ⟨hrec.1, by omega, by omega⟩

private theorem pn_parseCappedDigits_append_of_gt (xs ys : List (BitVec 8)) (acc : Nat)
    (hacc : acc ≤ 999999999999999999)
    (hgt_xs : (parseCappedDigits xs acc).1 > 999999999999999999) :
    parseCappedDigits (xs ++ ys) acc = parseCappedDigits xs acc ∧
    1 ≤ (parseCappedDigits xs acc).2 ∧ (parseCappedDigits xs acc).2 ≤ xs.length := by
  induction xs generalizing acc with
  | nil => dsimp only [parseCappedDigits] at hgt_xs; omega
  | cons b rest ih =>
    dsimp only [List.cons_append, parseCappedDigits, List.length_cons] at hgt_xs ⊢
    by_cases hgt : acc * 10 + (b.toNat - 0x30) > 999999999999999999
    · simp only [hgt, ↓reduceIte]; exact ⟨trivial, by omega, by omega⟩
    · simp only [hgt, ↓reduceIte] at hgt_xs ⊢
      have hih := ih (acc * 10 + (b.toNat - 0x30)) (by omega) hgt_xs
      rw [hih.1]; exact ⟨rfl, by omega, by omega⟩

private theorem pn_parseCappedDigits_append_of_le (xs ys : List (BitVec 8)) (acc : Nat)
    (hle_xs : ¬((parseCappedDigits xs acc).1 > 999999999999999999)) :
    (parseCappedDigits xs acc).2 = xs.length ∧
    parseCappedDigits (xs ++ ys) acc =
      let (fa, c2) := parseCappedDigits ys (parseCappedDigits xs acc).1
      (fa, xs.length + c2) := by
  induction xs generalizing acc with
  | nil =>
    dsimp only [List.nil_append, parseCappedDigits, List.length_nil]
    exact ⟨rfl, Prod.ext rfl (Nat.zero_add _).symm⟩
  | cons b rest ih =>
    dsimp only [List.cons_append, parseCappedDigits, List.length_cons] at hle_xs ⊢
    by_cases hgt : acc * 10 + (b.toNat - 0x30) > 999999999999999999
    · simp only [hgt, ↓reduceIte] at hle_xs; exact False.elim (hle_xs trivial)
    · simp only [hgt, ↓reduceIte] at hle_xs ⊢
      have hih := ih (acc * 10 + (b.toNat - 0x30)) hle_xs
      refine ⟨by omega, ?_⟩
      rw [hih.2]; dsimp only; exact congrArg (Prod.mk _) (by omega)

private theorem pn_parseCappedDigits_int_or_frac_exceeds {bs : List (BitVec 8)}
    (hge20 :
      let (intBytes, afterInt) := spanBytes isAsciiDigitB bs
      let (fracBytes, _) :=
        match afterInt with
        | 0x2e#8 :: afterDot => spanBytes isAsciiDigitB afterDot
        | _ => ([], afterInt)
      let (lzDot, _) := spanBytes (fun b => b == 0x2e#8 || b == 0x30#8) bs
      let leadingZeros := (lzDot.filter (· == 0x30#8)).length
      intBytes.length + fracBytes.length - leadingZeros ≥ 20) :
    let (intBytes, afterInt) := spanBytes isAsciiDigitB bs
    let (fracBytes, _) :=
      match afterInt with
      | 0x2e#8 :: afterDot => spanBytes isAsciiDigitB afterDot
      | _ => ([], afterInt)
    let (mInt, cInt) := parseCappedDigits intBytes 0
    (mInt > 999999999999999999 ∧ 1 ≤ cInt ∧ cInt ≤ intBytes.length) ∨
    (mInt ≤ 999999999999999999 ∧ cInt = intBytes.length ∧
     (∃ afterDot, afterInt = 0x2e#8 :: afterDot) ∧
     let (mFrac, cFrac) := parseCappedDigits fracBytes mInt
     mFrac > 999999999999999999 ∧ 1 ≤ cFrac ∧ cFrac ≤ fracBytes.length) := by
  let intBytes := (spanBytes isAsciiDigitB bs).1
  let afterInt := (spanBytes isAsciiDigitB bs).2
  let fracBytes :=
    (match afterInt with
     | 0x2e#8 :: afterDot => spanBytes isAsciiDigitB afterDot
     | _ => ([], afterInt)).1
  let lzDot := (spanBytes (fun b => b == 0x2e#8 || b == 0x30#8) bs).1
  let leadingZeros := (lzDot.filter (· == 0x30#8)).length
  change intBytes.length + fracBytes.length - leadingZeros ≥ 20 at hge20
  change (let (mInt, cInt) := parseCappedDigits intBytes 0
    (mInt > 999999999999999999 ∧ 1 ≤ cInt ∧ cInt ≤ intBytes.length) ∨
    (mInt ≤ 999999999999999999 ∧ cInt = intBytes.length ∧
     (∃ afterDot, afterInt = 0x2e#8 :: afterDot) ∧
     let (mFrac, cFrac) := parseCappedDigits fracBytes mInt
     mFrac > 999999999999999999 ∧ 1 ≤ cFrac ∧ cFrac ≤ fracBytes.length))
  have hlz_le := pn_leadZeros_le_lzDot bs
  change (spanBytes (· == 0x30#8) (intBytes ++ fracBytes)).1.length ≤ leadingZeros at hlz_le
  let allDigs := intBytes ++ fracBytes
  have hfrac_cases :
      (∃ afterDot, afterInt = 0x2e#8 :: afterDot ∧ fracBytes = (spanBytes isAsciiDigitB afterDot).1) ∨
      ((¬∃ afterDot, afterInt = 0x2e#8 :: afterDot) ∧ fracBytes = []) := by
    dsimp only [fracBytes]
    generalize hai : afterInt = ai
    cases ai with
    | nil => exact Or.inr ⟨(by rintro ⟨_, h⟩; cases h), rfl⟩
    | cons c0 ad =>
      by_cases hc : c0 = 0x2e#8
      · subst hc; exact Or.inl ⟨ad, rfl, rfl⟩
      · refine Or.inr ⟨(by rintro ⟨_, h⟩; injection h with h1 _; exact hc h1), ?_⟩
        split
        · next _ h => injection h with h1 _; exact absurd h1 hc
        · rfl
  have hall_dig : ∀ b ∈ allDigs, isAsciiDigitB b = true := by
    intro b hb
    rcases List.mem_append.mp hb with hi | hf
    · exact pn_spanBytes_fst_all isAsciiDigitB bs b hi
    · rcases hfrac_cases with ⟨ad, _, hfb⟩ | ⟨_, hfb⟩
      · rw [hfb] at hf; exact pn_spanBytes_fst_all isAsciiDigitB ad b hf
      · rw [hfb] at hf; cases hf
  let zs := (spanBytes (· == 0x30#8) allDigs).1
  let rem := (spanBytes (· == 0x30#8) allDigs).2
  have happ_z : zs ++ rem = allDigs := pn_spanBytes_eq_append (· == 0x30#8) allDigs
  have hall_len : allDigs.length = intBytes.length + fracBytes.length := List.length_append
  have hrem_len : rem.length ≥ 20 := by
    have := congrArg List.length happ_z
    rw [List.length_append, hall_len] at this
    change zs.length ≤ leadingZeros at hlz_le; omega
  rcases hrem_eq : rem with _ | ⟨d0, remTail⟩
  · simp [hrem_eq] at hrem_len
  have hd0_nz : (d0 == 0x30#8) = false :=
    pn_spanBytes_snd_head_false (· == 0x30#8) allDigs d0 remTail hrem_eq
  have hd0_dig : isAsciiDigitB d0 = true := by
    apply hall_dig d0; rw [← happ_z, hrem_eq]
    exact List.mem_append_right _ (List.mem_cons_self ..)
  have hd0_val : 1 ≤ d0.toNat - 0x30 ∧ d0.toNat - 0x30 ≤ 9 := by
    simp only [isAsciiDigitB, Bool.and_eq_true, decide_eq_true_eq] at hd0_dig
    have hne30 : d0.toNat ≠ 48 := fun h => by
      have hb : d0 = 0x30#8 := BitVec.eq_of_toNat_eq h
      rw [hb] at hd0_nz; cases hd0_nz
    omega
  have hrt_dig : ∀ b ∈ remTail, isAsciiDigitB b = true := by
    intro b hb; apply hall_dig b; rw [← happ_z, hrem_eq]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ hb)
  have hrt_len : 18 ≤ remTail.length := by simp [hrem_eq] at hrem_len; omega
  have hex_rem : (parseCappedDigits (d0 :: remTail) 0).1 > 999999999999999999 := by
    dsimp only [parseCappedDigits]; rw [Nat.zero_mul, Nat.zero_add]
    have hle : ¬(d0.toNat - 0x30 > 999999999999999999) := by omega
    simp only [hle, ↓reduceIte]
    exact (pn_parseCappedDigits_exceeds_of_pos remTail hrt_dig 0 (d0.toNat - 0x30)
      (by decide) (by simpa using hd0_val.1) (by omega) (by omega)).1
  have hex_all : (parseCappedDigits allDigs 0).1 > 999999999999999999 := by
    rw [← happ_z, hrem_eq,
        pn_parseCappedDigits_zeros zs (d0 :: remTail)
          (fun b hb => beq_iff_eq.mp (pn_spanBytes_fst_all (· == 0x30#8) allDigs b hb))]
    exact hex_rem
  dsimp only [allDigs] at hex_all
  by_cases hgt_int : (parseCappedDigits intBytes 0).1 > 999999999999999999
  · have hsp := pn_parseCappedDigits_append_of_gt intBytes fracBytes 0 (by decide) hgt_int
    exact Or.inl ⟨hgt_int, hsp.2.1, hsp.2.2⟩
  · have hsp := pn_parseCappedDigits_append_of_le intBytes fracBytes 0 hgt_int
    rw [hsp.2] at hex_all; dsimp only at hex_all ⊢
    have hsp_f := pn_parseCappedDigits_append_of_gt fracBytes [] (parseCappedDigits intBytes 0).1
      (by omega) hex_all
    have hfb_ne : fracBytes ≠ [] := by
      intro hnil
      have h1 := hsp_f.2.1; have h2 := hsp_f.2.2
      rw [hnil] at h1 h2; simp only [List.length_nil] at h2; omega
    have hdot : ∃ afterDot, afterInt = 0x2e#8 :: afterDot := by
      rcases hfrac_cases with ⟨ad, hai, _⟩ | ⟨_, hfb⟩
      · exact ⟨ad, hai⟩
      · exact absurd hfb hfb_ne
    exact Or.inr ⟨by omega, hsp.1, hdot, hex_all, hsp_f.2.1, hsp_f.2.2⟩

theorem pn_parseSatExpDigits_acc_lt (xs : List (BitVec 8)) :
    ∀ acc : Nat, acc < 655360 → (parseSatExpDigits xs acc).1 < 655360 := by
  induction xs with
  | nil => intro acc h; exact h
  | cons b rest ih =>
    intro acc h
    dsimp only [parseSatExpDigits]
    by_cases hd : isAsciiDigitB b = true
    · have hdb : b.toNat - 0x30 < 10 := by
        simp only [isAsciiDigitB, Bool.and_eq_true, decide_eq_true_eq] at hd; omega
      simp only [hd, ↓reduceIte]
      by_cases hlt : acc < 0x10000
      · simp only [hlt, ↓reduceIte]; exact ih _ (by omega)
      · simp only [hlt, ↓reduceIte]; exact ih _ h
    · have hdF : isAsciiDigitB b = false := Bool.eq_false_iff.mpr hd
      simp [hdF, h]

theorem pn_parseSatExpDigits_rem_le (xs : List (BitVec 8)) :
    ∀ acc : Nat, (parseSatExpDigits xs acc).2.length ≤ xs.length := by
  induction xs with
  | nil => intro _; simp [parseSatExpDigits]
  | cons b rest ih =>
    intro acc
    dsimp only [parseSatExpDigits]
    split
    · exact Nat.le_trans (ih _) (Nat.le_succ _)
    · exact Nat.le_refl _

/-! ## 3. Shared Return Tails (`B56`, `B65`, `B67` -> `None`; `B64`, `B63`, `B62`, `B35`, `B52`) -/

private theorem pn_ret_none_common
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (blkId : BlockId)
    (hBlk : parseNumber_l2.blocks[blkId]? = some
      ⟨[.int .w64],
       [.pure (.const .w64 0x11#64) [],
        .pure (.bin .add .w64) [1, 0],
        .pure (.const .w8 2#8) [],
        .store .w8 1 0],
       .ret []⟩)
    (hPost : (PnOptionAt sretPtr none ∗ ptsTo slicePtr dq bs) ⊢ post []) :
    (ptsToUninit sretPtr 24 ∗ ptsTo slicePtr dq bs) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg parseNumber_l2 ab post tailPost onExit
        blkId [.int .w64 sretPtr] := by
  have hs1 : ptsToUninit sretPtr 24 =
      (ptsToUninit sretPtr 17 ∗ ptsToUninit (sretPtr + 17#64) 7) :=
    ptsToUninit_split sretPtr 17 7 (by decide)
  have hs2 : ptsToUninit (sretPtr + 17#64) 7 =
      (ptsToUninit (sretPtr + 17#64) 1 ∗ ptsToUninit (sretPtr + 17#64 + 1#64) 6) :=
    ptsToUninit_split (sretPtr + 17#64) 1 6 (by decide)
  rw [hs1, hs2, pn_bv64_sret_17_1]
  refine wpBlockTerm_enter envCtx cfg parseNumber_l2 ab _ _ onExit blkId _ _ _ _ hBlk _ ?_
  refine wpOps_skipPure_direct rfl ?_; v4_eval
  refine Entails.trans (by sep_perm :
      _ ⊢ ptsToUninit (sretPtr + 17#64) 1 ∗
        (ptsToUninit sretPtr 17 ∗ ptsToUninit (sretPtr + 18#64) 6 ∗ ptsTo slicePtr dq bs)) ?_
  refine ProofLib.V4.Tactics.wpOps_store_uninit_erased (A := arm64V4Arch)
    (w := .w8) (a := sretPtr + 17#64) ?_ ?_
  · v4_eval
  change (ptsTo (sretPtr + 17#64) .full _ ∗ _) ⊢ _
  apply wpOps_nil_erased; apply wpTerm_ret_erased; v4_eval
  refine Entails.trans ?_ hPost
  rw [val_encodeLE_w8]
  dsimp only [PnOptionAt, ptsToU8]; sep_perm

theorem pn_blk56_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hPost : (PnOptionAt sretPtr none ∗ ptsTo slicePtr dq bs) ⊢ post []) :
    (ptsToUninit sretPtr 24 ∗ ptsTo slicePtr dq bs) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg parseNumber_l2 ab post tailPost onExit
        56 [.int .w64 sretPtr] :=
  pn_ret_none_common envCtx cfg ab post tailPost onExit sretPtr slicePtr dq bs 56 rfl hPost

theorem pn_blk65_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hPost : (PnOptionAt sretPtr none ∗ ptsTo slicePtr dq bs) ⊢ post []) :
    (ptsToUninit sretPtr 24 ∗ ptsTo slicePtr dq bs) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg parseNumber_l2 ab post tailPost onExit
        65 [.int .w64 sretPtr] :=
  pn_ret_none_common envCtx cfg ab post tailPost onExit sretPtr slicePtr dq bs 65 rfl hPost

theorem pn_blk67_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hPost : (PnOptionAt sretPtr none ∗ ptsTo slicePtr dq bs) ⊢ post []) :
    (ptsToUninit sretPtr 24 ∗ ptsTo slicePtr dq bs) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg parseNumber_l2 ab post tailPost onExit
        67 [.int .w64 sretPtr] :=
  pn_ret_none_common envCtx cfg ab post tailPost onExit sretPtr slicePtr dq bs 67 rfl hPost

private theorem pn_blk64_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (mant exp : BitVec 64) (many : Bool)
    (hPost : (PnOptionAt sretPtr (some ⟨exp, mant, many⟩) ∗ ptsTo slicePtr dq bs) ⊢ post []) :
    (ptsToUninit sretPtr 24 ∗ ptsTo slicePtr dq bs) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg parseNumber_l2 ab post tailPost onExit
        64 [.int .w64 sretPtr, .int .w64 mant,
            .int .w64 (if many then 1#64 else 0#64), .int .w64 exp] := by
  have hs1 : ptsToUninit sretPtr 24 = (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 16) :=
    ptsToUninit_split sretPtr 8 16 (by decide)
  have hs2 : ptsToUninit (sretPtr + 8#64) 16 =
      (ptsToUninit (sretPtr + 8#64) 8 ∗ ptsToUninit (sretPtr + 8#64 + 8#64) 8) :=
    ptsToUninit_split (sretPtr + 8#64) 8 8 (by decide)
  have hs3 : ptsToUninit (sretPtr + 16#64) 8 =
      (ptsToUninit (sretPtr + 16#64) 2 ∗ ptsToUninit (sretPtr + 16#64 + 2#64) 6) :=
    ptsToUninit_split (sretPtr + 16#64) 2 6 (by decide)
  rw [hs1, hs2, pn_bv64_sret_8_8, hs3, pn_bv64_sret_16_2]
  refine wpBlockTerm_enter envCtx cfg parseNumber_l2 ab _ _ onExit 64 _ _ _ _ rfl _ ?_
  refine wpOps_skipPure_direct rfl ?_; v4_eval
  refine Entails.trans (by sep_perm :
      _ ⊢ ptsToUninit sretPtr 8 ∗
        (ptsToUninit (sretPtr + 8#64) 8 ∗ ptsToUninit (sretPtr + 16#64) 2 ∗
         ptsToUninit (sretPtr + 18#64) 6 ∗ ptsTo slicePtr dq bs)) ?_
  refine ProofLib.V4.Tactics.wpOps_store_uninit_erased (A := arm64V4Arch) (w := .w64) (a := sretPtr) ?_ ?_
  · v4_eval
  change (ptsTo sretPtr .full _ ∗ _) ⊢ _
  v4_eval; rw [val_encodeLE_w64]
  refine Entails.trans (by sep_perm :
      _ ⊢ ptsToUninit (sretPtr + 8#64) 8 ∗
        (ptsTo sretPtr .full (Arm64.leBytes64 exp) ∗ ptsToUninit (sretPtr + 16#64) 2 ∗
         ptsToUninit (sretPtr + 18#64) 6 ∗ ptsTo slicePtr dq bs)) ?_
  refine ProofLib.V4.Tactics.wpOps_store_uninit_erased (A := arm64V4Arch) (w := .w64) (a := sretPtr + 8#64) ?_ ?_
  · v4_eval
  change (ptsTo (sretPtr + 8#64) .full _ ∗ _) ⊢ _
  v4_eval; rw [val_encodeLE_w64]
  refine wpOps_skipPure_direct rfl ?_; v4_eval
  refine Entails.trans (by sep_perm :
      _ ⊢ ptsToUninit (sretPtr + 16#64) 2 ∗
        (ptsTo (sretPtr + 8#64) .full (Arm64.leBytes64 mant) ∗ ptsTo sretPtr .full (Arm64.leBytes64 exp) ∗
         ptsToUninit (sretPtr + 18#64) 6 ∗ ptsTo slicePtr dq bs)) ?_
  refine ProofLib.V4.Tactics.wpOps_store_uninit_erased (A := arm64V4Arch) (w := .w16) (a := sretPtr + 16#64) ?_ ?_
  · v4_eval
  change (ptsTo (sretPtr + 16#64) .full _ ∗ _) ⊢ _
  apply wpOps_nil_erased; apply wpTerm_ret_erased; v4_eval
  refine Entails.trans ?_ hPost
  rw [pn_pack_w16]
  have h16 : ptsTo (sretPtr + 16#64) .full [0#8, if many then 1#8 else 0#8] =
      (ptsTo (sretPtr + 16#64) .full [0#8] ∗ ptsTo (sretPtr + 17#64) .full [if many then 1#8 else 0#8]) := by
    have hcat : ([0#8, if many then 1#8 else 0#8] : List (BitVec 8)) =
        [0#8] ++ [if many then 1#8 else 0#8] := rfl
    rw [hcat, ptsTo_append (by simp), List.length_singleton,
        show BitVec.ofNat 64 1 = 1#64 from rfl, pn_bv64_sret_16_1]
  rw [h16]
  dsimp only [PnOptionAt, ptsToU64, ptsToU8]; sep_perm

private theorem pn_blk63_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (mant exp : BitVec 64) (valid : Bool) (sigLeft : Int)
    (hlo : -(2 ^ 63 : Int) ≤ sigLeft) (hhi : sigLeft < 2 ^ 63)
    (hPost : (PnOptionAt sretPtr (if valid then some ⟨exp, mant, decide (0 < sigLeft)⟩ else none) ∗
              ptsTo slicePtr dq bs) ⊢ post []) :
    (ptsToUninit sretPtr 24 ∗ ptsTo slicePtr dq bs) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg parseNumber_l2 ab post tailPost onExit
        63 [.int .w64 sretPtr, .int .w64 mant,
            .int .w64 (if valid then 1#64 else 0#64),
            .int .w64 exp, .int .w64 (BitVec.ofInt 64 sigLeft)] := by
  refine wpBlockTerm_enter envCtx cfg parseNumber_l2 ab _ _ onExit 63 _ _ _ _ rfl _ ?_
  refine wpOps_skipPure_direct rfl ?_
  apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
  rw [pn_bv64_ofInt_sle0_iff hlo hhi, pn_val_select_w32]
  cases valid
  · simp only [Bool.false_eq_true, ↓reduceIte] at hPost ⊢
    exact pn_blk65_wp envCtx cfg ab post tailPost onExit sretPtr slicePtr dq bs hPost
  · simp only [↓reduceIte] at hPost ⊢
    by_cases hle : sigLeft ≤ 0
    · have hnot : ¬(0 < sigLeft) := by omega
      simp only [hle, decide_true, ↓reduceIte]
      simp only [hnot, decide_false] at hPost
      exact pn_blk64_wp envCtx cfg ab post tailPost onExit sretPtr slicePtr dq bs mant exp false hPost
    · have hpos : 0 < sigLeft := by omega
      simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
      simp only [hpos, decide_true] at hPost
      exact pn_blk64_wp envCtx cfg ab post tailPost onExit sretPtr slicePtr dq bs mant exp true hPost

private theorem pn_blk62_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (mant expBase sciExp : BitVec 64) (valid : Bool) (sigLeft : Int)
    (hlo : -(2 ^ 63 : Int) ≤ sigLeft) (hhi : sigLeft < 2 ^ 63)
    (hPost : (PnOptionAt sretPtr
                (if valid then some ⟨expBase + sciExp, mant, decide (0 < sigLeft)⟩ else none) ∗
              ptsTo slicePtr dq bs) ⊢ post []) :
    (ptsToUninit sretPtr 24 ∗ ptsTo slicePtr dq bs) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg parseNumber_l2 ab post tailPost onExit
        62 [.int .w64 sretPtr, .int .w64 mant, .int .w64 expBase,
            .int .w64 (if valid then 1#64 else 0#64),
            .int .w64 sciExp, .int .w64 (BitVec.ofInt 64 sigLeft)] := by
  refine wpBlockTerm_enter envCtx cfg parseNumber_l2 ab _ _ onExit 62 _ _ _ _ rfl _ ?_
  refine wpOps_skipPure_direct rfl ?_
  apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
  exact pn_blk63_wp envCtx cfg ab post tailPost onExit sretPtr slicePtr dq bs
    mant (expBase + sciExp) valid sigLeft hlo hhi hPost

/-! ## 4. Capped Fractional Loop (`B50`/`B51` -> `B52` -> `B62`) -/

private theorem pn_blk50_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (afterDotLen : Nat) (sciExp : BitVec 64) (valid : Bool) (sigLeft : Int)
    (hbs_lt : bs.length < 2 ^ 62) (had_le : afterDotLen ≤ bs.length)
    (hlo : -(2 ^ 63 : Int) ≤ sigLeft) (hhi : sigLeft < 2 ^ 63) :
    ∀ (remFrac : List (BitVec 8)) (off acc consumed : Nat),
      acc ≤ 999999999999999999 →
      bs.drop off = remFrac →
      off + remFrac.length = bs.length →
      consumed + remFrac.length = afterDotLen →
      (let (fDigs, _) := spanBytes isAsciiDigitB remFrac
       (parseCappedDigits fDigs acc).1 > 999999999999999999 ∧
       1 ≤ (parseCappedDigits fDigs acc).2 ∧ (parseCappedDigits fDigs acc).2 ≤ fDigs.length) →
      (let (fDigs, _) := spanBytes isAsciiDigitB remFrac
       let (mF, cF) := parseCappedDigits fDigs acc
       (PnOptionAt sretPtr
          (if valid then some ⟨(-BitVec.ofNat 64 (consumed + cF)) + sciExp, BitVec.ofNat 64 mF, decide (0 < sigLeft)⟩
           else none) ∗ ptsTo slicePtr dq bs) ⊢ post []) →
      (ptsToUninit sretPtr 24 ∗ ptsTo slicePtr dq bs) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg parseNumber_l2 ab post tailPost onExit
          50 [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 acc),
              .int .w64 (BitVec.ofNat 64 afterDotLen),
              .int .w64 (if valid then 1#64 else 0#64),
              .int .w64 (BitVec.ofNat 64 999999999999999999),
              .int .w64 sciExp, .int .w64 (BitVec.ofInt 64 sigLeft),
              .int .w64 (slicePtr + BitVec.ofNat 64 off),
              .int .w64 10#64, .int .w64 (BitVec.ofNat 64 remFrac.length)] := by
  intro remFrac
  induction remFrac with
  | nil =>
    intro _ acc _ hacc _ _ _ hex
    dsimp only [spanBytes, parseCappedDigits] at hex; omega
  | cons b rest ih =>
    intro off acc consumed hacc hdrop hoff hcons hex hPost
    have hoff_lt : off < bs.length := by simp at hoff; omega
    have hget : bs.getD off 0#8 = b := by
      have h1 := congrArg (fun (l : List (BitVec 8)) => l.getD 0 0#8) hdrop
      simpa [List.getD_eq_getElem?_getD, List.getElem?_drop] using h1
    have hb_dig : isAsciiDigitB b = true := by
      cases h : isAsciiDigitB b
      · simp only [spanBytes, h, Bool.false_eq_true, ↓reduceIte, parseCappedDigits] at hex; omega
      · rfl
    have hdb : b.toNat - 0x30 < 10 := by
      simp only [isAsciiDigitB, Bool.and_eq_true, decide_eq_true_eq] at hb_dig; omega
    have hacc'_lt : acc * 10 + (b.toNat - 0x30) < 2 ^ 64 := by omega
    refine wpBlockTerm_enter envCtx cfg parseNumber_l2 ab _ _ onExit 50 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_; v4_eval
    refine Entails.trans (by sep_perm)
      (wpOps_load_byte_at_erased _ _ _ _ _ _ _ _ _ slicePtr dq bs off (by v4_eval) hoff_lt ?_)
    rw [hget]
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
    rw [pn_bv8_sub48_gt9_iff, hb_dig]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    -- Block 51
    refine wpBlockTerm_enter envCtx cfg parseNumber_l2 ab _ _ onExit 51 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
    rw [pn_bv8_sub48_trunc8_zext64 hb_dig, foldDigits64_step_digit hb_dig acc,
        pn_bv64_ule_cap_iff (acc * 10 + (b.toNat - 0x30)) hacc'_lt,
        pn_bv64_sub1_of_pos (by simp : 1 ≤ (b :: rest).length) (by omega),
        show (b :: rest).length - 1 = rest.length by simp,
        show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
        pn_bv64_eq_iff (by omega) (by decide),
        pn_val_select_bool]
    dsimp only
    let acc' := acc * 10 + (b.toNat - 0x30)
    have hsp_cons : spanBytes isAsciiDigitB (b :: rest) =
        (b :: (spanBytes isAsciiDigitB rest).1, (spanBytes isAsciiDigitB rest).2) := by
      simp [spanBytes, hb_dig]
    rw [hsp_cons] at hex hPost
    dsimp only [parseCappedDigits] at hex hPost
    by_cases hgt : acc' > 999999999999999999
    · have hnotle : ¬(acc * 10 + (b.toNat - 0x30) ≤ 999999999999999999) := by dsimp only [acc'] at hgt; omega
      simp only [hnotle, decide_false, Bool.false_eq_true, ↓reduceIte]
      dsimp only [acc'] at hgt
      simp only [hgt, ↓reduceIte] at hPost
      -- Block 52 -> Block 62
      refine wpBlockTerm_enter envCtx cfg parseNumber_l2 ab _ _ onExit 52 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
      have hsub_eq : BitVec.ofNat 64 rest.length - BitVec.ofNat 64 afterDotLen =
          -BitVec.ofNat 64 (consumed + 1) := by
        have hlen_eq : rest.length = afterDotLen - (consumed + 1) := by simp at hcons; omega
        rw [hlen_eq]
        exact pn_bv64_sub_neg_eq_neg afterDotLen (consumed + 1) (by simp at hcons; omega) (by omega)
      rw [hsub_eq]
      refine Entails.trans (by sep_perm)
        (pn_blk62_wp envCtx cfg ab post tailPost onExit sretPtr slicePtr dq bs
          (BitVec.ofNat 64 (acc * 10 + (b.toNat - 0x30))) (-BitVec.ofNat 64 (consumed + 1))
          sciExp valid sigLeft hlo hhi hPost)
    · have hle : acc * 10 + (b.toNat - 0x30) ≤ 999999999999999999 := by dsimp only [acc'] at hgt; omega
      dsimp only [acc'] at hgt
      simp only [hgt, ↓reduceIte] at hex hPost
      have hrest_ne : rest ≠ [] := by
        intro hnil; rw [hnil] at hex
        simp only [spanBytes, parseCappedDigits] at hex; omega
      have hlen_ne1 : (b :: rest).length ≠ 1 := by
        cases rest with | nil => exact absurd rfl hrest_ne | cons _ _ => simp
      simp only [hle, decide_true, ↓reduceIte, hlen_ne1, decide_false, Bool.false_eq_true]
      rw [pn_bv64_add_ofNat_succ]
      have hdrop1 : bs.drop (off + 1) = rest := by rw [← List.drop_drop, hdrop]; rfl
      have hex1 : (let (fDigs, _) := spanBytes isAsciiDigitB rest
          (parseCappedDigits fDigs acc').1 > 999999999999999999 ∧
          1 ≤ (parseCappedDigits fDigs acc').2 ∧ (parseCappedDigits fDigs acc').2 ≤ fDigs.length) := by
        refine ⟨hex.1, ?_, ?_⟩
        · have := pn_parseCappedDigits_append_of_gt (spanBytes isAsciiDigitB rest).1 [] acc' hle hex.1
          exact this.2.1
        · have := pn_parseCappedDigits_append_of_gt (spanBytes isAsciiDigitB rest).1 [] acc' hle hex.1
          exact this.2.2
      have hPost1 : (let (fDigs, _) := spanBytes isAsciiDigitB rest
          let (mF, cF) := parseCappedDigits fDigs acc'
          (PnOptionAt sretPtr
             (if valid then some ⟨(-BitVec.ofNat 64 ((consumed + 1) + cF)) + sciExp, BitVec.ofNat 64 mF, decide (0 < sigLeft)⟩
              else none) ∗ ptsTo slicePtr dq bs) ⊢ post []) := by
        simpa [Nat.add_assoc, Nat.add_comm 1] using hPost
      refine Entails.trans (by sep_perm)
        (ih (off + 1) acc' (consumed + 1) hle hdrop1 (by simp at hoff; omega)
          (by simp at hcons; omega) hex1 hPost1)

/-! ## 5. Capped Integer Loop (`B32`/`B33` -> `B34` -> `B35` / `B48` -> `B49` -> `B50`) -/

private theorem pn_blk32_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (intBytes afterInt fracBytes : List (BitVec 8))
    (sciExp : BitVec 64) (valid : Bool) (sigLeft : Int)
    (hbs_lt : bs.length < 2 ^ 62)
    (hlo : -(2 ^ 63 : Int) ≤ sigLeft) (hhi : sigLeft < 2 ^ 63)
    (hsp_int : spanBytes isAsciiDigitB bs = (intBytes, afterInt))
    (hfrac_def : fracBytes =
      (match afterInt with | 0x2e#8 :: afterDot => spanBytes isAsciiDigitB afterDot | _ => ([], afterInt)).1)
    (hex :
      let (mInt, cInt) := parseCappedDigits intBytes 0
      (mInt > 999999999999999999 ∧ 1 ≤ cInt ∧ cInt ≤ intBytes.length) ∨
      (mInt ≤ 999999999999999999 ∧ cInt = intBytes.length ∧
       (∃ afterDot, afterInt = 0x2e#8 :: afterDot) ∧
       let (mFrac, cFrac) := parseCappedDigits fracBytes mInt
       mFrac > 999999999999999999 ∧ 1 ≤ cFrac ∧ cFrac ≤ fracBytes.length))
    (hPost :
      let (mInt, cInt) := parseCappedDigits intBytes 0
      let res :=
        if mInt > 999999999999999999 then
          some ⟨BitVec.ofNat 64 (intBytes.length - cInt) + sciExp, BitVec.ofNat 64 mInt, decide (0 < sigLeft)⟩
        else
          let (mFrac, cFrac) := parseCappedDigits fracBytes mInt
          some ⟨(-BitVec.ofNat 64 cFrac) + sciExp, BitVec.ofNat 64 mFrac, decide (0 < sigLeft)⟩
      (PnOptionAt sretPtr (if valid then res else none) ∗ ptsTo slicePtr dq bs) ⊢ post []) :
    ∀ (remInt : List (BitVec 8)) (off acc : Nat),
      acc ≤ 999999999999999999 →
      bs.drop off = remInt ++ afterInt →
      off + remInt.length = intBytes.length →
      (∀ b ∈ remInt, isAsciiDigitB b = true) →
      parseCappedDigits intBytes 0 =
        (let (m, c) := parseCappedDigits remInt acc; (m, off + c)) →
      (ptsToUninit sretPtr 24 ∗ ptsTo slicePtr dq bs) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg parseNumber_l2 ab post tailPost onExit
          32 [.int .w64 (slicePtr + BitVec.ofNat 64 off), .int .w64 sretPtr,
              .int .w64 (BitVec.ofNat 64 acc), .int .w64 (BitVec.ofNat 64 afterInt.length),
              .int .w64 (if valid then 1#64 else 0#64),
              .int .w64 (BitVec.ofNat 64 999999999999999999),
              .int .w64 sciExp, .int .w64 (BitVec.ofInt 64 sigLeft),
              .int .w64 (0#64 - BitVec.ofNat 64 (bs.length - off)),
              .int .w64 10#64] := by
  have hbs_len : intBytes.length + afterInt.length = bs.length := by
    have h := congrArg List.length (pn_spanBytes_eq_append isAsciiDigitB bs)
    rw [hsp_int, List.length_append] at h; exact h
  intro remInt
  induction remInt with
  | nil =>
    intro off acc hacc hdrop hoff _ hpc
    dsimp only [parseCappedDigits] at hpc
    have hmInt : (parseCappedDigits intBytes 0).1 = acc := by rw [hpc]
    rcases hex with ⟨hgt, _, _⟩ | ⟨hle, _, ⟨afterDot, hai⟩, hmf_gt, hcf1, hcf_le⟩
    · rw [hmInt] at hgt; omega
    · have hnotgt : ¬(acc > 999999999999999999) := by omega
      rw [hpc] at hPost
      dsimp only at hPost
      simp only [hnotgt, ↓reduceIte] at hPost
      have hoff_lt : off < bs.length := by rw [hai] at hbs_len; simp at hoff hbs_len; omega
      have hget : bs.getD off 0#8 = 0x2e#8 := by
        have h1 := congrArg (fun (l : List (BitVec 8)) => l.getD 0 0#8) hdrop
        simpa [List.getD_eq_getElem?_getD, List.getElem?_drop, hai] using h1
      have hdot_nd : isAsciiDigitB 0x2e#8 = false := by decide
      refine wpBlockTerm_enter envCtx cfg parseNumber_l2 ab _ _ onExit 32 _ _ _ _ rfl _ ?_
      refine Entails.trans (by sep_perm)
        (wpOps_load_byte_at_erased _ _ _ _ _ _ _ _ _ slicePtr dq bs off (by v4_eval) hoff_lt ?_)
      rw [hget]
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
      rw [pn_bv8_sub48_gt9_iff, hdot_nd]
      simp only [Bool.not_false, ↓reduceIte]
      -- Block 48: check (0 - negRem) == 1 (false since afterInt = '.' :: afterDot and fracBytes ≠ []!)
      refine wpBlockTerm_enter envCtx cfg parseNumber_l2 ab _ _ onExit 48 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
      have had_ne : afterDot ≠ [] := by
        intro hnil; rw [hai, hnil] at hfrac_def
        simp only [spanBytes] at hfrac_def; rw [hfrac_def] at hcf1 hcf_le; simp at hcf1 hcf_le; omega
      have hrem_eq : bs.length - off = afterDot.length + 1 := by
        rw [hai] at hbs_len; simp at hoff hbs_len; omega
      have hsub_neg : 0#64 - (0#64 ||| (0#64 - BitVec.ofNat 64 (bs.length - off))) =
          BitVec.ofNat 64 (afterDot.length + 1) := by
        rw [BitVec.zero_or, hrem_eq]; bv_omega
      have hne1 : afterDot.length + 1 ≠ 1 := by
        cases afterDot with | nil => exact absurd rfl had_ne | cons _ _ => simp
      rw [hsub_neg, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
          pn_bv64_eq_iff (by omega) (by decide)]
      simp only [hne1, decide_false, Bool.false_eq_true, ↓reduceIte]
      -- Block 49 -> Block 50
      refine wpBlockTerm_enter envCtx cfg parseNumber_l2 ab _ _ onExit 49 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
      rw [BitVec.zero_or, pn_bv64_add_ofNat_succ,
          pn_bv64_sub1_of_pos (by omega : 1 ≤ afterDot.length + 1) (by omega),
          show afterDot.length + 1 - 1 = afterDot.length by omega]
      have hdrop_ad : bs.drop (off + 1) = afterDot := by
        rw [← List.drop_drop, hdrop, List.nil_append, hai]; rfl
      have hfb_eq : (spanBytes isAsciiDigitB afterDot).1 = fracBytes := by
        rw [hfrac_def, hai]; rfl
      refine Entails.trans (by sep_perm)
        (pn_blk50_wp envCtx cfg ab post tailPost onExit sretPtr slicePtr dq bs
          afterDot.length sciExp valid sigLeft hbs_lt (by rw [hai] at hbs_len; simp at hbs_len; omega)
          hlo hhi afterDot (off + 1) acc 0 hacc hdrop_ad (by omega) (Nat.zero_add _)
          (by dsimp only; rw [hfb_eq, ← hmInt]; exact ⟨hmf_gt, hcf1, hcf_le⟩)
          (by dsimp only; rw [hfb_eq]; simpa using hPost))
  | cons b rest ih =>
    intro off acc hacc hdrop hoff hdigs hpc
    have hb_dig : isAsciiDigitB b = true := hdigs b (List.mem_cons_self ..)
    have hdb : b.toNat - 0x30 < 10 := by
      simp only [isAsciiDigitB, Bool.and_eq_true, decide_eq_true_eq] at hb_dig; omega
    have hoff_lt : off < bs.length := by simp at hoff; omega
    have hrem_pos : 1 ≤ bs.length - off := by omega
    have hget : bs.getD off 0#8 = b := by
      have h1 := congrArg (fun (l : List (BitVec 8)) => l.getD 0 0#8) hdrop
      simpa [List.getD_eq_getElem?_getD, List.getElem?_drop] using h1
    have hacc'_lt : acc * 10 + (b.toNat - 0x30) < 2 ^ 64 := by omega
    refine wpBlockTerm_enter envCtx cfg parseNumber_l2 ab _ _ onExit 32 _ _ _ _ rfl _ ?_
    refine Entails.trans (by sep_perm)
      (wpOps_load_byte_at_erased _ _ _ _ _ _ _ _ _ slicePtr dq bs off (by v4_eval) hoff_lt ?_)
    rw [hget]
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
    rw [pn_bv8_sub48_gt9_iff, hb_dig]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    -- Block 33
    refine wpBlockTerm_enter envCtx cfg parseNumber_l2 ab _ _ onExit 33 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
    rw [BitVec.zero_or, pn_bv8_sub48_trunc8_zext64 hb_dig, foldDigits64_step_digit hb_dig acc,
        pn_bv64_ule_cap_iff (acc * 10 + (b.toNat - 0x30)) hacc'_lt,
        pn_bv64_ovf_addU_neg (bs.length - off) hrem_pos (by omega),
        pn_bv64_neg_add_one (bs.length - off) hrem_pos (by omega),
        pn_val_select_w32, pn_val_select_bool]
    dsimp only
    let acc' := acc * 10 + (b.toNat - 0x30)
    dsimp only [parseCappedDigits] at hpc
    by_cases hgt : acc' > 999999999999999999
    · have hnotle : ¬(acc * 10 + (b.toNat - 0x30) ≤ 999999999999999999) := by dsimp only [acc'] at hgt; omega
      simp only [hnotle, decide_false, Bool.false_eq_true, ↓reduceIte]
      -- Block 34 -> Block 35 -> Block 62
      refine wpBlockTerm_enter envCtx cfg parseNumber_l2 ab _ _ onExit 34 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
      rw [pn_bv64_ule_cap_iff (acc * 10 + (b.toNat - 0x30)) hacc'_lt]
      simp only [hnotle, decide_false, Bool.false_eq_true, ↓reduceIte]
      refine wpBlockTerm_enter envCtx cfg parseNumber_l2 ab _ _ onExit 35 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
      dsimp only [acc'] at hgt
      simp only [hgt, ↓reduceIte] at hpc
      rw [hpc] at hPost
      simp only [hgt, ↓reduceIte] at hPost
      have hexp_eq : 0#64 - BitVec.ofNat 64 afterInt.length -
          (0#64 - BitVec.ofNat 64 (bs.length - off - 1)) =
          BitVec.ofNat 64 (intBytes.length - (off + 1)) := by
        rw [pn_bv64_add_neg_sub_neg,
            pn_bv64_sub_of_le (by simp at hoff; omega) (by omega)]
        congr 1; simp at hoff; omega
      rw [hexp_eq]
      refine Entails.trans (by sep_perm)
        (pn_blk62_wp envCtx cfg ab post tailPost onExit sretPtr slicePtr dq bs
          (BitVec.ofNat 64 (acc * 10 + (b.toNat - 0x30)))
          (BitVec.ofNat 64 (intBytes.length - (off + 1)))
          sciExp valid sigLeft hlo hhi hPost)
    · have hle : acc * 10 + (b.toNat - 0x30) ≤ 999999999999999999 := by dsimp only [acc'] at hgt; omega
      dsimp only [acc'] at hgt
      simp only [hgt, ↓reduceIte] at hpc
      -- Must have bs.length - off ≠ 1 (otherwise rest = [] and afterInt = [], contradicting hex!)
      have hne1 : bs.length - off ≠ 1 := by
        intro heq1
        have hrest_nil : rest = [] := List.length_eq_zero_iff.mp (by simp at hoff; omega)
        have hai_nil : afterInt = [] := List.length_eq_zero_iff.mp (by simp at hoff; omega)
        rw [hrest_nil] at hpc
        dsimp only [parseCappedDigits] at hpc
        have hmInt : (parseCappedDigits intBytes 0).1 = acc' := by rw [hpc]
        rcases hex with ⟨h1, _, _⟩ | ⟨_, _, ⟨_, h2⟩, _⟩
        · rw [hmInt] at h1; omega
        · rw [hai_nil] at h2; cases h2
      simp only [hle, decide_true, ↓reduceIte, hne1, decide_false, Bool.not_false, beq_self_eq_true]
      rw [pn_bv64_add_ofNat_succ, show bs.length - off - 1 = bs.length - (off + 1) by omega]
      have hdrop1 : bs.drop (off + 1) = rest ++ afterInt := by
        rw [← List.drop_drop, hdrop, List.cons_append]; rfl
      have hpc1 : parseCappedDigits intBytes 0 =
          let (m, c) := parseCappedDigits rest acc'
          (m, off + 1 + c) := by
        rw [hpc]; dsimp only [acc']; exact congrArg (Prod.mk _) (by omega)
      refine Entails.trans (by sep_perm)
        (ih (off + 1) acc' hle hdrop1 (by simp at hoff; omega)
          (fun x hx => hdigs x (List.mem_cons_of_mem _ hx)) hpc1)

/-! ## 6. Leading-Zero / Dot Skip Loop (`B28`/`B27`/`B29` -> `B30` -> `B63` / `B31` -> `B32`) -/

private theorem pn_b27_zero_or_dot (b : BitVec 8) (hb : b = 0x2e#8 ∨ b = 0x30#8) :
    let sub := BitVec.truncate 32 (BitVec.zeroExtend 64 b) - 0x2f#32
    let sel := if BitVec.ult (BitVec.truncate 32 (BitVec.zeroExtend 64 b)) 0x2f#32 = true
               then (0#32 : BitVec 32) else sub
    BitVec.zeroExtend 64 sel = if b == 0x30#8 then 1#64 else 0#64 := by
  rcases hb with rfl | rfl <;> decide

private theorem pn_blk28_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (intBytes afterInt fracBytes : List (BitVec 8))
    (mant exp sciExp : BitVec 64) (valid : Bool)
    (hbs_lt : bs.length < 2 ^ 62)
    (hsp_int : spanBytes isAsciiDigitB bs = (intBytes, afterInt))
    (hfrac_def : fracBytes =
      (match afterInt with | 0x2e#8 :: afterDot => spanBytes isAsciiDigitB afterDot | _ => ([], afterInt)).1)
    (hPost :
      let digitCount := intBytes.length + fracBytes.length
      let (lzDot, _) := spanBytes (fun b => b == 0x2e#8 || b == 0x30#8) bs
      let leadingZeros := (lzDot.filter (· == 0x30#8)).length
      let res :=
        if digitCount - leadingZeros ≤ 19 then
          some ⟨exp, mant, false⟩
        else
          let (mInt, cInt) := parseCappedDigits intBytes 0
          if mInt > 999999999999999999 then
            some ⟨BitVec.ofNat 64 (intBytes.length - cInt) + sciExp, BitVec.ofNat 64 mInt, true⟩
          else
            let (mFrac, cFrac) := parseCappedDigits fracBytes mInt
            some ⟨(-BitVec.ofNat 64 cFrac) + sciExp, BitVec.ofNat 64 mFrac, true⟩
      (PnOptionAt sretPtr (if valid then res else none) ∗ ptsTo slicePtr dq bs) ⊢ post []) :
    ∀ (cur : List (BitVec 8)) (off seenZ : Nat),
      cur ≠ [] →
      bs.drop off = cur →
      off + cur.length = bs.length →
      seenZ ≤ off →
      seenZ + ((spanBytes (fun b => b == 0x2e#8 || b == 0x30#8) cur).1.filter (· == 0x30#8)).length =
        ((spanBytes (fun b => b == 0x2e#8 || b == 0x30#8) bs).1.filter (· == 0x30#8)).length →
      (ptsToUninit sretPtr 24 ∗ ptsTo slicePtr dq bs) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg parseNumber_l2 ab post tailPost onExit
          28 [.int .w64 slicePtr, .int .w64 (BitVec.ofNat 64 bs.length),
              .int .w64 sretPtr, .int .w64 mant, .int .w64 (BitVec.ofNat 64 afterInt.length),
              .int .w64 (if valid then 1#64 else 0#64), .int .w64 exp, .int .w64 sciExp,
              .int .w64 (BitVec.ofInt 64 ((intBytes.length + fracBytes.length : Int) - 19 - seenZ)),
              .int .w64 (BitVec.ofNat 64 cur.length),
              .int .w64 (slicePtr + BitVec.ofNat 64 off)] := by
  have hbs_len : intBytes.length + afterInt.length = bs.length := by
    have h := congrArg List.length (pn_spanBytes_eq_append isAsciiDigitB bs)
    rw [hsp_int, List.length_append] at h; exact h
  have hdig_le_bs : intBytes.length + fracBytes.length ≤ bs.length :=
    pn_digits_le_len hsp_int hfrac_def
  -- Shared continuation at Block 30
  have hBlk30 : ∀ (finalZ : Nat),
      finalZ ≤ bs.length →
      finalZ = ((spanBytes (fun b => b == 0x2e#8 || b == 0x30#8) bs).1.filter (· == 0x30#8)).length →
      (ptsToUninit sretPtr 24 ∗ ptsTo slicePtr dq bs) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg parseNumber_l2 ab post tailPost onExit
          30 [.int .w64 slicePtr, .int .w64 (BitVec.ofNat 64 bs.length),
              .int .w64 sretPtr, .int .w64 mant, .int .w64 (BitVec.ofNat 64 afterInt.length),
              .int .w64 (if valid then 1#64 else 0#64), .int .w64 exp, .int .w64 sciExp,
              .int .w64 (BitVec.ofInt 64 ((intBytes.length + fracBytes.length : Int) - 19 - finalZ))] := by
    intro finalZ hfz_le hfz_eq
    let sigLeft : Int := (intBytes.length + fracBytes.length : Int) - 19 - finalZ
    have hlo : -(2 ^ 63 : Int) ≤ sigLeft := by dsimp only [sigLeft]; omega
    have hhi : sigLeft < 2 ^ 63 := by dsimp only [sigLeft]; omega
    refine wpBlockTerm_enter envCtx cfg parseNumber_l2 ab _ _ onExit 30 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
    rw [pn_bv64_ofInt_slt1_iff hlo hhi]
    by_cases hle0 : sigLeft ≤ 0
    · simp only [hle0, decide_true, ↓reduceIte]
      have hle19 : intBytes.length + fracBytes.length - finalZ ≤ 19 := by dsimp only [sigLeft] at hle0; omega
      have hnot0 : ¬(0 < sigLeft) := by omega
      have hPost' : (PnOptionAt sretPtr (if valid then some ⟨exp, mant, decide (0 < sigLeft)⟩ else none) ∗
          ptsTo slicePtr dq bs) ⊢ post [] := by
        dsimp only at hPost
        rw [← hfz_eq] at hPost
        simp only [hle19, ↓reduceIte] at hPost
        simp only [hnot0, decide_false]
        exact hPost
      exact pn_blk63_wp envCtx cfg ab post tailPost onExit sretPtr slicePtr dq bs
        mant exp valid sigLeft hlo hhi hPost'
    · simp only [hle0, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hge20 : intBytes.length + fracBytes.length - finalZ ≥ 20 := by dsimp only [sigLeft] at hle0; omega
      have hpos : 0 < sigLeft := by omega
      have hnot19 : ¬(intBytes.length + fracBytes.length - finalZ ≤ 19) := by omega
      have hex := pn_parseCappedDigits_int_or_frac_exceeds (bs := bs) (by
        rw [hsp_int]; dsimp only; rw [← hfrac_def, ← hfz_eq]; exact hge20)
      rw [hsp_int] at hex; dsimp only at hex; rw [← hfrac_def] at hex
      have hPost' :
          let (mInt, cInt) := parseCappedDigits intBytes 0
          let res :=
            if mInt > 999999999999999999 then
              some ⟨BitVec.ofNat 64 (intBytes.length - cInt) + sciExp, BitVec.ofNat 64 mInt, decide (0 < sigLeft)⟩
            else
              let (mFrac, cFrac) := parseCappedDigits fracBytes mInt
              some ⟨(-BitVec.ofNat 64 cFrac) + sciExp, BitVec.ofNat 64 mFrac, decide (0 < sigLeft)⟩
          (PnOptionAt sretPtr (if valid then res else none) ∗ ptsTo slicePtr dq bs) ⊢ post [] := by
        dsimp only at hPost ⊢
        rw [← hfz_eq] at hPost
        simp only [hnot19, ↓reduceIte] at hPost
        simp only [hpos, decide_true]
        exact hPost
      -- Block 31 -> Block 32
      refine wpBlockTerm_enter envCtx cfg parseNumber_l2 ab _ _ onExit 31 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
      rw [pn_bv64_cap_const]
      have hstart := pn_blk32_wp envCtx cfg ab post tailPost onExit sretPtr slicePtr dq bs
        intBytes afterInt fracBytes sciExp valid sigLeft hbs_lt hlo hhi hsp_int hfrac_def hex hPost'
        intBytes 0 0 (by decide)
        (by rw [List.drop_zero]; have h := pn_spanBytes_eq_append isAsciiDigitB bs; rw [hsp_int] at h; exact h.symm)
        (Nat.zero_add _)
        (by have h := pn_spanBytes_fst_all isAsciiDigitB bs; rw [hsp_int] at h; exact h)
        (by dsimp only; exact Prod.ext rfl (Nat.zero_add _).symm)
      simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, Nat.sub_zero] using hstart
  intro cur
  induction cur with
  | nil => intro _ _ hne; exact absurd rfl hne
  | cons b rest ih =>
    intro off seenZ _ hdrop hoff hsz_le hsz_eq
    have hoff_lt : off < bs.length := by simp at hoff; omega
    have hget : bs.getD off 0#8 = b := by
      have h1 := congrArg (fun (l : List (BitVec 8)) => l.getD 0 0#8) hdrop
      simpa [List.getD_eq_getElem?_getD, List.getElem?_drop] using h1
    -- Shared Block 27 step (when b = '.' or b = '0')
    have hBlk27 : (b = 0x2e#8 ∨ b = 0x30#8) →
        (ptsTo slicePtr dq bs ∗ ptsToUninit sretPtr 24) ⊢
          wpBlockTerm arm64V4Arch .erased envCtx cfg parseNumber_l2 ab post tailPost onExit
            27 [.int .w64 slicePtr, .int .w64 (BitVec.ofNat 64 bs.length),
                .int .w64 sretPtr, .int .w64 mant, .int .w64 (BitVec.ofNat 64 afterInt.length),
                .int .w64 (if valid then 1#64 else 0#64), .int .w64 exp, .int .w64 sciExp,
                .int .w64 (BitVec.ofInt 64 ((intBytes.length + fracBytes.length : Int) - 19 - seenZ)),
                .int .w64 (BitVec.ofNat 64 (b :: rest).length),
                .int .w64 (slicePtr + BitVec.ofNat 64 off),
                .int .w64 (BitVec.zeroExtend 64 b)] := by
      intro hzd
      have hpred : (b == 0x2e#8 || b == 0x30#8) = true := by
        rcases hzd with rfl | rfl <;> decide
      have hsp_b : spanBytes (fun x => x == 0x2e#8 || x == 0x30#8) (b :: rest) =
          (b :: (spanBytes (fun x => x == 0x2e#8 || x == 0x30#8) rest).1,
           (spanBytes (fun x => x == 0x2e#8 || x == 0x30#8) rest).2) := by
        conv => lhs; unfold spanBytes
        simp only [hpred, ↓reduceIte]
      refine wpBlockTerm_enter envCtx cfg parseNumber_l2 ab _ _ onExit 27 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
      rw [pn_val_select_w32, pn_b27_zero_or_dot b hzd,
          show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
          pn_bv64_eq_iff (by omega) (by decide)]
      let seenZ' := seenZ + (if b == 0x30#8 then 1 else 0)
      have hsub_z : BitVec.ofInt 64 ((intBytes.length + fracBytes.length : Int) - 19 - seenZ) -
          (if (b == 0x30#8) = true then 1#64 else 0#64) =
          BitVec.ofInt 64 ((intBytes.length + fracBytes.length : Int) - 19 - seenZ') := by
        dsimp only [seenZ']
        cases hb0 : (b == 0x30#8)
        · simp only [Bool.false_eq_true, ↓reduceIte, pn_bv64_sub_zero, Nat.add_zero]
        · simp only [↓reduceIte, pn_bv64_ofInt_sub_one]; congr 1; omega
      have hsz'_eq : seenZ' + ((spanBytes (fun x => x == 0x2e#8 || x == 0x30#8) rest).1.filter (· == 0x30#8)).length =
          ((spanBytes (fun x => x == 0x2e#8 || x == 0x30#8) bs).1.filter (· == 0x30#8)).length := by
        rw [hsp_b] at hsz_eq
        dsimp only [seenZ']
        cases hb0 : (b == 0x30#8)
        · simp only [List.filter_cons, hb0, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hsz_eq ⊢
          exact hsz_eq
        · simp only [List.filter_cons, hb0, ↓reduceIte, List.length_cons] at hsz_eq ⊢
          omega
      rw [hsub_z]
      cases hrest : rest with
      | nil =>
        simp only [List.length_singleton, decide_true, ↓reduceIte]
        rw [hrest] at hsz'_eq
        simp only [spanBytes, List.filter_nil, List.length_nil, Nat.add_zero] at hsz'_eq
        refine Entails.trans (by sep_perm) (hBlk30 seenZ' (by dsimp only [seenZ']; split <;> omega) hsz'_eq)
      | cons b2 r2 =>
        have hne1 : (b :: b2 :: r2).length ≠ 1 := by simp
        simp only [hne1, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [show BitVec.ofNat 64 1 = 1#64 from rfl,
            pn_bv64_sub1_of_pos (by simp : 1 ≤ (b :: b2 :: r2).length) (by rw [← hrest]; omega),
            show (b :: b2 :: r2).length - 1 = (b2 :: r2).length by simp,
            pn_bv64_add_ofNat_succ, ← hrest]
        have hdrop1 : bs.drop (off + 1) = rest := by rw [← List.drop_drop, hdrop]; rfl
        refine Entails.trans (by sep_perm)
          (ih (off + 1) seenZ' (by rw [hrest]; simp) hdrop1 (by simp at hoff; omega)
            (by dsimp only [seenZ']; split <;> omega) hsz'_eq)
    -- Block 28: load b and check b == '.'
    refine wpBlockTerm_enter envCtx cfg parseNumber_l2 ab _ _ onExit 28 _ _ _ _ rfl _ ?_
    refine Entails.trans (by sep_perm)
      (wpOps_load_byte_at_erased _ _ _ _ _ _ _ _ _ slicePtr dq bs off (by v4_eval) hoff_lt ?_)
    rw [hget]
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
    have hdot_iff : (BitVec.zeroExtend 32 b == 46#32) = (b == 0x2e#8) :=
      pn_bv8_zext32_eq_iff b 0x2e#8
    simp only [hdot_iff]
    cases hdot : (b == 0x2e#8)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      -- Block 29: check b == '0'
      refine wpBlockTerm_enter envCtx cfg parseNumber_l2 ab _ _ onExit 29 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
      have hz_iff : (BitVec.zeroExtend 32 b == 48#32) = (b == 0x30#8) :=
        pn_bv8_zext32_eq_iff b 0x30#8
      simp only [pn_bv8_zext64_trunc32, hz_iff]
      cases hz0 : (b == 0x30#8)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hsp_stop : (spanBytes (fun x => x == 0x2e#8 || x == 0x30#8) (b :: rest)).1 = [] := by
          simp [spanBytes, hdot, hz0]
        rw [hsp_stop] at hsz_eq
        simp only [List.filter_nil, List.length_nil, Nat.add_zero] at hsz_eq
        refine Entails.trans (by sep_perm) (hBlk30 seenZ (by omega) hsz_eq)
      · simp only [↓reduceIte]
        exact hBlk27 (Or.inr (beq_iff_eq.mp hz0))
    · simp only [↓reduceIte]
      exact hBlk27 (Or.inl (beq_iff_eq.mp hdot))

/-! ## 7. Post-Exponent Dispatch (`B12` -> `B13`/`B14`/`B25`/`B26` -> `B28`/`B64`/`B65`) -/

theorem pn_blk12_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (intBytes afterInt fracBytes : List (BitVec 8))
    (mant exp sciExp : BitVec 64) (valid : Bool)
    (hbs_lt : bs.length < 2 ^ 62)
    (hsp_int : spanBytes isAsciiDigitB bs = (intBytes, afterInt))
    (hfrac_def : fracBytes =
      (match afterInt with | 0x2e#8 :: afterDot => spanBytes isAsciiDigitB afterDot | _ => ([], afterInt)).1)
    (hdig_pos : 0 < intBytes.length + fracBytes.length)
    (hPost :
      let digitCount := intBytes.length + fracBytes.length
      let res :=
        if digitCount < 20 then
          some ⟨exp, mant, false⟩
        else
          let (lzDot, _) := spanBytes (fun b => b == 0x2e#8 || b == 0x30#8) bs
          let leadingZeros := (lzDot.filter (· == 0x30#8)).length
          if digitCount - leadingZeros ≤ 19 then
            some ⟨exp, mant, false⟩
          else
            let (mInt, cInt) := parseCappedDigits intBytes 0
            if mInt > 999999999999999999 then
              some ⟨BitVec.ofNat 64 (intBytes.length - cInt) + sciExp, BitVec.ofNat 64 mInt, true⟩
            else
              let (mFrac, cFrac) := parseCappedDigits fracBytes mInt
              some ⟨(-BitVec.ofNat 64 cFrac) + sciExp, BitVec.ofNat 64 mFrac, true⟩
      (PnOptionAt sretPtr (if valid then res else none) ∗ ptsTo slicePtr dq bs) ⊢ post []) :
    (ptsToUninit sretPtr 24 ∗ ptsTo slicePtr dq bs) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg parseNumber_l2 ab post tailPost onExit
        12 [.int .w64 slicePtr, .int .w64 (BitVec.ofNat 64 bs.length),
            .int .w64 sretPtr, .int .w64 mant, .int .w64 (BitVec.ofNat 64 afterInt.length),
            .int .w64 (if valid then 1#64 else 0#64), .int .w64 exp, .int .w64 sciExp,
            .int .w64 (BitVec.ofNat 64 (intBytes.length + fracBytes.length))] := by
  have hbs_len : intBytes.length + afterInt.length = bs.length := by
    have h := congrArg List.length (pn_spanBytes_eq_append isAsciiDigitB bs)
    rw [hsp_int, List.length_append] at h; exact h
  have hdig_le_bs : intBytes.length + fracBytes.length ≤ bs.length :=
    pn_digits_le_len hsp_int hfrac_def
  refine wpBlockTerm_enter envCtx cfg parseNumber_l2 ab _ _ onExit 12 _ _ _ _ rfl _ ?_
  refine wpOps_skipPure_direct rfl ?_
  apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
  rw [pn_bv64_sge20_iff (intBytes.length + fracBytes.length) (by omega)]
  by_cases h20 : 20 ≤ intBytes.length + fracBytes.length
  · simp only [h20, decide_true, ↓reduceIte]
    have hnot20 : ¬(intBytes.length + fracBytes.length < 20) := by omega
    dsimp only at hPost; simp only [hnot20, ↓reduceIte] at hPost
    -- Block 25: bs.length == 0 is false!
    refine wpBlockTerm_enter envCtx cfg parseNumber_l2 ab _ _ onExit 25 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
    rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
        pn_bv64_eq_iff (by omega) (by decide)]
    have hbs_ne0 : bs.length ≠ 0 := by omega
    simp only [hbs_ne0, decide_false, Bool.false_eq_true, ↓reduceIte]
    -- Block 26 -> Block 28
    refine wpBlockTerm_enter envCtx cfg parseNumber_l2 ab _ _ onExit 26 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
    rw [BitVec.zero_or, BitVec.zero_or, pn_bv64_ofNat_sub_19]
    have hz : ((intBytes.length + fracBytes.length : Nat) : Int) - 19 =
        (intBytes.length + fracBytes.length : Int) - 19 - (0 : Nat) := by omega
    rw [hz]
    have h28 := pn_blk28_wp envCtx cfg ab post tailPost onExit sretPtr slicePtr dq bs
      intBytes afterInt fracBytes mant exp sciExp valid hbs_lt hsp_int hfrac_def hPost
      bs 0 0 (by cases bs with | nil => simp at hbs_ne0 | cons _ _ => simp)
      (List.drop_zero) (Nat.zero_add _) (Nat.le_refl 0) (Nat.zero_add _)
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using h28
  · simp only [h20, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hlt20 : intBytes.length + fracBytes.length < 20 := by omega
    dsimp only at hPost; simp only [hlt20, ↓reduceIte] at hPost
    -- Block 13 -> Block 65 (if !valid) else Block 14 -> Block 64
    refine wpBlockTerm_enter envCtx cfg parseNumber_l2 ab _ _ onExit 13 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
    cases valid
    · simp only [Bool.false_eq_true, ↓reduceIte] at hPost ⊢
      exact pn_blk65_wp envCtx cfg ab post tailPost onExit sretPtr slicePtr dq bs hPost
    · simp only [↓reduceIte] at hPost ⊢
      refine wpBlockTerm_enter envCtx cfg parseNumber_l2 ab _ _ onExit 14 _ _ _ _ rfl _ ?_
      apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
      exact pn_blk64_wp envCtx cfg ab post tailPost onExit sretPtr slicePtr dq bs mant exp false hPost

end VerifiedLibraries.RustStd
