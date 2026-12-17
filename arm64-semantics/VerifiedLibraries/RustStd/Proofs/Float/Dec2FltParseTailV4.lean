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
public import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltParseV4

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.RustStd.Pure.Float.Dec2Flt

/-! ## Pure Helpers Shared by `parse_decimal_seq` V4 WP Proofs -/

theorem pds_bv64_add_loc_len8 (loc : BitVec 64) (len : Nat) :
    loc + BitVec.ofNat 64 len + 8#64 = loc + 8#64 + BitVec.ofNat 64 len := by bv_omega

theorem pds_bv64_sub_19 (len : Nat) (hle : len ≤ 18) :
    19#64 - BitVec.ofNat 64 len = BitVec.ofNat 64 (19 - len) := by
  have : len < 2 ^ 64 := by omega
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_sub, Nat.mod_eq_of_lt (by omega : len < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 19 - len < 2 ^ 64)]
  omega

theorem pds_bv64_gt18_iff (n : Nat) (hn : n ≤ 768) :
    BitVec.ult 18#64 (BitVec.ofNat 64 n) = decide (18 < n) := by
  simp [BitVec.ult, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]

theorem pds_bv64_sub_of_le {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_sub, Nat.mod_eq_of_lt ha,
        Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : a - b < 2 ^ 64)]
  omega

theorem pds_bv64_sub1_of_pos {n : Nat} (h1 : 1 ≤ n) (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n - 1#64 = BitVec.ofNat 64 (n - 1) :=
  pds_bv64_sub_of_le h1 hn

theorem pds_bv64_eq_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a == BitVec.ofNat 64 b) = decide (a = b) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · intro h
    have ht := congrArg BitVec.toNat h
    simp [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at ht
    exact ht
  · intro h; rw [h]

theorem pds_bv64_ult_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ult (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  simp [BitVec.ult, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem pds_bv64_ule_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ule (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a ≤ b) := by
  simp [BitVec.ule, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem pds_bv64_add_ofNat_succ (p : BitVec 64) (k : Nat) :
    p + BitVec.ofNat 64 k + 1#64 = p + BitVec.ofNat 64 (k + 1) := by
  rw [BitVec.ofNat_add]; bv_omega

theorem pds_bv64_add_ofNat_add2 (p : BitVec 64) (k : Nat) :
    p + BitVec.ofNat 64 k + 2#64 = p + BitVec.ofNat 64 (k + 2) := by
  rw [BitVec.ofNat_add]; bv_omega

theorem pds_bv64_add_ofNat_add (p : BitVec 64) (a b : Nat) :
    p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.ofNat_add]; bv_omega

theorem pds_bv64_sub1_add_pos (base : BitVec 64) {m : Nat} (hm1 : 1 ≤ m) (hmlt : m < 2 ^ 64) :
    BitVec.ofNat 64 m + (base - 1#64) = base + BitVec.ofNat 64 (m - 1) := by
  have hm : BitVec.ofNat 64 m = BitVec.ofNat 64 (m - 1) + 1#64 := by
    rw [show m = (m - 1) + 1 by omega, BitVec.ofNat_add]; rfl
  rw [hm]; bv_omega

theorem pds_bv8_sub48_le9_iff (b : BitVec 8) :
    BitVec.ule (BitVec.zeroExtend 32 b - 48#32) 9#32 = isAsciiDigitB b := by
  have hb : b.toNat < 256 := b.isLt
  rw [Bool.eq_iff_iff]
  simp only [BitVec.ule, isAsciiDigitB, Bool.and_eq_true, decide_eq_true_eq,
    BitVec.toNat_sub, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 32)]
  change ((4294967296 - 48 + b.toNat) % 4294967296 ≤ 9) ↔ (48 ≤ b.toNat ∧ b.toNat ≤ 57)
  omega

theorem pds_bv8_sub48_gt9_iff (b : BitVec 8) :
    BitVec.ult 9#32 (BitVec.zeroExtend 32 b - 48#32) = !isAsciiDigitB b := by
  have hb : b.toNat < 256 := b.isLt
  rw [Bool.eq_iff_iff]
  simp only [BitVec.ult, isAsciiDigitB, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not, decide_eq_true_eq, BitVec.toNat_sub, BitVec.zeroExtend_eq_setWidth,
    BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 32)]
  change (9 < (4294967296 - 48 + b.toNat) % 4294967296) ↔ (¬48 ≤ b.toNat ∨ ¬b.toNat ≤ 57)
  omega

theorem pds_bv8_sub48_val32 {b : BitVec 8} (h : isAsciiDigitB b = true) :
    BitVec.zeroExtend 32 b - 48#32 = BitVec.ofNat 32 (b.toNat - 0x30) := by
  have hb : b.toNat < 256 := b.isLt
  simp only [isAsciiDigitB, Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 : 48 ≤ b.toNat := h.1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : b.toNat - 48 < 2 ^ 32)]
  change (4294967296 - 48 + b.toNat) % 4294967296 = b.toNat - 48
  omega

theorem pds_bv8_sub48_val64 {b : BitVec 8} (h : isAsciiDigitB b = true) :
    BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b - 48#32) = BitVec.ofNat 64 (b.toNat - 0x30) := by
  rw [pds_bv8_sub48_val32 h]
  have hb : b.toNat < 256 := b.isLt
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_eq_of_lt (by omega : b.toNat - 48 < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : b.toNat - 48 < 2 ^ 64)]

theorem pds_bv8_or20_eq65_iff (b : BitVec 8) :
    ((BitVec.zeroExtend 32 b ||| 32#32) == 101#32) = ((b ||| 0x20#8) == 0x65#8) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  constructor
  · intro h
    have ht := congrArg BitVec.toNat h
    have hb : b.toNat < 256 := b.isLt
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_or, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 32)] at ht ⊢
    exact ht
  · intro h
    have ht := congrArg BitVec.toNat h
    have hb : b.toNat < 256 := b.isLt
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_or, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 32)] at ht ⊢
    exact ht

theorem pds_bv8_zext32_eq_iff (b c : BitVec 8) :
    (BitVec.zeroExtend 32 b == BitVec.zeroExtend 32 c) = (b == c) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  have hb : b.toNat < 256 := b.isLt
  have hc : c.toNat < 256 := c.isLt
  constructor
  · intro h
    have ht := congrArg BitVec.toNat h
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : c.toNat < 2 ^ 32)] at ht
    exact BitVec.eq_of_toNat_eq ht
  · intro h; rw [h]

theorem pds_trunc32_zext64_bv8 (b : BitVec 8) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 b) = BitVec.zeroExtend 32 b := by
  have hb : b.toNat < 256 := b.isLt
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.truncate_eq_setWidth,
        
        Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 32)]

theorem pds_trunc32_ofNat64 (n : Nat) :
    BitVec.truncate 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.truncate_eq_setWidth]

theorem pds_zext64_ofNat32 (n : Nat) (hn : n < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_eq_of_lt hn,
        Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]

theorem pds_slt32_65536_iff {acc : Nat} (hacc : acc < 2 ^ 30) :
    BitVec.slt (BitVec.ofNat 32 acc) 65536#32 = decide (acc < 65536) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  simp only [BitVec.slt, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, decide_eq_true_eq,
    Nat.mod_eq_of_lt (by omega : acc < 2 ^ 32)]
  have h1 : 2 * acc < 2 ^ 32 := by omega
  have h2 : 2 * (65536 % 2 ^ 32) < 2 ^ 32 := by decide
  simp only [h1, h2, ↓reduceIte]
  omega

theorem pds_bv32_add_sub_cancel (a b : BitVec 32) :
    b + (a - b) = a := by bv_omega

theorem pds_bv8_sub30_ne_zero {b : BitVec 8} (hd : isAsciiDigitB b = true) (hne : b ≠ 0x30#8) :
    b.toNat - 0x30 ≠ 0 := by
  simp only [isAsciiDigitB, Bool.and_eq_true, decide_eq_true_eq] at hd
  intro h0
  apply hne
  apply BitVec.eq_of_toNat_eq
  change b.toNat = 48
  omega

theorem pds_asciiDigit_ne_dot {b : BitVec 8} (h : isAsciiDigitB b = true) :
    (b == 0x2e#8) = false := by
  apply beq_false_of_ne; intro heq; subst heq; simp [isAsciiDigitB] at h

theorem pds_val_select_int32 (c : Bool) (a b : BitVec W.w32.bits) :
    Val.asInt .w32
      (if (if c = true then Val.int .w32 a else Val.int .w32 b).ty = .int .w32
       then (if c = true then Val.int .w32 a else Val.int .w32 b)
       else Val.default (.int .w32)) =
    (if c = true then a else b) := by
  cases c <;> simp [Val.ty, Val.asInt]

theorem pds_bv64_add_ofInt0 (x : BitVec 64) : x + BitVec.ofInt 64 0 = x := by
  change x + 0#64 = x; exact BitVec.add_zero x

/-- Active digit-prefix invariant on the 768-byte local buffer `[loc + 8 .. loc + 776)`. -/
@[expose] def PdsBufMatches (buf : List (BitVec 8)) (digs : List Nat) : Prop :=
  buf.length = 768 ∧
  buf.take (min digs.length 768) = (digs.take 768).map (BitVec.ofNat 8)

theorem pdsBufMatches_nil (buf : List (BitVec 8)) (hlen : buf.length = 768) :
    PdsBufMatches buf [] :=
  ⟨hlen, by simp⟩

theorem pdsBufMatches_snoc_lt {buf : List (BitVec 8)} {digs : List Nat} {d : Nat}
    (h : PdsBufMatches buf digs) (hlt : digs.length < 768) :
    PdsBufMatches (buf.set digs.length (BitVec.ofNat 8 d)) (digs ++ [d]) := by
  rcases h with ⟨hlen, htake⟩
  refine ⟨by rw [List.length_set, hlen], ?_⟩
  have hmin1 : min (digs ++ [d]).length 768 = digs.length + 1 := by simp; omega
  have hmin0 : min digs.length 768 = digs.length := Nat.min_eq_left (Nat.le_of_lt hlt)
  have htake_d : (digs ++ [d]).take 768 = digs ++ [d] :=
    List.take_of_length_le (by simp; omega)
  have htake_d0 : digs.take 768 = digs := List.take_of_length_le (Nat.le_of_lt hlt)
  rw [hmin0, htake_d0] at htake
  rw [hmin1, htake_d, List.map_append, List.map_singleton]
  have hlen_t : (buf.take digs.length).length = digs.length := List.length_take_of_le (by omega)
  have hset : (buf.set digs.length (BitVec.ofNat 8 d)).take (digs.length + 1) =
      buf.take digs.length ++ [BitVec.ofNat 8 d] := by
    rw [List.take_add_one, List.getElem?_set_self (by omega)]
    have hpre : (buf.set digs.length (BitVec.ofNat 8 d)).take digs.length = buf.take digs.length := by
      apply List.ext_getElem
      · simp [hlen]
      · intro i hi1 hi2
        simp only [List.getElem_take, List.getElem_set]
        have hne : digs.length ≠ i := by simp at hi1; omega
        simp [hne]
    rw [hpre]; simp
  rw [hset, htake]

theorem pdsBufMatches_snoc_ge {buf : List (BitVec 8)} {digs : List Nat} {d : Nat}
    (h : PdsBufMatches buf digs) (hge : 768 ≤ digs.length) :
    PdsBufMatches buf (digs ++ [d]) := by
  rcases h with ⟨hlen, htake⟩
  refine ⟨hlen, ?_⟩
  have hmin1 : min (digs ++ [d]).length 768 = 768 := by simp; omega
  have hmin0 : min digs.length 768 = 768 := Nat.min_eq_right hge
  have htake_app : (digs ++ [d]).take 768 = digs.take 768 :=
    List.take_append_of_le_length hge
  rw [hmin1, htake_app]
  conv => lhs; rw [← hmin0]
  exact htake

theorem pdsBufMatches_append8_lt {buf : List (BitVec 8)} {digs : List Nat}
    (chunk : List (BitVec 8)) (h : PdsBufMatches buf digs)
    (hchunk : chunk.length = 8) (hlt : digs.length + 8 ≤ 768) :
    PdsBufMatches
      (buf.take digs.length ++
        chunk.map (fun (b : BitVec 8) => BitVec.ofNat 8 (b.toNat - 0x30)) ++
        buf.drop (digs.length + 8))
      (digs ++ chunk.map (fun (b : BitVec 8) => b.toNat - 0x30)) := by
  rcases h with ⟨hlen, htake⟩
  have htl : (buf.take digs.length).length = digs.length := List.length_take_of_le (by omega)
  have hcl : (chunk.map (fun (b : BitVec 8) => BitVec.ofNat 8 (b.toNat - 0x30))).length = 8 := by
    simp [hchunk]
  refine ⟨by simp [htl, hcl, List.length_drop, hlen]; omega, ?_⟩
  have hmin0 : min digs.length 768 = digs.length := Nat.min_eq_left (by omega)
  have htake_d0 : digs.take 768 = digs := List.take_of_length_le (by omega)
  rw [hmin0, htake_d0] at htake
  have hcd_len : (chunk.map (fun (b : BitVec 8) => b.toNat - 0x30)).length = 8 := by simp [hchunk]
  have hmin1 : min (digs ++ chunk.map (fun (b : BitVec 8) => b.toNat - 0x30)).length 768 = digs.length + 8 := by
    rw [List.length_append, hcd_len]; omega
  have htake_d1 : (digs ++ chunk.map (fun (b : BitVec 8) => b.toNat - 0x30)).take 768 =
      digs ++ chunk.map (fun (b : BitVec 8) => b.toNat - 0x30) :=
    List.take_of_length_le (by rw [List.length_append, hcd_len]; omega)
  rw [hmin1, htake_d1]
  have hl2 : (buf.take digs.length ++ chunk.map (fun (b : BitVec 8) => BitVec.ofNat 8 (b.toNat - 0x30))).length =
      digs.length + 8 := by rw [List.length_append, htl, hcl]
  rw [← hl2, List.take_left, htake, List.map_append, List.map_map]
  rfl

/-- Extract base-10 digits (`b.toNat - 0x30`) from a slice containing only `'.'` and ASCII digits. -/
@[expose] def digitsIgnoringDot : List (BitVec 8) → List Nat
  | [] => []
  | b :: rest =>
    if b == 0x2e#8 then digitsIgnoringDot rest
    else (b.toNat - 0x30) :: digitsIgnoringDot rest

theorem digitsIgnoringDot_append (xs ys : List (BitVec 8)) :
    digitsIgnoringDot (xs ++ ys) = digitsIgnoringDot xs ++ digitsIgnoringDot ys := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    simp only [List.cons_append, digitsIgnoringDot]
    split
    · exact ih
    · rw [List.cons_append, ih]

theorem digitsIgnoringDot_map_digits {xs : List (BitVec 8)}
    (h : ∀ b ∈ xs, isAsciiDigitB b = true) :
    digitsIgnoringDot xs = xs.map (fun (b : BitVec 8) => b.toNat - 0x30) := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    have hb : isAsciiDigitB b = true := h b (List.mem_cons_self ..)
    have hnot_dot : (b == 0x2e#8) = false := pds_asciiDigit_ne_dot hb
    simp only [digitsIgnoringDot, hnot_dot, Bool.false_eq_true, ↓reduceIte, List.map_cons]
    exact congrArg _ (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

/-- Count trailing `'0'` bytes in a reversed mantissa suffix while skipping `'.'`. -/
@[expose] def countBackZeros : List (BitVec 8) → Nat
  | [] => 0
  | b :: rest =>
    if b == 0x2e#8 then countBackZeros rest
    else if b == 0x30#8 then 1 + countBackZeros rest
    else 0

private theorem trimTrailingZeros_append_singleton_nz (ds : List Nat) {d : Nat} (hd : d ≠ 0) :
    trimTrailingZeros (ds ++ [d]) = ds ++ [d] := by
  induction ds with
  | nil =>
    simp only [List.nil_append, trimTrailingZeros, beq_false_of_ne hd, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte]
  | cons x xs ih =>
    simp only [List.cons_append, trimTrailingZeros, ih]
    have hne : ((xs ++ [d]) == []) = false := by simp
    simp [hne]

theorem countBackZeros_eq_sub_trimmed {rev : List (BitVec 8)}
    (hall : ∀ b ∈ rev, b = 0x2e#8 ∨ isAsciiDigitB b = true)
    (hne : rev ≠ [])
    (hfirst_dig : isAsciiDigitB (rev.reverse.getD 0 0#8) = true)
    (hfirst_nz : rev.reverse.getD 0 0#8 ≠ 0x30#8) :
    (digitsIgnoringDot rev.reverse).length -
      (trimTrailingZeros (digitsIgnoringDot rev.reverse)).length =
      countBackZeros rev := by
  induction rev with
  | nil => exact absurd rfl hne
  | cons b r ih =>
    have hb_mem : b = 0x2e#8 ∨ isAsciiDigitB b = true := hall b (List.mem_cons_self ..)
    have hr_all : ∀ x ∈ r, x = 0x2e#8 ∨ isAsciiDigitB x = true :=
      fun x hx => hall x (List.mem_cons_of_mem _ hx)
    rw [List.reverse_cons] at hfirst_dig hfirst_nz ⊢
    by_cases hdot : b = 0x2e#8
    · subst hdot
      have hr_ne : r ≠ [] := by
        intro hr0; subst hr0; simp [isAsciiDigitB] at hfirst_dig
      have hr_pos : 0 < r.reverse.length := by
        cases r with | nil => exact absurd rfl hr_ne | cons _ _ => simp
      have hhd_eq : (r.reverse ++ [0x2e#8]).getD 0 0#8 = r.reverse.getD 0 0#8 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hr_pos,
            ← List.getD_eq_getElem?_getD]
      rw [hhd_eq] at hfirst_dig hfirst_nz
      simp only [digitsIgnoringDot_append, digitsIgnoringDot, beq_self_eq_true, ↓reduceIte,
        List.append_nil, countBackZeros]
      exact ih hr_all hr_ne hfirst_dig hfirst_nz
    · have hb_dig : isAsciiDigitB b = true := hb_mem.resolve_left hdot
      have hdotF : (b == 0x2e#8) = false := beq_false_of_ne hdot
      by_cases hz : b = 0x30#8
      · subst hz
        have hr_ne : r ≠ [] := by
          intro hr0; subst hr0; exact hfirst_nz rfl
        have hr_pos : 0 < r.reverse.length := by
          cases r with | nil => exact absurd rfl hr_ne | cons _ _ => simp
        have hhd_eq : (r.reverse ++ [0x30#8]).getD 0 0#8 = r.reverse.getD 0 0#8 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hr_pos,
              ← List.getD_eq_getElem?_getD]
        rw [hhd_eq] at hfirst_dig hfirst_nz
        have hdigs_app : digitsIgnoringDot (r.reverse ++ [0x30#8]) =
            digitsIgnoringDot r.reverse ++ [0] := by
          simp [digitsIgnoringDot_append, digitsIgnoringDot]
        have htr_ne : trimTrailingZeros (digitsIgnoringDot r.reverse) ≠ [] := by
          cases hrr : r.reverse with
          | nil => exact absurd (List.reverse_eq_nil_iff.mp hrr) hr_ne
          | cons f fs =>
            rw [hrr] at hfirst_dig hfirst_nz
            simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
              at hfirst_dig hfirst_nz
            have hf_not_dot : (f == 0x2e#8) = false := pds_asciiDigit_ne_dot hfirst_dig
            have hf_nz : f.toNat - 0x30 ≠ 0 := pds_bv8_sub30_ne_zero hfirst_dig hfirst_nz
            simp only [digitsIgnoringDot, hf_not_dot, Bool.false_eq_true, ↓reduceIte]
            exact (trimTrailingZeros_head hf_nz).1
        have htr_pos : 1 ≤ (trimTrailingZeros (digitsIgnoringDot r.reverse)).length := by
          cases htr : trimTrailingZeros (digitsIgnoringDot r.reverse) with
          | nil => exact absurd htr htr_ne
          | cons _ _ => simp
        have htr_le := trimTrailingZeros_length_le (digitsIgnoringDot r.reverse)
        have hih := ih hr_all hr_ne hfirst_dig hfirst_nz
        rw [hdigs_app, show ([0] : List Nat) = List.replicate 1 0 from rfl,
            trimTrailingZeros_append_zeros, List.length_append, List.length_replicate]
        simp only [countBackZeros, show (0x30#8 == 0x2e#8) = false by decide,
          Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
        omega
      · have hzF : (b == 0x30#8) = false := beq_false_of_ne hz
        have hdnz : b.toNat - 0x30 ≠ 0 := pds_bv8_sub30_ne_zero hb_dig hz
        have hdigs_app : digitsIgnoringDot (r.reverse ++ [b]) =
            digitsIgnoringDot r.reverse ++ [b.toNat - 0x30] := by
          simp [digitsIgnoringDot_append, digitsIgnoringDot, hdotF]
        rw [hdigs_app, trimTrailingZeros_append_singleton_nz _ hdnz, Nat.sub_self]
        simp [countBackZeros, hdotF, hzF]

/-! ## Local `DecimalSeq` Buffer Layout & Packing Helpers -/

/-- The 5-part split of the 784-byte local `DecimalSeq` alloca at `loc = ab 0`
    (the 3 trailing padding bytes remain `ptsToUninit` until Block 75's `memcpy`). -/
@[expose] def PdsLocalState (loc : BitVec 64) (locLen : BitVec 64)
    (buf : List (BitVec 8)) (locDp : BitVec 32) (locTrunc : BitVec 8) : SepProp :=
  ptsToU64 loc .full locLen ∗
  ptsTo (loc + 8#64) .full buf ∗
  ptsToU32 (loc + 776#64) .full locDp ∗
  ptsToU8 (loc + 780#64) .full locTrunc ∗
  ptsToUninit (loc + 781#64) 3

private theorem pdsLocalState_to_prefix781 (loc locLen : BitVec 64)
    (buf : List (BitVec 8)) (locDp : BitVec 32) (locTrunc : BitVec 8)
    (hbuf : buf.length = 768) :
    PdsLocalState loc locLen buf locDp locTrunc ⊢
      ptsTo loc .full
        (Arm64.leBytes64 locLen ++ buf ++ Arm64.leBytes32 locDp ++ [locTrunc]) ∗
      ptsToUninit (loc + 781#64) 3 := by
  unfold PdsLocalState ptsToU64 ptsToU32 ptsToU8
  have h1 : (Arm64.leBytes64 locLen).length = 8 := by simp [Arm64.leBytes64]
  have h2 : (Arm64.leBytes32 locDp).length = 4 := by simp [Arm64.leBytes32]
  have hp3 : ptsTo (loc + 776#64) .full (Arm64.leBytes32 locDp ++ [locTrunc]) =
      (ptsTo (loc + 776#64) .full (Arm64.leBytes32 locDp) ∗
       ptsTo (loc + 780#64) .full [locTrunc]) := by
    rw [ptsTo_append (by simp [h2]), h2]
    have h780 : loc + 776#64 + 4#64 = loc + 780#64 := by bv_omega
    rw [show BitVec.ofNat 64 4 = 4#64 from rfl, h780]
  have hp2 : ptsTo (loc + 8#64) .full (buf ++ (Arm64.leBytes32 locDp ++ [locTrunc])) =
      (ptsTo (loc + 8#64) .full buf ∗
       ptsTo (loc + 776#64) .full (Arm64.leBytes32 locDp ++ [locTrunc])) := by
    rw [ptsTo_append (by simp [hbuf, h2]), hbuf]
    have h776 : loc + 8#64 + 768#64 = loc + 776#64 := by bv_omega
    rw [show BitVec.ofNat 64 768 = 768#64 from rfl, h776]
  have hp1 : ptsTo loc .full
      (Arm64.leBytes64 locLen ++ (buf ++ (Arm64.leBytes32 locDp ++ [locTrunc]))) =
      (ptsTo loc .full (Arm64.leBytes64 locLen) ∗
       ptsTo (loc + 8#64) .full (buf ++ (Arm64.leBytes32 locDp ++ [locTrunc]))) := by
    rw [ptsTo_append (by simp [h1, hbuf, h2]), h1]
  simp only [List.append_assoc]
  rw [hp1, hp2, hp3]
  sep_perm

private theorem pdsBytes_to_decimalSeqAt (ptr : BitVec 64) (ds : PureDecSeq)
    (buf padTail : List (BitVec 8))
    (hlen : ds.digits.length ≤ 768) (hbuf : buf.length = 768)
    (htake : buf.take ds.digits.length = ds.digits.map (BitVec.ofNat 8))
    (hpad : padTail.length = 3) (hva : ptr.toNat + 784 ≤ 2 ^ 64) :
    ptsTo ptr .full
      (Arm64.leBytes64 (BitVec.ofNat 64 ds.digits.length) ++ buf ++
        Arm64.leBytes32 ds.dp ++ [if ds.truncated then 1#8 else 0#8] ++ padTail) ⊢
      DecimalSeqAt ptr .full ds := by
  have h1 : (Arm64.leBytes64 (BitVec.ofNat 64 ds.digits.length)).length = 8 := by simp [Arm64.leBytes64]
  have h2 : (Arm64.leBytes32 ds.dp).length = 4 := by simp [Arm64.leBytes32]
  have hp4 : ptsTo (ptr + 780#64) .full ([if ds.truncated then 1#8 else 0#8] ++ padTail) =
      (ptsTo (ptr + 780#64) .full [if ds.truncated then 1#8 else 0#8] ∗
       ptsTo (ptr + 781#64) .full padTail) := by
    rw [ptsTo_append (by simp [hpad])]
    simp [BitVec.add_assoc]
  have hp3 : ptsTo (ptr + 776#64) .full
      (Arm64.leBytes32 ds.dp ++ ([if ds.truncated then 1#8 else 0#8] ++ padTail)) =
      (ptsTo (ptr + 776#64) .full (Arm64.leBytes32 ds.dp) ∗
       ptsTo (ptr + 780#64) .full ([if ds.truncated then 1#8 else 0#8] ++ padTail)) := by
    rw [ptsTo_append (by simp [h2, hpad]), h2]
    have h780 : ptr + 776#64 + 4#64 = ptr + 780#64 := by bv_omega
    rw [show BitVec.ofNat 64 4 = 4#64 from rfl, h780]
  have hp2 : ptsTo (ptr + 8#64) .full
      (buf ++ (Arm64.leBytes32 ds.dp ++ ([if ds.truncated then 1#8 else 0#8] ++ padTail))) =
      (ptsTo (ptr + 8#64) .full buf ∗
       ptsTo (ptr + 776#64) .full
         (Arm64.leBytes32 ds.dp ++ ([if ds.truncated then 1#8 else 0#8] ++ padTail))) := by
    rw [ptsTo_append (by simp [hbuf, h2, hpad]), hbuf]
    have h776 : ptr + 8#64 + 768#64 = ptr + 776#64 := by bv_omega
    rw [show BitVec.ofNat 64 768 = 768#64 from rfl, h776]
  have hp1 : ptsTo ptr .full
      (Arm64.leBytes64 (BitVec.ofNat 64 ds.digits.length) ++
        (buf ++ (Arm64.leBytes32 ds.dp ++ ([if ds.truncated then 1#8 else 0#8] ++ padTail)))) =
      (ptsTo ptr .full (Arm64.leBytes64 (BitVec.ofNat 64 ds.digits.length)) ∗
       ptsTo (ptr + 8#64) .full
         (buf ++ (Arm64.leBytes32 ds.dp ++ ([if ds.truncated then 1#8 else 0#8] ++ padTail)))) := by
    rw [ptsTo_append (by simp [h1, hbuf, h2, hpad]), h1]
  simp only [List.append_assoc]
  rw [hp1, hp2, hp3, hp4, decimalSeqAt_def]
  refine Entails.trans ?_ (sepExists_intro _ buf)
  refine Entails.trans ?_ (sepExists_intro _ padTail)
  refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
    (sepConj_mono (AtomSep.pure_intro ⟨hlen, hbuf, htake, hpad, hva⟩) ?_)
  unfold ptsToU64 ptsToU32 ptsToU8
  sep_perm

/-! ## Bottom-Up V4 WP Lemmas for Blocks 75, 74, 73, 72, 71, 66–70, 58–65, 23–37, 57 -/

/-- Block 75: `memcpy(sretPtr, ab 0, 784)` and return `[]`. -/
theorem pds_blk75_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (hMemcpy : ∀ prefixBs : List (BitVec 8), envCtx.calls 1 16 (memcpyUninitTrailingPadV4Spec prefixBs 3))
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (ds : PureDecSeq) (buf : List (BitVec 8))
    (hlen : ds.digits.length ≤ 768) (hbuf : buf.length = 768)
    (htake : buf.take ds.digits.length = ds.digits.map (BitVec.ofNat 8))
    (hsret_va : sretPtr.toNat + 784 ≤ 2 ^ 64)
    (hloc_va : (ab 0).toNat + 784 ≤ 2 ^ 64)
    (hPost : (|==> (allocaRes parseDecimalSeq_l2.allocas ab ∗
              DecimalSeqAt sretPtr .full ds ∗ ptsTo slicePtr dq bs)) ⊢ post []) :
    (PdsLocalState (ab 0) (BitVec.ofNat 64 ds.digits.length) buf ds.dp
      (if ds.truncated then 1#8 else 0#8) ∗
     ptsToUninit sretPtr 784 ∗ ptsTo slicePtr dq bs) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg parseDecimalSeq_l2 ab post tailPost onExit
        75 [.int .w64 sretPtr] := by
  let prefixBs := Arm64.leBytes64 (BitVec.ofNat 64 ds.digits.length) ++ buf ++
    Arm64.leBytes32 ds.dp ++ [if ds.truncated then 1#8 else 0#8]
  have hpre_len : prefixBs.length = 781 := by
    simp [prefixBs, Arm64.leBytes64, Arm64.leBytes32, hbuf]
  refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 75 _ _ _ _ rfl _ ?_
  refine wpOps_skipPure_direct rfl ?_; v4_eval
  refine Entails.trans
    (sepConj_mono (pdsLocalState_to_prefix781 (ab 0) _ buf ds.dp _ hbuf)
      (Entails.refl _)) ?_
  refine Entails.trans (by rw [hpre_len]; sep_perm : _ ⊢
    ptsToUninit sretPtr (784#64 : BitVec 64).toNat ∗
    ptsTo (ab 0) .full prefixBs ∗
    ptsToUninit (ab 0 + BitVec.ofNat 64 prefixBs.length) 3 ∗
    ptsTo slicePtr dq bs) ?_
  refine wpOps_call_memcpy_uninit_pad_erased envCtx cfg ab onExit 1 _ _ _ _ (ptsTo slicePtr dq bs)
    sretPtr (ab 0) 784#64 prefixBs 3 (hMemcpy prefixBs)
    (by v4_eval; rw [BitVec.zero_or, pds_bv64_add_ofInt0]) (by rw [hpre_len]; rfl) hsret_va hloc_va ?_
  intro padTail hpad
  apply wpOps_nil_erased; apply wpTerm_ret_erased; v4_eval
  have hlocal_len : (prefixBs ++ padTail).length = 784 := by rw [List.length_append, hpre_len, hpad]
  refine Entails.trans (by sep_perm : _ ⊢
    ptsTo (ab 0) .full (prefixBs ++ padTail) ∗ ptsTo sretPtr .full (prefixBs ++ padTail) ∗ ptsTo slicePtr dq bs) ?_
  refine Entails.trans
    (sepConj_mono (ptsTo_uninit_of_full (ab 0) (prefixBs ++ padTail))
      (sepConj_mono
        (pdsBytes_to_decimalSeqAt sretPtr ds buf padTail hlen hbuf htake hpad hsret_va)
        (Entails.refl _))) ?_
  rw [hlocal_len]
  refine Entails.trans (bupd_frame_r _ _) ?_
  refine Entails.trans (bupd_mono ?_) hPost
  have ha : allocaRes parseDecimalSeq_l2.allocas ab =
      (⌜(ab 0).toNat + 784 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 784 ∗ emp) := rfl
  rw [ha]
  refine Entails.trans (by sep_perm : _ ⊢ emp ∗ (ptsToUninit (ab 0) 784 ∗
      DecimalSeqAt sretPtr .full ds ∗ ptsTo slicePtr dq bs))
    (Entails.trans (sepConj_mono (AtomSep.pure_intro hloc_va) (Entails.refl _)) (by sep_perm))

/-- Block 74: zero-pad `buf[len .. 19)` via `memset` when `len ≤ 18`, then jump to Block 75. -/
theorem pds_blk74_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (hMemset : ∀ oldBs : List (BitVec 8), envCtx.calls 0 16 (memsetV4Spec oldBs))
    (hMemcpy : ∀ prefixBs : List (BitVec 8), envCtx.calls 1 16 (memcpyUninitTrailingPadV4Spec prefixBs 3))
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (ds : PureDecSeq) (buf : List (BitVec 8))
    (hle18 : ds.digits.length ≤ 18) (hbuf : buf.length = 768)
    (htake : buf.take ds.digits.length = ds.digits.map (BitVec.ofNat 8))
    (hsret_va : sretPtr.toNat + 784 ≤ 2 ^ 64)
    (hloc_va : (ab 0).toNat + 784 ≤ 2 ^ 64)
    (hPost : (|==> (allocaRes parseDecimalSeq_l2.allocas ab ∗
              DecimalSeqAt sretPtr .full ds ∗ ptsTo slicePtr dq bs)) ⊢ post []) :
    (PdsLocalState (ab 0) (BitVec.ofNat 64 ds.digits.length) buf ds.dp
      (if ds.truncated then 1#8 else 0#8) ∗
     ptsToUninit sretPtr 784 ∗ ptsTo slicePtr dq bs) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg parseDecimalSeq_l2 ab post tailPost onExit
        74 [.int .w64 (BitVec.ofNat 64 ds.digits.length), .int .w64 sretPtr, .int .w64 (ab 0)] := by
  let n := ds.digits.length
  let midLen := 19 - n
  have hmid_eq : ((buf.drop n).take midLen).length = midLen := by simp [midLen, n, hbuf]; omega
  have htl : (buf.take n).length = n := List.length_take_of_le (by omega)
  have hbuf_split : ptsTo (ab 0 + 8#64) .full buf =
      (ptsTo (ab 0 + 8#64) .full (buf.take n) ∗
       ptsTo (ab 0 + 8#64 + BitVec.ofNat 64 n) .full ((buf.drop n).take midLen) ∗
       ptsTo (ab 0 + 8#64 + BitVec.ofNat 64 19) .full (buf.drop 19)) := by
    have h1 : buf = buf.take n ++ ((buf.drop n).take midLen ++ buf.drop 19) := by
      have hd : buf.drop n = (buf.drop n).take midLen ++ (buf.drop n).drop midLen :=
        (List.take_append_drop midLen (buf.drop n)).symm
      rw [List.drop_drop, show n + midLen = 19 by omega] at hd
      rw [← hd, List.take_append_drop]
    have hlenA : (buf.take n).length + ((buf.drop n).take midLen ++ buf.drop 19).length ≤ 2 ^ 64 := by
      rw [htl, List.length_append, hmid_eq, List.length_drop, hbuf]
      have hsum : n + (midLen + (768 - 19)) = 768 := by dsimp only [n, midLen]; omega
      rw [hsum]; decide
    have hlenB : ((buf.drop n).take midLen).length + (buf.drop 19).length ≤ 2 ^ 64 := by
      rw [hmid_eq, List.length_drop, hbuf]
      have hle : midLen + (768 - 19) ≤ 768 := by dsimp only [n, midLen]; omega
      exact Nat.le_trans hle (by decide)
    conv => lhs; rw [h1]
    rw [ptsTo_append hlenA, htl, ptsTo_append hlenB, hmid_eq,
        pds_bv64_add_ofNat_add (ab 0 + 8#64) n midLen, show n + midLen = 19 by omega]
  have haddr_va : (ab 0 + 8#64 + BitVec.ofNat 64 n).toNat + midLen ≤ 2 ^ 64 := by
    have haddr_n : (ab 0 + 8#64 + BitVec.ofNat 64 n).toNat = (ab 0).toNat + 8 + n := by
      rw [BitVec.toNat_add, BitVec.toNat_add]; simp; omega
    omega
  have hmid_nat : (BitVec.ofNat 64 midLen).toNat = midLen := by simp [midLen]; omega
  refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 74 _ _ _ _ rfl _ ?_
  refine wpOps_skipPure_direct rfl ?_; v4_eval
  rw [pds_bv64_add_loc_len8, pds_bv64_sub_19 n hle18]
  unfold PdsLocalState
  rw [hbuf_split]
  refine Entails.trans (by sep_perm : _ ⊢
    ptsTo (ab 0 + 8#64 + BitVec.ofNat 64 n) .full ((buf.drop n).take midLen) ∗
    (ptsToU64 (ab 0) .full (BitVec.ofNat 64 n) ∗
     ptsTo (ab 0 + 8#64) .full (buf.take n) ∗
     ptsTo (ab 0 + 8#64 + BitVec.ofNat 64 19) .full (buf.drop 19) ∗
     ptsToU32 (ab 0 + 776#64) .full ds.dp ∗
     ptsToU8 (ab 0 + 780#64) .full (if ds.truncated then 1#8 else 0#8) ∗
     ptsToUninit (ab 0 + 781#64) 3 ∗
     ptsToUninit sretPtr 784 ∗ ptsTo slicePtr dq bs)) ?_
  refine wpOps_call_memset_full_erased envCtx cfg ab onExit 0 _ _ _ _ _
    (ab 0 + 8#64 + BitVec.ofNat 64 n) 0#64 (BitVec.ofNat 64 midLen) ((buf.drop n).take midLen)
    (hMemset _) (by v4_eval) (by rw [hmid_eq, hmid_nat]) (by rw [hmid_nat]; exact haddr_va) ?_
  apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
  let buf' := buf.take n ++ (List.replicate midLen 0#8 ++ buf.drop 19)
  rw [hmid_nat, show BitVec.truncate 8 0#64 = 0#8 from rfl]
  have hbuf'_len : buf'.length = 768 := by
    rw [List.length_append, htl, List.length_append, List.length_replicate, List.length_drop, hbuf]
    omega
  have hbuf'_take : buf'.take n = ds.digits.map (BitVec.ofNat 8) := by
    have ht1 : buf'.take n = buf.take n := by
      dsimp only [buf']
      conv => lhs; arg 1; rw [← htl]
      exact List.take_left
    rw [ht1]; exact htake
  have hmerge : ptsTo (ab 0 + 8#64) .full (buf.take n) ∗
      ptsTo (ab 0 + 8#64 + BitVec.ofNat 64 n) .full (List.replicate midLen 0#8) ∗
      ptsTo (ab 0 + 8#64 + BitVec.ofNat 64 19) .full (buf.drop 19) ⊢
      ptsTo (ab 0 + 8#64) .full buf' := by
    have hlenA : (buf.take n).length + (List.replicate midLen 0#8 ++ buf.drop 19).length ≤ 2 ^ 64 := by
      rw [htl, List.length_append, List.length_replicate, List.length_drop, hbuf]
      have hsum : n + (midLen + (768 - 19)) = 768 := by dsimp only [n, midLen]; omega
      rw [hsum]; decide
    have hlenB : (List.replicate midLen 0#8).length + (buf.drop 19).length ≤ 2 ^ 64 := by
      rw [List.length_replicate, List.length_drop, hbuf]
      have hle : midLen + (768 - 19) ≤ 768 := by dsimp only [n, midLen]; omega
      exact Nat.le_trans hle (by decide)
    dsimp only [buf']
    rw [ptsTo_append hlenA, htl, ptsTo_append hlenB,
        List.length_replicate, pds_bv64_add_ofNat_add (ab 0 + 8#64) n midLen,
        show n + midLen = 19 by omega]
    sep_perm
  refine Entails.trans ?_
    (pds_blk75_wp envCtx cfg ab post tailPost onExit hMemcpy sretPtr slicePtr dq bs
      ds buf' (by omega) hbuf'_len hbuf'_take hsret_va hloc_va hPost)
  unfold PdsLocalState
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsTo (ab 0 + 8#64) .full (buf.take n) ∗
     ptsTo (ab 0 + 8#64 + BitVec.ofNat 64 n) .full (List.replicate midLen 0#8) ∗
     ptsTo (ab 0 + 8#64 + BitVec.ofNat 64 19) .full (buf.drop 19)) ∗ _) ?_
  refine Entails.trans (sepConj_mono hmerge (Entails.refl _)) (by sep_perm)

/-- Block 73: dispatch `18 < len` -> Block 75 directly, else Block 74 (`memset` zero-pad). -/
theorem pds_blk73_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (hMemset : ∀ oldBs : List (BitVec 8), envCtx.calls 0 16 (memsetV4Spec oldBs))
    (hMemcpy : ∀ prefixBs : List (BitVec 8), envCtx.calls 1 16 (memcpyUninitTrailingPadV4Spec prefixBs 3))
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (ds : PureDecSeq) (buf : List (BitVec 8))
    (hlen : ds.digits.length ≤ 768) (hbuf : buf.length = 768)
    (htake : buf.take ds.digits.length = ds.digits.map (BitVec.ofNat 8))
    (hsret_va : sretPtr.toNat + 784 ≤ 2 ^ 64)
    (hloc_va : (ab 0).toNat + 784 ≤ 2 ^ 64)
    (hPost : (|==> (allocaRes parseDecimalSeq_l2.allocas ab ∗
              DecimalSeqAt sretPtr .full ds ∗ ptsTo slicePtr dq bs)) ⊢ post []) :
    (PdsLocalState (ab 0) (BitVec.ofNat 64 ds.digits.length) buf ds.dp
      (if ds.truncated then 1#8 else 0#8) ∗
     ptsToUninit sretPtr 784 ∗ ptsTo slicePtr dq bs) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg parseDecimalSeq_l2 ab post tailPost onExit
        73 [.int .w64 (BitVec.ofNat 64 ds.digits.length), .int .w64 sretPtr, .int .w64 (ab 0)] := by
  refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 73 _ _ _ _ rfl _ ?_
  refine wpOps_skipPure_direct rfl ?_
  apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
  rw [pds_bv64_gt18_iff ds.digits.length hlen]
  by_cases h18 : 18 < ds.digits.length
  · simp only [h18, decide_true, ↓reduceIte]
    exact pds_blk75_wp envCtx cfg ab post tailPost onExit hMemcpy sretPtr slicePtr dq bs
      ds buf hlen hbuf htake hsret_va hloc_va hPost
  · simp only [h18, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact pds_blk74_wp envCtx cfg ab post tailPost onExit hMemset hMemcpy sretPtr slicePtr dq bs
      ds buf (by omega) hbuf htake hsret_va hloc_va hPost

/-- Block 72: add `trunc32(expVal)` to `*(ab 0 + 776)` and jump to Block 73. -/
theorem pds_blk72_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (hMemset : ∀ oldBs : List (BitVec 8), envCtx.calls 0 16 (memsetV4Spec oldBs))
    (hMemcpy : ∀ prefixBs : List (BitVec 8), envCtx.calls 1 16 (memcpyUninitTrailingPadV4Spec prefixBs 3))
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (digs : List Nat) (dp0 : BitVec 32) (trunc : Bool) (expVal : BitVec 64)
    (buf : List (BitVec 8))
    (hlen : digs.length ≤ 768) (hbuf : buf.length = 768)
    (htake : buf.take digs.length = digs.map (BitVec.ofNat 8))
    (hsret_va : sretPtr.toNat + 784 ≤ 2 ^ 64)
    (hloc_va : (ab 0).toNat + 784 ≤ 2 ^ 64)
    (hPost : (|==> (allocaRes parseDecimalSeq_l2.allocas ab ∗
              DecimalSeqAt sretPtr .full
                { digits := digs, dp := dp0 + BitVec.truncate 32 expVal, truncated := trunc } ∗
              ptsTo slicePtr dq bs)) ⊢ post []) :
    (PdsLocalState (ab 0) (BitVec.ofNat 64 digs.length) buf dp0
      (if trunc then 1#8 else 0#8) ∗
     ptsToUninit sretPtr 784 ∗ ptsTo slicePtr dq bs) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg parseDecimalSeq_l2 ab post tailPost onExit
        72 [.int .w64 expVal, .int .w64 (BitVec.ofNat 64 digs.length),
            .int .w64 sretPtr, .int .w64 (ab 0)] := by
  refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 72 _ _ _ _ rfl _ ?_
  refine wpOps_skipPure_direct rfl ?_; v4_eval
  unfold PdsLocalState
  refine Entails.trans (by sep_perm)
    (wpOps_load_u32_erased _ _ _ _ _ _ _ _ _ (ab 0 + 776#64) .full dp0
      (by v4_eval; rfl) ?_)
  refine wpOps_skipPure_direct rfl ?_; v4_eval
  refine wpOps_store_u32_erased _ _ _ _ _ _ _ _ _ _ (ab 0 + 776#64) dp0
    (dp0 + BitVec.truncate 32 expVal) (by v4_eval; rfl) (by v4_eval) ?_
  apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
  refine Entails.trans (by unfold PdsLocalState; sep_perm : _ ⊢
    PdsLocalState (ab 0) (BitVec.ofNat 64 digs.length) buf (dp0 + BitVec.truncate 32 expVal)
      (if trunc then 1#8 else 0#8) ∗
    ptsToUninit sretPtr 784 ∗ ptsTo slicePtr dq bs) ?_
  exact pds_blk73_wp envCtx cfg ab post tailPost onExit hMemset hMemcpy sretPtr slicePtr dq bs
    { digits := digs, dp := dp0 + BitVec.truncate 32 expVal, truncated := trunc }
    buf hlen hbuf htake hsret_va hloc_va hPost

/-- Block 71: apply `'-'` sign to `expAbs` and jump to Block 72. -/
theorem pds_blk71_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (hMemset : ∀ oldBs : List (BitVec 8), envCtx.calls 0 16 (memsetV4Spec oldBs))
    (hMemcpy : ∀ prefixBs : List (BitVec 8), envCtx.calls 1 16 (memcpyUninitTrailingPadV4Spec prefixBs 3))
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (digs : List Nat) (dp0 : BitVec 32) (trunc : Bool) (expAbs : Nat) (signB : BitVec 8)
    (buf : List (BitVec 8))
    (hlen : digs.length ≤ 768) (hbuf : buf.length = 768)
    (htake : buf.take digs.length = digs.map (BitVec.ofNat 8))
    (hsret_va : sretPtr.toNat + 784 ≤ 2 ^ 64)
    (hloc_va : (ab 0).toNat + 784 ≤ 2 ^ 64)
    (hPost : (|==> (allocaRes parseDecimalSeq_l2.allocas ab ∗
              DecimalSeqAt sretPtr .full
                { digits := digs
                  dp := dp0 + (if signB == 0x2d#8 then -(BitVec.ofNat 32 expAbs)
                               else BitVec.ofNat 32 expAbs)
                  truncated := trunc } ∗
              ptsTo slicePtr dq bs)) ⊢ post []) :
    (PdsLocalState (ab 0) (BitVec.ofNat 64 digs.length) buf dp0
      (if trunc then 1#8 else 0#8) ∗
     ptsToUninit sretPtr 784 ∗ ptsTo slicePtr dq bs) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg parseDecimalSeq_l2 ab post tailPost onExit
        71 [.int .w64 (BitVec.ofNat 64 expAbs), .int .w64 (BitVec.ofNat 64 digs.length),
            .int .w64 (BitVec.zeroExtend 64 signB), .int .w64 sretPtr, .int .w64 (ab 0)] := by
  refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 71 _ _ _ _ rfl _ ?_
  refine wpOps_skipPure_direct rfl ?_
  apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
  rw [pds_trunc32_zext64_bv8, pds_trunc32_ofNat64, pds_val_select_int32]
  have hcond : (BitVec.zeroExtend 32 signB != 45#32) = !(signB == 0x2d#8) := by
    simp only [bne]
    have := pds_bv8_zext32_eq_iff signB 0x2d#8
    change (BitVec.zeroExtend 32 signB == 45#32) = (signB == 0x2d#8) at this
    rw [this]
  simp only [hcond]
  have htrunc_sel : BitVec.truncate 32
      (BitVec.zeroExtend 64 (if (!(signB == 0x2d#8)) = true then BitVec.ofNat 32 expAbs
                             else -BitVec.ofNat 32 expAbs)) =
      (if signB == 0x2d#8 then -BitVec.ofNat 32 expAbs else BitVec.ofNat 32 expAbs) := by
    have htz : ∀ x : BitVec 32, BitVec.truncate 32 (BitVec.zeroExtend 64 x) = x := by
      intro x; bv_omega
    rw [htz]
    cases hsb : (signB == 0x2d#8) <;> simp
  exact pds_blk72_wp envCtx cfg ab post tailPost onExit hMemset hMemcpy sretPtr slicePtr dq bs
    digs dp0 trunc _ buf hlen hbuf htake hsret_va hloc_va (by simpa [htrunc_sel] using hPost)

/-- Blocks 66–68: saturated exponent digit loop (`parseSatExpDigits`), jumping to Block 71. -/
theorem pds_blk66_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (hMemset : ∀ oldBs : List (BitVec 8), envCtx.calls 0 16 (memsetV4Spec oldBs))
    (hMemcpy : ∀ prefixBs : List (BitVec 8), envCtx.calls 1 16 (memcpyUninitTrailingPadV4Spec prefixBs 3))
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (digs : List Nat) (dp0 : BitVec 32) (trunc : Bool) (signB : BitVec 8)
    (buf : List (BitVec 8))
    (hlen : digs.length ≤ 768) (hbuf : buf.length = 768)
    (htake : buf.take digs.length = digs.map (BitVec.ofNat 8))
    (hbs_lt : bs.length < 2 ^ 62)
    (hsret_va : sretPtr.toNat + 784 ≤ 2 ^ 64)
    (hloc_va : (ab 0).toNat + 784 ≤ 2 ^ 64) :
    ∀ (rem : List (BitVec 8)) (off acc : Nat),
      rem ≠ [] →
      off + rem.length = bs.length →
      bs.drop off = rem →
      acc < 655360 →
      ((|==> (allocaRes parseDecimalSeq_l2.allocas ab ∗
        DecimalSeqAt sretPtr .full
          { digits := digs
            dp := dp0 + (if signB == 0x2d#8 then -(BitVec.ofNat 32 (parseSatExpDigits rem acc).1)
                         else BitVec.ofNat 32 (parseSatExpDigits rem acc).1)
            truncated := trunc } ∗
        ptsTo slicePtr dq bs)) ⊢ post []) →
      (PdsLocalState (ab 0) (BitVec.ofNat 64 digs.length) buf dp0
        (if trunc then 1#8 else 0#8) ∗
       ptsToUninit sretPtr 784 ∗ ptsTo slicePtr dq bs) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg parseDecimalSeq_l2 ab post tailPost onExit
          66 [.int .w64 (BitVec.ofNat 64 acc), .int .w64 (BitVec.ofNat 64 digs.length),
              .int .w64 (BitVec.zeroExtend 64 signB), .int .w64 (BitVec.ofNat 64 acc),
              .int .w64 (slicePtr + BitVec.ofNat 64 off), .int .w64 (BitVec.ofNat 64 rem.length),
              .int .w64 10#64, .int .w64 sretPtr, .int .w64 (ab 0)] := by
  intro rem
  induction rem with
  | nil => intro _ _ hne; exact absurd rfl hne
  | cons b rest ih =>
    intro off acc _ hoff hdrop hacc hPost
    have hoff_lt : off < bs.length := by simp at hoff; omega
    have hget : bs.getD off 0#8 = b := by
      have h1 := congrArg (fun l => l.getD 0 0#8) hdrop
      simpa [List.getD_eq_getElem?_getD, List.getElem?_drop] using h1
    refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 66 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_; v4_eval
    refine Entails.trans (by sep_perm)
      (wpOps_load_byte_at_erased _ _ _ _ _ _ _ _ _ slicePtr dq bs off (by v4_eval) hoff_lt ?_)
    rw [hget]
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
    rw [pds_bv8_sub48_gt9_iff]
    cases hd : isAsciiDigitB b
    · simp only [Bool.not_false, ↓reduceIte]
      have hsat : (parseSatExpDigits (b :: rest) acc).1 = acc := by simp [parseSatExpDigits, hd]
      rw [hsat] at hPost
      refine Entails.trans (by sep_perm)
        (pds_blk71_wp envCtx cfg ab post tailPost onExit hMemset hMemcpy sretPtr slicePtr dq bs
          digs dp0 trunc acc signB buf hlen hbuf htake hsret_va hloc_va hPost)
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      -- Block 67: update acc' and check rem.length ≠ 1
      refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 67 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
      have hlen_lt : (b :: rest).length < 2 ^ 64 := by omega
      rw [pds_bv8_sub48_val64 hd, pds_trunc32_ofNat64, pds_bv64_add_ofNat_succ,
          pds_bv64_sub1_of_pos (by simp) hlen_lt]
      have hd_lt : b.toNat - 0x30 < 10 := by
        simp only [isAsciiDigitB, Bool.and_eq_true, decide_eq_true_eq] at hd; omega
      have htrunc8 : BitVec.zeroExtend 32 (BitVec.truncate 8 (BitVec.ofNat 64 (b.toNat - 0x30))) =
          BitVec.ofNat 32 (b.toNat - 0x30) := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.truncate_eq_setWidth,
              Nat.mod_eq_of_lt (by omega : b.toNat - 48 < 256),
              Nat.mod_eq_of_lt (by omega : b.toNat - 48 < 2 ^ 32),
              ]
      have hacc'_val :
          BitVec.zeroExtend 64
            (if BitVec.slt (BitVec.ofNat 32 acc) 65536#32 = true then
              BitVec.ofNat 32 acc * 10#32 +
                BitVec.zeroExtend 32 (BitVec.truncate 8 (BitVec.ofNat 64 (b.toNat - 0x30)))
             else BitVec.ofNat 32 acc) =
          BitVec.ofNat 64 (if acc < 0x10000 then acc * 10 + (b.toNat - 0x30) else acc) := by
        rw [htrunc8, pds_slt32_65536_iff (by omega)]
        by_cases hlt : acc < 65536
        · simp only [hlt, decide_true, ↓reduceIte]
          have hm : BitVec.ofNat 32 acc * 10#32 + BitVec.ofNat 32 (b.toNat - 0x30) =
              BitVec.ofNat 32 (acc * 10 + (b.toNat - 0x30)) := by
            rw [show (10#32 : BitVec 32) = BitVec.ofNat 32 10 from rfl,
                ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
          rw [hm, pds_zext64_ofNat32 _ (by omega)]
        · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact pds_zext64_ofNat32 _ (by omega)
      rw [pds_val_select_int32, show BitVec.truncate 32 (10#64 : BitVec 64) = 10#32 from rfl, hacc'_val]
      simp only [bne]
      let acc' := if acc < 0x10000 then acc * 10 + (b.toNat - 0x30) else acc
      have hacc'_lt : acc' < 655360 := by dsimp only [acc']; split <;> omega
      have hsat_step : (parseSatExpDigits (b :: rest) acc).1 = (parseSatExpDigits rest acc').1 := by
        simp [parseSatExpDigits, hd, acc']
      rw [hsat_step] at hPost
      have hne1 : (!(BitVec.ofNat 64 (b :: rest).length == 1#64)) = decide (rest ≠ []) := by
        rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
            pds_bv64_eq_iff hlen_lt (by decide)]
        cases rest <;> simp
      simp only [hne1]
      cases hrest : rest with
      | nil =>
        simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
        -- Block 68 -> Block 71
        refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 68 _ _ _ _ rfl _ ?_
        apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
        rw [hrest] at hPost
        simp only [parseSatExpDigits] at hPost
        refine Entails.trans (by sep_perm)
          (pds_blk71_wp envCtx cfg ab post tailPost onExit hMemset hMemcpy sretPtr slicePtr dq bs
            digs dp0 trunc acc' signB buf hlen hbuf htake hsret_va hloc_va hPost)
      | cons b2 rest2 =>
        simp only [ne_eq, reduceCtorEq, not_false_eq_true, decide_true, ↓reduceIte]
        have hdrop2 : bs.drop (off + 1) = b2 :: rest2 := by
          rw [← List.drop_drop, hdrop, hrest]; rfl
        have hlen_sub : (b :: b2 :: rest2).length - 1 = (b2 :: rest2).length := by simp
        rw [← hrest] at hdrop2 ⊢
        rw [show (b :: rest).length - 1 = rest.length by simp]
        refine Entails.trans (by sep_perm)
          (ih (off + 1) acc' (by rw [hrest]; simp) (by simp at hoff; omega)
            hdrop2 hacc'_lt hPost)

/-- Blocks 59–65, 69, 70: parse optional `[eE][+-]?[0-9]*` from non-empty `rem`, then Block 73. -/
theorem pds_blk59_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (hMemset : ∀ oldBs : List (BitVec 8), envCtx.calls 0 16 (memsetV4Spec oldBs))
    (hMemcpy : ∀ prefixBs : List (BitVec 8), envCtx.calls 1 16 (memcpyUninitTrailingPadV4Spec prefixBs 3))
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (digs : List Nat) (dp0 : BitVec 32) (trunc : Bool)
    (rem : List (BitVec 8)) (off : Nat)
    (buf : List (BitVec 8))
    (hrem_ne : rem ≠ []) (hoff : off + rem.length = bs.length) (hdrop : bs.drop off = rem)
    (hlen : digs.length ≤ 768) (hbuf : buf.length = 768)
    (htake : buf.take digs.length = digs.map (BitVec.ofNat 8))
    (hbs_lt : bs.length < 2 ^ 62)
    (hsret_va : sretPtr.toNat + 784 ≤ 2 ^ 64)
    (hloc_va : (ab 0).toNat + 784 ≤ 2 ^ 64)
    (hPost : (|==> (allocaRes parseDecimalSeq_l2.allocas ab ∗
              DecimalSeqAt sretPtr .full
                { digits := digs, dp := dp0 + parseDecSeqExp rem, truncated := trunc } ∗
              ptsTo slicePtr dq bs)) ⊢ post []) :
    (PdsLocalState (ab 0) (BitVec.ofNat 64 digs.length) buf dp0
      (if trunc then 1#8 else 0#8) ∗
     ptsToUninit sretPtr 784 ∗ ptsTo slicePtr dq bs) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg parseDecimalSeq_l2 ab post tailPost onExit
        59 [.int .w64 (BitVec.ofNat 64 rem.length), .int .w64 (BitVec.ofNat 64 digs.length),
            .int .w64 (slicePtr + BitVec.ofNat 64 off), .int .w64 sretPtr, .int .w64 (ab 0)] := by
  rcases hrem : rem with _ | ⟨b0, r1⟩
  · exact absurd hrem hrem_ne
  rw [hrem] at hPost
  have hoff_lt : off < bs.length := by rw [hrem] at hoff; simp at hoff; omega
  have hget0 : bs.getD off 0#8 = b0 := by
    have h1 := congrArg (fun (l : List (BitVec 8)) => l.getD 0 0#8) (hdrop.trans hrem)
    simpa [List.getD_eq_getElem?_getD, List.getElem?_drop] using h1
  refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 59 _ _ _ _ rfl _ ?_
  refine wpOps_skipPure_direct rfl ?_; v4_eval
  refine Entails.trans (by sep_perm)
    (wpOps_load_byte_at_erased _ _ _ _ _ _ _ _ _ slicePtr dq bs off (by v4_eval; exact BitVec.zero_or) hoff_lt ?_)
  rw [hget0]
  refine wpOps_skipPure_direct rfl ?_
  apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
  simp only [bne, pds_bv8_or20_eq65_iff]
  cases he : ((b0 ||| 0x20#8) == 0x65#8)
  · simp only [Bool.not_false, ↓reduceIte]
    have hexp0 : parseDecSeqExp (b0 :: r1) = 0#32 := by simp [parseDecSeqExp, he]
    rw [hexp0, BitVec.add_zero] at hPost
    refine Entails.trans (by sep_perm)
      (pds_blk73_wp envCtx cfg ab post tailPost onExit hMemset hMemcpy sretPtr slicePtr dq bs
        { digits := digs, dp := dp0, truncated := trunc }
        buf hlen hbuf htake hsret_va hloc_va hPost)
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    -- Block 60: check rem.length == 1
    refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 60 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
    rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
        pds_bv64_eq_iff (by rw [hrem] at hoff; omega) (by decide)]
    cases hr1 : r1 with
    | nil =>
      simp only [List.length_cons, List.length_nil, Nat.zero_add, decide_true, ↓reduceIte]
      -- Block 69 -> Block 72 (expVal = 0)
      refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 69 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
      have hexp0 : parseDecSeqExp [b0] = 0#32 := by simp [parseDecSeqExp, he]
      rw [hr1, hexp0] at hPost
      refine Entails.trans (by sep_perm)
        (pds_blk72_wp envCtx cfg ab post tailPost onExit hMemset hMemcpy sretPtr slicePtr dq bs
          digs dp0 trunc 0#64 buf hlen hbuf htake hsret_va hloc_va
          (by simpa [show BitVec.truncate 32 0#64 = 0#32 from rfl] using hPost))
    | cons s r2 =>
      simp only [List.length_cons, Nat.add_eq_right, Nat.add_eq_zero_iff, Nat.one_ne_zero,
        and_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [hr1] at hPost
      -- Block 61: load sign byte s at off + 1
      have hoff1_lt : off + 1 < bs.length := by rw [hrem, hr1] at hoff; simp at hoff; omega
      have hget1 : bs.getD (off + 1) 0#8 = s := by
        have hdrop1 : bs.drop (off + 1) = s :: r2 := by
          rw [← List.drop_drop, hdrop, hrem, hr1]; rfl
        have h1 := congrArg (fun l => l.getD 0 0#8) hdrop1
        simpa [List.getD_eq_getElem?_getD, List.getElem?_drop] using h1
      have hlen_sr2 : r2.length + 1 + 1 = (b0 :: s :: r2).length := by simp
      have hlen_sr2_lt : (b0 :: s :: r2).length < 2 ^ 64 := by rw [hrem, hr1] at hoff; omega
      simp only [BitVec.zero_or]
      rw [pds_bv64_add_ofNat_succ, hlen_sr2,
          pds_bv64_sub_of_le (by simp : 1 ≤ (b0 :: s :: r2).length) hlen_sr2_lt,
          show (b0 :: s :: r2).length - 1 = (s :: r2).length by simp]
      refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 61 _ _ _ _ rfl _ ?_
      refine wpOps_load_byte_at_erased _ _ _ _ _ _ _ _ _ slicePtr dq bs (off + 1) (by v4_eval) hoff1_lt ?_
      rw [hget1]
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
      have hdash : (BitVec.zeroExtend 32 s == 45#32) = (s == 0x2d#8) :=
        pds_bv8_zext32_eq_iff s 0x2d#8
      rw [hdash]
      -- Shared continuation for Block 63 (sign consumed: '-' or '+')
      have hBlk63 : (s == 0x2d#8 || s == 0x2b#8) = true →
          (ptsTo slicePtr dq bs ∗
           PdsLocalState (ab 0) (BitVec.ofNat 64 digs.length) buf dp0
             (if trunc then 1#8 else 0#8) ∗
           ptsToUninit sretPtr 784) ⊢
          wpBlockTerm arm64V4Arch .erased envCtx cfg parseDecimalSeq_l2 ab post tailPost onExit
            63 [.int .w64 (BitVec.ofNat 64 (b0 :: s :: r2).length),
                .int .w64 (BitVec.ofNat 64 digs.length),
                .int .w64 (BitVec.zeroExtend 64 s),
                .int .w64 (slicePtr + BitVec.ofNat 64 off),
                .int .w64 sretPtr, .int .w64 (ab 0)] := by
        intro hsign
        refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 63 _ _ _ _ rfl _ ?_
        refine wpOps_skipPure_direct rfl ?_
        apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
        rw [show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl,
            pds_bv64_eq_iff (by rw [hrem, hr1] at hoff; omega) (by decide)]
        cases hr2 : r2 with
        | nil =>
          simp only [List.length_cons, List.length_nil, Nat.zero_add, decide_true, ↓reduceIte]
          -- Block 70 -> Block 71 (expAbs = 0)
          refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 70 _ _ _ _ rfl _ ?_
          refine wpOps_skipPure_direct rfl ?_
          apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
          have hexp_eq : parseDecSeqExp (b0 :: s :: []) =
              (if s == 0x2d#8 then -(BitVec.ofNat 32 0) else BitVec.ofNat 32 0) := by
            simp only [parseDecSeqExp, he, ↓reduceIte]
            cases hs1 : (s == 0x2d#8)
            · simp only [hs1, Bool.false_or] at hsign
              simp [hsign, parseSatExpDigits]
            · simp [parseSatExpDigits]
          rw [hr2, hexp_eq] at hPost
          refine Entails.trans (by sep_perm)
            (pds_blk71_wp envCtx cfg ab post tailPost onExit hMemset hMemcpy sretPtr slicePtr dq bs
              digs dp0 trunc 0 s buf hlen hbuf htake hsret_va hloc_va hPost)
        | cons b2 r3 =>
          have hne2 : (b0 :: s :: b2 :: r3).length ≠ 2 := by simp
          simp only [hne2, decide_false, Bool.false_eq_true, ↓reduceIte]
          rw [pds_bv64_sub_of_le (by simp : 2 ≤ (b0 :: s :: b2 :: r3).length)
                (by rw [hrem, hr1, hr2] at hoff; omega),
              show (b0 :: s :: b2 :: r3).length - 2 = (b2 :: r3).length by simp]
          -- Block 64 -> Block 65 -> Block 66
          refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 64 _ _ _ _ rfl _ ?_
          refine wpOps_skipPure_direct rfl ?_
          apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
          rw [pds_bv64_add_ofNat_add2]
          refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 65 _ _ _ _ rfl _ ?_
          refine wpOps_skipPure_direct rfl ?_
          apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
          have hdrop2 : bs.drop (off + 2) = b2 :: r3 := by
            rw [← List.drop_drop, hdrop, hrem, hr1, hr2]; rfl
          have hexp_eq : parseDecSeqExp (b0 :: s :: b2 :: r3) =
              (if s == 0x2d#8 then -(BitVec.ofNat 32 (parseSatExpDigits (b2 :: r3) 0).1)
               else BitVec.ofNat 32 (parseSatExpDigits (b2 :: r3) 0).1) := by
            simp only [parseDecSeqExp, he, ↓reduceIte]
            cases hs1 : (s == 0x2d#8)
            · simp only [hs1, Bool.false_or] at hsign
              simp [hsign]
            · simp
          rw [hr2, hexp_eq] at hPost
          refine Entails.trans (by sep_perm)
            (pds_blk66_wp envCtx cfg ab post tailPost onExit hMemset hMemcpy sretPtr slicePtr dq bs
              digs dp0 trunc s buf hlen hbuf htake hbs_lt hsret_va hloc_va
              (b2 :: r3) (off + 2) 0 (by simp) (by rw [hrem, hr1, hr2] at hoff; simp at hoff ⊢; omega)
              hdrop2 (by omega) hPost)
      cases hsd : (s == 0x2d#8)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        -- Block 62: check s ≠ '+'
        refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 62 _ _ _ _ rfl _ ?_
        refine wpOps_skipPure_direct rfl ?_
        apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
        simp only [bne, pds_trunc32_zext64_bv8,
            show (BitVec.zeroExtend 32 s == 43#32) = (s == 0x2b#8) from pds_bv8_zext32_eq_iff s 0x2b#8]
        cases hsp : (s == 0x2b#8)
        · simp only [Bool.not_false, ↓reduceIte]
          -- Block 65 -> Block 66 (no sign consumed; scan s :: r2)
          refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 65 _ _ _ _ rfl _ ?_
          refine wpOps_skipPure_direct rfl ?_
          apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
          have hdrop1 : bs.drop (off + 1) = s :: r2 := by
            rw [← List.drop_drop, hdrop, hrem, hr1]; rfl
          have hexp_eq : parseDecSeqExp (b0 :: s :: r2) =
              (if s == 0x2d#8 then -(BitVec.ofNat 32 (parseSatExpDigits (s :: r2) 0).1)
               else BitVec.ofNat 32 (parseSatExpDigits (s :: r2) 0).1) := by
            simp [parseDecSeqExp, he, hsd, hsp]
          rw [hexp_eq] at hPost
          refine Entails.trans (by sep_perm)
            (pds_blk66_wp envCtx cfg ab post tailPost onExit hMemset hMemcpy sretPtr slicePtr dq bs
              digs dp0 trunc s buf hlen hbuf htake hbs_lt hsret_va hloc_va
              (s :: r2) (off + 1) 0 (by simp) (by rw [hrem, hr1] at hoff; simp at hoff ⊢; omega)
              hdrop1 (by omega) hPost)
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact hBlk63 (by simp [hsp])
      · simp only [↓reduceIte]
        exact hBlk63 (by simp [hsd])

/-- Block 31: dispatch `remLen ≠ 0` -> Block 59, else Block 32 -> Block 73. -/
theorem pds_blk31_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (hMemset : ∀ oldBs : List (BitVec 8), envCtx.calls 0 16 (memsetV4Spec oldBs))
    (hMemcpy : ∀ prefixBs : List (BitVec 8), envCtx.calls 1 16 (memcpyUninitTrailingPadV4Spec prefixBs 3))
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (digs : List Nat) (dp0 : BitVec 32) (trunc : Bool)
    (rem : List (BitVec 8)) (off : Nat)
    (buf : List (BitVec 8))
    (hoff : off + rem.length = bs.length) (hdrop : bs.drop off = rem)
    (hlen : digs.length ≤ 768) (hbuf : buf.length = 768)
    (htake : buf.take digs.length = digs.map (BitVec.ofNat 8))
    (hbs_lt : bs.length < 2 ^ 62)
    (hsret_va : sretPtr.toNat + 784 ≤ 2 ^ 64)
    (hloc_va : (ab 0).toNat + 784 ≤ 2 ^ 64)
    (hPost : (|==> (allocaRes parseDecimalSeq_l2.allocas ab ∗
              DecimalSeqAt sretPtr .full
                { digits := digs, dp := dp0 + parseDecSeqExp rem, truncated := trunc } ∗
              ptsTo slicePtr dq bs)) ⊢ post []) :
    (PdsLocalState (ab 0) (BitVec.ofNat 64 digs.length) buf dp0
      (if trunc then 1#8 else 0#8) ∗
     ptsToUninit sretPtr 784 ∗ ptsTo slicePtr dq bs) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg parseDecimalSeq_l2 ab post tailPost onExit
        31 [.int .w64 (BitVec.ofNat 64 rem.length), .int .w64 (BitVec.ofNat 64 digs.length),
            .int .w64 (slicePtr + BitVec.ofNat 64 off), .int .w64 sretPtr, .int .w64 (ab 0)] := by
  refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 31 _ _ _ _ rfl _ ?_
  refine wpOps_skipPure_direct rfl ?_
  apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
  have hrem_eq0 : (BitVec.ofNat 64 rem.length == 0#64) = decide (rem.length = 0) :=
    pds_bv64_eq_iff (by omega) (by decide)
  simp only [bne, hrem_eq0]
  cases hrem : rem with
  | nil =>
    simp only [List.length_nil, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    -- Block 32 -> Block 73
    refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 32 _ _ _ _ rfl _ ?_
    apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
    rw [hrem] at hPost
    simp only [parseDecSeqExp, BitVec.add_zero] at hPost
    exact pds_blk73_wp envCtx cfg ab post tailPost onExit hMemset hMemcpy sretPtr slicePtr dq bs
      { digits := digs, dp := dp0, truncated := trunc }
      buf hlen hbuf htake hsret_va hloc_va hPost
  | cons b r =>
    simp only [List.length_cons, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false,
      decide_false, Bool.not_false, ↓reduceIte]
    rw [hrem] at hPost
    exact pds_blk59_wp envCtx cfg ab post tailPost onExit hMemset hMemcpy sretPtr slicePtr dq bs
      digs dp0 trunc (b :: r) off buf (by simp) (by rw [hrem] at hoff; exact hoff)
      (by rw [hdrop, hrem]) hlen hbuf htake hbs_lt hsret_va hloc_va hPost

/-- Block 58: zero-digit (`digs = []`) join -> Block 73 if `rem = []` else Block 59. -/
theorem pds_blk58_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (hMemset : ∀ oldBs : List (BitVec 8), envCtx.calls 0 16 (memsetV4Spec oldBs))
    (hMemcpy : ∀ prefixBs : List (BitVec 8), envCtx.calls 1 16 (memcpyUninitTrailingPadV4Spec prefixBs 3))
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (dp0 : BitVec 32) (rem : List (BitVec 8)) (off : Nat)
    (buf : List (BitVec 8))
    (hoff : off + rem.length = bs.length) (hdrop : bs.drop off = rem)
    (hbuf : buf.length = 768)
    (hbs_lt : bs.length < 2 ^ 62)
    (hsret_va : sretPtr.toNat + 784 ≤ 2 ^ 64)
    (hloc_va : (ab 0).toNat + 784 ≤ 2 ^ 64)
    (hPost : (|==> (allocaRes parseDecimalSeq_l2.allocas ab ∗
              DecimalSeqAt sretPtr .full
                { digits := [], dp := dp0 + parseDecSeqExp rem, truncated := false } ∗
              ptsTo slicePtr dq bs)) ⊢ post []) :
    (PdsLocalState (ab 0) 0#64 buf dp0 0#8 ∗
     ptsToUninit sretPtr 784 ∗ ptsTo slicePtr dq bs) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg parseDecimalSeq_l2 ab post tailPost onExit
        58 [.int .w64 (BitVec.ofNat 64 rem.length),
            .int .w64 (slicePtr + BitVec.ofNat 64 off), .int .w64 sretPtr, .int .w64 (ab 0)] := by
  refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 58 _ _ _ _ rfl _ ?_
  refine wpOps_skipPure_direct rfl ?_
  apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
  rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
      pds_bv64_eq_iff (by omega) (by decide)]
  cases hrem : rem with
  | nil =>
    simp only [List.length_nil, decide_true, ↓reduceIte]
    rw [hrem] at hPost
    simp only [parseDecSeqExp, BitVec.add_zero] at hPost
    exact pds_blk73_wp envCtx cfg ab post tailPost onExit hMemset hMemcpy sretPtr slicePtr dq bs
      { digits := [], dp := dp0, truncated := false }
      buf (by simp) hbuf (by simp) hsret_va hloc_va hPost
  | cons b r =>
    simp only [List.length_cons, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false,
      decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [hrem] at hPost
    exact pds_blk59_wp envCtx cfg ab post tailPost onExit hMemset hMemcpy sretPtr slicePtr dq bs
      [] dp0 false (b :: r) off buf (by simp) (by rw [hrem] at hoff; exact hoff)
      (by rw [hdrop, hrem]) (by simp) hbuf (by simp) hbs_lt hsret_va hloc_va hPost

/-- Blocks 27–29: store trimmed length & `dp`, clamp to `768` + `truncated = 1` if `> 768`,
    then dispatch to Block 31 or 59/73. -/
theorem pds_blk27_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (hMemset : ∀ oldBs : List (BitVec 8), envCtx.calls 0 16 (memsetV4Spec oldBs))
    (hMemcpy : ∀ prefixBs : List (BitVec 8), envCtx.calls 1 16 (memcpyUninitTrailingPadV4Spec prefixBs 3))
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (allDigs : List Nat) (backZ : Nat) (dpBase : BitVec 32)
    (rem : List (BitVec 8)) (off : Nat)
    (buf : List (BitVec 8))
    (hbackZ : backZ = allDigs.length - (trimTrailingZeros allDigs).length)
    (hdigs_lt : allDigs.length < 2 ^ 62)
    (hoff : off + rem.length = bs.length) (hdrop : bs.drop off = rem)
    (hbuf : PdsBufMatches buf allDigs)
    (hbs_lt : bs.length < 2 ^ 62)
    (hsret_va : sretPtr.toNat + 784 ≤ 2 ^ 64)
    (hloc_va : (ab 0).toNat + 784 ≤ 2 ^ 64)
    (hPost : (|==> (allocaRes parseDecimalSeq_l2.allocas ab ∗
              DecimalSeqAt sretPtr .full
                (let trimmed := trimTrailingZeros allDigs
                 let dpM := dpBase + BitVec.ofNat 32 allDigs.length
                 let (d', t') := if trimmed.length > 768 then (trimmed.take 768, true) else (trimmed, false)
                 { digits := d', dp := dpM + parseDecSeqExp rem, truncated := t' }) ∗
              ptsTo slicePtr dq bs)) ⊢ post []) :
    (PdsLocalState (ab 0) (BitVec.ofNat 64 allDigs.length) buf dpBase 0#8 ∗
     ptsToUninit sretPtr 784 ∗ ptsTo slicePtr dq bs) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg parseDecimalSeq_l2 ab post tailPost onExit
        27 [.int .w64 (BitVec.ofNat 64 allDigs.length),
            .int .w64 (BitVec.ofNat 64 rem.length),
            .int .w64 (BitVec.ofNat 64 backZ),
            .int .w64 (slicePtr + BitVec.ofNat 64 off),
            .int .w64 sretPtr, .int .w64 (ab 0)] := by
  let trimmed := trimTrailingZeros allDigs
  have htr_le : trimmed.length ≤ allDigs.length := trimTrailingZeros_length_le allDigs
  have htr_pref : allDigs.take trimmed.length = trimmed := by
    rcases trimTrailingZeros_eq_drop_zeros allDigs with ⟨k, hk⟩
    conv => lhs; rw [hk]
    exact List.take_left
  have hnewLen_eq : allDigs.length - backZ = trimmed.length := by
    dsimp only [trimmed] at htr_le ⊢; omega
  have hdp_eq : dpBase + (BitVec.ofNat 32 backZ + BitVec.ofNat 32 trimmed.length) =
      dpBase + BitVec.ofNat 32 allDigs.length := by
    rw [← BitVec.ofNat_add, show backZ + trimmed.length = allDigs.length by omega]
  refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 27 _ _ _ _ rfl _ ?_
  refine wpOps_skipPure_direct rfl ?_; v4_eval
  unfold PdsLocalState
  refine Entails.trans (by sep_perm)
    (wpOps_load_u32_erased _ _ _ _ _ _ _ _ _ (ab 0 + 776#64) .full dpBase (by v4_eval; rfl) ?_)
  refine wpOps_skipPure_direct rfl ?_; v4_eval
  rw [pds_bv64_sub_of_le (by omega : backZ ≤ allDigs.length) (by omega), hnewLen_eq]
  refine Entails.trans (by sep_perm)
    (wpOps_store_u64_erased _ _ _ _ _ _ _ _ _ _ (ab 0) (BitVec.ofNat 64 allDigs.length)
      (BitVec.ofNat 64 trimmed.length) (by v4_eval; exact pds_bv64_add_ofInt0 _) (by v4_eval) ?_)
  refine wpOps_skipPure_direct rfl ?_; v4_eval
  rw [pds_trunc32_ofNat64, pds_trunc32_ofNat64, hdp_eq]
  refine Entails.trans (by sep_perm)
    (wpOps_store_u32_erased _ _ _ _ _ _ _ _ _ _ (ab 0 + 776#64) dpBase
      (dpBase + BitVec.ofNat 32 allDigs.length) (by v4_eval; rfl) (by v4_eval) ?_)
  refine wpOps_skipPure_direct rfl ?_
  apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
  rw [show (769#64 : BitVec 64) = BitVec.ofNat 64 769 from rfl,
      pds_bv64_ult_iff (by omega) (by decide)]
  by_cases hgt : trimmed.length > 768
  · have hlt769 : ¬(trimmed.length < 769) := by omega
    simp only [hlt769, decide_false, Bool.false_eq_true, ↓reduceIte]
    -- Block 28: store truncated = 1 and len = 768
    refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 28 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_; v4_eval
    refine Entails.trans (by sep_perm)
      (wpOps_store_u8_erased _ _ _ _ _ _ _ _ _ _ (ab 0 + 780#64) 0#8 1#8
        (by v4_eval; rfl) (by v4_eval) ?_)
    refine wpOps_skipPure_direct rfl ?_; v4_eval
    refine Entails.trans (by sep_perm)
      (wpOps_store_u64_erased _ _ _ _ _ _ _ _ _ _ (ab 0) (BitVec.ofNat 64 trimmed.length) 768#64
        (by v4_eval; exact pds_bv64_add_ofInt0 _) (by v4_eval) ?_)
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
    have htake768 : buf.take (trimmed.take 768).length = (trimmed.take 768).map (BitVec.ofNat 8) := by
      have hlen768 : (trimmed.take 768).length = 768 := List.length_take_of_le (by omega)
      have hmin : min allDigs.length 768 = 768 := Nat.min_eq_right (by omega)
      have h1 := hbuf.2
      rw [hmin] at h1
      have htr768 : allDigs.take 768 = trimmed.take 768 := by
        rw [← htr_pref, List.take_take, Nat.min_eq_left (by omega)]
      rw [hlen768, h1, htr768]
    have hlen768 : (trimmed.take 768).length = 768 := List.length_take_of_le (by omega)
    dsimp only at hPost
    have hgt' : (trimTrailingZeros allDigs).length > 768 := hgt
    simp only [hgt', ↓reduceIte] at hPost
    have hrem_eq0 : (BitVec.ofNat 64 rem.length == 0#64) = decide (rem.length = 0) :=
      pds_bv64_eq_iff (by omega) (by decide)
    simp only [bne, hrem_eq0]
    cases hrem : rem with
    | nil =>
      simp only [List.length_nil, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      -- Block 29 -> Block 73
      refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 29 _ _ _ _ rfl _ ?_
      apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
      rw [hrem] at hPost
      simp only [parseDecSeqExp, BitVec.add_zero] at hPost
      have h768_eq : BitVec.ofNat 64 (trimmed.take 768).length = 768#64 := by rw [hlen768]
      refine Entails.trans (by unfold PdsLocalState; rw [h768_eq]; sep_perm : _ ⊢
        PdsLocalState (ab 0) (BitVec.ofNat 64 (trimmed.take 768).length) buf
          (dpBase + BitVec.ofNat 32 allDigs.length) 1#8 ∗
        ptsToUninit sretPtr 784 ∗ ptsTo slicePtr dq bs) ?_
      rw [← h768_eq]
      exact pds_blk73_wp envCtx cfg ab post tailPost onExit hMemset hMemcpy sretPtr slicePtr dq bs
        { digits := trimmed.take 768, dp := dpBase + BitVec.ofNat 32 allDigs.length, truncated := true }
        buf (by rw [hlen768]; omega) hbuf.1 htake768 hsret_va hloc_va hPost
    | cons b r =>
      simp only [List.length_cons, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false,
        decide_false, Bool.not_false, ↓reduceIte]
      rw [hrem] at hPost
      have h768_eq : BitVec.ofNat 64 (trimmed.take 768).length = 768#64 := by rw [hlen768]
      refine Entails.trans (by unfold PdsLocalState; rw [h768_eq]; sep_perm : _ ⊢
        PdsLocalState (ab 0) (BitVec.ofNat 64 (trimmed.take 768).length) buf
          (dpBase + BitVec.ofNat 32 allDigs.length) 1#8 ∗
        ptsToUninit sretPtr 784 ∗ ptsTo slicePtr dq bs) ?_
      rw [← h768_eq]
      exact pds_blk59_wp envCtx cfg ab post tailPost onExit hMemset hMemcpy sretPtr slicePtr dq bs
        (trimmed.take 768) (dpBase + BitVec.ofNat 32 allDigs.length) true (b :: r) off
        buf (by simp) (by rw [hrem] at hoff; exact hoff) (by rw [hdrop, hrem])
        (by rw [hlen768]; omega) hbuf.1 htake768 hbs_lt hsret_va hloc_va hPost
  · have hlt769 : trimmed.length < 769 := by omega
    simp only [hlt769, decide_true, ↓reduceIte]
    have htake_tr : buf.take trimmed.length = trimmed.map (BitVec.ofNat 8) := by
      have h1 := congrArg (List.take trimmed.length) hbuf.2
      rw [List.take_take, Nat.min_eq_left (by omega : trimmed.length ≤ min allDigs.length 768),
          ← List.map_take, List.take_take, Nat.min_eq_left (by omega : trimmed.length ≤ 768),
          htr_pref] at h1
      exact h1
    dsimp only at hPost
    have hgt' : ¬((trimTrailingZeros allDigs).length > 768) := hgt
    simp only [hgt', ↓reduceIte] at hPost
    refine Entails.trans (by unfold PdsLocalState; sep_perm : _ ⊢
      PdsLocalState (ab 0) (BitVec.ofNat 64 trimmed.length) buf
        (dpBase + BitVec.ofNat 32 allDigs.length) 0#8 ∗
      ptsToUninit sretPtr 784 ∗ ptsTo slicePtr dq bs) ?_
    exact pds_blk31_wp envCtx cfg ab post tailPost onExit hMemset hMemcpy sretPtr slicePtr dq bs
      trimmed (dpBase + BitVec.ofNat 32 allDigs.length) false rem off buf
      hoff hdrop (by omega) hbuf.1 htake_tr hbs_lt hsret_va hloc_va hPost

/-- Blocks 34–37: backward scan counting trailing `'0'` bytes while skipping `'.'`,
    then jumping to Block 27. -/
theorem pds_blk35_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (hMemset : ∀ oldBs : List (BitVec 8), envCtx.calls 0 16 (memsetV4Spec oldBs))
    (hMemcpy : ∀ prefixBs : List (BitVec 8), envCtx.calls 1 16 (memcpyUninitTrailingPadV4Spec prefixBs 3))
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (allDigs : List Nat) (dpBase : BitVec 32)
    (rem : List (BitVec 8)) (off : Nat)
    (buf : List (BitVec 8))
    (hdigs_lt : allDigs.length < 2 ^ 62)
    (hoff : off + rem.length = bs.length) (hdrop : bs.drop off = rem)
    (hbuf : PdsBufMatches buf allDigs)
    (hbs_lt : bs.length < 2 ^ 62)
    (hsret_va : sretPtr.toNat + 784 ≤ 2 ^ 64)
    (hloc_va : (ab 0).toNat + 784 ≤ 2 ^ 64) :
    ∀ (m : Nat) (accZ : Nat),
      1 ≤ m → m ≤ off →
      accZ + countBackZeros (bs.take m).reverse =
        allDigs.length - (trimTrailingZeros allDigs).length →
      ((|==> (allocaRes parseDecimalSeq_l2.allocas ab ∗
        DecimalSeqAt sretPtr .full
          (let trimmed := trimTrailingZeros allDigs
           let dpM := dpBase + BitVec.ofNat 32 allDigs.length
           let (d', t') := if trimmed.length > 768 then (trimmed.take 768, true) else (trimmed, false)
           { digits := d', dp := dpM + parseDecSeqExp rem, truncated := t' }) ∗
        ptsTo slicePtr dq bs)) ⊢ post []) →
      (PdsLocalState (ab 0) (BitVec.ofNat 64 allDigs.length) buf dpBase 0#8 ∗
       ptsToUninit sretPtr 784 ∗ ptsTo slicePtr dq bs) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg parseDecimalSeq_l2 ab post tailPost onExit
          35 [.int .w64 (BitVec.ofNat 64 allDigs.length),
              .int .w64 (BitVec.ofNat 64 m),
              .int .w64 (BitVec.ofNat 64 rem.length),
              .int .w64 (slicePtr - 1#64),
              .int .w64 (BitVec.ofNat 64 accZ),
              .int .w64 (slicePtr + BitVec.ofNat 64 off),
              .int .w64 sretPtr, .int .w64 (ab 0)] := by
  intro m
  induction m with
  | zero => intro _ h1; omega
  | succ m' ih =>
    intro accZ _ hm_le haccZ hPost
    have hlt_bs : m' < bs.length := by omega
    have htake_rev : (bs.take (m' + 1)).reverse = bs.getD m' 0#8 :: (bs.take m').reverse := by
      rw [List.take_add_one, List.getElem?_eq_getElem hlt_bs]
      simp [List.getD_eq_getElem?_getD, hlt_bs]
    rw [htake_rev] at haccZ
    let b := bs.getD m' 0#8
    -- Helper for Block 34 (check m' + 1 == 1, else loop to Block 35 with m')
    have hBlk34 : ∀ (accZ' : Nat),
        accZ' + countBackZeros (bs.take m').reverse =
          allDigs.length - (trimTrailingZeros allDigs).length →
        (ptsTo slicePtr dq bs ∗
         PdsLocalState (ab 0) (BitVec.ofNat 64 allDigs.length) buf dpBase 0#8 ∗
         ptsToUninit sretPtr 784) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg parseDecimalSeq_l2 ab post tailPost onExit
          34 [.int .w64 (BitVec.ofNat 64 allDigs.length),
              .int .w64 (BitVec.ofNat 64 (m' + 1)),
              .int .w64 (BitVec.ofNat 64 rem.length),
              .int .w64 (slicePtr - 1#64),
              .int .w64 (BitVec.ofNat 64 accZ'),
              .int .w64 (slicePtr + BitVec.ofNat 64 off),
              .int .w64 sretPtr, .int .w64 (ab 0)] := by
      intro accZ' haccZ'
      refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 34 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
      rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
          pds_bv64_eq_iff (by omega) (by decide)]
      cases hm' : m' with
      | zero =>
        simp only [Nat.zero_add, decide_true, ↓reduceIte]
        rw [hm'] at haccZ'
        simp only [List.take_zero, List.reverse_nil, countBackZeros, Nat.add_zero] at haccZ'
        refine Entails.trans (by sep_perm)
          (pds_blk27_wp envCtx cfg ab post tailPost onExit hMemset hMemcpy sretPtr slicePtr dq bs
            allDigs accZ' dpBase rem off buf haccZ' hdigs_lt hoff hdrop hbuf
            hbs_lt hsret_va hloc_va hPost)
      | succ k =>
        simp only [Nat.add_eq_right, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false,
          decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [pds_bv64_sub_of_le (by omega : 1 ≤ k + 1 + 1) (by omega),
            show k + 1 + 1 - 1 = k + 1 by omega, ← hm']
        refine Entails.trans (by sep_perm)
          (ih accZ' (by omega) (by omega) haccZ' hPost)
    -- Block 35: load b = bs[m'] at (slicePtr - 1) + (m'+1) = slicePtr + m'
    refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 35 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_; v4_eval
    refine Entails.trans (by sep_perm)
      (wpOps_load_byte_at_erased _ _ _ _ _ _ _ _ _ slicePtr dq bs m'
        (by v4_eval; rw [BitVec.add_comm]; exact pds_bv64_sub1_add_pos slicePtr (by omega : 1 ≤ m' + 1) (by omega))
        hlt_bs ?_)
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
    rw [show (BitVec.zeroExtend 32 b == 46#32) = (b == 0x2e#8) from pds_bv8_zext32_eq_iff b 0x2e#8]
    cases hdot : (b == 0x2e#8)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      -- Block 36: check b ≠ '0'
      refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 36 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
      have hz_iff : (BitVec.zeroExtend 32 (bs.getD m' 0#8) == 48#32) = (b == 0x30#8) :=
        pds_bv8_zext32_eq_iff b 0x30#8
      simp only [bne, pds_trunc32_zext64_bv8, hz_iff]
      cases hz : (b == 0x30#8)
      · simp only [Bool.not_false, ↓reduceIte]
        have haccZ' : accZ = allDigs.length - (trimTrailingZeros allDigs).length := by
          change accZ + countBackZeros (b :: (bs.take m').reverse) = _ at haccZ
          simp only [countBackZeros, hdot, hz, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at haccZ
          exact haccZ
        refine Entails.trans (by sep_perm)
          (pds_blk27_wp envCtx cfg ab post tailPost onExit hMemset hMemcpy sretPtr slicePtr dq bs
            allDigs accZ dpBase rem off buf haccZ' hdigs_lt hoff hdrop hbuf
            hbs_lt hsret_va hloc_va hPost)
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        -- Block 37: accZ := accZ + 1 -> Block 34
        refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 37 _ _ _ _ rfl _ ?_
        refine wpOps_skipPure_direct rfl ?_
        apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
        rw [show BitVec.ofNat 64 accZ + 1#64 = BitVec.ofNat 64 (accZ + 1) by
          rw [BitVec.ofNat_add]]
        change accZ + countBackZeros (b :: (bs.take m').reverse) = _ at haccZ
        simp only [countBackZeros, hdot, hz, Bool.false_eq_true, ↓reduceIte] at haccZ
        exact hBlk34 (accZ + 1) (by omega)
    · simp only [↓reduceIte]
      change accZ + countBackZeros (b :: (bs.take m').reverse) = _ at haccZ
      simp only [countBackZeros, hdot, ↓reduceIte] at haccZ
      exact hBlk34 accZ haccZ

/-- Blocks 24–26, 33: verify `rem.length ≤ bs.length` (no panic at Block 76),
    run backward trailing-zero scan over `bs.take off`, then Block 27. -/
theorem pds_blk24_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (hMemset : ∀ oldBs : List (BitVec 8), envCtx.calls 0 16 (memsetV4Spec oldBs))
    (hMemcpy : ∀ prefixBs : List (BitVec 8), envCtx.calls 1 16 (memcpyUninitTrailingPadV4Spec prefixBs 3))
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (allDigs : List Nat) (dpBase : BitVec 32)
    (rem : List (BitVec 8)) (off : Nat)
    (buf : List (BitVec 8))
    (hdigs_lt : allDigs.length < 2 ^ 62)
    (hbackZ_eq : countBackZeros (bs.take off).reverse =
      allDigs.length - (trimTrailingZeros allDigs).length)
    (hoff : off + rem.length = bs.length) (hdrop : bs.drop off = rem)
    (hbuf : PdsBufMatches buf allDigs)
    (hbs_lt : bs.length < 2 ^ 62)
    (hsret_va : sretPtr.toNat + 784 ≤ 2 ^ 64)
    (hloc_va : (ab 0).toNat + 784 ≤ 2 ^ 64)
    (hPost : (|==> (allocaRes parseDecimalSeq_l2.allocas ab ∗
              DecimalSeqAt sretPtr .full
                (let trimmed := trimTrailingZeros allDigs
                 let dpM := dpBase + BitVec.ofNat 32 allDigs.length
                 let (d', t') := if trimmed.length > 768 then (trimmed.take 768, true) else (trimmed, false)
                 { digits := d', dp := dpM + parseDecSeqExp rem, truncated := t' }) ∗
              ptsTo slicePtr dq bs)) ⊢ post []) :
    (PdsLocalState (ab 0) (BitVec.ofNat 64 allDigs.length) buf dpBase 0#8 ∗
     ptsToUninit sretPtr 784 ∗ ptsTo slicePtr dq bs) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg parseDecimalSeq_l2 ab post tailPost onExit
        24 [.int .w64 (BitVec.ofNat 64 allDigs.length),
            .int .w64 (BitVec.ofNat 64 rem.length),
            .int .w64 (slicePtr + BitVec.ofNat 64 off),
            .int .w64 sretPtr,
            .int .w64 (BitVec.ofNat 64 bs.length),
            .int .w64 slicePtr, .int .w64 (ab 0)] := by
  refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 24 _ _ _ _ rfl _ ?_
  refine wpOps_skipPure_direct rfl ?_
  apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
  rw [pds_bv64_ult_iff (by omega) (by omega)]
  have hnot_lt : ¬(bs.length < rem.length) := by omega
  simp only [hnot_lt, decide_false, Bool.false_eq_true, ↓reduceIte]
  rw [pds_bv64_sub_of_le (by omega : rem.length ≤ bs.length) (by omega),
      show bs.length - rem.length = off by omega]
  -- Block 25: check bs.length ≠ rem.length (i.e. off ≠ 0)
  refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 25 _ _ _ _ rfl _ ?_
  refine wpOps_skipPure_direct rfl ?_
  apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
  have hlen_eq : (BitVec.ofNat 64 bs.length == BitVec.ofNat 64 rem.length) = decide (bs.length = rem.length) :=
    pds_bv64_eq_iff (by omega) (by omega)
  simp only [bne, hlen_eq]
  by_cases hoff0 : off = 0
  · have heq : bs.length = rem.length := by omega
    simp only [heq, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    -- Block 26 -> Block 27 with backZ = 0
    refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 26 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
    rw [hoff0] at hbackZ_eq
    simp only [List.take_zero, List.reverse_nil, countBackZeros] at hbackZ_eq
    exact pds_blk27_wp envCtx cfg ab post tailPost onExit hMemset hMemcpy sretPtr slicePtr dq bs
      allDigs 0 dpBase rem off buf hbackZ_eq hdigs_lt hoff hdrop hbuf
      hbs_lt hsret_va hloc_va hPost
  · have hne : ¬(bs.length = rem.length) := by omega
    simp only [hne, decide_false, Bool.not_false, ↓reduceIte]
    -- Block 33 -> Block 35
    refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 33 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
    exact pds_blk35_wp envCtx cfg ab post tailPost onExit hMemset hMemcpy sretPtr slicePtr dq bs
      allDigs dpBase rem off buf hdigs_lt hoff hdrop hbuf hbs_lt hsret_va hloc_va
      off 0 (by omega) (Nat.le_refl _) (by simpa using hbackZ_eq) hPost

/-- Block 23: integer-only path join (`dpBase = 0#32`). -/
theorem pds_blk23_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (hMemset : ∀ oldBs : List (BitVec 8), envCtx.calls 0 16 (memsetV4Spec oldBs))
    (hMemcpy : ∀ prefixBs : List (BitVec 8), envCtx.calls 1 16 (memcpyUninitTrailingPadV4Spec prefixBs 3))
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (allDigs : List Nat) (rem : List (BitVec 8)) (off : Nat)
    (buf : List (BitVec 8))
    (hdigs_lt : allDigs.length < 2 ^ 62)
    (hbackZ_eq : allDigs ≠ [] →
      countBackZeros (bs.take off).reverse =
        allDigs.length - (trimTrailingZeros allDigs).length)
    (hoff : off + rem.length = bs.length) (hdrop : bs.drop off = rem)
    (hbuf : PdsBufMatches buf allDigs)
    (hbs_lt : bs.length < 2 ^ 62)
    (hsret_va : sretPtr.toNat + 784 ≤ 2 ^ 64)
    (hloc_va : (ab 0).toNat + 784 ≤ 2 ^ 64)
    (hPost : (|==> (allocaRes parseDecimalSeq_l2.allocas ab ∗
              DecimalSeqAt sretPtr .full
                (let (d', dpM, t') :=
                   if allDigs.isEmpty then ([], 0#32, false)
                   else
                     let trimmed := trimTrailingZeros allDigs
                     let dpM := 0#32 + BitVec.ofNat 32 allDigs.length
                     if trimmed.length > 768 then (trimmed.take 768, dpM, true)
                     else (trimmed, dpM, false)
                 { digits := d', dp := dpM + parseDecSeqExp rem, truncated := t' }) ∗
              ptsTo slicePtr dq bs)) ⊢ post []) :
    (PdsLocalState (ab 0) (BitVec.ofNat 64 allDigs.length) buf 0#32 0#8 ∗
     ptsToUninit sretPtr 784 ∗ ptsTo slicePtr dq bs) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg parseDecimalSeq_l2 ab post tailPost onExit
        23 [.int .w64 (BitVec.ofNat 64 allDigs.length),
            .int .w64 (BitVec.ofNat 64 rem.length),
            .int .w64 (slicePtr + BitVec.ofNat 64 off),
            .int .w64 sretPtr,
            .int .w64 (BitVec.ofNat 64 bs.length),
            .int .w64 slicePtr, .int .w64 (ab 0)] := by
  refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 23 _ _ _ _ rfl _ ?_
  refine wpOps_skipPure_direct rfl ?_
  apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
  rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
      pds_bv64_eq_iff (by omega) (by decide)]
  cases hd : allDigs with
  | nil =>
    simp only [List.length_nil, decide_true, ↓reduceIte]
    rw [hd] at hPost
    simp only [List.isEmpty_nil, ↓reduceIte] at hPost
    exact pds_blk58_wp envCtx cfg ab post tailPost onExit hMemset hMemcpy sretPtr slicePtr dq bs
      0#32 rem off buf hoff hdrop hbuf.1 hbs_lt hsret_va hloc_va hPost
  | cons d0 ds' =>
    simp only [List.length_cons, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false,
      decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [hd] at hPost
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hPost
    rw [← hd] at hPost
    rw [← List.length_cons (a := d0), ← hd]
    exact pds_blk24_wp envCtx cfg ab post tailPost onExit hMemset hMemcpy sretPtr slicePtr dq bs
      allDigs 0#32 rem off buf hdigs_lt (hbackZ_eq (by rw [hd]; simp))
      hoff hdrop hbuf hbs_lt hsret_va hloc_va (by
        dsimp only at hPost ⊢
        by_cases hgt : (trimTrailingZeros allDigs).length > 768 <;>
          simp only [hgt, ↓reduceIte] at hPost ⊢ <;> exact hPost)

/-- Block 57: fractional-path join — store `dpBase = trunc32(remLen) - trunc32(afterDotLen)`,
    then dispatch to Block 24 if `allDigs ≠ []` else Block 58. -/
theorem pds_blk57_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (hMemset : ∀ oldBs : List (BitVec 8), envCtx.calls 0 16 (memsetV4Spec oldBs))
    (hMemcpy : ∀ prefixBs : List (BitVec 8), envCtx.calls 1 16 (memcpyUninitTrailingPadV4Spec prefixBs 3))
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (allDigs : List Nat) (rem : List (BitVec 8)) (afterDotLen off : Nat)
    (buf : List (BitVec 8))
    (hdigs_lt : allDigs.length < 2 ^ 62)
    (hrem_le_ad : rem.length ≤ afterDotLen)
    (hbackZ_eq : allDigs ≠ [] →
      countBackZeros (bs.take off).reverse =
        allDigs.length - (trimTrailingZeros allDigs).length)
    (hoff : off + rem.length = bs.length) (hdrop : bs.drop off = rem)
    (hbuf : PdsBufMatches buf allDigs)
    (hbs_lt : bs.length < 2 ^ 62)
    (hsret_va : sretPtr.toNat + 784 ≤ 2 ^ 64)
    (hloc_va : (ab 0).toNat + 784 ≤ 2 ^ 64)
    (hPost : (|==> (allocaRes parseDecimalSeq_l2.allocas ab ∗
              DecimalSeqAt sretPtr .full
                (let dpBase := -(BitVec.ofNat 32 (afterDotLen - rem.length))
                 let (d', dpM, t') :=
                   if allDigs.isEmpty then ([], dpBase, false)
                   else
                     let trimmed := trimTrailingZeros allDigs
                     let dpM := dpBase + BitVec.ofNat 32 allDigs.length
                     if trimmed.length > 768 then (trimmed.take 768, dpM, true)
                     else (trimmed, dpM, false)
                 { digits := d', dp := dpM + parseDecSeqExp rem, truncated := t' }) ∗
              ptsTo slicePtr dq bs)) ⊢ post []) :
    (PdsLocalState (ab 0) (BitVec.ofNat 64 allDigs.length) buf 0#32 0#8 ∗
     ptsToUninit sretPtr 784 ∗ ptsTo slicePtr dq bs) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg parseDecimalSeq_l2 ab post tailPost onExit
        57 [.int .w64 (BitVec.ofNat 64 allDigs.length),
            .int .w64 (BitVec.ofNat 64 rem.length),
            .int .w64 (BitVec.ofNat 64 afterDotLen),
            .int .w64 (slicePtr + BitVec.ofNat 64 off),
            .int .w64 sretPtr,
            .int .w64 (BitVec.ofNat 64 bs.length),
            .int .w64 slicePtr, .int .w64 (ab 0)] := by
  have hdpBase : BitVec.ofNat 32 rem.length - BitVec.ofNat 32 afterDotLen =
      -(BitVec.ofNat 32 (afterDotLen - rem.length)) := by
    have h1 : afterDotLen = (afterDotLen - rem.length) + rem.length := by omega
    conv => lhs; arg 2; rw [h1, BitVec.ofNat_add]
    bv_omega
  refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 57 _ _ _ _ rfl _ ?_
  refine wpOps_skipPure_direct rfl ?_; v4_eval
  rw [pds_trunc32_ofNat64, pds_trunc32_ofNat64, hdpBase]
  unfold PdsLocalState
  refine Entails.trans (by sep_perm)
    (wpOps_store_u32_erased _ _ _ _ _ _ _ _ _ _ (ab 0 + 776#64) 0#32
      (-(BitVec.ofNat 32 (afterDotLen - rem.length))) (by v4_eval; rfl) (by v4_eval) ?_)
  refine wpOps_skipPure_direct rfl ?_
  apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
  rw [BitVec.zero_or]
  have hdigs_eq0 : (BitVec.ofNat 64 allDigs.length == 0#64) = decide (allDigs.length = 0) :=
    pds_bv64_eq_iff (by omega) (by decide)
  simp only [bne, hdigs_eq0]
  cases hd : allDigs with
  | nil =>
    simp only [List.length_nil, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [hd] at hPost
    simp only [List.isEmpty_nil, ↓reduceIte] at hPost
    refine Entails.trans (by unfold PdsLocalState; sep_perm : _ ⊢
      PdsLocalState (ab 0) 0#64 buf (-(BitVec.ofNat 32 (afterDotLen - rem.length))) 0#8 ∗
      ptsToUninit sretPtr 784 ∗ ptsTo slicePtr dq bs) ?_
    exact pds_blk58_wp envCtx cfg ab post tailPost onExit hMemset hMemcpy sretPtr slicePtr dq bs
      (-(BitVec.ofNat 32 (afterDotLen - rem.length))) rem off buf hoff hdrop hbuf.1
      hbs_lt hsret_va hloc_va hPost
  | cons d0 ds' =>
    simp only [List.length_cons, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false,
      decide_false, Bool.not_false, ↓reduceIte]
    rw [hd] at hPost
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hPost
    rw [← hd] at hPost
    rw [← List.length_cons (a := d0), ← hd]
    refine Entails.trans (by unfold PdsLocalState; sep_perm : _ ⊢
      PdsLocalState (ab 0) (BitVec.ofNat 64 allDigs.length) buf
        (-(BitVec.ofNat 32 (afterDotLen - rem.length))) 0#8 ∗
      ptsToUninit sretPtr 784 ∗ ptsTo slicePtr dq bs) ?_
    exact pds_blk24_wp envCtx cfg ab post tailPost onExit hMemset hMemcpy sretPtr slicePtr dq bs
      allDigs (-(BitVec.ofNat 32 (afterDotLen - rem.length))) rem off buf
      hdigs_lt (hbackZ_eq (by rw [hd]; simp)) hoff hdrop hbuf hbs_lt hsret_va hloc_va (by
        dsimp only at hPost ⊢
        by_cases hgt : (trimTrailingZeros allDigs).length > 768 <;>
          simp only [hgt, ↓reduceIte] at hPost ⊢ <;> exact hPost)

end VerifiedLibraries.RustStd
