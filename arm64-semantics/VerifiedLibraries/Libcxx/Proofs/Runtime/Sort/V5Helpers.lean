/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Defs
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Atoms

/-!
# Shared ProofLib V5 Helpers for `VerifiedLibraries.Libcxx.Proofs.Runtime.Sort`

Provides:
1. Tier-1 `BufCell.read` and `BufCell.write` lemmas specialized to `u16ListBytes xs` at
   `base + BitVec.ofNat 64 (2 * i)` (`bufCell_read_u16List`, `bufCell_write_u16List`,
   `bufCell_read_u16List_addr`, `bufCell_write_u16List_addr`).
2. Pointer-offset normalization helpers (`bv64_sub_base_two_mul`, `bv64_asr1_two_mul`,
   `bv64_two_mul_add_two`, `bv64_two_mul_sub_two`, `bv64_two_mul_add_off`).
3. `ptsTo_u16List_va_bound` extracting `2 * xs.length ≤ 2 ^ 48` from `ptsTo base dq (u16ListBytes xs)`.

This module is imported **privately** by `Runtime/Sort/{Find,InsertionSort,PartialSort,BitsetPartition,Introsort,Sort}.lean`
so `ProofLib.Arm64.V5` stays out of downstream callers' public `.olean` cones.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Libcxx.Sort

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4
open ProofLib.Core.V5
open ProofLib.Arm64.V5

/-! ## 1. `u16ListBytes` Pure Slice Read / Update Lemmas -/

theorem u16ListBytes_drop_take_two (xs : List (BitVec 16)) {i : Nat} (hi : i < xs.length) :
    ((u16ListBytes xs).drop (2 * i)).take 2 = Arm64.leBytes16 xs[i] := by
  have hdecomp := u16List_decompose xs i hi
  have hlenTake : (u16ListBytes (xs.take i)).length = 2 * i := by
    rw [u16ListBytes_length, List.length_take]; omega
  conv => lhs; rw [hdecomp]
  rw [u16ListBytes_append, u16ListBytes_append, u16ListBytes_cons, u16ListBytes_nil,
    List.append_nil, List.append_assoc]
  rw [← hlenTake, List.drop_left]
  have hlen2 : (Arm64.leBytes16 xs[i]).length = 2 := rfl
  rw [← hlen2, List.take_left]

theorem val_decodeLE_w16_leBytes16 (v : BitVec 16) :
    Val.decodeLE .w16 (Arm64.leBytes16 v) = .int .w16 v := by
  unfold Val.decodeLE Arm64.leBytes16 AsmCore.word16OfBytesLE
  dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h8 : i < 8
  · simp [h8]
  · simp [h8, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]

theorem val_encodeLE_w16 (v : BitVec 16) :
    Val.encodeLE .w16 (.int .w16 v) = Arm64.leBytes16 v := rfl

theorem updateBytes_u16ListBytes (xs : List (BitVec 16)) {i : Nat} (hi : i < xs.length)
    (v : BitVec 16) :
    updateBytes (u16ListBytes xs) (2 * i) (Arm64.leBytes16 v) =
      u16ListBytes (xs.set i v) := by
  unfold updateBytes
  have hdecomp := u16List_decompose xs i hi
  have hset := u16List_set_decompose xs i v hi
  have hlenTake : (u16ListBytes (xs.take i)).length = 2 * i := by
    rw [u16ListBytes_length, List.length_take]; omega
  have hlenPre : (u16ListBytes (xs.take i) ++ Arm64.leBytes16 xs[i]).length = 2 * i + 2 := by
    rw [List.length_append, hlenTake, leBytes16_length]
  rw [hset, u16ListBytes_append, u16ListBytes_append, u16ListBytes_cons, u16ListBytes_nil,
    List.append_nil]
  have hbytes : u16ListBytes xs =
      (u16ListBytes (xs.take i) ++ Arm64.leBytes16 xs[i]) ++ u16ListBytes (xs.drop (i + 1)) := by
    conv => lhs; rw [hdecomp]
    rw [u16ListBytes_append, u16ListBytes_append, u16ListBytes_cons, u16ListBytes_nil,
      List.append_nil]
  have htake : (u16ListBytes xs).take (2 * i) = u16ListBytes (xs.take i) := by
    rw [hbytes, List.append_assoc, ← hlenTake, List.take_left]
  have hdrop : (u16ListBytes xs).drop (2 * i + (Arm64.leBytes16 v).length) =
      u16ListBytes (xs.drop (i + 1)) := by
    rw [leBytes16_length, hbytes, ← hlenPre, List.drop_left]
  rw [htake, hdrop, List.append_assoc]

/-! ## 2. Tier-1 `BufCell` Read & Write Lemmas for `u16ListBytes` -/

theorem bv64_sub_base_two_mul (base : BitVec 64) {i : Nat} (hi : 2 * i < 2 ^ 64) :
    ((base + BitVec.ofNat 64 (2 * i)) - base).toNat = 2 * i := by
  have heq : (base + BitVec.ofNat 64 (2 * i)) - base = BitVec.ofNat 64 (2 * i) := by bv_omega
  rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi]

theorem bufCell_read_u16List (base : BitVec 64) (dq : Dfrac) (xs : List (BitVec 16))
    {i : Nat} (hi : i < xs.length) (hBound : 2 * xs.length ≤ 2 ^ 64) :
    (BufCell.init base dq (u16ListBytes xs)).read (base + BitVec.ofNat 64 (2 * i)) .w16 =
      some (.int .w16 xs[i]) := by
  unfold BufCell.read
  have hlen : (u16ListBytes xs).length = 2 * xs.length := u16ListBytes_length xs
  have hoff : ((base + BitVec.ofNat 64 (2 * i)) - base).toNat = 2 * i :=
    bv64_sub_base_two_mul base (by omega)
  simp only [hoff, MemW.bytes, hlen]
  have hcond : 2 * xs.length ≤ 2 ^ 64 ∧ 2 * i + 2 ≤ 2 * xs.length := ⟨hBound, by omega⟩
  simp only [hcond, and_self, ↓reduceIte]
  rw [u16ListBytes_drop_take_two xs hi, val_decodeLE_w16_leBytes16]

theorem bufCell_read_u16List_addr (base addr : BitVec 64) (dq : Dfrac) (xs : List (BitVec 16))
    {i : Nat} (hAddr : addr = base + BitVec.ofNat 64 (2 * i))
    (hi : i < xs.length) (hBound : 2 * xs.length ≤ 2 ^ 64) :
    (BufCell.init base dq (u16ListBytes xs)).read addr .w16 =
      some (.int .w16 xs[i]) := by
  rw [hAddr]; exact bufCell_read_u16List base dq xs hi hBound

theorem bufCell_write_u16List (base : BitVec 64) (xs : List (BitVec 16))
    {i : Nat} (hi : i < xs.length) (v : BitVec 16) (hBound : 2 * xs.length ≤ 2 ^ 64) :
    (BufCell.init base .full (u16ListBytes xs)).write (base + BitVec.ofNat 64 (2 * i)) .w16 (.int .w16 v) =
      some [.init base .full (u16ListBytes (xs.set i v))] := by
  unfold BufCell.write
  have hlen : (u16ListBytes xs).length = 2 * xs.length := u16ListBytes_length xs
  have hoff : ((base + BitVec.ofNat 64 (2 * i)) - base).toNat = 2 * i :=
    bv64_sub_base_two_mul base (by omega)
  simp only [hoff, MemW.bytes, hlen]
  have hcond : (Dfrac.full = Dfrac.full) ∧ 2 * xs.length ≤ 2 ^ 64 ∧ 2 * i + 2 ≤ 2 * xs.length :=
    ⟨rfl, hBound, by omega⟩
  simp only [hcond, and_self, ↓reduceIte]
  rw [val_encodeLE_w16, updateBytes_u16ListBytes xs hi v]

theorem bufCell_write_u16List_addr (base addr : BitVec 64) (xs : List (BitVec 16))
    {i : Nat} (hAddr : addr = base + BitVec.ofNat 64 (2 * i))
    (hi : i < xs.length) (v : BitVec 16) (hBound : 2 * xs.length ≤ 2 ^ 64) :
    (BufCell.init base .full (u16ListBytes xs)).write addr .w16 (.int .w16 v) =
      some [.init base .full (u16ListBytes (xs.set i v))] := by
  rw [hAddr]; exact bufCell_write_u16List base xs hi v hBound

/-! ## 3. Pointer Arithmetic & Signed Difference Helpers -/

theorem bv64_asr1_two_mul (n : Nat) (hBound : 2 * n < 2 ^ 63) :
    (BitVec.ofNat 64 (2 * n)).sshiftRight 1 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sshiftRight]
  have hlt64 : 2 * n < 2 ^ 64 := by omega
  have hmsb : (BitVec.ofNat 64 (2 * n)).msb = false := by
    rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
    exact decide_eq_false (by omega)
  simp only [hmsb, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hlt64, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega), Nat.shiftRight_eq_div_pow]
  omega

theorem bv64_two_mul_add_two (base : BitVec 64) (i : Nat) :
    base + BitVec.ofNat 64 (2 * i) + 2#64 = base + BitVec.ofNat 64 (2 * (i + 1)) := by
  bv_omega

theorem bv64_two_mul_sub_two (base : BitVec 64) {i : Nat} (hi : 0 < i) :
    base + BitVec.ofNat 64 (2 * i) - 2#64 = base + BitVec.ofNat 64 (2 * (i - 1)) := by
  have h : 2 * i = 2 * (i - 1) + 2 := by omega
  rw [h]
  bv_omega

theorem bv64_two_mul_add_off (base : BitVec 64) (i k : Nat) :
    base + BitVec.ofNat 64 (2 * i) + BitVec.ofNat 64 (2 * k) =
      base + BitVec.ofNat 64 (2 * (i + k)) := by
  bv_omega

/-- Extract `2 * xs.length ≤ 2 ^ 48` (hence `< 2 ^ 63`) from `ptsTo base dq (u16ListBytes xs)`. -/
theorem ptsTo_u16List_va_bound (base : BitVec 64) (dq : Dfrac) (xs : List (BitVec 16)) :
    ptsTo base dq (u16ListBytes xs) ⊢ ⌜2 * xs.length ≤ 2 ^ 48⌝ := by
  cases xs with
  | nil => exact Entails.trans (affine_elim _) (pure_intro (by simp))
  | cons x tl =>
    have hne : u16ListBytes (x :: tl) ≠ [] := by simp [u16ListBytes_cons, Arm64.leBytes16]
    refine Entails.trans (ptsTo_va_bound hne) (pure_elim fun hva => pure_intro ?_)
    rw [u16ListBytes_length] at hva
    have hlim : USER_VA_LIMIT ≤ 2 ^ 48 := by decide
    omega

end VerifiedLibraries.Libcxx.Sort

end
