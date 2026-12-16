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

import ProofLib.BV.SimdEval
import ProofLib.Pure.SimdLanes.Core

/-!
# Pure 8-Lane NEON `uint16_t` Search & `Op.isaRaw` Steppers (`Runtime.Sort.FindPure`)

Pure `firstMatchIdx` lemmas, 8×16-bit NEON lane bitmask arithmetic (`pack8h`, `dup8h`, `cmeq8hMask`,
`umaxv8hClosed`, `addv8hClosed`, `rbit`/`clz`), and ProofLib V5 `Op.isaRaw` stepping helpers for
`std::__1::__find_vectorized<[const] uint16_t, uint16_t>`.

Imported **privately** by `Runtime/Sort/Find.lean` so `ProofLib.Arm64.V5` stays out of downstream
public `.olean` cones.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Libcxx.Sort

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4
open ProofLib.Core.V5 ProofLib.Arm64.V5

/-! ## 1. Pure `firstMatchIdx` Helpers -/

theorem firstMatchIdx_drop_add (xs : List (BitVec 16)) (v : BitVec 16) (k : Nat)
    (hk : k ≤ xs.length) (hNoBefore : ∀ j (hj : j < k), xs[j]'(Nat.lt_of_lt_of_le hj hk) ≠ v) :
    firstMatchIdx xs v = k + firstMatchIdx (xs.drop k) v := by
  induction k generalizing xs with
  | zero => simp
  | succ k ih =>
    cases xs with
    | nil => simp at hk
    | cons x xs' =>
      have hx : x ≠ v := hNoBefore 0 (Nat.zero_lt_succ k)
      have hxb : (x == v) = false := beq_false_of_ne hx
      simp only [firstMatchIdx, hxb, Bool.false_eq_true, ↓reduceIte, List.drop_succ_cons]
      have hk' : k ≤ xs'.length := by simp at hk; omega
      have hnb' : ∀ j (hj : j < k), xs'[j]'(Nat.lt_of_lt_of_le hj hk') ≠ v := by
        intro j hj
        have := hNoBefore (j + 1) (Nat.succ_lt_succ hj)
        simpa using this
      rw [ih xs' hk' hnb']
      omega

theorem firstMatchIdx_eq_of_hit (xs : List (BitVec 16)) (v : BitVec 16) (k : Nat)
    (hk : k < xs.length) (hHit : xs[k]'hk = v)
    (hNoBefore : ∀ j (hj : j < k), xs[j]'(Nat.lt_trans hj hk) ≠ v) :
    firstMatchIdx xs v = k := by
  rw [firstMatchIdx_drop_add xs v k (Nat.le_of_lt hk) hNoBefore, List.drop_eq_getElem_cons hk]
  simp [firstMatchIdx, hHit]

theorem firstMatchIdx_eq_length_of_none (xs : List (BitVec 16)) (v : BitVec 16)
    (hNo : ∀ j (hj : j < xs.length), xs[j]'hj ≠ v) :
    firstMatchIdx xs v = xs.length := by
  rw [firstMatchIdx_drop_add xs v xs.length (Nat.le_refl _) hNo]
  simp [firstMatchIdx]

theorem no_match_of_step1 (xs : List (BitVec 16)) (v : BitVec 16) (k : Nat)
    (hk : k < xs.length) (hNoBefore : ∀ j (hj : j < k), xs[j]'(Nat.lt_trans hj hk) ≠ v)
    (hCur : xs[k]'hk ≠ v) :
    ∀ j (hj : j < k + 1), xs[j]'(by omega) ≠ v := by
  intro j hj
  by_cases hjk : j < k
  · exact hNoBefore j hjk
  · have hjeq : j = k := by omega
    subst hjeq; exact hCur

theorem no_match_of_step8 (xs : List (BitVec 16)) (v : BitVec 16) (pos : Nat)
    (h8 : pos + 8 ≤ xs.length)
    (hNoBefore : ∀ j (hj : j < pos), xs[j]'(by omega) ≠ v)
    (hBlock : ∀ j (hj : j < 8), xs[pos + j]'(by omega) ≠ v) :
    ∀ j (hj : j < pos + 8), xs[j]'(by omega) ≠ v := by
  intro j hj
  by_cases hjp : j < pos
  · exact hNoBefore j hjp
  · have h := hBlock (j - pos) (by omega)
    have hidx : pos + (j - pos) = j := by omega
    simpa [hidx] using h

theorem firstMatchIdx_post_pair (first last : BitVec 64) (xs : List (BitVec 16))
    (val : BitVec 16) (idx : Nat) (hLast : last = first + BitVec.ofNat 64 (2 * xs.length))
    (hLen : 2 * xs.length < 2 ^ 64) (hIdx : idx = firstMatchIdx xs val) :
    first + BitVec.ofNat 64 (2 * idx) = first + BitVec.ofNat 64 (2 * firstMatchIdx xs val) ∧
      ((first + BitVec.ofNat 64 (2 * idx)) == last) = !(xs.contains val) := by
  subst hIdx
  refine ⟨rfl, ?_⟩
  have hle := firstMatchIdx_le_length xs val
  have heq := firstMatchIdx_eq_length_iff xs val
  rw [hLast]
  cases hc : xs.contains val
  · simp [heq.mpr hc]
  · simp only [Bool.not_true, beq_eq_false_iff_ne]
    have hne : firstMatchIdx xs val ≠ xs.length := by
      intro h; have := heq.mp h; rw [hc] at this; exact Bool.noConfusion this
    intro hBv
    have hOff : BitVec.ofNat 64 (2 * firstMatchIdx xs val) = BitVec.ofNat 64 (2 * xs.length) := by
      bv_omega
    have hNat := congrArg BitVec.toNat hOff
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 * firstMatchIdx xs val < 2 ^ 64),
      Nat.mod_eq_of_lt hLen] at hNat
    omega

/-! ## 2. `.rodata.cst16` Constant & 8×16-bit NEON Pure Models -/

/-- Decoded 128-bit value of `stdFindCst16CanonAtom.bytes`: `[1,2,4,8,16,32,64,128]` as LE `u16`s. -/
@[expose] def cst16Vec : BitVec 128 :=
  0x00800040002000100008000400020001#128

theorem val_decodeLE_w128_cst16 :
    Val.decodeLE .w128 stdFindCst16CanonAtom.bytes = .v128 cst16Vec := by
  decide +kernel

/-- Pack 8 `BitVec 16` lanes into a 128-bit NEON vector. -/
@[expose] def pack8h (a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 16) : BitVec 128 :=
  (BitVec.zeroExtend 128 a0) |||
  (BitVec.zeroExtend 128 a1 <<< 16) |||
  (BitVec.zeroExtend 128 a2 <<< 32) |||
  (BitVec.zeroExtend 128 a3 <<< 48) |||
  (BitVec.zeroExtend 128 a4 <<< 64) |||
  (BitVec.zeroExtend 128 a5 <<< 80) |||
  (BitVec.zeroExtend 128 a6 <<< 96) |||
  (BitVec.zeroExtend 128 a7 <<< 112)

/-- Broadcast a `BitVec 16` into all 8 `u16` lanes (`DUP Vd.8H, Wn`). -/
@[expose] def dup8h (v : BitVec 16) : BitVec 128 :=
  pack8h v v v v v v v v

/-- First matching lane index among 8 `BitVec 16`s (or `8` if none). -/
@[expose] def match8Idx (a0 a1 a2 a3 a4 a5 a6 a7 v : BitVec 16) : Nat :=
  if a0 = v then 0
  else if a1 = v then 1
  else if a2 = v then 2
  else if a3 = v then 3
  else if a4 = v then 4
  else if a5 = v then 5
  else if a6 = v then 6
  else if a7 = v then 7
  else 8

@[expose] def maskOfBools (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : BitVec 128 :=
  pack8h
    (if b0 then 0xffff#16 else 0#16)
    (if b1 then 0xffff#16 else 0#16)
    (if b2 then 0xffff#16 else 0#16)
    (if b3 then 0xffff#16 else 0#16)
    (if b4 then 0xffff#16 else 0#16)
    (if b5 then 0xffff#16 else 0#16)
    (if b6 then 0xffff#16 else 0#16)
    (if b7 then 0xffff#16 else 0#16)

@[expose] def match8Bools (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : Nat :=
  if b0 then 0 else if b1 then 1 else if b2 then 2 else if b3 then 3
  else if b4 then 4 else if b5 then 5 else if b6 then 6 else if b7 then 7 else 8

/-- `CMEQ.8H` lane mask of `pack8h a0..a7` against `dup8h v`. -/
@[expose] def cmeq8hMask (a0 a1 a2 a3 a4 a5 a6 a7 v : BitVec 16) : BitVec 128 :=
  maskOfBools (a0 == v) (a1 == v) (a2 == v) (a3 == v) (a4 == v) (a5 == v) (a6 == v) (a7 == v)

/-- Closed-form `UMAXV.8H` across 8×16-bit lanes. -/
@[expose] def umaxv8hClosed (v : BitVec 128) : BitVec 128 :=
  let l0 := (v >>> 0) &&& 0xffff#128
  let l1 := (v >>> 16) &&& 0xffff#128
  let l2 := (v >>> 32) &&& 0xffff#128
  let l3 := (v >>> 48) &&& 0xffff#128
  let l4 := (v >>> 64) &&& 0xffff#128
  let l5 := (v >>> 80) &&& 0xffff#128
  let l6 := (v >>> 96) &&& 0xffff#128
  let l7 := (v >>> 112) &&& 0xffff#128
  let m0 := if (0#128).ult l0 then l0 else 0#128
  let m1 := if m0.ult l1 then l1 else m0
  let m2 := if m1.ult l2 then l2 else m1
  let m3 := if m2.ult l3 then l3 else m2
  let m4 := if m3.ult l4 then l4 else m3
  let m5 := if m4.ult l5 then l5 else m4
  let m6 := if m5.ult l6 then l6 else m5
  if m6.ult l7 then l7 else m6

/-- Closed-form `ADDV.8H` across 8×16-bit lanes. -/
@[expose] def addv8hClosed (v : BitVec 128) : BitVec 128 :=
  (0#128 + ((v >>> 0) &&& 0xffff#128) + ((v >>> 16) &&& 0xffff#128) + ((v >>> 32) &&& 0xffff#128) +
    ((v >>> 48) &&& 0xffff#128) + ((v >>> 64) &&& 0xffff#128) + ((v >>> 80) &&& 0xffff#128) +
    ((v >>> 96) &&& 0xffff#128) + ((v >>> 112) &&& 0xffff#128)) &&& 0xffff#128

theorem lane16_pack8h (a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 16) (i : Nat) (hi : i < 8) :
    AtomSep.Pure.lane16 (pack8h a0 a1 a2 a3 a4 a5 a6 a7) i =
      match i with
      | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3
      | 4 => a4 | 5 => a5 | 6 => a6 | _ => a7 := by
  unfold AtomSep.Pure.lane16 pack8h
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => bv_solve
  | _ + 8 => omega

private theorem ffff128_getLsbD (m : Nat) (hm : m < 128) :
    (0xffff#128).getLsbD m = decide (m < 16) := by
  have h : ∀ n : Fin 128, (0xffff#128).getLsbD n.val = decide (n.val < 16) := by decide
  exact h ⟨m, hm⟩

theorem lane16_setSimdLane16 (v : BitVec 128) (idx : Nat) (hidx : idx < 8)
    (a : BitVec 16) (i : Nat) (hi : i < 8) :
    AtomSep.Pure.lane16 (Arm64.setSimdLane v 16 idx (a.zeroExtend 128)) i =
      if i = idx then a else AtomSep.Pure.lane16 v i := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have h16 : (1#128 <<< 16) - 1#128 = 0xffff#128 := by decide
  have hmask : ∀ n, n < 128 →
      ((0xffff#128 <<< (idx * 16)).getLsbD n) = decide (idx * 16 ≤ n ∧ n < idx * 16 + 16) := by
    intro n hn
    simp only [BitVec.getLsbD_shiftLeft, hn, decide_true, Bool.true_and]
    by_cases hle : idx * 16 ≤ n
    · simp only [hle, ffff128_getLsbD (n - idx * 16) (by omega)]
      by_cases hlt : n - idx * 16 < 16
      · simp [hle, hlt, show n < idx * 16 + 16 by omega]
      · simp [hlt, show ¬(n < idx * 16 + 16) by omega]
    · simp [hle]
  have hpos : i * 16 + k < 128 := by omega
  unfold AtomSep.Pure.lane16 Arm64.setSimdLane
  rw [h16]
  dsimp only []
  by_cases hEq : i = idx
  · subst hEq
    simp only [↓reduceIte, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
      BitVec.getLsbD_shiftLeft, hk, decide_true, Bool.true_and, hpos,
      hmask (i * 16 + k) hpos]
    have hIn : i * 16 ≤ i * 16 + k ∧ i * 16 + k < i * 16 + 16 := by omega
    have hSub : i * 16 + k - i * 16 = k := by omega
    have hNotLt : ¬(i * 16 + k < i * 16) := by omega
    have hk128 : k < 128 := by omega
    simp [hIn, hSub, hk, hNotLt, hk128]
  · simp only [hEq, ↓reduceIte, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
      hk, decide_true, Bool.true_and, hpos, hmask (i * 16 + k) hpos]
    have hOut : ¬(idx * 16 ≤ i * 16 + k ∧ i * 16 + k < idx * 16 + 16) := by omega
    simp [hOut]

theorem simd_pack8h_eq (a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 16) :
    Arm64.setSimdLane
      (Arm64.setSimdLane
        (Arm64.setSimdLane
          (Arm64.setSimdLane
            (Arm64.setSimdLane
              (Arm64.setSimdLane
                (Arm64.setSimdLane (a0.zeroExtend 128)
                  16 1 (a1.zeroExtend 128))
                16 2 (a2.zeroExtend 128))
              16 3 (a3.zeroExtend 128))
            16 4 (a4.zeroExtend 128))
          16 5 (a5.zeroExtend 128))
        16 6 (a6.zeroExtend 128))
      16 7 (a7.zeroExtend 128) = pack8h a0 a1 a2 a3 a4 a5 a6 a7 := by
  apply AtomSep.Pure.eq_of_lane16_eq
  intro i hi
  rw [lane16_pack8h _ _ _ _ _ _ _ _ i hi]
  rw [lane16_setSimdLane16 _ 7 (by omega) _ i hi,
      lane16_setSimdLane16 _ 6 (by omega) _ i hi,
      lane16_setSimdLane16 _ 5 (by omega) _ i hi,
      lane16_setSimdLane16 _ 4 (by omega) _ i hi,
      lane16_setSimdLane16 _ 3 (by omega) _ i hi,
      lane16_setSimdLane16 _ 2 (by omega) _ i hi,
      lane16_setSimdLane16 _ 1 (by omega) _ i hi]
  match i with
  | 0 => simp only [AtomSep.Pure.lane16]; bv_solve
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
  | _ + 8 => omega

theorem zext16_trunc32_zext128 (a0 : BitVec 16) :
    (((a0.zeroExtend 64).truncate 32).zeroExtend 128) = a0.zeroExtend 128 := by
  bv_solve

theorem dupGpr8h_eq (xn : BitVec 64) :
    mapSimdLanes true 16 0#128 (fun _ => xn.zeroExtend 128 &&& 0xffff#128) =
      dup8h (xn.truncate 16) := by
  rw [AtomSep.mapSimdLanes_true_16]
  apply AtomSep.Pure.eq_of_lane16_eq
  intro i hi
  rw [dup8h, lane16_pack8h _ _ _ _ _ _ _ _ i hi]
  unfold AtomSep.Pure.lane16
  simp only [List.range, List.range.loop, List.foldl_cons, List.foldl_nil]
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => bv_solve
  | _ + 8 => omega

private theorem cmeq_lane16_eq (a v : BitVec 16) :
    ((if ((a.zeroExtend 128) == (v.zeroExtend 128)) = true then 0xffff#128 else 0#128) &&& 0xffff#128) =
      (if (a == v) = true then 0xffff#16 else 0#16).zeroExtend 128 := by
  by_cases h : a = v
  · subst h; simp
  · have hne : (a.zeroExtend 128 == v.zeroExtend 128) = false := by
      rw [beq_eq_false_iff_ne]; intro heq
      apply h; have := congrArg (BitVec.truncate 16) heq; simpa using this
    have hne16 : (a == v) = false := beq_false_of_ne h
    simp [hne, hne16]

theorem cmeq8h_zipSimdLanes_eq (a0 a1 a2 a3 a4 a5 a6 a7 v : BitVec 16) :
    zipSimdLanes true 16 (pack8h a0 a1 a2 a3 a4 a5 a6 a7) (dup8h v)
      (fun a b => if a == b then 0xffff#128 else 0#128) =
      cmeq8hMask a0 a1 a2 a3 a4 a5 a6 a7 v := by
  rw [AtomSep.zipSimdLanes_true_16]
  have hl : ∀ (x : BitVec 128) (j : Nat),
      (x >>> (j * 16)) &&& 0xffff#128 = (AtomSep.Pure.lane16 x j).zeroExtend 128 := by
    intro x j
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    unfold AtomSep.Pure.lane16
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.zeroExtend,
      BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and, ffff128_getLsbD k hk]
    by_cases h16 : k < 16
    · simp [h16, Nat.add_comm]
    · simp [h16]
  simp only [hl, List.range, List.range.loop, List.foldl_cons, List.foldl_nil]
  simp only [dup8h, lane16_pack8h _ _ _ _ _ _ _ _ 0 (by omega),
    lane16_pack8h _ _ _ _ _ _ _ _ 1 (by omega),
    lane16_pack8h _ _ _ _ _ _ _ _ 2 (by omega),
    lane16_pack8h _ _ _ _ _ _ _ _ 3 (by omega),
    lane16_pack8h _ _ _ _ _ _ _ _ 4 (by omega),
    lane16_pack8h _ _ _ _ _ _ _ _ 5 (by omega),
    lane16_pack8h _ _ _ _ _ _ _ _ 6 (by omega),
    lane16_pack8h _ _ _ _ _ _ _ _ 7 (by omega),
    cmeq_lane16_eq]
  unfold cmeq8hMask maskOfBools pack8h
  simp only [Nat.zero_mul, BitVec.shiftLeft_zero, BitVec.zero_or]

theorem evalSimdAcrossLanesVal_umaxv_8h (v : BitVec 128) :
    evalSimdAcrossLanesVal true true 1#2 10#5 v = some (umaxv8hClosed v) := by
  dsimp only [evalSimdAcrossLanesVal, umaxv8hClosed]
  rw [show (true && 10#5 == 10#5 && !(1#2 == 2#2 && !true) && 1#2 != 3#2) = true from rfl]
  simp only [↓reduceIte, Std.Legacy.Range.forIn_eq_forIn_range']
  rw [show [:128 / (8 <<< (1#2).toNat)].size = 8 from rfl]
  rw [show (1#128 <<< (8 <<< (1#2).toNat) - 1#128) = 0xffff#128 from rfl]
  simp only [List.range', List.forIn_cons, List.forIn_nil, Id.run, Pure.pure, Bind.bind,
    ← apply_ite ForInStep.yield]
  rfl

theorem evalSimdAcrossLanesVal_addv_8h (v : BitVec 128) :
    evalSimdAcrossLanesVal true false 1#2 27#5 v = some (addv8hClosed v) := by
  dsimp only [evalSimdAcrossLanesVal, addv8hClosed]
  rw [show (false && 27#5 == 10#5 && !(1#2 == 2#2 && !true) && 1#2 != 3#2) = false from rfl]
  rw [show (27#5 == 12#5 || 27#5 == 28#5 || 27#5 == 15#5 || 27#5 == 31#5) = false from rfl]
  rw [show (1#2 == 2#2 && !true || 1#2 == 3#2) = false from rfl]
  rw [show (27#5 == 3#5 || !false && 27#5 == 27#5) = true from rfl]
  simp only [Bool.false_eq_true, ↓reduceIte, Std.Legacy.Range.forIn_eq_forIn_range']
  rw [show [:128 / (8 <<< (1#2).toNat)].size = 8 from rfl]
  rw [show (1#128 <<< (8 <<< (1#2).toNat) - 1#128) = 0xffff#128 from rfl]
  rw [show (1#128 <<< (if (27#5 == 3#5) = true then 2 * (8 <<< (1#2).toNat) else 8 <<< (1#2).toNat) - 1#128) = 0xffff#128 from rfl]
  simp only [List.range', List.forIn_cons, List.forIn_nil, Id.run, Pure.pure, Bind.bind,
    show (27#5 == 3#5) = false from rfl, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem match8Idx_eq_bools (a0 a1 a2 a3 a4 a5 a6 a7 v : BitVec 16) :
    match8Idx a0 a1 a2 a3 a4 a5 a6 a7 v =
      match8Bools (a0 == v) (a1 == v) (a2 == v) (a3 == v) (a4 == v) (a5 == v) (a6 == v) (a7 == v) := by
  unfold match8Idx match8Bools
  simp only [beq_iff_eq]

private theorem simd_umaxv8h_bit0_bools :
    ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
      ((((umaxv8hClosed (maskOfBools b0 b1 b2 b3 b4 b5 b6 b7)).truncate 32).zeroExtend 64 &&& 1#64) != 0#64) =
        decide (match8Bools b0 b1 b2 b3 b4 b5 b6 b7 < 8) := by
  decide +kernel

private theorem simd_firstMatch_nosent_shl1_bools :
    ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
      match8Bools b0 b1 b2 b3 b4 b5 b6 b7 < 8 →
      ((BitVec.ofNat 32 (bvClz (bvRbit
        ((addv8hClosed (maskOfBools b0 b1 b2 b3 b4 b5 b6 b7 &&& cst16Vec)).truncate 32)))).zeroExtend 64) <<< 1 =
      BitVec.ofNat 64 (2 * match8Bools b0 b1 b2 b3 b4 b5 b6 b7) := by
  decide +kernel

private theorem simd_firstMatch_sent_shl1_bools :
    ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
      ((BitVec.ofNat 32 (bvClz (bvRbit
        (((addv8hClosed (maskOfBools b0 b1 b2 b3 b4 b5 b6 b7 &&& cst16Vec)).truncate 32) ||| 0x100#32)))).zeroExtend 64) <<< 1 =
      BitVec.ofNat 64 (2 * match8Bools b0 b1 b2 b3 b4 b5 b6 b7) := by
  decide +kernel

theorem simd_umaxv8h_ne_zero (a0 a1 a2 a3 a4 a5 a6 a7 v : BitVec 16) :
    ((((umaxv8hClosed (cmeq8hMask a0 a1 a2 a3 a4 a5 a6 a7 v)).truncate 32).zeroExtend 64 &&& 1#64) != 0#64) =
      decide (match8Idx a0 a1 a2 a3 a4 a5 a6 a7 v < 8) := by
  unfold cmeq8hMask
  rw [match8Idx_eq_bools]
  exact simd_umaxv8h_bit0_bools _ _ _ _ _ _ _ _

theorem simd_firstMatch_nosent_shl1 (a0 a1 a2 a3 a4 a5 a6 a7 v : BitVec 16)
    (hHit : match8Idx a0 a1 a2 a3 a4 a5 a6 a7 v < 8) :
    ((BitVec.ofNat 32 (bvClz (bvRbit
      ((addv8hClosed (cmeq8hMask a0 a1 a2 a3 a4 a5 a6 a7 v &&& cst16Vec)).truncate 32)))).zeroExtend 64) <<< 1 =
    BitVec.ofNat 64 (2 * match8Idx a0 a1 a2 a3 a4 a5 a6 a7 v) := by
  unfold cmeq8hMask
  rw [match8Idx_eq_bools] at hHit ⊢
  exact simd_firstMatch_nosent_shl1_bools _ _ _ _ _ _ _ _ hHit

theorem simd_firstMatch_sent_shl1 (a0 a1 a2 a3 a4 a5 a6 a7 v : BitVec 16) :
    ((BitVec.ofNat 32 (bvClz (bvRbit
      (((addv8hClosed (cmeq8hMask a0 a1 a2 a3 a4 a5 a6 a7 v &&& cst16Vec)).truncate 32) ||| 0x100#32)))).zeroExtend 64) <<< 1 =
    BitVec.ofNat 64 (2 * match8Idx a0 a1 a2 a3 a4 a5 a6 a7 v) := by
  unfold cmeq8hMask
  rw [match8Idx_eq_bools]
  exact simd_firstMatch_sent_shl1_bools _ _ _ _ _ _ _ _

theorem match8Idx_le (a0 a1 a2 a3 a4 a5 a6 a7 v : BitVec 16) :
    match8Idx a0 a1 a2 a3 a4 a5 a6 a7 v ≤ 8 := by
  unfold match8Idx
  repeat (split; omega)
  omega

theorem match8Idx_spec (xs : List (BitVec 16)) (v : BitVec 16) (pos : Nat)
    (h8 : pos + 8 ≤ xs.length) :
    let m := match8Idx
      (xs[pos]'(by omega)) (xs[pos + 1]'(by omega)) (xs[pos + 2]'(by omega)) (xs[pos + 3]'(by omega))
      (xs[pos + 4]'(by omega)) (xs[pos + 5]'(by omega)) (xs[pos + 6]'(by omega)) (xs[pos + 7]'(by omega)) v
    (∀ j (hj : j < m), xs[pos + j]'(by have := match8Idx_le (xs[pos]'(by omega)) (xs[pos + 1]'(by omega)) (xs[pos + 2]'(by omega)) (xs[pos + 3]'(by omega)) (xs[pos + 4]'(by omega)) (xs[pos + 5]'(by omega)) (xs[pos + 6]'(by omega)) (xs[pos + 7]'(by omega)) v; omega) ≠ v) ∧
    (∀ hm : m < 8, xs[pos + m]'(by omega) = v) := by
  dsimp only []
  unfold match8Idx
  by_cases h0 : xs[pos]'(by omega) = v
  · refine ⟨fun j hj => by simp [h0] at hj, fun _ => by simp [h0]⟩
  by_cases h1 : xs[pos + 1]'(by omega) = v
  · refine ⟨fun j hj => by simp [h0, h1] at hj; subst hj; simpa using h0, fun _ => by simp [h0, h1]⟩
  by_cases h2 : xs[pos + 2]'(by omega) = v
  · refine ⟨fun j hj => by
      simp [h0, h1, h2] at hj
      match j with | 0 => simpa using h0 | 1 => exact h1 | _ + 2 => omega,
      fun _ => by simp [h0, h1, h2]⟩
  by_cases h3 : xs[pos + 3]'(by omega) = v
  · refine ⟨fun j hj => by
      simp [h0, h1, h2, h3] at hj
      match j with | 0 => simpa using h0 | 1 => exact h1 | 2 => exact h2 | _ + 3 => omega,
      fun _ => by simp [h0, h1, h2, h3]⟩
  by_cases h4 : xs[pos + 4]'(by omega) = v
  · refine ⟨fun j hj => by
      simp [h0, h1, h2, h3, h4] at hj
      match j with | 0 => simpa using h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3 | _ + 4 => omega,
      fun _ => by simp [h0, h1, h2, h3, h4]⟩
  by_cases h5 : xs[pos + 5]'(by omega) = v
  · refine ⟨fun j hj => by
      simp [h0, h1, h2, h3, h4, h5] at hj
      match j with | 0 => simpa using h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3 | 4 => exact h4 | _ + 5 => omega,
      fun _ => by simp [h0, h1, h2, h3, h4, h5]⟩
  by_cases h6 : xs[pos + 6]'(by omega) = v
  · refine ⟨fun j hj => by
      simp [h0, h1, h2, h3, h4, h5, h6] at hj
      match j with | 0 => simpa using h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3 | 4 => exact h4 | 5 => exact h5 | _ + 6 => omega,
      fun _ => by simp [h0, h1, h2, h3, h4, h5, h6]⟩
  by_cases h7 : xs[pos + 7]'(by omega) = v
  · refine ⟨fun j hj => by
      simp [h0, h1, h2, h3, h4, h5, h6, h7] at hj
      match j with | 0 => simpa using h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3 | 4 => exact h4 | 5 => exact h5 | 6 => exact h6 | _ + 7 => omega,
      fun _ => by simp [h0, h1, h2, h3, h4, h5, h6, h7]⟩
  · refine ⟨fun j hj => by
      simp [h0, h1, h2, h3, h4, h5, h6, h7] at hj
      match j with | 0 => simpa using h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3 | 4 => exact h4 | 5 => exact h5 | 6 => exact h6 | 7 => exact h7 | _ + 8 => omega,
      fun hm => by simp [h0, h1, h2, h3, h4, h5, h6, h7] at hm⟩

/-! ## 3. ProofLib V5 `Op.isaRaw` Steppers for 8×16-bit NEON Ops -/

section RawSteppers

variable {A : V4Arch SepProp} [hRaw : HasArm64Raw A]
variable {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
variable {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
variable {P : SepProp} {argVars : List VarId} {rest : List Op} {env : List Val}
variable {k : List Val → SepProp}

/-- `DUP Vd.8H, Wn` (`0x1421`). -/
theorem wpOps_isaRaw_dupGpr8h {xn : BitVec 64}
    (hIns : envGetList env argVars = [.int .w64 xn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (dup8h (xn.truncate 16)) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x1421 argVars :: rest) env k := by
  refine wpOps_isaRaw_dupGpr true false 2#5 1#4 rfl hIns ?_
  simpa [simdInsDupEsize, dupGpr8h_eq] using hCont

/-- `LD1 {Vt.H}[idx]` lane insertion (`0xa10 + idx`). -/
theorem wpOps_isaRaw_simdLaneInsert16 (idx : BitVec 4) {vt : BitVec 128} {v : BitVec 16}
    (hIns : envGetList env argVars = [.v128 vt, .int .w16 v])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (Arm64.setSimdLane vt 16 idx.toNat (v.zeroExtend 128)) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit
      (.isaRaw (SimdRawKey.simdLaneInsert .w16 idx).toRawId argVars :: rest) env k := by
  have hEv : arm64RawSimdEval (SimdRawKey.simdLaneInsert .w16 idx).toRawId [.v128 vt, .int .w16 v] =
      some [.v128 (Arm64.setSimdLane vt 16 idx.toNat (v.zeroExtend 128))] := by
    simp [arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, W.bits]
  have hTab : arm64RawTable (SimdRawKey.simdLaneInsert .w16 idx).toRawId =
      some (.pureDet, .ditSafe, [.v128]) := by
    rw [arm64RawTable_of_ge_0x100 (SimdRawKey.toRawId_ge_0x100 _)]
    simp [arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId]
  have hNe : (SimdRawKey.simdLaneInsert .w16 idx).toRawId ≠ 0x118 := by
    have hAll : ∀ i : BitVec 4, (SimdRawKey.simdLaneInsert .w16 i).toRawId ≠ 0x118 := by decide
    exact hAll idx
  exact wpOps_isaRaw_arm64_simd_eval (SimdRawKey.toRawId_ge_0x100 _) hNe hTab hIns hEv hCont

/-- `CMEQ Vd.8H, Vn.8H, Vm.8H` (`0x3b1`). -/
theorem wpOps_isaRaw_cmeq8h {a0 a1 a2 a3 a4 a5 a6 a7 v : BitVec 16}
    (hIns : envGetList env argVars = [.v128 (pack8h a0 a1 a2 a3 a4 a5 a6 a7), .v128 (dup8h v)])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (cmeq8hMask a0 a1 a2 a3 a4 a5 a6 a7 v) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x3b1 argVars :: rest) env k := by
  have hEv : arm64RawSimdEval 0x3b1 [.v128 (pack8h a0 a1 a2 a3 a4 a5 a6 a7), .v128 (dup8h v)] =
      some [.v128 (cmeq8hMask a0 a1 a2 a3 a4 a5 a6 a7 v)] := by
    change arm64RawSimdEval (SimdRawKey.threeSame true true 1#2 17#5).toRawId _ = _
    simp [arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, evalSimdThreeSameVal]
    refine ⟨by decide, by decide, ?_⟩
    simpa [beq_iff_eq] using cmeq8h_zipSimdLanes_eq a0 a1 a2 a3 a4 a5 a6 a7 v
  exact wpOps_isaRaw_arm64_simd_eval (by decide) (by decide) rfl hIns hEv hCont

/-- `UMAXV H_d, Vn.8H` (`0x7aa`). -/
theorem wpOps_isaRaw_umaxv8h {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (umaxv8hClosed vn) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x7aa argVars :: rest) env k :=
  wpOps_isaRaw_acrossLanes true true 1#2 10#5 rfl hIns (evalSimdAcrossLanesVal_umaxv_8h vn) hCont

/-- `ADDV H_d, Vn.8H` (`0x73b`). -/
theorem wpOps_isaRaw_addv8h {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (addv8hClosed vn) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x73b argVars :: rest) env k :=
  wpOps_isaRaw_acrossLanes true false 1#2 27#5 rfl hIns (evalSimdAcrossLanesVal_addv_8h vn) hCont

end RawSteppers

end VerifiedLibraries.Libcxx.Sort

end
