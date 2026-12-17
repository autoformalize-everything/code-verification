/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.Arm64.V4.Upper
public import VerifiedLibraries.RustStd.Proofs.Pure.DoCountCharsPure

/-!
# V4 IR & SIMD Algebra Helpers for `core::str::count::do_count_chars`

Bridges ProofLib V4 pure evaluators (`evalCmpPred`, `evalOvfPred`, `evalSimdTwoRegMiscVal`,
`evalSimdImmShiftVal`, `evalSimdThreeSameVal`, `AtomSep.evalSimdPermuteVal`) and `wpOps`
SIMD steppers to the pure UTF-8 counting model in `VerifiedLibraries.RustStd.Proofs.Pure.DoCountCharsPure`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.Str.DoCountCharsBase

open Arm64 Arm64.Process AtomSep AtomSep.Pure ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.RustStd.Pure

/-! ## 1. Scalar `LDRSB` + `CMN #0x41` + `CINC`/`CSET GT` Bridges -/

private theorem forall_byte8 {p : BitVec 8 → Prop} [DecidablePred p]
    (h : (List.range 16).all (fun hi =>
      (List.range 16).all (fun lo => decide (p (BitVec.ofNat 8 (16 * hi + lo))))) = true) :
    ∀ b : BitVec 8, p b := by
  intro b
  have hhi : b.toNat / 16 ∈ List.range 16 := List.mem_range.mpr (by have := b.isLt; omega)
  have hlo : b.toNat % 16 ∈ List.range 16 := List.mem_range.mpr (by omega)
  have h1 := List.all_eq_true.mp h (b.toNat / 16) hhi
  have h2 := List.all_eq_true.mp h1 (b.toNat % 16) hlo
  have hp : p (BitVec.ofNat 8 (16 * (b.toNat / 16) + b.toNat % 16)) := of_decide_eq_true h2
  have heq : BitVec.ofNat 8 (16 * (b.toNat / 16) + b.toNat % 16) = b := by
    apply BitVec.eq_of_toNat_eq
    have := b.isLt
    rw [BitVec.toNat_ofNat]
    omega
  rwa [heq] at hp

theorem v4_cmn65_not_gt_iff (b : BitVec 8) :
    let s : BitVec 32 := BitVec.signExtend W.w32.bits b
    let nz := evalCmpPred .ne .w32 (s + 65#32) 0#32
    let n := evalCmpPred .slt .w32 (s + 65#32) 0#32
    let v := evalOvfPred .addS .w32 s 65#32
    (!(nz && !(n != v))) = !isUtf8LeadingByte b := by
  revert b
  exact forall_byte8 (by decide)

theorem v4_cmn65_gt_iff (b : BitVec 8) :
    let s : BitVec 32 := BitVec.signExtend W.w32.bits b
    let nz := evalCmpPred .ne .w32 (s + 65#32) 0#32
    let n := evalCmpPred .slt .w32 (s + 65#32) 0#32
    let v := evalOvfPred .addS .w32 s 65#32
    (nz && !(n != v)) = isUtf8LeadingByte b := by
  revert b
  exact forall_byte8 (by decide)

theorem v4_select_acc_cmn65 (acc : BitVec 64) (b : BitVec 8) :
    (if (!isUtf8LeadingByte b) = true then acc else acc + 1#64) =
      acc + BitVec.ofNat 64 (if isUtf8LeadingByte b then 1 else 0) := by
  cases isUtf8LeadingByte b <;> simp

theorem v4_select_zext32_cmn65 (b : BitVec 8) :
    BitVec.zeroExtend 64 (if (!isUtf8LeadingByte b) = true then 0#32 else 0#32 + 1#32) =
      BitVec.ofNat 64 (if isUtf8LeadingByte b then 1 else 0) := by
  cases isUtf8LeadingByte b <;> decide

/-! ## 2. Scalar Flag & Loop-Counter Bridges -/

theorem v4_addU_neg_rem {rem : Nat} (hlo : 1 ≤ rem) (hhi : rem ≤ 7) :
    evalOvfPred .addU .w64 (0#64 - BitVec.ofNat 64 rem) 1#64 = decide (rem = 1) := by
  have hcases : rem = 1 ∨ rem = 2 ∨ rem = 3 ∨ rem = 4 ∨ rem = 5 ∨ rem = 6 ∨ rem = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem swarLeadingWord_orn0 (w : BitVec 64) :
    (((0#64 ||| ~~~w) >>> 7) ||| (w >>> 6)) &&& 0x0101010101010101#64 =
      swarLeadingWord w := by
  unfold swarLeadingWord
  simp

theorem v4_val_decodeLE_w8 (b : BitVec 8) :
    Val.decodeLE .w8 [b] = .int .w8 b := by
  simp [Val.decodeLE]

theorem v4_val_decodeLE_w64 (bs : List (BitVec 8)) :
    Val.decodeLE .w64 bs = .int .w64 (word64OfBytesLE bs 0) := rfl

theorem v4_val_decodeLE_w128 (bs : List (BitVec 8)) :
    Val.decodeLE .w128 bs = .v128 (word128OfBytesLE bs 0) := rfl

/-! ## 3. V4 SIMD Evaluators & 128-Bit SWAR / `ZIP1`/`ZIP2` Bridges -/

theorem evalSimdTwoRegMiscVal_not_16b (v : BitVec 128) :
    ProofLib.Arm64.V4.evalSimdTwoRegMiscVal true true 0#2 5#5 0#128 v = some (~~~v) := by
  simp [ProofLib.Arm64.V4.evalSimdTwoRegMiscVal]

theorem evalSimdThreeSameVal_and_16b (a b : BitVec 128) :
    ProofLib.Arm64.V4.evalSimdThreeSameVal true false 0#2 3#5 0#128 a b = some (a &&& b) := by
  simp [ProofLib.Arm64.V4.evalSimdThreeSameVal]

theorem evalSimdThreeSameVal_orr_16b (a b : BitVec 128) :
    ProofLib.Arm64.V4.evalSimdThreeSameVal true false 2#2 3#5 0#128 a b = some (a ||| b) := by
  simp [ProofLib.Arm64.V4.evalSimdThreeSameVal]

theorem evalSimdThreeSameVal_add_2d (a b : BitVec 128) :
    ProofLib.Arm64.V4.evalSimdThreeSameVal true false 3#2 16#5 0#128 a b = some (simdAdd64 a b) := by
  have h1 : ProofLib.Arm64.V4.evalSimdThreeSameVal true false 3#2 16#5 0#128 a b =
      some (zipSimdLanes true 64 a b (fun x y => x + y)) := by
    simp [ProofLib.Arm64.V4.evalSimdThreeSameVal]
  rw [h1]
  congr 1
  rw [AtomSep.zipSimdLanes_true_64]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.foldl_cons,
    List.foldl_nil, Nat.zero_mul, Nat.one_mul, BitVec.zero_or, BitVec.ushiftRight_zero,
    BitVec.shiftLeft_zero]
  unfold simdAdd64 simdMap2_64 ofFn64 lane64
  bv_solve

theorem evalSimdImmShiftVal_ushr6_2d (v : BitVec 128) :
    ProofLib.Arm64.V4.evalSimdImmShiftVal true true 15#4 2#3 0#5 0#128 v = some (simdUshr64 v 6) := by
  have h1 : ProofLib.Arm64.V4.evalSimdImmShiftVal true true 15#4 2#3 0#5 0#128 v =
      some (mapSimdLanes true 64 v (fun x => x >>> 6)) := by
    simp [ProofLib.Arm64.V4.evalSimdImmShiftVal]
  rw [h1]
  congr 1
  rw [AtomSep.mapSimdLanes_true_64]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.foldl_cons,
    List.foldl_nil, Nat.zero_mul, Nat.one_mul, BitVec.zero_or, BitVec.ushiftRight_zero,
    BitVec.shiftLeft_zero]
  unfold simdUshr64 simdMap1_64 ofFn64 lane64
  bv_solve

theorem evalSimdImmShiftVal_ushr7_2d (v : BitVec 128) :
    ProofLib.Arm64.V4.evalSimdImmShiftVal true true 15#4 1#3 0#5 0#128 v = some (simdUshr64 v 7) := by
  have h1 : ProofLib.Arm64.V4.evalSimdImmShiftVal true true 15#4 1#3 0#5 0#128 v =
      some (mapSimdLanes true 64 v (fun x => x >>> 7)) := by
    simp [ProofLib.Arm64.V4.evalSimdImmShiftVal]
  rw [h1]
  congr 1
  rw [AtomSep.mapSimdLanes_true_64]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.foldl_cons,
    List.foldl_nil, Nat.zero_mul, Nat.one_mul, BitVec.zero_or, BitVec.ushiftRight_zero,
    BitVec.shiftLeft_zero]
  unfold simdUshr64 simdMap1_64 ofFn64 lane64
  bv_solve

theorem fmov64FromD_simdAddpScalar (v : BitVec 128) :
    ((v.extractLsb' 0 64 + v.extractLsb' 64 64).zeroExtend 128).truncate 64 = sum2d v := by
  unfold sum2d lane64
  bv_solve

theorem lane64_zip1_2d (a b : BitVec 128) :
    lane64 (AtomSep.evalSimdPermuteVal true 3#2 3#3 a b) 0 = lane64 a 0 ∧
    lane64 (AtomSep.evalSimdPermuteVal true 3#2 3#3 a b) 1 = lane64 b 0 := by
  have heq : AtomSep.evalSimdPermuteVal true 3#2 3#3 a b =
      ((0#128 ||| (((a >>> 0) &&& 0xffffffffffffffff#128) <<< 0)) |||
       (((b >>> 0) &&& 0xffffffffffffffff#128) <<< 64)) := rfl
  rw [heq]
  unfold lane64
  constructor <;> bv_solve

theorem lane64_zip2_2d (a b : BitVec 128) :
    lane64 (AtomSep.evalSimdPermuteVal true 3#2 7#3 a b) 0 = lane64 a 1 ∧
    lane64 (AtomSep.evalSimdPermuteVal true 3#2 7#3 a b) 1 = lane64 b 1 := by
  have heq : AtomSep.evalSimdPermuteVal true 3#2 7#3 a b =
      ((0#128 ||| (((a >>> 64) &&& 0xffffffffffffffff#128) <<< 0)) |||
       (((b >>> 64) &&& 0xffffffffffffffff#128) <<< 64)) := rfl
  rw [heq]
  unfold lane64
  constructor <;> bv_solve

theorem sum2d_zip_2d_swar (c0 c1 c2 c3 : BitVec 128) :
    sum2d (swarLeadingVec128 (AtomSep.evalSimdPermuteVal true 3#2 3#3 c0 c2)) +
    sum2d (swarLeadingVec128 (AtomSep.evalSimdPermuteVal true 3#2 7#3 c0 c2)) +
    sum2d (swarLeadingVec128 (AtomSep.evalSimdPermuteVal true 3#2 3#3 c1 c3)) +
    sum2d (swarLeadingVec128 (AtomSep.evalSimdPermuteVal true 3#2 7#3 c1 c3)) =
    sum2d (swarLeadingVec128 c0) + sum2d (swarLeadingVec128 c1) +
    sum2d (swarLeadingVec128 c2) + sum2d (swarLeadingVec128 c3) := by
  simp only [sum2d_swarLeadingVec128,
    (lane64_zip1_2d c0 c2).1, (lane64_zip1_2d c0 c2).2,
    (lane64_zip2_2d c0 c2).1, (lane64_zip2_2d c0 c2).2,
    (lane64_zip1_2d c1 c3).1, (lane64_zip1_2d c1 c3).2,
    (lane64_zip2_2d c1 c3).1, (lane64_zip2_2d c1 c3).2]
  bv_solve

theorem swarSumWords_8_eq_sum2d (bs : List (BitVec 8)) (off : Nat) :
    swarSumWords bs off 8 =
      sum2d (swarLeadingVec128 (word128OfBytesLE bs off)) +
      sum2d (swarLeadingVec128 (word128OfBytesLE bs (off + 16))) +
      sum2d (swarLeadingVec128 (word128OfBytesLE bs (off + 32))) +
      sum2d (swarLeadingVec128 (word128OfBytesLE bs (off + 48))) := by
  have hsplit : swarSumWords bs off 8 = swarSumWords bs off 4 + swarSumWords bs (off + 32) 4 := by
    simpa [show (8 : Nat) = 4 + 4 by rfl, show 8 * 4 = 32 by rfl] using
      swarSumWords_add bs off 4 4
  rw [hsplit, swarSumWords_4_eq_sum2d, swarSumWords_4_eq_sum2d,
      show off + 32 + 16 = off + 48 by omega]
  bv_solve

/-! ## 4. 8-Byte `CMGT.8B #0xBF` + `USHLL` Widening Count (Blocks 39–41) -/

@[expose] def cmgt8bLead (w : BitVec 64) : BitVec 128 :=
  Arm64.zipSimdLanes false 8 (w.zeroExtend 128) 0xbfbfbfbfbfbfbfbf#128
    (fun a b =>
      if BitVec.ult (b ^^^ (1#128 <<< 7)) (a ^^^ (1#128 <<< 7))
      then ((1#128 <<< 8) - 1#128) else 0#128)

theorem evalSimdThreeSameVal_cmgt8b_bf (w : BitVec 64) :
    ProofLib.Arm64.V4.evalSimdThreeSameVal false false 0#2 6#5 0#128 (w.zeroExtend 128) 0xbfbfbfbfbfbfbfbf#128 =
      some (cmgt8bLead w) := by
  simp [ProofLib.Arm64.V4.evalSimdThreeSameVal, cmgt8bLead]

@[expose] def ushllVal (q : Bool) (immh : BitVec 4) (vn : BitVec 128) : BitVec 128 :=
  (ProofLib.Arm64.V4.evalSimdImmShiftVal q true immh 0#3 20#5 0#128 vn).getD 0#128

theorem evalSimdImmShiftVal_ushll_some (q : Bool) (immh : BitVec 4) (vn : BitVec 128)
    (h : immh = 1#4 ∨ immh = 2#4 ∨ immh = 4#4) :
    ProofLib.Arm64.V4.evalSimdImmShiftVal q true immh 0#3 20#5 0#128 vn =
      some (ushllVal q immh vn) := by
  rcases h with rfl | rfl | rfl <;> simp [ushllVal, ProofLib.Arm64.V4.evalSimdImmShiftVal]

private theorem lane8_cmgt8bLead (w : BitVec 64) (i : Nat) (hi : i < 8) :
    lane8 (cmgt8bLead w) i =
      if isUtf8LeadingByte (w.extractLsb' (8 * i) 8) then 0xff#8 else 0x00#8 := by
  have hbyte : ∀ (x : BitVec 8),
      (if BitVec.ult (((0xbf#8 : BitVec 8).zeroExtend 128) ^^^ (1#128 <<< 7))
           ((x.zeroExtend 128) ^^^ (1#128 <<< 7))
       then (1#128 <<< 8) - 1#128 else 0#128).truncate 8 =
      if isUtf8LeadingByte x then 0xff#8 else 0x00#8 :=
    forall_byte8 (by decide)
  have hstep : ∀ (f : BitVec 128 → BitVec 128 → BitVec 128) (vn vm : BitVec 128) (j : Nat),
      j < 8 →
      lane8 (Arm64.zipSimdLanes false 8 vn vm f) j =
        (f ((lane8 vn j).zeroExtend 128) ((lane8 vm j).zeroExtend 128)).truncate 8 := by
    intro f vn vm j hj
    rw [AtomSep.zipSimdLanes_false_8]
    simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.foldl_cons,
      List.foldl_nil]
    apply BitVec.eq_of_getLsbD_eq
    intro b hb
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    have hmask : ∀ (v : BitVec 128) (k : Nat),
        (v >>> (k * 8)) &&& 0xff#128 = (lane8 v k).zeroExtend 128 := by
      intro v k
      apply BitVec.eq_of_getLsbD_eq
      intro m hm
      have hff : (0xff#128 : BitVec 128).getLsbD m = decide (m < 8) := by
        have h : ∀ idx : Fin 128, (0xff#128 : BitVec 128).getLsbD idx.val = decide (idx.val < 8) := by
          decide +kernel
        exact h ⟨m, hm⟩
      simp only [lane8, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
        BitVec.zeroExtend_eq_setWidth, hff]
      by_cases hm8 : m < 8 <;> simp [hm8, hm]
    have hbit8 : ∀ (x : BitVec 128) (k : Nat),
        (((x &&& 0xff#128) <<< (k * 8)).getLsbD (j * 8 + b)) =
          (decide (j = k) && x.getLsbD b) := by
      intro x k
      have hlt : j * 8 + b < 128 := by omega
      simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, hlt, decide_true, Bool.true_and]
      by_cases hge : k * 8 ≤ j * 8 + b
      · have hff : (0xff#128 : BitVec 128).getLsbD (j * 8 + b - k * 8) =
            decide (j * 8 + b - k * 8 < 8) := by
          have h : ∀ idx : Fin 128, (0xff#128 : BitVec 128).getLsbD idx.val = decide (idx.val < 8) := by
            decide +kernel
          exact h ⟨j * 8 + b - k * 8, by omega⟩
        rw [hff]
        by_cases hjk : j = k
        · subst hjk; have hsub : j * 8 + b - j * 8 = b := by omega
          simp [hge, hsub, hb]
        · have hnot8 : ¬(j * 8 + b - k * 8 < 8) := by omega
          simp [hjk, hnot8]
      · have hne : j ≠ k := by omega
        simp [hge, hne]
    simp only [lane8, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
      BitVec.zero_or, BitVec.truncate_eq_setWidth, hb, decide_true, Bool.true_and, hbit8, hmask]
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  rw [cmgt8bLead, hstep _ _ _ i hi]
  have hbf : lane8 (0xbfbfbfbfbfbfbfbf#128 : BitVec 128) i = 0xbf#8 := by
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hw : lane8 (w.zeroExtend 128) i = w.extractLsb' (8 * i) 8 := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    have hmul : i * 8 = 8 * i := Nat.mul_comm _ _
    simp [lane8, hk, hmul, show 8 * i + k < 128 by omega]
  rw [hbf, hw, hbyte]

private theorem lane64_and_ones_local (v : BitVec 128) (i : Nat) (hi : i < 2) :
    lane64 (v &&& 0x00000000000000010000000000000001#128) i = lane64 v i &&& 1#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  match i, hi with
  | 0, _ =>
    have hbit : (0x00000000000000010000000000000001#128 : BitVec 128).getLsbD k = (1#64 : BitVec 64).getLsbD k := by
      have h : ∀ j : Fin 64,
          (0x00000000000000010000000000000001#128 : BitVec 128).getLsbD j.val =
          (1#64 : BitVec 64).getLsbD j.val := by decide +kernel
      exact h ⟨k, hk⟩
    simp only [lane64, Nat.zero_mul, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      Nat.zero_add, BitVec.getLsbD_and, hk, decide_true, Bool.true_and, hbit]
  | 1, _ =>
    have hbit : (0x00000000000000010000000000000001#128 : BitVec 128).getLsbD (64 + k) = (1#64 : BitVec 64).getLsbD k := by
      have h : ∀ j : Fin 64,
          (0x00000000000000010000000000000001#128 : BitVec 128).getLsbD (64 + j.val) =
          (1#64 : BitVec 64).getLsbD j.val := by decide +kernel
      exact h ⟨k, hk⟩
    simp only [lane64, Nat.one_mul, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_and, hk, decide_true, Bool.true_and, hbit]

private theorem lane64_ushll_2d_0 (q : Bool) (vn : BitVec 128) (i : Nat) (hi : i < 2) :
    lane64 (ushllVal q 4#4 vn) i = (lane32 vn (i + if q then 2 else 0)).zeroExtend 64 := by
  have hdef : ushllVal q 4#4 vn =
      (List.range 2).foldl
        (fun acc j =>
          let part : BitVec 128 := if q then (vn >>> 64).setWidth 64 |>.setWidth 128 else (vn.setWidth 64).setWidth 128
          acc ||| ((((part >>> (j * 32)) &&& 0xffffffff#128) <<< 0) <<< (j * 64))) 0#128 := by
    cases q <;> (simp [ushllVal, ProofLib.Arm64.V4.evalSimdImmShiftVal,
      BitVec.truncate_eq_setWidth]; rfl)
  rw [hdef]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.foldl_cons,
    List.foldl_nil, BitVec.shiftLeft_zero]
  cases q <;> (have : i = 0 ∨ i = 1 := by omega) <;> rcases this with rfl | rfl <;>
    (unfold lane64 lane32; bv_solve)

private theorem lane32_ushll_4s_0 (q : Bool) (vn : BitVec 128) (i : Nat) (hi : i < 4) :
    lane32 (ushllVal q 2#4 vn) i = (lane16 vn (i + if q then 4 else 0)).zeroExtend 32 := by
  have hdef : ushllVal q 2#4 vn =
      (List.range 4).foldl
        (fun acc j =>
          let part : BitVec 128 := if q then (vn >>> 64).setWidth 64 |>.setWidth 128 else (vn.setWidth 64).setWidth 128
          acc ||| ((((part >>> (j * 16)) &&& 0xffff#128) <<< 0) <<< (j * 32))) 0#128 := by
    cases q <;> (simp [ushllVal, ProofLib.Arm64.V4.evalSimdImmShiftVal,
      BitVec.truncate_eq_setWidth]; rfl)
  rw [hdef]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.foldl_cons,
    List.foldl_nil, BitVec.shiftLeft_zero]
  cases q <;> (have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega) <;>
    rcases this with rfl | rfl | rfl | rfl <;>
    (unfold lane32 lane16; bv_solve)

private theorem lane16_ushll_8h_0 (vn : BitVec 128) (i : Nat) (hi : i < 8) :
    lane16 (ushllVal false 1#4 vn) i = (lane8 vn i).zeroExtend 16 := by
  have hdef : ushllVal false 1#4 vn =
      (List.range 8).foldl
        (fun acc j =>
          let part : BitVec 128 := (vn.setWidth 64).setWidth 128
          acc ||| ((((part >>> (j * 8)) &&& 0xff#128) <<< 0) <<< (j * 16))) 0#128 := by
    simp [ushllVal, ProofLib.Arm64.V4.evalSimdImmShiftVal, BitVec.truncate_eq_setWidth]; rfl
  rw [hdef]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.foldl_cons,
    List.foldl_nil, BitVec.shiftLeft_zero]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have hff : ∀ (m : Nat), m < 128 → (0xff#128 : BitVec 128).getLsbD m = decide (m < 8) := by
    intro m hm
    have h : ∀ idx : Fin 128, (0xff#128 : BitVec 128).getLsbD idx.val = decide (idx.val < 8) := by
      decide +kernel
    exact h ⟨m, hm⟩
  have hbit : ∀ (j : Nat), j < 8 →
      ((((vn.setWidth 64).setWidth 128 >>> (j * 8) &&& 0xff#128) <<< (j * 16)).getLsbD (i * 16 + k)) =
        (decide (i = j) && decide (k < 8) && vn.getLsbD (i * 8 + k)) := by
    intro j hj
    have hlt : i * 16 + k < 128 := by omega
    simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
      hlt, decide_true, Bool.true_and]
    by_cases hge : j * 16 ≤ i * 16 + k
    · rw [hff (i * 16 + k - j * 16) (by omega)]
      by_cases hij : i = j
      · subst hij
        have hsub : i * 16 + k - i * 16 = k := by omega
        by_cases hk8 : k < 8
        · simp only [hsub, hk8, decide_true, Bool.true_and, BitVec.getLsbD_setWidth]
          have h1 : i * 8 + k < 64 := by omega
          have h2 : i * 8 + k < 128 := by omega
          simp [h1, h2]
        · simp [hsub, hk8]
      · have hnot8 : ¬(i * 16 + k - j * 16 < 8) := by omega
        simp [hij, hnot8]
    · have hne : i ≠ j := by omega
      simp [hge, hne]
  simp only [lane16, lane8, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_or, BitVec.zero_or, BitVec.zeroExtend_eq_setWidth, hk, decide_true,
    Bool.true_and, hbit 0 (by omega), hbit 1 (by omega), hbit 2 (by omega), hbit 3 (by omega),
    hbit 4 (by omega), hbit 5 (by omega), hbit 6 (by omega), hbit 7 (by omega)]
  have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (by_cases hk8 : k < 8 <;> simp [hk8])

/-- Exact value of the 8-byte `cmgt #0xbf` + `ushll` widening pipeline (Blocks 39–41)
    applied to `w = word64OfBytesLE bs off`. -/
theorem cmgt8b_ushll_sum2d_v4 {bs : List (BitVec 8)} {off : Nat} (h8 : off + 8 ≤ bs.length) :
    let w : BitVec 64 := word64OfBytesLE bs off
    let v5 : BitVec 128 := 0x00000000000000010000000000000001#128
    let t17 := cmgt8bLead w
    let t18 := ushllVal false 1#4 t17
    let t19 := ushllVal true 2#4 t18
    let t20 := ushllVal false 2#4 t18
    let t21 := ushllVal true 4#4 t19
    let t22 := ushllVal false 4#4 t20
    let t23 := ushllVal true 4#4 t20
    let t24 := ushllVal false 4#4 t19
    sum2d (t21 &&& v5) + sum2d (t22 &&& v5) + sum2d (t23 &&& v5) + sum2d (t24 &&& v5) =
      BitVec.ofNat 64 (countUtf8Chars (readSlice bs off 8)) := by
  intro w v5 t17 t18 t19 t20 t21 t22 t23 t24
  have hbit : ∀ b : BitVec 8,
      ((((if isUtf8LeadingByte b then 0xff#8 else 0x00#8).zeroExtend 16).zeroExtend 32).zeroExtend 64) &&& 1#64 =
        BitVec.ofNat 64 (if isUtf8LeadingByte b then 1 else 0) := by
    intro b; cases isUtf8LeadingByte b <;> decide
  have hextract : ∀ (j : Nat) (hj : j < 8), w.extractLsb' (8 * j) 8 = bs[off + j]'(by omega) := by
    intro j hj
    have h1 : w.extractLsb' (8 * j) 8 = (w >>> (8 * j)).truncate 8 := by
      have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> bv_solve
    rw [h1]
    exact truncate8_ushr_word64OfBytesLE (bs := bs) (off := off) (j := j) h8 hj
  dsimp only [sum2d, v5, t21, t22, t23, t24, t19, t20, t18, t17]
  simp only [lane64_and_ones_local _ 0 (by omega), lane64_and_ones_local _ 1 (by omega)]
  rw [lane64_ushll_2d_0 true _ 0 (by omega), lane64_ushll_2d_0 true _ 1 (by omega),
      lane64_ushll_2d_0 false _ 0 (by omega), lane64_ushll_2d_0 false _ 1 (by omega),
      lane64_ushll_2d_0 true _ 0 (by omega), lane64_ushll_2d_0 true _ 1 (by omega),
      lane64_ushll_2d_0 false _ 0 (by omega), lane64_ushll_2d_0 false _ 1 (by omega)]
  simp only [↓reduceIte, Bool.false_eq_true, Nat.add_zero, Nat.reduceAdd]
  rw [lane32_ushll_4s_0 true _ 2 (by omega), lane32_ushll_4s_0 true _ 3 (by omega),
      lane32_ushll_4s_0 false _ 0 (by omega), lane32_ushll_4s_0 false _ 1 (by omega),
      lane32_ushll_4s_0 false _ 2 (by omega), lane32_ushll_4s_0 false _ 3 (by omega),
      lane32_ushll_4s_0 true _ 0 (by omega), lane32_ushll_4s_0 true _ 1 (by omega)]
  simp only [↓reduceIte, Bool.false_eq_true, Nat.add_zero, Nat.reduceAdd]
  rw [lane16_ushll_8h_0 _ 0 (by omega), lane16_ushll_8h_0 _ 1 (by omega),
      lane16_ushll_8h_0 _ 2 (by omega), lane16_ushll_8h_0 _ 3 (by omega),
      lane16_ushll_8h_0 _ 4 (by omega), lane16_ushll_8h_0 _ 5 (by omega),
      lane16_ushll_8h_0 _ 6 (by omega), lane16_ushll_8h_0 _ 7 (by omega)]
  rw [lane8_cmgt8bLead w 0 (by omega), lane8_cmgt8bLead w 1 (by omega),
      lane8_cmgt8bLead w 2 (by omega), lane8_cmgt8bLead w 3 (by omega),
      lane8_cmgt8bLead w 4 (by omega), lane8_cmgt8bLead w 5 (by omega),
      lane8_cmgt8bLead w 6 (by omega), lane8_cmgt8bLead w 7 (by omega)]
  simp only [hbit, hextract 0 (by omega), hextract 1 (by omega), hextract 2 (by omega),
    hextract 3 (by omega), hextract 4 (by omega), hextract 5 (by omega),
    hextract 6 (by omega), hextract 7 (by omega), Nat.add_zero]
  rw [countUtf8Chars_readSlice_8 h8]
  unfold byteLaneSum64
  rw [byteLane64_swarLeadingWord_word64 h8 (by omega),
      byteLane64_swarLeadingWord_word64 h8 (by omega),
      byteLane64_swarLeadingWord_word64 h8 (by omega),
      byteLane64_swarLeadingWord_word64 h8 (by omega),
      byteLane64_swarLeadingWord_word64 h8 (by omega),
      byteLane64_swarLeadingWord_word64 h8 (by omega),
      byteLane64_swarLeadingWord_word64 h8 (by omega),
      byteLane64_swarLeadingWord_word64 h8 (by omega)]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  cases isUtf8LeadingByte (bs[off]'(by omega)) <;>
  cases isUtf8LeadingByte (bs[off + 1]'(by omega)) <;>
  cases isUtf8LeadingByte (bs[off + 2]'(by omega)) <;>
  cases isUtf8LeadingByte (bs[off + 3]'(by omega)) <;>
  cases isUtf8LeadingByte (bs[off + 4]'(by omega)) <;>
  cases isUtf8LeadingByte (bs[off + 5]'(by omega)) <;>
  cases isUtf8LeadingByte (bs[off + 6]'(by omega)) <;>
  cases isUtf8LeadingByte (bs[off + 7]'(by omega)) <;> decide

/-! ## 5. V4 `wpOps` SIMD Raw Steppers -/

theorem wpOps_cons_simd_erased {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {id : RawId} {eff : RawEffect} {timing : RawTiming} {retTys : List Ty}
    {argVars : List VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {P : SepProp} {outs : List Val}
    (hGe : 0x100 ≤ id)
    (hTab : arm64RawTable id = some (eff, timing, retTys))
    (hEval : arm64RawSimdEval id (envGetList env argVars) = some outs)
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (outs.reverse ++ env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.isaRaw id argVars :: rest) env k := by
  refine wpOps_cons_isaRaw_erased hTab ?_
  intro outs' hRel _
  have hEq := arm64RawRel_simd_eq_of_eval cfg hGe hRel hEval
  subst hEq
  exact hRest

theorem wpOps_cons_addpScalar_erased {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {v : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {P : SepProp} {vn : BitVec 128}
    (hIns : envGetList env [v] = [.v128 vn])
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.v128 ((vn.extractLsb' 0 64 + vn.extractLsb' 64 64).zeroExtend 128) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.isaRaw 2144 [v] :: rest) env k := by
  refine wpOps_cons_isaRaw_erased (eff := .pureDet) (timing := .ditSafe) (retTys := [.v128]) rfl ?_
  intro outs hRel _
  have hId : (2144 : RawId) = SimdRawKey.addpScalar.toRawId := by decide
  rw [hId, arm64RawRel_addpScalar] at hRel
  rcases hRel with ⟨vn', hEq, rfl⟩
  rw [hIns] at hEq
  cases hEq
  exact hRest

theorem wpOps_cons_threeSame2_erased {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {id : RawId} {eff : RawEffect} {timing : RawTiming}
    {q u : Bool} {size : BitVec 2} {opcode : BitVec 5}
    {v1 v2 : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {P : SepProp} {vn vm res : BitVec 128}
    (hId : id = (SimdRawKey.threeSame q u size opcode).toRawId)
    (hTab : arm64RawTable id = some (eff, timing, [.v128]))
    (hNoRd : simdThreeSameReadsRd u size opcode = false)
    (hNotBsl : (opcode == 0b00101#5) = false)
    (hIns : envGetList env [v1, v2] = [.v128 vn, .v128 vm])
    (hEval : ProofLib.Arm64.V4.evalSimdThreeSameVal q u size opcode 0#128 vn vm = some res)
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.v128 res :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.isaRaw id [v1, v2] :: rest) env k := by
  refine wpOps_cons_isaRaw_erased hTab ?_
  intro outs hRel _
  rw [hId, arm64RawRel_threeSame] at hRel
  rcases hRel with ⟨_, hBody⟩
  simp only [hNoRd, hNotBsl, Bool.false_eq_true, ↓reduceIte] at hBody
  rcases hBody with ⟨vn', vm', res', hEq, hEv, rfl⟩
  rw [hIns] at hEq
  cases hEq
  rw [hEval] at hEv
  cases Option.some.inj hEv
  exact hRest

theorem wpOps_cons_twoRegMisc1_erased {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {id : RawId} {eff : RawEffect} {timing : RawTiming}
    {q u : Bool} {size : BitVec 2} {opcode : BitVec 5}
    {v1 : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {P : SepProp} {vn res : BitVec 128}
    (hId : id = (SimdRawKey.twoRegMisc q u size opcode).toRawId)
    (hTab : arm64RawTable id = some (eff, timing, [.v128]))
    (hNoRd : simdTwoRegMiscReadsRd q opcode = false)
    (hIns : envGetList env [v1] = [.v128 vn])
    (hEval : ProofLib.Arm64.V4.evalSimdTwoRegMiscVal q u size opcode 0#128 vn = some res)
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.v128 res :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.isaRaw id [v1] :: rest) env k := by
  refine wpOps_cons_isaRaw_erased hTab ?_
  intro outs hRel _
  rw [hId, arm64RawRel_twoRegMisc] at hRel
  rcases hRel with ⟨_, hBody⟩
  simp only [hNoRd, Bool.false_eq_true, ↓reduceIte] at hBody
  rcases hBody with ⟨vn', res', hEq, hEv, rfl⟩
  rw [hIns] at hEq
  cases hEq
  rw [hEval] at hEv
  cases Option.some.inj hEv
  exact hRest

theorem wpOps_cons_immShift1_erased {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {id : RawId} {eff : RawEffect} {timing : RawTiming}
    {q op : Bool} {immh : BitVec 4} {immb : BitVec 3} {opc : BitVec 5}
    {v1 : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {P : SepProp} {vn res : BitVec 128}
    (hId : id = (SimdRawKey.immShift q op immh immb opc).toRawId)
    (hTab : arm64RawTable id = some (eff, timing, [.v128]))
    (hNoRd : simdImmShiftReadsRd q op opc = false)
    (hIns : envGetList env [v1] = [.v128 vn])
    (hEval : ProofLib.Arm64.V4.evalSimdImmShiftVal q op immh immb opc 0#128 vn = some res)
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.v128 res :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.isaRaw id [v1] :: rest) env k := by
  refine wpOps_cons_isaRaw_erased hTab ?_
  intro outs hRel _
  rw [hId, arm64RawRel_immShift] at hRel
  rcases hRel with ⟨_, hBody⟩
  simp only [hNoRd, Bool.false_eq_true, ↓reduceIte] at hBody
  rcases hBody with ⟨vn', res', hEq, hEv, rfl⟩
  rw [hIns] at hEq
  cases hEq
  rw [hEval] at hEv
  cases Option.some.inj hEv
  exact hRest

theorem wpOps_cons_permute2_erased {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {id : RawId} {eff : RawEffect} {timing : RawTiming}
    {q : Bool} {size : BitVec 2} {opcode : BitVec 3}
    {v1 v2 : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {P : SepProp} {vn vm : BitVec 128}
    (hId : id = (SimdRawKey.permute q size opcode).toRawId)
    (hTab : arm64RawTable id = some (eff, timing, [.v128]))
    (hIns : envGetList env [v1, v2] = [.v128 vn, .v128 vm])
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.v128 (AtomSep.evalSimdPermuteVal q size opcode vn vm) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.isaRaw id [v1, v2] :: rest) env k := by
  refine wpOps_cons_isaRaw_erased hTab ?_
  intro outs hRel _
  rw [hId, arm64RawRel_permute] at hRel
  rcases hRel with ⟨_, vn', vm', hEq, rfl⟩
  rw [hIns] at hEq
  cases hEq
  exact hRest

theorem wpOps_cons_dup1_2d_erased {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {v : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {P : SepProp}
    (hIns : envGetList env [v] = [.int .w64 1#64])
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.v128 0x00000000000000010000000000000001#128 :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.isaRaw 5249 [v] :: rest) env k := by
  refine wpOps_cons_isaRaw_erased (eff := .pureDet) (timing := .ditSafe) (retTys := [.v128]) rfl ?_
  intro outs hRel _
  have h5249_id : (5249 : RawId) = (SimdRawKey.insDup true false 8#5 1#4).toRawId := by decide
  rw [h5249_id, arm64RawRel_insDup] at hRel
  simp only [hIns, show simdInsDupEsize 8#5 = 64 by rfl,
    show simdInsDupKind? true false 8#5 1#4 = some .dupGpr by rfl,
    AtomSep.mapSimdLanes_true_64] at hRel
  rcases hRel with ⟨xn, hEq, rfl⟩
  cases hEq
  have hdup1 : ((List.range 2).foldl (fun acc j => acc ||| ((((BitVec.zeroExtend 128 1#64 &&& ((1#128 <<< 64) - 1#128)) &&& 0xffffffffffffffff#128) <<< (j * 64)))) 0#128) =
      0x00000000000000010000000000000001#128 := by decide
  rw [hdup1]
  exact hRest

/-! ## 6. Slice Decoding & Bit-Mask Bridges -/

theorem word64OfBytesLE_readSlice {bs : List (BitVec 8)} {off len k : Nat}
    (hk : k + 8 ≤ len) (hbnd : off + len ≤ bs.length) :
    word64OfBytesLE (readSlice bs off len) k = word64OfBytesLE bs (off + k) := by
  have h1 : leBytes64 (word64OfBytesLE (readSlice bs off len) k) =
      leBytes64 (word64OfBytesLE bs (off + k)) := by
    rw [leBytes64_word64OfBytesLE (by simp [readSlice]; omega),
        leBytes64_word64OfBytesLE (by omega)]
    unfold readSlice
    rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)]
  have := congrArg (fun xs => word64OfBytesLE xs 0) h1
  simpa using this

theorem word128OfBytesLE_readSlice {bs : List (BitVec 8)} {off len k : Nat}
    (hk : k + 16 ≤ len) (hbnd : off + len ≤ bs.length) :
    word128OfBytesLE (readSlice bs off len) k = word128OfBytesLE bs (off + k) := by
  have h1 : leBytes128 (word128OfBytesLE (readSlice bs off len) k) =
      leBytes128 (word128OfBytesLE bs (off + k)) := by
    rw [leBytes128_word128OfBytesLE (by simp [readSlice]; omega),
        leBytes128_word128OfBytesLE (by omega)]
    unfold readSlice
    rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)]
  have := congrArg (fun xs => word128OfBytesLE xs 0) h1
  simpa using this

theorem getD_readSlice_zero {bs : List (BitVec 8)} {off len : Nat}
    (hlen : 1 ≤ len) (hbnd : off + len ≤ bs.length) :
    (readSlice bs off len).getD 0 0#8 = bs[off]'(by omega) := by
  have hlt : 0 < (readSlice bs off len).length := by simp [readSlice]; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  simp [readSlice, List.getElem_take, List.getElem_drop]

abbrev swarConst128 : BitVec 128 := 0x01010101010101010101010101010101#128

theorem headD_take1_drop {bs : List (BitVec 8)} {off : Nat} (hoff : off < bs.length) :
    (List.take 1 (List.drop off bs)).headD 0#8 = bs[off]'hoff := by
  have h1 : List.take 1 (List.drop off bs) = [bs[off]'hoff] := readSlice_one_getElem hoff
  rw [h1]; rfl

theorem word128OfBytesLE_take16_take32 {bs : List (BitVec 8)} {off : Nat}
    (hbnd : off + 32 ≤ bs.length) :
    word128OfBytesLE ((List.take 32 (List.drop off bs)).take 16) 0 = word128OfBytesLE bs off := by
  rw [List.take_take, Nat.min_eq_left (by omega)]
  simpa [readSlice] using
    word128OfBytesLE_readSlice (bs := bs) (off := off) (len := 16) (k := 0) (by omega) (by omega)

theorem word128OfBytesLE_drop16_take32 {bs : List (BitVec 8)} {off : Nat}
    (hbnd : off + 32 ≤ bs.length) :
    word128OfBytesLE ((List.take 32 (List.drop off bs)).drop 16) 0 =
      word128OfBytesLE bs (off + 16) := by
  rw [List.drop_take, List.drop_drop, show (32 - 16 : Nat) = 16 by rfl]
  simpa [readSlice] using
    word128OfBytesLE_readSlice (bs := bs) (off := off + 16) (len := 16) (k := 0)
      (by omega) (by omega)

theorem countUtf8Chars_readSlice_succ_bv {bs : List (BitVec 8)} {off k : Nat}
    (hk : off + k < bs.length) :
    BitVec.ofNat 64 (countUtf8Chars (readSlice bs off k)) +
      BitVec.ofNat 64 (if isUtf8LeadingByte (bs[off + k]'hk) then 1 else 0) =
    BitVec.ofNat 64 (countUtf8Chars (readSlice bs off (k + 1))) := by
  rw [countUtf8Chars_readSlice_succ hk]
  simp [BitVec.ofNat_add]

theorem bv64_and_fc_of_le_192 {n : Nat} (hn : n ≤ 192) :
    BitVec.ofNat 64 n &&& 0xfc#64 = BitVec.ofNat 64 (4 * (n / 4)) := by
  have hsh : BitVec.ofNat 64 (4 * (n / 4)) = (BitVec.ofNat 64 n >>> 2) <<< 2 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      BitVec.toNat_ofNat]
    omega
  rw [hsh]
  have hle : BitVec.ofNat 64 n ≤ 192#64 := by
    rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat]; omega
  generalize BitVec.ofNat 64 n = x at hle ⊢
  bv_solve

theorem bv64_and_7e0_8mul_of_le_192 {n : Nat} (hn : n ≤ 192) :
    BitVec.ofNat 64 (8 * n) &&& 0x7e0#64 = BitVec.ofNat 64 (32 * (n / 4)) := by
  have hsh : BitVec.ofNat 64 (32 * (n / 4)) = (BitVec.ofNat 64 (8 * n) >>> 5) <<< 5 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      BitVec.toNat_ofNat]
    omega
  rw [hsh]
  have hle : BitVec.ofNat 64 (8 * n) ≤ 1536#64 := by
    rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat]; omega
  generalize BitVec.ofNat 64 (8 * n) = x at hle ⊢
  bv_solve

theorem bv64_and_3_of_le_192 {n : Nat} (hn : n ≤ 192) :
    BitVec.ofNat 64 n &&& 3#64 = BitVec.ofNat 64 (n % 4) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  have h3 : (3#64 : BitVec 64).toNat = 2 ^ 2 - 1 := by decide
  rw [h3, Nat.and_two_pow_sub_one_eq_mod]
  simp only [BitVec.toNat_ofNat]
  omega

theorem bv64_and_not3_of_le_48 {n : Nat} (hn : n ≤ 48) :
    BitVec.ofNat 64 n &&& 0xffffffffffffffc#64 = BitVec.ofNat 64 (4 * (n / 4)) := by
  have hsh : BitVec.ofNat 64 (4 * (n / 4)) = (BitVec.ofNat 64 n >>> 2) <<< 2 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      BitVec.toNat_ofNat]
    omega
  rw [hsh]
  have hle : BitVec.ofNat 64 n ≤ 48#64 := by
    rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat]; omega
  generalize BitVec.ofNat 64 n = x at hle ⊢
  bv_solve

end VerifiedLibraries.RustStd.Str.DoCountCharsBase

end
