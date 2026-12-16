/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.ISA.Eval
public import ProofLib.Core.V4.Core.IR
public import CaseStudies.Hashbrown.Proofs.Pure.ControlGroup
import ProofLib.Core.V4.Core.Eval

/-!
# V4 NEON & Bitmask Bridges (`CaseStudies.Hashbrown.Proofs.V4.V4Simd`)

Pure rewrite lemmas connecting ProofLib V4's ISA raw-island SIMD results (`Arm64.zipSimdLanes`,
`Arm64.mapSimdLanes`, `UMAXV`, `ORR.8B`) and V4 L2 bitops (`bvRbit`, `bvClz`) directly to
`CaseStudies.Hashbrown.Pure.ControlGroup` (`expandByteMask`, `expandHighBitMask`, `packMask8`,
`byteLane64`, `lowestSetBit8`, `clz8`, `rehashCtrlByte`).
-/

set_option autoImplicit false

public section

namespace CaseStudies.Hashbrown.Proofs.V4

open CaseStudies.Hashbrown

open Arm64 ProofLib.V4 CaseStudies.Hashbrown.Pure

/-! ## 1. `Arm64` SIMD Helpers ↔ `Pure.ControlGroup` -/

theorem arm64_mapSimdLanes_eq_pure (q : Bool) (esize : Nat) (v : BitVec 128)
    (f : BitVec 128 → BitVec 128) :
    Arm64.mapSimdLanes q esize v f = pureMapSimdLanes q esize v f :=
  rfl

theorem arm64_zipSimdLanes_eq_pure (q : Bool) (esize : Nat) (vn vm : BitVec 128)
    (f : BitVec 128 → BitVec 128 → BitVec 128) :
    Arm64.zipSimdLanes q esize vn vm f = pureZipSimdLanes q esize vn vm f :=
  rfl

/-- `DUP Vd.8B, Wn` produces the exact pure 8-lane broadcast of `xn.truncate 8`. -/
theorem v4_dup8BGpr_eq (xn : BitVec 64) :
    Arm64.mapSimdLanes false 8 0#128 (fun _ => (xn.zeroExtend 128) &&& 0xff#128) =
      pureMapSimdLanes false 8 0#128 (fun _ => (xn.truncate 8).zeroExtend 128) := by
  have hArg : (xn.zeroExtend 128) &&& 0xff#128 = (xn.truncate 8).zeroExtend 128 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, BitVec.zeroExtend_eq_setWidth, BitVec.zeroExtend_eq_setWidth,
        BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth,
        BitVec.getLsbD_setWidth]
    by_cases h8 : i < 8
    · have hff : (0xff#128).getLsbD i = true := by
        have heq : (0xff#128 : BitVec 128) = (BitVec.allOnes 8).setWidth 128 := rfl
        rw [heq, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]; simp [hi, h8]
      simp [hi, h8, hff]
    · have hff : (0xff#128).getLsbD i = false := by
        have heq : (0xff#128 : BitVec 128) = (BitVec.allOnes 8).setWidth 128 := rfl
        rw [heq, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]; simp [h8]
      simp [h8, hff]
  simp only [arm64_mapSimdLanes_eq_pure, hArg]

/-- `CMEQ Vd.8B, Vn.8B, DUP(xn)` produces `expandByteMask` of lane equality with `xn.truncate 8`. -/
theorem v4_cmeq8B_dup8BGpr_eq (w xn : BitVec 64) :
    Arm64.zipSimdLanes false 8 (w.zeroExtend 128)
      (Arm64.mapSimdLanes false 8 0#128 (fun _ => (xn.zeroExtend 128) &&& 0xff#128))
      (fun x y => if x == y then 0xff#128 else 0#128) =
      (expandByteMask (packMask8 (fun i => byteLane64 w i == xn.truncate 8))).zeroExtend 128 := by
  rw [v4_dup8BGpr_eq, arm64_zipSimdLanes_eq_pure]
  exact cmeq_dup8b_eq_expandByteMask w (xn.truncate 8)

/-- `CMEQ Vd.8B, Vn.8B, Vm.8B` against any 128-bit vector whose low 64 bits are all `0xff`
    (e.g. `MOVI Vm.2D, #0xffffffffffffffff` or `MOVI Vm.8B, #0xff`). -/
theorem v4_cmeq8B_allFF_eq (w : BitVec 64) (allFF : BitVec 128)
    (hAll : allFF.truncate 64 = 0xffffffffffffffff#64) :
    Arm64.zipSimdLanes false 8 (w.zeroExtend 128) allFF
      (fun x y => if x == y then 0xff#128 else 0#128) =
      (expandByteMask (packMask8 (fun i => byteLane64 w i == TAG_EMPTY))).zeroExtend 128 := by
  rw [arm64_zipSimdLanes_eq_pure]
  exact cmeq_allOnes8b_eq_expandByteMask w allFF hAll

/-- `CMLT Vd.8B, Vn.8B, #0` equals `Pure.pureCmltZero8b` (`expandByteMask` of lane sign bits). -/
theorem v4_cmltZero8B_eq_pure (vn : BitVec 128) :
    Arm64.mapSimdLanes false 8 vn (fun a => if a.getLsbD 7 then 0xff#128 else 0#128) =
      pureCmltZero8b vn :=
  rfl

theorem v4_cmltZero8B_eq_expandByteMask (w : BitVec 64) :
    Arm64.mapSimdLanes false 8 (w.zeroExtend 128)
      (fun a => if a.getLsbD 7 then 0xff#128 else 0#128) =
      (expandByteMask (packMask8 (fun i => (byteLane64 w i).getLsbD 7))).zeroExtend 128 := by
  rw [v4_cmltZero8B_eq_pure, pureCmltZero8b_eq_expandByteMask, truncate64_zeroExtend128]

/-- `CMGE Vd.8B, Vn.8B, #0` equals `Pure.pureCmgeZero8b` (`expandByteMask` of clear sign bits). -/
theorem v4_cmgeZero8B_eq_pure (vn : BitVec 128) :
    Arm64.mapSimdLanes false 8 vn (fun a => if !a.getLsbD 7 then 0xff#128 else 0#128) =
      pureCmgeZero8b vn :=
  rfl

theorem v4_cmgeZero8B_eq_expandByteMask (w : BitVec 64) :
    Arm64.mapSimdLanes false 8 (w.zeroExtend 128)
      (fun a => if !a.getLsbD 7 then 0xff#128 else 0#128) =
      (expandByteMask (packMask8 (fun i => !(byteLane64 w i).getLsbD 7))).zeroExtend 128 := by
  rw [v4_cmgeZero8B_eq_pure, pureCmgeZero8b_eq_expandByteMask, truncate64_zeroExtend128]

/-- `UMAXV Bd, Vn.8B` equals `Pure.pureUmaxv8b`. -/
theorem v4_umaxv8B_eq_pure (vn : BitVec 128) :
    (Id.run do
      let mut cur : BitVec 128 := 0#128
      for i in [0:8] do
        let lane := (vn >>> (i * 8)) &&& 0xff#128
        if BitVec.ult cur lane then
          cur := lane
      return cur) = pureUmaxv8b vn :=
  rfl

theorem v4_umaxv8B_expandByteMask_fmovW_bit0 (m8 : BitVec 8) :
    (((pureUmaxv8b ((expandByteMask m8).zeroExtend 128)).truncate 32).zeroExtend 64).getLsbD 0 =
      (m8 != 0#8) := by
  rw [pureUmaxv8b_expandByteMask]
  cases hm : (m8 == 0#8) with
  | true =>
    have h0 : m8 = 0#8 := eq_of_beq hm
    subst h0; decide
  | false =>
    simp [bne, hm]

theorem v4_umaxv8B_expandByteMask_fmovW_and1 (m8 : BitVec 8) :
    (((pureUmaxv8b ((expandByteMask m8).zeroExtend 128)).truncate 32).zeroExtend 64) &&& 1#64 =
      if m8 = 0#8 then 0#64 else 1#64 := by
  rw [pureUmaxv8b_expandByteMask]
  by_cases h : m8 = 0#8
  · subst h; decide
  · have hb : (m8 == 0#8) = false := beq_false_of_ne h
    simp only [hb, Bool.false_eq_true, ↓reduceIte, h]; decide

/-- `ORR Vd.8B, Vn.8B, Vm.8B` truncated to 64 bits is bitwise OR of the low 64 bits. -/
@[simp] theorem v4_orr8B_truncate64 (a b : BitVec 128) :
    ((((a ||| b).truncate 64).zeroExtend 128).truncate 64) = a.truncate 64 ||| b.truncate 64 := by
  rw [truncate64_zeroExtend128]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.truncate_eq_setWidth, hi]

/-! ## 2. V4 L2 `bvClz` / `bvRbit` ↔ `Pure.ControlGroup` -/

private theorem bvClz_go_eq_clz64_loop (v : BitVec 64) (k : Nat) :
    bvClz.go v k = clz64.loop v k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [bvClz.go, clz64.loop, ih]

theorem bvClz_eq_clz64 (v : BitVec 64) : bvClz v = clz64 v :=
  bvClz_go_eq_clz64_loop v 64

private theorem rbit64_loop_getLsbD (bv : BitVec 64) (s n : Nat) (acc : BitVec 64)
    (hsn : s + n ≤ 64) {i : Nat} (hi : i < 64) :
    (Id.run (forIn (List.range' s n 1) acc (fun k a =>
      if bv.getLsbD k then
        Pure.pure (ForInStep.yield (a ||| (BitVec.ofNat 64 1 <<< (64 - 1 - k))))
      else
        Pure.pure (ForInStep.yield a)))).getLsbD i =
      (acc.getLsbD i || (decide (s ≤ 63 - i ∧ 63 - i < s + n) && bv.getLsbD (63 - i))) := by
  induction n generalizing s acc with
  | zero =>
    simp only [List.range'_zero, List.forIn_nil, Id.run, pure, Pure.pure]
    have hnot : ¬ (s ≤ 63 - i ∧ 63 - i < s + 0) := by omega
    rw [decide_eq_false hnot]; simp
  | succ n ih =>
    rw [List.range'_succ]
    have hbit : ((BitVec.ofNat 64 1 <<< (64 - 1 - s)).getLsbD i) = decide (63 - i = s) := by
      rw [BitVec.getLsbD_shiftLeft]
      by_cases hlt : i < 63 - s
      · have hne : 63 - i ≠ s := by omega
        simp [hi, hlt, hne]
      · by_cases heq : 63 - i = s
        · have hsub : i - (63 - s) = 0 := by omega
          simp [hi, hlt, heq, hsub]
        · have hne0 : i - (63 - s) ≠ 0 := by omega
          have h0 : (BitVec.ofNat 64 1).getLsbD (i - (63 - s)) = false := by
            rw [BitVec.getLsbD_ofNat]
            have ht : Nat.testBit 1 (i - (63 - s)) = false :=
              Bool.eq_false_iff.mpr fun h => hne0 (Nat.testBit_one_eq_true_iff_self_eq_zero.mp h)
            simp [ht]
          simp [hi, hlt, heq, h0]
    cases hbv : bv.getLsbD s with
    | false =>
      have hstep : Id.run (forIn (s :: List.range' (s + 1) n 1) acc (fun k a =>
          if bv.getLsbD k then
            Pure.pure (ForInStep.yield (a ||| (BitVec.ofNat 64 1 <<< (64 - 1 - k))))
          else
            Pure.pure (ForInStep.yield a))) =
          Id.run (forIn (List.range' (s + 1) n 1) acc (fun k a =>
          if bv.getLsbD k then
            Pure.pure (ForInStep.yield (a ||| (BitVec.ofNat 64 1 <<< (64 - 1 - k))))
          else
            Pure.pure (ForInStep.yield a))) := by
        simp only [List.forIn_cons, hbv, Bool.false_eq_true, ↓reduceIte, Id.run, pure, Pure.pure, bind, Bind.bind]
      rw [hstep, ih (s + 1) acc (by omega)]
      by_cases heq : 63 - i = s
      · simp [heq, hbv]
      · have hiff : (s + 1 ≤ 63 - i ∧ 63 - i < s + 1 + n) ↔ (s ≤ 63 - i ∧ 63 - i < s + (n + 1)) := by omega
        simp [hiff]
    | true =>
      have hstep : Id.run (forIn (s :: List.range' (s + 1) n 1) acc (fun k a =>
          if bv.getLsbD k then
            Pure.pure (ForInStep.yield (a ||| (BitVec.ofNat 64 1 <<< (64 - 1 - k))))
          else
            Pure.pure (ForInStep.yield a))) =
          Id.run (forIn (List.range' (s + 1) n 1) (acc ||| (BitVec.ofNat 64 1 <<< (64 - 1 - s))) (fun k a =>
          if bv.getLsbD k then
            Pure.pure (ForInStep.yield (a ||| (BitVec.ofNat 64 1 <<< (64 - 1 - k))))
          else
            Pure.pure (ForInStep.yield a))) := by
        simp only [List.forIn_cons, hbv, ↓reduceIte, Id.run, pure, Pure.pure, bind, Bind.bind]
      rw [hstep, ih (s + 1) _ (by omega), BitVec.getLsbD_or, hbit]
      by_cases heq : 63 - i = s
      · simp [heq, hbv]
      · have hiff : (s + 1 ≤ 63 - i ∧ 63 - i < s + 1 + n) ↔ (s ≤ 63 - i ∧ 63 - i < s + (n + 1)) := by omega
        simp [heq, hiff]

theorem bvRbit_eq_rbit64 (v : BitVec 64) : bvRbit v = rbit64 v := by
  have hr : rbit64 v =
      Id.run (forIn (List.range' 0 64 1) 0#64 (fun k a =>
        if v.getLsbD k then
          Pure.pure (ForInStep.yield (a ||| (BitVec.ofNat 64 1 <<< (64 - 1 - k))))
        else
          Pure.pure (ForInStep.yield a))) := by
    unfold rbit64
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', bind_pure]
    rfl
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [bvRbit_getLsbD v hi, hr, rbit64_loop_getLsbD v 0 64 0#64 (by omega) hi]
  have h1 : 0 ≤ 63 - i ∧ 63 - i < 0 + 64 := by omega
  simp [h1]

@[simp] theorem bvClz_bvRbit_expandHighBitMask_shr3 (m8 : BitVec 8) :
    (BitVec.ofNat 64 (bvClz (bvRbit (expandHighBitMask m8)))) >>> 3 =
      BitVec.ofNat 64 (lowestSetBit8 m8) := by
  rw [bvRbit_eq_rbit64, bvClz_eq_clz64, clz64_rbit64_expandHighBitMask_shr3]

@[simp] theorem bvClz_bvRbit_expandByteMask_shr3 (m8 : BitVec 8) :
    (BitVec.ofNat 64 (bvClz (bvRbit (expandByteMask m8)))) >>> 3 =
      BitVec.ofNat 64 (lowestSetBit8 m8) := by
  rw [bvRbit_eq_rbit64, bvClz_eq_clz64, clz64_rbit64_expandByteMask_shr3]

@[simp] theorem bvClz_expandByteMask_shr3 (m8 : BitVec 8) :
    (BitVec.ofNat 64 (bvClz (expandByteMask m8))) >>> 3 =
      BitVec.ofNat 64 (clz8 m8) := by
  rw [bvClz_eq_clz64, clz64_expandByteMask_shr3]

/-- Combined bitmask-iteration spec matching the `RBIT; CLZ; LSR #3` + `(m - 1) & m` loop in
    `contains_key`, `get`, `remove`, and `insert`. -/
theorem v4_rbit_clz_lsr3_msbMask_spec (m8 : BitVec 8) (hne : m8 ≠ 0#8) :
    let mask := expandByteMask m8 &&& BITMASK_MASK
    let lane := lowestSetBit8 m8
    let m8' := (m8 - 1#8) &&& m8
    lane < 8 ∧
    (BitVec.ofNat 64 (bvClz (bvRbit mask))) >>> 3 = BitVec.ofNat 64 lane ∧
    m8.getLsbD lane = true ∧
    (∀ j, j < lane → m8.getLsbD j = false) ∧
    (mask - 1#64) &&& mask = expandByteMask m8' &&& BITMASK_MASK ∧
    m8'.toNat < m8.toNat ∧
    (∀ i, i < 8 → m8'.getLsbD i = (decide (i ≠ lane) && m8.getLsbD i)) := by
  have hLo := lowestSetBit8_spec hne
  have hClr := clearLowest8_spec hne
  refine ⟨hLo.1, ?_, hLo.2.1, hLo.2.2, ?_, hClr.1, hClr.2⟩
  · simp only [expandByteMask_and_bitmask, bvClz_bvRbit_expandHighBitMask_shr3]
  · simp only [expandByteMask_and_bitmask, clearLowest_expandHighBitMask]

end CaseStudies.Hashbrown.Proofs.V4

end -- public section
