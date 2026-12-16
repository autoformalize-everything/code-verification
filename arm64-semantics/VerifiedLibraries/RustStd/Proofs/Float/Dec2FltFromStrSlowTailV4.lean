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
public import VerifiedLibraries.RustStd.Proofs.Pure.Float.Dec2FltDecimal
public import VerifiedLibraries.RustStd.Proofs.Pure.Float.Dec2FltDecimalSound
public import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltBase
public import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltFromStrV4
public import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltFromStrV4Ops
public import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltV4
import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltV4Ops

/-!
# V4 WP for `f64::from_str` Slow-Path Tail (`B58`–`B69`, `B72`–`B83`)

Verifies:
1. Inlined `DecimalSeq::round` loop (`B65`–`B69`) and tie-to-even tail (`B72`–`B81`).
2. Overflow carry retry (`B82`–`B83`) and `left_shift 53` dispatch (`B61`–`B64`).
3. Subnormal right-shift Loop 3 (`B58`–`B60`, refining `decToF64Loop3`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.RustStd.Pure.Float
open VerifiedLibraries.RustStd.Pure.Float.Dec2Flt

/-! ## 1. Pure Helpers -/

private theorem range_foldl_succ (dp : Nat) (f : Nat → Nat → Nat) (init : Nat) :
    (List.range (dp + 1)).foldl f init = f ((List.range dp).foldl f init) dp := by
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem round_intVal_bound (ds : PureDecSeq) (hwf : ds.WF) :
    ∀ k, (List.range k).foldl (fun acc i => acc * 10 + ds.digits.getD i 0) 0 < 10 ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [range_foldl_succ]
    have hd : ds.digits.getD k 0 < 10 := by
      by_cases hk : k < ds.digits.length
      · have hmem : ds.digits[k]'hk ∈ ds.digits := List.getElem_mem ..
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
        exact hwf.lt10 _ hmem
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
        decide
    rw [Nat.pow_succ]; omega

private theorem pureDecimalRound_of_le18 (ds : PureDecSeq)
    (hne : ds.digits.isEmpty = false) (hmsb : ds.dp.msb = false) (hdp_le : ds.dp.toNat ≤ 18) :
    pureDecimalRound ds =
      if ds.digits.length ≤ ds.dp.toNat then
        BitVec.ofNat 64 ((List.range ds.dp.toNat).foldl (fun acc i => acc * 10 + ds.digits.getD i 0) 0)
      else
        BitVec.ofNat 64
          (if (if ds.dp.toNat + 1 == ds.digits.length && ds.digits.getD ds.dp.toNat 0 == 5 then
                 ds.truncated || (decide (ds.dp.toNat > 0) && (ds.digits.getD (ds.dp.toNat - 1) 0 % 2 == 1))
               else
                 decide (ds.digits.getD ds.dp.toNat 0 > 4)) = true then
             (List.range ds.dp.toNat).foldl (fun acc i => acc * 10 + ds.digits.getD i 0) 0 + 1
           else
             (List.range ds.dp.toNat).foldl (fun acc i => acc * 10 + ds.digits.getD i 0) 0) := by
  unfold pureDecimalRound
  have hnot_gt : ¬(ds.dp.toNat > 18) := by omega
  simp only [hne, hmsb, Bool.false_eq_true, ↓reduceIte, hnot_gt]

private theorem buf_getD_digit {buf : List (BitVec 8)} {digits : List Nat} {i : Nat}
    (hbuf_take : buf.take digits.length = digits.map (BitVec.ofNat 8))
    (hlt : i < digits.length) :
    buf.getD i 0#8 = BitVec.ofNat 8 (digits.getD i 0) := by
  have h1 : (buf.take digits.length)[i]? = (digits.map (BitVec.ofNat 8))[i]? := by rw [hbuf_take]
  rw [List.getElem?_take_of_lt hlt, List.getElem?_map] at h1
  have hlen_buf : i < buf.length := by
    have ht := congrArg List.length hbuf_take
    simp only [List.length_take, List.length_map] at ht
    omega
  rw [List.getElem?_eq_getElem hlen_buf, List.getElem?_eq_getElem hlt, Option.map_some,
      Option.some.injEq] at h1
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen_buf, Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some, h1]

private theorem trunc32_zext64 (x : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 x) = x := by
  ext i hi; simp [BitVec.truncate_eq_setWidth, BitVec.zeroExtend]

private theorem bv32_addS_xor_slt (x y : BitVec 32)
    (hlo : -2147483648 ≤ x.toInt + y.toInt) (hhi : x.toInt + y.toInt < 2147483648) :
    (BitVec.slt (x + y) 0#32 !=
      decide (x.toInt + y.toInt < -2147483648 ∨ 2147483648 ≤ x.toInt + y.toInt)) =
    decide (x.toInt + y.toInt < 0) := by
  have hno : ¬(x.toInt + y.toInt < -2147483648 ∨ 2147483648 ≤ x.toInt + y.toInt) := by omega
  simp only [hno, decide_false, Bool.bne_false]
  rw [BitVec.slt_eq_decide, BitVec.toInt_add, show (0#32 : BitVec 32).toInt = 0 from rfl,
      show (2 ^ 32 : Nat) = 4294967296 from rfl, Int.bmod_eq_of_le (by omega) (by omega)]

private theorem bv64_mul10_shift (m : Nat) (hm : 10 * m < 2 ^ 64) :
    (BitVec.ofNat 64 m + (BitVec.ofNat 64 m <<< ((2#64 : BitVec 64).toNat % 64))) <<<
      ((1#64 : BitVec 64).toNat % 64) = BitVec.ofNat 64 (m * 10) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
      show (2#64 : BitVec 64).toNat % 64 = 2 from rfl,
      show (1#64 : BitVec 64).toNat % 64 = 1 from rfl,
      Nat.mod_eq_of_lt (by omega : m < 2 ^ 64), Nat.shiftLeft_eq, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega : m * 2 ^ 2 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : m + m * 2 ^ 2 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (m + m * 2 ^ 2) * 2 ^ 1 < 2 ^ 64),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : m * 10 < 2 ^ 64)]
  omega

private theorem bv64_and_sign32_ne0 (dp : BitVec 32) :
    ((BitVec.zeroExtend 64 dp &&& 0x80000000#64) != 0#64) = dp.msb := by
  rw [BitVec.msb_eq_getLsbD_last]
  have hbit : (BitVec.zeroExtend 64 dp &&& 0x80000000#64) =
      if dp.getLsbD 31 then 0x80000000#64 else 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases h31 : i = 31
    · subst h31
      simp only [BitVec.getLsbD_and, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth,
        show (31 : Nat) < 64 by decide, decide_true, Bool.true_and,
        show (0x80000000#64 : BitVec 64).getLsbD 31 = true by decide, Bool.and_true]
      cases dp.getLsbD 31 <;> decide
    · have hm : (0x80000000#64 : BitVec 64).getLsbD i = false := by
        have h : ∀ j : Fin 64, j.val ≠ 31 → (0x80000000#64 : BitVec 64).getLsbD j.val = false := by decide
        exact h ⟨i, hi⟩ h31
      rw [BitVec.getLsbD_and, hm, Bool.and_false]
      cases dp.getLsbD 31
      · simp
      · simp [hm]
  rw [hbit]
  cases dp.getLsbD 31 <;> decide

private theorem ffs_pack_bits_eq (m : BitVec 64) (exp2 : BitVec 32) :
    let biased : BitVec 32 := (if (m >>> 52 == 0#64) then 1022#32 else 1023#32) + exp2
    let biased' : BitVec 32 := (if (m >>> 52 != 0#64) then 1023#32 else 1022#32) + exp2
    ((m &&& 0x000fffffffffffff#64) ||| (BitVec.zeroExtend 64 biased <<< 52)) =
    ((BitVec.zeroExtend 64 biased' <<< 52) ||| (m &&& 0xfffffffffffff#64)) := by
  dsimp only
  rw [BitVec.or_comm]
  have hcond : (if (m >>> 52 == 0#64) = true then 1022#32 else 1023#32) =
      (if (m >>> 52 != 0#64) = true then 1023#32 else 1022#32) := by
    by_cases h : m >>> 52 = 0#64 <;> simp [h]
  rw [hcond]

/-! ## 2. Block 82–83 WP (`right_shift 1`, `round`, carry overflow check) -/

/-- Expected unsigned binary64 bits starting from Block 61 given `(ds3, e3)`. -/
@[expose] def ffsFromBlk61Bits (ds3 : PureDecSeq) (e3 : BitVec 32) : BitVec 64 :=
  if (e3 + 1023#32).toInt > 2046 then f64PosInf
  else
    let ds4 := pureDecimalLeftShift ds3 53
    let m0 := pureDecimalRound ds4
    if (m0 >>> 53) != 0#64 then
      let ds5 := pureDecimalRightShift ds4 1
      let m1 := pureDecimalRound ds5
      if (e3 + 1024#32).toInt > 2046 then f64PosInf
      else
        let e4 := e3 + 1#32
        let mantLow := m1 &&& 0xfffffffffffff#64
        let bexp : BitVec 32 := (if (m1 >>> 52) != 0#64 then 1023#32 else 1022#32) + e4
        (BitVec.zeroExtend 64 bexp <<< 52) ||| mantLow
    else
      let mantLow := m0 &&& 0xfffffffffffff#64
      let bexp : BitVec 32 := (if (m0 >>> 52) != 0#64 then 1023#32 else 1022#32) + e3
      (BitVec.zeroExtend 64 bexp <<< 52) ||| mantLow

/-- Block 82 -> Block 37 / Block 83 -> Block 84: carry retry (`right_shift 1` + `round`). -/
private theorem ffs_blk82_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (hRightShift : ∀ ds sh, envCtx.calls 3 (ccId_gpr 2 0) (decRightShiftV4Spec (ab 0) ds sh))
    (hRound : ∀ ds, envCtx.calls 5 (ccId_gpr 1 1) (decRoundV4Spec (ab 0) ds))
    (outPtr : BitVec 64) (b0 : BitVec 8) (isNeg : Bool)
    (ds4 : PureDecSeq) (e3 : BitVec 32) (R : SepProp)
    (hisNeg : (BitVec.zeroExtend 32 b0 == 45#32) = isNeg)
    (hwf4 : ds4.WF)
    (hPost : ∀ dsFinal : PureDecSeq,
      let ds5 := pureDecimalRightShift ds4 1
      let m1 := pureDecimalRound ds5
      let rawBits :=
        if (e3 + 1024#32).toInt > 2046 then f64PosInf
        else
          let e4 := e3 + 1#32
          let mantLow := m1 &&& 0xfffffffffffff#64
          let bexp : BitVec 32 := (if (m1 >>> 52) != 0#64 then 1023#32 else 1022#32) + e4
          (BitVec.zeroExtend 64 bexp <<< 52) ||| mantLow
      let finalBits := if isNeg then PureFp.fpNeg64 rawBits else rawBits
      (ptsTo outPtr .full [0#8] ∗ ptsToUninit (outPtr + 1#64) 7 ∗
       ptsToU64 (outPtr + 8#64) .full finalBits ∗ DecimalSeqAt (ab 0) .full dsFinal ∗ R) ⊢ post []) :
    (ptsToUninit outPtr 16 ∗ DecimalSeqAt (ab 0) .full ds4 ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg f64FromStr_l2 ab post tailPost onExit 82
        [.int .w64 outPtr, .int .w64 (BitVec.zeroExtend 64 e3), .int .w64 (BitVec.zeroExtend 64 b0)] := by
  let ds5 := pureDecimalRightShift ds4 1
  let m1 := pureDecimalRound ds5
  refine wpBlockTerm_enter envCtx cfg f64FromStr_l2 ab post tailPost onExit 82 _ _ _ _ rfl _ ?_
  refine wpOps_skipPure_direct rfl ?_; v4_eval
  -- Call right_shift(ab 0, 1)
  refine Entails.trans ?_
    (wpOps_cons_call_erased envCtx cfg ab onExit 3 10 [2, 0] _ _ _
      (decRightShiftV4Spec (ab 0) ds4 1) (ptsToUninit outPtr 16 ∗ R) (hRightShift ds4 1) ?_)
  · dsimp only [decRightShiftV4Spec]; v4_eval
    refine Entails.trans (by sep_perm :
        _ ⊢ (emp ∗ DecimalSeqAt (ab 0) .full ds4) ∗ (ptsToUninit outPtr 16 ∗ R)) ?_
    exact sepConj_mono_left _ (sepConj_mono_left _
      (pure_intro ⟨by simp [BitVec.add_zero], Nat.le_refl 1, by decide, hwf4⟩))
  intro rets1
  dsimp only [decRightShiftV4Spec]
  refine Entails.trans (by sep_perm : _ ⊢ ⌜rets1 = []⌝ ∗ ⌜ds5.WF⌝ ∗ DecimalSeqAt (ab 0) .full ds5 ∗ (ptsToUninit outPtr 16 ∗ R)) ?_
  refine pure_sepConj_elim_left fun hrets1 => ?_; subst hrets1
  refine pure_sepConj_elim_left fun hwf5 => ?_
  refine wpOps_skipPure_direct rfl ?_; v4_eval
  -- Call round(ab 0)
  refine Entails.trans ?_
    (wpOps_cons_call_erased envCtx cfg ab onExit 5 6 [0] _ _ _
      (decRoundV4Spec (ab 0) ds5) (ptsToUninit outPtr 16 ∗ R) (hRound ds5) ?_)
  · dsimp only [decRoundV4Spec]; v4_eval
    refine Entails.trans (by sep_perm :
        _ ⊢ (emp ∗ DecimalSeqAt (ab 0) .full ds5) ∗ (ptsToUninit outPtr 16 ∗ R)) ?_
    exact sepConj_mono_left _ (sepConj_mono_left _
      (pure_intro ⟨by simp [BitVec.add_zero], hwf5⟩))
  intro rets2
  dsimp only [decRoundV4Spec]
  refine Entails.trans (by sep_perm : _ ⊢ ⌜rets2 = [.int .w64 m1]⌝ ∗ DecimalSeqAt (ab 0) .full ds5 ∗ (ptsToUninit outPtr 16 ∗ R)) ?_
  refine pure_sepConj_elim_left fun hrets2 => ?_; subst hrets2
  refine wpOps_skipPure_direct rfl ?_
  apply wpOps_nil_erased; apply wpTerm_condBr_erased
  v4_eval; simp only [List.cons_append, List.nil_append]; v4_eval
  rw [trunc32_zext64]
  have hsgt : BitVec.slt 0x000007fe#32 (e3 + 0x00000400#32) = decide ((e3 + 1024#32).toInt > 2046) := by
    rw [BitVec.slt_eq_decide]; rfl
  rw [hsgt]
  by_cases hovf : (e3 + 1024#32).toInt > 2046
  · simp only [hovf, decide_true, ↓reduceIte]
    refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit outPtr 16 ∗ (DecimalSeqAt (ab 0) .full ds5 ∗ R)) ?_
    refine ffs_blk37_wp envCtx cfg ab post tailPost onExit outPtr b0 isNeg
      (DecimalSeqAt (ab 0) .full ds5 ∗ R) hisNeg ?_
    have hp := hPost ds5
    dsimp only at hp ⊢
    simp only [hovf, ↓reduceIte] at hp
    rw [show (9218868437227405312#64 : BitVec 64) = f64PosInf from rfl]
    exact hp
  · simp only [hovf, decide_false, Bool.false_eq_true, ↓reduceIte]
    -- Block 83 -> Block 84
    refine wpBlockTerm_enter envCtx cfg f64FromStr_l2 ab post tailPost onExit 83 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
    rw [trunc32_zext64]
    refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit outPtr 16 ∗ (DecimalSeqAt (ab 0) .full ds5 ∗ R)) ?_
    refine ffs_blk84_wp envCtx cfg ab post tailPost onExit outPtr b0 m1 (e3 + 1#32) isNeg
      (DecimalSeqAt (ab 0) .full ds5 ∗ R) hisNeg ?_
    have hpack := ffs_pack_bits_eq m1 (e3 + 1#32)
    have hp := hPost ds5
    dsimp only at hpack hp ⊢
    simp only [hovf, ↓reduceIte] at hp
    rw [hpack]
    exact hp

/-! ## 3. Inlined `DecimalSeq::round` (`B65`–`B69`, `B72`–`B81`) & `B61`–`B64` -/

/-- Block 81 -> Block 84 or Block 82: check `(m >>> 53) == 0`. -/
private theorem ffs_blk81_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (hRightShift : ∀ ds sh, envCtx.calls 3 (ccId_gpr 2 0) (decRightShiftV4Spec (ab 0) ds sh))
    (hRound : ∀ ds, envCtx.calls 5 (ccId_gpr 1 1) (decRoundV4Spec (ab 0) ds))
    (outPtr : BitVec 64) (b0 : BitVec 8) (isNeg : Bool)
    (ds4 : PureDecSeq) (e3 : BitVec 32) (m0 : BitVec 64) (R : SepProp)
    (hisNeg : (BitVec.zeroExtend 32 b0 == 45#32) = isNeg)
    (hwf4 : ds4.WF) (hm0 : m0 = pureDecimalRound ds4) (he3_ok : ¬((e3 + 1023#32).toInt > 2046))
    (hPost : ∀ dsFinal : PureDecSeq,
      let rawBits :=
        if (pureDecimalRound ds4 >>> 53) != 0#64 then
          let ds5 := pureDecimalRightShift ds4 1
          let m1 := pureDecimalRound ds5
          if (e3 + 1024#32).toInt > 2046 then f64PosInf
          else
            let e4 := e3 + 1#32
            let mantLow := m1 &&& 0xfffffffffffff#64
            let bexp : BitVec 32 := (if (m1 >>> 52) != 0#64 then 1023#32 else 1022#32) + e4
            (BitVec.zeroExtend 64 bexp <<< 52) ||| mantLow
        else
          let mantLow := pureDecimalRound ds4 &&& 0xfffffffffffff#64
          let bexp : BitVec 32 := (if (pureDecimalRound ds4 >>> 52) != 0#64 then 1023#32 else 1022#32) + e3
          (BitVec.zeroExtend 64 bexp <<< 52) ||| mantLow
      let finalBits := if isNeg then PureFp.fpNeg64 rawBits else rawBits
      (ptsTo outPtr .full [0#8] ∗ ptsToUninit (outPtr + 1#64) 7 ∗
       ptsToU64 (outPtr + 8#64) .full finalBits ∗ DecimalSeqAt (ab 0) .full dsFinal ∗ R) ⊢ post []) :
    (ptsToUninit outPtr 16 ∗ DecimalSeqAt (ab 0) .full ds4 ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg f64FromStr_l2 ab post tailPost onExit 81
        [.int .w64 m0, .int .w64 outPtr, .int .w64 (BitVec.zeroExtend 64 e3),
         .int .w64 (BitVec.zeroExtend 64 b0)] := by
  have _ := he3_ok
  subst hm0
  refine wpBlockTerm_enter envCtx cfg f64FromStr_l2 ab post tailPost onExit 81 _ _ _ _ rfl _ ?_
  refine wpOps_skipPure_direct rfl ?_
  apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
  rw [show (0x35#64 : BitVec 64).toNat % 64 = 53 from rfl]
  by_cases hzero : pureDecimalRound ds4 >>> 53 = 0#64
  · simp only [hzero, beq_self_eq_true, ↓reduceIte]
    refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit outPtr 16 ∗ (DecimalSeqAt (ab 0) .full ds4 ∗ R)) ?_
    refine ffs_blk84_wp envCtx cfg ab post tailPost onExit outPtr b0 (pureDecimalRound ds4) e3 isNeg
      (DecimalSeqAt (ab 0) .full ds4 ∗ R) hisNeg ?_
    have hpack := ffs_pack_bits_eq (pureDecimalRound ds4) e3
    dsimp only at hpack
    have hp := hPost ds4
    dsimp only at hp
    have hnb : (pureDecimalRound ds4 >>> 53 != 0#64) = false := by
      rw [hzero]; rfl
    simp only [hnb, Bool.false_eq_true, ↓reduceIte] at hp
    dsimp only
    rw [hpack]
    exact hp
  · simp only [beq_false_of_ne hzero, Bool.false_eq_true, ↓reduceIte]
    refine ffs_blk82_wp envCtx cfg ab post tailPost onExit hRightShift hRound
      outPtr b0 isNeg ds4 e3 R hisNeg hwf4 ?_
    intro dsFinal
    have hp := hPost dsFinal
    dsimp only at hp
    have hb : (pureDecimalRound ds4 >>> 53 != 0#64) = true := bne_iff_ne.mpr hzero
    simp only [hb, ↓reduceIte] at hp
    exact hp

/-- Block 72–80: tie-to-even rounding tail of inlined `DecimalSeq::round`. -/
private theorem ffs_blk72_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (hRightShift : ∀ ds sh, envCtx.calls 3 (ccId_gpr 2 0) (decRightShiftV4Spec (ab 0) ds sh))
    (hRound : ∀ ds, envCtx.calls 5 (ccId_gpr 1 1) (decRoundV4Spec (ab 0) ds))
    (outPtr : BitVec 64) (b0 : BitVec 8) (isNeg : Bool)
    (ds4 : PureDecSeq) (e3 : BitVec 32) (buf padTail : List (BitVec 8)) (R : SepProp)
    (hisNeg : (BitVec.zeroExtend 32 b0 == 45#32) = isNeg)
    (hwf4 : ds4.WF) (hne4 : ds4.digits.isEmpty = false)
    (hmsb4 : ds4.dp.msb = false) (hdp_le : ds4.dp.toNat ≤ 18)
    (hbuf_len : buf.length = 768)
    (hbuf_take : buf.take ds4.digits.length = ds4.digits.map (BitVec.ofNat 8))
    (hpad_len : padTail.length = 3) (hva : (ab 0).toNat + 784 ≤ 2 ^ 64)
    (he3_ok : ¬((e3 + 1023#32).toInt > 2046))
    (hPost : ∀ dsFinal : PureDecSeq,
      let rawBits :=
        if (pureDecimalRound ds4 >>> 53) != 0#64 then
          let ds5 := pureDecimalRightShift ds4 1
          let m1 := pureDecimalRound ds5
          if (e3 + 1024#32).toInt > 2046 then f64PosInf
          else
            let e4 := e3 + 1#32
            let mantLow := m1 &&& 0xfffffffffffff#64
            let bexp : BitVec 32 := (if (m1 >>> 52) != 0#64 then 1023#32 else 1022#32) + e4
            (BitVec.zeroExtend 64 bexp <<< 52) ||| mantLow
        else
          let mantLow := pureDecimalRound ds4 &&& 0xfffffffffffff#64
          let bexp : BitVec 32 := (if (pureDecimalRound ds4 >>> 52) != 0#64 then 1023#32 else 1022#32) + e3
          (BitVec.zeroExtend 64 bexp <<< 52) ||| mantLow
      let finalBits := if isNeg then PureFp.fpNeg64 rawBits else rawBits
      (ptsTo outPtr .full [0#8] ∗ ptsToUninit (outPtr + 1#64) 7 ∗
       ptsToU64 (outPtr + 8#64) .full finalBits ∗ DecimalSeqAt (ab 0) .full dsFinal ∗ R) ⊢ post []) :
    let intVal := (List.range ds4.dp.toNat).foldl (fun acc i => acc * 10 + ds4.digits.getD i 0) 0
    (ptsToUninit outPtr 16 ∗
     ptsToU64 (ab 0) .full (BitVec.ofNat 64 ds4.digits.length) ∗
     ptsTo (ab 0 + 8#64) .full buf ∗
     ptsToU32 (ab 0 + 776#64) .full ds4.dp ∗
     ptsToU8 (ab 0 + 780#64) .full (if ds4.truncated then 1#8 else 0#8) ∗
     ptsTo (ab 0 + 781#64) .full padTail ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg f64FromStr_l2 ab post tailPost onExit 72
        [.int .w64 (BitVec.ofNat 64 intVal), .int .w64 (BitVec.zeroExtend 64 ds4.dp),
         .int .w64 (BitVec.ofNat 64 ds4.digits.length), .int .w64 outPtr,
         .int .w64 (BitVec.zeroExtend 64 e3), .int .w64 (ab 0 + 8#64),
         .int .w64 (BitVec.zeroExtend 64 b0)] := by
  intro intVal
  have hint_lt : intVal < 10 ^ 18 :=
    Nat.lt_of_lt_of_le (round_intVal_bound ds4 hwf4 ds4.dp.toNat)
      (Nat.pow_le_pow_right (by decide) hdp_le)
  have h1018 : (10 ^ 18 : Nat) + 1 < 2 ^ 64 := by decide
  have hPack :
      (ptsToU64 (ab 0) .full (BitVec.ofNat 64 ds4.digits.length) ∗
       ptsTo (ab 0 + 8#64) .full buf ∗
       ptsToU32 (ab 0 + 776#64) .full ds4.dp ∗
       ptsToU8 (ab 0 + 780#64) .full (if ds4.truncated then 1#8 else 0#8) ∗
       ptsTo (ab 0 + 781#64) .full padTail) ⊢ DecimalSeqAt (ab 0) .full ds4 := by
    rw [decimalSeqAt_def]
    refine Entails.trans ?_ (sepExists_intro _ buf)
    refine Entails.trans ?_ (sepExists_intro _ padTail)
    exact Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
      (sepConj_mono (pure_intro ⟨hwf4.len_le, hbuf_len, hbuf_take, hpad_len, hva⟩) (Entails.refl _))
  have hTo81 : ∀ m0 : BitVec 64, m0 = pureDecimalRound ds4 →
      (ptsToUninit outPtr 16 ∗
       ptsToU64 (ab 0) .full (BitVec.ofNat 64 ds4.digits.length) ∗
       ptsTo (ab 0 + 8#64) .full buf ∗
       ptsToU32 (ab 0 + 776#64) .full ds4.dp ∗
       ptsToU8 (ab 0 + 780#64) .full (if ds4.truncated then 1#8 else 0#8) ∗
       ptsTo (ab 0 + 781#64) .full padTail ∗ R) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg f64FromStr_l2 ab post tailPost onExit 81
          [.int .w64 m0, .int .w64 outPtr, .int .w64 (BitVec.zeroExtend 64 e3),
           .int .w64 (BitVec.zeroExtend 64 b0)] := by
    intro m0 hm0
    refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit outPtr 16 ∗
        (ptsToU64 (ab 0) .full (BitVec.ofNat 64 ds4.digits.length) ∗
         ptsTo (ab 0 + 8#64) .full buf ∗
         ptsToU32 (ab 0 + 776#64) .full ds4.dp ∗
         ptsToU8 (ab 0 + 780#64) .full (if ds4.truncated then 1#8 else 0#8) ∗
         ptsTo (ab 0 + 781#64) .full padTail) ∗ R) ?_
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hPack)) ?_
    exact ffs_blk81_wp envCtx cfg ab post tailPost onExit hRightShift hRound
      outPtr b0 isNeg ds4 e3 m0 R hisNeg hwf4 hm0 he3_ok hPost
  have hTo80 : BitVec.ofNat 64 (intVal + 1) = pureDecimalRound ds4 →
      (ptsToUninit outPtr 16 ∗
       ptsToU64 (ab 0) .full (BitVec.ofNat 64 ds4.digits.length) ∗
       ptsTo (ab 0 + 8#64) .full buf ∗
       ptsToU32 (ab 0 + 776#64) .full ds4.dp ∗
       ptsToU8 (ab 0 + 780#64) .full (if ds4.truncated then 1#8 else 0#8) ∗
       ptsTo (ab 0 + 781#64) .full padTail ∗ R) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg f64FromStr_l2 ab post tailPost onExit 80
          [.int .w64 (BitVec.ofNat 64 intVal), .int .w64 outPtr,
           .int .w64 (BitVec.zeroExtend 64 e3), .int .w64 (BitVec.zeroExtend 64 b0)] := by
    intro hm1
    refine wpBlockTerm_enter envCtx cfg f64FromStr_l2 ab post tailPost onExit 80 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
    rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
    exact hTo81 (BitVec.ofNat 64 (intVal + 1)) hm1
  have hdp64_toNat : (BitVec.zeroExtend 64 ds4.dp).toNat = ds4.dp.toNat := by
    rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth_of_le (by decide)]
  have hlen_lt : ds4.digits.length < 2 ^ 64 := Nat.lt_of_le_of_lt hwf4.len_le (by decide)
  have hround_eq := pureDecimalRound_of_le18 ds4 hne4 hmsb4 hdp_le
  -- Enter Block 72
  refine wpBlockTerm_enter envCtx cfg f64FromStr_l2 ab post tailPost onExit 72 _ _ _ _ rfl _ ?_
  refine wpOps_skipPure_direct rfl ?_
  apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
  have hule72 : BitVec.ule (BitVec.ofNat 64 ds4.digits.length) (BitVec.zeroExtend 64 ds4.dp) =
      decide (ds4.digits.length ≤ ds4.dp.toNat) := by
    rw [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen_lt, hdp64_toNat]
  rw [hule72]
  by_cases hle_dp : ds4.digits.length ≤ ds4.dp.toNat
  · simp only [hle_dp, decide_true, ↓reduceIte]
    exact hTo81 (BitVec.ofNat 64 intVal) (by rw [hround_eq]; simp [hle_dp, intVal])
  · simp only [hle_dp, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hdp_lt_len : ds4.dp.toNat < ds4.digits.length := by omega
    have hd_lt10 : ds4.digits.getD ds4.dp.toNat 0 < 10 := by
      have hmem : ds4.digits[ds4.dp.toNat]'hdp_lt_len ∈ ds4.digits := List.getElem_mem ..
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hdp_lt_len, Option.getD_some]
      exact hwf4.lt10 _ hmem
    -- Block 73: load buf[dp]
    refine wpBlockTerm_enter envCtx cfg f64FromStr_l2 ab post tailPost onExit 73 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_; v4_eval
    have hAddr73 : (ab 0 + 8#64) + BitVec.zeroExtend 64 ds4.dp =
        (ab 0 + 8#64) + BitVec.ofNat 64 ds4.dp.toNat := by
      congr 1; apply BitVec.eq_of_toNat_eq
      rw [hdp64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : ds4.dp.toNat < 2 ^ 64)]
    refine Entails.trans (by sep_perm :
        _ ⊢ ptsTo (ab 0 + 8#64) .full buf ∗
          (ptsToUninit outPtr 16 ∗ ptsToU64 (ab 0) .full (BitVec.ofNat 64 ds4.digits.length) ∗
           ptsToU32 (ab 0 + 776#64) .full ds4.dp ∗
           ptsToU8 (ab 0 + 780#64) .full (if ds4.truncated then 1#8 else 0#8) ∗
           ptsTo (ab 0 + 781#64) .full padTail ∗ R)) ?_
    refine wpOps_load_byte_at_erased envCtx cfg ab onExit 2 _ _ _ _ (ab 0 + 8#64) .full buf ds4.dp.toNat
      (by v4_eval; exact hAddr73) (by omega) ?_
    rw [buf_getD_digit hbuf_take hdp_lt_len]
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
    have hne_len : (BitVec.zeroExtend 64 ds4.dp + 1#64 != BitVec.ofNat 64 ds4.digits.length) =
        !(ds4.dp.toNat + 1 == ds4.digits.length) := by
      have h1 : BitVec.zeroExtend 64 ds4.dp + 1#64 = BitVec.ofNat 64 (ds4.dp.toNat + 1) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, hdp64_toNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega : ds4.dp.toNat + 1 < 2 ^ 64),
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : ds4.dp.toNat + 1 < 2 ^ 64)]
      rw [h1]
      by_cases heq : ds4.dp.toNat + 1 = ds4.digits.length
      · simp [heq]
      · have hne : BitVec.ofNat 64 (ds4.dp.toNat + 1) ≠ BitVec.ofNat 64 ds4.digits.length := by
          intro hc; have ht := congrArg BitVec.toNat hc
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : ds4.dp.toNat + 1 < 2 ^ 64),
              Nat.mod_eq_of_lt hlen_lt] at ht
          exact heq ht
        simp [bne_iff_ne.mpr hne, beq_false_of_ne heq]
    rw [hne_len]
    -- Shared Block 79 handler (round up iff digit > 4)
    have hBlk79 :
        (ds4.dp.toNat + 1 ≠ ds4.digits.length ∨ ds4.digits.getD ds4.dp.toNat 0 ≠ 5) →
        (ptsTo (ab 0 + 8#64) .full buf ∗
          (ptsToUninit outPtr 16 ∗ ptsToU64 (ab 0) .full (BitVec.ofNat 64 ds4.digits.length) ∗
           ptsToU32 (ab 0 + 776#64) .full ds4.dp ∗
           ptsToU8 (ab 0 + 780#64) .full (if ds4.truncated then 1#8 else 0#8) ∗
           ptsTo (ab 0 + 781#64) .full padTail ∗ R)) ⊢
          wpBlockTerm arm64V4Arch .erased envCtx cfg f64FromStr_l2 ab post tailPost onExit 79
            [.int .w64 (BitVec.ofNat 64 intVal),
             .int .w64 (BitVec.zeroExtend 64 (BitVec.ofNat 8 (ds4.digits.getD ds4.dp.toNat 0))),
             .int .w64 outPtr, .int .w64 (BitVec.zeroExtend 64 e3),
             .int .w64 (BitVec.zeroExtend 64 b0)] := by
      intro hnot_tie
      refine wpBlockTerm_enter envCtx cfg f64FromStr_l2 ab post tailPost onExit 79 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
      have hd32 : (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 8 (ds4.digits.getD ds4.dp.toNat 0)))).toNat =
          ds4.digits.getD ds4.dp.toNat 0 := by
        rw [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
            BitVec.toNat_setWidth_of_le (by decide), BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : ds4.digits.getD ds4.dp.toNat 0 < 2 ^ 8),
            Nat.mod_eq_of_lt (by omega : ds4.digits.getD ds4.dp.toNat 0 < 2 ^ 32)]
      have hule4 : BitVec.ule (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 8 (ds4.digits.getD ds4.dp.toNat 0)))) 4#32 =
          decide (ds4.digits.getD ds4.dp.toNat 0 ≤ 4) := by
        rw [BitVec.ule, hd32]; rfl
      rw [hule4]
      have hnt : ((ds4.dp.toNat + 1 == ds4.digits.length) && (ds4.digits.getD ds4.dp.toNat 0 == 5)) = false := by
        rcases hnot_tie with h1 | h2
        · rw [beq_false_of_ne h1, Bool.false_and]
        · rw [beq_false_of_ne h2, Bool.and_false]
      by_cases hle4 : ds4.digits.getD ds4.dp.toNat 0 ≤ 4
      · simp only [hle4, decide_true, ↓reduceIte]
        refine Entails.trans (by sep_perm) (hTo81 (BitVec.ofNat 64 intVal) ?_)
        rw [hround_eq]; dsimp only [intVal]
        simp only [hle_dp, ↓reduceIte, hnt, Bool.false_eq_true,
          show ¬(ds4.digits.getD ds4.dp.toNat 0 > 4) by omega, decide_false]
      · simp only [hle4, decide_false, Bool.false_eq_true, ↓reduceIte]
        refine Entails.trans (by sep_perm) (hTo80 ?_)
        rw [hround_eq]; dsimp only [intVal]
        simp only [hle_dp, ↓reduceIte, hnt, Bool.false_eq_true,
          show ds4.digits.getD ds4.dp.toNat 0 > 4 by omega, decide_true]
    by_cases hlast : ds4.dp.toNat + 1 = ds4.digits.length
    · simp only [hlast, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      -- Block 74: check d == 5
      refine wpBlockTerm_enter envCtx cfg f64FromStr_l2 ab post tailPost onExit 74 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
      have hd32 : (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 8 (ds4.digits.getD ds4.dp.toNat 0)))).toNat =
          ds4.digits.getD ds4.dp.toNat 0 := by
        rw [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
            BitVec.toNat_setWidth_of_le (by decide), BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : ds4.digits.getD ds4.dp.toNat 0 < 2 ^ 8),
            Nat.mod_eq_of_lt (by omega : ds4.digits.getD ds4.dp.toNat 0 < 2 ^ 32)]
      have hne5 : (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 8 (ds4.digits.getD ds4.dp.toNat 0))) != 5#32) =
          !(ds4.digits.getD ds4.dp.toNat 0 == 5) := by
        by_cases h5 : ds4.digits.getD ds4.dp.toNat 0 = 5
        · have heq : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 8 (ds4.digits.getD ds4.dp.toNat 0))) = 5#32 :=
            BitVec.eq_of_toNat_eq (by rw [hd32, h5]; rfl)
          rw [heq, h5]; rfl
        · have hne : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 8 (ds4.digits.getD ds4.dp.toNat 0))) ≠ 5#32 := by
            intro hc; have ht := congrArg BitVec.toNat hc; rw [hd32] at ht; exact h5 ht
          rw [bne_iff_ne.mpr hne, beq_false_of_ne h5]; rfl
      rw [hne5]
      by_cases h5 : ds4.digits.getD ds4.dp.toNat 0 = 5
      · simp only [h5, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        -- Block 75: load truncated at ab 0 + 780
        refine wpBlockTerm_enter envCtx cfg f64FromStr_l2 ab post tailPost onExit 75 _ _ _ _ rfl _ ?_
        refine wpOps_skipPure_direct rfl ?_; v4_eval
        refine Entails.trans (by sep_perm :
            _ ⊢ ptsToU8 (ab 0 + 780#64) .full (if ds4.truncated then 1#8 else 0#8) ∗
              (ptsToUninit outPtr 16 ∗ ptsToU64 (ab 0) .full (BitVec.ofNat 64 ds4.digits.length) ∗
               ptsTo (ab 0 + 8#64) .full buf ∗ ptsToU32 (ab 0 + 776#64) .full ds4.dp ∗
               ptsTo (ab 0 + 781#64) .full padTail ∗ R)) ?_
        refine wpOps_load_u8_erased envCtx cfg ab onExit 0 _ _ _ _ (ab 0 + 780#64) .full
          (if ds4.truncated then 1#8 else 0#8) (by v4_eval; rfl) ?_
        refine wpOps_skipPure_direct rfl ?_
        apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
        have htr_cond : ((BitVec.zeroExtend 64 (if ds4.truncated then 1#8 else 0#8) &&& 1#64) != 0#64) = ds4.truncated := by
          cases ds4.truncated <;> decide
        rw [htr_cond]
        by_cases htr : ds4.truncated = true
        · conv => rhs; simp only [htr, ↓reduceIte]
          refine Entails.trans (by sep_perm) (hTo80 ?_)
          rw [hround_eq]; dsimp only [intVal]
          simp only [hle_dp, hlast, h5, htr, beq_self_eq_true, Bool.and_self, Bool.true_or, ↓reduceIte]
        · conv => rhs; simp only [htr, ↓reduceIte]
          have htrf : ds4.truncated = false := Bool.eq_false_iff.mpr htr
          -- Block 76: check dp == 0
          refine wpBlockTerm_enter envCtx cfg f64FromStr_l2 ab post tailPost onExit 76 _ _ _ _ rfl _ ?_
          refine wpOps_skipPure_direct rfl ?_
          apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
          rw [trunc32_zext64]
          by_cases hdp0 : ds4.dp = 0#32
          · have hEq : (ds4.dp == 0#32) = true := beq_iff_eq.mpr hdp0
            simp only [hEq, ↓reduceIte]
            refine Entails.trans (by sep_perm) (hTo81 (BitVec.ofNat 64 intVal) ?_)
            have hdp0_nat : ds4.dp.toNat = 0 := by rw [hdp0]; rfl
            rw [hround_eq]; dsimp only [intVal]
            simp only [hle_dp, ↓reduceIte]
            simp only [hlast, h5, htrf, beq_self_eq_true, Bool.and_self, ↓reduceIte]
            simp only [hdp0_nat, gt_iff_lt, Nat.lt_irrefl, decide_false,
              Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
          · simp only [beq_false_of_ne hdp0, Bool.false_eq_true, ↓reduceIte]
            have hdp_pos : 0 < ds4.dp.toNat :=
              Nat.pos_of_ne_zero fun h0 => hdp0 (BitVec.eq_of_toNat_eq (by simpa using h0))
            -- Block 77: load prev digit at (ab 0 + 8 + dp) + (-1)
            refine wpBlockTerm_enter envCtx cfg f64FromStr_l2 ab post tailPost onExit 77 _ _ _ _ rfl _ ?_
            refine wpOps_skipPure_direct rfl ?_; v4_eval
            have hAddr77 : ((ab 0 + 8#64) + BitVec.zeroExtend 64 ds4.dp) + 0xffffffffffffffff#64 =
                (ab 0 + 8#64) + BitVec.ofNat 64 (ds4.dp.toNat - 1) := by
              rw [BitVec.add_assoc (ab 0 + 8#64)]
              refine congrArg ((ab 0 + 8#64) + ·) (BitVec.eq_of_toNat_eq ?_)
              rw [BitVec.toNat_add, hdp64_toNat,
                  show (0xffffffffffffffff#64 : BitVec 64).toNat = 2 ^ 64 - 1 from rfl,
                  BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : ds4.dp.toNat - 1 < 2 ^ 64)]
              have : (ds4.dp.toNat + (2 ^ 64 - 1)) = (ds4.dp.toNat - 1) + 2 ^ 64 := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : ds4.dp.toNat - 1 < 2 ^ 64)]
            refine Entails.trans (by sep_perm :
                _ ⊢ ptsTo (ab 0 + 8#64) .full buf ∗
                  (ptsToUninit outPtr 16 ∗ ptsToU64 (ab 0) .full (BitVec.ofNat 64 ds4.digits.length) ∗
                   ptsToU32 (ab 0 + 776#64) .full ds4.dp ∗
                   ptsToU8 (ab 0 + 780#64) .full (if ds4.truncated then 1#8 else 0#8) ∗
                   ptsTo (ab 0 + 781#64) .full padTail ∗ R)) ?_
            refine wpOps_load_byte_at_erased envCtx cfg ab onExit 0 _ _ _ _ (ab 0 + 8#64) .full buf (ds4.dp.toNat - 1)
              (by v4_eval; exact hAddr77) (by omega) ?_
            rw [buf_getD_digit hbuf_take (by omega)]
            refine wpOps_skipPure_direct rfl ?_
            apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
            have hprev_lt10 : ds4.digits.getD (ds4.dp.toNat - 1) 0 < 10 := by
              have hmem : ds4.digits[ds4.dp.toNat - 1]'(by omega) ∈ ds4.digits := List.getElem_mem ..
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
              exact hwf4.lt10 _ hmem
            have hodd : ((BitVec.zeroExtend 64 (BitVec.ofNat 8 (ds4.digits.getD (ds4.dp.toNat - 1) 0)) &&& 1#64) != 0#64) =
                (ds4.digits.getD (ds4.dp.toNat - 1) 0 % 2 == 1) := by
              have hv : (BitVec.zeroExtend 64 (BitVec.ofNat 8 (ds4.digits.getD (ds4.dp.toNat - 1) 0)) &&& 1#64).toNat =
                  ds4.digits.getD (ds4.dp.toNat - 1) 0 % 2 := by
                rw [BitVec.toNat_and, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth_of_le (by decide),
                    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : ds4.digits.getD (ds4.dp.toNat - 1) 0 < 2 ^ 8),
                    show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]
              by_cases ho : ds4.digits.getD (ds4.dp.toNat - 1) 0 % 2 = 1
              · have hne : (BitVec.zeroExtend 64 (BitVec.ofNat 8 (ds4.digits.getD (ds4.dp.toNat - 1) 0)) &&& 1#64) ≠ 0#64 := by
                  intro hc; have := congrArg BitVec.toNat hc; rw [hv, ho] at this; cases this
                rw [bne_iff_ne.mpr hne, ho]; rfl
              · have heq : (BitVec.zeroExtend 64 (BitVec.ofNat 8 (ds4.digits.getD (ds4.dp.toNat - 1) 0)) &&& 1#64) = 0#64 :=
                  BitVec.eq_of_toNat_eq (by rw [hv]; change _ = 0; omega)
                rw [heq, beq_false_of_ne ho]; rfl
            rw [hodd]
            by_cases ho : ds4.digits.getD (ds4.dp.toNat - 1) 0 % 2 = 1
            · simp only [ho, beq_self_eq_true, ↓reduceIte]
              refine Entails.trans (by sep_perm) (hTo80 ?_)
              rw [hround_eq]; dsimp only [intVal]
              simp only [hle_dp, hlast, h5, htrf, gt_iff_lt, hdp_pos, ho, beq_self_eq_true,
                Bool.and_self, decide_true, Bool.false_or, ↓reduceIte]
            · simp only [beq_false_of_ne ho, Bool.false_eq_true, ↓reduceIte]
              -- Block 78 -> Block 81
              refine wpBlockTerm_enter envCtx cfg f64FromStr_l2 ab post tailPost onExit 78 _ _ _ _ rfl _ ?_
              apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
              refine Entails.trans (by sep_perm) (hTo81 (BitVec.ofNat 64 intVal) ?_)
              rw [hround_eq]; dsimp only [intVal]
              simp only [hle_dp, hlast, h5, htrf, gt_iff_lt, hdp_pos, beq_false_of_ne ho,
                beq_self_eq_true, Bool.and_self, decide_true, Bool.true_and, Bool.false_or,
                Bool.false_eq_true, ↓reduceIte]
      · simp only [beq_false_of_ne h5, Bool.not_false, ↓reduceIte]
        exact hBlk79 (Or.inr h5)
    · simp only [beq_false_of_ne hlast, Bool.not_false, ↓reduceIte]
      exact hBlk79 (Or.inl hlast)

/-- Block 68–69–67: digit-accumulation loop for inlined `DecimalSeq::round`. -/
private theorem ffs_blk68_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (hRightShift : ∀ ds sh, envCtx.calls 3 (ccId_gpr 2 0) (decRightShiftV4Spec (ab 0) ds sh))
    (hRound : ∀ ds, envCtx.calls 5 (ccId_gpr 1 1) (decRoundV4Spec (ab 0) ds))
    (outPtr : BitVec 64) (b0 : BitVec 8) (isNeg : Bool)
    (ds4 : PureDecSeq) (e3 : BitVec 32) (buf padTail : List (BitVec 8)) (R : SepProp)
    (hisNeg : (BitVec.zeroExtend 32 b0 == 45#32) = isNeg)
    (hwf4 : ds4.WF) (hne4 : ds4.digits.isEmpty = false)
    (hmsb4 : ds4.dp.msb = false) (hdp_pos : 0 < ds4.dp.toNat) (hdp_le : ds4.dp.toNat ≤ 18)
    (hbuf_len : buf.length = 768)
    (hbuf_take : buf.take ds4.digits.length = ds4.digits.map (BitVec.ofNat 8))
    (hpad_len : padTail.length = 3) (hva : (ab 0).toNat + 784 ≤ 2 ^ 64)
    (he3_ok : ¬((e3 + 1023#32).toInt > 2046))
    (hPost : ∀ dsFinal : PureDecSeq,
      let rawBits :=
        if (pureDecimalRound ds4 >>> 53) != 0#64 then
          let ds5 := pureDecimalRightShift ds4 1
          let m1 := pureDecimalRound ds5
          if (e3 + 1024#32).toInt > 2046 then f64PosInf
          else
            let e4 := e3 + 1#32
            let mantLow := m1 &&& 0xfffffffffffff#64
            let bexp : BitVec 32 := (if (m1 >>> 52) != 0#64 then 1023#32 else 1022#32) + e4
            (BitVec.zeroExtend 64 bexp <<< 52) ||| mantLow
        else
          let mantLow := pureDecimalRound ds4 &&& 0xfffffffffffff#64
          let bexp : BitVec 32 := (if (pureDecimalRound ds4 >>> 52) != 0#64 then 1023#32 else 1022#32) + e3
          (BitVec.zeroExtend 64 bexp <<< 52) ||| mantLow
      let finalBits := if isNeg then PureFp.fpNeg64 rawBits else rawBits
      (ptsTo outPtr .full [0#8] ∗ ptsToUninit (outPtr + 1#64) 7 ∗
       ptsToU64 (outPtr + 8#64) .full finalBits ∗ DecimalSeqAt (ab 0) .full dsFinal ∗ R) ⊢ post []) :
    ∀ (rem idx : Nat),
      idx + rem = ds4.dp.toNat →
      0 < rem →
      let acc := (List.range idx).foldl (fun a i => a * 10 + ds4.digits.getD i 0) 0
      (ptsToUninit outPtr 16 ∗
       ptsToU64 (ab 0) .full (BitVec.ofNat 64 ds4.digits.length) ∗
       ptsTo (ab 0 + 8#64) .full buf ∗
       ptsToU32 (ab 0 + 776#64) .full ds4.dp ∗
       ptsToU8 (ab 0 + 780#64) .full (if ds4.truncated then 1#8 else 0#8) ∗
       ptsTo (ab 0 + 781#64) .full padTail ∗ R) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg f64FromStr_l2 ab post tailPost onExit 68
          [.int .w64 (BitVec.ofNat 64 acc), .int .w64 (BitVec.zeroExtend 64 ds4.dp),
           .int .w64 (BitVec.ofNat 64 ds4.digits.length), .int .w64 (BitVec.ofNat 64 idx),
           .int .w64 outPtr, .int .w64 (BitVec.zeroExtend 64 e3), .int .w64 (ab 0 + 8#64),
           .int .w64 (BitVec.zeroExtend 64 b0)] := by
  intro rem
  induction rem with
  | zero => intro _ _ hpos; exact absurd hpos (Nat.not_lt_zero _)
  | succ rem' ih =>
    intro idx hsum _ acc
    have hidx_lt_dp : idx < ds4.dp.toNat := by omega
    have hacc_lt : acc < 10 ^ idx := round_intVal_bound ds4 hwf4 idx
    have h10acc_lt : 10 * acc < 2 ^ 64 := by
      have hp : 10 ^ idx ≤ 10 ^ 17 := Nat.pow_le_pow_right (by decide) (by omega)
      have h18 : 10 * 10 ^ 17 < 2 ^ 64 := by decide
      omega
    have hlen_lt : ds4.digits.length < 2 ^ 64 := Nat.lt_of_le_of_lt hwf4.len_le (by decide)
    have hdp64_toNat : (BitVec.zeroExtend 64 ds4.dp).toNat = ds4.dp.toNat := by
      rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth_of_le (by decide)]
    -- Shared Block 67 continuation
    have hBlk67 :
        let acc' := (List.range (idx + 1)).foldl (fun a i => a * 10 + ds4.digits.getD i 0) 0
        (ptsToUninit outPtr 16 ∗
         ptsToU64 (ab 0) .full (BitVec.ofNat 64 ds4.digits.length) ∗
         ptsTo (ab 0 + 8#64) .full buf ∗
         ptsToU32 (ab 0 + 776#64) .full ds4.dp ∗
         ptsToU8 (ab 0 + 780#64) .full (if ds4.truncated then 1#8 else 0#8) ∗
         ptsTo (ab 0 + 781#64) .full padTail ∗ R) ⊢
          wpBlockTerm arm64V4Arch .erased envCtx cfg f64FromStr_l2 ab post tailPost onExit 67
            [.int .w64 (BitVec.ofNat 64 acc'), .int .w64 (BitVec.zeroExtend 64 ds4.dp),
             .int .w64 (BitVec.ofNat 64 ds4.digits.length), .int .w64 (BitVec.ofNat 64 idx),
             .int .w64 outPtr, .int .w64 (BitVec.zeroExtend 64 e3), .int .w64 (ab 0 + 8#64),
             .int .w64 (BitVec.zeroExtend 64 b0)] := by
      intro acc'
      refine wpBlockTerm_enter envCtx cfg f64FromStr_l2 ab post tailPost onExit 67 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
      rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      have heq_dp : (BitVec.zeroExtend 64 ds4.dp == BitVec.ofNat 64 (idx + 1)) =
          decide (idx + 1 = ds4.dp.toNat) := by
        by_cases h : idx + 1 = ds4.dp.toNat
        · have hb : BitVec.zeroExtend 64 ds4.dp = BitVec.ofNat 64 (idx + 1) :=
            BitVec.eq_of_toNat_eq (by rw [hdp64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : idx + 1 < 2 ^ 64), h])
          simp only [hb, beq_self_eq_true, h, decide_true]
        · have hne : BitVec.zeroExtend 64 ds4.dp ≠ BitVec.ofNat 64 (idx + 1) := by
            intro hc; have ht := congrArg BitVec.toNat hc
            rw [hdp64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : idx + 1 < 2 ^ 64)] at ht
            exact h ht.symm
          simp only [beq_false_of_ne hne, h, decide_false]
      rw [heq_dp]
      rcases rem' with _ | rem''
      · have hdone : idx + 1 = ds4.dp.toNat := by omega
        simp only [hdone, decide_true, ↓reduceIte]
        have h72 := ffs_blk72_wp envCtx cfg ab post tailPost onExit hRightShift hRound
          outPtr b0 isNeg ds4 e3 buf padTail R hisNeg hwf4 hne4 hmsb4 hdp_le
          hbuf_len hbuf_take hpad_len hva he3_ok hPost
        simpa only [acc', hdone] using h72
      · have hndone : ¬(idx + 1 = ds4.dp.toNat) := by omega
        simp only [hndone, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact ih (idx + 1) (by omega) (by omega)
    -- Enter Block 68
    refine wpBlockTerm_enter envCtx cfg f64FromStr_l2 ab post tailPost onExit 68 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
    rw [bv64_mul10_shift acc h10acc_lt]
    have huge : BitVec.ule (BitVec.ofNat 64 ds4.digits.length) (BitVec.ofNat 64 idx) =
        decide (ds4.digits.length ≤ idx) := by
      rw [BitVec.ule, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hlen_lt, Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64)]
    rw [huge]
    by_cases hge : ds4.digits.length ≤ idx
    · simp only [hge, decide_true, ↓reduceIte]
      have hd0 : ds4.digits.getD idx 0 = 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, Option.getD_none]
      have hacc_eq : (List.range (idx + 1)).foldl (fun a i => a * 10 + ds4.digits.getD i 0) 0 = acc * 10 := by
        rw [range_foldl_succ, hd0, Nat.add_zero]
      simpa only [hacc_eq] using hBlk67
    · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hidx_lt_len : idx < ds4.digits.length := by omega
      -- Block 69: load digits[idx] and add
      refine wpBlockTerm_enter envCtx cfg f64FromStr_l2 ab post tailPost onExit 69 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_; v4_eval
      refine Entails.trans (by sep_perm :
          _ ⊢ ptsTo (ab 0 + 8#64) .full buf ∗
            (ptsToUninit outPtr 16 ∗ ptsToU64 (ab 0) .full (BitVec.ofNat 64 ds4.digits.length) ∗
             ptsToU32 (ab 0 + 776#64) .full ds4.dp ∗
             ptsToU8 (ab 0 + 780#64) .full (if ds4.truncated then 1#8 else 0#8) ∗
             ptsTo (ab 0 + 781#64) .full padTail ∗ R)) ?_
      refine wpOps_load_byte_at_erased envCtx cfg ab onExit 0 _ _ _ _ (ab 0 + 8#64) .full buf idx rfl (by omega) ?_
      rw [buf_getD_digit hbuf_take hidx_lt_len]
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
      have hd_lt10 : ds4.digits.getD idx 0 < 10 := by
        have hmem : ds4.digits[idx]'hidx_lt_len ∈ ds4.digits := List.getElem_mem ..
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt_len, Option.getD_some]
        exact hwf4.lt10 _ hmem
      have hadd_eq : BitVec.ofNat 64 (acc * 10) +
          BitVec.zeroExtend 64 (BitVec.ofNat 8 (ds4.digits.getD idx 0)) =
          BitVec.ofNat 64 ((List.range (idx + 1)).foldl (fun a i => a * 10 + ds4.digits.getD i 0) 0) := by
        have hsum_lt : acc * 10 + ds4.digits.getD idx 0 < 2 ^ 64 := by
          have hp : 10 ^ idx ≤ 10 ^ 17 := Nat.pow_le_pow_right (by decide) (by omega)
          have h18 : 10 ^ 17 * 10 + 10 < 2 ^ 64 := by decide
          omega
        rw [range_foldl_succ]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.zeroExtend_eq_setWidth,
            BitVec.toNat_setWidth_of_le (by decide), BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : acc * 10 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : ds4.digits.getD idx 0 < 2 ^ 8),
            Nat.mod_eq_of_lt hsum_lt,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum_lt]
      rw [hadd_eq]
      exact Entails.trans (by sep_perm) hBlk67

/-- Block 61 -> Block 62..84: overflow check, `left_shift 53`, inlined round, and pack. -/
private theorem ffs_blk61_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (hRightShift : ∀ ds sh, envCtx.calls 3 (ccId_gpr 2 0) (decRightShiftV4Spec (ab 0) ds sh))
    (hLeftShift : ∀ ds sh, envCtx.calls 4 (ccId_gpr 2 0) (decLeftShiftV4Spec (ab 0) ds sh))
    (hRound : ∀ ds, envCtx.calls 5 (ccId_gpr 1 1) (decRoundV4Spec (ab 0) ds))
    (outPtr : BitVec 64) (b0 : BitVec 8) (isNeg : Bool)
    (ds3 : PureDecSeq) (e3 : BitVec 32) (R : SepProp)
    (hisNeg : (BitVec.zeroExtend 32 b0 == 45#32) = isNeg)
    (hwf3 : ds3.WF)
    (hPost : ∀ dsFinal : PureDecSeq,
      let rawBits := ffsFromBlk61Bits ds3 e3
      let finalBits := if isNeg then PureFp.fpNeg64 rawBits else rawBits
      (ptsTo outPtr .full [0#8] ∗ ptsToUninit (outPtr + 1#64) 7 ∗
       ptsToU64 (outPtr + 8#64) .full finalBits ∗ DecimalSeqAt (ab 0) .full dsFinal ∗ R) ⊢ post []) :
    (ptsToUninit outPtr 16 ∗ DecimalSeqAt (ab 0) .full ds3 ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg f64FromStr_l2 ab post tailPost onExit 61
        [.int .w64 outPtr, .int .w64 (BitVec.zeroExtend 64 e3), .int .w64 (ab 0 + 8#64),
         .int .w64 (BitVec.zeroExtend 64 b0)] := by
  refine wpBlockTerm_enter envCtx cfg f64FromStr_l2 ab post tailPost onExit 61 _ _ _ _ rfl _ ?_
  refine wpOps_skipPure_direct rfl ?_
  apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
  rw [trunc32_zext64]
  have hsgt : BitVec.slt 0x000007fe#32 (e3 + 0x000003ff#32) = decide ((e3 + 1023#32).toInt > 2046) := by
    rw [BitVec.slt_eq_decide]; rfl
  rw [hsgt]
  have hInf : f64PosInf = 0x7ff0000000000000#64 := by decide
  by_cases hovf : (e3 + 1023#32).toInt > 2046
  · simp only [hovf, decide_true, ↓reduceIte]
    refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit outPtr 16 ∗ (DecimalSeqAt (ab 0) .full ds3 ∗ R)) ?_
    refine ffs_blk37_wp envCtx cfg ab post tailPost onExit outPtr b0 isNeg
      (DecimalSeqAt (ab 0) .full ds3 ∗ R) hisNeg ?_
    simpa only [ffsFromBlk61Bits, hovf, ↓reduceIte, hInf] using hPost ds3
  · simp only [hovf, decide_false, Bool.false_eq_true, ↓reduceIte]
    -- Block 62: left_shift(ab 0, 53), load numDigits
    let ds4 := pureDecimalLeftShift ds3 53
    refine wpBlockTerm_enter envCtx cfg f64FromStr_l2 ab post tailPost onExit 62 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_; v4_eval
    refine Entails.trans ?_
      (wpOps_cons_call_erased envCtx cfg ab onExit 4 10 [2, 0] _ _ _
        (decLeftShiftV4Spec (ab 0) ds3 53) (ptsToUninit outPtr 16 ∗ R) (hLeftShift ds3 53) ?_)
    · dsimp only [decLeftShiftV4Spec]; v4_eval
      refine Entails.trans (by sep_perm :
          _ ⊢ (emp ∗ DecimalSeqAt (ab 0) .full ds3) ∗ (ptsToUninit outPtr 16 ∗ R)) ?_
      exact sepConj_mono_left _ (sepConj_mono_left _
        (pure_intro ⟨by simp [BitVec.add_zero], by decide, by decide, hwf3⟩))
    intro rets
    dsimp only [decLeftShiftV4Spec]
    refine Entails.trans (by sep_perm : _ ⊢ ⌜rets = []⌝ ∗ ⌜ds4.WF⌝ ∗ DecimalSeqAt (ab 0) .full ds4 ∗ (ptsToUninit outPtr 16 ∗ R)) ?_
    refine pure_sepConj_elim_left fun hrets => ?_; subst hrets
    refine pure_sepConj_elim_left fun hwf4 => ?_
    refine wpOps_skipPure_direct rfl ?_; v4_eval
    -- Open DecimalSeqAt to read numDigits, dp, digits, truncated
    rw [decimalSeqAt_def, sepExists_sepConj_left]
    refine sepExists_elim fun buf => ?_
    rw [sepExists_sepConj_left]
    refine sepExists_elim fun padTail => ?_
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨hlen4, hbuf_len, hbuf_take, hpad_len, hva⟩ => ?_
    have hPack4 :
        (ptsToU64 (ab 0) .full (BitVec.ofNat 64 ds4.digits.length) ∗
         ptsTo (ab 0 + 8#64) .full buf ∗
         ptsToU32 (ab 0 + 776#64) .full ds4.dp ∗
         ptsToU8 (ab 0 + 780#64) .full (if ds4.truncated then 1#8 else 0#8) ∗
         ptsTo (ab 0 + 781#64) .full padTail) ⊢ DecimalSeqAt (ab 0) .full ds4 := by
      rw [decimalSeqAt_def]
      refine Entails.trans ?_ (sepExists_intro _ buf)
      refine Entails.trans ?_ (sepExists_intro _ padTail)
      exact Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
        (sepConj_mono (pure_intro ⟨hlen4, hbuf_len, hbuf_take, hpad_len, hva⟩) (Entails.refl _))
    refine Entails.trans (by sep_perm :
        _ ⊢ ptsToU64 (ab 0) .full (BitVec.ofNat 64 ds4.digits.length) ∗
          (ptsToUninit outPtr 16 ∗ ptsTo (ab 0 + 8#64) .full buf ∗
           ptsToU32 (ab 0 + 776#64) .full ds4.dp ∗
           ptsToU8 (ab 0 + 780#64) .full (if ds4.truncated then 1#8 else 0#8) ∗
           ptsTo (ab 0 + 781#64) .full padTail ∗ R)) ?_
    refine wpOps_load_u64_erased envCtx cfg ab onExit 0 _ _ _ _ (ab 0) .full
      (BitVec.ofNat 64 ds4.digits.length) (by v4_eval; simp [BitVec.add_zero]) ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
    have hlen_lt : ds4.digits.length < 2 ^ 64 := Nat.lt_of_le_of_lt hlen4 (by decide)
    have heq0 : (BitVec.ofNat 64 ds4.digits.length == 0#64) = ds4.digits.isEmpty := by
      cases hds : ds4.digits with
      | nil => simp
      | cons d rest =>
        have hne : BitVec.ofNat 64 (d :: rest).length ≠ 0#64 := by
          intro hc; have ht := congrArg BitVec.toNat hc
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simpa [hds] using hlen_lt)] at ht
          simp at ht
        simp only [List.isEmpty_cons, beq_false_of_ne hne]
    rw [heq0]
    by_cases hemp : ds4.digits.isEmpty = true
    · simp only [hemp, ↓reduceIte]
      have hm0 : pureDecimalRound ds4 = 0#64 := by unfold pureDecimalRound; simp [hemp]
      refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit outPtr 16 ∗
          (ptsToU64 (ab 0) .full (BitVec.ofNat 64 ds4.digits.length) ∗
           ptsTo (ab 0 + 8#64) .full buf ∗
           ptsToU32 (ab 0 + 776#64) .full ds4.dp ∗
           ptsToU8 (ab 0 + 780#64) .full (if ds4.truncated then 1#8 else 0#8) ∗
           ptsTo (ab 0 + 781#64) .full padTail) ∗ R) ?_
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hPack4)) ?_
      refine ffs_blk71_wp envCtx cfg ab post tailPost onExit outPtr b0 e3 isNeg
        (DecimalSeqAt (ab 0) .full ds4 ∗ R) hisNeg ?_
      have h61 : ffsFromBlk61Bits ds3 e3 = (BitVec.zeroExtend 64 (e3 + 1022#32)) <<< 52 := by
        unfold ffsFromBlk61Bits
        simp only [hovf, ↓reduceIte]
        change (if (pureDecimalRound ds4 >>> 53 != 0#64) = true then _ else _) = _
        rw [hm0]
        simp only [show (0#64 : BitVec 64) >>> 53 = 0#64 by decide,
          show (0#64 : BitVec 64) >>> 52 = 0#64 by decide,
          show (0#64 : BitVec 64) &&& 0xfffffffffffff#64 = 0#64 by decide,
          bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, BitVec.or_zero, BitVec.add_comm]
      simpa [h61] using hPost ds4
    · simp only [hemp]
      have hne4 : ds4.digits.isEmpty = false := Bool.eq_false_iff.mpr hemp
      -- Block 63: load dp at ab 0 + 776, check msb
      refine wpBlockTerm_enter envCtx cfg f64FromStr_l2 ab post tailPost onExit 63 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_; v4_eval
      refine Entails.trans (by sep_perm :
          _ ⊢ ptsToU32 (ab 0 + 776#64) .full ds4.dp ∗
            (ptsToUninit outPtr 16 ∗ ptsToU64 (ab 0) .full (BitVec.ofNat 64 ds4.digits.length) ∗
             ptsTo (ab 0 + 8#64) .full buf ∗
             ptsToU8 (ab 0 + 780#64) .full (if ds4.truncated then 1#8 else 0#8) ∗
             ptsTo (ab 0 + 781#64) .full padTail ∗ R)) ?_
      refine wpOps_load_u32_erased envCtx cfg ab onExit 0 _ _ _ _ (ab 0 + 776#64) .full ds4.dp
        (by v4_eval; rfl) ?_
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
      rw [bv64_and_sign32_ne0 ds4.dp]
      by_cases hmsb : ds4.dp.msb = true
      · simp only [hmsb, ↓reduceIte]
        have hm0 : pureDecimalRound ds4 = 0#64 := by unfold pureDecimalRound; simp [hne4, hmsb]
        refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit outPtr 16 ∗
            (ptsToU64 (ab 0) .full (BitVec.ofNat 64 ds4.digits.length) ∗
             ptsTo (ab 0 + 8#64) .full buf ∗
             ptsToU32 (ab 0 + 776#64) .full ds4.dp ∗
             ptsToU8 (ab 0 + 780#64) .full (if ds4.truncated then 1#8 else 0#8) ∗
             ptsTo (ab 0 + 781#64) .full padTail) ∗ R) ?_
        refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hPack4)) ?_
        refine ffs_blk71_wp envCtx cfg ab post tailPost onExit outPtr b0 e3 isNeg
          (DecimalSeqAt (ab 0) .full ds4 ∗ R) hisNeg ?_
        have h61 : ffsFromBlk61Bits ds3 e3 = (BitVec.zeroExtend 64 (e3 + 1022#32)) <<< 52 := by
          unfold ffsFromBlk61Bits
          simp only [hovf, ↓reduceIte]
          change (if (pureDecimalRound ds4 >>> 53 != 0#64) = true then _ else _) = _
          rw [hm0]
          simp only [show (0#64 : BitVec 64) >>> 53 = 0#64 by decide,
            show (0#64 : BitVec 64) >>> 52 = 0#64 by decide,
            show (0#64 : BitVec 64) &&& 0xfffffffffffff#64 = 0#64 by decide,
            bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, BitVec.or_zero, BitVec.add_comm]
        simpa [h61] using hPost ds4
      · simp only [hmsb]
        have hmsb4 : ds4.dp.msb = false := Bool.eq_false_iff.mpr hmsb
        -- Block 64: check dp > 18
        refine wpBlockTerm_enter envCtx cfg f64FromStr_l2 ab post tailPost onExit 64 _ _ _ _ rfl _ ?_
        refine wpOps_skipPure_direct rfl ?_
        apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
        rw [trunc32_zext64]
        have hugt18 : BitVec.ult 0x00000012#32 ds4.dp = decide (ds4.dp.toNat > 18) := by
          rw [BitVec.ult]; rfl
        rw [hugt18]
        by_cases hgt18 : ds4.dp.toNat > 18
        · simp only [hgt18, decide_true, ↓reduceIte]
          have hm0 : pureDecimalRound ds4 = 0xffffffffffffffff#64 := by
            unfold pureDecimalRound; simp [hne4, hmsb4, hgt18]
          refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit outPtr 16 ∗
              (ptsToU64 (ab 0) .full (BitVec.ofNat 64 ds4.digits.length) ∗
               ptsTo (ab 0 + 8#64) .full buf ∗
               ptsToU32 (ab 0 + 776#64) .full ds4.dp ∗
               ptsToU8 (ab 0 + 780#64) .full (if ds4.truncated then 1#8 else 0#8) ∗
               ptsTo (ab 0 + 781#64) .full padTail) ∗ R) ?_
          refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hPack4)) ?_
          refine ffs_blk82_wp envCtx cfg ab post tailPost onExit hRightShift hRound
            outPtr b0 isNeg ds4 e3 R hisNeg hwf4 ?_
          intro dsFinal
          have h61 : ffsFromBlk61Bits ds3 e3 =
              let ds5 := pureDecimalRightShift ds4 1
              let m1 := pureDecimalRound ds5
              if (e3 + 1024#32).toInt > 2046 then f64PosInf
              else
                let e4 := e3 + 1#32
                let mantLow := m1 &&& 0xfffffffffffff#64
                let bexp : BitVec 32 := (if (m1 >>> 52) != 0#64 then 1023#32 else 1022#32) + e4
                (BitVec.zeroExtend 64 bexp <<< 52) ||| mantLow := by
            unfold ffsFromBlk61Bits
            simp only [hovf, ↓reduceIte]
            have hnz53 : (pureDecimalRound ds4 >>> 53 != 0#64) = true := by rw [hm0]; decide
            change (if (pureDecimalRound ds4 >>> 53 != 0#64) = true then _ else _) = _
            simp only [hnz53, ↓reduceIte]
            rfl
          have hp := hPost dsFinal
          dsimp only at hp ⊢
          rw [h61] at hp
          exact hp
        · simp only [hgt18, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hdp_le : ds4.dp.toNat ≤ 18 := by omega
          -- Block 65: check dp == 0
          refine wpBlockTerm_enter envCtx cfg f64FromStr_l2 ab post tailPost onExit 65 _ _ _ _ rfl _ ?_
          refine wpOps_skipPure_direct rfl ?_
          apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
          rw [trunc32_zext64]
          have hPost61 : ∀ dsFinal : PureDecSeq,
              let rawBits :=
                if (pureDecimalRound ds4 >>> 53) != 0#64 then
                  let ds5 := pureDecimalRightShift ds4 1
                  let m1 := pureDecimalRound ds5
                  if (e3 + 1024#32).toInt > 2046 then f64PosInf
                  else
                    let e4 := e3 + 1#32
                    let mantLow := m1 &&& 0xfffffffffffff#64
                    let bexp : BitVec 32 := (if (m1 >>> 52) != 0#64 then 1023#32 else 1022#32) + e4
                    (BitVec.zeroExtend 64 bexp <<< 52) ||| mantLow
                else
                  let mantLow := pureDecimalRound ds4 &&& 0xfffffffffffff#64
                  let bexp : BitVec 32 := (if (pureDecimalRound ds4 >>> 52) != 0#64 then 1023#32 else 1022#32) + e3
                  (BitVec.zeroExtend 64 bexp <<< 52) ||| mantLow
              let finalBits := if isNeg then PureFp.fpNeg64 rawBits else rawBits
              (ptsTo outPtr .full [0#8] ∗ ptsToUninit (outPtr + 1#64) 7 ∗
               ptsToU64 (outPtr + 8#64) .full finalBits ∗ DecimalSeqAt (ab 0) .full dsFinal ∗ R) ⊢ post [] := by
            intro dsFinal
            have hp := hPost dsFinal
            dsimp only [ffsFromBlk61Bits] at hp ⊢
            simp only [hovf, ↓reduceIte] at hp
            exact hp
          by_cases hdp0 : ds4.dp = 0#32
          · have hEq : (ds4.dp == 0#32) = true := beq_iff_eq.mpr hdp0
            simp only [hEq, ↓reduceIte]
            have h72 := ffs_blk72_wp envCtx cfg ab post tailPost onExit hRightShift hRound
              outPtr b0 isNeg ds4 e3 buf padTail R hisNeg hwf4 hne4 hmsb4 hdp_le
              hbuf_len hbuf_take hpad_len hva hovf hPost61
            dsimp only at h72
            have h0_fold : BitVec.ofNat 64 ((List.range ds4.dp.toNat).foldl (fun acc i => acc * 10 + ds4.digits.getD i 0) 0) = 0#64 := by
              rw [hdp0]; rfl
            rw [h0_fold] at h72
            exact Entails.trans (by sep_perm) h72
          · simp only [beq_false_of_ne hdp0, Bool.false_eq_true, ↓reduceIte]
            have hdp_pos : 0 < ds4.dp.toNat :=
              Nat.pos_of_ne_zero fun h0 => hdp0 (BitVec.eq_of_toNat_eq (by simpa using h0))
            -- Block 66 -> Block 68
            refine wpBlockTerm_enter envCtx cfg f64FromStr_l2 ab post tailPost onExit 66 _ _ _ _ rfl _ ?_
            refine wpOps_skipPure_direct rfl ?_
            apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
            have h68 := ffs_blk68_wp envCtx cfg ab post tailPost onExit hRightShift hRound
              outPtr b0 isNeg ds4 e3 buf padTail R hisNeg hwf4 hne4 hmsb4 hdp_pos hdp_le
              hbuf_len hbuf_take hpad_len hva hovf hPost61 ds4.dp.toNat 0 (Nat.zero_add _) hdp_pos
            exact Entails.trans (by sep_perm) h68

/-! ## 4. Loop 3 (`B58`–`B60`, refining `decToF64Loop3`) -/

private def ffsBlk60_p1 : List (CorePureOp × List VarId) :=
  [(.trunc .w64 .w32, [2]), (.trunc .w64 .w32, [5]), (.bin .sub .w32, [1, 0]),
   (.zext .w32 .w64, [0]), (.allocaAddr 0 0, []), (.zext .w32 .w32, [2]),
   (.const .w32 0x3c#32, []), (.bin .sub .w32, [4, 0]), (.const .w32 0#32, []),
   (.cmp .slt .w32, [1, 0])]

private def ffsBlk60_p2 : List (CorePureOp × List VarId) :=
  [(.cmp .eq .w32, [7, 3]), (.cmp .uge .w32, [8, 4]), (.ovf .subS .w32, [9, 5]),
   (.cmp .ult .w32, [10, 6]), (.zext .w32 .w32, [11]), (.trunc .w64 .w32, [16]),
   (.select (.int .w32), [2, 13, 0]), (.zext .w32 .w64, [0]), (.const .w64 0#64, []),
   (.bin .or .w64, [0, 1])]

private theorem ffsBlk60_split :
    splitPureOps (f64FromStr_l2.blocks[60]'(by decide)).ops =
      (ffsBlk60_p1 ++ ffsBlk60_p2,
        [Op.call 3 10 [15, 2],
         Op.pure (.trunc .w64 .w32) [2],
         Op.pure (.trunc .w64 .w32) [25],
         Op.pure (.bin .add .w32) [1, 0],
         Op.pure (.zext .w32 .w64) [0],
         Op.pure (.const .w32 0x3fe#32) [],
         Op.pure (.ovf .addU .w32) [2, 0]]) := rfl

private theorem ffs_blk60_eval_eq (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tlsBase : BitVec 64) (outPtr digitsPtr b0_64 : BitVec 64) (e2 : BitVec 32) :
    let initEnv : List Val :=
      [.int .w64 b0_64, .int .w64 0x3c#64, .int .w64 0xfffffc02#64,
       .int .w64 digitsPtr, .int .w64 (BitVec.zeroExtend 64 e2), .int .w64 outPtr]
    let diff : BitVec 32 := 0xfffffc02#32 - e2
    let sh32 : BitVec 32 := if BitVec.ult diff 0x3c#32 then diff else 0x3c#32
    evalPureOps symAddr ab tlsBase (ffsBlk60_p1 ++ ffsBlk60_p2) initEnv =
      [.int .w64 (0#64 ||| BitVec.zeroExtend 64 sh32), .int .w64 0#64,
       .int .w64 (BitVec.zeroExtend 64 sh32), .int .w32 sh32,
       .int .w32 (BitVec.truncate 32 (0x3c#64 : BitVec 64)), .int .w32 (BitVec.zeroExtend 32 diff),
       .bool (BitVec.ult diff 0x3c#32),
       .bool (decide (diff.toInt - (0x3c#32 : BitVec 32).toInt < -((2 ^ (32 - 1) : Nat) : Int) ∨
          ((2 ^ (32 - 1) : Nat) : Int) ≤ diff.toInt - (0x3c#32 : BitVec 32).toInt)),
       .bool (BitVec.ule 0x3c#32 diff), .bool (diff == 0x3c#32),
       .bool (BitVec.slt (diff - 0x3c#32) 0#32), .int .w32 0#32, .int .w32 (diff - 0x3c#32),
       .int .w32 0x3c#32, .int .w32 (BitVec.zeroExtend 32 diff), .int .w64 (ab 0 + 0#64),
       .int .w64 (BitVec.zeroExtend 64 diff), .int .w32 diff,
       .int .w32 e2, .int .w32 0xfffffc02#32,
       .int .w64 b0_64, .int .w64 0x3c#64, .int .w64 0xfffffc02#64,
       .int .w64 digitsPtr, .int .w64 (BitVec.zeroExtend 64 e2), .int .w64 outPtr] := by
  intro initEnv diff sh32
  have h1 : evalPureOps symAddr ab tlsBase ffsBlk60_p1 initEnv =
      [.bool (BitVec.slt (diff - 0x3c#32) 0#32), .int .w32 0#32, .int .w32 (diff - 0x3c#32),
       .int .w32 0x3c#32, .int .w32 (BitVec.zeroExtend 32 diff), .int .w64 (ab 0 + 0#64),
       .int .w64 (BitVec.zeroExtend 64 diff), .int .w32 diff,
       .int .w32 e2, .int .w32 0xfffffc02#32] ++ initEnv := by
    dsimp only [ffsBlk60_p1, initEnv, diff, evalPureOps, evalCorePureOp, evalBinOp, evalCmpPred,
      envGetList, List.map, envGet_cons_zero, envGet_cons_succ, W.bits,
      List.cons_append, List.nil_append]
    simp only [val_asInt_int, trunc32_zext64]
    rfl
  have h2 : ∀ (d : BitVec 32) (v0 v1 v2 v4 v5 v6 v8 v9 : Val) (t : List Val),
      let s := if BitVec.ult d 0x3c#32 then d else 0x3c#32
      evalPureOps symAddr ab tlsBase ffsBlk60_p2
        (v0 :: v1 :: v2 :: .int .w32 0x3c#32 :: v4 :: v5 :: v6 :: .int .w32 d :: v8 :: v9 ::
         .int .w64 b0_64 :: .int .w64 0x3c#64 :: t) =
      (.int .w64 (0#64 ||| BitVec.zeroExtend 64 s) :: .int .w64 0#64 ::
       .int .w64 (BitVec.zeroExtend 64 s) :: .int .w32 s ::
       .int .w32 (BitVec.truncate 32 (0x3c#64 : BitVec 64)) :: .int .w32 (BitVec.zeroExtend 32 d) ::
       .bool (BitVec.ult d 0x3c#32) ::
       .bool (decide (d.toInt - (0x3c#32 : BitVec 32).toInt < -((2 ^ (32 - 1) : Nat) : Int) ∨
          ((2 ^ (32 - 1) : Nat) : Int) ≤ d.toInt - (0x3c#32 : BitVec 32).toInt)) ::
       .bool (BitVec.ule 0x3c#32 d) :: .bool (d == 0x3c#32) ::
       v0 :: v1 :: v2 :: .int .w32 0x3c#32 :: v4 :: v5 :: v6 :: .int .w32 d :: v8 :: v9 ::
       .int .w64 b0_64 :: .int .w64 0x3c#64 :: t) := by
    intro d v0 v1 v2 v4 v5 v6 v8 v9 t s
    have htr : BitVec.truncate 32 (0x3c#64 : BitVec 64) = 0x3c#32 := rfl
    have hs : ∀ b : Bool,
        (if (if b = true then Val.int .w32 d else Val.int .w32 0x3c#32).ty = Ty.int .w32 then
          if b = true then Val.int .w32 d else Val.int .w32 0x3c#32 else Val.default (Ty.int .w32)) =
        Val.int .w32 (if b = true then d else 0x3c#32) := by
      intro b; cases b <;> simp [Val.ty]
    dsimp only [ffsBlk60_p2, s, evalPureOps, evalCorePureOp, evalBinOp, evalCmpPred, evalOvfPred,
      envGetList, List.map, envGet_cons_zero, envGet_cons_succ, Val.asBool, W.bits]
    simp only [val_asInt_int, htr, hs]
  rw [evalPureOps_append, h1]
  dsimp only [initEnv, List.cons_append, List.nil_append]
  rw [h2]

private theorem ffs_blk60_tail_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (P : SepProp) (sh32 e2 : BitVec 32) (outPtr digitsPtr b0_64 : BitVec 64)
    (v0 v1 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 : Val)
    (h : P ⊢ if decide (2 ^ 32 ≤ (sh32 + e2).toNat + (0x3fe#32 : BitVec 32).toNat) = true then
        wpBlockTerm arm64V4Arch .erased envCtx cfg f64FromStr_l2 ab post tailPost onExit 61
          [.int .w64 outPtr, .int .w64 (BitVec.zeroExtend 64 (sh32 + e2)),
           .int .w64 digitsPtr, .int .w64 b0_64]
      else
        wpBlockTerm arm64V4Arch .erased envCtx cfg f64FromStr_l2 ab post tailPost onExit 60
          [.int .w64 outPtr, .int .w64 (BitVec.zeroExtend 64 (sh32 + e2)),
           .int .w64 digitsPtr, .int .w64 0xfffffc02#64, .int .w64 0x3c#64, .int .w64 b0_64]) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit
          [Op.pure (.trunc .w64 .w32) [2], Op.pure (.trunc .w64 .w32) [25],
           Op.pure (.bin .add .w32) [1, 0], Op.pure (.zext .w32 .w64) [0],
           Op.pure (.const .w32 0x3fe#32) [], Op.pure (.ovf .addU .w32) [2, 0]]
          ([].reverse ++
           [v0, v1, .int .w64 (BitVec.zeroExtend 64 sh32), v3, v4, v5, v6, v7, v8, v9, v10,
            v11, v12, v13, v14, v15, v16, v17, v18, v19,
            .int .w64 b0_64, .int .w64 0x3c#64, .int .w64 0xfffffc02#64,
            .int .w64 digitsPtr, .int .w64 (BitVec.zeroExtend 64 e2), .int .w64 outPtr])
          (fun env => wpTerm arm64V4Arch .erased envCtx 60
            (wpBlockTerm arm64V4Arch .erased envCtx cfg f64FromStr_l2 ab post tailPost onExit)
            post tailPost (Term.condBr 0 61 [31, 2, 29, 26] 60 [31, 2, 29, 28, 27, 26]) env) := by
  refine wpOps_skipPure_direct rfl ?_
  apply wpOps_nil_erased; apply wpTerm_condBr_erased
  rw [List.reverse_nil, List.nil_append]; v4_eval
  rw [trunc32_zext64, trunc32_zext64]
  exact h

/-- Block 60 loop: subnormal right-shift until `e2 ≥ -1022`. -/
private theorem ffs_blk60_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (hRightShift : ∀ ds sh, envCtx.calls 3 (ccId_gpr 2 0) (decRightShiftV4Spec (ab 0) ds sh))
    (hLeftShift : ∀ ds sh, envCtx.calls 4 (ccId_gpr 2 0) (decLeftShiftV4Spec (ab 0) ds sh))
    (hRound : ∀ ds, envCtx.calls 5 (ccId_gpr 1 1) (decRoundV4Spec (ab 0) ds))
    (outPtr : BitVec 64) (b0 : BitVec 8) (isNeg : Bool) (R : SepProp)
    (hisNeg : (BitVec.zeroExtend 32 b0 == 45#32) = isNeg) :
    ∀ (fuel : Nat) (ds : PureDecSeq) (e2 : BitVec 32),
      ds.WF →
      e2.toInt < -1022 →
      -4000 ≤ e2.toInt →
      e2.toInt + 60 * (fuel : Int) ≥ -1022 →
      (∀ dsFinal : PureDecSeq,
        let (ds3, e3) := decToF64Loop3 fuel ds e2
        let rawBits := ffsFromBlk61Bits ds3 e3
        let finalBits := if isNeg then PureFp.fpNeg64 rawBits else rawBits
        (ptsTo outPtr .full [0#8] ∗ ptsToUninit (outPtr + 1#64) 7 ∗
         ptsToU64 (outPtr + 8#64) .full finalBits ∗ DecimalSeqAt (ab 0) .full dsFinal ∗ R) ⊢ post []) →
      (ptsToUninit outPtr 16 ∗ DecimalSeqAt (ab 0) .full ds ∗ R) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg f64FromStr_l2 ab post tailPost onExit 60
          [.int .w64 outPtr, .int .w64 (BitVec.zeroExtend 64 e2), .int .w64 (ab 0 + 8#64),
           .int .w64 0xfffffc02#64, .int .w64 0x3c#64, .int .w64 (BitVec.zeroExtend 64 b0)] := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ hlt _ hge; omega
  | succ fuel' ih =>
    intro ds e2 hwf hlt hlo hge hPost
    let diffBv : BitVec 32 := 0xfffffc02#32 - e2
    let diffNat : Nat := diffBv.toNat
    have hdiff_toNat : diffNat = (-1022 - e2.toInt).toNat := by
      dsimp only [diffNat, diffBv]
      have htoI : (0xfffffc02#32 - e2).toInt = -1022 - e2.toInt := by
        rw [BitVec.toInt_sub, show (0xfffffc02#32 : BitVec 32).toInt = -1022 from rfl,
            show (2 ^ 32 : Nat) = 4294967296 from rfl, Int.bmod_eq_of_le (by omega) (by omega)]
      have hi := BitVec.toInt_eq_toNat_cond (0xfffffc02#32 - e2)
      rw [htoI, show (2 ^ 32 : Nat) = 4294967296 from rfl] at hi
      split at hi <;> omega
    let shNat : Nat := if diffNat < 60 then diffNat else 60
    have hsh_ge1 : 1 ≤ shNat := by dsimp [shNat]; split <;> omega
    have hsh_le60 : shNat ≤ 60 := by dsimp [shNat]; split <;> omega
    have hsh32 : (if BitVec.ult diffBv 0x3c#32 then diffBv else 0x3c#32) = BitVec.ofNat 32 shNat := by
      have hult : BitVec.ult diffBv 0x3c#32 = decide (diffNat < 60) := by
        rw [BitVec.ult]; rfl
      rw [hult]
      dsimp only [shNat]
      by_cases h : diffNat < 60
      · simp only [h, decide_true, ↓reduceIte]
        exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : diffNat < 2 ^ 32)])
      · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hsh64 : BitVec.zeroExtend 64 (BitVec.ofNat 32 shNat) = BitVec.ofNat 64 shNat := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth_of_le (by decide),
          BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : shNat < 2 ^ 32), Nat.mod_eq_of_lt (by omega : shNat < 2 ^ 64)]
    let ds' := pureDecimalRightShift ds shNat
    let e2' := e2 + BitVec.ofNat 32 shNat
    have he2'_toInt : e2'.toInt = e2.toInt + (shNat : Int) := by
      dsimp only [e2']
      have hsh_toI : (BitVec.ofNat 32 shNat).toInt = (shNat : Int) := by
        rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : shNat < 2 ^ 32)]
        simp [show 2 * shNat < 2 ^ 32 by omega]
      rw [BitVec.toInt_add, hsh_toI, show (2 ^ 32 : Nat) = 4294967296 from rfl,
          Int.bmod_eq_of_le (by omega) (by omega)]
    have he2'_le : e2'.toInt ≤ -1022 := by
      rw [he2'_toInt]; dsimp [shNat]; split <;> omega
    have hloop_step : decToF64Loop3 (fuel' + 1) ds e2 = decToF64Loop3 fuel' ds' e2' := by
      have hc : (-1022 : BitVec 32) = 0xfffffc02#32 := by decide
      have hsh_eq : (if (-1022 - e2).toNat < 60 then (-1022 - e2).toNat else 60) = shNat := by
        rw [hc]
      conv => lhs; unfold decToF64Loop3
      simp only [hlt, ↓reduceIte]
      rw [hsh_eq]
    -- Enter Block 60
    refine wpBlockTerm_enter envCtx cfg f64FromStr_l2 ab post tailPost onExit 60 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct ffsBlk60_split ?_
    have hRev60 : List.reverse
        [Val.int W.w64 outPtr, Val.int W.w64 (BitVec.zeroExtend 64 e2), Val.int W.w64 (ab 0 + 8#64),
         Val.int W.w64 0xfffffc02#64, Val.int W.w64 0x3c#64, Val.int W.w64 (BitVec.zeroExtend 64 b0)] =
        [Val.int W.w64 (BitVec.zeroExtend 64 b0), Val.int W.w64 0x3c#64, Val.int W.w64 0xfffffc02#64,
         Val.int W.w64 (ab 0 + 8#64), Val.int W.w64 (BitVec.zeroExtend 64 e2), Val.int W.w64 outPtr] := rfl
    rw [hRev60, ffs_blk60_eval_eq, hsh32]
    -- Call right_shift(ab 0, shNat)
    refine Entails.trans ?_
      (wpOps_cons_call_erased envCtx cfg ab onExit 3 10 [15, 2] _ _ _
        (decRightShiftV4Spec (ab 0) ds shNat) (ptsToUninit outPtr 16 ∗ R) (hRightShift ds shNat) ?_)
    · dsimp only [decRightShiftV4Spec]; v4_eval
      refine Entails.trans (by sep_perm :
          _ ⊢ (emp ∗ DecimalSeqAt (ab 0) .full ds) ∗ (ptsToUninit outPtr 16 ∗ R)) ?_
      exact sepConj_mono_left _ (sepConj_mono_left _
        (pure_intro ⟨by simp [BitVec.add_zero, hsh64], hsh_ge1, hsh_le60, hwf⟩))
    intro rets
    dsimp only [decRightShiftV4Spec]
    refine Entails.trans (by sep_perm : _ ⊢ ⌜rets = []⌝ ∗ ⌜ds'.WF⌝ ∗ DecimalSeqAt (ab 0) .full ds' ∗ (ptsToUninit outPtr 16 ∗ R)) ?_
    refine pure_sepConj_elim_left fun hrets => ?_; subst hrets
    refine pure_sepConj_elim_left fun hwf' => ?_
    refine ffs_blk60_tail_wp envCtx cfg ab post tailPost onExit _
      (BitVec.ofNat 32 shNat) e2 outPtr (ab 0 + 8#64) (BitVec.zeroExtend 64 b0)
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_
    rw [BitVec.add_comm (BitVec.ofNat 32 shNat) e2]
    have he2'_toNat : (e2'.toNat : Int) = 4294967296 + e2'.toInt := by
      have hi := BitVec.toInt_eq_toNat_cond e2'
      rw [show (2 ^ 32 : Nat) = 4294967296 from rfl] at hi
      split at hi <;> omega
    have hcond60 : decide (2 ^ 32 ≤ e2'.toNat + (0x3fe#32 : BitVec 32).toNat) = decide (e2'.toInt = -1022) := by
      have h1022 : (0x3fe#32 : BitVec 32).toNat = 1022 := rfl
      have h232 : (2 ^ 32 : Nat) = 4294967296 := rfl
      rw [h1022, h232]
      by_cases h : e2'.toInt = -1022
      · simp [h]; omega
      · simp [h]; omega
    change _ ⊢ if decide (2 ^ 32 ≤ e2'.toNat + (0x3fe#32 : BitVec 32).toNat) = true then _ else _
    rw [hcond60]
    by_cases hdone : e2'.toInt = -1022
    · simp only [hdone, decide_true, ↓reduceIte]
      refine Entails.trans (by sep_perm :
          _ ⊢ ptsToUninit outPtr 16 ∗ DecimalSeqAt (ab 0) .full ds' ∗ R) ?_
      have hloop_done : decToF64Loop3 (fuel' + 1) ds e2 = (ds', e2') := by
        rw [hloop_step]
        cases fuel' with
        | zero => rfl
        | succ k =>
          conv => lhs; unfold decToF64Loop3
          simp [hdone]
      refine ffs_blk61_wp envCtx cfg ab post tailPost onExit hRightShift hLeftShift hRound
        outPtr b0 isNeg ds' e2' R hisNeg hwf' ?_
      intro dsFinal
      have hp := hPost dsFinal
      rw [hloop_done] at hp
      exact hp
    · simp only [hdone, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hsh60 : shNat = 60 := by
        by_cases hlt60 : diffNat < 60 <;> simp only [shNat, hlt60, ↓reduceIte] at he2'_toInt ⊢ <;> omega
      refine Entails.trans (by sep_perm :
          _ ⊢ ptsToUninit outPtr 16 ∗ DecimalSeqAt (ab 0) .full ds' ∗ R) ?_
      refine ih ds' e2' hwf' (by omega) (by omega) (by omega) ?_
      intro dsFinal
      have hp := hPost dsFinal
      rw [hloop_step] at hp
      exact hp

/-- Block 58 -> Block 59/60/61: decrement `e2Raw` and run Loop 3 + `left_shift 53` + round + pack. -/
theorem ffs_blk58_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (hRightShift : ∀ ds sh, envCtx.calls 3 (ccId_gpr 2 0) (decRightShiftV4Spec (ab 0) ds sh))
    (hLeftShift : ∀ ds sh, envCtx.calls 4 (ccId_gpr 2 0) (decLeftShiftV4Spec (ab 0) ds sh))
    (hRound : ∀ ds, envCtx.calls 5 (ccId_gpr 1 1) (decRoundV4Spec (ab 0) ds))
    (outPtr : BitVec 64) (b0 : BitVec 8) (isNeg : Bool)
    (ds2 : PureDecSeq) (e2Raw : BitVec 32) (R : SepProp)
    (hisNeg : (BitVec.zeroExtend 32 b0 == 45#32) = isNeg)
    (hwf2 : ds2.WF)
    (he2Raw_lo : -3000 ≤ e2Raw.toInt) (he2Raw_hi : e2Raw.toInt ≤ 3000)
    (hPost : ∀ dsFinal : PureDecSeq,
      let e2 := e2Raw - 1#32
      let (ds3, e3) := if e2.toInt < -1022 then decToF64Loop3 64 ds2 e2 else (ds2, e2)
      let rawBits := ffsFromBlk61Bits ds3 e3
      let finalBits := if isNeg then PureFp.fpNeg64 rawBits else rawBits
      (ptsTo outPtr .full [0#8] ∗ ptsToUninit (outPtr + 1#64) 7 ∗
       ptsToU64 (outPtr + 8#64) .full finalBits ∗ DecimalSeqAt (ab 0) .full dsFinal ∗ R) ⊢ post []) :
    (ptsToUninit outPtr 16 ∗ DecimalSeqAt (ab 0) .full ds2 ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg f64FromStr_l2 ab post tailPost onExit 58
        [.int .w64 outPtr, .int .w64 (ab 0 + 8#64), .int .w64 (BitVec.zeroExtend 64 e2Raw),
         .int .w64 (BitVec.zeroExtend 64 b0)] := by
  let e2 : BitVec 32 := e2Raw - 1#32
  have he2_toInt : e2.toInt = e2Raw.toInt - 1 := by
    dsimp only [e2]
    rw [BitVec.toInt_sub, show (1#32 : BitVec 32).toInt = 1 from rfl,
        show (2 ^ 32 : Nat) = 4294967296 from rfl, Int.bmod_eq_of_le (by omega) (by omega)]
  refine wpBlockTerm_enter envCtx cfg f64FromStr_l2 ab post tailPost onExit 58 _ _ _ _ rfl _ ?_
  refine wpOps_skipPure_direct rfl ?_
  apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
  rw [trunc32_zext64]
  have hne_0 : (e2 + 0x000003ff#32 != 0#32) = decide (e2.toInt ≠ -1023) := by
    have hadd_toI : (e2 + 0x000003ff#32).toInt = e2.toInt + 1023 := by
      rw [BitVec.toInt_add, show (0x000003ff#32 : BitVec 32).toInt = 1023 from rfl,
          show (2 ^ 32 : Nat) = 4294967296 from rfl, Int.bmod_eq_of_le (by omega) (by omega)]
    by_cases h : e2.toInt = -1023
    · have hz : e2 + 0x000003ff#32 = 0#32 := BitVec.eq_of_toInt_eq (by rw [hadd_toI, h]; rfl)
      simp [hz, h]
    · have hnz : e2 + 0x000003ff#32 ≠ 0#32 := by
        intro hc; have ht := congrArg BitVec.toInt hc; rw [hadd_toI] at ht; change e2.toInt + 1023 = 0 at ht; omega
      simp [bne_iff_ne.mpr hnz, h]
  have hcond58 :
      ((e2 + 0x000003ff#32 != 0#32) &&
        !(BitVec.slt (e2 + 0x000003ff#32) 0#32 !=
          decide (e2.toInt + (0x000003ff#32 : BitVec 32).toInt < -2147483648 ∨
            2147483648 ≤ e2.toInt + (0x000003ff#32 : BitVec 32).toInt))) =
      decide (¬(e2.toInt < -1022)) := by
    rw [hne_0, bv32_addS_xor_slt e2 0x000003ff#32
      (by change -2147483648 ≤ e2.toInt + 1023; omega)
      (by change e2.toInt + 1023 < 2147483648; omega)]
    change (decide (e2.toInt ≠ -1023) && !decide (e2.toInt + 1023 < 0)) = decide (¬e2.toInt < -1022)
    by_cases h : e2.toInt < -1022 <;> by_cases h2 : e2.toInt = -1023 <;> simp [h, h2] <;> omega
  change _ ⊢ if ((e2 + 0x000003ff#32 != 0#32) &&
      !(BitVec.slt (e2 + 0x000003ff#32) 0#32 !=
        decide (e2.toInt + (0x000003ff#32 : BitVec 32).toInt < -2147483648 ∨
          2147483648 ≤ e2.toInt + (0x000003ff#32 : BitVec 32).toInt))) = true then _ else _
  rw [hcond58]
  by_cases hlt : e2.toInt < -1022
  · simp only [hlt, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
    -- Block 59 -> Block 60
    refine wpBlockTerm_enter envCtx cfg f64FromStr_l2 ab post tailPost onExit 59 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
    refine ffs_blk60_wp envCtx cfg ab post tailPost onExit hRightShift hLeftShift hRound
      outPtr b0 isNeg R hisNeg 64 ds2 e2 hwf2 hlt (by omega) (by omega) ?_
    intro dsFinal
    have hp := hPost dsFinal
    dsimp only at hp
    have hlt' : (e2Raw - 1#32).toInt < -1022 := hlt
    simp only [hlt', ↓reduceIte] at hp
    exact hp
  · simp only [hlt, not_false_eq_true, decide_true, ↓reduceIte]
    refine ffs_blk61_wp envCtx cfg ab post tailPost onExit hRightShift hLeftShift hRound
      outPtr b0 isNeg ds2 e2 R hisNeg hwf2 ?_
    intro dsFinal
    have hp := hPost dsFinal
    dsimp only at hp
    have hlt' : ¬(e2Raw - 1#32).toInt < -1022 := hlt
    simp only [hlt', ↓reduceIte] at hp
    exact hp

end VerifiedLibraries.RustStd
