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
import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltFromStrSlowTailV4

set_option autoImplicit false

/-! # `f64::from_str` Slow-Path V4 WP (`B34`–`B36`, `B43`–`B57`)

Proves the decimal slow path (`parse_decimal_seq`, extreme-exponent cutoffs,
Loop 1 right-shifts, and Loop 2 left-shifts) of `f64FromStr_l2`, exiting into
`ffs_blk58_wp` (Loop 3 + `left_shift 53` + inlined round + pack).
-/

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.RustStd.Pure.Float
open VerifiedLibraries.RustStd.Pure.Float.Dec2Flt

/-! ## 1. Pure Loop Measure & Arithmetic Helpers -/

private theorem shiftTable_bounds {k : Nat} (hk1 : 1 ≤ k) (hk18 : k ≤ 18) :
    1 ≤ (shiftTable k).toNat ∧ (shiftTable k).toNat ≤ 60 := by
  have hchk : (List.range 18).all (fun i =>
      let s := (shiftTable (i + 1)).toNat
      decide (1 ≤ s) && decide (s ≤ 60)) = true := by decide +kernel
  have h := List.all_eq_true.mp hchk (k - 1) (List.mem_range.mpr (by omega))
  rw [show k - 1 + 1 = k by omega] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

private theorem decLoop1Measure_le_20 {ds : PureDecSeq} (hdp : ds.dp.toInt ≤ 309) :
    decLoop1Measure ds ≤ 20 := by
  unfold decLoop1Measure
  split
  · omega
  · split
    · split <;> omega
    · omega

private theorem decToF64Loop1_fuel_ge :
    ∀ (f1 f2 : Nat) (ds : PureDecSeq) (exp2 : BitVec 32) (ds1 : PureDecSeq) (e1 : BitVec 32),
      f1 ≤ f2 →
      decToF64Loop1 f1 ds exp2 = some (ds1, e1) →
      ds1.dp.toInt ≤ 0 →
      decToF64Loop1 f2 ds exp2 = some (ds1, e1)
  | 0, f2, ds, exp2, ds1, e1, _, h1, hle0 => by
    simp only [decToF64Loop1, Option.some.injEq, Prod.mk.injEq] at h1
    rcases h1 with ⟨rfl, rfl⟩
    cases f2 with
    | zero => rfl
    | succ f2' =>
      unfold decToF64Loop1
      simp only [show ¬(ds.dp.toInt > 0) by omega, ↓reduceIte]
  | f1 + 1, 0, _, _, _, _, hle, _, _ => absurd hle (Nat.not_succ_le_zero _)
  | f1 + 1, f2 + 1, ds, exp2, ds1, e1, hle, h1, hle0 => by
    unfold decToF64Loop1 at h1 ⊢
    by_cases hpos : ds.dp.toInt > 0
    · simp only [hpos, ↓reduceIte] at h1 ⊢
      let sh := if ds.dp.toInt < 19 then (shiftTable ds.dp.toNat).toNat else 60
      let ds' := pureDecimalRightShift ds sh
      change (if ds'.dp.toInt ≤ -2048 then none else decToF64Loop1 f1 ds' (exp2 + BitVec.ofNat 32 sh)) =
        some (ds1, e1) at h1
      change (if ds'.dp.toInt ≤ -2048 then none else decToF64Loop1 f2 ds' (exp2 + BitVec.ofNat 32 sh)) =
        some (ds1, e1)
      by_cases hu : ds'.dp.toInt ≤ -2048
      · simp only [hu, ↓reduceIte] at h1; cases h1
      · simp only [hu, ↓reduceIte] at h1 ⊢
        exact decToF64Loop1_fuel_ge f1 f2 ds' _ ds1 e1 (by omega) h1 hle0
    · simp only [hpos, ↓reduceIte] at h1 ⊢; exact h1

private theorem decLoop2Measure_le_22 {ds : PureDecSeq} (hlo : -324 ≤ ds.dp.toInt) :
    decLoop2Measure ds ≤ 22 := by
  unfold decLoop2Measure
  split
  · omega
  · split
    · split <;> omega
    · split
      · split <;> omega
      · omega

private theorem decToF64Loop2_fuel_ge :
    ∀ (f1 f2 : Nat) (ds : PureDecSeq) (exp2 : BitVec 32) (ds2 : PureDecSeq) (e2 : BitVec 32),
      f1 ≤ f2 →
      decToF64Loop2 f1 ds exp2 = some (ds2, e2) →
      ds2.dp = 0#32 →
      ds2.digits.getD 0 0 > 4 →
      decToF64Loop2 f2 ds exp2 = some (ds2, e2)
  | 0, f2, ds, exp2, ds2, e2, _, h1, hdp0, hd0 => by
    simp only [decToF64Loop2, Option.some.injEq, Prod.mk.injEq] at h1
    rcases h1 with ⟨rfl, rfl⟩
    cases f2 with
    | zero => rfl
    | succ f2' =>
      unfold decToF64Loop2
      have hlt1 : ds.dp.toInt < 1 := by rw [hdp0]; decide
      have hbeq0 : (ds.dp == 0#32) = true := by simp [hdp0]
      simp only [hlt1, hbeq0, ↓reduceIte, hd0]
  | f1 + 1, 0, _, _, _, _, hle, _, _, _ => absurd hle (Nat.not_succ_le_zero _)
  | f1 + 1, f2 + 1, ds, exp2, ds2, e2, hle, h1, hdp0, hd0 => by
    unfold decToF64Loop2 at h1 ⊢
    by_cases hlt1 : ds.dp.toInt < 1
    · simp only [hlt1, ↓reduceIte] at h1 ⊢
      by_cases hb0 : (ds.dp == 0#32) = true
      · simp only [hb0, ↓reduceIte] at h1 ⊢
        by_cases hg4 : ds.digits.getD 0 0 > 4
        · simp only [hg4, ↓reduceIte] at h1 ⊢; exact h1
        · simp only [hg4, ↓reduceIte] at h1 ⊢
          let sh := if ds.digits.getD 0 0 < 2 then 2 else 1
          let ds' := pureDecimalLeftShift ds sh
          change (if ds'.dp.toInt > 2047 then none else decToF64Loop2 f1 ds' (exp2 - BitVec.ofNat 32 sh)) =
            some (ds2, e2) at h1
          change (if ds'.dp.toInt > 2047 then none else decToF64Loop2 f2 ds' (exp2 - BitVec.ofNat 32 sh)) =
            some (ds2, e2)
          by_cases ho : ds'.dp.toInt > 2047
          · simp only [ho, ↓reduceIte] at h1; cases h1
          · simp only [ho, ↓reduceIte] at h1 ⊢
            exact decToF64Loop2_fuel_ge f1 f2 ds' _ ds2 e2 (by omega) h1 hdp0 hd0
      · simp only [hb0, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
        let negDp := (-ds.dp).toNat
        let sh := if negDp < 19 then (shiftTable negDp).toNat else 60
        let ds' := pureDecimalLeftShift ds sh
        change (if ds'.dp.toInt > 2047 then none else decToF64Loop2 f1 ds' (exp2 - BitVec.ofNat 32 sh)) =
          some (ds2, e2) at h1
        change (if ds'.dp.toInt > 2047 then none else decToF64Loop2 f2 ds' (exp2 - BitVec.ofNat 32 sh)) =
          some (ds2, e2)
        by_cases ho : ds'.dp.toInt > 2047
        · simp only [ho, ↓reduceIte] at h1; cases h1
        · simp only [ho, ↓reduceIte] at h1 ⊢
          exact decToF64Loop2_fuel_ge f1 f2 ds' _ ds2 e2 (by omega) h1 hdp0 hd0
    · simp only [hlt1, ↓reduceIte] at h1 ⊢; exact h1

private theorem neg_dp_toNat_props {dp : BitVec 32}
    (hlo : -2047 ≤ dp.toInt) (hhi : dp.toInt ≤ -1) :
    1 ≤ (-dp).toNat ∧ (-dp).toNat ≤ 2047 ∧ ((-dp).toNat : Int) = -dp.toInt ∧
      0#32 - dp = -dp := by
  have hzsub : 0#32 - dp = -dp := BitVec.zero_sub dp
  have hne_min : dp ≠ BitVec.intMin 32 := by
    intro h; rw [h] at hlo; revert hlo; decide
  have hneg_int : (-dp).toInt = -dp.toInt := BitVec.toInt_neg_of_ne_intMin hne_min
  have hmsb : (-dp).msb = false := by
    rw [BitVec.msb_eq_toInt]; exact decide_eq_false (by omega)
  have hnat_int : ((-dp).toNat : Int) = -dp.toInt := by
    rw [← BitVec.toInt_eq_toNat_of_msb hmsb, hneg_int]
  exact ⟨by omega, by omega, hnat_int, hzsub⟩

private theorem bv32_addS_xor_slt (x c : BitVec 32)
    (hlo : -2147483648 ≤ x.toInt + c.toInt) (hhi : x.toInt + c.toInt < 2147483648) :
    (BitVec.slt (x + c) 0#32 !=
      decide (x.toInt + c.toInt < -2147483648 ∨ 2147483648 ≤ x.toInt + c.toInt)) =
      decide (x.toInt + c.toInt < 0) := by
  have hno : ¬(x.toInt + c.toInt < -2147483648 ∨ 2147483648 ≤ x.toInt + c.toInt) := by omega
  have htoI : (x + c).toInt = x.toInt + c.toInt := by
    rw [BitVec.toInt_add, show (2 ^ 32 : Nat) = 4294967296 from rfl,
        Int.bmod_eq_of_le (by omega) (by omega)]
  rw [decide_eq_false hno, Bool.bne_false, BitVec.slt_eq_decide, htoI]
  rfl

private theorem trunc32_zext64 (x : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 x) = x := by
  ext i hi; simp [BitVec.truncate_eq_setWidth]

private theorem zext64_ofNat_lt8 (n : Nat) (hn : n < 2 ^ 8) :
    BitVec.zeroExtend 64 (BitVec.ofNat 8 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth_of_le (by decide),
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
      Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]

private theorem buf_getD0_digit {digits : List Nat} {buf : List (BitVec 8)}
    (hbuf_take : List.take digits.length buf = digits.map (BitVec.ofNat 8))
    (hne : digits ≠ []) :
    buf.getD 0 0#8 = BitVec.ofNat 8 (digits.getD 0 0) := by
  have hpos : 0 < digits.length := List.length_pos_iff.mpr hne
  have htake := congrArg (fun l => l.getD 0 0#8) hbuf_take
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hpos,
    List.getElem?_map, List.getElem?_eq_getElem hpos, Option.map_some, Option.getD_some] at htake
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hpos, Option.getD_some]
  exact htake

/-! ## 2. Loop 2 (`B50`–`B57`) -/

private theorem ffs_blk50_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (hRightShift : ∀ ds sh, envCtx.calls 3 (ccId_gpr 2 0) (decRightShiftV4Spec (ab 0) ds sh))
    (hLeftShift : ∀ ds sh, envCtx.calls 4 (ccId_gpr 2 0) (decLeftShiftV4Spec (ab 0) ds sh))
    (hRound : ∀ ds, envCtx.calls 5 (ccId_gpr 1 1) (decRoundV4Spec (ab 0) ds))
    (outPtr shiftTabAddr : BitVec 64) (shiftBytes : List (BitVec 8))
    (b0 : BitVec 8) (isNeg : Bool)
    (ds2 : PureDecSeq) (e2Raw : BitVec 32) (R : SepProp)
    (hisNeg : (BitVec.zeroExtend 32 b0 == 45#32) = isNeg)
    (hShiftLen : shiftBytes.length = 19)
    (hShiftGet : ∀ k, k < 19 → shiftBytes.getD k 0#8 = shiftTable k)
    (hds2_dp : ds2.dp = 0#32) (hds2_d0 : ds2.digits.getD 0 0 > 4)
    (he2_lo : -3000 ≤ e2Raw.toInt) (he2_hi : e2Raw.toInt ≤ 3000)
    (hPost : ∀ dsFinal : PureDecSeq,
      let e2 := e2Raw - 1#32
      let (ds3, e3) := if e2.toInt < -1022 then decToF64Loop3 64 ds2 e2 else (ds2, e2)
      let rawBits := ffsFromBlk61Bits ds3 e3
      let finalBits := if isNeg then PureFp.fpNeg64 rawBits else rawBits
      (ptsTo outPtr .full [0#8] ∗ ptsToUninit (outPtr + 1#64) 7 ∗
       ptsToU64 (outPtr + 8#64) .full finalBits ∗ DecimalSeqAt (ab 0) .full dsFinal ∗
       ptsTo shiftTabAddr .discarded shiftBytes ∗ R) ⊢ post []) :
    ∀ (fuel : Nat) (ds : PureDecSeq) (exp2 : BitVec 32),
      ds.WF →
      ds.digits ≠ [] →
      -2047 ≤ ds.dp.toInt →
      ds.dp.toInt < 1 →
      decToF64Loop2 fuel ds exp2 = some (ds2, e2Raw) →
      (ptsToUninit outPtr 16 ∗ DecimalSeqAt (ab 0) .full ds ∗
       ptsTo shiftTabAddr .discarded shiftBytes ∗ R) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg f64FromStr_l2 ab post tailPost onExit 50
          [.int .w64 (BitVec.zeroExtend 64 ds.dp), .int .w64 outPtr, .int .w64 shiftTabAddr,
           .int .w64 (ab 0 + 8#64), .int .w64 (BitVec.zeroExtend 64 exp2),
           .int .w64 1#64, .int .w64 (BitVec.zeroExtend 64 b0)] := by
  intro fuel
  induction fuel with
  | zero =>
    intro ds exp2 hwf hne _ _ hloop
    simp only [decToF64Loop2, Option.some.injEq, Prod.mk.injEq] at hloop
    rcases hloop with ⟨rfl, rfl⟩
    refine wpBlockTerm_enter envCtx cfg f64FromStr_l2 ab post tailPost onExit 50 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
    rw [trunc32_zext64, hds2_dp]; simp only [beq_self_eq_true, ↓reduceIte]
    -- Block 53: load d0 > 4 -> Block 58
    refine wpBlockTerm_enter envCtx cfg f64FromStr_l2 ab post tailPost onExit 53 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_; v4_eval
    refine Entails.trans (by sep_perm :
        _ ⊢ DecimalSeqAt (ab 0) .full ds ∗ (ptsToUninit outPtr 16 ∗ ptsTo shiftTabAddr .discarded shiftBytes ∗ R)) ?_
    rw [decimalSeqAt_def, sepExists_sepConj_left]; refine sepExists_elim fun buf => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun padTail => ?_
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨hlen, hbuf_len, hbuf_take, hpad_len, hva⟩ => ?_
    have hPack :
        (ptsToU64 (ab 0) .full (BitVec.ofNat 64 ds.digits.length) ∗
         ptsTo (ab 0 + 8#64) .full buf ∗ ptsToU32 (ab 0 + 776#64) .full ds.dp ∗
         ptsToU8 (ab 0 + 780#64) .full (if ds.truncated then 1#8 else 0#8) ∗
         ptsTo (ab 0 + 781#64) .full padTail) ⊢ DecimalSeqAt (ab 0) .full ds := by
      rw [decimalSeqAt_def]
      refine Entails.trans ?_ (sepExists_intro _ buf)
      refine Entails.trans ?_ (sepExists_intro _ padTail)
      exact Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
        (sepConj_mono (pure_intro ⟨hlen, hbuf_len, hbuf_take, hpad_len, hva⟩) (Entails.refl _))
    have hpos : 0 < ds.digits.length := List.length_pos_iff.mpr hne
    have hd0_lt10 : ds.digits.getD 0 0 < 10 := by
      have hmem : ds.digits[0]'hpos ∈ ds.digits := List.getElem_mem ..
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos, Option.getD_some]
      exact hwf.lt10 _ hmem
    refine Entails.trans (by sep_perm :
        _ ⊢ ptsTo (ab 0 + 8#64) .full buf ∗
          (ptsToUninit outPtr 16 ∗ ptsToU64 (ab 0) .full (BitVec.ofNat 64 ds.digits.length) ∗
           ptsToU32 (ab 0 + 776#64) .full ds.dp ∗
           ptsToU8 (ab 0 + 780#64) .full (if ds.truncated then 1#8 else 0#8) ∗
           ptsTo (ab 0 + 781#64) .full padTail ∗ ptsTo shiftTabAddr .discarded shiftBytes ∗ R)) ?_
    refine wpOps_load_byte_at_erased envCtx cfg ab onExit 0 _ _ _ _ (ab 0 + 8#64) .full buf 0
      (by v4_eval; simp [BitVec.add_zero]) (by omega) ?_
    rw [buf_getD0_digit hbuf_take hne]
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
    have hugt : BitVec.ult 4#32 (BitVec.zeroExtend 32 (BitVec.ofNat 8 (ds.digits.getD 0 0))) = true := by
      rw [BitVec.ult, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth_of_le (by decide),
          show (4#32 : BitVec 32).toNat = 4 from rfl, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : ds.digits.getD 0 0 < 2 ^ 8)]
      exact decide_eq_true (by omega)
    rw [hugt]; simp only [↓reduceIte]
    refine Entails.trans (by sep_perm :
        _ ⊢ ptsToUninit outPtr 16 ∗
          (ptsToU64 (ab 0) .full (BitVec.ofNat 64 ds.digits.length) ∗
           ptsTo (ab 0 + 8#64) .full buf ∗ ptsToU32 (ab 0 + 776#64) .full ds.dp ∗
           ptsToU8 (ab 0 + 780#64) .full (if ds.truncated then 1#8 else 0#8) ∗
           ptsTo (ab 0 + 781#64) .full padTail) ∗
          (ptsTo shiftTabAddr .discarded shiftBytes ∗ R)) ?_
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hPack)) ?_
    exact ffs_blk58_wp envCtx cfg ab post tailPost onExit hRightShift hLeftShift hRound
      outPtr b0 isNeg ds exp2 (ptsTo shiftTabAddr .discarded shiftBytes ∗ R)
      hisNeg hwf he2_lo he2_hi hPost
  | succ fuel' ih =>
    intro ds exp2 hwf hne hdp_lo hdp_lt1 hloop
    -- Helper for Block 56 -> Block 57 -> Block 50 (when not exiting at B53)
    have hBlk56 :
        ∀ (sh : Nat) (hsh_ge1 : 1 ≤ sh) (hsh_le60 : sh ≤ 60)
          (hstep :
            let ds' := pureDecimalLeftShift ds sh
            (if ds'.dp.toInt > 2047 then none
             else decToF64Loop2 fuel' ds' (exp2 - BitVec.ofNat 32 sh)) = some (ds2, e2Raw)),
        (ptsToUninit outPtr 16 ∗ DecimalSeqAt (ab 0) .full ds ∗
         ptsTo shiftTabAddr .discarded shiftBytes ∗ R) ⊢
          wpBlockTerm arm64V4Arch .erased envCtx cfg f64FromStr_l2 ab post tailPost onExit 56
            [.int .w64 outPtr, .int .w64 (BitVec.ofNat 64 sh), .int .w64 shiftTabAddr,
             .int .w64 (ab 0 + 8#64), .int .w64 (BitVec.zeroExtend 64 exp2),
             .int .w64 1#64, .int .w64 (BitVec.zeroExtend 64 b0)] := by
      intro sh hsh_ge1 hsh_le60 hstep
      let ds' := pureDecimalLeftShift ds sh
      have hnot_over : ¬(ds'.dp.toInt > 2047) := by
        intro ho; simp only [ds', ho, ↓reduceIte] at hstep; cases hstep
      have hloop' : decToF64Loop2 fuel' ds' (exp2 - BitVec.ofNat 32 sh) = some (ds2, e2Raw) := by
        simpa only [ds', hnot_over, ↓reduceIte] using hstep
      have hself := pureDecimalLeftShift_approx_self hwf hne hsh_ge1 hsh_le60 hdp_lo (by omega)
      refine wpBlockTerm_enter envCtx cfg f64FromStr_l2 ab post tailPost onExit 56 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_; v4_eval
      -- Call left_shift(ab 0, sh)
      refine Entails.trans ?_
        (wpOps_cons_call_erased envCtx cfg ab onExit 4 10 [2, 0] _ _ _
          (decLeftShiftV4Spec (ab 0) ds sh)
          (ptsToUninit outPtr 16 ∗ ptsTo shiftTabAddr .discarded shiftBytes ∗ R)
          (hLeftShift ds sh) ?_)
      · dsimp only [decLeftShiftV4Spec]; v4_eval
        refine Entails.trans (by sep_perm :
            _ ⊢ (emp ∗ DecimalSeqAt (ab 0) .full ds) ∗
              (ptsToUninit outPtr 16 ∗ ptsTo shiftTabAddr .discarded shiftBytes ∗ R)) ?_
        exact sepConj_mono_left _ (sepConj_mono_left _
          (pure_intro ⟨by simp [BitVec.add_zero, BitVec.zero_or], hsh_ge1, hsh_le60, hwf⟩))
      intro rets
      dsimp only [decLeftShiftV4Spec]
      refine Entails.trans (by sep_perm :
          _ ⊢ ⌜rets = []⌝ ∗ ⌜ds'.WF⌝ ∗ DecimalSeqAt (ab 0) .full ds' ∗
            (ptsToUninit outPtr 16 ∗ ptsTo shiftTabAddr .discarded shiftBytes ∗ R)) ?_
      refine pure_sepConj_elim_left fun hrets => ?_; subst hrets
      refine pure_sepConj_elim_left fun hwf' => ?_
      refine wpOps_skipPure_direct rfl ?_; v4_eval
      -- Open DecimalSeqAt to load dp' at ab 0 + 776
      rw [decimalSeqAt_def, sepExists_sepConj_left]; refine sepExists_elim fun buf' => ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun padTail' => ?_
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hlen', hbuf'_len, hbuf'_take, hpad'_len, hva'⟩ => ?_
      have hPack' :
          (ptsToU64 (ab 0) .full (BitVec.ofNat 64 ds'.digits.length) ∗
           ptsTo (ab 0 + 8#64) .full buf' ∗ ptsToU32 (ab 0 + 776#64) .full ds'.dp ∗
           ptsToU8 (ab 0 + 780#64) .full (if ds'.truncated then 1#8 else 0#8) ∗
           ptsTo (ab 0 + 781#64) .full padTail') ⊢ DecimalSeqAt (ab 0) .full ds' := by
        rw [decimalSeqAt_def]
        refine Entails.trans ?_ (sepExists_intro _ buf')
        refine Entails.trans ?_ (sepExists_intro _ padTail')
        exact Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
          (sepConj_mono (pure_intro ⟨hlen', hbuf'_len, hbuf'_take, hpad'_len, hva'⟩) (Entails.refl _))
      refine Entails.trans (by sep_perm :
          _ ⊢ ptsToU32 (ab 0 + 776#64) .full ds'.dp ∗
            (ptsToUninit outPtr 16 ∗ ptsToU64 (ab 0) .full (BitVec.ofNat 64 ds'.digits.length) ∗
             ptsTo (ab 0 + 8#64) .full buf' ∗
             ptsToU8 (ab 0 + 780#64) .full (if ds'.truncated then 1#8 else 0#8) ∗
             ptsTo (ab 0 + 781#64) .full padTail' ∗
             ptsTo shiftTabAddr .discarded shiftBytes ∗ R)) ?_
      refine wpOps_load_u32_erased envCtx cfg ab onExit 0 _ _ _ _ (ab 0 + 776#64) .full ds'.dp
        (by v4_eval; rfl) ?_
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_condBr_erased
      dsimp only [HAppend.hAppend, Append.append, List.append]; v4_eval
      have hsgt : BitVec.slt 0x000007ff#32 ds'.dp = false := by
        rw [BitVec.slt_eq_decide]
        exact decide_eq_false (by change ¬(2047 < ds'.dp.toInt); omega)
      rw [hsgt]; simp only [Bool.false_eq_true, ↓reduceIte]
      refine Entails.trans (by sep_perm :
          _ ⊢ ptsToUninit outPtr 16 ∗
            (ptsToU64 (ab 0) .full (BitVec.ofNat 64 ds'.digits.length) ∗
             ptsTo (ab 0 + 8#64) .full buf' ∗ ptsToU32 (ab 0 + 776#64) .full ds'.dp ∗
             ptsToU8 (ab 0 + 780#64) .full (if ds'.truncated then 1#8 else 0#8) ∗
             ptsTo (ab 0 + 781#64) .full padTail') ∗
            (ptsTo shiftTabAddr .discarded shiftBytes ∗ R)) ?_
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hPack')) ?_
      -- Block 57: exp2' = exp2 - sh, check dp' < 1
      refine wpBlockTerm_enter envCtx cfg f64FromStr_l2 ab post tailPost onExit 57 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
      rw [trunc32_zext64, trunc32_zext64]
      have hsh_tr : BitVec.truncate 32 (BitVec.ofNat 64 sh) = BitVec.ofNat 32 sh := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : sh < 2 ^ 64), Nat.mod_eq_of_lt (by omega : sh < 2 ^ 32)]
      rw [hsh_tr]
      have hdp'_lt1 : ds'.dp.toInt < 1 := by
        by_cases hlt1 : ds'.dp.toInt < 1
        · exact hlt1
        · have hge1 : ¬(ds'.dp.toInt < 1) := hlt1
          have hds'_eq : ds' = ds2 := by
            cases fuel' with
            | zero =>
              simp only [decToF64Loop2, Option.some.injEq, Prod.mk.injEq] at hloop'
              exact hloop'.1
            | succ _ =>
              unfold decToF64Loop2 at hloop'
              simp only [hlt1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hloop'
              exact hloop'.1
          have : ds'.dp.toInt = 0 := by rw [hds'_eq, hds2_dp]; decide
          omega
      have hslt1 : BitVec.slt ds'.dp 1#32 = true := by
        rw [BitVec.slt_eq_decide]; exact decide_eq_true (by change ds'.dp.toInt < 1; omega)
      rw [hslt1]; simp only [↓reduceIte]
      exact ih ds' (exp2 - BitVec.ofNat 32 sh) hwf' hself.1.nonempty hself.1.dp_range.1 hdp'_lt1 hloop'
    -- Enter Block 50: check ds.dp == 0
    refine wpBlockTerm_enter envCtx cfg f64FromStr_l2 ab post tailPost onExit 50 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
    rw [trunc32_zext64]
    by_cases hdp0 : ds.dp = 0#32
    · simp only [hdp0, beq_self_eq_true, ↓reduceIte]
      -- Block 53: load d0 = *(ab 0 + 8)
      refine wpBlockTerm_enter envCtx cfg f64FromStr_l2 ab post tailPost onExit 53 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_; v4_eval
      refine Entails.trans (by sep_perm :
          _ ⊢ DecimalSeqAt (ab 0) .full ds ∗ (ptsToUninit outPtr 16 ∗ ptsTo shiftTabAddr .discarded shiftBytes ∗ R)) ?_
      rw [decimalSeqAt_def, sepExists_sepConj_left]; refine sepExists_elim fun buf => ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun padTail => ?_
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hlen, hbuf_len, hbuf_take, hpad_len, hva⟩ => ?_
      have hPack :
          (ptsToU64 (ab 0) .full (BitVec.ofNat 64 ds.digits.length) ∗
           ptsTo (ab 0 + 8#64) .full buf ∗ ptsToU32 (ab 0 + 776#64) .full ds.dp ∗
           ptsToU8 (ab 0 + 780#64) .full (if ds.truncated then 1#8 else 0#8) ∗
           ptsTo (ab 0 + 781#64) .full padTail) ⊢ DecimalSeqAt (ab 0) .full ds := by
        rw [decimalSeqAt_def]
        refine Entails.trans ?_ (sepExists_intro _ buf)
        refine Entails.trans ?_ (sepExists_intro _ padTail)
        exact Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
          (sepConj_mono (pure_intro ⟨hlen, hbuf_len, hbuf_take, hpad_len, hva⟩) (Entails.refl _))
      have hpos : 0 < ds.digits.length := List.length_pos_iff.mpr hne
      have hd0_lt10 : ds.digits.getD 0 0 < 10 := by
        have hmem : ds.digits[0]'hpos ∈ ds.digits := List.getElem_mem ..
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos, Option.getD_some]
        exact hwf.lt10 _ hmem
      refine Entails.trans (by sep_perm :
          _ ⊢ ptsTo (ab 0 + 8#64) .full buf ∗
            (ptsToUninit outPtr 16 ∗ ptsToU64 (ab 0) .full (BitVec.ofNat 64 ds.digits.length) ∗
             ptsToU32 (ab 0 + 776#64) .full ds.dp ∗
             ptsToU8 (ab 0 + 780#64) .full (if ds.truncated then 1#8 else 0#8) ∗
             ptsTo (ab 0 + 781#64) .full padTail ∗ ptsTo shiftTabAddr .discarded shiftBytes ∗ R)) ?_
      refine wpOps_load_byte_at_erased envCtx cfg ab onExit 0 _ _ _ _ (ab 0 + 8#64) .full buf 0
        (by v4_eval; simp [BitVec.add_zero]) (by omega) ?_
      rw [buf_getD0_digit hbuf_take hne]
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
      have hugt : BitVec.ult 4#32 (BitVec.zeroExtend 32 (BitVec.ofNat 8 (ds.digits.getD 0 0))) =
          decide (ds.digits.getD 0 0 > 4) := by
        rw [BitVec.ult, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth_of_le (by decide),
            show (4#32 : BitVec 32).toNat = 4 from rfl, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : ds.digits.getD 0 0 < 2 ^ 8)]
      rw [hugt]
      refine Entails.trans (by sep_perm :
          _ ⊢ ptsToUninit outPtr 16 ∗
            (ptsToU64 (ab 0) .full (BitVec.ofNat 64 ds.digits.length) ∗
             ptsTo (ab 0 + 8#64) .full buf ∗ ptsToU32 (ab 0 + 776#64) .full ds.dp ∗
             ptsToU8 (ab 0 + 780#64) .full (if ds.truncated then 1#8 else 0#8) ∗
             ptsTo (ab 0 + 781#64) .full padTail) ∗
            (ptsTo shiftTabAddr .discarded shiftBytes ∗ R)) ?_
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hPack)) ?_
      by_cases hgt4 : ds.digits.getD 0 0 > 4
      · simp only [hgt4, decide_true, ↓reduceIte]
        unfold decToF64Loop2 at hloop
        simp only [hdp0, beq_self_eq_true, hgt4, ↓reduceIte] at hloop
        rcases hloop with ⟨rfl, rfl⟩
        exact ffs_blk58_wp envCtx cfg ab post tailPost onExit hRightShift hLeftShift hRound
          outPtr b0 isNeg ds2 e2Raw (ptsTo shiftTabAddr .discarded shiftBytes ∗ R)
          hisNeg hwf he2_lo he2_hi hPost
      · simp only [hgt4, decide_false, Bool.false_eq_true, ↓reduceIte]
        -- Block 54: sh = if d0 < 2 then 2 else 1 -> Block 56
        refine wpBlockTerm_enter envCtx cfg f64FromStr_l2 ab post tailPost onExit 54 _ _ _ _ rfl _ ?_
        refine wpOps_skipPure_direct rfl ?_
        apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
        have htr : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 8 (ds.digits.getD 0 0))) =
            BitVec.ofNat 32 (ds.digits.getD 0 0) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
              BitVec.toNat_setWidth_of_le (by decide), BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : ds.digits.getD 0 0 < 2 ^ 8),
              Nat.mod_eq_of_lt (by omega : ds.digits.getD 0 0 < 2 ^ 32)]
        rw [htr]
        have huge2 : BitVec.ule 2#32 (BitVec.ofNat 32 (ds.digits.getD 0 0)) =
            decide (¬(ds.digits.getD 0 0 < 2)) := by
          rw [BitVec.ule, show (2#32 : BitVec 32).toNat = 2 from rfl, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : ds.digits.getD 0 0 < 2 ^ 32)]
          by_cases h : ds.digits.getD 0 0 < 2 <;> simp [] <;> omega
        rw [huge2]
        let sh : Nat := if ds.digits.getD 0 0 < 2 then 2 else 1
        have hsel :
            (if (if decide (¬ds.digits.getD 0 0 < 2) = true then Val.int W.w64 1#64
                 else Val.int W.w64 (1#64 + 1#64)).ty = Ty.int W.w64 then
              if decide (¬ds.digits.getD 0 0 < 2) = true then Val.int W.w64 1#64
              else Val.int W.w64 (1#64 + 1#64)
            else Val.default (Ty.int W.w64)) = Val.int W.w64 (BitVec.ofNat 64 sh) := by
          dsimp only [sh]
          by_cases h : ds.digits.getD 0 0 < 2
          · simp only [h, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]; rfl
          · simp only [h, not_false_eq_true, decide_true, ↓reduceIte]
        rw [hsel]
        have hstep :
            (if (pureDecimalLeftShift ds sh).dp.toInt > 2047 then none
             else decToF64Loop2 fuel' (pureDecimalLeftShift ds sh) (exp2 - BitVec.ofNat 32 sh)) =
            some (ds2, e2Raw) := by
          unfold decToF64Loop2 at hloop
          simp only [hdp0, beq_self_eq_true, hgt4, ↓reduceIte] at hloop
          exact hloop
        exact hBlk56 sh (by dsimp [sh]; split <;> omega) (by dsimp [sh]; split <;> omega) hstep
    · simp only [beq_false_of_ne hdp0, Bool.false_eq_true, ↓reduceIte]
      have hdp_neg : ds.dp.toInt ≤ -1 := by
        have : ds.dp.toInt ≠ 0 := fun h0 => hdp0 (BitVec.eq_of_toInt_eq h0)
        omega
      have ⟨hneg_ge1, hneg_le, _, hzsub⟩ := neg_dp_toNat_props hdp_lo hdp_neg
      -- Block 51: negDp = 0 - dp, check negDp ≥ 19
      refine wpBlockTerm_enter envCtx cfg f64FromStr_l2 ab post tailPost onExit 51 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
      rw [trunc32_zext64, hzsub]
      have huge19 : BitVec.ule 0x13#32 (-ds.dp) = decide (¬((-ds.dp).toNat < 19)) := by
        rw [BitVec.ule]
        by_cases h : (-ds.dp).toNat < 19 <;> simp [] <;> omega
      rw [huge19]
      by_cases hlt19 : (-ds.dp).toNat < 19
      · simp only [hlt19, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
        -- Block 52: load shiftTable[negDp] -> Block 56
        refine wpBlockTerm_enter envCtx cfg f64FromStr_l2 ab post tailPost onExit 52 _ _ _ _ rfl _ ?_
        refine wpOps_skipPure_direct rfl ?_; v4_eval
        have hAddr52 : shiftTabAddr + BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (-ds.dp))) =
            shiftTabAddr + BitVec.ofNat 64 (-ds.dp).toNat := by
          rw [trunc32_zext64]; congr 1
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth_of_le (by decide),
              BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : (-ds.dp).toNat < 2 ^ 64)]
        refine Entails.trans (by sep_perm :
            _ ⊢ ptsTo shiftTabAddr .discarded shiftBytes ∗
              (ptsToUninit outPtr 16 ∗ DecimalSeqAt (ab 0) .full ds ∗ R)) ?_
        refine wpOps_load_byte_at_erased envCtx cfg ab onExit 0 _ _ _ _ shiftTabAddr .discarded
          shiftBytes (-ds.dp).toNat (by v4_eval; exact hAddr52) (by omega) ?_
        rw [hShiftGet _ hlt19]
        refine wpOps_skipPure_direct rfl ?_
        apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
        have hsh_b := shiftTable_bounds hneg_ge1 (by omega)
        have hz8 : BitVec.zeroExtend 64 (shiftTable (-ds.dp).toNat) =
            BitVec.ofNat 64 (shiftTable (-ds.dp).toNat).toNat := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth_of_le (by decide),
              BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : (shiftTable (-ds.dp).toNat).toNat < 2 ^ 64)]
        rw [hz8]
        have hstep :
            let sh := (shiftTable (-ds.dp).toNat).toNat
            (if (pureDecimalLeftShift ds sh).dp.toInt > 2047 then none
             else decToF64Loop2 fuel' (pureDecimalLeftShift ds sh) (exp2 - BitVec.ofNat 32 sh)) =
            some (ds2, e2Raw) := by
          unfold decToF64Loop2 at hloop
          simpa only [hdp_lt1, beq_false_of_ne hdp0, Bool.false_eq_true, hlt19, ↓reduceIte] using hloop
        refine Entails.trans (by sep_perm) (hBlk56 _ hsh_b.1 hsh_b.2 hstep)
      · simp only [hlt19, not_false_eq_true, decide_true, ↓reduceIte]
        -- Block 55: sh = 60 -> Block 56
        refine wpBlockTerm_enter envCtx cfg f64FromStr_l2 ab post tailPost onExit 55 _ _ _ _ rfl _ ?_
        refine wpOps_skipPure_direct rfl ?_
        apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
        have hstep :
            (if (pureDecimalLeftShift ds 60).dp.toInt > 2047 then none
             else decToF64Loop2 fuel' (pureDecimalLeftShift ds 60) (exp2 - BitVec.ofNat 32 60)) =
            some (ds2, e2Raw) := by
          unfold decToF64Loop2 at hloop
          simpa only [hdp_lt1, beq_false_of_ne hdp0, Bool.false_eq_true, hlt19, ↓reduceIte] using hloop
        exact hBlk56 60 (by decide) (by decide) hstep

/-! ## 3. Loop 1 (`B44`–`B49`) -/

private theorem ffs_blk44_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (hRightShift : ∀ ds sh, envCtx.calls 3 (ccId_gpr 2 0) (decRightShiftV4Spec (ab 0) ds sh))
    (hLeftShift : ∀ ds sh, envCtx.calls 4 (ccId_gpr 2 0) (decLeftShiftV4Spec (ab 0) ds sh))
    (hRound : ∀ ds, envCtx.calls 5 (ccId_gpr 1 1) (decRoundV4Spec (ab 0) ds))
    (outPtr shiftTabAddr : BitVec 64) (shiftBytes : List (BitVec 8))
    (b0 : BitVec 8) (isNeg : Bool)
    (ds1 : PureDecSeq) (e1 : BitVec 32)
    (ds2 : PureDecSeq) (e2Raw : BitVec 32) (R : SepProp)
    (hisNeg : (BitVec.zeroExtend 32 b0 == 45#32) = isNeg)
    (hShiftLen : shiftBytes.length = 19)
    (hShiftGet : ∀ k, k < 19 → shiftBytes.getD k 0#8 = shiftTable k)
    (hds1_wf : ds1.WF) (hds1_ne : ds1.digits ≠ [])
    (hds1_lo : -2047 ≤ ds1.dp.toInt) (hds1_le0 : ds1.dp.toInt ≤ 0)
    (hLoop2 : decToF64Loop2 22 ds1 e1 = some (ds2, e2Raw))
    (hds2_dp : ds2.dp = 0#32) (hds2_d0 : ds2.digits.getD 0 0 > 4)
    (he2_lo : -3000 ≤ e2Raw.toInt) (he2_hi : e2Raw.toInt ≤ 3000)
    (hPost : ∀ dsFinal : PureDecSeq,
      let e2 := e2Raw - 1#32
      let (ds3, e3) := if e2.toInt < -1022 then decToF64Loop3 64 ds2 e2 else (ds2, e2)
      let rawBits := ffsFromBlk61Bits ds3 e3
      let finalBits := if isNeg then PureFp.fpNeg64 rawBits else rawBits
      (ptsTo outPtr .full [0#8] ∗ ptsToUninit (outPtr + 1#64) 7 ∗
       ptsToU64 (outPtr + 8#64) .full finalBits ∗ DecimalSeqAt (ab 0) .full dsFinal ∗
       ptsTo shiftTabAddr .discarded shiftBytes ∗ R) ⊢ post []) :
    ∀ (fuel : Nat) (ds : PureDecSeq) (exp2 : BitVec 32),
      ds.WF →
      ds.digits ≠ [] →
      0 < ds.dp.toInt →
      ds.dp.toInt ≤ 309 →
      decToF64Loop1 fuel ds exp2 = some (ds1, e1) →
      (ptsToUninit outPtr 16 ∗ DecimalSeqAt (ab 0) .full ds ∗
       ptsTo shiftTabAddr .discarded shiftBytes ∗ R) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg f64FromStr_l2 ab post tailPost onExit 44
          [.int .w64 (BitVec.zeroExtend 64 ds.dp), .int .w64 outPtr, .int .w64 shiftTabAddr,
           .int .w64 (BitVec.zeroExtend 64 exp2), .int .w64 (BitVec.zeroExtend 64 b0)] := by
  intro fuel
  induction fuel with
  | zero =>
    intro ds _ _ _ hpos _ hloop
    simp only [decToF64Loop1, Option.some.injEq, Prod.mk.injEq] at hloop
    rcases hloop with ⟨rfl, _⟩; omega
  | succ fuel' ih =>
    intro ds exp2 hwf hne hpos hhi hloop
    unfold decToF64Loop1 at hloop
    simp only [hpos, ↓reduceIte] at hloop
    have hdp_msb : ds.dp.msb = false := by
      rw [BitVec.msb_eq_toInt]; exact decide_eq_false (by omega)
    have hdp_toNat : (ds.dp.toNat : Int) = ds.dp.toInt :=
      (BitVec.toInt_eq_toNat_of_msb hdp_msb).symm
    let sh : Nat := if ds.dp.toInt < 19 then (shiftTable ds.dp.toNat).toNat else 60
    let ds' := pureDecimalRightShift ds sh
    have hsh_b : 1 ≤ sh ∧ sh ≤ 60 := by
      dsimp only [sh]
      split
      · exact shiftTable_bounds (by omega) (by omega)
      · omega
    have hself := pureDecimalRightShift_approx_self hwf hne hsh_b.1 hsh_b.2 (by omega) (by omega)
    have hnot_under : ¬(ds'.dp.toInt ≤ -2048) := by
      intro hu; simp only [sh, ds', hu, ↓reduceIte] at hloop; cases hloop
    have hloop' : decToF64Loop1 fuel' ds' (exp2 + BitVec.ofNat 32 sh) = some (ds1, e1) := by
      simpa only [sh, ds', hnot_under, ↓reduceIte] using hloop
    -- Shared Block 47 -> Block 48 -> Block 44 or Block 49 -> Block 50
    have hBlk47 :
        (ptsToUninit outPtr 16 ∗ DecimalSeqAt (ab 0) .full ds ∗
         ptsTo shiftTabAddr .discarded shiftBytes ∗ R) ⊢
          wpBlockTerm arm64V4Arch .erased envCtx cfg f64FromStr_l2 ab post tailPost onExit 47
            [.int .w64 outPtr, .int .w64 (BitVec.ofNat 64 sh), .int .w64 shiftTabAddr,
             .int .w64 (BitVec.zeroExtend 64 exp2), .int .w64 (BitVec.zeroExtend 64 b0)] := by
      refine wpBlockTerm_enter envCtx cfg f64FromStr_l2 ab post tailPost onExit 47 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_; v4_eval
      -- Call right_shift(ab 0, sh)
      refine Entails.trans ?_
        (wpOps_cons_call_erased envCtx cfg ab onExit 3 10 [2, 0] _ _ _
          (decRightShiftV4Spec (ab 0) ds sh)
          (ptsToUninit outPtr 16 ∗ ptsTo shiftTabAddr .discarded shiftBytes ∗ R)
          (hRightShift ds sh) ?_)
      · dsimp only [decRightShiftV4Spec]; v4_eval
        refine Entails.trans (by sep_perm :
            _ ⊢ (emp ∗ DecimalSeqAt (ab 0) .full ds) ∗
              (ptsToUninit outPtr 16 ∗ ptsTo shiftTabAddr .discarded shiftBytes ∗ R)) ?_
        exact sepConj_mono_left _ (sepConj_mono_left _
          (pure_intro ⟨by simp [BitVec.add_zero, BitVec.zero_or], hsh_b.1, hsh_b.2, hwf⟩))
      intro rets
      dsimp only [decRightShiftV4Spec]
      refine Entails.trans (by sep_perm :
          _ ⊢ ⌜rets = []⌝ ∗ ⌜ds'.WF⌝ ∗ DecimalSeqAt (ab 0) .full ds' ∗
            (ptsToUninit outPtr 16 ∗ ptsTo shiftTabAddr .discarded shiftBytes ∗ R)) ?_
      refine pure_sepConj_elim_left fun hrets => ?_; subst hrets
      refine pure_sepConj_elim_left fun hwf' => ?_
      refine wpOps_skipPure_direct rfl ?_; v4_eval
      -- Open DecimalSeqAt to load dp' at ab 0 + 776
      rw [decimalSeqAt_def, sepExists_sepConj_left]; refine sepExists_elim fun buf' => ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun padTail' => ?_
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hlen', hbuf'_len, hbuf'_take, hpad'_len, hva'⟩ => ?_
      have hPack' :
          (ptsToU64 (ab 0) .full (BitVec.ofNat 64 ds'.digits.length) ∗
           ptsTo (ab 0 + 8#64) .full buf' ∗ ptsToU32 (ab 0 + 776#64) .full ds'.dp ∗
           ptsToU8 (ab 0 + 780#64) .full (if ds'.truncated then 1#8 else 0#8) ∗
           ptsTo (ab 0 + 781#64) .full padTail') ⊢ DecimalSeqAt (ab 0) .full ds' := by
        rw [decimalSeqAt_def]
        refine Entails.trans ?_ (sepExists_intro _ buf')
        refine Entails.trans ?_ (sepExists_intro _ padTail')
        exact Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
          (sepConj_mono (pure_intro ⟨hlen', hbuf'_len, hbuf'_take, hpad'_len, hva'⟩) (Entails.refl _))
      refine Entails.trans (by sep_perm :
          _ ⊢ ptsToU32 (ab 0 + 776#64) .full ds'.dp ∗
            (ptsToUninit outPtr 16 ∗ ptsToU64 (ab 0) .full (BitVec.ofNat 64 ds'.digits.length) ∗
             ptsTo (ab 0 + 8#64) .full buf' ∗
             ptsToU8 (ab 0 + 780#64) .full (if ds'.truncated then 1#8 else 0#8) ∗
             ptsTo (ab 0 + 781#64) .full padTail' ∗
             ptsTo shiftTabAddr .discarded shiftBytes ∗ R)) ?_
      refine wpOps_load_u32_erased envCtx cfg ab onExit 0 _ _ _ _ (ab 0 + 776#64) .full ds'.dp
        (by v4_eval; rfl) ?_
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_condBr_erased
      dsimp only [HAppend.hAppend, Append.append, List.append]; v4_eval
      have hdp'_hi : ds'.dp.toInt ≤ 309 := by
        have := hself.2.2.2.2; dsimp only [ds'] at *; omega
      have hdp'_gt : ds'.dp.toInt > -2048 := by omega
      have hcond47 :
          ((ds'.dp + 0x00000800#32 != 0#32) &&
            !(BitVec.slt (ds'.dp + 0x00000800#32) 0#32 !=
              decide (ds'.dp.toInt + (0x00000800#32 : BitVec 32).toInt < -2147483648 ∨
                2147483648 ≤ ds'.dp.toInt + (0x00000800#32 : BitVec 32).toInt))) = true := by
        have hadd_toI : (ds'.dp + 0x00000800#32).toInt = ds'.dp.toInt + 2048 := by
          rw [BitVec.toInt_add, show (0x00000800#32 : BitVec 32).toInt = 2048 from rfl,
              show (2 ^ 32 : Nat) = 4294967296 from rfl, Int.bmod_eq_of_le (by omega) (by omega)]
        have hnz : ds'.dp + 0x00000800#32 ≠ 0#32 := by
          intro hc; have ht := congrArg BitVec.toInt hc; rw [hadd_toI] at ht
          change ds'.dp.toInt + 2048 = 0 at ht; omega
        rw [bne_iff_ne.mpr hnz, bv32_addS_xor_slt ds'.dp 0x00000800#32
          (by change -2147483648 ≤ ds'.dp.toInt + 2048; omega)
          (by change ds'.dp.toInt + 2048 < 2147483648; omega)]
        exact Bool.true_and _ |>.trans (by
          change !decide (ds'.dp.toInt + 2048 < 0) = true
          simp [show ¬(ds'.dp.toInt + 2048 < 0) by omega])
      change _ ⊢ if ((ds'.dp + 0x00000800#32 != 0#32) &&
          !(BitVec.slt (ds'.dp + 0x00000800#32) 0#32 !=
            decide (ds'.dp.toInt + (0x00000800#32 : BitVec 32).toInt < -2147483648 ∨
              2147483648 ≤ ds'.dp.toInt + (0x00000800#32 : BitVec 32).toInt))) = true then _ else _
      rw [hcond47]; simp only [↓reduceIte]
      refine Entails.trans (by sep_perm :
          _ ⊢ ptsToUninit outPtr 16 ∗
            (ptsToU64 (ab 0) .full (BitVec.ofNat 64 ds'.digits.length) ∗
             ptsTo (ab 0 + 8#64) .full buf' ∗ ptsToU32 (ab 0 + 776#64) .full ds'.dp ∗
             ptsToU8 (ab 0 + 780#64) .full (if ds'.truncated then 1#8 else 0#8) ∗
             ptsTo (ab 0 + 781#64) .full padTail') ∗
            (ptsTo shiftTabAddr .discarded shiftBytes ∗ R)) ?_
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hPack')) ?_
      -- Block 48: exp2' = exp2 + sh, check dp' ≥ 1
      refine wpBlockTerm_enter envCtx cfg f64FromStr_l2 ab post tailPost onExit 48 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
      rw [trunc32_zext64, trunc32_zext64]
      have hsh_tr : BitVec.truncate 32 (BitVec.ofNat 64 sh) = BitVec.ofNat 32 sh := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : sh < 2 ^ 64), Nat.mod_eq_of_lt (by omega : sh < 2 ^ 32)]
      rw [hsh_tr]
      have hsge : BitVec.sle 1#32 ds'.dp = decide (0 < ds'.dp.toInt) := by
        rw [BitVec.sle_eq_decide]
        by_cases h : 0 < ds'.dp.toInt <;> simp [h] <;> omega
      rw [hsge]
      by_cases hpos' : 0 < ds'.dp.toInt
      · simp only [hpos', decide_true, ↓reduceIte]
        exact ih ds' (exp2 + BitVec.ofNat 32 sh) hwf' hself.1.nonempty hpos' hdp'_hi hloop'
      · simp only [hpos', decide_false, Bool.false_eq_true, ↓reduceIte]
        have hend : ds' = ds1 ∧ exp2 + BitVec.ofNat 32 sh = e1 := by
          cases fuel' with
          | zero =>
            simp only [decToF64Loop1, Option.some.injEq, Prod.mk.injEq] at hloop'
            exact hloop'
          | succ _ =>
            unfold decToF64Loop1 at hloop'
            simp only [hpos', ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hloop'
            exact hloop'
        rcases hend with ⟨rfl, rfl⟩
        -- Block 49 -> Block 50
        refine wpBlockTerm_enter envCtx cfg f64FromStr_l2 ab post tailPost onExit 49 _ _ _ _ rfl _ ?_
        refine wpOps_skipPure_direct rfl ?_
        apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        exact ffs_blk50_wp envCtx cfg ab post tailPost onExit hRightShift hLeftShift hRound
          outPtr shiftTabAddr shiftBytes b0 isNeg ds2 e2Raw R
          hisNeg hShiftLen hShiftGet hds2_dp hds2_d0 he2_lo he2_hi hPost
          22 ds' (exp2 + BitVec.ofNat 32 sh) hds1_wf hds1_ne hds1_lo (by omega) hLoop2
    -- Enter Block 44: check dp ≥u 19
    refine wpBlockTerm_enter envCtx cfg f64FromStr_l2 ab post tailPost onExit 44 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
    rw [trunc32_zext64]
    have huge19 : BitVec.ule 0x13#32 ds.dp = decide (¬(ds.dp.toInt < 19)) := by
      rw [BitVec.ule]
      by_cases h : ds.dp.toInt < 19 <;> simp [h] <;> omega
    rw [huge19]
    by_cases hlt19 : ds.dp.toInt < 19
    · simp only [hlt19, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      -- Block 45: load shiftTable[dp] -> Block 47
      refine wpBlockTerm_enter envCtx cfg f64FromStr_l2 ab post tailPost onExit 45 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_; v4_eval
      have hAddr45 : shiftTabAddr + BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 ds.dp)) =
          shiftTabAddr + BitVec.ofNat 64 ds.dp.toNat := by
        rw [trunc32_zext64]; congr 1
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth_of_le (by decide),
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : ds.dp.toNat < 2 ^ 64)]
      refine Entails.trans (by sep_perm :
          _ ⊢ ptsTo shiftTabAddr .discarded shiftBytes ∗
            (ptsToUninit outPtr 16 ∗ DecimalSeqAt (ab 0) .full ds ∗ R)) ?_
      refine wpOps_load_byte_at_erased envCtx cfg ab onExit 0 _ _ _ _ shiftTabAddr .discarded
        shiftBytes ds.dp.toNat (by v4_eval; exact hAddr45) (by omega) ?_
      rw [hShiftGet _ (by omega)]
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
      have hsh_eq : sh = (shiftTable ds.dp.toNat).toNat := by
        dsimp only [sh]; simp only [hlt19, ↓reduceIte]
      have hz8 : BitVec.zeroExtend 64 (shiftTable ds.dp.toNat) = BitVec.ofNat 64 sh := by
        rw [hsh_eq]; apply BitVec.eq_of_toNat_eq
        rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth_of_le (by decide),
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : (shiftTable ds.dp.toNat).toNat < 2 ^ 64)]
      rw [hz8]
      exact Entails.trans (by sep_perm) hBlk47
    · simp only [hlt19, not_false_eq_true, decide_true, ↓reduceIte]
      -- Block 46: sh = 60 -> Block 47
      refine wpBlockTerm_enter envCtx cfg f64FromStr_l2 ab post tailPost onExit 46 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
      have hsh_eq : sh = 60 := by dsimp only [sh]; simp only [hlt19, ↓reduceIte]
      simpa only [hsh_eq] using hBlk47

/-! ## 4. Exported Slow-Path Entry (`B34`–`B36`, `B43`) -/

/-- Block 34: complete decimal slow path of `f64FromStr_l2`, refining `pureDecimalToF64 (pureParseDecimalSeq uBs)`. -/
theorem ffs_blk34_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (outPtr uPtr shiftTabAddr : BitVec 64) (dq : Dfrac)
    (uBs : List (BitVec 8)) (shiftBytes : List (BitVec 8))
    (num : PureNumber) (b0 : BitVec 8) (isNeg : Bool) (R : SepProp)
    (hParseDec : envCtx.calls 2 (ccId_sret 2) (parseDecimalSeqFromOptNumV4Spec (ab 0) uPtr dq uBs (some num)))
    (hRightShift : ∀ ds sh, envCtx.calls 3 (ccId_gpr 2 0) (decRightShiftV4Spec (ab 0) ds sh))
    (hLeftShift : ∀ ds sh, envCtx.calls 4 (ccId_gpr 2 0) (decLeftShiftV4Spec (ab 0) ds sh))
    (hRound : ∀ ds, envCtx.calls 5 (ccId_gpr 1 1) (decRoundV4Spec (ab 0) ds))
    (hShiftSym : envCtx.symAddr 13 = shiftTabAddr)
    (hShiftLen : shiftBytes.length = 19)
    (hShiftGet : ∀ k, k < 19 → shiftBytes.getD k 0#8 = shiftTable k)
    (huLen : uBs.length < 2 ^ 62) (huVa : uPtr.toNat + uBs.length ≤ 2 ^ 64)
    (habVa : (ab 0).toNat + 784 ≤ 2 ^ 64)
    (hisNeg : (BitVec.zeroExtend 32 b0 == 45#32) = isNeg)
    (hPost : ∀ dsFinal : PureDecSeq,
      let rawBits := pureDecimalToF64 (pureParseDecimalSeq uBs)
      let finalBits := if isNeg then PureFp.fpNeg64 rawBits else rawBits
      (ptsTo outPtr .full [0#8] ∗ ptsToUninit (outPtr + 1#64) 7 ∗
       ptsToU64 (outPtr + 8#64) .full finalBits ∗ DecimalSeqAt (ab 0) .full dsFinal ∗
       ptsTo uPtr dq uBs ∗ ptsTo shiftTabAddr .discarded shiftBytes ∗ R) ⊢ post []) :
    (ptsToUninit outPtr 16 ∗ OptionNumberAt (ab 0) (some num) ∗ ptsToUninit (ab 0 + 24#64) 760 ∗
     ptsTo uPtr dq uBs ∗ ptsTo shiftTabAddr .discarded shiftBytes ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg f64FromStr_l2 ab post tailPost onExit 34
        [.int .w64 outPtr, .int .w64 uPtr, .int .w64 (BitVec.ofNat 64 uBs.length),
         .int .w64 (BitVec.zeroExtend 64 b0)] := by
  let ds0 := pureParseDecimalSeq uBs
  have hwf0 : ds0.WF := pureParseDecimalSeq_wf uBs
  refine wpBlockTerm_enter envCtx cfg f64FromStr_l2 ab post tailPost onExit 34 _ _ _ _ rfl _ ?_
  refine wpOps_skipPure_direct rfl ?_; v4_eval
  -- Call parse_decimal_seq(uPtr, uBs.length, ab 0)
  refine Entails.trans ?_
    (wpOps_cons_call_erased envCtx cfg ab onExit 2 52 [2, 0, 4] _ _ _
      (parseDecimalSeqFromOptNumV4Spec (ab 0) uPtr dq uBs (some num))
      (ptsToUninit outPtr 16 ∗ ptsTo shiftTabAddr .discarded shiftBytes ∗ R)
      hParseDec ?_)
  · dsimp only [parseDecimalSeqFromOptNumV4Spec]; v4_eval
    refine Entails.trans (by sep_perm :
        _ ⊢ (emp ∗ OptionNumberAt (ab 0) (some num) ∗ ptsToUninit (ab 0 + 24#64) 760 ∗ ptsTo uPtr dq uBs) ∗
          (ptsToUninit outPtr 16 ∗ ptsTo shiftTabAddr .discarded shiftBytes ∗ R)) ?_
    exact sepConj_mono_left _ (sepConj_mono_left _
      (pure_intro ⟨by simp [BitVec.add_zero, BitVec.zero_or], huLen, habVa, huVa⟩))
  intro rets
  dsimp only [parseDecimalSeqFromOptNumV4Spec]
  refine Entails.trans (by sep_perm :
      _ ⊢ ⌜rets = []⌝ ∗ ⌜ds0.WF⌝ ∗ DecimalSeqAt (ab 0) .full ds0 ∗
        (ptsToUninit outPtr 16 ∗ ptsTo uPtr dq uBs ∗ ptsTo shiftTabAddr .discarded shiftBytes ∗ R)) ?_
  refine pure_sepConj_elim_left fun hrets => ?_; subst hrets
  refine pure_sepConj_elim_left fun _ => ?_
  refine wpOps_skipPure_direct rfl ?_; v4_eval
  -- Open DecimalSeqAt to read numDigits and dp
  rw [decimalSeqAt_def, sepExists_sepConj_left]; refine sepExists_elim fun buf0 => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun padTail0 => ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hlen0, hbuf0_len, hbuf0_take, hpad0_len, hva0⟩ => ?_
  have hPack0 :
      (ptsToU64 (ab 0) .full (BitVec.ofNat 64 ds0.digits.length) ∗
       ptsTo (ab 0 + 8#64) .full buf0 ∗ ptsToU32 (ab 0 + 776#64) .full ds0.dp ∗
       ptsToU8 (ab 0 + 780#64) .full (if ds0.truncated then 1#8 else 0#8) ∗
       ptsTo (ab 0 + 781#64) .full padTail0) ⊢ DecimalSeqAt (ab 0) .full ds0 := by
    rw [decimalSeqAt_def]
    refine Entails.trans ?_ (sepExists_intro _ buf0)
    refine Entails.trans ?_ (sepExists_intro _ padTail0)
    exact Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
      (sepConj_mono (pure_intro ⟨hlen0, hbuf0_len, hbuf0_take, hpad0_len, hva0⟩) (Entails.refl _))
  refine Entails.trans (by sep_perm :
      _ ⊢ ptsToU64 (ab 0) .full (BitVec.ofNat 64 ds0.digits.length) ∗
        (ptsToUninit outPtr 16 ∗ ptsTo (ab 0 + 8#64) .full buf0 ∗
         ptsToU32 (ab 0 + 776#64) .full ds0.dp ∗
         ptsToU8 (ab 0 + 780#64) .full (if ds0.truncated then 1#8 else 0#8) ∗
         ptsTo (ab 0 + 781#64) .full padTail0 ∗
         ptsTo uPtr dq uBs ∗ ptsTo shiftTabAddr .discarded shiftBytes ∗ R)) ?_
  refine wpOps_load_u64_erased envCtx cfg ab onExit 0 _ _ _ _ (ab 0) .full
    (BitVec.ofNat 64 ds0.digits.length) (by v4_eval; simp [BitVec.add_zero]) ?_
  refine wpOps_skipPure_direct rfl ?_
  apply wpOps_nil_erased; apply wpTerm_condBr_erased
  dsimp only [HAppend.hAppend, Append.append, List.append]; v4_eval
  have hlen0_lt : ds0.digits.length < 2 ^ 64 := Nat.lt_of_le_of_lt hwf0.len_le (by decide)
  have heq0 : (BitVec.ofNat 64 ds0.digits.length == 0#64) = ds0.digits.isEmpty := by
    cases hd : ds0.digits with
    | nil => rfl
    | cons _ _ =>
      apply beq_false_of_ne; intro hc
      have ht := congrArg BitVec.toNat hc
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [hd] at hlen0_lt; exact hlen0_lt)] at ht
      change _ + 1 = 0 at ht; omega
  rw [heq0]
  by_cases hempty : ds0.digits.isEmpty = true
  · simp only [hempty, ↓reduceIte]
    refine Entails.trans (by sep_perm :
        _ ⊢ ptsToUninit outPtr 16 ∗
          (ptsToU64 (ab 0) .full (BitVec.ofNat 64 ds0.digits.length) ∗
           ptsTo (ab 0 + 8#64) .full buf0 ∗ ptsToU32 (ab 0 + 776#64) .full ds0.dp ∗
           ptsToU8 (ab 0 + 780#64) .full (if ds0.truncated then 1#8 else 0#8) ∗
           ptsTo (ab 0 + 781#64) .full padTail0) ∗
          (ptsTo uPtr dq uBs ∗ ptsTo shiftTabAddr .discarded shiftBytes ∗ R)) ?_
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hPack0)) ?_
    refine Entails.trans (by sep_perm :
        _ ⊢ ptsToUninit outPtr 16 ∗
          (DecimalSeqAt (ab 0) .full ds0 ∗ ptsTo uPtr dq uBs ∗
           ptsTo shiftTabAddr .discarded shiftBytes ∗ R)) ?_
    refine ffs_blk38_wp envCtx cfg ab post tailPost onExit outPtr b0 0#64 0#64 isNeg
      (DecimalSeqAt (ab 0) .full ds0 ∗ ptsTo uPtr dq uBs ∗
       ptsTo shiftTabAddr .discarded shiftBytes ∗ R) hisNeg ?_
    have hraw : pureDecimalToF64 ds0 = 0#64 := by
      unfold pureDecimalToF64; simp only [hempty, ↓reduceIte]
    have hp := hPost ds0
    dsimp only at hp
    change _ at hp
    rw [show pureDecimalToF64 (pureParseDecimalSeq uBs) = 0#64 from hraw] at hp
    simpa only [show (0#64 : BitVec 64) ||| ((0#64 : BitVec 64) <<< 52) = 0#64 from rfl] using hp
  · simp only [hempty]
    have hne0 : ds0.digits ≠ [] := by
      intro hnil; apply hempty; rw [hnil]; rfl
    -- Block 35: load dp = *(ab 0 + 776), check dp < -324
    refine wpBlockTerm_enter envCtx cfg f64FromStr_l2 ab post tailPost onExit 35 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_; v4_eval
    refine Entails.trans (by sep_perm :
        _ ⊢ ptsToU32 (ab 0 + 776#64) .full ds0.dp ∗
          (ptsToUninit outPtr 16 ∗ ptsToU64 (ab 0) .full (BitVec.ofNat 64 ds0.digits.length) ∗
           ptsTo (ab 0 + 8#64) .full buf0 ∗
           ptsToU8 (ab 0 + 780#64) .full (if ds0.truncated then 1#8 else 0#8) ∗
           ptsTo (ab 0 + 781#64) .full padTail0 ∗
           ptsTo uPtr dq uBs ∗ ptsTo shiftTabAddr .discarded shiftBytes ∗ R)) ?_
    refine wpOps_load_u32_erased envCtx cfg ab onExit 0 _ _ _ _ (ab 0 + 776#64) .full ds0.dp
      (by v4_eval; rfl) ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
    refine Entails.trans (by sep_perm :
        _ ⊢ ptsToUninit outPtr 16 ∗
          (ptsToU64 (ab 0) .full (BitVec.ofNat 64 ds0.digits.length) ∗
           ptsTo (ab 0 + 8#64) .full buf0 ∗ ptsToU32 (ab 0 + 776#64) .full ds0.dp ∗
           ptsToU8 (ab 0 + 780#64) .full (if ds0.truncated then 1#8 else 0#8) ∗
           ptsTo (ab 0 + 781#64) .full padTail0) ∗
          (ptsTo uPtr dq uBs ∗ ptsTo shiftTabAddr .discarded shiftBytes ∗ R)) ?_
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hPack0)) ?_
    -- Note: ds0.dp.toInt ∈ [-2^31, 2^31 - 1]; `addS_xor_slt` handles all BitVec 32 exactly!
    have hcond35 :
        (BitVec.slt (ds0.dp + 0x00000144#32) 0#32 !=
          decide (ds0.dp.toInt + (0x00000144#32 : BitVec 32).toInt < -2147483648 ∨
            2147483648 ≤ ds0.dp.toInt + (0x00000144#32 : BitVec 32).toInt)) =
        decide (ds0.dp.toInt < -324) := by
      have hlo_bv : -2147483648 ≤ ds0.dp.toInt := by
        have h := @BitVec.le_toInt 32 ds0.dp
        simpa using h
      have hhi_bv : ds0.dp.toInt < 2147483648 := by
        have h := @BitVec.toInt_lt 32 ds0.dp
        simpa using h
      have h324 : (0x00000144#32 : BitVec 32).toInt = 324 := rfl
      rw [h324]
      by_cases hovf : 2147483648 ≤ ds0.dp.toInt + 324
      · have htoI : (ds0.dp + 0x00000144#32).toInt = ds0.dp.toInt + 324 - 4294967296 := by
          rw [BitVec.toInt_add, h324, show (2 ^ 32 : Nat) = 4294967296 from rfl, Int.bmod_def]
          omega
        rw [BitVec.slt_eq_decide, htoI]
        have h1 : decide (ds0.dp.toInt + 324 - 4294967296 < (0#32 : BitVec 32).toInt) = true :=
          decide_eq_true (by change ds0.dp.toInt + 324 - 4294967296 < 0; omega)
        have h2 : decide (ds0.dp.toInt + 324 < -2147483648 ∨ 2147483648 ≤ ds0.dp.toInt + 324) = true :=
          decide_eq_true (Or.inr hovf)
        rw [h1, h2]; exact (decide_eq_false (by omega)).symm
      · have hno1 : -2147483648 ≤ ds0.dp.toInt + (0x00000144#32 : BitVec 32).toInt := by omega
        have hno2 : ds0.dp.toInt + (0x00000144#32 : BitVec 32).toInt < 2147483648 := by omega
        have hb := bv32_addS_xor_slt ds0.dp 0x00000144#32 hno1 hno2
        rw [h324] at hb
        exact hb.trans (by
          by_cases h : ds0.dp.toInt < -324 <;> simp [h] <;> omega)
    change _ ⊢ if (BitVec.slt (ds0.dp + 0x00000144#32) 0#32 !=
        decide (ds0.dp.toInt + (0x00000144#32 : BitVec 32).toInt < -2147483648 ∨
          2147483648 ≤ ds0.dp.toInt + (0x00000144#32 : BitVec 32).toInt)) = true then _ else _
    rw [hcond35]
    by_cases hlt324 : ds0.dp.toInt < -324
    · simp only [hlt324, decide_true, ↓reduceIte]
      refine Entails.trans (by sep_perm :
          _ ⊢ ptsToUninit outPtr 16 ∗
            (DecimalSeqAt (ab 0) .full ds0 ∗ ptsTo uPtr dq uBs ∗
             ptsTo shiftTabAddr .discarded shiftBytes ∗ R)) ?_
      refine ffs_blk38_wp envCtx cfg ab post tailPost onExit outPtr b0 0#64 0#64 isNeg
        (DecimalSeqAt (ab 0) .full ds0 ∗ ptsTo uPtr dq uBs ∗
         ptsTo shiftTabAddr .discarded shiftBytes ∗ R) hisNeg ?_
      have hraw : pureDecimalToF64 ds0 = 0#64 := by
        unfold pureDecimalToF64; simp only [hempty, Bool.false_eq_true, hlt324, ↓reduceIte]
      have hp := hPost ds0
      dsimp only at hp
      rw [show pureDecimalToF64 (pureParseDecimalSeq uBs) = 0#64 from hraw] at hp
      simpa only [show (0#64 : BitVec 64) ||| ((0#64 : BitVec 64) <<< 52) = 0#64 from rfl] using hp
    · simp only [hlt324, decide_false, Bool.false_eq_true, ↓reduceIte]
      -- Block 36: check dp ≤ 309
      refine wpBlockTerm_enter envCtx cfg f64FromStr_l2 ab post tailPost onExit 36 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
      rw [trunc32_zext64]
      have hsle309 : BitVec.sle ds0.dp 0x00000135#32 = decide (ds0.dp.toInt ≤ 309) := by
        rw [BitVec.sle_eq_decide]; rfl
      rw [hsle309]
      by_cases hle309 : ds0.dp.toInt ≤ 309
      · simp only [hle309, decide_true, ↓reduceIte]
        -- Compute Loop 1 and Loop 2 unconditionally via decToF64Loop1_uncond / decToF64Loop2_uncond!
        have h0i : (0#32 : BitVec 32).toInt = 0 := rfl
        have hm1 : decLoop1Measure ds0 ≤ 20 := decLoop1Measure_le_20 hle309
        have ⟨ds1, e1, hL1_20, hds1_wf, hds1_ne, hds1_lo, hds1_le0, he1_lo, he1_hi⟩ :=
          decToF64Loop1_uncond 20 ds0 0#32 hwf0 hne0 (by omega) hle309 (by decide)
            (by change (0 : Int) + 60 * (decLoop1Measure ds0 : Int) ≤ 100000; omega) hm1
        have hL1_64 : decToF64Loop1 64 ds0 0#32 = some (ds1, e1) :=
          decToF64Loop1_fuel_ge 20 64 ds0 0#32 ds1 e1 (by decide) hL1_20 hds1_le0
        have hm2 : decLoop2Measure ds1 ≤ 22 := decLoop2Measure_le_22 hds1_lo
        have ⟨ds2, e2Raw, hL2_22, _, _, hds2_dp, hds2_d0, he2_lo', he2_hi'⟩ :=
          decToF64Loop2_uncond 22 ds1 e1 hds1_wf hds1_ne hds1_lo hds1_le0
            (by omega) (by omega) hm2
        have hL2_64 : decToF64Loop2 64 ds1 e1 = some (ds2, e2Raw) :=
          decToF64Loop2_fuel_ge 22 64 ds1 e1 ds2 e2Raw (by decide) hL2_22 hds2_dp hds2_d0
        have he2_lo : -3000 ≤ e2Raw.toInt := by omega
        have he2_hi : e2Raw.toInt ≤ 3000 := by omega
        have hraw_eq : pureDecimalToF64 ds0 =
            (let e2 := e2Raw - 1#32
             let (ds3, e3) := if e2.toInt < -1022 then decToF64Loop3 64 ds2 e2 else (ds2, e2)
             ffsFromBlk61Bits ds3 e3) := by
          unfold pureDecimalToF64
          simp only [hempty, Bool.false_eq_true, hlt324, show ¬(ds0.dp.toInt > 309) by omega, ↓reduceIte]
          rw [hL1_64]; dsimp only; rw [hL2_64]; rfl
        have hPost' : ∀ dsFinal : PureDecSeq,
            let e2 := e2Raw - 1#32
            let (ds3, e3) := if e2.toInt < -1022 then decToF64Loop3 64 ds2 e2 else (ds2, e2)
            let rawBits := ffsFromBlk61Bits ds3 e3
            let finalBits := if isNeg then PureFp.fpNeg64 rawBits else rawBits
            (ptsTo outPtr .full [0#8] ∗ ptsToUninit (outPtr + 1#64) 7 ∗
             ptsToU64 (outPtr + 8#64) .full finalBits ∗ DecimalSeqAt (ab 0) .full dsFinal ∗
             ptsTo shiftTabAddr .discarded shiftBytes ∗ (ptsTo uPtr dq uBs ∗ R)) ⊢ post [] := by
          intro dsFinal
          have hp := hPost dsFinal
          dsimp only at hp ⊢
          rw [show pureDecimalToF64 (pureParseDecimalSeq uBs) = _ from hraw_eq] at hp
          exact Entails.trans (by sep_perm) hp
        -- Block 43: check dp < 1 -> Block 49 (skip Loop 1) or Block 44 (Loop 1)
        refine wpBlockTerm_enter envCtx cfg f64FromStr_l2 ab post tailPost onExit 43 _ _ _ _ rfl _ ?_
        refine wpOps_skipPure_direct rfl ?_
        apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
        rw [trunc32_zext64, hShiftSym]
        have hslt1 : BitVec.slt ds0.dp 1#32 = decide (ds0.dp.toInt ≤ 0) := by
          rw [BitVec.slt_eq_decide]
          by_cases h : ds0.dp.toInt ≤ 0 <;> simp [h] <;> omega
        rw [hslt1]
        by_cases hle0 : ds0.dp.toInt ≤ 0
        · simp only [hle0, decide_true, ↓reduceIte]
          unfold decToF64Loop1 at hL1_20
          simp only [show ¬(ds0.dp.toInt > 0) by omega, ↓reduceIte,
            Option.some.injEq, Prod.mk.injEq] at hL1_20
          rcases hL1_20 with ⟨rfl, rfl⟩
          -- Block 49 -> Block 50
          refine wpBlockTerm_enter envCtx cfg f64FromStr_l2 ab post tailPost onExit 49 _ _ _ _ rfl _ ?_
          refine wpOps_skipPure_direct rfl ?_
          apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
          simp only [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
          rw [show (0#64 : BitVec 64) = BitVec.zeroExtend 64 0#32 from rfl]
          refine Entails.trans (by sep_perm :
              _ ⊢ ptsToUninit outPtr 16 ∗ DecimalSeqAt (ab 0) .full ds0 ∗
                ptsTo shiftTabAddr .discarded shiftBytes ∗ (ptsTo uPtr dq uBs ∗ R)) ?_
          exact ffs_blk50_wp envCtx cfg ab post tailPost onExit hRightShift hLeftShift hRound
            outPtr shiftTabAddr shiftBytes b0 isNeg ds2 e2Raw (ptsTo uPtr dq uBs ∗ R)
            hisNeg hShiftLen hShiftGet hds2_dp hds2_d0 he2_lo he2_hi hPost'
            22 ds0 0#32 hwf0 hne0 (by omega) (by omega) hL2_22
        · simp only [hle0, decide_false, Bool.false_eq_true, ↓reduceIte]
          simp only [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
          rw [show (0#64 : BitVec 64) = BitVec.zeroExtend 64 0#32 from rfl]
          refine Entails.trans (by sep_perm :
              _ ⊢ ptsToUninit outPtr 16 ∗ DecimalSeqAt (ab 0) .full ds0 ∗
                ptsTo shiftTabAddr .discarded shiftBytes ∗ (ptsTo uPtr dq uBs ∗ R)) ?_
          exact ffs_blk44_wp envCtx cfg ab post tailPost onExit hRightShift hLeftShift hRound
            outPtr shiftTabAddr shiftBytes b0 isNeg ds1 e1 ds2 e2Raw (ptsTo uPtr dq uBs ∗ R)
            hisNeg hShiftLen hShiftGet hds1_wf hds1_ne (by omega) hds1_le0 hL2_22
            hds2_dp hds2_d0 he2_lo he2_hi hPost'
            20 ds0 0#32 hwf0 hne0 (by omega) hle309 hL1_20
      · simp only [hle309, decide_false, Bool.false_eq_true, ↓reduceIte]
        refine Entails.trans (by sep_perm :
            _ ⊢ ptsToUninit outPtr 16 ∗
              (DecimalSeqAt (ab 0) .full ds0 ∗ ptsTo uPtr dq uBs ∗
               ptsTo shiftTabAddr .discarded shiftBytes ∗ R)) ?_
        refine ffs_blk37_wp envCtx cfg ab post tailPost onExit outPtr b0 isNeg
          (DecimalSeqAt (ab 0) .full ds0 ∗ ptsTo uPtr dq uBs ∗
           ptsTo shiftTabAddr .discarded shiftBytes ∗ R) hisNeg ?_
        have hraw : pureDecimalToF64 ds0 = f64PosInf := by
          unfold pureDecimalToF64
          simp only [hempty, Bool.false_eq_true, hlt324, show ds0.dp.toInt > 309 by omega, ↓reduceIte]
        have hp := hPost ds0
        dsimp only at hp
        rw [show pureDecimalToF64 (pureParseDecimalSeq uBs) = f64PosInf from hraw] at hp
        exact hp

end VerifiedLibraries.RustStd
