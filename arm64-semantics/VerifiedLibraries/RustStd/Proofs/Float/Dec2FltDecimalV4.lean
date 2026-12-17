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
public import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltRoundV4

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.RustStd.Pure.Float
open VerifiedLibraries.RustStd.Pure.Float.Dec2Flt

/-! ## 1. `DecimalSeq::round` V4 WP Proof -/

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
    rw [Nat.pow_succ]
    omega

private theorem buf_getD_digit {buf : List (BitVec 8)} {digits : List Nat} {i : Nat}
    (hbuf : buf.take digits.length = digits.map (BitVec.ofNat 8))
    (hi : i < digits.length) :
    buf.getD i 0#8 = BitVec.ofNat 8 (digits.getD i 0) := by
  have hlen_take : i < (buf.take digits.length).length := by
    rw [hbuf, List.length_map]; exact hi
  have hle_buf : digits.length ≤ buf.length := by
    have h := congrArg List.length hbuf
    rw [List.length_take, List.length_map] at h
    omega
  have h1 : (buf.take digits.length)[i]'hlen_take = (digits.map (BitVec.ofNat 8))[i]'(by simp [hi]) := by
    congr 1
  rw [List.getElem_take] at h1
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < buf.length),
      Option.getD_some, h1, List.getElem_map,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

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

private theorem bv64_mul10_shift_add {a : Nat} (ha : a * 10 < 2 ^ 64) :
    ((BitVec.ofNat 64 a + BitVec.ofNat 64 a <<< ((2#64 : BitVec 64).toNat % 64)) <<<
      ((1#64 : BitVec 64).toNat % 64)) =
      BitVec.ofNat 64 (a * 10) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  change ((a % 2 ^ 64 + a % 2 ^ 64 * 4 % 2 ^ 64) % 2 ^ 64) * 2 % 2 ^ 64 = a * 10 % 2 ^ 64
  have ha' : a * 10 < 2 ^ 64 := ha
  omega

private theorem round_tail_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (ptr : BitVec 64) (dq : Dfrac) (ds : PureDecSeq) (buf padTail : List (BitVec 8))
    (hwf : ds.WF) (hne : ds.digits.isEmpty = false)
    (hmsb : ds.dp.msb = false) (hdp_le : ds.dp.toNat ≤ 18)
    (hbuf_len : buf.length = 768)
    (hbuf_take : buf.take ds.digits.length = ds.digits.map (BitVec.ofNat 8))
    (acc : Nat)
    (hacc : acc = (List.range ds.dp.toNat).foldl (fun a i => a * 10 + ds.digits.getD i 0) 0)
    (hPost :
      (ptsToU64 ptr dq (BitVec.ofNat 64 ds.digits.length) ∗
       ptsTo (ptr + 8#64) dq buf ∗
       ptsToU32 (ptr + 776#64) dq ds.dp ∗
       ptsToU8 (ptr + 780#64) dq (if ds.truncated then 1#8 else 0#8) ∗
       ptsTo (ptr + 781#64) dq padTail) ⊢
      post [.int .w64 (pureDecimalRound ds)]) :
    (ptsToU64 ptr dq (BitVec.ofNat 64 ds.digits.length) ∗
     ptsTo (ptr + 8#64) dq buf ∗
     ptsToU32 (ptr + 776#64) dq ds.dp ∗
     ptsToU8 (ptr + 780#64) dq (if ds.truncated then 1#8 else 0#8) ∗
     ptsTo (ptr + 781#64) dq padTail) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg decSeqRound_l2 ab post tailPost onExit 10
      [.int .w64 (BitVec.ofNat 64 acc),
       .int .w64 (ds.dp.zeroExtend 64),
       .int .w64 (BitVec.ofNat 64 ds.digits.length),
       .int .w64 ptr] := by
  have hdp_eq : ds.dp.zeroExtend 64 = BitVec.ofNat 64 ds.dp.toNat := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : ds.dp.toNat < 2 ^ 64)]
  have hlen_le : ds.digits.length ≤ 768 := hwf.len_le
  have hret : ∀ (res : BitVec 64), res = pureDecimalRound ds →
      (ptsToU64 ptr dq (BitVec.ofNat 64 ds.digits.length) ∗
       ptsTo (ptr + 8#64) dq buf ∗
       ptsToU32 (ptr + 776#64) dq ds.dp ∗
       ptsToU8 (ptr + 780#64) dq (if ds.truncated then 1#8 else 0#8) ∗
       ptsTo (ptr + 781#64) dq padTail) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg decSeqRound_l2 ab post tailPost onExit 19
        [.int .w64 res] := by
    intro res hres
    refine wpBlockTerm_enter envCtx cfg decSeqRound_l2 ab post tailPost onExit 19 _ _ _ _ rfl _ ?_
    apply wpOps_nil_erased; apply wpTerm_ret_erased; v4_eval; rw [hres]; exact hPost
  have hinc : ∀ (res : BitVec 64), res + 1#64 = pureDecimalRound ds →
      (ptsToU64 ptr dq (BitVec.ofNat 64 ds.digits.length) ∗
       ptsTo (ptr + 8#64) dq buf ∗
       ptsToU32 (ptr + 776#64) dq ds.dp ∗
       ptsToU8 (ptr + 780#64) dq (if ds.truncated then 1#8 else 0#8) ∗
       ptsTo (ptr + 781#64) dq padTail) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg decSeqRound_l2 ab post tailPost onExit 18
        [.int .w64 res] := by
    intro res hres
    refine wpBlockTerm_enter envCtx cfg decSeqRound_l2 ab post tailPost onExit 18 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
    exact hret (res + 1#64) hres
  have h17 : ∀ (d : Nat), d < 10 →
      (if decide (d > 4) = true then BitVec.ofNat 64 (acc + 1) else BitVec.ofNat 64 acc) =
        pureDecimalRound ds →
      (ptsToU64 ptr dq (BitVec.ofNat 64 ds.digits.length) ∗
       ptsTo (ptr + 8#64) dq buf ∗
       ptsToU32 (ptr + 776#64) dq ds.dp ∗
       ptsToU8 (ptr + 780#64) dq (if ds.truncated then 1#8 else 0#8) ∗
       ptsTo (ptr + 781#64) dq padTail) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg decSeqRound_l2 ab post tailPost onExit 17
        [.int .w64 (BitVec.ofNat 64 acc), .int .w64 ((BitVec.ofNat 8 d).zeroExtend 64)] := by
    intro d hd hres
    refine wpBlockTerm_enter envCtx cfg decSeqRound_l2 ab post tailPost onExit 17 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
    have hule : BitVec.ule (BitVec.truncate 32 ((BitVec.ofNat 8 d).zeroExtend 64)) 4#32 =
        decide (d ≤ 4) := by
      simp [BitVec.ule, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (by omega : d < 256), Nat.mod_eq_of_lt (by omega : d < 2 ^ 32)]
    rw [hule]
    by_cases h4 : d ≤ 4
    · simp only [h4, decide_true, ↓reduceIte]
      have hgt : decide (d > 4) = false := by simp; omega
      rw [hgt] at hres; simp only [Bool.false_eq_true, ↓reduceIte] at hres
      exact hret _ hres
    · simp only [h4, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hgt : decide (d > 4) = true := by simp; omega
      rw [hgt] at hres; simp only [↓reduceIte] at hres
      exact hinc _ (by rw [← BitVec.ofNat_add]; exact hres)
  -- Block 10
  refine wpBlockTerm_enter envCtx cfg decSeqRound_l2 ab post tailPost onExit 10 _ _ _ _ rfl _ ?_
  refine wpOps_skipPure_direct rfl ?_
  apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
  rw [hdp_eq]
  have hule10 : BitVec.ule (BitVec.ofNat 64 ds.digits.length) (BitVec.ofNat 64 ds.dp.toNat) =
      decide (ds.digits.length ≤ ds.dp.toNat) := by
    simp [BitVec.ule, Nat.mod_eq_of_lt (by omega : ds.digits.length < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : ds.dp.toNat < 2 ^ 64)]
  rw [hule10]
  by_cases hle_dp : ds.digits.length ≤ ds.dp.toNat
  · simp only [hle_dp, decide_true, ↓reduceIte]
    exact hret _ (by rw [pureDecimalRound_of_le18 ds hne hmsb hdp_le]; simp [hle_dp, hacc])
  · simp only [hle_dp, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hdp_lt : ds.dp.toNat < ds.digits.length := by omega
    -- Block 11
    refine wpBlockTerm_enter envCtx cfg decSeqRound_l2 ab post tailPost onExit 11 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_; v4_eval
    have haddr11 : ptr + BitVec.ofNat 64 ds.dp.toNat + 8#64 =
        ptr + 8#64 + BitVec.ofNat 64 ds.dp.toNat := by
      rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 ds.dp.toNat) 8#64]
    refine Entails.trans (by sep_perm)
      (wpOps_load_byte_at_erased _ _ _ _ _ _ _ _ _ (ptr + 8#64) dq buf ds.dp.toNat
        (by v4_eval; exact haddr11) (by omega) ?_)
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToU64 ptr dq (BitVec.ofNat 64 ds.digits.length) ∗
       ptsTo (ptr + 8#64) dq buf ∗
       ptsToU32 (ptr + 776#64) dq ds.dp ∗
       ptsToU8 (ptr + 780#64) dq (if ds.truncated then 1#8 else 0#8) ∗
       ptsTo (ptr + 781#64) dq padTail)) ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
    have hdig_dp : buf.getD ds.dp.toNat 0#8 = BitVec.ofNat 8 (ds.digits.getD ds.dp.toNat 0) :=
      buf_getD_digit hbuf_take hdp_lt
    have hd_lt10 : ds.digits.getD ds.dp.toNat 0 < 10 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hdp_lt, Option.getD_some]
      exact hwf.lt10 _ (List.getElem_mem ..)
    rw [hdig_dp]
    have hne11 : (BitVec.ofNat 64 ds.dp.toNat + 1#64 != BitVec.ofNat 64 ds.digits.length) =
        decide (ds.dp.toNat + 1 ≠ ds.digits.length) := by
      rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_eq]
      constructor
      · intro h heq; apply h; rw [← heq, BitVec.ofNat_add]
      · intro h heq; apply h
        have ht := congrArg BitVec.toNat heq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at ht
        simp [Nat.mod_eq_of_lt (by omega : ds.dp.toNat < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : ds.dp.toNat + 1 < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : ds.digits.length < 2 ^ 64)] at ht
        exact ht
    rw [hne11]
    by_cases hlast : ds.dp.toNat + 1 = ds.digits.length
    · simp only [hlast, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      -- Block 12
      refine wpBlockTerm_enter envCtx cfg decSeqRound_l2 ab post tailPost onExit 12 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
      have hne5 : (BitVec.truncate 32 ((BitVec.ofNat 8 (ds.digits.getD ds.dp.toNat 0)).zeroExtend 64) != 5#32) =
          decide (ds.digits.getD ds.dp.toNat 0 ≠ 5) := by
        rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_eq]
        constructor
        · intro h heq; apply h; rw [heq]; decide
        · intro h heq; apply h
          have ht := congrArg BitVec.toNat heq
          simp only [BitVec.truncate_eq_setWidth, 
            BitVec.toNat_setWidth, BitVec.toNat_ofNat] at ht
          omega
      rw [hne5]
      by_cases hd5 : ds.digits.getD ds.dp.toNat 0 = 5
      · simp only [hd5, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
        -- Block 13
        refine wpBlockTerm_enter envCtx cfg decSeqRound_l2 ab post tailPost onExit 13 _ _ _ _ rfl _ ?_
        refine wpOps_skipPure_direct rfl ?_; v4_eval
        refine Entails.trans (by sep_perm)
          (wpOps_load_u8_erased _ _ _ _ _ _ _ _ _ (ptr + 780#64) dq
            (if ds.truncated then 1#8 else 0#8) rfl ?_)
        refine Entails.trans (by sep_perm : _ ⊢
          (ptsToU64 ptr dq (BitVec.ofNat 64 ds.digits.length) ∗
           ptsTo (ptr + 8#64) dq buf ∗
           ptsToU32 (ptr + 776#64) dq ds.dp ∗
           ptsToU8 (ptr + 780#64) dq (if ds.truncated then 1#8 else 0#8) ∗
           ptsTo (ptr + 781#64) dq padTail)) ?_
        refine wpOps_skipPure_direct rfl ?_
        apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
        have htr_cond :
            (((if ds.truncated = true then (1#8 : BitVec 8) else 0#8).zeroExtend 64 &&& 1#64) != 0#64) =
              ds.truncated := by
          cases ds.truncated <;> decide
        rw [htr_cond]
        by_cases htr : ds.truncated = true
        · refine entails_ite_true htr ?_
          exact hinc _ (by
            rw [pureDecimalRound_of_le18 ds hne hmsb hdp_le, ← BitVec.ofNat_add]
            simp only [hle_dp, ↓reduceIte, hlast, beq_self_eq_true, hd5, Bool.and_self,
              htr, Bool.true_or, hacc])
        · have htrf : ds.truncated = false := Bool.eq_false_iff.mpr htr
          refine entails_ite_false htrf ?_
          -- Block 14
          refine wpBlockTerm_enter envCtx cfg decSeqRound_l2 ab post tailPost onExit 14 _ _ _ _ rfl _ ?_
          refine wpOps_skipPure_direct rfl ?_
          apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
          have hdp0 : (BitVec.truncate 32 (BitVec.ofNat 64 ds.dp.toNat) == 0#32) =
              decide (ds.dp.toNat = 0) := by
            rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
            constructor
            · intro h; have ht := congrArg BitVec.toNat h
              simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at ht
              omega
            · intro h; rw [h]; decide
          rw [hdp0]
          by_cases hdpz : ds.dp.toNat = 0
          · simp only [hdpz, decide_true, ↓reduceIte]
            exact hret _ (by
              rw [pureDecimalRound_of_le18 ds hne hmsb hdp_le]
              have hgt0 : decide (ds.dp.toNat > 0) = false := by simp [hdpz]
              simp only [hle_dp, ↓reduceIte, hlast, beq_self_eq_true, hd5, Bool.and_self,
                htrf, hgt0, Bool.false_and, Bool.false_or, Bool.false_eq_true, hacc])
          · simp only [hdpz, decide_false, Bool.false_eq_true, ↓reduceIte]
            -- Block 15
            refine wpBlockTerm_enter envCtx cfg decSeqRound_l2 ab post tailPost onExit 15 _ _ _ _ rfl _ ?_
            refine wpOps_skipPure_direct rfl ?_; v4_eval
            have hprev_addr : ptr + BitVec.ofNat 64 ds.dp.toNat + 8#64 + 0xffffffffffffffff#64 =
                ptr + 8#64 + BitVec.ofNat 64 (ds.dp.toNat - 1) := by
              rw [haddr11, BitVec.add_assoc]
              have hdp_sub : BitVec.ofNat 64 ds.dp.toNat = BitVec.ofNat 64 (ds.dp.toNat - 1) + 1#64 := by
                rw [← BitVec.ofNat_add]; congr 1; omega
              rw [hdp_sub, BitVec.add_assoc (BitVec.ofNat 64 (ds.dp.toNat - 1)) 1#64]
              have h0 : (1#64 : BitVec 64) + 0xffffffffffffffff#64 = 0#64 := by decide
              rw [h0, BitVec.add_zero]
            refine Entails.trans (by sep_perm)
              (wpOps_load_byte_at_erased _ _ _ _ _ _ _ _ _ (ptr + 8#64) dq buf (ds.dp.toNat - 1)
                (by v4_eval; exact hprev_addr) (by omega) ?_)
            refine Entails.trans (by sep_perm : _ ⊢
              (ptsToU64 ptr dq (BitVec.ofNat 64 ds.digits.length) ∗
               ptsTo (ptr + 8#64) dq buf ∗
               ptsToU32 (ptr + 776#64) dq ds.dp ∗
               ptsToU8 (ptr + 780#64) dq (if ds.truncated then 1#8 else 0#8) ∗
               ptsTo (ptr + 781#64) dq padTail)) ?_
            refine wpOps_skipPure_direct rfl ?_
            apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
            have hdig_prev : buf.getD (ds.dp.toNat - 1) 0#8 =
                BitVec.ofNat 8 (ds.digits.getD (ds.dp.toNat - 1) 0) :=
              buf_getD_digit hbuf_take (by omega)
            have hprev_lt10 : ds.digits.getD (ds.dp.toNat - 1) 0 < 10 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
              exact hwf.lt10 _ (List.getElem_mem ..)
            rw [hdig_prev]
            have hodd : (((BitVec.ofNat 8 (ds.digits.getD (ds.dp.toNat - 1) 0)).zeroExtend 64 &&& 1#64) != 0#64) =
                (ds.digits.getD (ds.dp.toNat - 1) 0 % 2 == 1) := by
              have hfin : ∀ k : Fin 10,
                  (((BitVec.ofNat 8 k.val).zeroExtend 64 &&& 1#64) != 0#64) = (k.val % 2 == 1) := by decide
              exact hfin ⟨_, hprev_lt10⟩
            rw [hodd]
            have hgt0 : decide (ds.dp.toNat > 0) = true := by simp; omega
            by_cases ho : (ds.digits.getD (ds.dp.toNat - 1) 0 % 2 == 1) = true
            · simp only [ho, ↓reduceIte]
              exact hinc _ (by
                rw [pureDecimalRound_of_le18 ds hne hmsb hdp_le, ← BitVec.ofNat_add]
                simp only [hle_dp, ↓reduceIte, hlast, beq_self_eq_true, hd5, Bool.and_self,
                  htrf, hgt0, ho, Bool.false_or, hacc])
            · simp only [ho, Bool.false_eq_true, ↓reduceIte]
              refine wpBlockTerm_enter envCtx cfg decSeqRound_l2 ab post tailPost onExit 16 _ _ _ _ rfl _ ?_
              apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
              have hof : (ds.digits.getD (ds.dp.toNat - 1) 0 % 2 == 1) = false :=
                Bool.eq_false_iff.mpr ho
              exact hret _ (by
                rw [pureDecimalRound_of_le18 ds hne hmsb hdp_le]
                simp only [hle_dp, ↓reduceIte, hlast, beq_self_eq_true, hd5, Bool.and_self,
                  htrf, hgt0, hof, Bool.true_and, Bool.false_or, Bool.false_eq_true, hacc])
      · simp only [hd5, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
        exact h17 _ hd_lt10 (by
          rw [pureDecimalRound_of_le18 ds hne hmsb hdp_le]
          have hne5b : (ds.digits.getD ds.dp.toNat 0 == 5) = false := beq_false_of_ne hd5
          simp only [hle_dp, ↓reduceIte, hlast, beq_self_eq_true, hne5b, Bool.true_and,
            Bool.false_eq_true, hacc]
          split <;> rfl)
    · simp only [hlast, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
      exact h17 _ hd_lt10 (by
        rw [pureDecimalRound_of_le18 ds hne hmsb hdp_le]
        have hnel : (ds.dp.toNat + 1 == ds.digits.length) = false := beq_false_of_ne hlast
        simp only [hle_dp, ↓reduceIte, hnel, Bool.false_and, Bool.false_eq_true, hacc]
        split <;> rfl)

private theorem round_loop_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (ptr : BitVec 64) (dq : Dfrac) (ds : PureDecSeq) (buf padTail : List (BitVec 8))
    (hwf : ds.WF) (hne : ds.digits.isEmpty = false)
    (hmsb : ds.dp.msb = false) (hdp_le : ds.dp.toNat ≤ 18)
    (hbuf_len : buf.length = 768)
    (hbuf_take : buf.take ds.digits.length = ds.digits.map (BitVec.ofNat 8))
    (hPost :
      (ptsToU64 ptr dq (BitVec.ofNat 64 ds.digits.length) ∗
       ptsTo (ptr + 8#64) dq buf ∗
       ptsToU32 (ptr + 776#64) dq ds.dp ∗
       ptsToU8 (ptr + 780#64) dq (if ds.truncated then 1#8 else 0#8) ∗
       ptsTo (ptr + 781#64) dq padTail) ⊢
      post [.int .w64 (pureDecimalRound ds)]) :
    ∀ (rem i acc : Nat),
      i + rem = ds.dp.toNat →
      0 < rem →
      acc = (List.range i).foldl (fun a j => a * 10 + ds.digits.getD j 0) 0 →
      (ptsToU64 ptr dq (BitVec.ofNat 64 ds.digits.length) ∗
       ptsTo (ptr + 8#64) dq buf ∗
       ptsToU32 (ptr + 776#64) dq ds.dp ∗
       ptsToU8 (ptr + 780#64) dq (if ds.truncated then 1#8 else 0#8) ∗
       ptsTo (ptr + 781#64) dq padTail) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg decSeqRound_l2 ab post tailPost onExit 8
        [.int .w64 (BitVec.ofNat 64 acc),
         .int .w64 (ds.dp.zeroExtend 64),
         .int .w64 (BitVec.ofNat 64 ds.digits.length),
         .int .w64 ptr,
         .int .w64 (BitVec.ofNat 64 i),
         .int .w64 (ptr + 8#64)] := by
  intro rem
  induction rem with
  | zero => intro _ _ _ hpos; omega
  | succ rem' ih =>
    intro i acc hsum _ hacc
    have hdp_eq : ds.dp.zeroExtend 64 = BitVec.ofNat 64 ds.dp.toNat := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : ds.dp.toNat < 2 ^ 64)]
    have hlen_le : ds.digits.length ≤ 768 := hwf.len_le
    have hacc_lt : acc * 10 < 2 ^ 64 := by
      have h1 := round_intVal_bound ds hwf i
      have h2 : 10 ^ i ≤ 10 ^ 17 := Nat.pow_le_pow_right (by decide) (by omega)
      have h3 : 10 ^ 17 * 10 < 2 ^ 64 := by decide
      rw [hacc]; omega
    have h7 : ∀ (acc' : Nat),
        acc' = (List.range (i + 1)).foldl (fun a j => a * 10 + ds.digits.getD j 0) 0 →
        (ptsToU64 ptr dq (BitVec.ofNat 64 ds.digits.length) ∗
         ptsTo (ptr + 8#64) dq buf ∗
         ptsToU32 (ptr + 776#64) dq ds.dp ∗
         ptsToU8 (ptr + 780#64) dq (if ds.truncated then 1#8 else 0#8) ∗
         ptsTo (ptr + 781#64) dq padTail) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg decSeqRound_l2 ab post tailPost onExit 7
          [.int .w64 (BitVec.ofNat 64 acc'),
           .int .w64 (ds.dp.zeroExtend 64),
           .int .w64 (BitVec.ofNat 64 ds.digits.length),
           .int .w64 ptr,
           .int .w64 (BitVec.ofNat 64 i),
           .int .w64 (ptr + 8#64)] := by
      intro acc' hacc'
      refine wpBlockTerm_enter envCtx cfg decSeqRound_l2 ab post tailPost onExit 7 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
      rw [← BitVec.ofNat_add]
      have hcmp : (ds.dp.zeroExtend 64 == BitVec.ofNat 64 (i + 1)) = decide (rem' = 0) := by
        rw [hdp_eq, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
        constructor
        · intro h; have ht := congrArg BitVec.toNat h
          simp [Nat.mod_eq_of_lt (by omega : ds.dp.toNat < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 64)] at ht; omega
        · intro h; congr 1; omega
      rw [hcmp]
      cases rem' with
      | zero =>
        simp only [decide_true, ↓reduceIte]
        exact round_tail_wp envCtx cfg ab post tailPost onExit ptr dq ds buf padTail
          hwf hne hmsb hdp_le hbuf_len hbuf_take acc'
          (by simpa [show i + 1 = ds.dp.toNat by omega] using hacc') hPost
      | succ r'' =>
        simp only [Nat.succ_ne_zero, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact ih (i + 1) acc' (by omega) (by omega) hacc'
    -- Block 8
    refine wpBlockTerm_enter envCtx cfg decSeqRound_l2 ab post tailPost onExit 8 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
    rw [bv64_mul10_shift_add hacc_lt]
    have huge : BitVec.ule (BitVec.ofNat 64 ds.digits.length) (BitVec.ofNat 64 i) =
        decide (ds.digits.length ≤ i) := by
      simp [BitVec.ule, Nat.mod_eq_of_lt (by omega : ds.digits.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]
    rw [huge]
    by_cases hge : ds.digits.length ≤ i
    · simp only [hge, decide_true, ↓reduceIte]
      have hdi0 : ds.digits.getD i 0 = 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, Option.getD_none]
      exact h7 (acc * 10) (by rw [range_foldl_succ, ← hacc, hdi0, Nat.add_zero])
    · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hilt : i < ds.digits.length := by omega
      -- Block 9
      refine wpBlockTerm_enter envCtx cfg decSeqRound_l2 ab post tailPost onExit 9 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_; v4_eval
      refine Entails.trans (by sep_perm)
        (wpOps_load_byte_at_erased _ _ _ _ _ _ _ _ _ (ptr + 8#64) dq buf i rfl (by omega) ?_)
      refine Entails.trans (by sep_perm) ?_
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
      have hdig : buf.getD i 0#8 = BitVec.ofNat 8 (ds.digits.getD i 0) :=
        buf_getD_digit hbuf_take hilt
      have hd_lt10 : ds.digits.getD i 0 < 10 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hilt, Option.getD_some]
        exact hwf.lt10 _ (List.getElem_mem ..)
      have hzext : (buf.getD i 0#8).zeroExtend 64 = BitVec.ofNat 64 (ds.digits.getD i 0) := by
        rw [hdig]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        omega
      rw [hzext, ← BitVec.ofNat_add]
      exact Entails.trans (by sep_perm)
        (h7 (acc * 10 + ds.digits.getD i 0) (by rw [range_foldl_succ, ← hacc]))

theorem decSeqRound_wp_ok
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (ptr : BitVec 64) (dq : Dfrac) (ds : PureDecSeq) (hwf : ds.WF) :
    DecimalSeqAt ptr dq ds ⊢
      wpFnTerm arm64V4Arch .erased envCtx cfg decSeqRound_l2 ab
        (fun rets => |==> (allocaRes decSeqRound_l2.allocas ab ∗
          (⌜rets = [.int .w64 (pureDecimalRound ds)]⌝ ∗ DecimalSeqAt ptr dq ds)))
        (fun _ => ⌜False⌝) onExit [.int .w64 ptr] := by
  dsimp only [wpFnTerm]
  refine Entails.trans (by rw [decimalSeqAt_def]; exact Entails.refl _) ?_
  apply sepExists_elim; intro buf
  apply sepExists_elim; intro padTail
  refine Entails.trans (by sep_perm) ?_
  apply sepImp_elim; apply AtomSep.pure_elim
  rintro ⟨hlen_le, hbuf_len, hbuf_take, hpad_len, hva⟩
  apply sepImp_intro
  refine Entails.trans (by sep_perm : emp ∗ _ ⊢ _) ?_
  have hPost :
      (ptsToU64 ptr dq (BitVec.ofNat 64 ds.digits.length) ∗
       ptsTo (ptr + 8#64) dq buf ∗
       ptsToU32 (ptr + 776#64) dq ds.dp ∗
       ptsToU8 (ptr + 780#64) dq (if ds.truncated then 1#8 else 0#8) ∗
       ptsTo (ptr + 781#64) dq padTail) ⊢
      |==> (allocaRes decSeqRound_l2.allocas ab ∗
        (⌜([Val.int .w64 (pureDecimalRound ds)] : List Val) = [Val.int .w64 (pureDecimalRound ds)]⌝ ∗
         DecimalSeqAt ptr dq ds)) := by
    refine Entails.trans ?_ (AtomSep.bupd_intro _)
    dsimp only [allocaRes, decSeqRound_l2, List.foldr]
    rw [decimalSeqAt_def]
    refine Entails.trans (by sep_perm : _ ⊢ emp ∗ (emp ∗ _))
      (sepConj_mono_right _ (sepConj_mono (AtomSep.pure_intro rfl) ?_))
    refine Entails.trans ?_ (sepExists_intro _ buf)
    refine Entails.trans ?_ (sepExists_intro _ padTail)
    refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
      (sepConj_mono (AtomSep.pure_intro ⟨hlen_le, hbuf_len, hbuf_take, hpad_len, hva⟩) (Entails.refl _))
  -- Block 0
  change _ ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg decSeqRound_l2 ab _ _ onExit 0 _
  refine wpBlockTerm_enter envCtx cfg decSeqRound_l2 ab _ _ onExit 0 _ _ _ _ rfl _ ?_
  refine wpOps_load_u64_erased _ _ _ _ _ _ _ _ _ ptr dq (BitVec.ofNat 64 ds.digits.length) rfl ?_
  refine wpOps_skipPure_direct rfl ?_
  apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
  have hlen0 : (BitVec.ofNat 64 ds.digits.length == 0#64) = ds.digits.isEmpty := by
    cases hdig : ds.digits with
    | nil => rfl
    | cons d rest =>
      simp only [List.length_cons, List.isEmpty_cons, beq_eq_false_iff_ne]
      intro h; have ht := congrArg BitVec.toNat h
      rw [hdig] at hlen_le; simp at hlen_le
      simp [Nat.mod_eq_of_lt (by omega : rest.length + 1 < 2 ^ 64)] at ht
  rw [hlen0]
  cases hne : ds.digits.isEmpty
  · simp only [Bool.false_eq_true, ↓reduceIte]
    -- Block 1
    refine wpBlockTerm_enter envCtx cfg decSeqRound_l2 ab _ _ onExit 1 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_; v4_eval
    refine Entails.trans (by sep_perm)
      (wpOps_load_u32_erased _ _ _ _ _ _ _ _ _ (ptr + 776#64) dq ds.dp rfl ?_)
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToU64 ptr dq (BitVec.ofNat 64 ds.digits.length) ∗
       ptsTo (ptr + 8#64) dq buf ∗
       ptsToU32 (ptr + 776#64) dq ds.dp ∗
       ptsToU8 (ptr + 780#64) dq (if ds.truncated then 1#8 else 0#8) ∗
       ptsTo (ptr + 781#64) dq padTail)) ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
    have hmsb_eq : ((ds.dp.zeroExtend 64 &&& 0x80000000#64) != 0#64) = ds.dp.msb := by
      have hbit : ((ds.dp.zeroExtend 64 &&& 0x80000000#64) != 0#64) = ds.dp.getLsbD 31 := by
        have h31 : (ds.dp.zeroExtend 64).getLsbD 31 = ds.dp.getLsbD 31 := by
          rw [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth]; rfl
        cases hb : ds.dp.getLsbD 31
        · simp only [bne_eq_false_iff_eq]
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          rw [BitVec.getLsbD_and]
          by_cases hi31 : i = 31
          · subst hi31; rw [h31, hb, Bool.false_and]; simp
          · have hz : (0x80000000#64 : BitVec 64).getLsbD i = false := by
              have hfin : ∀ j : Fin 64, j.val ≠ 31 → (0x80000000#64 : BitVec 64).getLsbD j.val = false := by
                decide
              exact hfin ⟨i, hi⟩ hi31
            simp [hz]
        · simp only [bne_iff_ne]
          intro h
          have hg := congrArg (fun v => v.getLsbD 31) h
          rw [BitVec.getLsbD_and, h31, hb] at hg
          have h1 : (0x80000000#64 : BitVec 64).getLsbD 31 = true := by decide
          rw [h1] at hg; simp at hg
      rw [hbit, BitVec.msb_eq_getLsbD_last]
    rw [hmsb_eq]
    cases hmsb : ds.dp.msb
    · simp only [Bool.false_eq_true, ↓reduceIte]
      -- Block 2
      refine wpBlockTerm_enter envCtx cfg decSeqRound_l2 ab _ _ onExit 2 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
      have htr32 : BitVec.truncate 32 (ds.dp.zeroExtend 64) = ds.dp := by
        apply BitVec.eq_of_toNat_eq
        simp
      rw [htr32]
      by_cases hdp_le : ds.dp.toNat ≤ 18
      · have hule18 : BitVec.ule ds.dp 18#32 = true := by
          simp [BitVec.ule]; exact hdp_le
        rw [hule18]; simp only [↓reduceIte]
        -- Block 5
        refine wpBlockTerm_enter envCtx cfg decSeqRound_l2 ab _ _ onExit 5 _ _ _ _ rfl _ ?_
        refine wpOps_skipPure_direct rfl ?_
        apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
        rw [BitVec.zero_or, htr32]
        by_cases hdp0 : ds.dp.toNat = 0
        · have heq0 : (ds.dp == 0#32) = true := by
            rw [beq_iff_eq]; apply BitVec.eq_of_toNat_eq; simp [hdp0]
          rw [heq0]; simp only [↓reduceIte]
          exact round_tail_wp envCtx cfg ab _ _ onExit ptr dq ds buf padTail
            hwf hne hmsb hdp_le hbuf_len hbuf_take 0
            (by simp [hdp0]) hPost
        · have hne0 : (ds.dp == 0#32) = false := by
            rw [beq_eq_false_iff_ne]; intro h; apply hdp0; rw [h]; rfl
          rw [hne0]; simp only [Bool.false_eq_true, ↓reduceIte]
          -- Block 6
          refine wpBlockTerm_enter envCtx cfg decSeqRound_l2 ab _ _ onExit 6 _ _ _ _ rfl _ ?_
          refine wpOps_skipPure_direct rfl ?_
          apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
          exact round_loop_wp envCtx cfg ab _ _ onExit ptr dq ds buf padTail
            hwf hne hmsb hdp_le hbuf_len hbuf_take hPost
            ds.dp.toNat 0 0 (by omega) (by omega) rfl
      · have hule18 : BitVec.ule ds.dp 18#32 = false := by
          simp [BitVec.ule]; omega
        rw [hule18]; simp only [Bool.false_eq_true, ↓reduceIte]
        -- Block 3
        refine wpBlockTerm_enter envCtx cfg decSeqRound_l2 ab _ _ onExit 3 _ _ _ _ rfl _ ?_
        refine wpOps_skipPure_direct rfl ?_
        apply wpOps_nil_erased; apply wpTerm_ret_erased; v4_eval
        have hres : pureDecimalRound ds = 0xffffffffffffffff#64 := by
          unfold pureDecimalRound; simp [hne, hmsb, show ds.dp.toNat > 18 by omega]
        simpa [hres] using hPost
    · simp only [↓reduceIte]
      -- Block 4
      refine wpBlockTerm_enter envCtx cfg decSeqRound_l2 ab _ _ onExit 4 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_ret_erased; v4_eval
      have hres : pureDecimalRound ds = 0#64 := by unfold pureDecimalRound; simp [hne, hmsb]
      simpa [hres] using hPost
  · simp only [↓reduceIte]
    -- Block 4
    refine wpBlockTerm_enter envCtx cfg decSeqRound_l2 ab _ _ onExit 4 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_ret_erased; v4_eval
    have hres : pureDecimalRound ds = 0#64 := by unfold pureDecimalRound; simp [hne]
    simpa [hres] using hPost

end VerifiedLibraries.RustStd
