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
public import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltRightShiftV4

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.RustStd.Pure.Float
open VerifiedLibraries.RustStd.Pure.Float.Dec2Flt

/-! ## Pure Arithmetic Helpers for `DecimalSeq::right_shift` -/

private theorem bv64_and_63_of_lt64 {s : Nat} (hs : s < 64) :
    (BitVec.ofNat 64 s &&& 0x3f#64) = BitVec.ofNat 64 s := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : s < 2 ^ 64)]
  change (s &&& 63) = s
  have h63 : (63 : Nat) = 2 ^ 6 - 1 := rfl
  rw [h63, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hs]

private theorem bv64_lsr_of_lt {a s : Nat} (ha : a < 2 ^ 64) (hs : s < 64) :
    (BitVec.ofNat 64 a >>> ((BitVec.ofNat 64 s).toNat % 64)) = BitVec.ofNat 64 (a >>> s) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ha, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : s < 2 ^ 64), Nat.mod_eq_of_lt hs,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.shiftRight_le a s) ha)]

private theorem bv64_mask_shift_eq {s : Nat} (hs1 : 1 ≤ s) (hs60 : s ≤ 60) :
    ~~~((0xffffffffffffffff#64 : BitVec 64) <<< ((BitVec.ofNat 64 s).toNat % 64)) =
      BitVec.ofNat 64 ((1 <<< s) - 1) := by
  have hfin : ∀ k : Fin 60,
      ~~~((0xffffffffffffffff#64 : BitVec 64) <<< ((BitVec.ofNat 64 (k.val + 1)).toNat % 64)) =
        BitVec.ofNat 64 ((1 <<< (k.val + 1)) - 1) := by decide
  simpa [show s - 1 + 1 = s by omega] using hfin ⟨s - 1, by omega⟩

private theorem bv64_and_mask_eq {a s : Nat} (ha : a < 2 ^ 64) (hs60 : s ≤ 60) :
    (BitVec.ofNat 64 a &&& BitVec.ofNat 64 ((1 <<< s) - 1)) =
      BitVec.ofNat 64 (a &&& ((1 <<< s) - 1)) := by
  have hm_lt : (1 <<< s) - 1 < 2 ^ 64 := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]
    have hp : 2 ^ s ≤ 2 ^ 60 := Nat.pow_le_pow_right (by decide) hs60
    have h60 : (2 ^ 60 : Nat) < 2 ^ 64 := by decide
    omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hm_lt,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_right hm_lt)]

private theorem ten_mul_two_pow_lt64 {s : Nat} (hs60 : s ≤ 60) : 10 * 2 ^ s < 2 ^ 64 := by
  have hp : 2 ^ s ≤ 2 ^ 60 := Nat.pow_le_pow_right (by decide) hs60
  have h60 : 10 * 2 ^ 60 < 2 ^ 64 := by decide
  omega

private theorem bv64_mul10_shift_add {a : Nat} (ha : a * 10 < 2 ^ 64) :
    ((BitVec.ofNat 64 a + (BitVec.ofNat 64 a <<< ((2#64 : BitVec 64).toNat % 64))) <<<
      ((1#64 : BitVec 64).toNat % 64)) = BitVec.ofNat 64 (a * 10) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  change (((a % 2 ^ 64 + a % 2 ^ 64 * 4 % 2 ^ 64) % 2 ^ 64) * 2) % 2 ^ 64 = (a * 10) % 2 ^ 64
  have ha' : a * 10 < 2 ^ 64 := ha
  omega

private theorem bv32_add_2047_slt_xor_ovf (x : BitVec 32) :
    (BitVec.slt (x + 2047#32) 0#32 != evalOvfPred .addS .w32 x 2047#32) =
      decide (x.toInt < -2047) := by
  dsimp only [evalOvfPred, W.bits]
  rw [BitVec.slt_eq_decide, Bool.eq_iff_iff, bne_iff_ne]
  have h0 : (0#32 : BitVec 32).toInt = 0 := by decide
  have h2047 : (2047#32 : BitVec 32).toInt = 2047 := by decide
  rw [h0, h2047]
  have hxi : x.toInt = if x.toNat < 2 ^ 31 then (x.toNat : Int) else (x.toNat : Int) - 2 ^ 32 := by
    rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  have hadd : (x + 2047#32).toInt =
      if (x.toNat + 2047) % 2 ^ 32 < 2 ^ 31 then ((x.toNat + 2047) % 2 ^ 32 : Int)
      else ((x.toNat + 2047) % 2 ^ 32 : Int) - 2 ^ 32 := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_add]
    have h2 : (2047#32 : BitVec 32).toNat = 2047 := rfl
    rw [h2]; split <;> omega
  have hxlt := x.isLt
  rw [hadd, hxi]
  by_cases h1 : x.toNat < 2 ^ 31 <;> by_cases h2 : (x.toNat + 2047) % 2 ^ 32 < 2 ^ 31 <;>
    simp only [h1, h2, ↓reduceIte, ne_eq, decide_eq_decide, decide_eq_true_eq] <;> omega

private theorem buf_getD_digit {buf : List (BitVec 8)} {digits : List Nat} {i : Nat}
    (hbuf : buf.take digits.length = digits.map (BitVec.ofNat 8))
    (hi : i < digits.length) :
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

private theorem take_append_cons_drop_set {α : Type} (xs : List α) (idx : Nat) (v : α)
    (hidx : idx < xs.length) :
    xs.take idx ++ [v] ++ xs.drop (idx + 1) = xs.set idx v := by
  induction xs generalizing idx with
  | nil => simp at hidx
  | cons x rest ih =>
    cases idx with
    | zero => simp
    | succ k =>
      simp only [List.length_cons] at hidx
      simp only [List.take_succ_cons, List.drop_succ_cons, List.set_cons_succ, List.cons_append]
      exact congrArg (x :: ·) (ih k (by omega))

private theorem buf_set_take_succ {α : Type} (buf : List α) (k : Nat) (v : α) (xs : List α)
    (hk : k < buf.length) (htake : buf.take k = xs) :
    (buf.set k v).take (k + 1) = xs ++ [v] := by
  rw [← take_append_cons_drop_set buf k v hk,
      List.take_left' (by simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt hk)]), htake]

private theorem buf_set_getD_ne {α : Type} (buf : List α) (k j : Nat) (v d : α) (hne : k ≠ j) :
    (buf.set k v).getD j d = buf.getD j d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]

private theorem trimTrailingZeros_snoc_nz (xs : List Nat) {d : Nat} (hd : d ≠ 0) :
    trimTrailingZeros (xs ++ [d]) = xs ++ [d] := by
  induction xs with
  | nil => simp [trimTrailingZeros, beq_false_of_ne hd]
  | cons x rest ih => simp only [List.cons_append, trimTrailingZeros, ih]; simp

private theorem take_succ_eq_take_append_getD (xs : List Nat) {k : Nat} (hk : k < xs.length) :
    xs.take (k + 1) = xs.take k ++ [xs.getD k 0] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hk, Option.getD_some, Option.toList_some]

private theorem rsDrain_zero_acc (f s : Nat) (revOut : List Nat) (trunc : Bool) :
    rsDrain f s 0 revOut trunc = (revOut, trunc) := by
  cases f with
  | zero => rfl
  | succ f' => simp [rsDrain]

private theorem two_pow_dvd_and_mask {a v s : Nat} (hvs : v ≤ s) (hdvd : 2 ^ v ∣ a) :
    2 ^ v ∣ (a &&& ((1 <<< s) - 1)) := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod]
  have h1 : 2 ^ v ∣ 2 ^ s := Nat.pow_dvd_pow 2 hvs
  have hdm := Nat.div_add_mod a (2 ^ s)
  have h2 : 2 ^ v ∣ 2 ^ s * (a / 2 ^ s) := Nat.dvd_trans h1 (Nat.dvd_mul_right _ _)
  exact (Nat.dvd_add_right h2).mp (by rwa [hdm])

private theorem two_pow_succ_dvd_mul10_ext {a v : Nat} (hdvd : 2 ^ v ∣ a) :
    2 ^ (v + 1) ∣ a * 10 := by
  rcases hdvd with ⟨q, rfl⟩
  refine ⟨q * 5, ?_⟩
  rw [Nat.pow_succ, show (10 : Nat) = 2 * 5 from rfl]; ac_rfl

private theorem bv64_add_sub1_7 (ptr : BitVec 64) (w : Nat) (hw : 1 ≤ w) (hw_le : w ≤ 768) :
    ptr + BitVec.ofNat 64 w + 7#64 = ptr + 8#64 + BitVec.ofNat 64 (w - 1) := by
  rw [BitVec.add_assoc, BitVec.add_assoc]
  refine congrArg (ptr + ·) ?_
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : w < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : w - 1 < 2 ^ 64)]
  omega

private theorem bv64_sub1_of_le (w : Nat) (hw : 1 ≤ w) (hw_le : w ≤ 768) :
    BitVec.ofNat 64 w - 1#64 = BitVec.ofNat 64 (w - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le]
  · simp only [BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : w < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : w - 1 < 2 ^ 64)]
  · simp only [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : w < 2 ^ 64)]
    exact hw

private theorem bv64_neg_sub1 (a : BitVec 64) : 0#64 - a - 1#64 = 0#64 - (a + BitVec.ofNat 64 1) := by bv_omega
private theorem bv64_eq_of_neg_eq {a b : BitVec 64} (h : 0#64 - a = 0#64 - b) : a = b := by bv_omega
private theorem bv64_sub_add1 (a c : BitVec 64) : a - c + 1#64 = (a + BitVec.ofNat 64 1) - c := by bv_omega
private theorem bv64_eq_of_sub_zero {a b : BitVec 64} (h : a - b = 0#64) : a = b := by bv_omega

/-! ## Phase 5: Trailing-Zero Trim Loop (Blocks 23..27) -/

private theorem rs_trim_wp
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
    ∀ (w wHi : Nat) (oldLen : BitVec 64),
      w ≤ out.length →
      wHi ≤ 768 →
      trimTrailingZeros (out.take w) = trimTrailingZeros out →
      (ptsToU64 ptr .full oldLen ∗
       ptsTo (ptr + 8#64) .full buf ∗
       ptsToU32 (ptr + 776#64) .full dp' ∗
       ptsToU8 (ptr + 780#64) .full (if trunc then 1#8 else 0#8) ∗
       ptsTo (ptr + 781#64) .full padTail) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg decSeqRightShift_l2 ab post tailPost onExit 24
        [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 w), .int .w64 (BitVec.ofNat 64 wHi)] := by
  intro w
  induction w with
  | zero =>
    intro wHi oldLen _ _ htrim
    refine wpBlockTerm_enter envCtx cfg decSeqRightShift_l2 ab post tailPost onExit 24 _ _ _ _ rfl _ ?_
    refine wpOps_store_u64_erased _ _ _ _ _ _ _ _ _ _ ptr oldLen 0#64 rfl rfl ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
    refine wpBlockTerm_enter envCtx cfg decSeqRightShift_l2 ab post tailPost onExit 27 _ _ _ _ rfl _ ?_
    apply wpOps_nil_erased; apply wpTerm_ret_erased; v4_eval
    have hnil : trimTrailingZeros out = [] := by simpa [trimTrailingZeros] using htrim.symm
    refine Entails.trans ?_ hPost
    rw [decimalSeqAt_def]
    refine Entails.trans ?_ (sepExists_intro _ buf)
    refine Entails.trans ?_ (sepExists_intro _ padTail)
    refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
      (sepConj_mono (AtomSep.pure_intro ⟨by simp [hnil], hbuf_len, by simp [hnil], hpad_len, hva⟩) ?_)
    simp only [hnil, List.length_nil]
    exact Entails.refl _
  | succ k ih =>
    intro wHi oldLen hk_le hwHi_le htrim
    refine wpBlockTerm_enter envCtx cfg decSeqRightShift_l2 ab post tailPost onExit 24 _ _ _ _ rfl _ ?_
    refine wpOps_store_u64_erased _ _ _ _ _ _ _ _ _ _ ptr oldLen (BitVec.ofNat 64 (k + 1)) rfl rfl ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
    have hne0 : (BitVec.ofNat 64 (k + 1) == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro h
      have ht := congrArg BitVec.toNat h
      simp [Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64)] at ht
    rw [hne0]; simp only [Bool.false_eq_true, ↓reduceIte]
    refine wpBlockTerm_enter envCtx cfg decSeqRightShift_l2 ab post tailPost onExit 25 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
    have hnotgt : BitVec.ult 0x300#64 (BitVec.ofNat 64 wHi) = false := by
      simp [BitVec.ult, Nat.mod_eq_of_lt (by omega : wHi < 2 ^ 64)]; omega
    rw [hnotgt]; simp only [Bool.false_eq_true, ↓reduceIte]
    refine wpBlockTerm_enter envCtx cfg decSeqRightShift_l2 ab post tailPost onExit 26 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_; v4_eval
    refine Entails.trans (by sep_perm)
      (wpOps_load_byte_at_erased _ _ _ _ _ _ _ _ _ (ptr + 8#64) .full buf k
        (by v4_eval; simpa using bv64_add_sub1_7 ptr (k + 1) (by omega) (by omega)) (by omega) ?_)
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToU64 ptr .full (BitVec.ofNat 64 (k + 1)) ∗
       ptsTo (ptr + 8#64) .full buf ∗
       ptsToU32 (ptr + 776#64) .full dp' ∗
       ptsToU8 (ptr + 780#64) .full (if trunc then 1#8 else 0#8) ∗
       ptsTo (ptr + 781#64) .full padTail)) ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
    have hdig : buf.getD k 0#8 = BitVec.ofNat 8 (out.getD k 0) := buf_getD_digit hbuf_take (by omega)
    have hd_lt10 : out.getD k 0 < 10 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      exact hout_lt10 _ (List.getElem_mem ..)
    rw [hdig]
    have hzero_eq : ((BitVec.ofNat 8 (out.getD k 0)).zeroExtend 32 == 0#32) = decide (out.getD k 0 = 0) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
      constructor
      · intro h; have ht := congrArg BitVec.toNat h
        simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at ht
        omega
      · intro h; rw [h]; decide
    rw [hzero_eq]
    by_cases hdz : out.getD k 0 = 0
    · simp only [hdz, decide_true, ↓reduceIte]
      rw [bv64_sub1_of_le (k + 1) (by omega) (by omega), Nat.add_sub_cancel]
      have htrim' : trimTrailingZeros (out.take k) = trimTrailingZeros out := by
        rw [← htrim, take_succ_eq_take_append_getD out (by omega), hdz]
        have hdrop0 : ∀ xs : List Nat, trimTrailingZeros (xs ++ [0]) = trimTrailingZeros xs := by
          intro xs; induction xs with
          | nil => rfl
          | cons x r ihr => simp [trimTrailingZeros, ihr]
        exact (hdrop0 _).symm
      exact ih wHi (BitVec.ofNat 64 (k + 1)) (by omega) hwHi_le htrim'
    · simp only [hdz, decide_false, Bool.false_eq_true, ↓reduceIte]
      refine wpBlockTerm_enter envCtx cfg decSeqRightShift_l2 ab post tailPost onExit 27 _ _ _ _ rfl _ ?_
      apply wpOps_nil_erased; apply wpTerm_ret_erased; v4_eval
      have htrim_eq : trimTrailingZeros out = out.take (k + 1) := by
        rw [← htrim, take_succ_eq_take_append_getD out (by omega), trimTrailingZeros_snoc_nz _ hdz]
      have hlen_eq : (trimTrailingZeros out).length = k + 1 := by
        rw [htrim_eq, List.length_take]; omega
      have htake_eq : buf.take (trimTrailingZeros out).length = (trimTrailingZeros out).map (BitVec.ofNat 8) := by
        rw [hlen_eq, htrim_eq]
        have h1 : buf.take (k + 1) = (buf.take out.length).take (k + 1) := by
          rw [List.take_take, Nat.min_eq_left hk_le]
        rw [h1, hbuf_take, List.map_take]
      refine Entails.trans ?_ hPost
      rw [decimalSeqAt_def]
      refine Entails.trans ?_ (sepExists_intro _ buf)
      refine Entails.trans ?_ (sepExists_intro _ padTail)
      refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
        (sepConj_mono (AtomSep.pure_intro ⟨by rw [hlen_eq]; omega, hbuf_len, htake_eq, hpad_len, hva⟩) ?_)
      rw [hlen_eq]; exact Entails.refl _

private theorem rs_enter_trim_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (ptr : BitVec 64) (dp' : BitVec 32) (trunc : Bool) (padTail : List (BitVec 8))
    (hpad_len : padTail.length = 3) (hva : ptr.toNat + 784 ≤ 2 ^ 64)
    (out : List Nat) (buf : List (BitVec 8)) (oldLen : BitVec 64)
    (hbuf_len : buf.length = 768) (hout_le : out.length ≤ 768)
    (hout_lt10 : ∀ d ∈ out, d < 10)
    (hbuf_take : buf.take out.length = out.map (BitVec.ofNat 8))
    (hPost :
      DecimalSeqAt ptr .full { digits := trimTrailingZeros out, dp := dp', truncated := trunc } ⊢
        post []) :
    (ptsToU64 ptr .full oldLen ∗
     ptsTo (ptr + 8#64) .full buf ∗
     ptsToU32 (ptr + 776#64) .full dp' ∗
     ptsToU8 (ptr + 780#64) .full (if trunc then 1#8 else 0#8) ∗
     ptsTo (ptr + 781#64) .full padTail) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg decSeqRightShift_l2 ab post tailPost onExit 23
      [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 out.length)] := by
  refine wpBlockTerm_enter envCtx cfg decSeqRightShift_l2 ab post tailPost onExit 23 _ _ _ _ rfl _ ?_
  refine wpOps_skipPure_direct rfl ?_
  apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
  rw [BitVec.zero_or]
  exact rs_trim_wp envCtx cfg ab post tailPost onExit ptr dp' trunc padTail hpad_len hva
    out buf hbuf_len hout_le hout_lt10 hbuf_take hPost out.length out.length oldLen
    (Nat.le_refl _) hout_le (by simp)

/-! ## Phase 4: Drain Loop (Blocks 17..22) -/

private theorem rs_drain_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (ptr : BitVec 64) (s : Nat) (dp' : BitVec 32) (padTail : List (BitVec 8)) (oldLen : BitVec 64)
    (hs1 : 1 ≤ s) (hs60 : s ≤ 60)
    (hpad_len : padTail.length = 3) (hva : ptr.toNat + 784 ≤ 2 ^ 64) :
    ∀ (fuel acc : Nat) (revOut : List Nat) (trunc : Bool) (buf : List (BitVec 8)),
      1 ≤ fuel →
      fuel ≤ s + 1 →
      0 < acc →
      acc < 10 * 2 ^ s →
      2 ^ (s + 1 - fuel) ∣ acc →
      buf.length = 768 →
      revOut.length ≤ 768 →
      (∀ d ∈ revOut, d < 10) →
      buf.take revOut.length = revOut.reverse.map (BitVec.ofNat 8) →
      (DecimalSeqAt ptr .full
          { digits := trimTrailingZeros (rsDrain fuel s acc revOut trunc).1.reverse
            dp := dp'
            truncated := (rsDrain fuel s acc revOut trunc).2 } ⊢ post []) →
      (ptsToU64 ptr .full oldLen ∗
       ptsTo (ptr + 8#64) .full buf ∗
       ptsToU32 (ptr + 776#64) .full dp' ∗
       ptsToU8 (ptr + 780#64) .full (if trunc then 1#8 else 0#8) ∗
       ptsTo (ptr + 781#64) .full padTail) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg decSeqRightShift_l2 ab post tailPost onExit 20
        [.int .w64 ptr, .int .w64 (ptr + 8#64), .int .w64 (BitVec.ofNat 64 s),
         .int .w64 (BitVec.ofNat 64 acc), .int .w64 (BitVec.ofNat 64 revOut.length),
         .int .w64 (BitVec.ofNat 64 ((1 <<< s) - 1)), .int .w64 1#64] := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ hge; omega
  | succ f' ih =>
    intro acc revOut trunc buf _ hfle hacc_pos hacc_lt hdvd hbuf_len hrev_le hrev_lt10 hbuf_take hPost
    have hacc_lt64 : acc < 2 ^ 64 := Nat.lt_trans hacc_lt (ten_mul_two_pow_lt64 hs60)
    have hq_lt10 : acc >>> s < 10 := by
      rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_lt_of_lt_mul (by omega)
    have hrem_lt : (acc &&& ((1 <<< s) - 1)) < 2 ^ s := by
      rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (Nat.two_pow_pos s)
    have hacc'_lt : (acc &&& ((1 <<< s) - 1)) * 10 < 10 * 2 ^ s := by omega
    have hacc'_lt64 : (acc &&& ((1 <<< s) - 1)) * 10 < 2 ^ 64 :=
      Nat.lt_trans hacc'_lt (ten_mul_two_pow_lt64 hs60)
    -- Step from Block 19 back to Block 20 or exit to Block 23
    have h19 : ∀ (revOut' : List Nat) (trunc' : Bool) (buf' : List (BitVec 8)),
        buf'.length = 768 →
        revOut'.length ≤ 768 →
        (∀ d ∈ revOut', d < 10) →
        buf'.take revOut'.length = revOut'.reverse.map (BitVec.ofNat 8) →
        (rsDrain f' s ((acc &&& ((1 <<< s) - 1)) * 10) revOut' trunc' =
          rsDrain (f' + 1) s acc revOut trunc) →
        (ptsToU64 ptr .full oldLen ∗
         ptsTo (ptr + 8#64) .full buf' ∗
         ptsToU32 (ptr + 776#64) .full dp' ∗
         ptsToU8 (ptr + 780#64) .full (if trunc' then 1#8 else 0#8) ∗
         ptsTo (ptr + 781#64) .full padTail) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg decSeqRightShift_l2 ab post tailPost onExit 19
          [.int .w64 ptr, .int .w64 (ptr + 8#64), .int .w64 (BitVec.ofNat 64 s),
           .int .w64 (BitVec.ofNat 64 acc), .int .w64 (BitVec.ofNat 64 revOut'.length),
           .int .w64 (BitVec.ofNat 64 ((1 <<< s) - 1)), .int .w64 1#64] := by
      intro revOut' trunc' buf' hb' hr' hlt' htk' hstep
      refine wpBlockTerm_enter envCtx cfg decSeqRightShift_l2 ab post tailPost onExit 19 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
      rw [bv64_and_mask_eq hacc_lt64 hs60, bv64_mul10_shift_add hacc'_lt64]
      have hcmp0 : (BitVec.ofNat 64 ((acc &&& ((1 <<< s) - 1)) * 10) == 0#64) =
          decide ((acc &&& ((1 <<< s) - 1)) * 10 = 0) := by
        rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
        constructor
        · intro h; have ht := congrArg BitVec.toNat h
          simpa [Nat.mod_eq_of_lt hacc'_lt64] using ht
        · intro h; rw [h]
      rw [hcmp0]
      by_cases hacc'0 : (acc &&& ((1 <<< s) - 1)) * 10 = 0
      · simp only [hacc'0, decide_true, ↓reduceIte]
        have hres : rsDrain (f' + 1) s acc revOut trunc = (revOut', trunc') := by
          rw [← hstep, hacc'0, rsDrain_zero_acc]
        have hPost' : DecimalSeqAt ptr .full
            { digits := trimTrailingZeros revOut'.reverse, dp := dp', truncated := trunc' } ⊢ post [] := by
          simpa [hres] using hPost
        have hlen_rev : revOut'.reverse.length = revOut'.length := List.length_reverse
        simpa [hlen_rev] using
          rs_enter_trim_wp envCtx cfg ab post tailPost onExit ptr dp' trunc' padTail hpad_len hva
            revOut'.reverse buf' oldLen hb' (by simpa using hr')
            (fun d hd => hlt' d (List.mem_reverse.mp hd)) (by simpa using htk') hPost'
      · simp only [hacc'0, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hf'_pos : 1 ≤ f' := by
          cases f' with
          | zero =>
            have hdvd_s : 2 ^ s ∣ (acc &&& ((1 <<< s) - 1)) :=
              two_pow_dvd_and_mask (Nat.le_refl s) (by simpa using hdvd)
            rcases hdvd_s with ⟨q, hq⟩
            have hq0 : q = 0 := by
              rcases q with _ | q'
              · rfl
              · have : 2 ^ s ≤ 2 ^ s * (q' + 1) := Nat.le_mul_of_pos_right _ (by omega)
                omega
            rw [hq, hq0, Nat.mul_zero, Nat.zero_mul] at hacc'0
            exact absurd rfl hacc'0
          | succ _ => omega
        have hdvd' : 2 ^ (s + 1 - f') ∣ (acc &&& ((1 <<< s) - 1)) * 10 := by
          have hv : s + 1 - (f' + 1) + 1 = s + 1 - f' := by omega
          rw [← hv]
          exact two_pow_succ_dvd_mul10_ext (two_pow_dvd_and_mask (by omega) hdvd)
        exact ih ((acc &&& ((1 <<< s) - 1)) * 10) revOut' trunc' buf'
          hf'_pos (by omega) (by omega) hacc'_lt hdvd' hb' hr' hlt' htk' (by simpa [hstep] using hPost)
    -- Block 20
    refine wpBlockTerm_enter envCtx cfg decSeqRightShift_l2 ab post tailPost onExit 20 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
    rw [bv64_lsr_of_lt hacc_lt64 (by omega)]
    have hult : BitVec.ult (BitVec.ofNat 64 revOut.length) 0x300#64 = decide (revOut.length < 768) := by
      simp [BitVec.ult, Nat.mod_eq_of_lt (by omega : revOut.length < 2 ^ 64)]
    rw [hult]
    have hacc_ne0 : (acc == 0) = false := beq_false_of_ne (by omega)
    by_cases hlt768 : revOut.length < 768
    · simp only [hlt768, decide_true, ↓reduceIte]
      -- Block 18: store q at buf[revOut.length]
      refine wpBlockTerm_enter envCtx cfg decSeqRightShift_l2 ab post tailPost onExit 18 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_; v4_eval
      refine Entails.trans (by sep_perm)
        (wpOps_store_byte_at_erased _ _ _ _ _ _ _ _ _ _ (ptr + 8#64) buf revOut.length
          (BitVec.truncate 8 (BitVec.ofNat 64 (acc >>> s))) rfl rfl (by omega) ?_)
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsToU64 ptr .full oldLen ∗
         ptsTo (ptr + 8#64) .full (buf.set revOut.length (BitVec.truncate 8 (BitVec.ofNat 64 (acc >>> s)))) ∗
         ptsToU32 (ptr + 776#64) .full dp' ∗
         ptsToU8 (ptr + 780#64) .full (if trunc then 1#8 else 0#8) ∗
         ptsTo (ptr + 781#64) .full padTail)) ?_
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
      have htrunc8 : BitVec.truncate 8 (BitVec.ofNat 64 (acc >>> s)) = BitVec.ofNat 8 (acc >>> s) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate_eq_setWidth]
      rw [htrunc8, ← BitVec.ofNat_add]
      have htk' : (buf.set revOut.length (BitVec.ofNat 8 (acc >>> s))).take ((acc >>> s) :: revOut).length =
          ((acc >>> s) :: revOut).reverse.map (BitVec.ofNat 8) := by
        simp only [List.length_cons, List.reverse_cons, List.map_append, List.map_singleton]
        exact buf_set_take_succ buf revOut.length _ _ (by omega) hbuf_take
      have hstep : rsDrain f' s ((acc &&& ((1 <<< s) - 1)) * 10) ((acc >>> s) :: revOut) trunc =
          rsDrain (f' + 1) s acc revOut trunc := by
        simp [rsDrain, hacc_ne0, hlt768]
      exact h19 ((acc >>> s) :: revOut) trunc _
        (by simp [hbuf_len]) (by simp; omega)
        (by intro d hd; simp at hd; rcases hd with rfl | hd; exact hq_lt10; exact hrev_lt10 d hd)
        htk' hstep
    · simp only [hlt768, decide_false, Bool.false_eq_true, ↓reduceIte]
      -- Block 21: check (q &&& 0xff) == 0
      refine wpBlockTerm_enter envCtx cfg decSeqRightShift_l2 ab post tailPost onExit 21 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
      have hq0_eq : ((BitVec.truncate 32 (BitVec.ofNat 64 (acc >>> s)) &&& 0xff#32) == 0#32) =
          decide (acc >>> s = 0) := by
        have hfin : ∀ k : Fin 10,
            ((BitVec.truncate 32 (BitVec.ofNat 64 k.val) &&& 0xff#32) == 0#32) = decide (k.val = 0) := by
          decide
        exact hfin ⟨_, hq_lt10⟩
      rw [hq0_eq]
      by_cases hqz : acc >>> s = 0
      · simp only [hqz, decide_true, ↓reduceIte]
        have hstep : rsDrain f' s ((acc &&& ((1 <<< s) - 1)) * 10) revOut trunc =
            rsDrain (f' + 1) s acc revOut trunc := by
          simp [rsDrain, hacc_ne0, hlt768, hqz]
        exact h19 revOut trunc buf hbuf_len hrev_le hrev_lt10 hbuf_take hstep
      · simp only [hqz, decide_false, Bool.false_eq_true, ↓reduceIte]
        -- Block 22: store 1#8 to truncated
        refine wpBlockTerm_enter envCtx cfg decSeqRightShift_l2 ab post tailPost onExit 22 _ _ _ _ rfl _ ?_
        refine wpOps_skipPure_direct rfl ?_; v4_eval
        refine Entails.trans (by sep_perm)
          (wpOps_store_u8_erased _ _ _ _ _ _ _ _ _ _ (ptr + 780#64) (if trunc then 1#8 else 0#8) 1#8
            rfl (by v4_eval; rfl) ?_)
        refine Entails.trans (by sep_perm : _ ⊢
          (ptsToU64 ptr .full oldLen ∗
           ptsTo (ptr + 8#64) .full buf ∗
           ptsToU32 (ptr + 776#64) .full dp' ∗
           ptsToU8 (ptr + 780#64) .full (if true then 1#8 else 0#8) ∗
           ptsTo (ptr + 781#64) .full padTail)) ?_
        apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
        have hqmod : ((acc >>> s) % 256 != 0) = true := by
          rw [Nat.mod_eq_of_lt (by omega : acc >>> s < 256), bne_iff_ne]; exact hqz
        have hstep : rsDrain f' s ((acc &&& ((1 <<< s) - 1)) * 10) revOut true =
            rsDrain (f' + 1) s acc revOut trunc := by
          simp [rsDrain, hacc_ne0, hlt768, hqmod]
        exact h19 revOut true buf hbuf_len hrev_le hrev_lt10 hbuf_take hstep

/-! ## Phase 3: Emit Loop (Blocks 12..14) -/

private theorem rs_emit_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (ptr : BitVec 64) (ds : PureDecSeq) (s : Nat) (dp' : BitVec 32) (padTail : List (BitVec 8))
    (hwf : ds.WF) (hs1 : 1 ≤ s) (hs60 : s ≤ 60)
    (hpad_len : padTail.length = 3) (hva : ptr.toNat + 784 ≤ 2 ^ 64)
    (idx0 : Nat) (hidx0_pos : 1 ≤ idx0) (_hidx0_lt : idx0 < ds.digits.length) :
    ∀ (rest : List Nat) (acc : Nat) (revOut : List Nat) (buf : List (BitVec 8)),
      ds.digits.drop (idx0 + revOut.length) = rest →
      idx0 + revOut.length + rest.length = ds.digits.length →
      0 < rest.length →
      acc < 10 * 2 ^ s →
      buf.length = 768 →
      (∀ d ∈ revOut, d < 10) →
      buf.take revOut.length = revOut.reverse.map (BitVec.ofNat 8) →
      (∀ k, idx0 + revOut.length ≤ k → k < ds.digits.length →
        buf.getD k 0#8 = BitVec.ofNat 8 (ds.digits.getD k 0)) →
      (let p := rsEmitRest rest s acc revOut
       let d := rsDrain (s + 1) s p.1 p.2 ds.truncated
       DecimalSeqAt ptr .full
         { digits := trimTrailingZeros d.1.reverse, dp := dp', truncated := d.2 } ⊢ post []) →
      (ptsToU64 ptr .full (BitVec.ofNat 64 ds.digits.length) ∗
       ptsTo (ptr + 8#64) .full buf ∗
       ptsToU32 (ptr + 776#64) .full dp' ∗
       ptsToU8 (ptr + 780#64) .full (if ds.truncated then 1#8 else 0#8) ∗
       ptsTo (ptr + 781#64) .full padTail) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg decSeqRightShift_l2 ab post tailPost onExit 12
        [.int .w64 ptr,
         .int .w64 (ptr + 8#64),
         .int .w64 (BitVec.ofNat 64 s),
         .int .w64 (BitVec.ofNat 64 acc),
         .int .w64 (BitVec.ofNat 64 ds.digits.length - BitVec.ofNat 64 idx0),
         .int .w64 (BitVec.ofNat 64 ((1 <<< s) - 1)),
         .int .w64 (0#64 - BitVec.ofNat 64 ds.digits.length),
         .int .w64 (BitVec.ofNat 64 (idx0 + revOut.length) - 0x300#64),
         .int .w64 (0#64 - BitVec.ofNat 64 (idx0 + revOut.length)),
         .int .w64 (BitVec.ofNat 64 idx0 + 8#64),
         .int .w64 10#64,
         .int .w64 (ptr + BitVec.ofNat 64 revOut.length)] := by
  intro rest
  induction rest with
  | nil => intro _ _ _ _ _ hpos; simp at hpos
  | cons d rest' ih =>
    intro acc revOut buf hdrop hsum _ hacc_lt hbuf_len hrev_lt10 hbuf_take hbuf_read hPost
    have hlen_le : ds.digits.length ≤ 768 := hwf.len_le
    have hacc_lt64 : acc < 2 ^ 64 := Nat.lt_trans hacc_lt (ten_mul_two_pow_lt64 hs60)
    have hcur_lt : idx0 + revOut.length < ds.digits.length := by simp at hsum; omega
    have hcur_lt768 : idx0 + revOut.length < 768 := by omega
    have hw_lt : revOut.length < 768 := by omega
    -- Block 12: check (idx - 768) == 0 (always false)
    refine wpBlockTerm_enter envCtx cfg decSeqRightShift_l2 ab post tailPost onExit 12 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
    have hne768 : (BitVec.ofNat 64 (idx0 + revOut.length) - 0x300#64 == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro h
      have h1 : BitVec.ofNat 64 (idx0 + revOut.length) = 0x300#64 := bv64_eq_of_sub_zero h
      have ht := congrArg BitVec.toNat h1
      simp [Nat.mod_eq_of_lt (by omega : idx0 + revOut.length < 2 ^ 64)] at ht
      omega
    rw [hne768]; simp only [Bool.false_eq_true, ↓reduceIte]
    -- Block 13
    refine wpBlockTerm_enter envCtx cfg decSeqRightShift_l2 ab post tailPost onExit 13 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_; v4_eval
    have hread_addr : ptr + BitVec.ofNat 64 revOut.length + (BitVec.ofNat 64 idx0 + 8#64) =
        ptr + 8#64 + BitVec.ofNat 64 (idx0 + revOut.length) := by
      rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 idx0) 8#64,
          ← BitVec.add_assoc (BitVec.ofNat 64 revOut.length) 8#64,
          BitVec.add_comm (BitVec.ofNat 64 revOut.length) 8#64, BitVec.add_assoc,
          BitVec.add_comm (BitVec.ofNat 64 revOut.length) (BitVec.ofNat 64 idx0),
          ← BitVec.ofNat_add, ← BitVec.add_assoc]
    refine Entails.trans (by sep_perm)
      (wpOps_load_byte_at_erased _ _ _ _ _ _ _ _ _ (ptr + 8#64) .full buf (idx0 + revOut.length)
        (by v4_eval; exact hread_addr) (by omega) ?_)
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToU64 ptr .full (BitVec.ofNat 64 ds.digits.length) ∗
       ptsTo (ptr + 8#64) .full buf ∗
       ptsToU32 (ptr + 776#64) .full dp' ∗
       ptsToU8 (ptr + 780#64) .full (if ds.truncated then 1#8 else 0#8) ∗
       ptsTo (ptr + 781#64) .full padTail)) ?_
    refine wpOps_skipPure_direct rfl ?_; v4_eval
    have hwrite_addr : ptr + BitVec.ofNat 64 revOut.length + 8#64 =
        ptr + 8#64 + BitVec.ofNat 64 revOut.length := by
      rw [BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 revOut.length) 8#64, ← BitVec.add_assoc]
    have hq_lt10 : acc >>> s < 10 := by
      rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_lt_of_lt_mul (by omega)
    have hq_trunc : BitVec.truncate 8 (BitVec.ofNat 64 acc >>> ((BitVec.ofNat 64 s).toNat % 64)) =
        BitVec.ofNat 8 (acc >>> s) := by
      rw [bv64_lsr_of_lt hacc_lt64 (by omega)]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate_eq_setWidth]
    refine Entails.trans (by sep_perm)
      (wpOps_store_byte_at_erased _ _ _ _ _ _ _ _ _ _ (ptr + 8#64) buf revOut.length
        (BitVec.ofNat 8 (acc >>> s)) (by v4_eval; exact hwrite_addr) (by v4_eval; exact congrArg (Val.int .w8) hq_trunc) (by omega) ?_)
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToU64 ptr .full (BitVec.ofNat 64 ds.digits.length) ∗
       ptsTo (ptr + 8#64) .full (buf.set revOut.length (BitVec.ofNat 8 (acc >>> s))) ∗
       ptsToU32 (ptr + 776#64) .full dp' ∗
       ptsToU8 (ptr + 780#64) .full (if ds.truncated then 1#8 else 0#8) ∗
       ptsTo (ptr + 781#64) .full padTail)) ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
    have hd_eq : ds.digits.getD (idx0 + revOut.length) 0 = d := by
      have h1 : (ds.digits.drop (idx0 + revOut.length)).head? = some d := by rw [hdrop]; rfl
      rw [List.head?_drop] at h1
      rw [List.getD_eq_getElem?_getD, h1]; rfl
    have hd_lt10 : d < 10 := by
      rw [← hd_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcur_lt, Option.getD_some]
      exact hwf.lt10 _ (List.getElem_mem ..)
    have hbuf_d : buf.getD (idx0 + revOut.length) 0#8 = BitVec.ofNat 8 d := by
      rw [hbuf_read _ (Nat.le_refl _) hcur_lt, hd_eq]
    have hrem_lt : (acc &&& ((1 <<< s) - 1)) < 2 ^ s := by
      rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (Nat.two_pow_pos s)
    have hacc'_lt : (acc &&& ((1 <<< s) - 1)) * 10 + d < 10 * 2 ^ s := by omega
    have hacc'_eq : (buf.getD (idx0 + revOut.length) 0#8).zeroExtend 64 +
        (BitVec.ofNat 64 acc &&& BitVec.ofNat 64 ((1 <<< s) - 1)) * 10#64 =
        BitVec.ofNat 64 ((acc &&& ((1 <<< s) - 1)) * 10 + d) := by
      rw [hbuf_d, bv64_and_mask_eq hacc_lt64 hs60]
      have hz : (BitVec.ofNat 8 d).zeroExtend 64 = BitVec.ofNat 64 d := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        omega
      rw [hz, show (10#64 : BitVec 64) = BitVec.ofNat 64 10 from rfl,
          ← BitVec.ofNat_mul, ← BitVec.ofNat_add, Nat.add_comm]
    rw [hacc'_eq]
    have hneg_sub1 : 0#64 - BitVec.ofNat 64 (idx0 + revOut.length) - 1#64 =
        0#64 - BitVec.ofNat 64 (idx0 + (revOut.length + 1)) := by
      rw [← Nat.add_assoc, BitVec.ofNat_add (idx0 + revOut.length) 1]
      exact bv64_neg_sub1 _
    rw [hneg_sub1]
    have hne_end : (0#64 - BitVec.ofNat 64 ds.digits.length !=
        0#64 - BitVec.ofNat 64 (idx0 + (revOut.length + 1))) = decide (rest' ≠ []) := by
      rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_eq]
      have hlen_eq : idx0 + (revOut.length + 1) + rest'.length = ds.digits.length := by
        simp only [List.length_cons] at hsum; omega
      constructor
      · intro h hr; apply h; rw [hr] at hlen_eq; simp at hlen_eq; rw [hlen_eq]
      · intro h heq; apply h
        have h1 : BitVec.ofNat 64 ds.digits.length = BitVec.ofNat 64 (idx0 + (revOut.length + 1)) :=
          bv64_eq_of_neg_eq heq
        have ht := congrArg BitVec.toNat h1
        simp only [BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : ds.digits.length < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : idx0 + (revOut.length + 1) < 2 ^ 64)] at ht
        exact List.eq_nil_of_length_eq_zero (by omega)
    rw [hne_end]
    have htk' : (buf.set revOut.length (BitVec.ofNat 8 (acc >>> s))).take ((acc >>> s) :: revOut).length =
        ((acc >>> s) :: revOut).reverse.map (BitVec.ofNat 8) := by
      simp only [List.length_cons, List.reverse_cons, List.map_append, List.map_singleton]
      exact buf_set_take_succ buf revOut.length _ _ (by omega) hbuf_take
    have hrev_lt10' : ∀ x ∈ ((acc >>> s) :: revOut), x < 10 := by
      intro x hx; simp at hx; rcases hx with rfl | hx; exact hq_lt10; exact hrev_lt10 x hx
    cases rest' with
    | nil =>
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      -- Block 14: check acc' != 0
      refine wpBlockTerm_enter envCtx cfg decSeqRightShift_l2 ab post tailPost onExit 14 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
      have hacc'_lt64 : (acc &&& ((1 <<< s) - 1)) * 10 + d < 2 ^ 64 :=
        Nat.lt_trans hacc'_lt (ten_mul_two_pow_lt64 hs60)
      have hne0 : (BitVec.ofNat 64 ((acc &&& ((1 <<< s) - 1)) * 10 + d) != 0#64) =
          decide ((acc &&& ((1 <<< s) - 1)) * 10 + d ≠ 0) := by
        rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_eq]
        constructor
        · intro h hz; apply h; rw [hz]
        · intro h hz; apply h
          have ht := congrArg BitVec.toNat hz
          simpa [Nat.mod_eq_of_lt hacc'_lt64] using ht
      rw [hne0]
      have hlen_done : BitVec.ofNat 64 ds.digits.length - BitVec.ofNat 64 idx0 =
          BitVec.ofNat 64 ((acc >>> s) :: revOut).length := by
        simp only [List.length_cons, List.length_nil] at hsum ⊢
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub_of_le]
        · simp only [BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : ds.digits.length < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : idx0 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : revOut.length + 1 < 2 ^ 64)]
          omega
        · rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : idx0 < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : ds.digits.length < 2 ^ 64)]
          omega
      rw [hlen_done]
      by_cases hnz : (acc &&& ((1 <<< s) - 1)) * 10 + d = 0
      · simp only [hnz, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
        -- Block 15 -> Block 23
        refine wpBlockTerm_enter envCtx cfg decSeqRightShift_l2 ab post tailPost onExit 15 _ _ _ _ rfl _ ?_
        apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
        have hPost' : DecimalSeqAt ptr .full
            { digits := trimTrailingZeros ((acc >>> s) :: revOut).reverse
              dp := dp', truncated := ds.truncated } ⊢ post [] := by
          simpa [rsEmitRest, hnz, rsDrain_zero_acc] using hPost
        have hlr : ((acc >>> s) :: revOut).reverse.length = ((acc >>> s) :: revOut).length :=
          List.length_reverse
        simpa [hlr] using
          rs_enter_trim_wp envCtx cfg ab post tailPost onExit ptr dp' ds.truncated padTail hpad_len hva
            ((acc >>> s) :: revOut).reverse _ (BitVec.ofNat 64 ds.digits.length)
            (by simp [hbuf_len]) (by simp; omega)
            (fun x hx => hrev_lt10' x (List.mem_reverse.mp hx)) (by simpa using htk') hPost'
      · simp only [hnz, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
        -- Block 17 -> Block 20 (`rs_drain_wp`)
        refine wpBlockTerm_enter envCtx cfg decSeqRightShift_l2 ab post tailPost onExit 17 _ _ _ _ rfl _ ?_
        refine wpOps_skipPure_direct rfl ?_
        apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
        exact rs_drain_wp envCtx cfg ab post tailPost onExit ptr s dp' padTail
          (BitVec.ofNat 64 ds.digits.length) hs1 hs60 hpad_len hva
          (s + 1) ((acc &&& ((1 <<< s) - 1)) * 10 + d) ((acc >>> s) :: revOut) ds.truncated
          (buf.set revOut.length (BitVec.ofNat 8 (acc >>> s)))
          (by omega) (Nat.le_refl _) (by omega) hacc'_lt
          (by simp) (by simp [hbuf_len]) (by simp; omega) hrev_lt10' htk'
          (by simpa [rsEmitRest] using hPost)
    | cons d2 rest2 =>
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, decide_true, ↓reduceIte]
      have hidx_step : BitVec.ofNat 64 (idx0 + revOut.length) - 0x300#64 + 1#64 =
          BitVec.ofNat 64 (idx0 + ((acc >>> s) :: revOut).length) - 0x300#64 := by
        simp only [List.length_cons]
        rw [← Nat.add_assoc, BitVec.ofNat_add (idx0 + revOut.length) 1]
        exact bv64_sub_add1 _ _
      have hw_step : ptr + BitVec.ofNat 64 revOut.length + 1#64 =
          ptr + BitVec.ofNat 64 ((acc >>> s) :: revOut).length := by
        simp only [List.length_cons]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [hidx_step, hw_step]
      have hdrop' : ds.digits.drop (idx0 + ((acc >>> s) :: revOut).length) = d2 :: rest2 := by
        simp only [List.length_cons]
        rw [show idx0 + (revOut.length + 1) = (idx0 + revOut.length) + 1 by omega,
            ← List.drop_drop, hdrop]; rfl
      have hread' : ∀ k, idx0 + ((acc >>> s) :: revOut).length ≤ k → k < ds.digits.length →
          (buf.set revOut.length (BitVec.ofNat 8 (acc >>> s))).getD k 0#8 =
            BitVec.ofNat 8 (ds.digits.getD k 0) := by
        intro k hk1 hk2
        rw [buf_set_getD_ne _ _ _ _ _ (by simp at hk1; omega)]
        exact hbuf_read k (by simp at hk1; omega) hk2
      exact ih ((acc &&& ((1 <<< s) - 1)) * 10 + d) ((acc >>> s) :: revOut)
        (buf.set revOut.length (BitVec.ofNat 8 (acc >>> s)))
        hdrop' (by simp only [List.length_cons] at hsum ⊢; omega) (by simp)
        hacc'_lt (by simp [hbuf_len]) hrev_lt10' htk' hread' (by simpa [rsEmitRest] using hPost)

/-! ## Post-Phase-1 Dispatch (Blocks 8..11, 16) -/

private theorem rs_post_phase1_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (ptr : BitVec 64) (ds : PureDecSeq) (s : Nat) (buf padTail : List (BitVec 8))
    (hwf : ds.WF) (hs1 : 1 ≤ s) (hs60 : s ≤ 60)
    (hbuf_len : buf.length = 768)
    (hbuf_take : buf.take ds.digits.length = ds.digits.map (BitVec.ofNat 8))
    (hpad_len : padTail.length = 3) (hva : ptr.toNat + 784 ≤ 2 ^ 64)
    (acc1 idx1 : Nat) (hidx1_pos : 1 ≤ idx1) (hidx1_le : idx1 ≤ ds.digits.length + 25)
    (hacc1_lt : acc1 < 10 * 2 ^ s)
    (hPost :
      let dp' := ds.dp - BitVec.ofNat 32 idx1 + 1#32
      let res : PureDecSeq :=
        if dp'.toInt < -2047 then { digits := [], dp := 0#32, truncated := false }
        else
          let p := if idx1 < ds.digits.length then rsEmitRest (ds.digits.drop idx1) s acc1 [] else (acc1, [])
          let d := rsDrain (s + 1) s p.1 p.2 ds.truncated
          { digits := trimTrailingZeros d.1.reverse, dp := dp', truncated := d.2 }
      DecimalSeqAt ptr .full res ⊢ post []) :
    (ptsToU64 ptr .full (BitVec.ofNat 64 ds.digits.length) ∗
     ptsTo (ptr + 8#64) .full buf ∗
     ptsToU32 (ptr + 776#64) .full ds.dp ∗
     ptsToU8 (ptr + 780#64) .full (if ds.truncated then 1#8 else 0#8) ∗
     ptsTo (ptr + 781#64) .full padTail) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg decSeqRightShift_l2 ab post tailPost onExit 8
      [.int .w64 ptr, .int .w64 (ptr + 8#64), .int .w64 (BitVec.ofNat 64 s),
       .int .w64 (BitVec.ofNat 64 acc1), .int .w64 (BitVec.ofNat 64 ds.digits.length),
       .int .w64 (BitVec.ofNat 64 idx1)] := by
  have hlen_le : ds.digits.length ≤ 768 := hwf.len_le
  -- Block 8: load dp, compute dp' = dp - trunc32(idx1) + 1, store dp', check dp'.toInt < -2047
  refine wpBlockTerm_enter envCtx cfg decSeqRightShift_l2 ab post tailPost onExit 8 _ _ _ _ rfl _ ?_
  refine wpOps_skipPure_direct rfl ?_; v4_eval
  refine Entails.trans (by sep_perm)
    (wpOps_load_u32_erased _ _ _ _ _ _ _ _ _ (ptr + 776#64) .full ds.dp rfl ?_)
  refine wpOps_skipPure_direct rfl ?_; v4_eval
  have htr32 : BitVec.truncate 32 (BitVec.ofNat 64 idx1) = BitVec.ofNat 32 idx1 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate_eq_setWidth]
  let dp' : BitVec 32 := ds.dp - BitVec.ofNat 32 idx1 + 1#32
  refine wpOps_store_u32_erased _ _ _ _ _ _ _ _ _ _ (ptr + 776#64) ds.dp dp' rfl (by v4_eval; rw [htr32]) ?_
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToU64 ptr .full (BitVec.ofNat 64 ds.digits.length) ∗
     ptsTo (ptr + 8#64) .full buf ∗
     ptsToU32 (ptr + 776#64) .full dp' ∗
     ptsToU8 (ptr + 780#64) .full (if ds.truncated then 1#8 else 0#8) ∗
     ptsTo (ptr + 781#64) .full padTail)) ?_
  refine wpOps_skipPure_direct rfl ?_
  apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
  rw [htr32]
  have hcond_eq :
      (BitVec.slt (dp' + 0x7ff#32) 0#32 !=
        evalOvfPred .addS .w32 dp' 0x7ff#32) = decide (dp'.toInt < -2047) :=
    bv32_add_2047_slt_xor_ovf dp'
  change _ ⊢ if (BitVec.slt (dp' + 0x7ff#32) 0#32 != evalOvfPred .addS .w32 dp' 0x7ff#32) = true
    then _ else _
  rw [hcond_eq]
  by_cases huf : dp'.toInt < -2047
  · simp only [huf, decide_true, ↓reduceIte]
    -- Block 9: zero out num_digits, dp, truncated; ret []
    refine wpBlockTerm_enter envCtx cfg decSeqRightShift_l2 ab post tailPost onExit 9 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_; v4_eval
    refine wpOps_store_u64_erased _ _ _ _ _ _ _ _ _ _ ptr (BitVec.ofNat 64 ds.digits.length) 0#64 rfl rfl ?_
    refine wpOps_skipPure_direct rfl ?_; v4_eval
    refine Entails.trans (by sep_perm)
      (wpOps_store_u32_erased _ _ _ _ _ _ _ _ _ _ (ptr + 776#64) dp' 0#32 rfl rfl ?_)
    refine wpOps_skipPure_direct rfl ?_; v4_eval
    refine Entails.trans (by sep_perm)
      (wpOps_store_u8_erased _ _ _ _ _ _ _ _ _ _ (ptr + 780#64) (if ds.truncated then 1#8 else 0#8) 0#8 rfl rfl ?_)
    apply wpOps_nil_erased; apply wpTerm_ret_erased; v4_eval
    have hPost' : DecimalSeqAt ptr .full { digits := [], dp := 0#32, truncated := false } ⊢ post [] := by
      dsimp only [dp'] at huf; dsimp only at hPost; simp only [huf, ↓reduceIte] at hPost; exact hPost
    refine Entails.trans ?_ hPost'
    rw [decimalSeqAt_def]
    refine Entails.trans ?_ (sepExists_intro _ buf)
    refine Entails.trans ?_ (sepExists_intro _ padTail)
    refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
      (sepConj_mono (AtomSep.pure_intro ⟨by simp, hbuf_len, by simp, hpad_len, hva⟩) ?_)
    sep_perm
  · simp only [huf, decide_false, Bool.false_eq_true, ↓reduceIte]
    -- Block 10: compute mask, branch on len ≤ idx1
    refine wpBlockTerm_enter envCtx cfg decSeqRightShift_l2 ab post tailPost onExit 10 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
    rw [bv64_mask_shift_eq hs1 hs60]
    have hule : BitVec.ule (BitVec.ofNat 64 ds.digits.length) (BitVec.ofNat 64 idx1) =
        decide (ds.digits.length ≤ idx1) := by
      simp [BitVec.ule, Nat.mod_eq_of_lt (by omega : ds.digits.length < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : idx1 < 2 ^ 64)]
    rw [hule]
    by_cases hge : ds.digits.length ≤ idx1
    · simp only [hge, decide_true, ↓reduceIte]
      -- Block 16: check acc1 == 0
      refine wpBlockTerm_enter envCtx cfg decSeqRightShift_l2 ab post tailPost onExit 16 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
      have hacc1_lt64 : acc1 < 2 ^ 64 := Nat.lt_trans hacc1_lt (ten_mul_two_pow_lt64 hs60)
      have heq0 : (BitVec.ofNat 64 acc1 == 0#64) = decide (acc1 = 0) := by
        rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
        constructor
        · intro h; have ht := congrArg BitVec.toNat h
          simpa [Nat.mod_eq_of_lt hacc1_lt64] using ht
        · intro h; rw [h]
      rw [heq0]
      have hnotlt : ¬(idx1 < ds.digits.length) := by omega
      by_cases hacc1z : acc1 = 0
      · simp only [hacc1z, decide_true, ↓reduceIte]
        have hPost' : DecimalSeqAt ptr .full
            { digits := trimTrailingZeros [], dp := dp', truncated := ds.truncated } ⊢ post [] := by
          dsimp only [dp'] at huf ⊢; dsimp only at hPost; simp only [huf, hnotlt, ↓reduceIte] at hPost
          simpa [hacc1z, rsDrain_zero_acc] using hPost
        exact rs_enter_trim_wp envCtx cfg ab post tailPost onExit ptr dp' ds.truncated padTail hpad_len hva
          [] buf (BitVec.ofNat 64 ds.digits.length) hbuf_len (by simp) (by simp) (by simp) hPost'
      · simp only [hacc1z, decide_false, Bool.false_eq_true, ↓reduceIte]
        -- Block 17 -> Block 20
        refine wpBlockTerm_enter envCtx cfg decSeqRightShift_l2 ab post tailPost onExit 17 _ _ _ _ rfl _ ?_
        refine wpOps_skipPure_direct rfl ?_
        apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
        exact rs_drain_wp envCtx cfg ab post tailPost onExit ptr s dp' padTail
          (BitVec.ofNat 64 ds.digits.length) hs1 hs60 hpad_len hva
          (s + 1) acc1 [] ds.truncated buf
          (by omega) (Nat.le_refl _) (by omega) hacc1_lt (by simp) hbuf_len (by simp) (by simp) (by simp)
          (by dsimp only [dp'] at huf ⊢; dsimp only at hPost; simp only [huf, hnotlt, ↓reduceIte] at hPost; exact hPost)
    · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hlt : idx1 < ds.digits.length := by omega
      -- Block 11 -> Block 12 (`rs_emit_wp`)
      refine wpBlockTerm_enter envCtx cfg decSeqRightShift_l2 ab post tailPost onExit 11 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
      have hult_768 : BitVec.ult (BitVec.ofNat 64 idx1) 0x300#64 = true := by
        simp [BitVec.ult, Nat.mod_eq_of_lt (by omega : idx1 < 2 ^ 64)]; omega
      rw [hult_768]; simp only [↓reduceIte, BitVec.zero_or, val_asInt_int]
      have hEm := rs_emit_wp envCtx cfg ab post tailPost onExit ptr ds s dp' padTail hwf hs1 hs60
        hpad_len hva idx1 hidx1_pos hlt (ds.digits.drop idx1) acc1 [] buf
        (by simp) (by simp; omega) (by simp; omega) hacc1_lt hbuf_len (by simp) (by simp)
        (fun k _ hk => buf_getD_digit hbuf_take hk)
        (by dsimp only [dp'] at huf ⊢; dsimp only at hPost; simp only [huf, hlt, ↓reduceIte] at hPost; exact hPost)
      simpa only [List.length_nil, Nat.add_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using hEm

/-! ## Phase 1B: Scale-Up Loop (Block 7) -/

private theorem rs_scale_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (ptr : BitVec 64) (ds : PureDecSeq) (s : Nat) (buf padTail : List (BitVec 8))
    (hwf : ds.WF) (hs1 : 1 ≤ s) (hs60 : s ≤ 60)
    (hbuf_len : buf.length = 768)
    (hbuf_take : buf.take ds.digits.length = ds.digits.map (BitVec.ofNat 8))
    (hpad_len : padTail.length = 3) (hva : ptr.toNat + 784 ≤ 2 ^ 64) :
    ∀ (fuel acc idx : Nat),
      1 ≤ fuel →
      fuel ≤ 25 →
      idx + fuel = ds.digits.length + 25 →
      10 ^ (25 - fuel) ≤ acc →
      acc >>> s = 0 →
      1 ≤ idx →
      (let p := rsScaleUp fuel s acc idx
       let dp' := ds.dp - BitVec.ofNat 32 p.2 + 1#32
       let res : PureDecSeq :=
         if dp'.toInt < -2047 then { digits := [], dp := 0#32, truncated := false }
         else
           let q := if p.2 < ds.digits.length then rsEmitRest (ds.digits.drop p.2) s p.1 [] else (p.1, [])
           let d := rsDrain (s + 1) s q.1 q.2 ds.truncated
           { digits := trimTrailingZeros d.1.reverse, dp := dp', truncated := d.2 }
       DecimalSeqAt ptr .full res ⊢ post []) →
      (ptsToU64 ptr .full (BitVec.ofNat 64 ds.digits.length) ∗
       ptsTo (ptr + 8#64) .full buf ∗
       ptsToU32 (ptr + 776#64) .full ds.dp ∗
       ptsToU8 (ptr + 780#64) .full (if ds.truncated then 1#8 else 0#8) ∗
       ptsTo (ptr + 781#64) .full padTail) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg decSeqRightShift_l2 ab post tailPost onExit 7
        [.int .w64 ptr, .int .w64 (ptr + 8#64), .int .w64 (BitVec.ofNat 64 s),
         .int .w64 (BitVec.ofNat 64 acc), .int .w64 (BitVec.ofNat 64 ds.digits.length),
         .int .w64 (BitVec.ofNat 64 idx)] := by
  intro fuel
  induction fuel with
  | zero => intro _ _ hge; omega
  | succ f' ih =>
    intro acc idx _ hfle hsum hpow hshift0 hidx_pos hPost
    have hacc_lt_pow : acc < 2 ^ s := by
      rw [Nat.shiftRight_eq_div_pow] at hshift0
      exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos s)).mp hshift0
    have hacc10_lt : acc * 10 < 10 * 2 ^ s := by omega
    have hacc10_lt64 : acc * 10 < 2 ^ 64 := Nat.lt_trans hacc10_lt (ten_mul_two_pow_lt64 hs60)
    refine wpBlockTerm_enter envCtx cfg decSeqRightShift_l2 ab post tailPost onExit 7 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
    rw [bv64_mul10_shift_add hacc10_lt64, bv64_lsr_of_lt hacc10_lt64 (by omega), ← BitVec.ofNat_add]
    have hcmp0 : (BitVec.ofNat 64 ((acc * 10) >>> s) == 0#64) = decide ((acc * 10) >>> s = 0) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
      constructor
      · intro h; have ht := congrArg BitVec.toNat h
        have hlt : (acc * 10) >>> s < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) hacc10_lt64
        simpa [Nat.mod_eq_of_lt hlt] using ht
      · intro h; rw [h]
    rw [hcmp0]
    have hstep_eq : rsScaleUp (f' + 1) s acc idx = rsScaleUp f' s (acc * 10) (idx + 1) := by
      simp [rsScaleUp, hshift0]
    by_cases hnext0 : (acc * 10) >>> s = 0
    · simp only [hnext0, decide_true, ↓reduceIte]
      have hf'_pos : 1 ≤ f' := by
        cases f' with
        | zero =>
          have h25 : 10 ^ 25 ≤ acc * 10 := by
            have : 25 - (0 + 1) = 24 := rfl
            rw [this] at hpow
            calc 10 ^ 25 = 10 ^ 24 * 10 := by rw [Nat.pow_succ]
              _ ≤ acc * 10 := Nat.mul_le_mul_right 10 hpow
          have hbig : 10 * 2 ^ 60 < 10 ^ 25 := by decide
          have hp : 2 ^ s ≤ 2 ^ 60 := Nat.pow_le_pow_right (by decide) hs60
          have h10p : 10 * 2 ^ s ≤ 10 * 2 ^ 60 := Nat.mul_le_mul_left 10 hp
          omega
        | succ _ => omega
      have hpow' : 10 ^ (25 - f') ≤ acc * 10 := by
        have hv : 25 - f' = (25 - (f' + 1)) + 1 := by omega
        rw [hv, Nat.pow_succ]
        exact Nat.mul_le_mul_right 10 hpow
      exact ih (acc * 10) (idx + 1) hf'_pos (by omega) (by omega) hpow' hnext0 (by omega)
        (by simpa [hstep_eq] using hPost)
    · simp only [hnext0, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hdone : rsScaleUp (f' + 1) s acc idx = (acc * 10, idx + 1) := by
        rw [hstep_eq]
        cases f' with
        | zero => rfl
        | succ f'' => simp [rsScaleUp, beq_false_of_ne hnext0]
      exact rs_post_phase1_wp envCtx cfg ab post tailPost onExit ptr ds s buf padTail
        hwf hs1 hs60 hbuf_len hbuf_take hpad_len hva (acc * 10) (idx + 1)
        (by omega) (by omega) hacc10_lt (by simpa [hdone] using hPost)

/-! ## Phase 1A: Accumulate Digits Loop (Blocks 1..6) -/

private theorem rs_accum_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (ptr : BitVec 64) (ds : PureDecSeq) (s : Nat) (buf padTail : List (BitVec 8))
    (hwf : ds.WF) (hs1 : 1 ≤ s) (hs60 : s ≤ 60)
    (hbuf_len : buf.length = 768)
    (hbuf_take : buf.take ds.digits.length = ds.digits.map (BitVec.ofNat 8))
    (hpad_len : padTail.length = 3) (hva : ptr.toNat + 784 ≤ 2 ^ 64) :
    ∀ (rest : List Nat) (acc idx : Nat),
      ds.digits.drop idx = rest →
      idx + rest.length = ds.digits.length →
      acc >>> s = 0 →
      (idx = 0 → acc = 0) →
      (let p0 := rsAccumDigits rest s acc idx
       let res : PureDecSeq :=
         if ds.digits.isEmpty then ds
         else if p0.2 == ds.digits.length && p0.1 == 0 then ds
         else
           let p1 := if p0.2 == ds.digits.length then rsScaleUp 25 s p0.1 p0.2 else p0
           let dp' := ds.dp - BitVec.ofNat 32 p1.2 + 1#32
           if dp'.toInt < -2047 then { digits := [], dp := 0#32, truncated := false }
           else
             let q := if p1.2 < ds.digits.length then rsEmitRest (ds.digits.drop p1.2) s p1.1 [] else (p1.1, [])
             let d := rsDrain (s + 1) s q.1 q.2 ds.truncated
             { digits := trimTrailingZeros d.1.reverse, dp := dp', truncated := d.2 }
       DecimalSeqAt ptr .full res ⊢ post []) →
      (ptsToU64 ptr .full (BitVec.ofNat 64 ds.digits.length) ∗
       ptsTo (ptr + 8#64) .full buf ∗
       ptsToU32 (ptr + 776#64) .full ds.dp ∗
       ptsToU8 (ptr + 780#64) .full (if ds.truncated then 1#8 else 0#8) ∗
       ptsTo (ptr + 781#64) .full padTail) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg decSeqRightShift_l2 ab post tailPost onExit 1
        [.int .w64 ptr, .int .w64 (ptr + 8#64), .int .w64 (BitVec.ofNat 64 s),
         .int .w64 (BitVec.ofNat 64 acc), .int .w64 10#64,
         .int .w64 (BitVec.ofNat 64 ds.digits.length), .int .w64 (BitVec.ofNat 64 idx)] := by
  intro rest
  induction rest with
  | nil =>
    intro acc idx hdrop hsum hshift0 hidx0_acc hPost
    have hidx_eq : idx = ds.digits.length := by simp at hsum; exact hsum
    have hacc_lt_pow : acc < 2 ^ s := by
      rw [Nat.shiftRight_eq_div_pow] at hshift0
      exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos s)).mp hshift0
    have hacc_lt64 : acc < 2 ^ 64 :=
      Nat.lt_trans (by omega : acc < 10 * 2 ^ s) (ten_mul_two_pow_lt64 hs60)
    -- Block 1: idx == len -> Block 5
    refine wpBlockTerm_enter envCtx cfg decSeqRightShift_l2 ab post tailPost onExit 1 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
    rw [hidx_eq, beq_self_eq_true]; simp only [↓reduceIte]
    -- Block 5: check acc == 0
    refine wpBlockTerm_enter envCtx cfg decSeqRightShift_l2 ab post tailPost onExit 5 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
    have heq0 : (BitVec.ofNat 64 acc == 0#64) = decide (acc = 0) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
      constructor
      · intro h; have ht := congrArg BitVec.toNat h; simpa [Nat.mod_eq_of_lt hacc_lt64] using ht
      · intro h; rw [h]
    rw [heq0]
    by_cases hacc0 : acc = 0
    · simp only [hacc0, decide_true, ↓reduceIte]
      -- Block 27: ret [] (ds unchanged)
      refine wpBlockTerm_enter envCtx cfg decSeqRightShift_l2 ab post tailPost onExit 27 _ _ _ _ rfl _ ?_
      apply wpOps_nil_erased; apply wpTerm_ret_erased; v4_eval
      have hPost' : DecimalSeqAt ptr .full ds ⊢ post [] := by
        cases hne : ds.digits.isEmpty
        · simpa [rsAccumDigits, hidx_eq, hacc0, hne] using hPost
        · simpa [rsAccumDigits, hne] using hPost
      refine Entails.trans ?_ hPost'
      rw [decimalSeqAt_def]
      refine Entails.trans ?_ (sepExists_intro _ buf)
      refine Entails.trans ?_ (sepExists_intro _ padTail)
      refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
        (sepConj_mono (AtomSep.pure_intro ⟨hwf.len_le, hbuf_len, hbuf_take, hpad_len, hva⟩) (Entails.refl _))
    · simp only [hacc0, decide_false, Bool.false_eq_true, ↓reduceIte]
      -- Block 6: acc >>> s == 0 -> Block 7 (`rs_scale_wp`)
      refine wpBlockTerm_enter envCtx cfg decSeqRightShift_l2 ab post tailPost onExit 6 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
      rw [bv64_lsr_of_lt hacc_lt64 (by omega), hshift0, BitVec.zero_or]
      have hne_zero : (0#64 != (0#64 : BitVec 64)) = false := rfl
      rw [hne_zero]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hidx_pos : 1 ≤ ds.digits.length := by
        cases hlenz : ds.digits.length with
        | zero => exact absurd (hidx0_acc (by omega)) hacc0
        | succ _ => omega
      exact rs_scale_wp envCtx cfg ab post tailPost onExit ptr ds s buf padTail hwf hs1 hs60
        hbuf_len hbuf_take hpad_len hva 25 acc ds.digits.length
        (by decide) (by decide) (by omega) (by simp; omega) hshift0 hidx_pos
        (by
          have hne : ds.digits.isEmpty = false := by
            cases hd : ds.digits with
            | nil => simp [hd] at hidx_pos
            | cons _ _ => rfl
          simpa [rsAccumDigits, hidx_eq, hne, beq_false_of_ne hacc0] using hPost)
  | cons d rest' ih =>
    intro acc idx hdrop hsum hshift0 _ hPost
    have hlen_le : ds.digits.length ≤ 768 := hwf.len_le
    have hidx_lt : idx < ds.digits.length := by simp only [List.length_cons] at hsum; omega
    have hacc_lt_pow : acc < 2 ^ s := by
      rw [Nat.shiftRight_eq_div_pow] at hshift0
      exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos s)).mp hshift0
    -- Block 1: idx != len -> Block 2
    refine wpBlockTerm_enter envCtx cfg decSeqRightShift_l2 ab post tailPost onExit 1 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
    have hne_len : (BitVec.ofNat 64 ds.digits.length == BitVec.ofNat 64 idx) = false := by
      rw [beq_eq_false_iff_ne]; intro h
      have ht := congrArg BitVec.toNat h
      simp [Nat.mod_eq_of_lt (by omega : ds.digits.length < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64)] at ht
      omega
    rw [hne_len]; simp only [Bool.false_eq_true, ↓reduceIte]
    -- Block 2: idx != 768 -> Block 3
    refine wpBlockTerm_enter envCtx cfg decSeqRightShift_l2 ab post tailPost onExit 2 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
    have hne_768 : (BitVec.ofNat 64 idx == 0x300#64) = false := by
      rw [beq_eq_false_iff_ne]; intro h
      have ht := congrArg BitVec.toNat h
      simp [Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64)] at ht
      omega
    rw [hne_768]; simp only [Bool.false_eq_true, ↓reduceIte]
    -- Block 3: load buf[idx], acc' = acc * 10 + d, idx' = idx + 1
    refine wpBlockTerm_enter envCtx cfg decSeqRightShift_l2 ab post tailPost onExit 3 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_; v4_eval
    have hread_addr : ptr + BitVec.ofNat 64 idx + 8#64 = ptr + 8#64 + BitVec.ofNat 64 idx := by
      rw [BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 idx) 8#64, ← BitVec.add_assoc]
    refine Entails.trans (by sep_perm)
      (wpOps_load_byte_at_erased _ _ _ _ _ _ _ _ _ (ptr + 8#64) .full buf idx
        (by v4_eval; exact hread_addr) (by omega) ?_)
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToU64 ptr .full (BitVec.ofNat 64 ds.digits.length) ∗
       ptsTo (ptr + 8#64) .full buf ∗
       ptsToU32 (ptr + 776#64) .full ds.dp ∗
       ptsToU8 (ptr + 780#64) .full (if ds.truncated then 1#8 else 0#8) ∗
       ptsTo (ptr + 781#64) .full padTail)) ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
    have hd_eq : ds.digits.getD idx 0 = d := by
      have h1 : (ds.digits.drop idx).head? = some d := by rw [hdrop]; rfl
      rw [List.head?_drop] at h1
      rw [List.getD_eq_getElem?_getD, h1]; rfl
    have hd_lt10 : d < 10 := by
      rw [← hd_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some]
      exact hwf.lt10 _ (List.getElem_mem ..)
    have hbuf_d : buf.getD idx 0#8 = BitVec.ofNat 8 d := by
      rw [buf_getD_digit hbuf_take hidx_lt, hd_eq]
    have hacc'_lt : acc * 10 + d < 10 * 2 ^ s := by omega
    have hacc'_lt64 : acc * 10 + d < 2 ^ 64 := Nat.lt_trans hacc'_lt (ten_mul_two_pow_lt64 hs60)
    have hacc'_eq : (buf.getD idx 0#8).zeroExtend 64 + BitVec.ofNat 64 acc * 10#64 =
        BitVec.ofNat 64 (acc * 10 + d) := by
      rw [hbuf_d]
      have hz : (BitVec.ofNat 8 d).zeroExtend 64 = BitVec.ofNat 64 d := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        omega
      rw [hz, show (10#64 : BitVec 64) = BitVec.ofNat 64 10 from rfl,
          ← BitVec.ofNat_mul, ← BitVec.ofNat_add, Nat.add_comm]
    rw [hacc'_eq, bv64_lsr_of_lt hacc'_lt64 (by omega), ← BitVec.ofNat_add]
    have hcmp0 : (BitVec.ofNat 64 ((acc * 10 + d) >>> s) == 0#64) =
        decide ((acc * 10 + d) >>> s = 0) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
      constructor
      · intro h; have ht := congrArg BitVec.toNat h
        have hlt : (acc * 10 + d) >>> s < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) hacc'_lt64
        simpa [Nat.mod_eq_of_lt hlt] using ht
      · intro h; rw [h]
    rw [hcmp0]
    by_cases hnext0 : (acc * 10 + d) >>> s = 0
    · simp only [hnext0, decide_true, ↓reduceIte]
      have hdrop' : ds.digits.drop (idx + 1) = rest' := by
        rw [← List.drop_drop, hdrop]; rfl
      exact ih (acc * 10 + d) (idx + 1) hdrop' (by simp only [List.length_cons] at hsum; omega) hnext0
        (fun h => by omega) (by simpa [rsAccumDigits, hnext0] using hPost)
    · simp only [hnext0, decide_false, Bool.false_eq_true, ↓reduceIte]
      -- Block 4 -> Block 8 (`rs_post_phase1_wp`)
      refine wpBlockTerm_enter envCtx cfg decSeqRightShift_l2 ab post tailPost onExit 4 _ _ _ _ rfl _ ?_
      apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
      have hne : ds.digits.isEmpty = false := by
        cases hd : ds.digits with
        | nil => simp [hd] at hidx_lt
        | cons _ _ => rfl
      have hacc'_ne0 : (acc * 10 + d == 0) = false := by
        rw [beq_eq_false_iff_ne]; intro hz; apply hnext0; rw [hz]; simp
      have hPost' :
          let dp' := ds.dp - BitVec.ofNat 32 (idx + 1) + 1#32
          let res : PureDecSeq :=
            if dp'.toInt < -2047 then { digits := [], dp := 0#32, truncated := false }
            else
              let q := if idx + 1 < ds.digits.length then rsEmitRest (ds.digits.drop (idx + 1)) s (acc * 10 + d) [] else (acc * 10 + d, [])
              let dr := rsDrain (s + 1) s q.1 q.2 ds.truncated
              { digits := trimTrailingZeros dr.1.reverse, dp := dp', truncated := dr.2 }
          DecimalSeqAt ptr .full res ⊢ post [] := by
        dsimp only at hPost
        rw [rsAccumDigits] at hPost
        simp only [beq_false_of_ne hnext0, Bool.false_eq_true, ↓reduceIte, hne, hacc'_ne0, Bool.and_false] at hPost
        by_cases heq : idx + 1 = ds.digits.length
        · have hss : rsScaleUp 25 s (acc * 10 + d) ds.digits.length = (acc * 10 + d, ds.digits.length) := by
            simp [rsScaleUp, beq_false_of_ne hnext0]
          simp only [heq, beq_self_eq_true, ↓reduceIte, hss] at hPost ⊢
          exact hPost
        · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at hPost
          exact hPost
      exact rs_post_phase1_wp envCtx cfg ab post tailPost onExit ptr ds s buf padTail hwf hs1 hs60
        hbuf_len hbuf_take hpad_len hva (acc * 10 + d) (idx + 1) (by omega) (by omega) hacc'_lt hPost'

/-! ## Top-Level Entry WP for `DecimalSeq::right_shift` -/

theorem decSeqRightShift_wp_ok
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (ptr : BitVec 64) (ds : PureDecSeq) (shift : Nat)
    (hs1 : 1 ≤ shift) (hs60 : shift ≤ 60) (hwf : ds.WF) :
    DecimalSeqAt ptr .full ds ⊢
      wpFnTerm arm64V4Arch .erased envCtx cfg decSeqRightShift_l2 ab
        (fun rets => |==> (allocaRes decSeqRightShift_l2.allocas ab ∗
          (⌜rets = []⌝ ∗ (DecimalSeqAt ptr .full (pureDecimalRightShift ds shift) ∗
            ⌜(pureDecimalRightShift ds shift).WF⌝))))
        (fun _ => ⌜False⌝) onExit [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 shift)] := by
  dsimp only [wpFnTerm]
  refine Entails.trans (by rw [decimalSeqAt_def]; exact Entails.refl _) ?_
  apply sepExists_elim; intro buf
  apply sepExists_elim; intro padTail
  refine Entails.trans (by sep_perm) ?_
  apply sepImp_elim; apply AtomSep.pure_elim
  rintro ⟨hlen_le, hbuf_len, hbuf_take, hpad_len, hva⟩
  apply sepImp_intro
  refine Entails.trans (by sep_perm : emp ∗ _ ⊢ _) ?_
  have hwf_res : (pureDecimalRightShift ds shift).WF := pureDecimalRightShift_wf hwf hs1 hs60
  have hPost :
      DecimalSeqAt ptr .full (pureDecimalRightShift ds shift) ⊢
        |==> (allocaRes decSeqRightShift_l2.allocas ab ∗
          (⌜([] : List Val) = []⌝ ∗ (DecimalSeqAt ptr .full (pureDecimalRightShift ds shift) ∗
            ⌜(pureDecimalRightShift ds shift).WF⌝))) := by
    refine Entails.trans ?_ (AtomSep.bupd_intro _)
    dsimp only [allocaRes, decSeqRightShift_l2, List.foldr]
    refine Entails.trans (by sep_perm : _ ⊢ emp ∗ (emp ∗ (_ ∗ emp)))
      (sepConj_mono_right _ (sepConj_mono (AtomSep.pure_intro rfl)
        (sepConj_mono (Entails.refl _) (AtomSep.pure_intro hwf_res))))
  -- Block 0
  change _ ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg decSeqRightShift_l2 ab _ _ onExit 0 _
  refine wpBlockTerm_enter envCtx cfg decSeqRightShift_l2 ab _ _ onExit 0 _ _ _ _ rfl _ ?_
  refine wpOps_skipPure_direct rfl ?_; v4_eval
  rw [BitVec.zero_or]
  refine wpOps_load_u64_erased _ _ _ _ _ _ _ _ _ ptr .full (BitVec.ofNat 64 ds.digits.length) rfl ?_
  refine wpOps_skipPure_direct rfl ?_
  apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
  rw [bv64_and_63_of_lt64 (by omega)]
  have hs_mod : shift % 64 = shift := Nat.mod_eq_of_lt (by omega)
  exact rs_accum_wp envCtx cfg ab _ _ onExit ptr ds shift buf padTail hwf hs1 hs60
    hbuf_len hbuf_take hpad_len hva ds.digits 0 0 (by simp) (by simp) (by simp) (fun _ => rfl)
    (by simpa [pureDecimalRightShift, hs_mod] using hPost)

end VerifiedLibraries.RustStd
