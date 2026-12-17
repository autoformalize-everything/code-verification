/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.Arm64.V4.Upper
public import ProofLib.Core.V4.Tactics
public import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
public import VerifiedLibraries.RustStd.Proofs.Float.Flt2DecBignumModel
public import VerifiedLibraries.RustStd.Proofs.Float.Flt2DecV4Common
public import VerifiedLibraries.RustStd.Proofs.Float.Flt2DecBigMulPow2V4

/-!
# ProofLib V4 WP Proof for `Big32x40::mul_pow2`
(`VerifiedLibraries.RustStd.Proofs.Float.Flt2DecBigMulPow2V4Wp`)

Pure limb-shift specification (`bigMulPow2Limbs`) and V4 erased-mode `wpBlockTerm` proof
for `bigMulPow2_l2`, including the backward limb-copy loop, `memset` zero-fill,
8-limb NEON shift loop, and scalar tail shift loop.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.FloatV4

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.RustStd

/-! ## 1. Pure Limb-Shift Specification -/

/-- Pure bit-shift of a base-`2^32` limb list left by `r` (`1 ≤ r ≤ 31`) bits with incoming carry. -/
@[expose] def bigShiftBitsStep (r : Nat) (carry : BitVec 32) : List (BitVec 32) → List (BitVec 32)
  | [] => if carry = 0#32 then [] else [carry]
  | d :: ds => ((d <<< r) ||| carry) :: bigShiftBitsStep r (d >>> (32 - r)) ds

theorem bigShiftBitsStep_val (r : Nat) (hr1 : 1 ≤ r) (hr31 : r ≤ 31)
    (carry : BitVec 32) (hc : carry.toNat < 2 ^ r) (ds : List (BitVec 32)) :
    bigVal (bigShiftBitsStep r carry ds) = bigVal ds * 2 ^ r + carry.toNat := by
  induction ds generalizing carry with
  | nil =>
    unfold bigShiftBitsStep
    by_cases h0 : carry = 0#32
    · subst h0; simp [bigVal]
    · simp [h0, bigVal]
  | cons d ds ih =>
    unfold bigShiftBitsStep
    rw [bigVal_cons, bigVal_cons]
    have hhi : (d >>> (32 - r)).toNat < 2 ^ r := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      have hd : d.toNat < 2 ^ 32 := d.isLt
      have hpow : 2 ^ 32 = 2 ^ (32 - r) * 2 ^ r := by rw [← Nat.pow_add]; congr 1; omega
      rw [hpow] at hd
      exact Nat.div_lt_of_lt_mul hd
    rw [ih _ hhi]
    have hor_nat : ((d <<< r) ||| carry).toNat = (d.toNat % 2 ^ (32 - r)) * 2 ^ r + carry.toNat := by
      have hdisj : (d <<< r) &&& carry = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
        by_cases hir : i < r
        · simp [hir]
        · have hci : carry.getLsbD i = false := by
            have hlt : carry.toNat < 2 ^ i :=
              Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide) (by omega))
            have hdiv : carry.toNat / 2 ^ i = 0 := Nat.div_eq_of_lt hlt
            change carry.toNat.testBit i = false
            rw [Nat.testBit_eq_decide_div_mod_eq, hdiv]; rfl
          simp [hci]
      have hsum : ((d <<< r) ||| carry).toNat = (d <<< r).toNat + carry.toNat := by
        have hadd : (d <<< r) + carry = (d <<< r) ||| carry := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          exact congrArg (fun x => x.getLsbD i) (BitVec.add_eq_or_of_and_eq_zero (d <<< r) carry hdisj)
        have hlt_add : (d <<< r).toNat + carry.toNat < 2 ^ 32 := by
          rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
          have hpow : 2 ^ 32 = 2 ^ (32 - r) * 2 ^ r := by rw [← Nat.pow_add]; congr 1; omega
          have hmod_eq : d.toNat * 2 ^ r % 2 ^ 32 = (d.toNat % 2 ^ (32 - r)) * 2 ^ r := by
            rw [hpow, Nat.mul_mod_mul_right]
          rw [hmod_eq]
          have hlt1 : d.toNat % 2 ^ (32 - r) + 1 ≤ 2 ^ (32 - r) := Nat.mod_lt _ (Nat.two_pow_pos _)
          have hm : (d.toNat % 2 ^ (32 - r) + 1) * 2 ^ r ≤ 2 ^ (32 - r) * 2 ^ r :=
            Nat.mul_le_mul_right _ hlt1
          rw [Nat.add_mul, Nat.one_mul, ← hpow] at hm
          omega
        have htoNat := congrArg BitVec.toNat hadd
        rw [BitVec.toNat_add, Nat.mod_eq_of_lt hlt_add] at htoNat
        exact htoNat.symm
      rw [hsum, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      have hpow : 2 ^ 32 = 2 ^ (32 - r) * 2 ^ r := by rw [← Nat.pow_add]; congr 1; omega
      rw [hpow, Nat.mul_mod_mul_right]
    rw [hor_nat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have hpow : 2 ^ 32 = 2 ^ (32 - r) * 2 ^ r := by rw [← Nat.pow_add]; congr 1; omega
    have hdm := Nat.div_add_mod d.toNat (2 ^ (32 - r))
    have h1 : 2 ^ 32 * (d.toNat / 2 ^ (32 - r)) + d.toNat % 2 ^ (32 - r) * 2 ^ r = d.toNat * 2 ^ r := by
      have : 2 ^ 32 * (d.toNat / 2 ^ (32 - r)) = (2 ^ (32 - r) * (d.toNat / 2 ^ (32 - r))) * 2 ^ r := by
        rw [hpow]; ac_rfl
      rw [this, ← Nat.add_mul, hdm]
    rw [Nat.mul_add, Nat.add_mul]
    have h2 : 2 ^ 32 * (bigVal ds * 2 ^ r) = 2 ^ 32 * bigVal ds * 2 ^ r := by ac_rfl
    omega

theorem bigShiftBitsStep_canon (r : Nat) (hr1 : 1 ≤ r) (hr31 : r ≤ 31)
    (carry : BitVec 32) (ds : List (BitVec 32)) (hne : ds ≠ []) (hc : BigCanon ds) :
    BigCanon (bigShiftBitsStep r carry ds) := by
  induction ds generalizing carry with
  | nil => exact absurd rfl hne
  | cons d rest ih =>
    cases rest with
    | nil =>
      unfold bigShiftBitsStep
      simp only [BigCanon, List.getLast?_singleton, ne_eq, Option.some.injEq] at hc
      by_cases hhi : d >>> (32 - r) = 0#32
      · simp only [bigShiftBitsStep, hhi, ↓reduceIte]
        apply bigCanon_cons; left; refine ⟨rfl, ?_⟩
        intro heq
        have hq0 : d.toNat / 2 ^ (32 - r) = 0 := by
          have := congrArg BitVec.toNat hhi
          simpa [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] using this
        have hdlt : d.toNat < 2 ^ (32 - r) := by
          have hdm := Nat.div_add_mod d.toNat (2 ^ (32 - r))
          have hm := Nat.mod_lt d.toNat (Nat.two_pow_pos (32 - r))
          rw [hq0, Nat.mul_zero, Nat.zero_add] at hdm
          omega
        have hdz : d <<< r = 0#32 := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          have h0 := congrArg (fun x => x.getLsbD i) heq
          simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at h0 ⊢
          exact h0.1
        have hdl0 : (d <<< r).toNat = 0 := by rw [hdz]; rfl
        rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq] at hdl0
        have hpow : 2 ^ 32 = 2 ^ (32 - r) * 2 ^ r := by rw [← Nat.pow_add]; congr 1; omega
        have hlt32 : d.toNat * 2 ^ r < 2 ^ 32 := by
          rw [hpow]; exact Nat.mul_lt_mul_of_pos_right hdlt (Nat.two_pow_pos r)
        rw [Nat.mod_eq_of_lt hlt32] at hdl0
        have hpr := Nat.two_pow_pos r
        have hd0 : d.toNat = 0 := by
          rcases Nat.mul_eq_zero.mp hdl0 with h | h
          · exact h
          · omega
        exact absurd (BitVec.eq_of_toNat_eq (by simpa using hd0)) hc
      · simp only [bigShiftBitsStep, hhi, ↓reduceIte]
        apply bigCanon_cons; right
        exact ⟨List.cons_ne_nil _ _, by simp [BigCanon, hhi]⟩
    | cons d2 rest2 =>
      unfold bigShiftBitsStep
      have hc' : BigCanon (d2 :: rest2) := by
        unfold BigCanon at hc ⊢
        simpa [List.getLast?_cons_of_ne_nil] using hc
      apply bigCanon_cons; right
      refine ⟨?_, ih (d >>> (32 - r)) (List.cons_ne_nil _ _) hc'⟩
      unfold bigShiftBitsStep; exact List.cons_ne_nil _ _

theorem bigShiftBitsStep_length (r : Nat) (carry : BitVec 32) (ds : List (BitVec 32))
    (hne : ds ≠ []) :
    (bigShiftBitsStep r carry ds).length =
      ds.length + (if ds.getLast hne >>> (32 - r) = 0#32 then 0 else 1) := by
  induction ds generalizing carry with
  | nil => exact absurd rfl hne
  | cons d rest ih =>
    cases rest with
    | nil =>
      by_cases h0 : d >>> (32 - r) = 0#32
      · simp [bigShiftBitsStep, h0]
      · simp [bigShiftBitsStep, h0]
    | cons d2 rest2 =>
      have hstep : bigShiftBitsStep r carry (d :: d2 :: rest2) =
          ((d <<< r) ||| carry) :: bigShiftBitsStep r (d >>> (32 - r)) (d2 :: rest2) := rfl
      rw [hstep, List.length_cons, ih (d >>> (32 - r)) (List.cons_ne_nil _ _)]
      have hlast : (d :: d2 :: rest2).getLast (List.cons_ne_nil _ _) =
          (d2 :: rest2).getLast (List.cons_ne_nil _ _) := rfl
      rw [hlast]
      simp only [List.length_cons]
      omega

theorem bigShiftBitsStep_getElem (r : Nat) (carry : BitVec 32) (ds : List (BitVec 32))
    (hne : ds ≠ []) (j : Nat) (hj : j < (bigShiftBitsStep r carry ds).length) :
    (bigShiftBitsStep r carry ds)[j]'hj =
      if h0 : j = 0 then (ds[0]'(Nat.pos_of_ne_zero (by intro h; exact hne (List.eq_nil_of_length_eq_zero h))) <<< r) ||| carry
      else if hlt : j < ds.length then
        (ds[j]'hlt <<< r) ||| (ds[j - 1]'(by omega) >>> (32 - r))
      else
        ds.getLast hne >>> (32 - r) := by
  induction ds generalizing carry j with
  | nil => exact absurd rfl hne
  | cons d rest ih =>
    cases rest with
    | nil =>
      by_cases hhi : d >>> (32 - r) = 0#32
      · have hj0 : j = 0 := by simpa [bigShiftBitsStep, hhi] using hj
        subst hj0; simp [bigShiftBitsStep, hhi]
      · cases j with
        | zero => simp [bigShiftBitsStep, hhi]
        | succ j' =>
          have hj0 : j' = 0 := by simp [bigShiftBitsStep, hhi] at hj; omega
          subst hj0; simp [bigShiftBitsStep, hhi]
    | cons d2 rest2 =>
      cases j with
      | zero => simp [bigShiftBitsStep]
      | succ j' =>
        have hj' : j' < (bigShiftBitsStep r (d >>> (32 - r)) (d2 :: rest2)).length := by
          simpa [bigShiftBitsStep] using hj
        have hstep : (bigShiftBitsStep r carry (d :: d2 :: rest2))[j' + 1]'hj =
            (bigShiftBitsStep r (d >>> (32 - r)) (d2 :: rest2))[j']'hj' := rfl
        rw [hstep, ih (d >>> (32 - r)) (List.cons_ne_nil _ _) j' hj']
        simp only [Nat.succ_ne_zero, ↓reduceDIte]
        cases j' with
        | zero => simp
        | succ j'' =>
          by_cases hlt : j'' + 1 < (d2 :: rest2).length
          · simp
          · simp

/-- Pure limb-level result of `Big32x40::mul_pow2(limbs, n)`, preserving the exact runtime limb list
    even when `limbs` contains leading zero limbs (non-canonical). -/
@[expose] def bigMulPow2Limbs (limbs : List (BitVec 32)) (n : Nat) : List (BitVec 32) :=
  if limbs.isEmpty then []
  else if n % 32 = 0 then List.replicate (n / 32) 0#32 ++ limbs
  else List.replicate (n / 32) 0#32 ++ bigShiftBitsStep (n % 32) 0#32 limbs

theorem bigMulPow2Limbs_val (limbs : List (BitVec 32)) (n : Nat) :
    bigVal (bigMulPow2Limbs limbs n) = bigVal limbs * 2 ^ n := by
  unfold bigMulPow2Limbs
  cases limbs with
  | nil => simp [bigVal_nil]
  | cons d ds =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    by_cases hr0 : n % 32 = 0
    · simp only [hr0, ↓reduceIte, bigVal_append, bigVal_replicate_zero, Nat.zero_add,
        List.length_replicate]
      have hn : 32 * (n / 32) = n := by omega
      rw [hn, Nat.mul_comm]
    · simp only [hr0, ↓reduceIte, bigVal_append, bigVal_replicate_zero, Nat.zero_add,
        List.length_replicate]
      have hr1 : 1 ≤ n % 32 := by omega
      have hr31 : n % 32 ≤ 31 := by omega
      rw [bigShiftBitsStep_val (n % 32) hr1 hr31 0#32 (by simp; exact Nat.two_pow_pos _),
          BitVec.toNat_zero, Nat.add_zero]
      have hn : n = 32 * (n / 32) + n % 32 := by omega
      conv => rhs; rw [hn, Nat.pow_add]
      rw [Nat.mul_comm (2 ^ (32 * (n / 32))), ← Nat.mul_assoc,
          Nat.mul_right_comm (bigVal (d :: ds)) (2 ^ (n % 32)) (2 ^ (32 * (n / 32)))]

theorem bigMulPow2Limbs_len_le {limbs : List (BitVec 32)} {n : Nat}
    (hne : limbs ≠ []) (hq_le : n / 32 + limbs.length ≤ 40)
    (hfit : bigVal limbs * 2 ^ n < 2 ^ 1280) :
    (bigMulPow2Limbs limbs n).length ≤ 40 := by
  unfold bigMulPow2Limbs
  have hempty : limbs.isEmpty = false := by
    cases limbs with | nil => exact absurd rfl hne | cons _ _ => rfl
  simp only [hempty, Bool.false_eq_true, ↓reduceIte]
  by_cases hr0 : n % 32 = 0
  · simp only [hr0, ↓reduceIte, List.length_append, List.length_replicate]; exact hq_le
  · simp only [hr0, ↓reduceIte, List.length_append, List.length_replicate,
      bigShiftBitsStep_length (n % 32) 0#32 limbs hne]
    by_cases hc0 : limbs.getLast hne >>> (32 - n % 32) = 0#32
    · simp only [hc0, ↓reduceIte, Nat.add_zero]; exact hq_le
    · simp only [hc0, ↓reduceIte]
      have hr1 : 1 ≤ n % 32 := by omega
      have hr31 : n % 32 ≤ 31 := by omega
      have hlast_pos : 1 ≤ (limbs.getLast hne >>> (32 - n % 32)).toNat := by
        by_cases h0 : (limbs.getLast hne >>> (32 - n % 32)).toNat = 0
        · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h0)) hc0
        · omega
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at hlast_pos
      have hlast_ge : 2 ^ (32 - n % 32) ≤ (limbs.getLast hne).toNat := by
        have hpos : 0 < 2 ^ (32 - n % 32) := Nat.two_pow_pos _
        have h1 := Nat.mul_le_mul_right (2 ^ (32 - n % 32)) hlast_pos
        rw [Nat.one_mul] at h1
        exact Nat.le_trans h1 (Nat.div_mul_le_self _ _)
      have hsplit : limbs = limbs.take (limbs.length - 1) ++ [limbs.getLast hne] := by
        have h1 := List.take_succ_eq_append_getElem (l := limbs) (i := limbs.length - 1)
          (by cases limbs with | nil => exact absurd rfl hne | cons _ _ => simp)
        have hs : limbs.length - 1 + 1 = limbs.length := by
          cases limbs with | nil => exact absurd rfl hne | cons _ _ => simp
        rw [hs, List.take_length, ← List.getLast_eq_getElem hne] at h1
        exact h1
      have hval_ge : 2 ^ (32 * (limbs.length - 1)) * 2 ^ (32 - n % 32) ≤ bigVal limbs := by
        conv => rhs; rw [hsplit]
        rw [bigVal_append, bigVal_cons, bigVal_nil, Nat.mul_zero, Nat.add_zero,
            List.length_take, Nat.min_eq_left (by omega)]
        exact Nat.le_trans (Nat.mul_le_mul_left _ hlast_ge) (Nat.le_add_left _ _)
      have hprod_ge : 2 ^ (32 * (n / 32 + limbs.length)) ≤ bigVal limbs * 2 ^ n := by
        have h1 := Nat.mul_le_mul_right (2 ^ n) hval_ge
        have hexp : 2 ^ (32 * (limbs.length - 1)) * 2 ^ (32 - n % 32) * 2 ^ n =
            2 ^ (32 * (n / 32 + limbs.length)) := by
          rw [← Nat.pow_add, ← Nat.pow_add]
          congr 1
          have hlen1 : 1 ≤ limbs.length := by
            cases limbs with | nil => exact absurd rfl hne | cons _ _ => simp
          omega
        rwa [hexp] at h1
      by_cases hlt40 : n / 32 + limbs.length < 40
      · omega
      · have hge1280 : 1280 ≤ 32 * (n / 32 + limbs.length) := by clear hfit; omega
        have hpow_ge := Nat.pow_le_pow_right (by decide : 0 < 2) hge1280
        exact absurd (Nat.le_trans hpow_ge hprod_ge) (Nat.not_le_of_gt hfit)

theorem bigMulPow2Limbs_bigOfNat (v n : Nat) (h : 0 < v ∨ n = 0) :
    bigMulPow2Limbs (bigOfNat v) n = bigOfNat (v * 2 ^ n) := by
  by_cases hv : v = 0
  · subst hv; have hn0 : n = 0 := by omega
    subst hn0; simp [bigMulPow2Limbs, bigOfNat_zero]
  · have hv_pos : 0 < v := Nat.pos_of_ne_zero hv
    have hne : bigOfNat v ≠ [] := by rw [bigOfNat_pos hv_pos]; exact List.cons_ne_nil _ _
    have hc : BigCanon (bigMulPow2Limbs (bigOfNat v) n) := by
      unfold bigMulPow2Limbs
      have hempty : (bigOfNat v).isEmpty = false := by
        cases h0 : bigOfNat v with | nil => exact absurd h0 hne | cons _ _ => rfl
      simp only [hempty, Bool.false_eq_true, ↓reduceIte]
      by_cases hr0 : n % 32 = 0
      · simp only [hr0, ↓reduceIte]; unfold BigCanon
        rw [List.getLast?_append]; simp [hne]; exact bigCanon_bigOfNat v
      · simp only [hr0, ↓reduceIte]; unfold BigCanon
        have hsh_ne : bigShiftBitsStep (n % 32) 0#32 (bigOfNat v) ≠ [] := by
          cases h0 : bigOfNat v with
          | nil => exact absurd h0 hne
          | cons _ _ => unfold bigShiftBitsStep; exact List.cons_ne_nil _ _
        rw [List.getLast?_append]; simp [hsh_ne]
        exact bigShiftBitsStep_canon (n % 32) (by omega) (by omega) 0#32 (bigOfNat v) hne (bigCanon_bigOfNat v)
    have hval : bigVal (bigMulPow2Limbs (bigOfNat v) n) = v * 2 ^ n := by
      rw [bigMulPow2Limbs_val, bigVal_bigOfNat]
    exact bigCanon_eq_of_bigVal_eq hc (bigCanon_bigOfNat _) (hval.trans (bigVal_bigOfNat _).symm)

/-! ## 2. SIMD & Buffer Helpers -/

/-- `V4CallSpec` for `memset(dst, 0, len)` used at Block 7 of `bigMulPow2_l2`. -/
@[expose] def memsetZeroV4Spec (dst : BitVec 64) (oldBs : List (BitVec 8)) : V4CallSpec SepProp where
  cc := ccId_gpr 3 1
  pre := fun args =>
    ⌜args = [.int .w64 dst, .int .w64 0#64, .int .w64 (BitVec.ofNat 64 oldBs.length)] ∧
      dst.toNat + oldBs.length ≤ 2 ^ 64 ∧ oldBs.length < 2 ^ 64⌝ ∗
    ptsTo dst .full oldBs
  post := fun _ rets =>
    ⌜rets = [.int .w64 dst]⌝ ∗
    ptsTo dst .full (List.replicate oldBs.length 0#8)

/-- Functional characterization of the 4 NEON raw ops (`dup.4s`, `neg.4s`, `ushl.4s`, `orr.16b`)
    in `bigMulPow2_l2` (discharged via `arm64RawSimdRel_*_iff`). -/
structure BigMulPow2SimdRel (cfg : Arm64CallCfg) : Prop where
  dup : ∀ (x : BitVec 64) (outs : List Val),
    arm64V4Arch.rawRel cfg 5185 [.int .w64 x] outs →
    outs = [.v128 (pack4u32 (x.truncate 32) (x.truncate 32) (x.truncate 32) (x.truncate 32))]
  neg : ∀ (c : BitVec 32) (outs : List Val),
    arm64V4Arch.rawRel cfg 1483 [.v128 (pack4u32 c c c c)] outs →
    outs = [.v128 (pack4u32 (0#32 - c) (0#32 - c) (0#32 - c) (0#32 - c))]
  ushl_pos : ∀ (a0 a1 a2 a3 : BitVec 32) (r : Nat) (_hr1 : 1 ≤ r) (_hr31 : r ≤ 31) (outs : List Val),
    let s := BitVec.ofNat 32 r
    arm64V4Arch.rawRel cfg 968 [.v128 (pack4u32 a0 a1 a2 a3), .v128 (pack4u32 s s s s)] outs →
    outs = [.v128 (pack4u32 (a0 <<< r) (a1 <<< r) (a2 <<< r) (a3 <<< r))]
  ushl_neg : ∀ (b0 b1 b2 b3 : BitVec 32) (r : Nat) (_hr1 : 1 ≤ r) (_hr31 : r ≤ 31) (outs : List Val),
    let s := 0#32 - BitVec.ofNat 32 (32 - r)
    arm64V4Arch.rawRel cfg 968 [.v128 (pack4u32 b0 b1 b2 b3), .v128 (pack4u32 s s s s)] outs →
    outs = [.v128 (pack4u32 (b0 >>> (32 - r)) (b1 >>> (32 - r)) (b2 >>> (32 - r)) (b3 >>> (32 - r)))]
  orr : ∀ (a b : BitVec 128) (outs : List Val),
    arm64V4Arch.rawRel cfg 835 [.v128 a, .v128 b] outs →
    outs = [.v128 (a ||| b)]

private theorem pack4u32_eq (a0 a1 a2 a3 : BitVec 32) :
    pack4u32 a0 a1 a2 a3 =
      a0.zeroExtend 128 ||| (a1.zeroExtend 128 <<< 32) |||
      (a2.zeroExtend 128 <<< 64) ||| (a3.zeroExtend 128 <<< 96) := by
  unfold pack4u32 u32ListBytes Arm64.word128OfBytesLE Arm64.word64OfBytesLE Arm64.word32OfBytesLE Arm64.leBytes32
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
    List.nil_append, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some]
  bv_solve

private theorem pack4u32_orr (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 32) :
    pack4u32 a0 a1 a2 a3 ||| pack4u32 b0 b1 b2 b3 =
      pack4u32 (a0 ||| b0) (a1 ||| b1) (a2 ||| b2) (a3 ||| b3) := by
  rw [pack4u32_eq, pack4u32_eq, pack4u32_eq]; bv_solve

private theorem leBytes128_pack4u32 (a0 a1 a2 a3 : BitVec 32) :
    Arm64.leBytes128 (pack4u32 a0 a1 a2 a3) = u32ListBytes [a0, a1, a2, a3] := by
  have h := AtomSep.Pure.leBytes128_word128OfBytesLE (xs := u32ListBytes [a0, a1, a2, a3]) (off := 0)
    (by rw [u32ListBytes_length]; simp)
  have hlen : (u32ListBytes [a0, a1, a2, a3]).length = 16 := by rw [u32ListBytes_length]; rfl
  simpa [pack4u32, List.take_of_length_le (by omega : (u32ListBytes [a0, a1, a2, a3]).length ≤ 16)] using h

private theorem decodeLE_w128_u32_4limbs (a0 a1 a2 a3 : BitVec 32) :
    Val.decodeLE .w128 (u32ListBytes [a0, a1, a2, a3]) = .v128 (pack4u32 a0 a1 a2 a3) := by
  rw [← leBytes128_pack4u32]
  simp [Val.decodeLE, AtomSep.Pure.word128OfBytesLE_leBytes128]

private theorem writeSlice_u32_4limbs {arr : List (BitVec 32)} {i : Nat} (hi : i + 4 ≤ arr.length)
    (v0 v1 v2 v3 : BitVec 32) :
    AtomSep.Pure.writeSlice (u32ListBytes arr) (4 * i) (Arm64.leBytes128 (pack4u32 v0 v1 v2 v3)) =
      u32ListBytes (arr.take i ++ [v0, v1, v2, v3] ++ arr.drop (i + 4)) := by
  rw [leBytes128_pack4u32]
  unfold AtomSep.Pure.writeSlice
  have h16 : (u32ListBytes [v0, v1, v2, v3]).length = 16 := by rw [u32ListBytes_length]; rfl
  rw [h16]
  have hw := u32ListBytes_write (arr := arr) (i := i) (repl := [v0, v1, v2, v3]) (by simp; omega)
  simpa using hw

private theorem u32ListBytes_replicate_zero (k : Nat) :
    u32ListBytes (List.replicate k 0#32) = List.replicate (4 * k) 0#8 := by
  induction k with
  | zero => simp [u32ListBytes]
  | succ k ih =>
    rw [List.replicate_succ, u32ListBytes_cons, ih,
        show 4 * (k + 1) = 4 * k + 4 by omega]
    rfl

private theorem stepBlk {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {fn : V4Fn}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {bid : BlockId} {args : List Val} {blk : V4Block} {P : SepProp}
    (hBlk : fn.blocks[bid]? = some blk)
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit blk.ops args.reverse
      (fun env => wpTerm arm64V4Arch .erased envCtx bid
        (wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit)
        post tailPost blk.term env)) :
    P ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit bid args :=
  wpBlockTerm_step_erased _ _ _ _ _ _ _ bid _ _ hBlk _ hCont

private theorem wpOps_load_ptsTo_subslice_erased {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {w : MemW} {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {P F : SepProp} (base : BitVec 64) (off : Nat) (dq : Dfrac) (bs : List (BitVec 8))
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off)
    (hBnd : off + w.bytes ≤ bs.length)
    (hP : P ⊢ ptsTo base dq bs ∗ F)
    (hRest : ptsTo base dq bs ∗ F ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
        (Val.decodeLE w (AtomSep.Pure.readSlice bs off w.bytes) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.load w addrVar :: rest) env k :=
  Entails.trans hP
    (wpOps_cons_load_ro_erased envCtx cfg ab onExit w addrVar rest env k F base dq bs off
      (AtomSep.Pure.readSlice bs off w.bytes) hAddr hBnd rfl hRest)

private theorem wpOps_store_ptsTo_subslice_erased {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {w : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {P F : SepProp} (base : BitVec 64) (off : Nat) (bs : List (BitVec 8))
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off)
    (hBnd : off + w.bytes ≤ bs.length)
    (hP : P ⊢ ptsTo base .full bs ∗ F)
    (hRest : ptsTo base .full (AtomSep.Pure.writeSlice bs off (Val.encodeLE w (envGet env valVar))) ∗ F ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.store w addrVar valVar :: rest) env k :=
  Entails.trans hP
    (wpOps_cons_store_slice_erased envCtx cfg ab onExit w addrVar valVar rest env k F base bs off
      hAddr hBnd hRest)

private theorem wpOps_load_ptsTo_erased {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {w : MemW} {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {P F : SepProp} (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hAddr : (envGet env addrVar).as64 = addr)
    (hLen : bs.length = w.bytes)
    (hP : P ⊢ ptsTo addr dq bs ∗ F)
    (hRest : F ∗ ptsTo addr dq bs ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (Val.decodeLE w bs :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.load w addrVar :: rest) env k :=
  Entails.trans hP
    (wpOps_cons_load_erased envCtx cfg ab onExit w addrVar rest env k F addr dq bs hAddr hLen hRest)

private theorem wpOps_store_ptsTo_erased {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {w : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {P F : SepProp} (addr : BitVec 64) (oldBs : List (BitVec 8))
    (hAddr : (envGet env addrVar).as64 = addr)
    (hLen : oldBs.length = w.bytes)
    (hP : P ⊢ ptsTo addr .full oldBs ∗ F)
    (hRest : F ∗ ptsTo addr .full (Val.encodeLE w (envGet env valVar)) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.store w addrVar valVar :: rest) env k :=
  Entails.trans hP
    (wpOps_cons_store_full_erased envCtx cfg ab onExit w addrVar valVar rest env k F addr oldBs
      hAddr hLen hRest)

private theorem wpOps_call_erased {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sym : SymId} {cc : CallConvId} {argVars : List VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P F : SepProp} (spec : V4CallSpec SepProp)
    (hCall : envCtx.calls sym cc spec)
    (hP : P ⊢ spec.pre (envGetList env argVars) ∗ F)
    (hRest : ∀ rets, spec.post (envGetList env argVars) rets ∗ F ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (rets.reverse ++ env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.call sym cc argVars :: rest) env k :=
  Entails.trans hP
    (wpOps_cons_call_erased envCtx cfg ab onExit sym cc argVars rest env k spec F hCall
      (fun rets => Entails.trans (by sep_perm) (hRest rets)))

private theorem wpOps_isaRaw_v128_step {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {id : RawId} {eff : RawEffect} {timing : RawTiming}
    {args : List VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P : SepProp} {v : BitVec 128}
    (hTab : arm64V4Arch.rawTable id = some (eff, timing, [.v128]))
    (hRel : ∀ outs, arm64V4Arch.rawRel cfg id (envGetList env args) outs → outs = [.v128 v])
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.v128 v :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.isaRaw id args :: rest) env k := by
  rw [arm64V4Arch_rawTable] at hTab
  exact wpOps_cons_simd_erased hTab (fun outs h => hRel outs (by rw [arm64V4Arch_rawRel]; exact h)) hCont

private theorem rawTable_5185 : arm64V4Arch.rawTable 5185 = some (.pureDet, .ditSafe, [.v128]) := by
  rw [arm64V4Arch_rawTable, arm64RawTable_of_ge_0x100 (by decide)]; rfl
private theorem rawTable_1483 : arm64V4Arch.rawTable 1483 = some (.pureDet, .ditSafe, [.v128]) := by
  rw [arm64V4Arch_rawTable, arm64RawTable_of_ge_0x100 (by decide)]; rfl
private theorem rawTable_968 : arm64V4Arch.rawTable 968 = some (.pureDet, .ditSafe, [.v128]) := by
  rw [arm64V4Arch_rawTable, arm64RawTable_of_ge_0x100 (by decide)]; rfl
private theorem rawTable_835 : arm64V4Arch.rawTable 835 = some (.pureDet, .ditSafe, [.v128]) := by
  rw [arm64V4Arch_rawTable, arm64RawTable_of_ge_0x100 (by decide)]; rfl

private theorem bv64_ptr_sub4_shl2 {ptr : BitVec 64} {k : Nat} :
    (ptr - 4#64) + (BitVec.ofNat 64 (k + 1) <<< 2) = ptr + BitVec.ofNat 64 (4 * k) := by
  bv_omega

private theorem bv64_ptr_sub4_q_shl2 {ptr : BitVec 64} {q k : Nat} :
    ((ptr - 4#64) + (BitVec.ofNat 64 q <<< 2)) + (BitVec.ofNat 64 (k + 1) <<< 2) =
      ptr + BitVec.ofNat 64 (4 * (q + k)) := by
  bv_omega

private theorem bv64_q_sub1_add_lt40 {q k : Nat} (h : q + (k + 1) ≤ 40) :
    ¬ (0x28#64 ≤ (BitVec.ofNat 64 q - 1#64) + BitVec.ofNat 64 (k + 1)) := by bv_omega

private theorem bv64_ptr_add_m4 {ptr : BitVec 64} {m : Nat} (hm : 1 ≤ m) (h40 : m ≤ 40) :
    ptr + BitVec.ofNat 64 (4 * m) + 0xfffffffffffffffc#64 = ptr + BitVec.ofNat 64 (4 * (m - 1)) := by
  bv_omega

private theorem bv64_ptr_shl2_sub4 {ptr : BitVec 64} {m : Nat} (hm : 1 ≤ m) (h40 : m ≤ 40) :
    ptr + (BitVec.ofNat 64 m <<< 2) - 0x4#64 = ptr + BitVec.ofNat 64 (4 * (m - 1)) := by
  bv_omega

private theorem bv64_ptr_shl2_sub16 {ptr : BitVec 64} {m : Nat} (hm : 4 ≤ m) (h40 : m ≤ 40) :
    ptr + (BitVec.ofNat 64 m <<< 2) - 0x10#64 = ptr + BitVec.ofNat 64 (4 * (m - 4)) := by
  bv_omega

private theorem bv64_ptr_sub16 {ptr : BitVec 64} {e : Nat} (he : 8 ≤ e) (h40 : e ≤ 40) :
    ptr + BitVec.ofNat 64 (4 * (e - 4)) + 0xfffffffffffffff0#64 = ptr + BitVec.ofNat 64 (4 * (e - 8)) := by
  bv_omega

private theorem bv64_ptr_sub4_e {ptr : BitVec 64} {e : Nat} (he : 5 ≤ e) (h40 : e ≤ 40) :
    ptr + BitVec.ofNat 64 (4 * (e - 4)) + 0xfffffffffffffffc#64 = ptr + BitVec.ofNat 64 (4 * (e - 5)) := by
  bv_omega

private theorem bv64_ptr_sub20 {ptr : BitVec 64} {e : Nat} (he : 9 ≤ e) (h40 : e ≤ 40) :
    ptr + BitVec.ofNat 64 (4 * (e - 4)) + 0xffffffffffffffec#64 = ptr + BitVec.ofNat 64 (4 * (e - 9)) := by
  bv_omega

private theorem bv64_ptr_sub32 {ptr : BitVec 64} {e : Nat} (he : 12 ≤ e) (h40 : e ≤ 40) :
    ptr + BitVec.ofNat 64 (4 * (e - 4)) - 0x20#64 = ptr + BitVec.ofNat 64 (4 * ((e - 8) - 4)) := by
  bv_omega

private theorem bv32_neg_r_mod32 {r : Nat} (hr1 : 1 ≤ r) (hr31 : r ≤ 31) :
    (0x0#32 - (BitVec.ofNat 64 r).truncate 32).toNat % 32 = 32 - r := by bv_omega

private theorem bv32_32_sub_r_zext {r : Nat} (hr1 : 1 ≤ r) (hr31 : r ≤ 31) :
    (0x20#32 - (BitVec.ofNat 64 r).truncate 32).zeroExtend 64 = BitVec.ofNat 64 (32 - r) := by bv_omega

private theorem bv64_and_fff8 {c : Nat} (hc : c < 40) :
    BitVec.ofNat 64 c &&& 0xfffffffffffffff8#64 = BitVec.ofNat 64 (8 * (c / 8)) := by
  have h : ∀ i : Fin 40, BitVec.ofNat 64 i.val &&& 0xfffffffffffffff8#64 = BitVec.ofNat 64 (8 * (i.val / 8)) := by
    decide
  exact h ⟨c, hc⟩

private theorem getElem_idx_eq {α : Type} (l : List α) {i j : Nat}
    (hi : i < l.length) (hj : j < l.length) (heq : i = j) :
    l[i]'hi = l[j]'hj := by subst heq; rfl

private theorem arr_eq_append_replicate_zero {arr res : List (BitVec 32)}
    (harr : arr.length = 40) (htake : arr.take res.length = res)
    (hzero : ∀ j, res.length ≤ j → (hj2 : j < 40) → arr[j]'(by omega) = 0#32) :
    arr = res ++ List.replicate (40 - res.length) 0#32 := by
  have hlen_res : res.length ≤ 40 := by
    have := congrArg List.length htake
    simp [List.length_take, harr] at this; omega
  apply List.ext_getElem
  · simp [harr, List.length_append, List.length_replicate]; omega
  · intro j h1 h2
    by_cases hlt : j < res.length
    · rw [List.getElem_append_left hlt]
      have := congrArg (fun l => l[j]?) htake
      simp only [List.getElem?_take, hlt, ↓reduceIte,
        List.getElem?_eq_getElem h1, List.getElem?_eq_getElem hlt, Option.some.injEq] at this
      exact this
    · rw [List.getElem_append_right (by omega), List.getElem_replicate]
      exact hzero j (by omega) (by omega)

/-! ## 3. Loop & Exit Block Lemmas -/

private theorem bigMulPow2_blk3_loop
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ptr : BitVec 64} {n q size : Nat} {R : SepProp}
    (hq : q + size ≤ 40) (hsz_le : size ≤ 40)
    (k : Nat) (hk1 : 1 ≤ k) (hks : k ≤ size)
    (arr : List (BitVec 32)) (harr : arr.length = 40)
    (hcont : ∀ arr' : List (BitVec 32), (harr' : arr'.length = 40) →
      (∀ j (hj : j < k), arr'[q + j]'(by omega) = arr[j]'(by omega)) →
      (∀ j (hj : j < 40), ¬ (q ≤ j ∧ j < q + k) → arr'[j]'(by omega) = arr[j]'(by omega)) →
      ptsTo ptr .full (u32ListBytes arr') ∗ R ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg bigMulPow2_l2 ab post tailPost onExit 6
          [.int .w64 (BitVec.ofNat 64 n), .int .w64 ptr, .int .w64 (BitVec.ofNat 64 q)]) :
    ptsTo ptr .full (u32ListBytes arr) ∗ R ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg bigMulPow2_l2 ab post tailPost onExit 3
        [.int .w64 (BitVec.ofNat 64 n), .int .w64 (BitVec.ofNat 64 size),
         .int .w64 (ptr - 4#64), .int .w64 ((ptr - 4#64) + (BitVec.ofNat 64 q <<< 2)),
         .int .w64 (BitVec.ofNat 64 q - 1#64), .int .w64 (BitVec.ofNat 64 k),
         .int .w64 ptr, .int .w64 (BitVec.ofNat 64 q)] := by
  induction k generalizing arr with
  | zero => omega
  | succ k' ih =>
    refine stepBlk rfl ?_
    v4_skip_pure
    refine wpOps_nil_erased _ _ _ _ _ _ _ ?_; refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _
      (by
        dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, Val.asBool]
        have h : ¬ (0x29#64 ≤ BitVec.ofNat 64 size) := by bv_omega
        exact decide_eq_false h)
      rfl ?_
    v4_norm_args
    refine stepBlk rfl ?_
    v4_skip_pure
    refine wpOps_nil_erased _ _ _ _ _ _ _ ?_; refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _
      (by
        dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, Val.asBool]
        exact decide_eq_false (bv64_q_sub1_add_lt40 (by omega)))
      rfl ?_
    v4_norm_args
    refine stepBlk rfl ?_
    v4_skip_pure
    refine wpOps_load_ptsTo_subslice_erased (base := ptr) (off := 4 * k') (dq := .full)
      (bs := u32ListBytes arr) (F := R)
      (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]; exact bv64_ptr_sub4_shl2)
      (by rw [u32ListBytes_length, harr]; simp [MemW.bytes]; omega)
      (by sep_perm) ?_
    rw [readSlice_u32_limb (by omega), decodeLE_w32_leBytes32]
    v4_skip_pure
    refine wpOps_store_ptsTo_subslice_erased (base := ptr) (off := 4 * (q + k'))
      (bs := u32ListBytes arr) (F := R)
      (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]; exact bv64_ptr_sub4_q_shl2)
      (by rw [u32ListBytes_length, harr]; simp [MemW.bytes]; omega)
      (by sep_perm) ?_
    v4_norm_args; rw [encodeLE_w32_int32, writeSlice_u32_limb (by omega)]
    v4_skip_pure
    have hsub1 : BitVec.ofNat 64 (k' + 1) - 1#64 = BitVec.ofNat 64 k' := by bv_omega
    by_cases hk0 : k' = 0
    · subst hk0
      refine wpOps_nil_erased _ _ _ _ _ _ _ ?_; refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _
        (by
          dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some, Val.asBool]
          rw [hsub1]; decide)
        rfl ?_
      v4_norm_args
      have hlen' : (arr.set (q + 0) (arr[0]'(by omega))).length = 40 := by simp [harr]
      refine hcont (arr.set (q + 0) (arr[0]'(by omega))) hlen' ?_ ?_
      · intro j hj; have hj0 : j = 0 := by omega
        subst hj0; simp [List.getElem_set_self]
      · intro j hj hnot; simp [List.getElem_set_ne (by omega : q ≠ j)]
    · refine wpOps_nil_erased _ _ _ _ _ _ _ ?_; refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _
        (by
          dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some, Val.asBool]
          rw [hsub1]
          simp only [bne_iff_ne, ne_eq]
          intro heq
          have := congrArg BitVec.toNat heq
          simp only [BitVec.toNat_ofNat] at this
          rw [Nat.mod_eq_of_lt (by omega)] at this; omega)
        rfl ?_
      v4_norm_args
      rw [BitVec.zero_or, show BitVec.ofNat 64 (k' + 1) - 1#64 = BitVec.ofNat 64 k' by bv_omega]
      have hlen' : (arr.set (q + k') (arr[k']'(by omega))).length = 40 := by simp [harr]
      refine ih (by omega) (by omega) (arr.set (q + k') (arr[k']'(by omega))) hlen' ?_
      intro arr'' harr'' h1 h2
      refine hcont arr'' harr'' ?_ ?_
      · intro j hj
        by_cases hjk : j < k'
        · rw [h1 j hjk, List.getElem_set_ne (by omega)]
        · have hjeq : j = k' := by omega
          subst j
          rw [h2 (q + k') (by omega) (by omega), List.getElem_set_self]
      · intro j hj hnot
        rw [h2 j hj (by omega), List.getElem_set_ne (by omega)]

private theorem bigMulPow2_blk19_loop
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ptr : BitVec 64} {q r newSize : Nat} {R : SepProp}
    (hr1 : 1 ≤ r) (hr31 : r ≤ 31) (hq : q < 40)
    (k : Nat) (hk1 : 1 ≤ k) (hk : q + 1 + k ≤ 40)
    (preArr arr : List (BitVec 32)) (hpre : preArr.length = 40) (harr : arr.length = 40)
    (hagree : ∀ j (hj : j ≤ q + k), arr[j]'(by omega) = preArr[j]'(by omega))
    (hcont : ∀ arr' : List (BitVec 32), (harr' : arr'.length = 40) →
      (∀ j (hj : j ≤ q), arr'[j]'(by omega) = preArr[j]'(by omega)) →
      (∀ j (_hj1 : q + 1 ≤ j) (hj2 : j ≤ q + k),
        arr'[j]'(by omega) = (preArr[j - 1]'(by omega) >>> (32 - r)) ||| (preArr[j]'(by omega) <<< r)) →
      (∀ j (_hj1 : q + k < j) (hj2 : j < 40), arr'[j]'(by omega) = arr[j]'(by omega)) →
      ptsTo ptr .full (u32ListBytes arr') ∗ R ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg bigMulPow2_l2 ab post tailPost onExit 20
          [.int .w64 (BitVec.ofNat 64 newSize), .int .w64 ptr,
           .int .w64 (BitVec.ofNat 64 q), .int .w64 (BitVec.ofNat 64 r)]) :
    ptsTo ptr .full (u32ListBytes arr) ∗ R ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg bigMulPow2_l2 ab post tailPost onExit 19
        [.int .w64 (BitVec.ofNat 64 newSize), .int .w64 (BitVec.ofNat 64 (q + 1)),
         .int .w64 (BitVec.ofNat 64 (32 - r)),
         .int .w64 (ptr + BitVec.ofNat 64 (4 * (q + k))),
         .int .w64 (ptr + BitVec.ofNat 64 (4 * (q + k))),
         .int .w64 (BitVec.ofNat 64 (q + k - 1)),
         .int .w64 ptr, .int .w64 (BitVec.ofNat 64 q), .int .w64 (BitVec.ofNat 64 r)] := by
  induction k generalizing arr with
  | zero => omega
  | succ k' ih =>
    refine stepBlk rfl ?_
    refine wpOps_load_ptsTo_subslice_erased (base := ptr) (off := 4 * (q + (k' + 1))) (dq := .full)
      (bs := u32ListBytes arr) (F := R)
      (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]; rfl)
      (by rw [u32ListBytes_length, harr]; simp [MemW.bytes]; omega)
      (by sep_perm) ?_
    rw [readSlice_u32_limb (by omega), decodeLE_w32_leBytes32]
    v4_skip_pure
    refine wpOps_load_ptsTo_subslice_erased (base := ptr) (off := 4 * (q + k')) (dq := .full)
      (bs := u32ListBytes arr) (F := R)
      (by
        dsimp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64]
        have h := bv64_ptr_add_m4 (ptr := ptr) (m := q + (k' + 1)) (by omega) (by omega)
        simpa [show q + (k' + 1) - 1 = q + k' by omega] using h)
      (by rw [u32ListBytes_length, harr]; simp [MemW.bytes]; omega)
      (by sep_perm) ?_
    rw [readSlice_u32_limb (by omega), decodeLE_w32_leBytes32]
    v4_skip_pure
    refine wpOps_store_ptsTo_subslice_erased (base := ptr) (off := 4 * (q + (k' + 1)))
      (bs := u32ListBytes arr) (F := R)
      (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64])
      (by rw [u32ListBytes_length, harr]; simp [MemW.bytes]; omega)
      (by sep_perm) ?_
    v4_norm_args; rw [encodeLE_w32_int32, writeSlice_u32_limb (by omega)]
    v4_skip_pure
    have hr_mod : ((BitVec.ofNat 64 r).truncate 32).toNat % 32 = r := by bv_omega
    have hr32_mod : ((BitVec.ofNat 64 (32 - r)).truncate 32).toNat % 32 = 32 - r := by bv_omega
    rw [hr_mod, hr32_mod]
    have hval_eq : (arr[q + k']'(by omega) >>> (32 - r)) ||| (arr[q + (k' + 1)]'(by omega) <<< r) =
        (preArr[q + k']'(by omega) >>> (32 - r)) ||| (preArr[q + (k' + 1)]'(by omega) <<< r) := by
      rw [hagree (q + k') (by omega), hagree (q + (k' + 1)) (by omega)]
    rw [hval_eq]
    let arr1 := arr.set (q + (k' + 1))
      ((preArr[q + k']'(by omega) >>> (32 - r)) ||| (preArr[q + (k' + 1)]'(by omega) <<< r))
    have harr1 : arr1.length = 40 := by simp [arr1, harr]
    by_cases hk0 : k' = 0
    · subst hk0
      refine wpOps_nil_erased _ _ _ _ _ _ _ ?_; refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _
        (by
          dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some, Val.asBool]
          have h : ¬ (BitVec.ofNat 64 (q + 1) < BitVec.ofNat 64 (q + (0 + 1) - 1) + 1#64) := by bv_omega
          exact decide_eq_false h)
        rfl ?_
      v4_norm_args
      refine hcont arr1 harr1 ?_ ?_ ?_
      · intro j hj; simp only [arr1]; rw [List.getElem_set_ne (by omega)]; exact hagree j (by omega)
      · intro j hj1 hj2
        have hjeq : j = q + 1 := by omega
        subst j; simp only [arr1]; rw [List.getElem_set_self]
        rw [getElem_idx_eq preArr (by omega) (by omega) (show q + 0 = q + 1 - 1 by omega)]
      · intro j hj1 hj2; simp only [arr1]; rw [List.getElem_set_ne (by omega)]
    · refine wpOps_nil_erased _ _ _ _ _ _ _ ?_; refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _
        (by
          dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some, Val.asBool]
          have h : BitVec.ofNat 64 (q + 1) < BitVec.ofNat 64 (q + (k' + 1) - 1) + 1#64 := by bv_omega
          exact decide_eq_true h)
        rfl ?_
      v4_norm_args
      have hp_next : ptr + BitVec.ofNat 64 (4 * (q + (k' + 1))) + 0xfffffffffffffffc#64 =
          ptr + BitVec.ofNat 64 (4 * (q + k')) := by
        have h := bv64_ptr_add_m4 (ptr := ptr) (m := q + (k' + 1)) (by omega) (by omega)
        simpa [show q + (k' + 1) - 1 = q + k' by omega] using h
      have hx13_next : BitVec.ofNat 64 (q + (k' + 1) - 1) - 1#64 = BitVec.ofNat 64 (q + k' - 1) := by
        bv_omega
      rw [hp_next, hx13_next]
      refine ih (by omega) (by omega) arr1 harr1 ?_ ?_
      · intro j hj; simp only [arr1]; rw [List.getElem_set_ne (by omega)]; exact hagree j (by omega)
      · intro arr'' harr'' ha1 ha2 ha3
        refine hcont arr'' harr'' ha1 ?_ ?_
        · intro j hj1 hj2
          by_cases hlt : j ≤ q + k'
          · exact ha2 j hj1 hlt
          · have hjeq : j = q + (k' + 1) := by omega
            subst j
            rw [ha3 (q + (k' + 1)) (by omega) (by omega)]
            simp only [arr1]; rw [List.getElem_set_self]
            rw [getElem_idx_eq preArr (by omega) (by omega) (show q + k' = q + (k' + 1) - 1 by omega)]
        · intro j hj1 hj2
          rw [ha3 j (by omega) hj2]
          simp only [arr1]; rw [List.getElem_set_ne (by omega)]

private theorem bigMulPow2_blk16_loop
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    (hSimd : BigMulPow2SimdRel cfg)
    {ptr : BitVec 64} {q r newSize count m' c12 : Nat} {R : SepProp}
    (hr1 : 1 ≤ r) (hr31 : r ≤ 31) (hq : q < 40)
    (iters : Nat) (hi1 : 1 ≤ iters)
    (endIdx : Nat) (hend_lo : q + 1 + 8 * iters ≤ endIdx) (hend_hi : endIdx ≤ 40)
    (preArr arr : List (BitVec 32)) (hpre : preArr.length = 40) (harr : arr.length = 40)
    (hagree : ∀ j (hj : j < endIdx), arr[j]'(by omega) = preArr[j]'(by omega))
    (hcont : ∀ arr' : List (BitVec 32), (harr' : arr'.length = 40) →
      (∀ j (hj : j < endIdx - 8 * iters), arr'[j]'(by omega) = preArr[j]'(by omega)) →
      (∀ j (_hj1 : endIdx - 8 * iters ≤ j) (hj2 : j < endIdx),
        arr'[j]'(by omega) = (preArr[j - 1]'(by omega) >>> (32 - r)) ||| (preArr[j]'(by omega) <<< r)) →
      (∀ j (_hj1 : endIdx ≤ j) (hj2 : j < 40), arr'[j]'(by omega) = arr[j]'(by omega)) →
      ptsTo ptr .full (u32ListBytes arr') ∗ R ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg bigMulPow2_l2 ab post tailPost onExit 17
          [.int .w64 (BitVec.ofNat 64 m'), .int .w64 (BitVec.ofNat 64 newSize),
           .int .w64 (BitVec.ofNat 64 (q + 1)), .int .w64 (BitVec.ofNat 64 (32 - r)),
           .int .w64 (BitVec.ofNat 64 count), .int .w64 (BitVec.ofNat 64 c12),
           .int .w64 ptr, .int .w64 (BitVec.ofNat 64 q), .int .w64 (BitVec.ofNat 64 r)]) :
    let v0 := pack4u32 (BitVec.ofNat 32 r) (BitVec.ofNat 32 r) (BitVec.ofNat 32 r) (BitVec.ofNat 32 r)
    let v1 := pack4u32 (0#32 - BitVec.ofNat 32 (32 - r)) (0#32 - BitVec.ofNat 32 (32 - r))
                       (0#32 - BitVec.ofNat 32 (32 - r)) (0#32 - BitVec.ofNat 32 (32 - r))
    ptsTo ptr .full (u32ListBytes arr) ∗ R ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg bigMulPow2_l2 ab post tailPost onExit 16
        [.int .w64 (BitVec.ofNat 64 m'), .int .w64 (BitVec.ofNat 64 newSize),
         .int .w64 (BitVec.ofNat 64 (q + 1)), .int .w64 (BitVec.ofNat 64 (32 - r)),
         .int .w64 (BitVec.ofNat 64 count), .int .w64 (BitVec.ofNat 64 c12),
         .int .w64 (ptr + BitVec.ofNat 64 (4 * (endIdx - 4))),
         .int .w64 (BitVec.ofNat 64 (8 * iters)),
         .int .w64 ptr, .int .w64 (BitVec.ofNat 64 q), .int .w64 (BitVec.ofNat 64 r),
         .v128 v0, .v128 v1] := by
  induction iters generalizing endIdx arr with
  | zero => omega
  | succ it' ih =>
    dsimp only
    refine stepBlk rfl ?_
    v4_skip_pure
    -- Load q4 at p13 - 0x10 = ptr + 4*(endIdx - 8)
    refine wpOps_load_ptsTo_subslice_erased (base := ptr) (off := 4 * (endIdx - 8)) (dq := .full)
      (bs := u32ListBytes arr) (F := R)
      (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]; exact bv64_ptr_sub16 (by omega) (by omega))
      (by rw [u32ListBytes_length, harr]; simp [MemW.bytes]; omega)
      (by sep_perm) ?_
    rw [readSlice_u32_4limbs (by omega), decodeLE_w128_u32_4limbs]
    v4_skip_pure
    -- Load q2 at (p13 - 0x10) + 0x10 = ptr + 4*(endIdx - 4)
    refine wpOps_load_ptsTo_subslice_erased (base := ptr) (off := 4 * (endIdx - 4)) (dq := .full)
      (bs := u32ListBytes arr) (F := R)
      (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]; bv_omega)
      (by rw [u32ListBytes_length, harr]; simp [MemW.bytes]; omega)
      (by sep_perm) ?_
    rw [readSlice_u32_4limbs (by omega), decodeLE_w128_u32_4limbs]
    v4_skip_pure
    -- Load q3 at p13 - 4 = ptr + 4*(endIdx - 5)
    refine wpOps_load_ptsTo_subslice_erased (base := ptr) (off := 4 * (endIdx - 5)) (dq := .full)
      (bs := u32ListBytes arr) (F := R)
      (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]; exact bv64_ptr_sub4_e (by omega) (by omega))
      (by rw [u32ListBytes_length, harr]; simp [MemW.bytes]; omega)
      (by sep_perm) ?_
    rw [readSlice_u32_4limbs (by omega), decodeLE_w128_u32_4limbs]
    v4_skip_pure
    -- Load q5 at p13 - 0x14 = ptr + 4*(endIdx - 9)
    refine wpOps_load_ptsTo_subslice_erased (base := ptr) (off := 4 * (endIdx - 9)) (dq := .full)
      (bs := u32ListBytes arr) (F := R)
      (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]; exact bv64_ptr_sub20 (by omega) (by omega))
      (by rw [u32ListBytes_length, harr]; simp [MemW.bytes]; omega)
      (by sep_perm) ?_
    rw [readSlice_u32_4limbs (by omega), decodeLE_w128_u32_4limbs]
    -- 4 x ushl + 2 x orr
    refine wpOps_isaRaw_v128_step rawTable_968
      (fun outs h => by
        dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some] at h
        exact hSimd.ushl_neg _ _ _ _ r hr1 hr31 outs h) ?_
    refine wpOps_isaRaw_v128_step rawTable_968
      (fun outs h => by
        dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some] at h
        exact hSimd.ushl_pos _ _ _ _ r hr1 hr31 outs h) ?_
    refine wpOps_isaRaw_v128_step rawTable_968
      (fun outs h => by
        dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some] at h
        exact hSimd.ushl_neg _ _ _ _ r hr1 hr31 outs h) ?_
    refine wpOps_isaRaw_v128_step rawTable_968
      (fun outs h => by
        dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some] at h
        exact hSimd.ushl_pos _ _ _ _ r hr1 hr31 outs h) ?_
    refine wpOps_isaRaw_v128_step rawTable_835
      (fun outs h => by
        dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some] at h
        exact hSimd.orr _ _ outs h) ?_
    rw [pack4u32_orr]
    refine wpOps_isaRaw_v128_step rawTable_835
      (fun outs h => by
        dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some] at h
        exact hSimd.orr _ _ outs h) ?_
    rw [pack4u32_orr]
    v4_skip_pure
    -- Store low 4 limbs at p13 - 0x10 = ptr + 4*(endIdx - 8)
    refine wpOps_store_ptsTo_subslice_erased (base := ptr) (off := 4 * (endIdx - 8))
      (bs := u32ListBytes arr) (F := R)
      (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]; exact bv64_ptr_sub16 (by omega) (by omega))
      (by rw [u32ListBytes_length, harr]; simp [MemW.bytes]; omega)
      (by sep_perm) ?_
    v4_norm_args; rw [encodeLE_w128_v128, writeSlice_u32_4limbs (by omega)]
    let arrMid := arr.take (endIdx - 8) ++
      [(arr[endIdx - 9]'(by omega) >>> (32 - r)) ||| (arr[endIdx - 8]'(by omega) <<< r),
       (arr[endIdx - 9 + 1]'(by omega) >>> (32 - r)) ||| (arr[endIdx - 8 + 1]'(by omega) <<< r),
       (arr[endIdx - 9 + 2]'(by omega) >>> (32 - r)) ||| (arr[endIdx - 8 + 2]'(by omega) <<< r),
       (arr[endIdx - 9 + 3]'(by omega) >>> (32 - r)) ||| (arr[endIdx - 8 + 3]'(by omega) <<< r)] ++
      arr.drop (endIdx - 8 + 4)
    have harrMid : arrMid.length = 40 := by
      simp [arrMid, List.length_take, List.length_drop, harr]; omega
    v4_skip_pure
    -- Store high 4 limbs at (p13 - 0x10) + 0x10 = ptr + 4*(endIdx - 4)
    refine wpOps_store_ptsTo_subslice_erased (base := ptr) (off := 4 * (endIdx - 4))
      (bs := u32ListBytes arrMid) (F := R)
      (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]; bv_omega)
      (by rw [u32ListBytes_length, harrMid]; simp [MemW.bytes]; omega)
      (by sep_perm) ?_
    v4_norm_args; rw [encodeLE_w128_v128, writeSlice_u32_4limbs (by omega)]
    have hupd : ∃ (arrOut : List (BitVec 32)) (hnew_len : arrOut.length = 40),
        arrOut = arrMid.take (endIdx - 4) ++
          [(arr[endIdx - 5]'(by omega) >>> (32 - r)) ||| (arr[endIdx - 4]'(by omega) <<< r),
           (arr[endIdx - 5 + 1]'(by omega) >>> (32 - r)) ||| (arr[endIdx - 4 + 1]'(by omega) <<< r),
           (arr[endIdx - 5 + 2]'(by omega) >>> (32 - r)) ||| (arr[endIdx - 4 + 2]'(by omega) <<< r),
           (arr[endIdx - 5 + 3]'(by omega) >>> (32 - r)) ||| (arr[endIdx - 4 + 3]'(by omega) <<< r)] ++
          arrMid.drop (endIdx - 4 + 4) ∧
        (∀ j (hj : j < endIdx - 8), arrOut[j]'(by omega) = preArr[j]'(by omega)) ∧
        (∀ j (_hj1 : endIdx - 8 ≤ j) (hj2 : j < endIdx),
          arrOut[j]'(by omega) = (preArr[j - 1]'(by omega) >>> (32 - r)) ||| (preArr[j]'(by omega) <<< r)) ∧
        (∀ j (_hj1 : endIdx ≤ j) (hj2 : j < 40), arrOut[j]'(by omega) = arr[j]'(by omega)) := by
      let hi4 : List (BitVec 32) :=
        [(arr[endIdx - 5]'(by omega) >>> (32 - r)) ||| (arr[endIdx - 4]'(by omega) <<< r),
         (arr[endIdx - 5 + 1]'(by omega) >>> (32 - r)) ||| (arr[endIdx - 4 + 1]'(by omega) <<< r),
         (arr[endIdx - 5 + 2]'(by omega) >>> (32 - r)) ||| (arr[endIdx - 4 + 2]'(by omega) <<< r),
         (arr[endIdx - 5 + 3]'(by omega) >>> (32 - r)) ||| (arr[endIdx - 4 + 3]'(by omega) <<< r)]
      refine ⟨arrMid.take (endIdx - 4) ++ hi4 ++ arrMid.drop (endIdx - 4 + 4), ?_, rfl, ?_, ?_, ?_⟩
      · simp [hi4, List.length_take, List.length_drop, harrMid]; omega
      · intro j hj
        have h1 : (arrMid.take (endIdx - 4) ++ hi4 ++ arrMid.drop (endIdx - 4 + 4))[j]'(by simp [hi4, List.length_take, List.length_drop, harrMid]; omega) = arrMid[j]'(by omega) := by
          rw [List.getElem_append_left (by simp [List.length_take, harrMid]; omega),
              List.getElem_append_left (by simp [List.length_take, harrMid]; omega),
              List.getElem_take]
        have h2 : arrMid[j]'(by omega) = arr[j]'(by omega) := by
          simp only [arrMid]
          rw [List.getElem_append_left (by simp [List.length_take, harr]; omega),
              List.getElem_append_left (by simp [List.length_take, harr]; omega),
              List.getElem_take]
        rw [h1, h2, hagree j (by omega)]
      · intro j hj1 hj2
        by_cases hlo : j < endIdx - 4
        · have h1 : (arrMid.take (endIdx - 4) ++ hi4 ++ arrMid.drop (endIdx - 4 + 4))[j]'(by simp [hi4, List.length_take, List.length_drop, harrMid]; omega) = arrMid[j]'(by omega) := by
            rw [List.getElem_append_left (by simp [List.length_take, harrMid]; omega),
                List.getElem_append_left (by simp [List.length_take, harrMid]; omega),
                List.getElem_take]
          rw [h1]
          have htk_l : (arr.take (endIdx - 8)).length = endIdx - 8 := by simp [List.length_take, harr]; omega
          simp only [arrMid]
          rw [List.getElem_append_left (by simp [htk_l]; omega), List.getElem_append_right (by omega)]
          have hidx : j - (arr.take (endIdx - 8)).length = j - (endIdx - 8) := by rw [htk_l]
          rcases (show j - (endIdx - 8) = 0 ∨ j - (endIdx - 8) = 1 ∨ j - (endIdx - 8) = 2 ∨ j - (endIdx - 8) = 3 by omega) with h | h | h | h
          all_goals
            simp only [hidx, h, List.getElem_cons_zero, List.getElem_cons_succ]
            rw [hagree _ (by omega), hagree _ (by omega)]
            congr 1
            · exact congrArg (fun x : BitVec 32 => x >>> (32 - r)) (getElem_idx_eq _ _ _ (by omega))
            · exact congrArg (fun x : BitVec 32 => x <<< r) (getElem_idx_eq _ _ _ (by omega))
        · have htk_l : (arrMid.take (endIdx - 4)).length = endIdx - 4 := by simp [List.length_take, harrMid]; omega
          rw [List.getElem_append_left (by simp [hi4, htk_l]; omega), List.getElem_append_right (by omega)]
          have hidx : j - (arrMid.take (endIdx - 4)).length = j - (endIdx - 4) := by rw [htk_l]
          rcases (show j - (endIdx - 4) = 0 ∨ j - (endIdx - 4) = 1 ∨ j - (endIdx - 4) = 2 ∨ j - (endIdx - 4) = 3 by omega) with h | h | h | h
          all_goals
            simp only [hi4, hidx, h, List.getElem_cons_zero, List.getElem_cons_succ]
            rw [hagree _ (by omega), hagree _ (by omega)]
            congr 1
            · exact congrArg (fun x : BitVec 32 => x >>> (32 - r)) (getElem_idx_eq _ _ _ (by omega))
            · exact congrArg (fun x : BitVec 32 => x <<< r) (getElem_idx_eq _ _ _ (by omega))
      · intro j hj1 hj2
        have htk_l : (arrMid.take (endIdx - 4)).length = endIdx - 4 := by simp [List.length_take, harrMid]; omega
        have h1 : (arrMid.take (endIdx - 4) ++ hi4 ++ arrMid.drop (endIdx - 4 + 4))[j]'(by simp [hi4, List.length_take, List.length_drop, harrMid]; omega) = arrMid[j]'(by omega) := by
          rw [List.getElem_append_right (by simp [hi4, htk_l]; omega), List.getElem_drop]
          exact getElem_idx_eq _ _ _ (by simp [hi4, htk_l]; omega)
        rw [h1]
        have htk_l0 : (arr.take (endIdx - 8)).length = endIdx - 8 := by simp [List.length_take, harr]; omega
        simp only [arrMid]
        rw [List.getElem_append_right (by simp [htk_l0]; omega), List.getElem_drop]
        exact getElem_idx_eq _ _ _ (by simp [htk_l0]; omega)
    rcases hupd with ⟨arrOut, hnew_len, harrOut_eq, hnew_lt, hnew_mid, hnew_ge⟩
    rw [← harrOut_eq]
    clear arrMid harrMid harrOut_eq
    refine wpOps_cons_pure_erased _ _ _ _ _ _ _ _ _ _ ?_
    refine wpOps_cons_pure_erased _ _ _ _ _ _ _ _ _ _ ?_
    refine wpOps_cons_pure_erased _ _ _ _ _ _ _ _ _ _ ?_
    refine wpOps_cons_pure_erased _ _ _ _ _ _ _ _ _ _ ?_
    refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
    have hsub8 : BitVec.ofNat 64 (8 * (it' + 1)) - 0x8#64 = BitVec.ofNat 64 (8 * it') := by bv_omega
    by_cases hit0 : it' = 0
    · refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _
        (by
          dsimp only [evalCorePureOp, evalBinOp, evalCmpPred, argAt, envGetList, envGet,
            List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some, val_asInt_w64, val_asBool_bool, ↓reduceDIte]
          rw [hsub8, hit0]; decide)
        rfl ?_
      dsimp only [evalCorePureOp, evalBinOp, evalCmpPred, argAt, envGetList, envGet,
        List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, val_asInt_w64, ↓reduceDIte]
      exact hcont arrOut hnew_len (fun j hj => hnew_lt j (by omega))
        (fun j hj1 hj2 => hnew_mid j (by omega) hj2) hnew_ge
    · refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _
        (by
          dsimp only [evalCorePureOp, evalBinOp, evalCmpPred, argAt, envGetList, envGet,
            List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some, val_asInt_w64, val_asBool_bool, ↓reduceDIte]
          rw [hsub8]
          simp only [bne_iff_ne, ne_eq]
          intro heq
          have := congrArg BitVec.toNat heq
          simp only [BitVec.toNat_ofNat] at this
          rw [Nat.mod_eq_of_lt (by omega)] at this; omega)
        rfl ?_
      dsimp only [evalCorePureOp, evalBinOp, evalCmpPred, argAt, envGetList, envGet,
        List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, val_asInt_w64, ↓reduceDIte]
      rw [hsub8, bv64_ptr_sub32 (by omega) (by omega)]
      refine ih (by omega) (endIdx - 8) (by omega) (by omega) arrOut hnew_len hnew_lt ?_
      intro arr'' harr'' ha1 ha2 ha3
      refine hcont arr'' harr'' ?_ ?_ ?_
      · intro j hj; exact ha1 j (by omega)
      · intro j hj1 hj2
        by_cases hjm : j < endIdx - 8
        · exact ha2 j (by omega) hjm
        · rw [ha3 j (by omega) (by omega)]
          exact hnew_mid j (by omega) hj2
      · intro j hj1 hj2
        rw [ha3 j (by omega) hj2]
        exact hnew_ge j hj1 hj2

/-! ## 4. Main V4 WP Theorem for `bigMulPow2_l2` -/

private theorem bigMulPow2_blk21_wp
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ptr : BitVec 64} {ds : List (BitVec 32)} {n resLen : Nat}
    {arr : List (BitVec 32)} (harr : arr.length = 40)
    (hresLen : resLen = (bigMulPow2Limbs ds n).length)
    (htake : arr.take (bigMulPow2Limbs ds n).length = bigMulPow2Limbs ds n)
    (hzero : ∀ j, (bigMulPow2Limbs ds n).length ≤ j → (hj2 : j < 40) → arr[j]'(by omega) = 0#32)
    (hPost :
      ptsTo ptr .full (u32ListBytes (bigMulPow2Limbs ds n ++ List.replicate (40 - (bigMulPow2Limbs ds n).length) 0#32)) ∗
      ptsToU64 (ptr + 0xa0#64) .full (BitVec.ofNat 64 (bigMulPow2Limbs ds n).length) ⊢
        post [.int .w64 ptr]) :
    ptsTo ptr .full (u32ListBytes arr) ∗
    ptsToU64 (ptr + 0xa0#64) .full (BitVec.ofNat 64 ds.length) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg bigMulPow2_l2 ab post tailPost onExit 21
        [.int .w64 (BitVec.ofNat 64 resLen), .int .w64 ptr] := by
  refine stepBlk rfl ?_
  v4_skip_pure
  refine wpOps_store_ptsTo_erased (addr := ptr + 0xa0#64)
    (oldBs := Arm64.leBytes64 (BitVec.ofNat 64 ds.length))
    (F := ptsTo ptr .full (u32ListBytes arr))
    (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64])
    (by simp [Arm64.leBytes64, MemW.bytes])
    (by unfold ptsToU64; sep_perm) ?_
  v4_norm_args
  rw [encodeLE_w64_int64, BitVec.zero_or, hresLen]
  refine wpOps_nil_erased _ _ _ _ _ _ _ ?_; refine wpTerm_ret_erased _ _ _ _ _ _ _ _ ?_
  v4_norm_args
  rw [BitVec.zero_or]
  have hsplit : arr = bigMulPow2Limbs ds n ++ List.replicate (40 - (bigMulPow2Limbs ds n).length) 0#32 :=
    arr_eq_append_replicate_zero harr htake hzero
  rw [hsplit]
  exact Entails.trans (by unfold ptsToU64; sep_perm) hPost

private theorem bigMulPow2_blk20_wp
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ptr : BitVec 64} {ds : List (BitVec 32)} {n : Nat}
    (hds_empty : ds ≠ [])
    (hq_ds_le : n / 32 + ds.length ≤ 40)
    (hr0 : n % 32 ≠ 0)
    (hfit : bigVal ds * 2 ^ n < 2 ^ 1280)
    {arr2 arr4 : List (BitVec 32)} (harr2 : arr2.length = 40) (harr4 : arr4.length = 40)
    (h2_lo : ∀ j (hj : j < n / 32), arr2[j]'(by omega) = 0#32)
    (h2_mid : ∀ j (hj : j < ds.length), arr2[n / 32 + j]'(by omega) = ds[j]'hj)
    (h4_lo : ∀ j (hj : j ≤ n / 32),
      arr4[j]'(by cases ds with | nil => exact absurd rfl hds_empty | cons _ _ => simp at hq_ds_le; omega) =
      arr2[j]'(by cases ds with | nil => exact absurd rfl hds_empty | cons _ _ => simp at hq_ds_le; omega))
    (h4_mid : ∀ j (_hj1 : n / 32 + 1 ≤ j) (hj2 : j < n / 32 + ds.length),
      arr4[j]'(by omega) = (arr2[j - 1]'(by omega) >>> (32 - n % 32)) ||| (arr2[j]'(by omega) <<< (n % 32)))
    (h4_carry : ∀ (hcne : ds.getLast hds_empty >>> (32 - n % 32) ≠ 0#32),
      arr4[n / 32 + ds.length]'(by
        have hle := bigMulPow2Limbs_len_le hds_empty hq_ds_le hfit
        unfold bigMulPow2Limbs at hle
        have hempty : ds.isEmpty = false := by
          cases ds with | nil => exact absurd rfl hds_empty | cons _ _ => rfl
        simp only [hempty, Bool.false_eq_true, ↓reduceIte, hr0, List.length_append,
          List.length_replicate, bigShiftBitsStep_length (n % 32) 0#32 ds hds_empty, hcne] at hle
        omega) = ds.getLast hds_empty >>> (32 - n % 32))
    (h4_hi : ∀ j (_hj1 : (bigMulPow2Limbs ds n).length ≤ j) (hj2 : j < 40),
      arr4[j]'(by omega) = 0#32)
    (hPost :
      ptsTo ptr .full (u32ListBytes (bigMulPow2Limbs ds n ++ List.replicate (40 - (bigMulPow2Limbs ds n).length) 0#32)) ∗
      ptsToU64 (ptr + 0xa0#64) .full (BitVec.ofNat 64 (bigMulPow2Limbs ds n).length) ⊢
        post [.int .w64 ptr]) :
    ptsTo ptr .full (u32ListBytes arr4) ∗
    ptsToU64 (ptr + 0xa0#64) .full (BitVec.ofNat 64 ds.length) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg bigMulPow2_l2 ab post tailPost onExit 20
        [.int .w64 (BitVec.ofNat 64 (bigMulPow2Limbs ds n).length),
         .int .w64 ptr, .int .w64 (BitVec.ofNat 64 (n / 32)), .int .w64 (BitVec.ofNat 64 (n % 32))] := by
  have hds_pos : 1 ≤ ds.length := by
    cases ds with | nil => exact absurd rfl hds_empty | cons _ _ => simp
  have hres_eq : bigMulPow2Limbs ds n = List.replicate (n / 32) 0#32 ++ bigShiftBitsStep (n % 32) 0#32 ds := by
    unfold bigMulPow2Limbs
    have hempty : ds.isEmpty = false := by
      cases ds with | nil => exact absurd rfl hds_empty | cons _ _ => rfl
    simp [hempty, hr0]
  have hres_le : (bigMulPow2Limbs ds n).length ≤ 40 :=
    bigMulPow2Limbs_len_le hds_empty hq_ds_le hfit
  have hq_lt : n / 32 < 40 := by omega
  refine stepBlk rfl ?_
  v4_skip_pure
  refine wpOps_load_ptsTo_subslice_erased (base := ptr) (off := 4 * (n / 32)) (dq := .full)
    (bs := u32ListBytes arr4)
    (F := ptsToU64 (ptr + 0xa0#64) .full (BitVec.ofNat 64 ds.length))
    (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]; bv_omega)
    (by rw [u32ListBytes_length, harr4]; simp [MemW.bytes]; omega)
    (by sep_perm) ?_
  rw [readSlice_u32_limb (by omega), decodeLE_w32_leBytes32]
  v4_skip_pure
  refine wpOps_store_ptsTo_subslice_erased (base := ptr) (off := 4 * (n / 32))
    (bs := u32ListBytes arr4)
    (F := ptsToU64 (ptr + 0xa0#64) .full (BitVec.ofNat 64 ds.length))
    (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]; bv_omega)
    (by rw [u32ListBytes_length, harr4]; simp [MemW.bytes]; omega)
    (by sep_perm) ?_
  v4_norm_args; rw [encodeLE_w32_int32, writeSlice_u32_limb (by omega)]
  have hr_mod : ((BitVec.ofNat 64 (n % 32)).truncate 32).toNat % 32 = n % 32 := by bv_omega
  rw [hr_mod]
  v4_skip_pure
  refine wpOps_store_ptsTo_erased (addr := ptr + 0xa0#64)
    (oldBs := Arm64.leBytes64 (BitVec.ofNat 64 ds.length))
    (F := ptsTo ptr .full (u32ListBytes (arr4.set (n / 32) (arr4[n / 32]'(by omega) <<< (n % 32)))))
    (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64])
    (by simp [Arm64.leBytes64, MemW.bytes])
    (by unfold ptsToU64; sep_perm) ?_
  v4_norm_args; rw [encodeLE_w64_int64]
  refine wpOps_nil_erased _ _ _ _ _ _ _ ?_; refine wpTerm_ret_erased _ _ _ _ _ _ _ _ ?_
  v4_norm_args
  rw [BitVec.zero_or]
  let arrF := arr4.set (n / 32) (arr4[n / 32]'(by omega) <<< (n % 32))
  have harrF : arrF.length = 40 := by simp [arrF, harr4]
  have htakeF : arrF.take (bigMulPow2Limbs ds n).length = bigMulPow2Limbs ds n := by
    rw [hres_eq]
    apply List.ext_getElem
    · simp [List.length_take, harrF, List.length_append, List.length_replicate,
        bigShiftBitsStep_length (n % 32) 0#32 ds hds_empty]
      rw [hres_eq, List.length_append, List.length_replicate,
          bigShiftBitsStep_length (n % 32) 0#32 ds hds_empty] at hres_le
      omega
    · intro j h1 h2
      rw [List.getElem_take]
      by_cases hjq : j < n / 32
      · rw [List.getElem_append_left (by simp [hjq]), List.getElem_replicate]
        simp only [arrF]; rw [List.getElem_set_ne (by omega), h4_lo j (by omega)]
        exact h2_lo j hjq
      · rw [List.getElem_append_right (by simp; omega)]
        have hj_sh : j - n / 32 < (bigShiftBitsStep (n % 32) 0#32 ds).length := by
          simp [List.length_append, List.length_replicate] at h2; omega
        have hge := bigShiftBitsStep_getElem (n % 32) 0#32 ds hds_empty (j - n / 32) hj_sh
        have hsh_eq : (bigShiftBitsStep (n % 32) 0#32 ds)[j - (List.replicate (n / 32) 0#32).length]'(by simpa using hj_sh) =
            (bigShiftBitsStep (n % 32) 0#32 ds)[j - n / 32]'hj_sh :=
          getElem_idx_eq _ _ _ (by simp)
        rw [hsh_eq, hge]
        by_cases hj0 : j = n / 32
        · subst hj0
          simp only [Nat.sub_self, ↓reduceDIte, arrF, List.getElem_set_self, BitVec.or_zero]
          rw [h4_lo (n / 32) (Nat.le_refl _)]
          have h0 := h2_mid 0 (by omega)
          simpa using congrArg (fun x : BitVec 32 => x <<< (n % 32)) h0
        · by_cases hlt : j < n / 32 + ds.length
          · simp only [show j - n / 32 ≠ 0 by omega, ↓reduceDIte, show j - n / 32 < ds.length by omega, arrF]
            rw [List.getElem_set_ne (by omega), h4_mid j (by omega) hlt, BitVec.or_comm]
            congr 1
            · have hm := h2_mid (j - n / 32) (by omega)
              simpa [show n / 32 + (j - n / 32) = j by omega] using congrArg (fun x : BitVec 32 => x <<< (n % 32)) hm
            · have hm := h2_mid (j - n / 32 - 1) (by omega)
              simpa [show n / 32 + (j - n / 32 - 1) = j - 1 by omega] using congrArg (fun x : BitVec 32 => x >>> (32 - n % 32)) hm
          · simp only [show j - n / 32 ≠ 0 by omega, ↓reduceDIte, show ¬ (j - n / 32 < ds.length) by omega, arrF]
            rw [List.getElem_set_ne (by omega)]
            have hjeq : j = n / 32 + ds.length := by
              rw [bigShiftBitsStep_length (n % 32) 0#32 ds hds_empty] at hj_sh
              by_cases hc : ds.getLast hds_empty >>> (32 - n % 32) = 0#32 <;> simp [hc] at hj_sh <;> omega
            subst hjeq
            have hcne : ds.getLast hds_empty >>> (32 - n % 32) ≠ 0#32 := by
              rw [bigShiftBitsStep_length (n % 32) 0#32 ds hds_empty] at hj_sh
              intro hc; simp [hc] at hj_sh
            exact h4_carry hcne
  have hzeroF : ∀ j, (bigMulPow2Limbs ds n).length ≤ j → (hj2 : j < 40) → arrF[j]'(by omega) = 0#32 := by
    intro j hj1 hj2
    have hq_le_len : n / 32 < (bigMulPow2Limbs ds n).length := by
      rw [hres_eq, List.length_append, List.length_replicate,
          bigShiftBitsStep_length (n % 32) 0#32 ds hds_empty]; omega
    simp only [arrF]
    rw [List.getElem_set_ne (by omega)]
    exact h4_hi j hj1 hj2
  have hsplit : arrF = bigMulPow2Limbs ds n ++ List.replicate (40 - (bigMulPow2Limbs ds n).length) 0#32 :=
    arr_eq_append_replicate_zero harrF htakeF hzeroF
  change ptsTo ptr .full (u32ListBytes arrF) ∗
    ptsTo (ptr + 0xa0#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 (bigMulPow2Limbs ds n).length)) ⊢
    post [.int .w64 ptr]
  rw [hsplit]
  exact Entails.trans (by unfold ptsToU64; sep_perm) hPost

private theorem bigMulPow2_blk13_wp
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    (hSimd : BigMulPow2SimdRel cfg)
    {ptr : BitVec 64} {ds : List (BitVec 32)} {n : Nat}
    (hds_empty : ds ≠ [])
    (hq_ds_le : n / 32 + ds.length ≤ 40)
    (hr0 : n % 32 ≠ 0)
    (hfit : bigVal ds * 2 ^ n < 2 ^ 1280)
    {arr2 arr3 : List (BitVec 32)} (harr2 : arr2.length = 40) (harr3 : arr3.length = 40)
    (h2_lo : ∀ j (hj : j < n / 32), arr2[j]'(by omega) = 0#32)
    (h2_mid : ∀ j (hj : j < ds.length), arr2[n / 32 + j]'(by omega) = ds[j]'hj)
    (h3_lt : ∀ j (hj : j < n / 32 + ds.length), arr3[j]'(by omega) = arr2[j]'(by omega))
    (h3_carry : ∀ (hcne : ds.getLast hds_empty >>> (32 - n % 32) ≠ 0#32),
      arr3[n / 32 + ds.length]'(by
        have hle := bigMulPow2Limbs_len_le hds_empty hq_ds_le hfit
        unfold bigMulPow2Limbs at hle
        have hempty : ds.isEmpty = false := by
          cases ds with | nil => exact absurd rfl hds_empty | cons _ _ => rfl
        simp only [hempty, Bool.false_eq_true, ↓reduceIte, hr0, List.length_append,
          List.length_replicate, bigShiftBitsStep_length (n % 32) 0#32 ds hds_empty, hcne] at hle
        omega) = ds.getLast hds_empty >>> (32 - n % 32))
    (h3_hi : ∀ j (_hj1 : (bigMulPow2Limbs ds n).length ≤ j) (hj2 : j < 40),
      arr3[j]'(by omega) = 0#32)
    (hPost :
      ptsTo ptr .full (u32ListBytes (bigMulPow2Limbs ds n ++ List.replicate (40 - (bigMulPow2Limbs ds n).length) 0#32)) ∗
      ptsToU64 (ptr + 0xa0#64) .full (BitVec.ofNat 64 (bigMulPow2Limbs ds n).length) ⊢
        post [.int .w64 ptr]) :
    ptsTo ptr .full (u32ListBytes arr3) ∗
    ptsToU64 (ptr + 0xa0#64) .full (BitVec.ofNat 64 ds.length) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg bigMulPow2_l2 ab post tailPost onExit 13
        [.int .w64 (BitVec.ofNat 64 (n / 32 + ds.length)),
         .int .w64 (BitVec.ofNat 64 (bigMulPow2Limbs ds n).length),
         .int .w64 (BitVec.ofNat 64 ds.length),
         .int .w64 ptr, .int .w64 (BitVec.ofNat 64 (n / 32)), .int .w64 (BitVec.ofNat 64 (n % 32))] := by
  have hds_pos : 1 ≤ ds.length := by
    cases ds with | nil => exact absurd rfl hds_empty | cons _ _ => simp
  have hr1 : 1 ≤ n % 32 := by omega
  have hr31 : n % 32 ≤ 31 := by omega
  have hres_le : (bigMulPow2Limbs ds n).length ≤ 40 :=
    bigMulPow2Limbs_len_le hds_empty hq_ds_le hfit
  have hlen_ge : n / 32 + ds.length ≤ (bigMulPow2Limbs ds n).length := by
    unfold bigMulPow2Limbs
    have hempty : ds.isEmpty = false := by
      cases ds with | nil => exact absurd rfl hds_empty | cons _ _ => rfl
    simp only [hempty, Bool.false_eq_true, ↓reduceIte, hr0, List.length_append,
      List.length_replicate, bigShiftBitsStep_length (n % 32) 0#32 ds hds_empty]
    omega
  refine stepBlk rfl ?_
  v4_skip_pure
  have hq1_eq : BitVec.ofNat 64 (n / 32) + 1#64 = BitVec.ofNat 64 (n / 32 + 1) := by bv_omega
  rw [hq1_eq]
  by_cases hlen1 : ds.length = 1
  · refine wpOps_nil_erased _ _ _ _ _ _ _ ?_; refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _
      (by
        dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, Val.asBool]
        have h : BitVec.ofNat 64 (n / 32 + ds.length) ≤ BitVec.ofNat 64 (n / 32 + 1) := by bv_omega
        exact decide_eq_true h)
      rfl ?_
    v4_norm_args
    exact bigMulPow2_blk20_wp hds_empty hq_ds_le hr0 hfit harr2 harr3 h2_lo h2_mid
      (fun j hj => h3_lt j (by omega)) (fun j hj1 hj2 => by omega) h3_carry h3_hi hPost
  · have hlen2 : 2 ≤ ds.length := by omega
    refine wpOps_nil_erased _ _ _ _ _ _ _ ?_; refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _
      (by
        dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, Val.asBool]
        have h : ¬ (BitVec.ofNat 64 (n / 32 + ds.length) ≤ BitVec.ofNat 64 (n / 32 + 1)) := by bv_omega
        exact decide_eq_false h)
      rfl ?_
    v4_norm_args
    -- Block 14
    refine stepBlk rfl ?_
    v4_skip_pure
    rw [bv32_32_sub_r_zext hr1 hr31,
        show BitVec.ofNat 64 ds.length - 1#64 = BitVec.ofNat 64 (ds.length - 1) by bv_omega]
    have hblk18 : ∀ (mCur : Nat) (hmCur_lo : n / 32 + 2 ≤ mCur) (hmCur_hi : mCur ≤ n / 32 + ds.length)
        (arrS : List (BitVec 32)) (harrS : arrS.length = 40),
        (∀ j (hj : j < mCur), arrS[j]'(by omega) = arr2[j]'(by omega)) →
        (∀ j (_hj1 : mCur ≤ j) (hj2 : j < n / 32 + ds.length),
          arrS[j]'(by omega) = (arr2[j - 1]'(by omega) >>> (32 - n % 32)) ||| (arr2[j]'(by omega) <<< (n % 32))) →
        (∀ (hcne : ds.getLast hds_empty >>> (32 - n % 32) ≠ 0#32),
          arrS[n / 32 + ds.length]'(by
            unfold bigMulPow2Limbs at hres_le
            have hempty : ds.isEmpty = false := by
              cases ds with | nil => exact absurd rfl hds_empty | cons _ _ => rfl
            simp only [hempty, Bool.false_eq_true, ↓reduceIte, hr0, List.length_append,
              List.length_replicate, bigShiftBitsStep_length (n % 32) 0#32 ds hds_empty, hcne] at hres_le
            omega) = ds.getLast hds_empty >>> (32 - n % 32)) →
        (∀ j (_hj1 : (bigMulPow2Limbs ds n).length ≤ j) (hj2 : j < 40),
          arrS[j]'(by omega) = 0#32) →
        ptsTo ptr .full (u32ListBytes arrS) ∗
        ptsToU64 (ptr + 0xa0#64) .full (BitVec.ofNat 64 ds.length) ⊢
          wpBlockTerm arm64V4Arch .erased envCtx cfg bigMulPow2_l2 ab post tailPost onExit 18
            [.int .w64 (BitVec.ofNat 64 mCur),
             .int .w64 (BitVec.ofNat 64 (bigMulPow2Limbs ds n).length),
             .int .w64 (BitVec.ofNat 64 (n / 32 + 1)),
             .int .w64 (BitVec.ofNat 64 (32 - n % 32)),
             .int .w64 ptr, .int .w64 (BitVec.ofNat 64 (n / 32)), .int .w64 (BitVec.ofNat 64 (n % 32))] := by
      intro mCur hmCur_lo hmCur_hi arrS harrS hS_lt hS_hi hS_carry hS_zero
      refine stepBlk rfl ?_
      v4_skip_pure
      refine wpOps_nil_erased _ _ _ _ _ _ _ ?_; refine wpTerm_br_eval_erased _ _ _ _ _ _ _ _ _ _ rfl ?_
      v4_norm_args
      let k := mCur - (n / 32 + 1)
      have hk1 : 1 ≤ k := by omega
      have hk_le : n / 32 + 1 + k ≤ 40 := by omega
      have hp11 : ptr + (BitVec.ofNat 64 mCur <<< 2) - 4#64 = ptr + BitVec.ofNat 64 (4 * (n / 32 + k)) := by
        have h := bv64_ptr_shl2_sub4 (ptr := ptr) (m := mCur) (by omega) (by omega)
        simpa [show mCur - 1 = n / 32 + k by omega] using h
      have hx13 : BitVec.ofNat 64 mCur - 2#64 = BitVec.ofNat 64 (n / 32 + k - 1) := by bv_omega
      rw [hp11, hx13]
      refine bigMulPow2_blk19_loop (R := ptsToU64 (ptr + 0xa0#64) .full (BitVec.ofNat 64 ds.length))
        hr1 hr31 (by omega) k hk1 hk_le arr2 arrS harr2 harrS
        (fun j hj => hS_lt j (by omega)) ?_
      intro arr' harr' ha_lo ha_mid ha_hi
      refine bigMulPow2_blk20_wp hds_empty hq_ds_le hr0 hfit harr2 harr' h2_lo h2_mid ha_lo ?_ ?_ ?_ hPost
      · intro j hj1 hj2
        by_cases hjm : j ≤ n / 32 + k
        · exact ha_mid j hj1 hjm
        · rw [ha_hi j (by omega) (by omega)]; exact hS_hi j (by omega) hj2
      · intro hcne
        have hlt40 : n / 32 + ds.length < 40 := by
          unfold bigMulPow2Limbs at hres_le
          have hempty : ds.isEmpty = false := by
            cases ds with | nil => exact absurd rfl hds_empty | cons _ _ => rfl
          simp only [hempty, Bool.false_eq_true, ↓reduceIte, hr0, List.length_append,
            List.length_replicate, bigShiftBitsStep_length (n % 32) 0#32 ds hds_empty, hcne] at hres_le
          omega
        rw [ha_hi (n / 32 + ds.length) (by omega) hlt40]; exact hS_carry hcne
      · intro j hj1 hj2; rw [ha_hi j (by omega) hj2]; exact hS_zero j hj1 hj2
    by_cases hlt8 : ds.length - 1 < 8
    · refine wpOps_nil_erased _ _ _ _ _ _ _ ?_; refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _
        (by
          dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some, Val.asBool]
          have h : BitVec.ofNat 64 (ds.length - 1) < 8#64 := by bv_omega
          exact decide_eq_true h)
        rfl ?_
      v4_norm_args
      exact hblk18 (n / 32 + ds.length) (by omega) (Nat.le_refl _) arr3 harr3
        h3_lt (fun j hj1 hj2 => by omega) h3_carry h3_hi
    · refine wpOps_nil_erased _ _ _ _ _ _ _ ?_; refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _
        (by
          dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some, Val.asBool]
          have h : ¬ (BitVec.ofNat 64 (ds.length - 1) < 8#64) := by bv_omega
          exact decide_eq_false h)
        rfl ?_
      v4_norm_args
      -- Block 15
      refine stepBlk rfl ?_
      refine wpOps_isaRaw_v128_step rawTable_5185
        (fun outs h => by
          dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD_some] at h
          exact hSimd.dup _ outs h) ?_
      refine wpOps_isaRaw_v128_step rawTable_5185
        (fun outs h => by
          dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD_some] at h
          exact hSimd.dup _ outs h) ?_
      v4_skip_pure
      refine wpOps_isaRaw_v128_step rawTable_1483
        (fun outs h => by
          dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD_some] at h
          exact hSimd.neg _ outs h) ?_
      refine wpOps_nil_erased _ _ _ _ _ _ _ ?_; refine wpTerm_br_eval_erased _ _ _ _ _ _ _ _ _ _ rfl ?_
      v4_norm_args
      let iters := (ds.length - 1) / 8
      have hit1 : 1 ≤ iters := by omega
      have hand := bv64_and_fff8 (c := ds.length - 1) (by omega)
      rw [hand,
          show BitVec.ofNat 64 (n / 32 + ds.length) - BitVec.ofNat 64 (8 * iters) =
            BitVec.ofNat 64 (n / 32 + ds.length - 8 * iters) by bv_omega,
          bv64_ptr_shl2_sub16 (by omega) (by omega),
          show (BitVec.ofNat 64 (n % 32)).truncate 32 = BitVec.ofNat 32 (n % 32) by bv_omega,
          show (BitVec.ofNat 64 (32 - n % 32)).truncate 32 = BitVec.ofNat 32 (32 - n % 32) by bv_omega]
      refine bigMulPow2_blk16_loop hSimd (R := ptsToU64 (ptr + 0xa0#64) .full (BitVec.ofNat 64 ds.length))
        hr1 hr31 (by omega) iters hit1 (n / 32 + ds.length) (by omega) (by omega)
        arr2 arr3 harr2 harr3 h3_lt ?_
      intro arrV harrV hV_lt hV_mid hV_ge
      -- Block 17
      refine stepBlk rfl ?_
      v4_skip_pure
      by_cases hrem : ds.length - 1 = 8 * iters
      · refine wpOps_nil_erased _ _ _ _ _ _ _ ?_; refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _
          (by
            dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
              Option.getD_some, Val.asBool]
            rw [hrem, show 8 * ((ds.length - 1) / 8) / 8 = (ds.length - 1) / 8 by omega]
            exact beq_self_eq_true _)
          rfl ?_
        v4_norm_args
        refine bigMulPow2_blk20_wp hds_empty hq_ds_le hr0 hfit harr2 harrV h2_lo h2_mid
          (fun j hj => hV_lt j (by omega))
          (fun j hj1 hj2 => hV_mid j (by omega) hj2)
          (fun hcne => by
            have hlt40 : n / 32 + ds.length < 40 := by
              unfold bigMulPow2Limbs at hres_le
              have hempty : ds.isEmpty = false := by
                cases ds with | nil => exact absurd rfl hds_empty | cons _ _ => rfl
              simp only [hempty, Bool.false_eq_true, ↓reduceIte, hr0, List.length_append,
                List.length_replicate, bigShiftBitsStep_length (n % 32) 0#32 ds hds_empty, hcne] at hres_le
              omega
            rw [hV_ge (n / 32 + ds.length) (Nat.le_refl _) hlt40]; exact h3_carry hcne)
          (fun j hj1 hj2 => by rw [hV_ge j (by omega) hj2]; exact h3_hi j hj1 hj2) hPost
      · refine wpOps_nil_erased _ _ _ _ _ _ _ ?_; refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _
          (by
            dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
              Option.getD_some, Val.asBool]
            simp only [beq_eq_false_iff_ne, ne_eq]
            intro heq
            have := congrArg BitVec.toNat heq
            simp only [BitVec.toNat_ofNat] at this
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega)
          rfl ?_
        v4_norm_args
        refine hblk18 (n / 32 + ds.length - 8 * iters) (by omega) (by omega) arrV harrV
          hV_lt hV_mid
          (fun hcne => by
            have hlt40 : n / 32 + ds.length < 40 := by
              unfold bigMulPow2Limbs at hres_le
              have hempty : ds.isEmpty = false := by
                cases ds with | nil => exact absurd rfl hds_empty | cons _ _ => rfl
              simp only [hempty, Bool.false_eq_true, ↓reduceIte, hr0, List.length_append,
                List.length_replicate, bigShiftBitsStep_length (n % 32) 0#32 ds hds_empty, hcne] at hres_le
              omega
            rw [hV_ge (n / 32 + ds.length) (Nat.le_refl _) hlt40]; exact h3_carry hcne)
          (fun j hj1 hj2 => by rw [hV_ge j (by omega) hj2]; exact h3_hi j hj1 hj2)

private theorem bigMulPow2_blk8_wp
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    (hSimd : BigMulPow2SimdRel cfg)
    {ptr : BitVec 64} {ds : List (BitVec 32)} {n : Nat}
    (hds_empty : ds ≠ [])
    (hq_ds_le : n / 32 + ds.length ≤ 40)
    (hfit : bigVal ds * 2 ^ n < 2 ^ 1280)
    {arr2 : List (BitVec 32)} (harr2 : arr2.length = 40)
    (h2_lo : ∀ j (hj : j < n / 32), arr2[j]'(by omega) = 0#32)
    (h2_mid : ∀ j (hj : j < ds.length), arr2[n / 32 + j]'(by omega) = ds[j]'hj)
    (h2_hi : ∀ j (_hj1 : n / 32 + ds.length ≤ j) (hj2 : j < 40), arr2[j]'(by omega) = 0#32)
    (hPost :
      ptsTo ptr .full (u32ListBytes (bigMulPow2Limbs ds n ++ List.replicate (40 - (bigMulPow2Limbs ds n).length) 0#32)) ∗
      ptsToU64 (ptr + 0xa0#64) .full (BitVec.ofNat 64 (bigMulPow2Limbs ds n).length) ⊢
        post [.int .w64 ptr]) :
    ptsTo ptr .full (u32ListBytes arr2) ∗
    ptsToU64 (ptr + 0xa0#64) .full (BitVec.ofNat 64 ds.length) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg bigMulPow2_l2 ab post tailPost onExit 8
        [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 (n / 32)), .int .w64 (BitVec.ofNat 64 (n % 32))] := by
  have hds_pos : 1 ≤ ds.length := by
    cases ds with | nil => exact absurd rfl hds_empty | cons _ _ => simp
  refine stepBlk rfl ?_
  v4_skip_pure
  refine wpOps_load_ptsTo_erased (addr := ptr + 0xa0#64) (dq := .full)
    (bs := Arm64.leBytes64 (BitVec.ofNat 64 ds.length))
    (F := ptsTo ptr .full (u32ListBytes arr2))
    (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64])
    (by simp [Arm64.leBytes64, MemW.bytes])
    (by unfold ptsToU64; sep_perm) ?_
  rw [decodeLE_w64_leBytes64]
  v4_skip_pure
  have hm_eq : BitVec.ofNat 64 ds.length + BitVec.ofNat 64 (n / 32) =
      BitVec.ofNat 64 (n / 32 + ds.length) := by bv_omega
  rw [hm_eq]
  by_cases hr0 : n % 32 = 0
  · refine wpOps_nil_erased _ _ _ _ _ _ _ ?_; refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _
      (by
        dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, Val.asBool]
        rw [hr0]; decide)
      rfl ?_
    v4_norm_args
    have hres_eq : bigMulPow2Limbs ds n = List.replicate (n / 32) 0#32 ++ ds := by
      unfold bigMulPow2Limbs
      have hempty : ds.isEmpty = false := by
        cases ds with | nil => exact absurd rfl hds_empty | cons _ _ => rfl
      simp [hempty, hr0]
    have hres_len : (bigMulPow2Limbs ds n).length = n / 32 + ds.length := by
      rw [hres_eq, List.length_append, List.length_replicate]
    refine wpBlockTerm_conseq (by unfold ptsToU64; sep_perm)
      (bigMulPow2_blk21_wp harr2 hres_len.symm ?_ ?_ hPost)
    · rw [hres_eq]; apply List.ext_getElem
      · simp [List.length_take, harr2, List.length_append, List.length_replicate]; omega
      · intro j h1 h2
        rw [List.getElem_take]
        by_cases hjq : j < n / 32
        · rw [List.getElem_append_left (by simp [hjq]), List.getElem_replicate]; exact h2_lo j hjq
        · rw [List.getElem_append_right (by simp; omega)]
          have := h2_mid (j - n / 32) (by simp at h2; omega)
          simpa [show n / 32 + (j - n / 32) = j by omega] using this
    · intro j hj1 hj2; exact h2_hi j (by omega) hj2
  · have hr1 : 1 ≤ n % 32 := by omega
    have hr31 : n % 32 ≤ 31 := by omega
    have hr_ne0 : (BitVec.ofNat 64 (n % 32) == 0#64) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro heq
      have := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt (by omega)] at this; omega
    refine wpOps_nil_erased _ _ _ _ _ _ _ ?_; refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _
      (by
        dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, Val.asBool]
        exact hr_ne0)
      rfl ?_
    v4_norm_args
    -- Block 9
    refine stepBlk rfl ?_
    v4_skip_pure
    have hm1 : BitVec.ofNat 64 (n / 32 + ds.length) - 1#64 =
        BitVec.ofNat 64 (n / 32 + ds.length - 1) := by bv_omega
    rw [hm1]
    refine wpOps_nil_erased _ _ _ _ _ _ _ ?_; refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _
      (by
        dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, Val.asBool]
        have h : ¬ (0x27#64 < BitVec.ofNat 64 (n / 32 + ds.length - 1)) := by bv_omega
        exact decide_eq_false h)
      rfl ?_
    v4_norm_args
    -- Block 10
    refine stepBlk rfl ?_
    v4_skip_pure
    refine wpOps_load_ptsTo_subslice_erased (base := ptr) (off := 4 * (n / 32 + ds.length - 1))
      (dq := .full) (bs := u32ListBytes arr2)
      (F := ptsToU64 (ptr + 0xa0#64) .full (BitVec.ofNat 64 ds.length))
      (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]; bv_omega)
      (by rw [u32ListBytes_length, harr2]; simp [MemW.bytes]; omega)
      (by unfold ptsToU64; sep_perm) ?_
    rw [readSlice_u32_limb (by omega), decodeLE_w32_leBytes32]
    v4_skip_pure
    rw [bv32_neg_r_mod32 hr1 hr31, hm_eq]
    have htop_eq : arr2[n / 32 + ds.length - 1]'(by omega) = ds.getLast hds_empty := by
      have hidx := h2_mid (ds.length - 1) (by omega)
      rw [List.getLast_eq_getElem hds_empty]
      simpa [show n / 32 + (ds.length - 1) = n / 32 + ds.length - 1 by omega] using hidx
    rw [htop_eq]
    let carry := ds.getLast hds_empty >>> (32 - n % 32)
    have hres_eq : bigMulPow2Limbs ds n =
        List.replicate (n / 32) 0#32 ++ bigShiftBitsStep (n % 32) 0#32 ds := by
      unfold bigMulPow2Limbs
      have hempty : ds.isEmpty = false := by
        cases ds with | nil => exact absurd rfl hds_empty | cons _ _ => rfl
      simp [hempty, hr0]
    have hres_len : (bigMulPow2Limbs ds n).length =
        n / 32 + ds.length + (if carry = 0#32 then 0 else 1) := by
      rw [hres_eq, List.length_append, List.length_replicate,
          bigShiftBitsStep_length (n % 32) 0#32 ds hds_empty]
      simp only [carry]; omega
    have hres_le : (bigMulPow2Limbs ds n).length ≤ 40 :=
      bigMulPow2Limbs_len_le hds_empty hq_ds_le hfit
    by_cases hc0 : carry = 0#32
    · refine wpOps_nil_erased _ _ _ _ _ _ _ ?_; refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _
        (by
          dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some, Val.asBool]
          change (carry == 0#32) = true
          rw [hc0]; rfl)
        rfl ?_
      v4_norm_args
      have hlen_eq : n / 32 + ds.length = (bigMulPow2Limbs ds n).length := by
        rw [hres_len]; simp [hc0]
      have harg_eq :
          [Val.int .w64 (BitVec.ofNat 64 (n / 32 + ds.length)),
           Val.int .w64 (BitVec.ofNat 64 (n / 32 + ds.length)),
           Val.int .w64 (BitVec.ofNat 64 ds.length),
           Val.int .w64 ptr, Val.int .w64 (BitVec.ofNat 64 (n / 32)),
           Val.int .w64 (BitVec.ofNat 64 (n % 32))] =
          [Val.int .w64 (BitVec.ofNat 64 (n / 32 + ds.length)),
           Val.int .w64 (BitVec.ofNat 64 (bigMulPow2Limbs ds n).length),
           Val.int .w64 (BitVec.ofNat 64 ds.length),
           Val.int .w64 ptr, Val.int .w64 (BitVec.ofNat 64 (n / 32)),
           Val.int .w64 (BitVec.ofNat 64 (n % 32))] := by rw [← hlen_eq]
      rw [harg_eq]
      refine wpBlockTerm_conseq (by unfold ptsToU64; sep_perm)
        (bigMulPow2_blk13_wp hSimd hds_empty hq_ds_le hr0 hfit harr2 harr2 h2_lo h2_mid
          (fun _ _ => rfl) (fun hcne => absurd hc0 hcne)
          (fun j hj1 hj2 => h2_hi j (by omega) hj2) hPost)
    · refine wpOps_nil_erased _ _ _ _ _ _ _ ?_; refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _
        (by
          dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some, Val.asBool]
          change (carry == 0#32) = false
          exact beq_false_of_ne hc0)
        rfl ?_
      v4_norm_args
      -- Block 11
      refine stepBlk rfl ?_
      v4_skip_pure
      have hqd_lt40 : n / 32 + ds.length < 40 := by
        rw [hres_len] at hres_le; simp [hc0] at hres_le; omega
      refine wpOps_nil_erased _ _ _ _ _ _ _ ?_; refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _
        (by
          dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some, Val.asBool]
          have h : ¬ (0x27#64 < BitVec.ofNat 64 (n / 32 + ds.length)) := by bv_omega
          exact decide_eq_false h)
        rfl ?_
      v4_norm_args
      -- Block 12
      refine stepBlk rfl ?_
      v4_skip_pure
      refine wpOps_store_ptsTo_subslice_erased (base := ptr) (off := 4 * (n / 32 + ds.length))
        (bs := u32ListBytes arr2)
        (F := ptsToU64 (ptr + 0xa0#64) .full (BitVec.ofNat 64 ds.length))
        (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]; bv_omega)
        (by rw [u32ListBytes_length, harr2]; simp [MemW.bytes]; omega)
        (by unfold ptsToU64; sep_perm) ?_
      v4_norm_args; rw [encodeLE_w32_int32, writeSlice_u32_limb (by omega)]
      v4_skip_pure
      refine wpOps_nil_erased _ _ _ _ _ _ _ ?_; refine wpTerm_br_eval_erased _ _ _ _ _ _ _ _ _ _ rfl ?_
      v4_norm_args
      have htrunc : (carry.zeroExtend 64).truncate 32 = carry := by bv_solve
      have hlen_p1 : BitVec.ofNat 64 (n / 32 + ds.length) + 1#64 =
          BitVec.ofNat 64 (bigMulPow2Limbs ds n).length := by
        rw [hres_len]; simp [hc0]; bv_omega
      rw [htrunc, hlen_p1]
      let arr3 := arr2.set (n / 32 + ds.length) carry
      have harr3 : arr3.length = 40 := by simp [arr3, harr2]
      refine bigMulPow2_blk13_wp hSimd hds_empty hq_ds_le hr0 hfit harr2 harr3 h2_lo h2_mid ?_ ?_ ?_ hPost
      · intro j hj; rw [List.getElem_set_ne (by omega)]
      · intro _; rw [List.getElem_set_self]
      · intro j hj1 hj2
        have hlen_p1_nat : (bigMulPow2Limbs ds n).length = n / 32 + ds.length + 1 := by
          rw [hres_len]; simp [hc0]
        rw [List.getElem_set_ne (by omega)]
        exact h2_hi j (by omega) hj2

theorem bigMulPow2_v4_wp
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    (hSimd : BigMulPow2SimdRel cfg)
    (hMemset : ∀ (dst : BitVec 64) (oldBs : List (BitVec 8)),
      envCtx.calls 0 (ccId_gpr 3 1) (memsetZeroV4Spec dst oldBs))
    {ptr : BitVec 64} {ds : List (BitVec 32)} {n : Nat}
    (_hptr_bnd : ptr.toNat + 168 ≤ 2 ^ 64)
    (hsz_le : ds.length ≤ 40)
    (hn : n < 1280)
    (hq_ds_le : n / 32 + ds.length ≤ 40)
    (hds0_or : 0 < ds.length ∨ n = 0)
    (hfit : bigVal ds * 2 ^ n < 2 ^ 1280)
    (hPost :
      ptsTo ptr .full (u32ListBytes (bigMulPow2Limbs ds n ++ List.replicate (40 - (bigMulPow2Limbs ds n).length) 0#32)) ∗
      ptsToU64 (ptr + 0xa0#64) .full (BitVec.ofNat 64 (bigMulPow2Limbs ds n).length) ⊢
        post [.int .w64 ptr]) :
    ptsTo ptr .full (u32ListBytes (ds ++ List.replicate (40 - ds.length) 0#32)) ∗
    ptsToU64 (ptr + 0xa0#64) .full (BitVec.ofNat 64 ds.length) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg bigMulPow2_l2 ab post tailPost onExit 0
        [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 n)] := by
  let arr0 := ds ++ List.replicate (40 - ds.length) 0#32
  have harr0 : arr0.length = 40 := by simp [arr0, List.length_append, List.length_replicate]; omega
  have harr0_zero : ∀ j, ds.length ≤ j → (hj2 : j < 40) → arr0[j]'(by omega) = 0#32 := by
    intro j hj1 hj2; simp only [arr0]; rw [List.getElem_append_right hj1, List.getElem_replicate]
  have hq_eq : BitVec.ofNat 64 n >>> 5 = BitVec.ofNat 64 (n / 32) := by bv_omega
  have hr_eq : BitVec.ofNat 64 n &&& 0x1f#64 = BitVec.ofNat 64 (n % 32) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
    rw [show (31 : Nat) % 2 ^ 64 = 2 ^ 5 - 1 by decide,
        Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega),
        Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_eq_of_lt (show n % 32 < 2 ^ 64 by omega)]
  -- Block 0
  refine stepBlk rfl ?_
  v4_skip_pure
  refine wpOps_nil_erased _ _ _ _ _ _ _ ?_; refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _
    (by
      dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, Val.asBool]
      have h : ¬ (0x500#64 ≤ BitVec.ofNat 64 n) := by bv_omega
      exact decide_eq_false h)
    rfl ?_
  v4_norm_args
  -- Block 1
  refine stepBlk rfl ?_
  v4_skip_pure
  refine wpOps_load_ptsTo_erased (addr := ptr + 0xa0#64) (dq := .full)
    (bs := Arm64.leBytes64 (BitVec.ofNat 64 ds.length))
    (F := ptsTo ptr .full (u32ListBytes arr0))
    (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64])
    (by simp [Arm64.leBytes64, MemW.bytes])
    (by unfold ptsToU64; sep_perm) ?_
  rw [decodeLE_w64_leBytes64]
  v4_skip_pure
  rw [BitVec.zero_or, show ((0x5#64 : BitVec 64).toNat % 64) = 5 from rfl, hq_eq]
  -- Case 1: ds = [] (so n = 0)
  by_cases hds_empty : ds = []
  · have hds0 : ds.length = 0 := by simp [hds_empty]
    have hn0 : n = 0 := by omega
    refine wpOps_nil_erased _ _ _ _ _ _ _ ?_; refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _
      (by
        dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, Val.asBool]
        rw [hds0]; decide)
      rfl ?_
    v4_norm_args
    -- Block 6
    refine stepBlk rfl ?_
    v4_skip_pure
    rw [hr_eq]
    refine wpOps_nil_erased _ _ _ _ _ _ _ ?_; refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _
      (by
        dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, Val.asBool]
        rw [show n / 32 = 0 by omega]; decide)
      rfl ?_
    v4_norm_args
    -- Block 8
    refine stepBlk rfl ?_
    v4_skip_pure
    refine wpOps_load_ptsTo_erased (addr := ptr + 0xa0#64) (dq := .full)
      (bs := Arm64.leBytes64 (BitVec.ofNat 64 ds.length))
      (F := ptsTo ptr .full (u32ListBytes arr0))
      (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64])
      (by simp [Arm64.leBytes64, MemW.bytes])
      (by sep_perm) ?_
    rw [decodeLE_w64_leBytes64]
    v4_skip_pure
    refine wpOps_nil_erased _ _ _ _ _ _ _ ?_; refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _
      (by
        dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, Val.asBool]
        rw [show n % 32 = 0 by omega]; decide)
      rfl ?_
    v4_norm_args
    rw [show BitVec.ofNat 64 ds.length + BitVec.ofNat 64 (n / 32) = BitVec.ofNat 64 0 by
      rw [hds0, show n / 32 = 0 by omega]; decide]
    refine wpBlockTerm_conseq (by unfold ptsToU64; sep_perm)
      (bigMulPow2_blk21_wp harr0 (by simp [bigMulPow2Limbs, hds_empty])
        (by simp [bigMulPow2Limbs, hds_empty])
        (by intro j hj1 hj2; exact harr0_zero j (by simp [hds_empty]) hj2) hPost)
  -- Case 2: ds ≠ []
  · have hds_pos : 1 ≤ ds.length := by
      cases ds with | nil => exact absurd rfl hds_empty | cons _ _ => simp
    have hds_ne0 : (BitVec.ofNat 64 ds.length == 0#64) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro heq
      have := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt (by omega)] at this; omega
    refine wpOps_nil_erased _ _ _ _ _ _ _ ?_; refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _
      (by
        dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, Val.asBool]
        exact hds_ne0)
      rfl ?_
    v4_norm_args
    -- Block 2 -> Block 3 loop
    refine stepBlk rfl ?_
    v4_skip_pure
    refine wpOps_nil_erased _ _ _ _ _ _ _ ?_; refine wpTerm_br_eval_erased _ _ _ _ _ _ _ _ _ _ rfl ?_
    v4_norm_args
    rw [BitVec.zero_or]
    refine wpBlockTerm_conseq (by unfold ptsToU64; sep_perm)
      (bigMulPow2_blk3_loop (R := ptsToU64 (ptr + 0xa0#64) .full (BitVec.ofNat 64 ds.length))
        hq_ds_le hsz_le ds.length hds_pos (Nat.le_refl _) arr0 harr0 ?_)
    intro arr1 harr1 h1_moved h1_rest
    -- Block 6
    refine stepBlk rfl ?_
    v4_skip_pure
    rw [hr_eq]
    by_cases hq0 : n / 32 = 0
    · refine wpOps_nil_erased _ _ _ _ _ _ _ ?_; refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _
        (by
          dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some, Val.asBool]
          rw [hq0]; decide)
        rfl ?_
      v4_norm_args
      refine bigMulPow2_blk8_wp hSimd hds_empty hq_ds_le hfit harr1 (fun j hj => by omega) ?_ ?_ hPost
      · intro j hj
        rw [h1_moved j hj]; simp only [arr0]; rw [List.getElem_append_left hj]
      · intro j hj1 hj2
        rw [h1_rest j hj2 (by omega)]; exact harr0_zero j (by omega) hj2
    · have hq_ne0 : (BitVec.ofNat 64 (n / 32) == 0#64) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        intro heq
        have := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat] at this
        rw [Nat.mod_eq_of_lt (by omega)] at this; omega
      refine wpOps_nil_erased _ _ _ _ _ _ _ ?_; refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _
        (by
          dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some, Val.asBool]
          exact hq_ne0)
        rfl ?_
      v4_norm_args
      -- Block 7: memset(ptr, 0, 4 * (n / 32))
      refine stepBlk rfl ?_
      v4_skip_pure
      let loBytes := u32ListBytes (arr1.take (n / 32))
      let hiBytes := u32ListBytes (arr1.drop (n / 32))
      have hlo_len : loBytes.length = 4 * (n / 32) := by
        simp [loBytes, u32ListBytes_length, List.length_take, harr1]; omega
      have hhi_len : hiBytes.length = 4 * (40 - n / 32) := by
        simp [hiBytes, u32ListBytes_length, List.length_drop, harr1]
      have hsplit_bytes : u32ListBytes arr1 = loBytes ++ hiBytes := by
        rw [← u32ListBytes_append, List.take_append_drop]
      have hpts_split : ptsTo ptr .full (u32ListBytes arr1) =
          ptsTo ptr .full loBytes ∗ ptsTo (ptr + BitVec.ofNat 64 (4 * (n / 32))) .full hiBytes := by
        rw [hsplit_bytes, ptsTo_append (by rw [hlo_len, hhi_len]; omega), hlo_len]
      refine wpOps_call_erased (spec := memsetZeroV4Spec ptr loBytes)
        (F := ptsTo (ptr + BitVec.ofNat 64 (4 * (n / 32))) .full hiBytes ∗
              ptsToU64 (ptr + 0xa0#64) .full (BitVec.ofNat 64 ds.length))
        (hMemset ptr loBytes) ?_ ?_
      · dsimp only [memsetZeroV4Spec]
        rw [hpts_split]
        refine Entails.trans (by sep_perm :
          (ptsTo ptr .full loBytes ∗ ptsTo (ptr + BitVec.ofNat 64 (4 * (n / 32))) .full hiBytes) ∗
          ptsToU64 (ptr + 0xa0#64) .full (BitVec.ofNat 64 ds.length) ⊢
          (emp ∗ ptsTo ptr .full loBytes) ∗
          (ptsTo (ptr + BitVec.ofNat 64 (4 * (n / 32))) .full hiBytes ∗
           ptsToU64 (ptr + 0xa0#64) .full (BitVec.ofNat 64 ds.length))) ?_
        refine sepConj_mono (sepConj_mono (pure_intro ⟨?_, by omega, by omega⟩) Entails.rfl) Entails.rfl
        dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some]
        rw [hlo_len, BitVec.zero_or,
            show BitVec.ofNat 64 (n / 32) <<< 2 = BitVec.ofNat 64 (4 * (n / 32)) by bv_omega]
      · intro rets
        dsimp only [memsetZeroV4Spec]
        refine Entails.trans (by sep_perm) ?_
        refine pure_sepConj_elim_left fun hrets => ?_
        subst hrets
        refine wpOps_nil_erased _ _ _ _ _ _ _ ?_; refine wpTerm_br_eval_erased _ _ _ _ _ _ _ _ _ _ rfl ?_
        v4_norm_args
        let arr2 := List.replicate (n / 32) 0#32 ++ arr1.drop (n / 32)
        have harr2 : arr2.length = 40 := by
          simp [arr2, List.length_append, List.length_replicate, List.length_drop, harr1]; omega
        have hmerge : ptsTo ptr .full (List.replicate loBytes.length 0#8) ∗
            ptsTo (ptr + BitVec.ofNat 64 (4 * (n / 32))) .full hiBytes =
            ptsTo ptr .full (u32ListBytes arr2) := by
          rw [hlo_len, ← u32ListBytes_replicate_zero (n / 32)]
          have h1 := ptsTo_append (addr := ptr) (dq := .full)
            (bs1 := u32ListBytes (List.replicate (n / 32) 0#32)) (bs2 := hiBytes)
            (by rw [u32ListBytes_length, List.length_replicate, hhi_len]; omega)
          rw [u32ListBytes_length, List.length_replicate] at h1
          rw [← h1, ← u32ListBytes_append]
        refine wpBlockTerm_conseq (by
          refine Entails.trans (by sep_perm :
            ptsTo ptr .full (List.replicate loBytes.length 0#8) ∗
            (ptsTo (ptr + BitVec.ofNat 64 (4 * (n / 32))) .full hiBytes ∗
             ptsToU64 (ptr + 0xa0#64) .full (BitVec.ofNat 64 ds.length)) ⊢
            (ptsTo ptr .full (List.replicate loBytes.length 0#8) ∗
             ptsTo (ptr + BitVec.ofNat 64 (4 * (n / 32))) .full hiBytes) ∗
            ptsToU64 (ptr + 0xa0#64) .full (BitVec.ofNat 64 ds.length)) ?_
          rw [hmerge]; exact Entails.rfl)
          (bigMulPow2_blk8_wp hSimd hds_empty hq_ds_le hfit harr2 ?_ ?_ ?_ hPost)
        · intro j hj
          simp only [arr2]; rw [List.getElem_append_left (by simp [hj]), List.getElem_replicate]
        · intro j hj
          simp only [arr2]
          rw [List.getElem_append_right (by simp), List.getElem_drop]
          have hidx : n / 32 + (n / 32 + j - (List.replicate (n / 32) 0#32).length) = n / 32 + j := by simp
          rw [getElem_idx_eq _ _ (by omega) hidx, h1_moved j hj]
          simp only [arr0]; rw [List.getElem_append_left hj]
        · intro j hj1 hj2
          simp only [arr2]
          rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
          have hidx : n / 32 + (j - (List.replicate (n / 32) 0#32).length) = j := by simp [Nat.add_sub_cancel' (show n / 32 ≤ j by omega)]
          rw [getElem_idx_eq _ _ (by omega) hidx, h1_rest j hj2 (by omega)]
          exact harr0_zero j (by omega) hj2

end VerifiedLibraries.RustStd.FloatV4
