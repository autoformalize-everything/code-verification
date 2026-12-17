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
public import VerifiedLibraries.RustStd.Proofs.Pure.Float.Flt2DecGrisu
public import VerifiedLibraries.RustStd.Proofs.Float.Flt2DecGrisuV4
public import VerifiedLibraries.RustStd.Proofs.Float.Flt2DecGrisuV4Pure
public import VerifiedLibraries.RustStd.Proofs.Float.Flt2DecGrisuV4WpRound
import VerifiedLibraries.RustStd.Proofs.Float.Flt2DecV4Common

/-!
# Grisu3 V4 WP Proof (`VerifiedLibraries.RustStd.Proofs.Float.Flt2DecGrisuV4Wp`)

Proves the fractional digit loop (`B30..B32`), integral digit loop (`B14..B17`),
entry/setup blocks (`B00..B13`), and top-level `wpFnTerm` theorem `grisu_v4_wp`
for `grisu::format_shortest_opt` (`grisu_l2`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.FloatV4

open Arm64 Arm64.Process AtomSep ProofLib
open ProofLib.V4 ProofLib.Arm64.V4
open VerifiedLibraries.RustStd.Pure.Float

local macro "v4_to_term" : tactic =>
  `(tactic| (v4_skip_pure; refine wpOps_nil_erased _ _ _ _ _ _ _ ?_))

private theorem wpTerm_condBr_true_direct {envCtx : Arm64EnvCtx} {bid : BlockId}
    {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp}
    {cVar : VarId} {tId : BlockId} {tArgs : List VarId} {fId : BlockId} {fArgs : List VarId}
    {env : List Val} {P : SepProp}
    (hc : (envGet env cVar).asBool = true)
    (h : P ⊢ jump tId (envGetList env tArgs)) :
    P ⊢ wpTerm arm64V4Arch .erased envCtx bid jump post tailPost
          (Term.condBr cVar tId tArgs fId fArgs) env :=
  wpTerm_condBr_true_erased envCtx bid jump post tailPost cVar tId tArgs fId fArgs env P _ hc rfl h

private theorem wpTerm_condBr_false_direct {envCtx : Arm64EnvCtx} {bid : BlockId}
    {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp}
    {cVar : VarId} {tId : BlockId} {tArgs : List VarId} {fId : BlockId} {fArgs : List VarId}
    {env : List Val} {P : SepProp}
    (hc : (envGet env cVar).asBool = false)
    (h : P ⊢ jump fId (envGetList env fArgs)) :
    P ⊢ wpTerm arm64V4Arch .erased envCtx bid jump post tailPost
          (Term.condBr cVar tId tArgs fId fArgs) env :=
  wpTerm_condBr_false_erased envCtx bid jump post tailPost cVar tId tArgs fId fArgs env P _ hc rfl h

private theorem wpBlockTerm_eq_args {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
    {P : SepProp} {Q1 Q2 : List Val → SepProp} {bid : BlockId} {args args' : List Val}
    (hp : P ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg grisu_l2 ab Q1 Q2 (fun out _ => onExit out) bid args')
    (h : args = args') :
    P ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg grisu_l2 ab Q1 Q2 (fun out _ => onExit out) bid args := by
  rwa [h]

private theorem bv64_ult_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = decide (a < b) := by
  simp [BitVec.ult_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem bv64_ule_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a).ule (BitVec.ofNat 64 b) = decide (a ≤ b) := by
  simp [BitVec.ule_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem bv64_or_zero_left (x : BitVec 64) : (0#64 : BitVec 64) ||| x = x :=
  BitVec.zero_or

private theorem val_ite_int_w32 (p : Prop) [Decidable p] (a b : BitVec 32) :
    (if p then Val.int .w32 a else Val.int .w32 b) = Val.int .w32 (if p then a else b) := by
  split <;> rfl

private theorem bv64_digit_ascii {q : Nat} (hq : q < 10) :
    ((BitVec.ofNat 64 q).truncate 32 + 0x30#32).truncate 8 = BitVec.ofNat 8 (q + 48) ∧
    ((BitVec.ofNat 64 q).truncate 32 + 0x30#32).zeroExtend 64 = BitVec.ofNat 64 (q + 48) := by
  have h32 : (BitVec.ofNat 64 q).truncate 32 + 0x30#32 = BitVec.ofNat 32 (q + 48) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  rw [h32]
  constructor <;> (apply BitVec.eq_of_toNat_eq; simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega)

private theorem bv64_shl1_norm : ((0x1#64 : BitVec 64).toNat % 64) = 1 := by decide

private theorem bv64_mul10_ofNat {a : Nat} (ha : a * 10 < 2 ^ 64) :
    (BitVec.ofNat 64 a + (BitVec.ofNat 64 a <<< 2)) <<< 1 = BitVec.ofNat 64 (a * 10) ∧
    BitVec.ofNat 64 a + (BitVec.ofNat 64 a <<< 2) = BitVec.ofNat 64 (5 * a) := by
  have h5 : BitVec.ofNat 64 a + (BitVec.ofNat 64 a <<< 2) = BitVec.ofNat 64 (5 * a) := by
    rw [bv64_shl_ofNat (by omega) (by decide), bv64_add_ofNat (by omega)]
    congr 1; omega
  refine ⟨?_, h5⟩
  rw [h5, bv64_shl_ofNat (by omega) (by decide)]
  congr 1; omega

private theorem bv32_div_mod_ofNat {rem tenK : Nat} (hrem : rem < 2 ^ 32)
    (htk_pos : 0 < tenK) (htk_lt : tenK < 2 ^ 32) :
    let v0 := (BitVec.ofNat 64 rem).truncate 32
    let v1 := (BitVec.ofNat 64 tenK).truncate 32
    let q := if v1.toNat == 0 then 0#32 else v0 / v1
    q = BitVec.ofNat 32 (rem / tenK) ∧
    v0 - BitVec.ofNat 32 (rem / tenK) * v1 = BitVec.ofNat 32 (rem % tenK) := by
  dsimp only
  have hv0 : (BitVec.ofNat 64 rem).truncate 32 = BitVec.ofNat 32 rem := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate_eq_setWidth]
  have hv1 : (BitVec.ofNat 64 tenK).truncate 32 = BitVec.ofNat 32 tenK := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate_eq_setWidth]
  rw [hv0, hv1]
  have hne : ((BitVec.ofNat 32 tenK).toNat == 0) = false := by
    simp only [beq_eq_false_iff_ne, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htk_lt]; omega
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  have hdiv : BitVec.ofNat 32 rem / BitVec.ofNat 32 tenK = BitVec.ofNat 32 (rem / tenK) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem,
      Nat.mod_eq_of_lt htk_lt, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self rem tenK) hrem)]
  refine ⟨hdiv, ?_⟩
  apply BitVec.eq_of_toNat_eq
  have hq : rem / tenK * tenK ≤ rem := Nat.div_mul_le_self rem tenK
  have hdm : rem - rem / tenK * tenK = rem % tenK := by
    have := Nat.div_add_mod rem tenK; rw [Nat.mul_comm] at this; omega
  simp only [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hrem, Nat.mod_eq_of_lt htk_lt,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self rem tenK) hrem),
    Nat.mod_eq_of_lt (by omega : rem / tenK * tenK < 2 ^ 32),
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt rem htk_pos) htk_lt)]
  omega

private theorem grisu_loop_split_uninit {scratchFrame : SepProp}
    {sretPtr decPtr bufPtr : BitVec 64} {ddq : Dfrac} {d : Decoded}
    {bufLen : Nat} {sretInit : List (BitVec 8)} {rev : List Nat}
    (hle : rev.length + 1 ≤ bufLen) (h64 : bufLen ≤ 2 ^ 64) :
    grisuLoopFrame scratchFrame sretPtr decPtr bufPtr ddq d bufLen sretInit rev ⊢
      ptsToUninit (bufPtr + BitVec.ofNat 64 rev.length) 1 ∗
      (ptsTo sretPtr .full sretInit ∗
       grisuDecodedOwn decPtr ddq d ∗
       ptsTo bufPtr .full (digitsToAscii rev.reverse) ∗
       ptsToUninit (bufPtr + BitVec.ofNat 64 (rev.length + 1)) (bufLen - (rev.length + 1)) ∗
       scratchFrame) := by
  unfold grisuLoopFrame
  have hsplit := ptsToUninit_add (addr := bufPtr + BitVec.ofNat 64 rev.length)
    (m := 1) (n := bufLen - (rev.length + 1)) (by omega)
  rw [show 1 + (bufLen - (rev.length + 1)) = bufLen - rev.length by omega,
      BitVec.add_assoc, ← BitVec.ofNat_add] at hsplit
  rw [hsplit]
  sep_perm

private theorem grisu_loop_push_digit {scratchFrame : SepProp}
    {sretPtr decPtr bufPtr : BitVec 64} {ddq : Dfrac} {d : Decoded}
    {bufLen : Nat} {sretInit : List (BitVec 8)} {rev : List Nat} {q : Nat}
    (h64 : rev.length + 1 ≤ 2 ^ 64) :
    (ptsTo sretPtr .full sretInit ∗
     grisuDecodedOwn decPtr ddq d ∗
     ptsTo bufPtr .full (digitsToAscii rev.reverse) ∗
     ptsToUninit (bufPtr + BitVec.ofNat 64 (rev.length + 1)) (bufLen - (rev.length + 1)) ∗
     scratchFrame) ∗
    ptsTo (bufPtr + BitVec.ofNat 64 rev.length) .full [BitVec.ofNat 8 (q + 48)] ⊢
    grisuLoopFrame scratchFrame sretPtr decPtr bufPtr ddq d bufLen sretInit (q :: rev) := by
  refine Entails.trans (by sep_perm :
      (ptsTo sretPtr .full sretInit ∗ grisuDecodedOwn decPtr ddq d ∗
       ptsTo bufPtr .full (digitsToAscii rev.reverse) ∗
       ptsToUninit (bufPtr + BitVec.ofNat 64 (rev.length + 1)) (bufLen - (rev.length + 1)) ∗
       scratchFrame) ∗
      ptsTo (bufPtr + BitVec.ofNat 64 rev.length) .full [BitVec.ofNat 8 (q + 48)] ⊢
      (ptsTo bufPtr .full (digitsToAscii rev.reverse) ∗
       ptsTo (bufPtr + BitVec.ofNat 64 rev.length) .full [BitVec.ofNat 8 (q + 48)]) ∗
      (ptsTo sretPtr .full sretInit ∗ grisuDecodedOwn decPtr ddq d ∗
       ptsToUninit (bufPtr + BitVec.ofNat 64 (rev.length + 1)) (bufLen - (rev.length + 1)) ∗
       scratchFrame)) ?_
  refine Entails.trans (sepConj_mono_left _ (ptsTo_digits_append h64)) ?_
  unfold grisuLoopFrame; simp only [List.length_cons]; sep_perm

section DigitLoopProofs

variable (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
  (onExit : ProcessOutcome → Prop) (scratchFrame : SepProp)
  (sretPtr decPtr bufPtr : BitVec 64) (ddq : Dfrac) (d : Decoded)
  (bufLen : Nat) (sretInit : List (BitVec 8))

/-! ## 1. Fractional Digit-Generation Loop (`B31`, `B32`, `B30`) -/

private theorem grisu_blk31_ok (k : Nat) :
    ∀ {fFrac : Nat} {rev : List Nat} {exp : Int}
      {rem thr ulp e plus1 vF delta1 maxKappa : Nat} {exp64 : BitVec 64},
      (scratchFrame ⊢ |==> allocaRes grisu_l2.allocas ab) →
      rev.length + k = 16 →
      k + 1 ≤ fFrac →
      sretInit.length = 24 →
      17 ≤ bufLen → bufLen < 2 ^ 64 →
      -32768 ≤ exp → exp < 32768 →
      exp64.truncate 16 = BitVec.ofInt 16 exp →
      32 ≤ e → e ≤ 60 →
      maxKappa + 1 ≤ rev.length →
      ulp = 10 ^ (rev.length - (maxKappa + 1)) →
      thr = delta1 * ulp →
      thr ≤ rem → rem < 2 ^ e →
      4 ≤ delta1 → delta1 < plus1 → plus1 < 2 ^ 64 →
      vF + 1 < plus1 → plus1 - vF ≤ delta1 →
      10 ^ maxKappa * 2 ^ e ≤ plus1 →
      plus1 < delta1 * 10 ^ 16 →
      grisuLoopFrame scratchFrame sretPtr decPtr bufPtr ddq d bufLen sretInit rev ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg grisu_l2 ab
          (grisuWpPost ab sretPtr decPtr bufPtr ddq d bufLen sretInit
            (grisuFracLoop exp e (plus1 - vF) fFrac rem thr ulp rev))
          (grisuWpPost ab sretPtr decPtr bufPtr ddq d bufLen sretInit
            (grisuFracLoop exp e (plus1 - vF) fFrac rem thr ulp rev))
          (fun out _ => onExit out) 31
          [.int .w64 bufPtr, .int .w64 (BitVec.ofNat 64 bufLen), .int .w64 (BitVec.ofNat 64 e),
           .int .w64 (BitVec.ofNat 64 (2 ^ e - 1)), .int .w64 (BitVec.ofNat 64 ulp),
           .int .w64 (BitVec.ofNat 64 vF), .int .w64 sretPtr, .int .w64 exp64,
           .int .w64 (BitVec.ofNat 64 rem), .int .w64 (BitVec.ofNat 64 (2 ^ e)),
           .int .w64 (BitVec.ofNat 64 (rev.length - 1)), .int .w64 (BitVec.ofNat 64 plus1),
           .int .w64 (BitVec.ofNat 64 thr)] := by
  induction k with
  | zero =>
    intro fFrac rev exp rem thr ulp e plus1 vF delta1 maxKappa exp64
      hScratch hk hff hsret_len hbuf17 hbuf64 hexp_lo hexp_hi hexp64
      he_lo he_hi hrev_ge hulp_eq hthr_eq hthr_le hrem_lt hdelta4 hdelta_lt hplus1_lt
      hvF_lt hpv_le hmk_le hratio
    obtain ⟨fFrac', rfl⟩ : ∃ f, fFrac = f + 1 := ⟨fFrac - 1, by omega⟩
    have h2e_le : 2 ^ e ≤ 2 ^ 60 := Nat.pow_le_pow_right (by omega) he_hi
    have h2e_pos : 0 < 2 ^ e := Nat.pow_pos (by omega)
    have h2e_lt : 2 ^ e < 2 ^ 64 := by omega
    have hrem10_lt : rem * 10 < 2 ^ 64 := by omega
    have hthr10_lt : thr * 10 < 2 ^ 64 := by omega
    have hulp_le_thr : ulp ≤ thr := by
      rw [hthr_eq]; exact Nat.le_trans (by omega : ulp ≤ 4 * ulp) (Nat.mul_le_mul_right ulp hdelta4)
    have hulp10_lt : ulp * 10 < 2 ^ 64 := by omega
    have hv1 : BitVec.ofNat 64 (rev.length - 1) + 0x1#64 = BitVec.ofNat 64 rev.length := by
      rw [bv64_add_ofNat (by omega)]; congr 1; omega
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 31 _ _ rfl _ ?_
    v4_to_term
    refine wpTerm_condBr_false_direct
      (by v4_eval_simp; rw [hv1, bv64_ule_iff hbuf64 (by omega)]; simp [show ¬ (bufLen ≤ rev.length) by omega]) ?_
    v4_norm_args; rw [hv1]
    have hm_rem := bv64_mul10_ofNat hrem10_lt
    have hm_thr := bv64_mul10_ofNat hthr10_lt
    have hm_ulp := bv64_mul10_ofNat hulp10_lt
    have he_mod : (BitVec.ofNat 64 e).toNat % 64 = e := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : e < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    have hq_val : (BitVec.ofNat 64 (rem * 10)) >>> ((BitVec.ofNat 64 e).toNat % 64) =
        BitVec.ofNat 64 (rem * 10 / 2 ^ e) := by
      rw [he_mod]; exact bv64_shr_ofNat hrem10_lt
    have hr_val : (BitVec.ofNat 64 (rem * 10)) &&& BitVec.ofNat 64 (2 ^ e - 1) =
        BitVec.ofNat 64 (rem * 10 % 2 ^ e) := bv64_and_pow2_sub_one hrem10_lt (by omega)
    have hq_lt10 : rem * 10 / 2 ^ e < 10 :=
      Nat.div_lt_of_lt_mul (by have := Nat.mul_lt_mul_of_pos_right hrem_lt (show 0 < 10 by omega); omega)
    have hr_lt2e : rem * 10 % 2 ^ e < 2 ^ e := Nat.mod_lt _ h2e_pos
    have hq_ascii := bv64_digit_ascii hq_lt10
    have haddr : bufPtr + BitVec.ofNat 64 (rev.length - 1) + 0x1#64 =
        bufPtr + BitVec.ofNat 64 rev.length := by
      rw [BitVec.add_assoc, hv1]
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 32 _ _ rfl _ ?_
    v4_skip_pure
    refine wpOps_conseq (grisu_loop_split_uninit (by omega) (by omega))
      (wpOps_cons_store_uninit_erased _ _ _ _ .w8 _ _ _ _ _ _ (bufPtr + BitVec.ofNat 64 rev.length)
        (by v4_eval_simp; exact haddr) ?_)
    v4_norm_args; rw [encodeLE_w8_int8, bv64_shl1_norm, hm_rem.1, hq_val, hq_ascii.1]
    v4_to_term
    have hr_lt_thr : rem * 10 % 2 ^ e < thr * 10 := by
      by_cases hlt : rem * 10 % 2 ^ e < thr * 10
      · exact hlt
      · exfalso
        have h1 : thr * 10 < 2 ^ e := by omega
        have h2 : thr * 10 = delta1 * 10 ^ (16 - maxKappa) := by
          rw [hthr_eq, hulp_eq, Nat.mul_assoc, ← Nat.pow_succ]; congr 2; omega
        have h3 : delta1 * 10 ^ (16 - maxKappa) * 10 ^ maxKappa < 2 ^ e * 10 ^ maxKappa :=
          Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
        rw [Nat.mul_assoc, ← Nat.pow_add, show 16 - maxKappa + maxKappa = 16 by omega,
            Nat.mul_comm (2 ^ e)] at h3
        omega
    refine wpTerm_condBr_false_direct
      (by v4_eval_simp; rw [hm_thr.1, hr_val, bv64_ule_iff hthr10_lt (by omega)]; simp [show ¬ (thr * 10 ≤ rem * 10 % 2 ^ e) by omega]) ?_
    v4_norm_args
    rw [bv64_or_zero_left, bv64_or_zero_left, hm_ulp.1, hm_ulp.2, hr_val,
        hm_thr.1, hq_ascii.2, bv64_sub_ofNat (by omega) hthr10_lt]
    simp only [grisuFracLoop, hr_lt_thr, ↓reduceIte]
    have hdown_lt : (plus1 - vF) * (ulp * 10) + ulp * 10 < 2 ^ 64 := by
      have h1 : (plus1 - vF) * (ulp * 10) ≤ delta1 * (ulp * 10) := Nat.mul_le_mul_right _ hpv_le
      have h2 : delta1 * (ulp * 10) = thr * 10 := by rw [hthr_eq, Nat.mul_assoc]
      have h3 : 4 * (ulp * 10) ≤ thr * 10 := by rw [← h2]; exact Nat.mul_le_mul_right _ hdelta4
      omega
    have hbound : thr * 10 ≤ (rem * 10 / 2 ^ e) * 2 ^ e + rem * 10 % 2 ^ e := by
      have hdiv := Nat.div_add_mod (rem * 10) (2 ^ e); rw [Nat.mul_comm] at hdiv; omega
    refine wpBlockTerm_conseq (by
        change (ptsTo sretPtr .full sretInit ∗ grisuDecodedOwn decPtr ddq d ∗
          ptsTo bufPtr .full (digitsToAscii rev.reverse) ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 (rev.length + 1)) (bufLen - (rev.length + 1)) ∗
          scratchFrame) ∗ ptsTo (bufPtr + BitVec.ofNat 64 rev.length) .full [BitVec.ofNat 8 (rem * 10 / 2 ^ e + 48)] ⊢
          grisuWeedFrame scratchFrame sretPtr decPtr bufPtr ddq d bufLen sretInit rev (rem * 10 / 2 ^ e)
        unfold grisuWeedFrame; sep_perm) ?_
    exact grisu_blk33_ok envCtx cfg ab onExit scratchFrame sretPtr decPtr bufPtr ddq d bufLen sretInit
      hScratch hsret_len (by omega) (by omega) hexp_lo hexp_hi hexp64
      (by omega) h2e_pos h2e_lt hvF_lt hplus1_lt
      (by rw [hthr_eq]; exact Nat.mul_le_mul_right ulp hdelta4) hthr10_lt hr_lt_thr hdown_lt hbound
  | succ k' ih =>
    intro fFrac rev exp rem thr ulp e plus1 vF delta1 maxKappa exp64
      hScratch hk hff hsret_len hbuf17 hbuf64 hexp_lo hexp_hi hexp64
      he_lo he_hi hrev_ge hulp_eq hthr_eq hthr_le hrem_lt hdelta4 hdelta_lt hplus1_lt
      hvF_lt hpv_le hmk_le hratio
    obtain ⟨fFrac', rfl⟩ : ∃ f, fFrac = f + 1 := ⟨fFrac - 1, by omega⟩
    have h2e_le : 2 ^ e ≤ 2 ^ 60 := Nat.pow_le_pow_right (by omega) he_hi
    have h2e_pos : 0 < 2 ^ e := Nat.pow_pos (by omega)
    have h2e_lt : 2 ^ e < 2 ^ 64 := by omega
    have hrem10_lt : rem * 10 < 2 ^ 64 := by omega
    have hthr10_lt : thr * 10 < 2 ^ 64 := by omega
    have hulp_le_thr : ulp ≤ thr := by
      rw [hthr_eq]; exact Nat.le_trans (by omega : ulp ≤ 4 * ulp) (Nat.mul_le_mul_right ulp hdelta4)
    have hulp10_lt : ulp * 10 < 2 ^ 64 := by omega
    have hv1 : BitVec.ofNat 64 (rev.length - 1) + 0x1#64 = BitVec.ofNat 64 rev.length := by
      rw [bv64_add_ofNat (by omega)]; congr 1; omega
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 31 _ _ rfl _ ?_
    v4_to_term
    refine wpTerm_condBr_false_direct
      (by v4_eval_simp; rw [hv1, bv64_ule_iff hbuf64 (by omega)]; simp [show ¬ (bufLen ≤ rev.length) by omega]) ?_
    v4_norm_args; rw [hv1]
    have hm_rem := bv64_mul10_ofNat hrem10_lt
    have hm_thr := bv64_mul10_ofNat hthr10_lt
    have hm_ulp := bv64_mul10_ofNat hulp10_lt
    have he_mod : (BitVec.ofNat 64 e).toNat % 64 = e := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : e < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    have hq_val : (BitVec.ofNat 64 (rem * 10)) >>> ((BitVec.ofNat 64 e).toNat % 64) =
        BitVec.ofNat 64 (rem * 10 / 2 ^ e) := by
      rw [he_mod]; exact bv64_shr_ofNat hrem10_lt
    have hr_val : (BitVec.ofNat 64 (rem * 10)) &&& BitVec.ofNat 64 (2 ^ e - 1) =
        BitVec.ofNat 64 (rem * 10 % 2 ^ e) := bv64_and_pow2_sub_one hrem10_lt (by omega)
    have hq_lt10 : rem * 10 / 2 ^ e < 10 :=
      Nat.div_lt_of_lt_mul (by have := Nat.mul_lt_mul_of_pos_right hrem_lt (show 0 < 10 by omega); omega)
    have hr_lt2e : rem * 10 % 2 ^ e < 2 ^ e := Nat.mod_lt _ h2e_pos
    have hq_ascii := bv64_digit_ascii hq_lt10
    have haddr : bufPtr + BitVec.ofNat 64 (rev.length - 1) + 0x1#64 =
        bufPtr + BitVec.ofNat 64 rev.length := by
      rw [BitVec.add_assoc, hv1]
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 32 _ _ rfl _ ?_
    v4_skip_pure
    refine wpOps_conseq (grisu_loop_split_uninit (by omega) (by omega))
      (wpOps_cons_store_uninit_erased _ _ _ _ .w8 _ _ _ _ _ _ (bufPtr + BitVec.ofNat 64 rev.length)
        (by v4_eval_simp; exact haddr) ?_)
    v4_norm_args; rw [encodeLE_w8_int8, bv64_shl1_norm, hm_rem.1, hq_val, hq_ascii.1]
    v4_to_term
    by_cases hcont : thr * 10 ≤ rem * 10 % 2 ^ e
    · refine wpTerm_condBr_true_direct
        (by v4_eval_simp; rw [hm_thr.1, hr_val, bv64_ule_iff hthr10_lt (by omega)]; simp [hcont]) ?_
      v4_norm_args; rw [hm_ulp.1, hr_val, bv64_or_zero_left, hm_thr.1]
      rw [grisuFracLoop]
      simp only [show ¬ (rem * 10 % 2 ^ e < thr * 10) by omega, ↓reduceIte]
      refine wpBlockTerm_conseq (by
          change (ptsTo sretPtr .full sretInit ∗ grisuDecodedOwn decPtr ddq d ∗
            ptsTo bufPtr .full (digitsToAscii rev.reverse) ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 (rev.length + 1)) (bufLen - (rev.length + 1)) ∗
            scratchFrame) ∗ ptsTo (bufPtr + BitVec.ofNat 64 rev.length) .full [BitVec.ofNat 8 (rem * 10 / 2 ^ e + 48)] ⊢ _
          exact grisu_loop_push_digit (by omega)) ?_
      have hlen_sub : ((rem * 10 / 2 ^ e :: rev).length - 1) = rev.length := by simp
      rw [← hlen_sub]
      exact ih hScratch (by simp; omega) (by omega) hsret_len hbuf17 hbuf64
        hexp_lo hexp_hi hexp64 he_lo he_hi (by simp; omega)
        (by simp only [List.length_cons, hulp_eq, show rev.length + 1 - (maxKappa + 1) =
              rev.length - (maxKappa + 1) + 1 by omega, Nat.pow_succ])
        (by rw [hthr_eq, Nat.mul_assoc]) hcont hr_lt2e hdelta4 hdelta_lt hplus1_lt
        hvF_lt hpv_le hmk_le hratio
    · refine wpTerm_condBr_false_direct
        (by v4_eval_simp; rw [hm_thr.1, hr_val, bv64_ule_iff hthr10_lt (by omega)]; simp [hcont]) ?_
      v4_norm_args
      rw [bv64_or_zero_left, bv64_or_zero_left, hm_ulp.1, hm_ulp.2, hr_val,
          hm_thr.1, hq_ascii.2, bv64_sub_ofNat (by omega) hthr10_lt]
      rw [grisuFracLoop]
      simp only [show rem * 10 % 2 ^ e < thr * 10 by omega, ↓reduceIte]
      have hdown_lt : (plus1 - vF) * (ulp * 10) + ulp * 10 < 2 ^ 64 := by
        have h1 : (plus1 - vF) * (ulp * 10) ≤ delta1 * (ulp * 10) := Nat.mul_le_mul_right _ hpv_le
        have h2 : delta1 * (ulp * 10) = thr * 10 := by rw [hthr_eq, Nat.mul_assoc]
        have h3 : 4 * (ulp * 10) ≤ thr * 10 := by rw [← h2]; exact Nat.mul_le_mul_right _ hdelta4
        omega
      have hbound : thr * 10 ≤ (rem * 10 / 2 ^ e) * 2 ^ e + rem * 10 % 2 ^ e := by
        have hdiv := Nat.div_add_mod (rem * 10) (2 ^ e); rw [Nat.mul_comm] at hdiv; omega
      refine wpBlockTerm_conseq (by
          change (ptsTo sretPtr .full sretInit ∗ grisuDecodedOwn decPtr ddq d ∗
            ptsTo bufPtr .full (digitsToAscii rev.reverse) ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 (rev.length + 1)) (bufLen - (rev.length + 1)) ∗
            scratchFrame) ∗ ptsTo (bufPtr + BitVec.ofNat 64 rev.length) .full [BitVec.ofNat 8 (rem * 10 / 2 ^ e + 48)] ⊢
            grisuWeedFrame scratchFrame sretPtr decPtr bufPtr ddq d bufLen sretInit rev (rem * 10 / 2 ^ e)
          unfold grisuWeedFrame; sep_perm) ?_
      exact grisu_blk33_ok envCtx cfg ab onExit scratchFrame sretPtr decPtr bufPtr ddq d bufLen sretInit
        hScratch hsret_len (by omega) (by omega) hexp_lo hexp_hi hexp64
        (by omega) h2e_pos h2e_lt hvF_lt hplus1_lt
        (by rw [hthr_eq]; exact Nat.mul_le_mul_right ulp hdelta4) hthr10_lt (by omega) hdown_lt hbound

private theorem grisu_blk30_ok {rev : List Nat} {exp : Int}
    {plus1frac delta1 e plus1 vF maxKappa : Nat} {exp64 : BitVec 64}
    (hScratch : scratchFrame ⊢ |==> allocaRes grisu_l2.allocas ab)
    (hsret_len : sretInit.length = 24)
    (hbuf17 : 17 ≤ bufLen) (hbuf64 : bufLen < 2 ^ 64)
    (hexp_lo : -32768 ≤ exp) (hexp_hi : exp < 32768)
    (hexp64 : exp64.truncate 16 = BitVec.ofInt 16 exp)
    (he_lo : 32 ≤ e) (he_hi : e ≤ 60)
    (hmk_le9 : maxKappa ≤ 9) (hrev_len : rev.length = maxKappa + 1)
    (hdelta_le : delta1 ≤ plus1frac) (hfrac_lt : plus1frac < 2 ^ e)
    (hdelta4 : 4 ≤ delta1) (hdelta_lt : delta1 < plus1) (hplus1_lt : plus1 < 2 ^ 64)
    (hvF_lt : vF + 1 < plus1) (hpv_le : plus1 - vF ≤ delta1)
    (hmk_le : 10 ^ maxKappa * 2 ^ e ≤ plus1) (hratio : plus1 < delta1 * 10 ^ 16) :
    grisuLoopFrame scratchFrame sretPtr decPtr bufPtr ddq d bufLen sretInit rev ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg grisu_l2 ab
        (grisuWpPost ab sretPtr decPtr bufPtr ddq d bufLen sretInit
          (grisuFracLoop exp e (plus1 - vF) 20 plus1frac delta1 1 rev))
        (grisuWpPost ab sretPtr decPtr bufPtr ddq d bufLen sretInit
          (grisuFracLoop exp e (plus1 - vF) 20 plus1frac delta1 1 rev))
        (fun out _ => onExit out) 30
        [.int .w64 bufPtr, .int .w64 (BitVec.ofNat 64 bufLen), .int .w64 (BitVec.ofNat 64 e),
         .int .w64 (BitVec.ofNat 64 (2 ^ e - 1)), .int .w64 (BitVec.ofNat 64 vF),
         .int .w64 sretPtr, .int .w64 exp64, .int .w64 (BitVec.ofNat 64 plus1frac),
         .int .w64 (BitVec.ofNat 64 (2 ^ e)), .int .w64 (BitVec.ofNat 64 maxKappa),
         .int .w64 (BitVec.ofNat 64 plus1), .int .w64 (BitVec.ofNat 64 delta1)] := by
  refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 30 _ _ rfl _ ?_
  v4_to_term
  have hsub : rev.length - 1 = maxKappa := by omega
  refine wpTerm_br_erased _ _ _ _ _ _ _ _ _ ?_
  v4_norm_args; rw [← hsub]
  exact grisu_blk31_ok envCtx cfg ab onExit scratchFrame sretPtr decPtr bufPtr ddq d bufLen sretInit
    (15 - maxKappa) hScratch (by omega) (by omega) hsret_len hbuf17 hbuf64
    hexp_lo hexp_hi hexp64 he_lo he_hi (by omega)
    (by simp [hrev_len]) (by simp) hdelta_le hfrac_lt hdelta4 hdelta_lt hplus1_lt
    hvF_lt hpv_le hmk_le hratio

/-! ## 2. Integral Digit-Generation Loop (`B14..B17`) -/

private theorem grisu_blk14_ok (kappa : Nat) :
    ∀ {rev : List Nat} {exp : Int}
      {rem maxKappa e plus1frac delta1 plus1 vF delta1frac : Nat}
      {vFhi v33 vFlo plusFhi plusFlo v24 exp64 : BitVec 64},
      (scratchFrame ⊢ |==> allocaRes grisu_l2.allocas ab) →
      rev.length + kappa = maxKappa →
      maxKappa ≤ 9 →
      sretInit.length = 24 →
      17 ≤ bufLen → bufLen < 2 ^ 64 →
      -32768 ≤ exp → exp < 32768 →
      exp64.truncate 16 = BitVec.ofInt 16 exp →
      32 ≤ e → e ≤ 60 →
      rem < 10 ^ (kappa + 1) →
      plus1frac < 2 ^ e →
      delta1 ≤ rem * 2 ^ e + plus1frac →
      rem * 2 ^ e + plus1frac ≤ plus1 →
      10 ^ maxKappa * 2 ^ e ≤ plus1 →
      plus1 < delta1 * 10 ^ 16 →
      4 ≤ delta1 → delta1 < plus1 → plus1 < 2 ^ 64 →
      vF + 1 < plus1 → plus1 - vF ≤ delta1 →
      delta1frac = delta1 % 2 ^ e →
      plusFlo + plusFhi = BitVec.ofNat 64 (plus1 - 1) →
      vFlo + vFhi = BitVec.ofNat 64 vF →
      v33 - v24 + BitVec.ofNat 64 plus1 + 1#64 = BitVec.ofNat 64 delta1 →
      grisuLoopFrame scratchFrame sretPtr decPtr bufPtr ddq d bufLen sretInit rev ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg grisu_l2 ab
          (grisuWpPost ab sretPtr decPtr bufPtr ddq d bufLen sretInit
            (match grisuIntLoop exp e plus1frac delta1 (plus1 - vF) kappa rem rev with
             | .inl res => res
             | .inr revOut => grisuFracLoop exp e (plus1 - vF) 20 plus1frac delta1frac 1 revOut))
          (grisuWpPost ab sretPtr decPtr bufPtr ddq d bufLen sretInit
            (match grisuIntLoop exp e plus1frac delta1 (plus1 - vF) kappa rem rev with
             | .inl res => res
             | .inr revOut => grisuFracLoop exp e (plus1 - vF) 20 plus1frac delta1frac 1 revOut))
          (fun out _ => onExit out) 14
          [.int .w64 vFhi, .int .w64 bufPtr, .int .w64 (BitVec.ofNat 64 bufLen),
           .int .w64 (BitVec.ofNat 64 e), .int .w64 (BitVec.ofNat 64 (2 ^ e - 1)),
           .int .w64 v33, .int .w64 vFlo, .int .w64 (BitVec.ofNat 64 vF),
           .int .w64 sretPtr, .int .w64 exp64, .int .w64 (BitVec.ofNat 64 plus1frac),
           .int .w64 (BitVec.ofNat 64 (2 ^ e)), .int .w64 (BitVec.ofNat 64 rev.length),
           .int .w64 (BitVec.ofNat 64 plus1), .int .w64 plusFhi, .int .w64 plusFlo,
           .int .w64 (BitVec.ofNat 64 delta1frac), .int .w64 v24,
           .int .w64 (BitVec.ofNat 64 delta1), .int .w64 (BitVec.ofNat 64 rem),
           .int .w64 (BitVec.ofNat 64 (10 ^ kappa)), .int .w64 (BitVec.ofNat 64 maxKappa),
           .int .w64 0xcccccccd#64] := by
  induction kappa with
  | zero =>
    intro rev exp rem maxKappa e plus1frac delta1 plus1 vF delta1frac
      vFhi v33 vFlo plusFhi plusFlo v24 exp64
      hScratch hrev_k hmk9 hsret_len hbuf17 hbuf64 hexp_lo hexp_hi hexp64
      he_lo he_hi hrem_lt hfrac_lt hdelta_le_rem hrem_le_p1 hmk_le hratio
      hdelta4 hdelta_lt hplus1_lt hvF_lt hpv_le hdf_eq hplusF hvF_bv hdelta_bv
    have hrem10 : rem < 10 := by simpa using hrem_lt
    have h2e_pos : 0 < 2 ^ e := Nat.pow_pos (by omega)
    have h2e_lt : 2 ^ e < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
    have hne_buf : (BitVec.ofNat 64 bufLen == BitVec.ofNat 64 rev.length) = false := by
      simp only [beq_eq_false_iff_ne]
      intro h; have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbuf64,
          Nat.mod_eq_of_lt (by omega : rev.length < 2 ^ 64)] at this; omega
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 14 _ _ rfl _ ?_
    v4_to_term
    refine wpTerm_condBr_false_direct (by v4_eval_simp; exact hne_buf) ?_
    v4_norm_args
    have hdm := bv32_div_mod_ofNat (rem := rem) (tenK := 1) (by omega) (by omega) (by decide)
    dsimp only at hdm
    simp only [Nat.pow_zero, Nat.div_one, Nat.mod_one] at hdm ⊢
    have hq_ascii : (BitVec.ofNat 32 rem + 0x30#32).truncate 8 = BitVec.ofNat 8 (rem + 48) ∧
        (BitVec.ofNat 32 rem + 0x30#32).zeroExtend 64 = BitVec.ofNat 64 (rem + 48) := by
      constructor
      · apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate_eq_setWidth]
      · apply BitVec.eq_of_toNat_eq; simp; omega
    have hz0 : (BitVec.ofNat 32 0).zeroExtend 64 = BitVec.ofNat 64 0 := by decide
    have hshl0 : (BitVec.ofNat 64 0) <<< ((BitVec.ofNat 64 e).toNat % 64) = BitVec.ofNat 64 0 := by
      apply BitVec.eq_of_toNat_eq; simp
    have hadd0 : BitVec.ofNat 64 0 + BitVec.ofNat 64 plus1frac = BitVec.ofNat 64 plus1frac := by
      rw [bv64_add_ofNat (by omega), Nat.zero_add]
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 15 _ _ rfl _ ?_
    v4_skip_pure
    refine wpOps_conseq (grisu_loop_split_uninit (by omega) (by omega))
      (wpOps_cons_store_uninit_erased _ _ _ _ .w8 _ _ _ _ _ _ (bufPtr + BitVec.ofNat 64 rev.length)
        (by v4_eval_simp) ?_)
    v4_norm_args; rw [encodeLE_w8_int8, hdm.1, hq_ascii.1]
    v4_to_term
    by_cases hstop : plus1frac < delta1
    · refine wpTerm_condBr_true_direct
        (by v4_eval_simp; rw [hdm.2, hz0, hshl0, hadd0, bv64_ult_iff (by omega) (by omega)]; simp [hstop]) ?_
      v4_norm_args; rw [hdm.2, hz0, hshl0, hadd0, hq_ascii.2, bv64_sub_ofNat (by omega) (by omega)]
      simp only [grisuIntLoop, hstop, ↓reduceIte]
      have h1_mul : 1 * 2 ^ e = 2 ^ e := Nat.one_mul _
      rw [← h1_mul]
      refine wpBlockTerm_conseq (by
          change (ptsTo sretPtr .full sretInit ∗ grisuDecodedOwn decPtr ddq d ∗
            ptsTo bufPtr .full (digitsToAscii rev.reverse) ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 (rev.length + 1)) (bufLen - (rev.length + 1)) ∗
            scratchFrame) ∗ ptsTo (bufPtr + BitVec.ofNat 64 rev.length) .full [BitVec.ofNat 8 (rem + 48)] ⊢
            grisuWeedFrame scratchFrame sretPtr decPtr bufPtr ddq d bufLen sretInit rev rem
          unfold grisuWeedFrame; sep_perm) ?_
      exact grisu_blk19_ok envCtx cfg ab onExit scratchFrame sretPtr decPtr bufPtr ddq d bufLen sretInit
        hScratch hsret_len (by omega) (by omega) hexp_lo hexp_hi hexp64
        (by omega) he_lo he_hi (by omega) (by omega) (by rw [h1_mul]; exact h2e_lt)
        hvF_lt hplus1_lt hdelta4 (by omega) hstop (by omega)
        (by rw [h1_mul]; exact hdelta_le_rem) (by omega) hplusF hvF_bv hdelta_bv
    · refine wpTerm_condBr_false_direct
        (by v4_eval_simp; rw [hdm.2, hz0, hshl0, hadd0, bv64_ult_iff (by omega) (by omega)]; simp [hstop]) ?_
      v4_norm_args; rw [hdm.2, hz0]
      simp only [grisuIntLoop, hstop, ↓reduceIte]
      refine wpBlockTerm_conseq (by
          change (ptsTo sretPtr .full sretInit ∗ grisuDecodedOwn decPtr ddq d ∗
            ptsTo bufPtr .full (digitsToAscii rev.reverse) ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 (rev.length + 1)) (bufLen - (rev.length + 1)) ∗
            scratchFrame) ∗ ptsTo (bufPtr + BitVec.ofNat 64 rev.length) .full [BitVec.ofNat 8 (rem + 48)] ⊢ _
          exact grisu_loop_push_digit (by omega)) ?_
      refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 16 _ _ rfl _ ?_
      v4_to_term
      have heq_mk : rev.length = maxKappa := by omega
      have hdf_val : delta1frac = delta1 := by rw [hdf_eq]; exact Nat.mod_eq_of_lt (by omega)
      refine wpTerm_condBr_true_direct (by v4_eval_simp; rw [heq_mk]; simp) ?_
      v4_norm_args; rw [heq_mk]
      rw [hdf_val]
      exact grisu_blk30_ok envCtx cfg ab onExit scratchFrame sretPtr decPtr bufPtr ddq d bufLen sretInit
        hScratch hsret_len hbuf17 hbuf64 hexp_lo hexp_hi hexp64 he_lo he_hi
        hmk9 (by simp [heq_mk]) (by omega) hfrac_lt hdelta4 hdelta_lt hplus1_lt
        hvF_lt hpv_le hmk_le hratio
  | succ kappa' ih =>
    intro rev exp rem maxKappa e plus1frac delta1 plus1 vF delta1frac
      vFhi v33 vFlo plusFhi plusFlo v24 exp64
      hScratch hrev_k hmk9 hsret_len hbuf17 hbuf64 hexp_lo hexp_hi hexp64
      he_lo he_hi hrem_lt hfrac_lt hdelta_le_rem hrem_le_p1 hmk_le hratio
      hdelta4 hdelta_lt hplus1_lt hvF_lt hpv_le hdf_eq hplusF hvF_bv hdelta_bv
    have htk_pos : 0 < 10 ^ (kappa' + 1) := Nat.pow_pos (by omega)
    have htk_le9 : 10 ^ (kappa' + 1) ≤ 10 ^ 9 := Nat.pow_le_pow_right (by omega) (by omega)
    have htk_lt32 : 10 ^ (kappa' + 1) < 2 ^ 32 := by
      have : 10 ^ 9 < 2 ^ 32 := by decide
      omega
    have hrem_lt32 : rem < 2 ^ 32 := by
      have h2 : rem * 2 ^ e ≤ plus1 := by omega
      have h3 : 2 ^ 32 ≤ 2 ^ e := Nat.pow_le_pow_right (by omega) he_lo
      have h4 : rem * 2 ^ 32 ≤ rem * 2 ^ e := Nat.mul_le_mul_left rem h3
      have h5 : 2 ^ 32 * 2 ^ 32 = 2 ^ 64 := by decide
      exact Nat.lt_of_mul_lt_mul_right (by omega : rem * 2 ^ 32 < 2 ^ 32 * 2 ^ 32)
    have hq_lt10 : rem / 10 ^ (kappa' + 1) < 10 := by
      have hpow : 10 ^ (kappa' + 1 + 1) = 10 ^ (kappa' + 1) * 10 := Nat.pow_succ _ _
      rw [hpow] at hrem_lt; exact Nat.div_lt_of_lt_mul hrem_lt
    have hr_lt_tk : rem % 10 ^ (kappa' + 1) < 10 ^ (kappa' + 1) := Nat.mod_lt _ htk_pos
    have hdiv_eq : rem / 10 ^ (kappa' + 1) * 10 ^ (kappa' + 1) + rem % 10 ^ (kappa' + 1) = rem := by
      have := Nat.div_add_mod rem (10 ^ (kappa' + 1)); rw [Nat.mul_comm] at this; exact this
    have hr_le_rem : rem % 10 ^ (kappa' + 1) ≤ rem := Nat.mod_le _ _
    have hr_shl_le : rem % 10 ^ (kappa' + 1) * 2 ^ e + plus1frac ≤ plus1 := by
      have := Nat.mul_le_mul_right (2 ^ e) hr_le_rem; omega
    have htk_e_lt : 10 ^ (kappa' + 1) * 2 ^ e < 2 ^ 64 := by
      have h1 : 10 ^ (kappa' + 1) ≤ 10 ^ maxKappa := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 := Nat.mul_le_mul_right (2 ^ e) h1; omega
    have hne_buf : (BitVec.ofNat 64 bufLen == BitVec.ofNat 64 rev.length) = false := by
      simp only [beq_eq_false_iff_ne]
      intro h; have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbuf64,
          Nat.mod_eq_of_lt (by omega : rev.length < 2 ^ 64)] at this; omega
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 14 _ _ rfl _ ?_
    v4_to_term
    refine wpTerm_condBr_false_direct (by v4_eval_simp; exact hne_buf) ?_
    v4_norm_args
    have hdm := bv32_div_mod_ofNat hrem_lt32 htk_pos htk_lt32
    dsimp only at hdm
    have hq_ascii : (BitVec.ofNat 32 (rem / 10 ^ (kappa' + 1)) + 0x30#32).truncate 8 =
        BitVec.ofNat 8 (rem / 10 ^ (kappa' + 1) + 48) ∧
        (BitVec.ofNat 32 (rem / 10 ^ (kappa' + 1)) + 0x30#32).zeroExtend 64 =
        BitVec.ofNat 64 (rem / 10 ^ (kappa' + 1) + 48) := by
      constructor
      · apply BitVec.eq_of_toNat_eq
        simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      · apply BitVec.eq_of_toNat_eq
        simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
        have hq10 : rem / 10 ^ (kappa' + 1) < 10 := hq_lt10
        generalize rem / 10 ^ (kappa' + 1) = q at hq10 ⊢; omega
    have hr_zext : (BitVec.ofNat 32 (rem % 10 ^ (kappa' + 1))).zeroExtend 64 =
        BitVec.ofNat 64 (rem % 10 ^ (kappa' + 1)) := by
      apply BitVec.eq_of_toNat_eq; simp; omega
    have he_mod : (BitVec.ofNat 64 e).toNat % 64 = e := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : e < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    have hr_shl : BitVec.ofNat 64 (rem % 10 ^ (kappa' + 1)) <<< ((BitVec.ofNat 64 e).toNat % 64) =
        BitVec.ofNat 64 (rem % 10 ^ (kappa' + 1) * 2 ^ e) := by
      rw [he_mod]; exact bv64_shl_ofNat (by omega) (by omega)
    have hp1r_add : BitVec.ofNat 64 (rem % 10 ^ (kappa' + 1) * 2 ^ e) + BitVec.ofNat 64 plus1frac =
        BitVec.ofNat 64 (rem % 10 ^ (kappa' + 1) * 2 ^ e + plus1frac) :=
      bv64_add_ofNat (by omega)
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 15 _ _ rfl _ ?_
    v4_skip_pure
    refine wpOps_conseq (grisu_loop_split_uninit (by omega) (by omega))
      (wpOps_cons_store_uninit_erased _ _ _ _ .w8 _ _ _ _ _ _ (bufPtr + BitVec.ofNat 64 rev.length)
        (by v4_eval_simp) ?_)
    v4_norm_args; rw [encodeLE_w8_int8, hdm.1, hq_ascii.1]
    v4_to_term
    by_cases hstop : rem % 10 ^ (kappa' + 1) * 2 ^ e + plus1frac < delta1
    · refine wpTerm_condBr_true_direct
        (by v4_eval_simp; rw [hdm.2, hr_zext, hr_shl, hp1r_add, bv64_ult_iff (by omega) (by omega)]; simp [hstop]) ?_
      v4_norm_args; rw [hdm.2, hr_zext, hr_shl, hp1r_add, hq_ascii.2, bv64_sub_ofNat (by omega) (by omega)]
      rw [grisuIntLoop]; simp only [hstop, ↓reduceIte]
      have hbound : delta1 ≤ rem / 10 ^ (kappa' + 1) * (10 ^ (kappa' + 1) * 2 ^ e) +
          (rem % 10 ^ (kappa' + 1) * 2 ^ e + plus1frac) := by
        have h1 : (rem / 10 ^ (kappa' + 1) * 10 ^ (kappa' + 1) + rem % 10 ^ (kappa' + 1)) * 2 ^ e =
            rem * 2 ^ e := congrArg (· * 2 ^ e) hdiv_eq
        rw [Nat.add_mul, Nat.mul_assoc] at h1; omega
      refine wpBlockTerm_conseq (by
          change (ptsTo sretPtr .full sretInit ∗ grisuDecodedOwn decPtr ddq d ∗
            ptsTo bufPtr .full (digitsToAscii rev.reverse) ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 (rev.length + 1)) (bufLen - (rev.length + 1)) ∗
            scratchFrame) ∗ ptsTo (bufPtr + BitVec.ofNat 64 rev.length) .full [BitVec.ofNat 8 (rem / 10 ^ (kappa' + 1) + 48)] ⊢
            grisuWeedFrame scratchFrame sretPtr decPtr bufPtr ddq d bufLen sretInit rev (rem / 10 ^ (kappa' + 1))
          unfold grisuWeedFrame; sep_perm) ?_
      exact grisu_blk19_ok envCtx cfg ab onExit scratchFrame sretPtr decPtr bufPtr ddq d bufLen sretInit
        hScratch hsret_len (by omega) (by omega) hexp_lo hexp_hi hexp64
        (by omega) he_lo he_hi (by omega) htk_le9 htk_e_lt hvF_lt hplus1_lt hdelta4 (by omega) hstop
        (by omega) hbound rfl hplusF hvF_bv hdelta_bv
    · refine wpTerm_condBr_false_direct
        (by v4_eval_simp; rw [hdm.2, hr_zext, hr_shl, hp1r_add, bv64_ult_iff (by omega) (by omega)]; simp [hstop]) ?_
      v4_norm_args; rw [hdm.2, hr_zext]
      rw [grisuIntLoop]; simp only [hstop, ↓reduceIte]
      refine wpBlockTerm_conseq (by
          change (ptsTo sretPtr .full sretInit ∗ grisuDecodedOwn decPtr ddq d ∗
            ptsTo bufPtr .full (digitsToAscii rev.reverse) ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 (rev.length + 1)) (bufLen - (rev.length + 1)) ∗
            scratchFrame) ∗ ptsTo (bufPtr + BitVec.ofNat 64 rev.length) .full [BitVec.ofNat 8 (rem / 10 ^ (kappa' + 1) + 48)] ⊢ _
          exact grisu_loop_push_digit (by omega)) ?_
      have hne_mk : (BitVec.ofNat 64 maxKappa == BitVec.ofNat 64 rev.length) = false := by
        simp only [beq_eq_false_iff_ne]
        intro h; have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : maxKappa < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : rev.length < 2 ^ 64)] at this; omega
      refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 16 _ _ rfl _ ?_
      v4_to_term
      refine wpTerm_condBr_false_direct (by v4_eval_simp; exact hne_mk) ?_
      v4_norm_args
      have hge10 : (0xa#32 : BitVec 32).ule ((BitVec.ofNat 64 (10 ^ (kappa' + 1))).truncate 32) = true := by
        simp only [BitVec.ule_eq_decide, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
          decide_eq_true_eq]
        rw [Nat.mod_eq_of_lt (by omega : 10 ^ (kappa' + 1) < 2 ^ 64), Nat.mod_eq_of_lt htk_lt32]
        have h10 : 10 ^ 1 ≤ 10 ^ (kappa' + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hdiv10 : (((((BitVec.ofNat 64 (10 ^ (kappa' + 1))).truncate 32).zeroExtend 64 *
          ((0xcccccccd#64 : BitVec 64).truncate 32).zeroExtend 64) >>> ((0x23#64 : BitVec 64).toNat % 64)).truncate 32).zeroExtend 64 =
          BitVec.ofNat 64 (10 ^ kappa') := by
        have hc : (0xcccccccd#64 : BitVec 64).truncate 32 = 0xcccccccd#32 := by decide
        have h35 : ((0x23#64 : BitVec 64).toNat % 64) = 35 := by decide
        rw [hc, h35, magic_div_10_pow (k := kappa') (by omega)]
        apply BitVec.eq_of_toNat_eq
        have hpow_lt : 10 ^ kappa' < 2 ^ 32 := by
          have : 10 ^ kappa' ≤ 10 ^ (kappa' + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
      have hinc : BitVec.ofNat 64 rev.length + 0x1#64 = BitVec.ofNat 64 (rem / 10 ^ (kappa' + 1) :: rev).length := by
        rw [bv64_add_ofNat (by omega)]; simp
      refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 17 _ _ rfl _ ?_
      v4_to_term
      refine wpTerm_condBr_true_direct (by v4_eval_simp; exact hge10) ?_
      v4_norm_args; rw [hinc, hdiv10]
      exact ih hScratch (by simp; omega) hmk9 hsret_len hbuf17 hbuf64
        hexp_lo hexp_hi hexp64 he_lo he_hi hr_lt_tk hfrac_lt (by omega) hr_shl_le hmk_le hratio
        hdelta4 hdelta_lt hplus1_lt hvF_lt hpv_le hdf_eq hplusF hvF_bv hdelta_bv

/-! ## 3. Top-Level Entry Proof (`B00..B13` → `grisu_v4_wp`) -/

private theorem grisu_exp16_eq {maxKappa : Nat} {ck expVal : Int}
    (hexp : expVal = (maxKappa : Int) - ck + 1) :
    (((BitVec.ofNat 64 maxKappa).truncate 32 -
      ((BitVec.ofInt 16 ck).zeroExtend 64).truncate 32 + 0x1#32).zeroExtend 64).truncate 16 =
      BitVec.ofInt 16 expVal := by
  have h := grisu_exp_trunc16_eq hexp
  have htr : ∀ x : BitVec 64, (x.truncate 32).truncate 16 = x.truncate 16 := fun x => by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate_eq_setWidth]
  rw [← htr]; exact h

public theorem grisu_v4_wp {pow10Addr : BitVec 64}
    (hv : DecodedValid d)
    (hsret_len : sretInit.length = 24)
    (hbuf17 : 17 ≤ bufLen) (hbuf64 : bufLen < 2 ^ 64) :
    (ptsTo sretPtr .full sretInit ∗
     grisuDecodedOwn decPtr ddq d ∗
     ptsToUninit bufPtr bufLen ∗
     ptsTo (envCtx.symAddr 0) .discarded (Arm64.leBytes64 pow10Addr) ∗
     ptsTo pow10Addr .discarded grisuCachedPow10Bytes ∗
     allocaRes grisu_l2.allocas ab) ⊢
      wpFnTerm arm64V4Arch .erased envCtx cfg grisu_l2 ab
        (grisuWpPost ab sretPtr decPtr bufPtr ddq d bufLen sretInit (grisuShortest d))
        (grisuWpPost ab sretPtr decPtr bufPtr ddq d bufLen sretInit (grisuShortest d))
        (fun out _ => onExit out)
        [.int .w64 decPtr, .int .w64 bufPtr, .int .w64 (BitVec.ofNat 64 bufLen), .int .w64 sretPtr] := by
  have hdec_sl := grisu_read_decoded_slices d
  have hgb := decodedValid_grisu_bounds hv
  dsimp only at hgb
  obtain ⟨lz, hlz_def⟩ : ∃ x, x = leadingZeros64 (d.mant + d.plus) := ⟨_, rfl⟩
  obtain ⟨gamma, hgamma_def⟩ : ∃ x : Int, x = -32 - (d.exp - (lz : Int)) - 64 := ⟨_, rfl⟩
  obtain ⟨idx, hidx_def⟩ : ∃ x, x = ((gamma - (-1087)) * 80 / 2126).toNat := ⟨_, rfl⟩
  rcases hrow_def : grisuCachedPow10[idx]! with ⟨cf, ce, ck⟩
  obtain ⟨e, he_def⟩ : ∃ x, x = (-(d.exp - (lz : Int) + ce + 64)).toNat := ⟨_, rfl⟩
  obtain ⟨plusF, hplusF_def⟩ : ∃ x, x = ((d.mant + d.plus) * 2 ^ lz * cf) / 2 ^ 64 + (((d.mant + d.plus) * 2 ^ lz * cf) % 2 ^ 64) / 2 ^ 63 := ⟨_, rfl⟩
  obtain ⟨minusF, hminusF_def⟩ : ∃ x, x = ((d.mant - d.minus) * 2 ^ lz * cf) / 2 ^ 64 + (((d.mant - d.minus) * 2 ^ lz * cf) % 2 ^ 64) / 2 ^ 63 := ⟨_, rfl⟩
  obtain ⟨vF, hvF_def⟩ : ∃ x, x = (d.mant * 2 ^ lz * cf) / 2 ^ 64 + ((d.mant * 2 ^ lz * cf) % 2 ^ 64) / 2 ^ 63 := ⟨_, rfl⟩
  obtain ⟨plus1, hplus1_def⟩ : ∃ x, x = plusF + 1 := ⟨_, rfl⟩
  obtain ⟨minus1, hminus1_def⟩ : ∃ x, x = minusF - 1 := ⟨_, rfl⟩
  obtain ⟨delta1, hdelta1_def⟩ : ∃ x, x = plus1 - minus1 := ⟨_, rfl⟩
  obtain ⟨plus1int, hplus1int_def⟩ : ∃ x, x = plus1 / 2 ^ e := ⟨_, rfl⟩
  obtain ⟨plus1frac, hplus1frac_def⟩ : ∃ x, x = plus1 % 2 ^ e := ⟨_, rfl⟩
  rcases hmp_def : maxPow10NoMoreThan plus1int with ⟨maxKappa, tenMax⟩
  obtain ⟨expVal, hexpVal_def⟩ : ∃ x : Int, x = (maxKappa : Int) - ck + 1 := ⟨_, rfl⟩
  rw [← hlz_def, ← hgamma_def, ← hidx_def, hrow_def] at hgb; dsimp only at hgb
  rw [← he_def, ← hplusF_def, ← hminusF_def, ← hvF_def, ← hplus1_def, ← hminus1_def,
      ← hdelta1_def, ← hplus1int_def, hmp_def] at hgb; dsimp only at hgb
  rcases hgb with ⟨hlz_b, hlz_s, ⟨hidx_lt, hgam_lo, hgam_hi⟩, ⟨he_lo, he_hi, hsum⟩,
    ⟨hck_lo, hck_hi, hce_lo, hce_hi⟩, ⟨hplusF_ge, hplus1_lt, hminusF_ge, hmv, hvp⟩,
    ⟨hdelta4, hdelta_lt, hpv_le, hratio⟩, ⟨hp1i_pos, hp1i_lt⟩, ⟨hmk9, htm_eq, hmk_lo, hmk_hi⟩⟩
  have hpure_eq : grisuShortest d =
      (match grisuIntLoop expVal e plus1frac delta1 (plus1 - vF) maxKappa plus1int [] with
       | .inl res => res
       | .inr revOut => grisuFracLoop expVal e (plus1 - vF) 20 plus1frac (delta1 % 2 ^ e) 1 revOut) := by
    unfold grisuShortest
    dsimp only [DiyFp.normalize, DiyFp.normalizeTo, DiyFp.mul, grisuCachedPower]
    have hed : (d.exp - (d.exp - (leadingZeros64 (d.mant + d.plus) : Int))).toNat =
        leadingZeros64 (d.mant + d.plus) := by omega
    simp only [hed]
    rw [← hlz_def, ← hgamma_def, ← hidx_def, hrow_def]; dsimp only
    rw [← he_def, ← hplusF_def, ← hminusF_def, ← hvF_def, ← hplus1_def, ← hminus1_def,
        ← hdelta1_def, ← hplus1int_def, ← hplus1frac_def, hmp_def]; dsimp only
    rw [← hexpVal_def]; rfl
  rw [hpure_eq]
  change _ ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg grisu_l2 ab _ _ _ 0 _
  -- Extract pure bounds from `grisuDecodedOwn` and `allocaRes`
  have halloc_eq : allocaRes grisu_l2.allocas ab =
      (⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 32 ∗ emp) :=
    allocaRes_singleton { size := 32, align := 8 } ab
  refine wpBlockTerm_conseq (by
      unfold grisuDecodedOwn; rw [halloc_eq]
      sep_perm :
      _ ⊢ ⌜decPtr.toNat + 27 ≤ 2 ^ 64⌝ ∗ ⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗
          (ptsTo decPtr ddq (grisuDecodedBytes d) ∗ ptsTo sretPtr .full sretInit ∗
           ptsToUninit bufPtr bufLen ∗ ptsTo (envCtx.symAddr 0) .discarded (Arm64.leBytes64 pow10Addr) ∗
           ptsTo pow10Addr .discarded grisuCachedPow10Bytes ∗ ptsToUninit (ab 0) 32)) ?_
  refine pure_sepConj_elim_left fun hdec_bnd => pure_sepConj_elim_left fun hab_bnd => ?_
  -- B00: load d.mant at decPtr + 0
  have hmant_ne0 : (BitVec.ofNat 64 d.mant == 0#64) = false := by
    simp only [beq_eq_false_iff_ne]
    intro h; have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hv.hhi_lt; omega)] at this
    change d.mant = 0 at this; have := hv.hmant_ge; omega
  refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 0 _ _ rfl _ ?_
  v4_skip_pure
  refine wpOps_cons_load_ro_erased _ _ _ _ .w64 _ _ _ _ _ decPtr ddq (grisuDecodedBytes d) 0
    (Arm64.leBytes64 (BitVec.ofNat 64 d.mant))
    (by v4_eval_simp; simp) (by simp [MemW.bytes]) hdec_sl.1 ?_
  rw [decodeLE_w64_leBytes64]; v4_to_term
  refine wpTerm_condBr_false_direct (by v4_eval_simp; exact hmant_ne0) ?_
  v4_norm_args
  -- B01: load d.minus at decPtr + 8
  have hminus_ne0 : (BitVec.ofNat 64 d.minus == 0#64) = false := by rw [hv.hminus_eq]; decide
  refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 1 _ _ rfl _ ?_
  v4_skip_pure
  refine wpOps_cons_load_ro_erased _ _ _ _ .w64 _ _ _ _ _ decPtr ddq (grisuDecodedBytes d) 8
    (Arm64.leBytes64 (BitVec.ofNat 64 d.minus))
    (by v4_eval_simp) (by simp [MemW.bytes]) hdec_sl.2.1 ?_
  rw [decodeLE_w64_leBytes64]; v4_to_term
  refine wpTerm_condBr_false_direct (by v4_eval_simp; exact hminus_ne0) ?_
  v4_norm_args
  -- B02: load d.plus at decPtr + 16
  have hplus_ne0 : (BitVec.ofNat 64 d.plus == 0#64) = false := by
    rcases hv.hplus_bounds with h | h <;> (rw [h]; decide)
  refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 2 _ _ rfl _ ?_
  v4_skip_pure
  refine wpOps_cons_load_ro_erased _ _ _ _ .w64 _ _ _ _ _ decPtr ddq (grisuDecodedBytes d) 16
    (Arm64.leBytes64 (BitVec.ofNat 64 d.plus))
    (by v4_eval_simp) (by simp [MemW.bytes]) hdec_sl.2.2.1 ?_
  rw [decodeLE_w64_leBytes64]; v4_to_term
  refine wpTerm_condBr_false_direct (by v4_eval_simp; exact hplus_ne0) ?_
  v4_norm_args
  -- B03: d.plus + d.mant (no overflow)
  have hpm_add : BitVec.ofNat 64 d.plus + BitVec.ofNat 64 d.mant = BitVec.ofNat 64 (d.mant + d.plus) := by
    rw [bv64_add_ofNat (by have := hv.hhi_lt; omega), Nat.add_comm]
  have hpm_ovf : decide (2 ^ 64 ≤ (BitVec.ofNat 64 d.plus).toNat + (BitVec.ofNat 64 d.mant).toNat) = false := by
    simp only [decide_eq_false_iff_not, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := hv.hhi_lt; omega : d.plus < 2 ^ 64),
      Nat.mod_eq_of_lt (by have := hv.hhi_lt; omega : d.mant < 2 ^ 64)]
    have := hv.hhi_lt; omega
  refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 3 _ _ rfl _ ?_
  v4_to_term
  refine wpTerm_condBr_false_direct (by v4_eval_simp; exact hpm_ovf) ?_
  v4_norm_args; rw [hpm_add]
  -- B04: d.mant - d.minus (no borrow)
  have hmm_sub : BitVec.ofNat 64 d.mant - BitVec.ofNat 64 d.minus = BitVec.ofNat 64 (d.mant - d.minus) :=
    bv64_sub_ofNat (by have := hv.hmant_ge; have := hv.hminus_eq; omega) (by have := hv.hhi_lt; omega)
  refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 4 _ _ rfl _ ?_
  v4_to_term
  refine wpTerm_condBr_false_direct
    (by v4_eval_simp; rw [bv64_ult_iff (by have := hv.hhi_lt; omega) (by have := hv.hminus_eq; omega)]
        have := hv.hmant_ge; have := hv.hminus_eq; simp [show ¬ (d.mant < d.minus) by omega]) ?_
  v4_norm_args; rw [hmm_sub]
  -- B05: bufLen ≤ 16 is false
  refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 5 _ _ rfl _ ?_
  v4_to_term
  refine wpTerm_condBr_false_direct
    (by v4_eval_simp; rw [bv64_ule_iff hbuf64 (by decide)]; simp [show ¬ (bufLen ≤ 16) by omega]) ?_
  v4_norm_args
  -- B06: (d.mant + d.plus) >>> 61 == 0
  have hshr61 : (BitVec.ofNat 64 (d.mant + d.plus) >>> 61 != 0#64) = false := by
    rw [bv64_shr_ofNat (by have := hv.hhi_lt; omega),
        show (d.mant + d.plus) / 2 ^ 61 = 0 by have := hv.hhi_lt; omega]; decide
  refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 6 _ _ rfl _ ?_
  v4_to_term
  refine wpTerm_condBr_false_direct (by v4_eval_simp; exact hshr61) ?_
  v4_norm_args
  -- B07: clz, load d.exp, shift minus0, scratch stores into ab 0 + {8, 16, 24}
  have hclz : bvClz (BitVec.ofNat 64 (d.mant + d.plus)) = lz := by
    rw [hlz_def]; exact bvClz_eq_leadingZeros64 (by have := hv.hhi_lt; omega)
  have hlz_mod : (BitVec.ofNat 64 lz).toNat % 64 = lz := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : lz < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hm_lt_p : (d.mant - d.minus) * 2 ^ lz < 2 ^ 64 := by
    have h1 := Nat.mul_le_mul_right (2 ^ lz) (show d.mant - d.minus ≤ d.mant + d.plus by omega)
    exact Nat.lt_of_le_of_lt h1 hlz_s.2
  have hv_lt_p : d.mant * 2 ^ lz < 2 ^ 64 := by
    have h1 := Nat.mul_le_mul_right (2 ^ lz) (show d.mant ≤ d.mant + d.plus by omega)
    exact Nat.lt_of_le_of_lt h1 hlz_s.2
  have hm_shl : BitVec.ofNat 64 (d.mant - d.minus) <<< ((BitVec.ofNat 64 lz).toNat % 64) =
      BitVec.ofNat 64 ((d.mant - d.minus) * 2 ^ lz) := by
    rw [hlz_mod]; exact bv64_shl_ofNat (by have := hv.hhi_lt; omega) (by omega)
  have hm_shr : BitVec.ofNat 64 ((d.mant - d.minus) * 2 ^ lz) >>> ((BitVec.ofNat 64 lz).toNat % 64) =
      BitVec.ofNat 64 (d.mant - d.minus) := by
    rw [hlz_mod, bv64_shr_ofNat hm_lt_p, Nat.mul_div_cancel _ (Nat.pow_pos (by omega))]
  have hab24 : ab 0 + BitVec.ofInt 64 32 + 0xfffffffffffffff8#64 = ab 0 + 24#64 := by bv_omega
  have hab8 : ab 0 + BitVec.ofInt 64 8 = ab 0 + 8#64 := rfl
  have hab16 : ab 0 + BitVec.ofInt 64 16 = ab 0 + 16#64 := rfl
  refine wpBlockTerm_conseq (Entails.trans
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (grisu_scratch32_split (ab 0))))))) Entails.rfl) ?_
  refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 7 _ _ rfl _ ?_
  v4_skip_pure
  refine wpOps_cons_load_ro_erased _ _ _ _ .w16 _ _ _ _ _ decPtr ddq (grisuDecodedBytes d) 24
    (Arm64.leBytes16 (BitVec.ofInt 16 d.exp))
    (by v4_eval_simp) (by simp [MemW.bytes]) hdec_sl.2.2.2 ?_
  rw [decodeLE_w16_leBytes16]; v4_skip_pure
  refine wpOps_conseq (by sep_perm)
    (wpOps_cons_store_uninit_erased _ _ _ _ .w64 _ _ _ _ _ _ (ab 0 + 8#64)
      (by v4_eval_simp; exact hab8) ?_)
  v4_norm_args; rw [encodeLE_w64_int64]; v4_skip_pure
  refine wpOps_conseq (by sep_perm)
    (wpOps_cons_store_uninit_erased _ _ _ _ .w16 _ _ _ _ _ _ (ab 0 + 16#64)
      (by v4_eval_simp) ?_)
  v4_norm_args; rw [encodeLE_w16_int16]; v4_skip_pure
  refine wpOps_conseq (by sep_perm)
    (wpOps_cons_store_uninit_erased _ _ _ _ .w64 _ _ _ _ _ _ (ab 0 + 24#64)
      (by v4_eval_simp; exact hab24) ?_)
  v4_norm_args; rw [encodeLE_w64_int64, hclz, hm_shl, hm_shr]
  v4_to_term
  refine wpTerm_condBr_false_direct (by v4_eval_simp; simp) ?_
  v4_norm_args
  -- B08: shift v0, overwrite scratch stores at ab 0 + {8, 16, 24}
  have hv_shl : BitVec.ofNat 64 d.mant <<< ((BitVec.ofNat 64 lz).toNat % 64) =
      BitVec.ofNat 64 (d.mant * 2 ^ lz) := by
    rw [hlz_mod]; exact bv64_shl_ofNat (by have := hv.hhi_lt; omega) (by omega)
  have hv_shr : BitVec.ofNat 64 (d.mant * 2 ^ lz) >>> ((BitVec.ofNat 64 lz).toNat % 64) =
      BitVec.ofNat 64 d.mant := by
    rw [hlz_mod, bv64_shr_ofNat hv_lt_p, Nat.mul_div_cancel _ (Nat.pow_pos (by omega))]
  refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 8 _ _ rfl _ ?_
  v4_skip_pure
  refine wpOps_conseq (by sep_perm)
    (wpOps_cons_store_full_erased _ _ _ _ .w64 _ _ _ _ _ _ (ab 0 + 8#64)
      (Arm64.leBytes64 (BitVec.ofNat 64 (d.mant - d.minus)))
      (by v4_eval_simp; exact hab8) rfl ?_)
  v4_norm_args; rw [encodeLE_w64_int64]; v4_skip_pure
  refine wpOps_conseq (by sep_perm)
    (wpOps_cons_store_full_erased _ _ _ _ .w16 _ _ _ _ _ _ (ab 0 + 16#64)
      (Arm64.leBytes16 (BitVec.ofInt 16 d.exp))
      (by v4_eval_simp) rfl ?_)
  v4_norm_args; rw [encodeLE_w16_int16]; v4_skip_pure
  refine wpOps_conseq (by sep_perm)
    (wpOps_cons_store_full_erased _ _ _ _ .w64 _ _ _ _ _ _ (ab 0 + 24#64)
      (Arm64.leBytes64 (BitVec.ofNat 64 (d.mant - d.minus)))
      (by v4_eval_simp; exact hab24) rfl ?_)
  v4_norm_args; rw [encodeLE_w64_int64, hv_shl, hv_shr]
  v4_to_term
  refine wpTerm_condBr_false_direct (by v4_eval_simp; simp) ?_
  v4_norm_args
  -- Bundle the 32B scratch alloca into `scratchFrame` with its reclaim lemma `hScratch`
  let scratchFrame : SepProp :=
    ptsToUninit (ab 0) 8 ∗
    ptsTo (ab 0 + 8#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 d.mant)) ∗
    ptsTo (ab 0 + 16#64) .full (Arm64.leBytes16 (((BitVec.ofInt 16 d.exp).zeroExtend 64).truncate 16)) ∗
    ptsToUninit (ab 0 + 18#64) 6 ∗
    ptsTo (ab 0 + 24#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 d.mant))
  have hScratch : scratchFrame ⊢ |==> allocaRes grisu_l2.allocas ab := by
    rw [halloc_eq]
    refine Entails.trans (grisu_scratch32_reclaim (ab 0) _ _ _) (bupd_mono ?_)
    exact pure_sepConj_intro_left hab_bnd (by sep_perm)
  refine wpBlockTerm_conseq (by
      change _ ⊢ ptsTo (envCtx.symAddr 0) .discarded (Arm64.leBytes64 pow10Addr) ∗
        ptsTo pow10Addr .discarded grisuCachedPow10Bytes ∗
        ptsTo decPtr ddq (grisuDecodedBytes d) ∗ ptsTo sretPtr .full sretInit ∗
        ptsToUninit bufPtr bufLen ∗ scratchFrame
      dsimp only [scratchFrame]; sep_perm) ?_
  -- B09: compute cached power table index idx
  obtain ⟨x80, hx80_def⟩ : ∃ x : Nat, x = ((gamma - (-1087)) * 80).toNat := ⟨_, rfl⟩
  have hx80_le : x80 ≤ 170320 := by omega
  have hx80_bv := grisu_x80_bv_eq hgam_lo hx80_def
  have hx80_div : x80 / 2126 = idx := by omega
  have hmdiv := magic_div_2126 hx80_le
  have hgam_eq := grisu_gamma_ashr16_eq hgamma_def hgam_lo hgam_hi
  have hins1 : bvInsertBits 16 16 (0x000053b0#32 : BitVec 32) 0x00000001#32 = 0x153b0#32 := by decide
  have hins2 : bvInsertBits 16 16 (0x0000c993#32 : BitVec 32) 0x00007b4d#32 = 0x7b4dc993#32 := by decide
  have hv26_eq :
      BitVec.sshiftRight ((0x153b0#32 + BitVec.ofInt 32 gamma * 0x50#32).signExtend 64 *
        (0x7b4dc993#32).signExtend 64) 42 +
      ((0x153b0#32 + BitVec.ofInt 32 gamma * 0x50#32).signExtend 64 *
        (0x7b4dc993#32).signExtend 64) >>> 63 = BitVec.ofNat 64 idx := by
    rw [hx80_bv, ← hx80_div]; exact hmdiv.1
  have hv31_eq : (BitVec.ofNat 64 idx).truncate 32 = BitVec.ofNat 32 idx := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64), Nat.mod_eq_of_lt (by omega : idx < 2 ^ 32)]
  have hv30_eq : BitVec.sshiftRight (BitVec.ofNat 64 idx <<< (32 : Nat)) 32 = BitVec.ofNat 64 idx := by
    rw [bv64_shl32_ashr32_eq_sext32, hv31_eq]; exact grisu_idx_signExtend_eq hidx_lt
  have hnb80 : (0x50#32 : BitVec 32).ult (BitVec.ofNat 32 idx) = false := by
    simp only [BitVec.ult_eq_decide, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 9 _ _ rfl _ ?_
  v4_to_term
  have hb09_norm :
      (0x10#32 : BitVec 32).toNat % 32 = 16 ∧
      (0x2a#64 : BitVec 64).toNat % 64 = 42 ∧
      (0x3f#64 : BitVec 64).toNat % 64 = 63 ∧
      (0x20#64 : BitVec 64).toNat % 64 = 32 := by decide
  refine wpTerm_condBr_false_direct
    (by v4_eval_simp; rw [hb09_norm.1, hb09_norm.2.1, hb09_norm.2.2.1, hgam_eq, hins1, hins2, hv26_eq, hv31_eq]; exact hnb80) ?_
  v4_norm_args; rw [hb09_norm.1, hb09_norm.2.1, hb09_norm.2.2.1, hb09_norm.2.2.2, hgam_eq, hins1, hins2, hv26_eq, hv30_eq]
  -- B10: GOT load + CACHED_POW10[idx] loads + 3 UMULH + compute e, plus1int, plus1frac
  have hp_shl : BitVec.ofNat 64 (d.mant + d.plus) <<< ((BitVec.ofNat 64 lz).toNat % 64) =
      BitVec.ofNat 64 ((d.mant + d.plus) * 2 ^ lz) := by
    rw [hlz_mod]; exact bv64_shl_ofNat (by have := hv.hhi_lt; omega) (by omega)
  have hrow_addr : pow10Addr + (BitVec.ofNat 64 idx <<< ((0x4#64 : BitVec 64).toNat % 64)) =
      pow10Addr + BitVec.ofNat 64 (16 * idx) := by
    rw [show ((0x4#64 : BitVec 64).toNat % 64) = 4 by decide,
        bv64_shl_ofNat (by omega) (by decide), show idx * 2 ^ 4 = 16 * idx by omega]
  have hrow_addr8 : pow10Addr + BitVec.ofNat 64 (16 * idx) + 0x8#64 =
      pow10Addr + BitVec.ofNat 64 (16 * idx + 8) := by
    rw [BitVec.add_assoc, bv64_add_ofNat (by omega)]
  have hrow_addr10 : pow10Addr + BitVec.ofNat 64 (16 * idx) + 0xa#64 =
      pow10Addr + BitVec.ofNat 64 (16 * idx + 10) := by
    rw [BitVec.add_assoc, bv64_add_ofNat (by omega)]
  have hrow_ok := cachedPow10_row_ok hidx_lt
  rw [hrow_def] at hrow_ok; dsimp only at hrow_ok
  refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 10 _ _ rfl _ ?_
  v4_skip_pure
  -- Load 1: GOT slot -> pow10Addr
  refine wpOps_cons_load_erased _ _ _ _ .w64 _ _ _ _ _ (envCtx.symAddr 0) .discarded
    (Arm64.leBytes64 pow10Addr)
    (by v4_eval_simp; rw [BitVec.add_zero]; exact grisu_got_addr_eq _)
    rfl ?_
  rw [decodeLE_w64_leBytes64]; v4_skip_pure
  -- Load 2: CACHED_POW10[idx].f -> cf
  refine wpOps_conseq (by sep_perm)
    (wpOps_cons_load_ro_erased _ _ _ _ .w64 _ _ _ _ _ pow10Addr .discarded grisuCachedPow10Bytes (16 * idx)
      (Arm64.leBytes64 (BitVec.ofNat 64 cf))
      (by v4_eval_simp; exact hrow_addr)
      (by rw [grisuCachedPow10Bytes_len]; simp [MemW.bytes]; omega) hrow_ok.1 ?_)
  rw [decodeLE_w64_leBytes64]; v4_skip_pure
  -- UMULH 1: plusFhi
  refine wpOps_cons_umulh_erased _ _ _ _ _ _ _ _ _ _
    (BitVec.ofNat 64 cf) (BitVec.ofNat 64 ((d.mant + d.plus) * 2 ^ lz))
    (by v4_eval_simp; rw [hp_shl]) ?_
  v4_skip_pure
  -- Load 3: CACHED_POW10[idx].e -> ce
  refine wpOps_cons_load_ro_erased _ _ _ _ .w16 _ _ _ _ _ pow10Addr .discarded grisuCachedPow10Bytes (16 * idx + 8)
    (Arm64.leBytes16 (BitVec.ofInt 16 ce))
    (by v4_eval_simp; rw [hrow_addr]; exact hrow_addr8)
    (by rw [grisuCachedPow10Bytes_len]; simp [MemW.bytes]; omega) hrow_ok.2.1 ?_
  rw [decodeLE_w16_leBytes16]; v4_skip_pure
  -- UMULH 2: minusFhi (v24m)
  refine wpOps_cons_umulh_erased _ _ _ _ _ _ _ _ _ _
    (BitVec.ofNat 64 cf) (BitVec.ofNat 64 ((d.mant - d.minus) * 2 ^ lz))
    (by v4_eval_simp) ?_
  v4_skip_pure
  -- UMULH 3: vFhi
  refine wpOps_cons_umulh_erased _ _ _ _ _ _ _ _ _ _
    (BitVec.ofNat 64 cf) (BitVec.ofNat 64 (d.mant * 2 ^ lz))
    (by v4_eval_simp) ?_
  v4_skip_pure
  -- Load 4: CACHED_POW10[idx].k -> ck
  refine wpOps_cons_load_ro_erased _ _ _ _ .w16 _ _ _ _ _ pow10Addr .discarded grisuCachedPow10Bytes (16 * idx + 10)
    (Arm64.leBytes16 (BitVec.ofInt 16 ck))
    (by v4_eval_simp; rw [hrow_addr]; exact hrow_addr10)
    (by rw [grisuCachedPow10Bytes_len]; simp [MemW.bytes]; omega) hrow_ok.2.2.1 ?_
  rw [decodeLE_w16_leBytes16]; v4_to_term
  -- Drop `.discarded` GOT & CACHED_POW10 resources and assemble `grisuLoopFrame ... []`
  have hdrop_frame :
      ptsTo pow10Addr .discarded grisuCachedPow10Bytes ∗
      ptsTo pow10Addr .discarded grisuCachedPow10Bytes ∗
      ptsTo decPtr ddq (grisuDecodedBytes d) ∗ ptsTo sretPtr .full sretInit ∗
      ptsToUninit bufPtr bufLen ∗ scratchFrame ∗
      ptsTo (envCtx.symAddr 0) .discarded (Arm64.leBytes64 pow10Addr) ⊢
      grisuLoopFrame scratchFrame sretPtr decPtr bufPtr ddq d bufLen sretInit [] := by
    have hnil : ptsTo bufPtr .full (digitsToAscii ([] : List Nat).reverse) = emp := by
      simp [digitsToAscii]
    have hbuf0 : bufPtr + BitVec.ofNat 64 ([] : List Nat).length = bufPtr := by simp
    have hsub0 : bufLen - ([] : List Nat).length = bufLen := by simp
    refine Entails.trans (by sep_perm :
        _ ⊢ (ptsTo sretPtr .full sretInit ∗ ptsTo decPtr ddq (grisuDecodedBytes d) ∗
             ptsToUninit bufPtr bufLen ∗ scratchFrame) ∗
            (ptsTo pow10Addr .discarded grisuCachedPow10Bytes ∗
             ptsTo pow10Addr .discarded grisuCachedPow10Bytes ∗
             ptsTo (envCtx.symAddr 0) .discarded (Arm64.leBytes64 pow10Addr))) ?_
    refine Entails.trans (sepConj_elim_left _ _) ?_
    unfold grisuLoopFrame grisuDecodedOwn
    rw [hnil, hbuf0, hsub0]
    refine Entails.trans (by sep_perm :
        _ ⊢ ptsTo sretPtr .full sretInit ∗
            (ptsTo decPtr ddq (grisuDecodedBytes d) ∗ emp ∗ ptsToUninit bufPtr bufLen ∗ scratchFrame)) ?_
    exact sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left hdec_bnd Entails.rfl))
  refine Entails.trans hdrop_frame ?_
  -- Arithmetic for B10
  have hcf_lt : cf < 2 ^ 64 := by
    have hff : (0xff77b1fcbebcdc4f : Nat) < 2 ^ 64 := by decide
    have := hrow_ok.2.2.2.2.1; omega
  have hmul_p := (fp_mul_bv64 hlz_s.2 hcf_lt (by rw [← hplusF_def]; omega)).1
  rw [← hplusF_def] at hmul_p
  have hmul_v := (fp_mul_bv64 hv_lt_p hcf_lt (by rw [← hvF_def]; omega)).1
  rw [← hvF_def] at hmul_v
  have hmul_m := fp_mul_sshift63 hm_lt_p hcf_lt (by rw [← hminusF_def]; omega)
  rw [← hminusF_def] at hmul_m
  let plusFhi := (((BitVec.ofNat 64 cf).zeroExtend 128 *
    (BitVec.ofNat 64 ((d.mant + d.plus) * 2 ^ lz)).zeroExtend 128) >>> 64).truncate 64
  let plusFlo := (BitVec.ofNat 64 cf * BitVec.ofNat 64 ((d.mant + d.plus) * 2 ^ lz)) >>> 63
  let v24m := (((BitVec.ofNat 64 cf).zeroExtend 128 *
    (BitVec.ofNat 64 ((d.mant - d.minus) * 2 ^ lz)).zeroExtend 128) >>> 64).truncate 64
  let v33m := BitVec.sshiftRight (BitVec.ofNat 64 cf * BitVec.ofNat 64 ((d.mant - d.minus) * 2 ^ lz)) 63
  let vFhi := (((BitVec.ofNat 64 cf).zeroExtend 128 *
    (BitVec.ofNat 64 (d.mant * 2 ^ lz)).zeroExtend 128) >>> 64).truncate 64
  let vFlo := (BitVec.ofNat 64 cf * BitVec.ofNat 64 (d.mant * 2 ^ lz)) >>> 63
  have hv_plusF : plusFhi + plusFlo = BitVec.ofNat 64 plusF := hmul_p
  have hv_plusF_comm : plusFlo + plusFhi = BitVec.ofNat 64 (plus1 - 1) := by
    rw [BitVec.add_comm, hv_plusF]; congr 1; omega
  have hv_vF_comm : vFlo + vFhi = BitVec.ofNat 64 vF := by rw [BitVec.add_comm]; exact hmul_v
  have hv_plus1 : plusFhi + plusFlo + 0x1#64 = BitVec.ofNat 64 plus1 := by
    rw [hv_plusF, bv64_add_ofNat (by omega), ← hplus1_def]
  have hv29_simp := grisu_e_mod64_eq he_hi hsum
  have htr32_z : ∀ x : BitVec 32, (x.zeroExtend 64).truncate 32 = x := fun x => by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate_eq_setWidth]
  have hv40_mod64 : ((0x0#32 - (((BitVec.ofInt 16 d.exp).zeroExtend 64).truncate 32 -
      (BitVec.ofNat 64 lz).truncate 32) -
      ((BitVec.ofInt 16 ce).zeroExtend 64).truncate 32).zeroExtend 64).toNat % 64 = e := by
    have hlt : (0x0#32 - (((BitVec.ofInt 16 d.exp).zeroExtend 64).truncate 32 -
      (BitVec.ofNat 64 lz).truncate 32) -
      ((BitVec.ofInt 16 ce).zeroExtend 64).truncate 32).toNat < 2 ^ 64 :=
      Nat.lt_trans (BitVec.isLt _) (by decide)
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt]
    simpa only [htr32_z] using hv29_simp
  have hv58_eq : (((0x0#32 - (((BitVec.ofInt 16 d.exp).zeroExtend 64).truncate 32 -
      (BitVec.ofNat 64 lz).truncate 32) -
      ((BitVec.ofInt 16 ce).zeroExtend 64).truncate 32) &&& 0x3f#32).zeroExtend 64) =
      BitVec.ofNat 64 e := by
    apply BitVec.eq_of_toNat_eq
    have hlt : ((0x0#32 - (((BitVec.ofInt 16 d.exp).zeroExtend 64).truncate 32 -
      (BitVec.ofNat 64 lz).truncate 32) -
      ((BitVec.ofInt 16 ce).zeroExtend 64).truncate 32) &&& 0x3f#32).toNat < 2 ^ 64 :=
      Nat.lt_trans (BitVec.isLt _) (by decide)
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt, BitVec.toNat_and,
        show (0x3f#32).toNat = 2 ^ 6 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod, show _ % 64 = e from by simpa only [htr32_z] using hv29_simp,
        BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_of_le_of_lt he_hi (by decide : 60 < 64)) (by decide))]
  have hv41_eq : BitVec.ofNat 64 plus1 >>>
      (((0x0#32 - (((BitVec.ofInt 16 d.exp).zeroExtend 64).truncate 32 -
        (BitVec.ofNat 64 lz).truncate 32) -
        ((BitVec.ofInt 16 ce).zeroExtend 64).truncate 32).zeroExtend 64).toNat % 64) =
      BitVec.ofNat 64 plus1int := by
    rw [hv40_mod64, hplus1int_def]; exact bv64_shr_ofNat hplus1_lt
  have hv47_eq : (0x1#64 : BitVec 64) <<<
      (((0x0#32 - (((BitVec.ofInt 16 d.exp).zeroExtend 64).truncate 32 -
        (BitVec.ofNat 64 lz).truncate 32) -
        ((BitVec.ofInt 16 ce).zeroExtend 64).truncate 32).zeroExtend 64).toNat % 64) =
      BitVec.ofNat 64 (2 ^ e) := by
    rw [hv40_mod64, bv64_shl_ofNat (a := 1) (by decide) (by omega), Nat.one_mul]
  have hv62_eq : BitVec.ofNat 64 (2 ^ e) - 0x1#64 = BitVec.ofNat 64 (2 ^ e - 1) :=
    bv64_sub_ofNat (Nat.one_le_pow _ _ (by omega)) (Nat.pow_lt_pow_right (by omega) (by omega))
  have hv65_eq : BitVec.ofNat 64 plus1 &&& BitVec.ofNat 64 (2 ^ e - 1) = BitVec.ofNat 64 plus1frac := by
    rw [hplus1frac_def]; exact bv64_and_pow2_sub_one hplus1_lt (by omega)
  have hsh63 : (0x3f#64 : BitVec 64).toNat % 64 = 63 := by decide
  have hsh4 : (0x4#32 : BitVec 32).toNat % 32 = 4 := by decide
  -- Shared continuation for B13
  have hBlk13 :
      grisuLoopFrame scratchFrame sretPtr decPtr bufPtr ddq d bufLen sretInit [] ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg grisu_l2 ab
          (grisuWpPost ab sretPtr decPtr bufPtr ddq d bufLen sretInit
            (match grisuIntLoop expVal e plus1frac delta1 (plus1 - vF) maxKappa plus1int [] with
             | .inl res => res
             | .inr revOut => grisuFracLoop expVal e (plus1 - vF) 20 plus1frac (delta1 % 2 ^ e) 1 revOut))
          (grisuWpPost ab sretPtr decPtr bufPtr ddq d bufLen sretInit
            (match grisuIntLoop expVal e plus1frac delta1 (plus1 - vF) maxKappa plus1int [] with
             | .inl res => res
             | .inr revOut => grisuFracLoop expVal e (plus1 - vF) 20 plus1frac (delta1 % 2 ^ e) 1 revOut))
          (fun out _ => onExit out) 13
          [.int .w64 vFhi, .int .w64 bufPtr, .int .w64 (BitVec.ofNat 64 bufLen),
           .int .w64 (BitVec.ofNat 64 e), .int .w64 (BitVec.ofNat 64 (2 ^ e - 1)),
           .int .w64 v33m, .int .w64 vFlo, .int .w64 sretPtr,
           .int .w64 ((BitVec.ofInt 16 ck).zeroExtend 64), .int .w64 (BitVec.ofNat 64 plus1frac),
           .int .w64 (BitVec.ofNat 64 (2 ^ e)), .int .w64 (BitVec.ofNat 64 plus1),
           .int .w64 plusFhi, .int .w64 plusFlo, .int .w64 v24m,
           .int .w64 (BitVec.ofNat 64 maxKappa), .int .w64 (BitVec.ofNat 64 plus1int),
           .int .w64 (BitVec.ofNat 64 (10 ^ maxKappa))] := by
    have hdelta_bv : v33m - v24m + BitVec.ofNat 64 plus1 + 0x1#64 = BitVec.ofNat 64 delta1 := by
      change BitVec.sshiftRight (BitVec.ofNat 64 cf * BitVec.ofNat 64 ((d.mant - d.minus) * 2 ^ lz)) 63 -
        (((BitVec.ofNat 64 cf).zeroExtend 128 * (BitVec.ofNat 64 ((d.mant - d.minus) * 2 ^ lz)).zeroExtend 128) >>> 64).truncate 64 +
        BitVec.ofNat 64 plus1 + 0x1#64 = BitVec.ofNat 64 delta1
      rw [hmul_m]
      have hd_eq : delta1 = plus1 - minusF + 1 := by omega
      rw [hd_eq, ← bv64_add_ofNat (a := plus1 - minusF) (b := 1) (by omega),
          ← bv64_sub_ofNat (by omega) hplus1_lt]
      simp only [BitVec.sub_eq_add_neg]; ac_rfl
    have hmk_zext : ((BitVec.ofNat 64 maxKappa).truncate 32).zeroExtend 64 = BitVec.ofNat 64 maxKappa := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate_eq_setWidth]; omega
    have hdf_bv : BitVec.ofNat 64 delta1 &&& BitVec.ofNat 64 (2 ^ e - 1) =
        BitVec.ofNat 64 (delta1 % 2 ^ e) := bv64_and_pow2_sub_one (by omega) (by omega)
    have hexp_bv := grisu_exp16_eq hexpVal_def
    have hins_cc : (bvInsertBits 16 16 (0x0000cccd#32 : BitVec 32) 0x0000cccc#32).zeroExtend 64 =
        0xcccccccd#64 := by decide
    have hdiv_p1 : plus1int * 2 ^ e + plus1frac = plus1 := by
      rw [hplus1int_def, hplus1frac_def]
      have := Nat.div_add_mod plus1 (2 ^ e); rw [Nat.mul_comm] at this; exact this
    have hmk_e : 10 ^ maxKappa * 2 ^ e ≤ plus1 := by
      have := Nat.mul_le_mul_right (2 ^ e) hmk_lo; omega
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 13 _ _ rfl _ ?_
    v4_to_term
    refine wpTerm_br_erased _ _ _ _ _ _ _ _ _ ?_
    v4_norm_args; rw [hdelta_bv, hv_vF_comm, hmk_zext, hdf_bv, hins_cc]
    exact grisu_blk14_ok envCtx cfg ab onExit scratchFrame sretPtr decPtr bufPtr ddq d bufLen sretInit
      maxKappa (rev := []) hScratch (by simp) hmk9 hsret_len hbuf17 hbuf64
      (by omega) (by omega) hexp_bv he_lo he_hi
      hmk_hi (by rw [hplus1frac_def]; exact Nat.mod_lt _ (Nat.pow_pos (by omega))) (by omega) (by omega) hmk_e hratio
      hdelta4 hdelta_lt hplus1_lt hvp hpv_le rfl hv_plusF_comm hv_vF_comm hdelta_bv
  -- Dispatch B10 -> B12 (10000 ≤ plus1int) vs B11 (plus1int < 10000)
  have hv42_iff := grisu_ge10000_iff hp1i_lt
  let eShift : Nat := ((0x0#32 - (((BitVec.ofInt 16 d.exp).zeroExtend 64).truncate 32 -
    (BitVec.ofNat 64 lz).truncate 32) -
    ((BitVec.ofInt 16 ce).zeroExtend 64).truncate 32).zeroExtend 64).toNat % 64
  by_cases h10k : 10000 ≤ plus1int
  · refine wpTerm_condBr_true_direct
      (by v4_eval_simp
          simp only [BitVec.zero_add, hp_shl, hsh63, hsh4, htr32_z]
          change (0x271#32 : BitVec 32).ule (((plusFhi + plusFlo + 0x1#64) >>> eShift).truncate 32 >>> 4) = true
          rw [hv_plus1, hv41_eq, BitVec.ule_eq_decide, decide_eq_true_eq, ← BitVec.le_def]
          exact hv42_iff.mpr h10k) ?_
    have hBlk12 :
        grisuLoopFrame scratchFrame sretPtr decPtr bufPtr ddq d bufLen sretInit [] ⊢
          wpBlockTerm arm64V4Arch .erased envCtx cfg grisu_l2 ab
            (grisuWpPost ab sretPtr decPtr bufPtr ddq d bufLen sretInit
              (match grisuIntLoop expVal e plus1frac delta1 (plus1 - vF) maxKappa plus1int [] with
               | .inl res => res
               | .inr revOut => grisuFracLoop expVal e (plus1 - vF) 20 plus1frac (delta1 % 2 ^ e) 1 revOut))
            (grisuWpPost ab sretPtr decPtr bufPtr ddq d bufLen sretInit
              (match grisuIntLoop expVal e plus1frac delta1 (plus1 - vF) maxKappa plus1int [] with
               | .inl res => res
               | .inr revOut => grisuFracLoop expVal e (plus1 - vF) 20 plus1frac (delta1 % 2 ^ e) 1 revOut))
            (fun out _ => onExit out) 12
            [.int .w64 vFhi, .int .w64 bufPtr, .int .w64 (BitVec.ofNat 64 bufLen),
             .int .w64 (BitVec.ofNat 64 e), .int .w64 (BitVec.ofNat 64 (2 ^ e - 1)),
             .int .w64 v33m, .int .w64 vFlo, .int .w64 sretPtr,
             .int .w64 ((BitVec.ofInt 16 ck).zeroExtend 64), .int .w64 (BitVec.ofNat 64 plus1frac),
             .int .w64 (BitVec.ofNat 64 (2 ^ e)), .int .w64 (BitVec.ofNat 64 plus1),
             .int .w64 plusFhi, .int .w64 plusFlo, .int .w64 v24m,
             .int .w64 (BitVec.ofNat 64 plus1int)] := by
      have hge := maxPow10_ge10000 h10k hp1i_lt
      rw [hmp_def] at hge; dsimp only at hge
      have hc1 : bvInsertBits 16 16 (0x86a0#32 : BitVec 32) 0x1#32 = 0x186a0#32 := by decide
      have hc2 : bvInsertBits 16 16 (0x9680#32 : BitVec 32) 0x98#32 = 0x989680#32 := by decide
      have hc3 : bvInsertBits 16 16 (0x4240#32 : BitVec 32) 0xf#32 = 0xf4240#32 := by decide
      have hc4 : bvInsertBits 16 16 (0xca00#32 : BitVec 32) 0x3b9a#32 = 0x3b9aca00#32 := by decide
      have hc5 : bvInsertBits 16 16 (0xe100#32 : BitVec 32) 0x5f5#32 = 0x5f5e100#32 := by decide
      have hsh5 : (0x5#32 : BitVec 32).toNat % 32 = 5 := by decide
      refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 12 _ _ rfl _ ?_
      v4_to_term
      refine wpTerm_br_erased _ _ _ _ _ _ _ _ _ ?_
      exact wpBlockTerm_eq_args hBlk13
        (by v4_eval_simp
            simp only [hc1, hc2, hc3, hc4, hc5, hsh5, Val.asBool, val_ite_int_w32, Val.ty, Val.asInt,
              ↓reduceIte, ↓reduceDIte, BitVec.ult_eq_decide, decide_eq_true_eq, ← BitVec.lt_def]
            rw [hge.1, hge.2, htm_eq])
    exact wpBlockTerm_eq_args hBlk12
      (by v4_eval_simp
          simp only [BitVec.zero_add, hp_shl, hsh63, htr32_z]
          dsimp only [plusFhi, plusFlo] at hv_plus1
          rw [hv_plus1, hv41_eq, hv47_eq, hv62_eq, hv65_eq, hv58_eq])
  · refine wpTerm_condBr_false_direct
      (by v4_eval_simp
          simp only [BitVec.zero_add, hp_shl, hsh63, hsh4, htr32_z]
          change (0x271#32 : BitVec 32).ule (((plusFhi + plusFlo + 0x1#64) >>> eShift).truncate 32 >>> 4) = false
          rw [hv_plus1, hv41_eq, BitVec.ule_eq_decide, decide_eq_false_iff_not, ← BitVec.le_def]
          exact fun h => h10k (hv42_iff.mp h)) ?_
    have hBlk11 :
        grisuLoopFrame scratchFrame sretPtr decPtr bufPtr ddq d bufLen sretInit [] ⊢
          wpBlockTerm arm64V4Arch .erased envCtx cfg grisu_l2 ab
            (grisuWpPost ab sretPtr decPtr bufPtr ddq d bufLen sretInit
              (match grisuIntLoop expVal e plus1frac delta1 (plus1 - vF) maxKappa plus1int [] with
               | .inl res => res
               | .inr revOut => grisuFracLoop expVal e (plus1 - vF) 20 plus1frac (delta1 % 2 ^ e) 1 revOut))
            (grisuWpPost ab sretPtr decPtr bufPtr ddq d bufLen sretInit
              (match grisuIntLoop expVal e plus1frac delta1 (plus1 - vF) maxKappa plus1int [] with
               | .inl res => res
               | .inr revOut => grisuFracLoop expVal e (plus1 - vF) 20 plus1frac (delta1 % 2 ^ e) 1 revOut))
            (fun out _ => onExit out) 11
            [.int .w64 vFhi, .int .w64 bufPtr, .int .w64 (BitVec.ofNat 64 bufLen),
             .int .w64 (BitVec.ofNat 64 e), .int .w64 (BitVec.ofNat 64 (2 ^ e - 1)),
             .int .w64 v33m, .int .w64 vFlo, .int .w64 sretPtr,
             .int .w64 ((BitVec.ofInt 16 ck).zeroExtend 64), .int .w64 (BitVec.ofNat 64 plus1frac),
             .int .w64 (BitVec.ofNat 64 (2 ^ e)), .int .w64 (BitVec.ofNat 64 plus1),
             .int .w64 plusFhi, .int .w64 plusFlo, .int .w64 v24m,
             .int .w64 (BitVec.ofNat 64 plus1int)] := by
      have hlt := maxPow10_lt10000 (by omega : plus1int < 10000)
      rw [hmp_def] at hlt; dsimp only at hlt
      refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 11 _ _ rfl _ ?_
      v4_to_term
      refine wpTerm_br_erased _ _ _ _ _ _ _ _ _ ?_
      exact wpBlockTerm_eq_args hBlk13
        (by v4_eval_simp
            simp only [Val.asBool, val_ite_int_w32, Val.ty, Val.asInt, ↓reduceIte, ↓reduceDIte,
              BitVec.ult_eq_decide, BitVec.ule_eq_decide, decide_eq_true_eq, ← BitVec.lt_def, ← BitVec.le_def]
            rw [hlt.1, hlt.2, htm_eq])
    exact wpBlockTerm_eq_args hBlk11
      (by v4_eval_simp
          simp only [BitVec.zero_add, hp_shl, hsh63, htr32_z]
          dsimp only [plusFhi, plusFlo] at hv_plus1
          rw [hv_plus1, hv41_eq, hv47_eq, hv62_eq, hv65_eq, hv58_eq])

end DigitLoopProofs

end VerifiedLibraries.RustStd.FloatV4
