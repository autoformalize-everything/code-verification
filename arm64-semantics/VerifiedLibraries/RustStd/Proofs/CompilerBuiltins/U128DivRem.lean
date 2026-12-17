/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.CompilerBuiltins.U128DivContracts
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
import VerifiedLibraries.RustStd.Proofs.CompilerBuiltins.U128DivRemV4
import VerifiedLibraries.RustStd.Proofs.CompilerBuiltins.U128DivPure
import VerifiedLibraries.RustStd.Proofs.CompilerBuiltins.U128DivLoop
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers

/-!
# 128-Bit Unsigned Division-and-Remainder Proof (`VerifiedLibraries.RustStd.Proofs.CompilerBuiltins.U128DivRem`)

Full functional correctness proof of `compiler_builtins::int::specialized_div_rem::u128_div_rem`
for all `n, d : BitVec 128` with `d ≠ 0#128`, proved against `U128DivRemV4` using ProofLib V4.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.RustStd.U128DivPure
open VerifiedLibraries.RustStd.U128DivLoop

/-! ### Branch 3 Bit-Packing Bridge Lemmas -/

private theorem mid_or_eq (n_lo r2 : BitVec 64) :
    n_lo >>> 32 ||| r2 <<< 32 = ((r2 ++ n_lo) >>> 32).truncate 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
    BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
    BitVec.getLsbD_append]
  by_cases h32 : i < 32
  · have hnot : ¬ (32 ≤ i) := by omega
    have hlt64 : 32 + i < 64 := by omega
    simp [h32, hnot, Nat.add_comm]
  · have hge64 : ¬ (32 + i < 64) := by omega
    have hsub : 32 + i - 64 = i - 32 := by omega
    have hni : n_lo.getLsbD (32 + i) = false := BitVec.getLsbD_of_ge n_lo (32 + i) (by omega)
    simp [h32, hge64, hsub, hni]

private theorem bvInsertBits_32_32_eq_bfm (n_lo r1 : BitVec 64) :
    bvInsertBits 32 32 n_lo r1 = Arm64.evalBitfield .W64 .BFM n_lo r1 32 31 := by
  rw [AtomSep.BV.evalBitfield_W64_BFM_lt n_lo r1 32 31 32 (2 ^ 32 - 1)
    (by omega) (by omega) (by omega) rfl]
  rfl

/-! ### Branch 2 (`+0038`), Branch 3 (`+0074`), Branch 4 (`+00cc`), Branch 5 (`+014c`) -/

/-- Branch 2 (block 2, `+0038`): both `n` and `d` fit in 64 bits (`n_hi = d_hi = 0`). -/
private theorem branch2_blk_ok {onExit : ProcessOutcome → Prop} {tp : BitVec 64}
    {ab : AllocaId → BitVec 64}
    {sret n_lo d_lo : BitVec 64}
    (hd_ne : d_lo ≠ 0#64) :
    ptsToUninit sret 32 ⊢
      wpBlockTerm arm64V4Arch .erased u128DivRemEnvCtx { tlsBase := tp } u128DivRem_l2 ab
        (fun _ => |==> (emp ∗ sretPost sret n_lo 0#64 d_lo 0#64))
        (fun _ => |==> (emp ∗ sretPost sret n_lo 0#64 d_lo 0#64))
        (fun out _ => onExit out)
        2 [Val.int .w64 n_lo, Val.int .w64 d_lo, Val.int .w64 sret] := by
  obtain ⟨hqlo, hqhi, hrlo, hrhi⟩ := branch2_correct (n_lo := n_lo) hd_ne
  wp_erased_steps
  simp only [ite_udiv_w64]
  exact shared_ret_blk_ok hqlo hqhi hrlo hrhi

/-- Branch 3 (block 7, `+0074`): 3-limb base-`2^32` short division (`d_hi = 0`, `0 < d_lo < 2^32`). -/
private theorem branch3_blk_ok {onExit : ProcessOutcome → Prop} {tp : BitVec 64}
    {ab : AllocaId → BitVec 64}
    {sret n_lo n_hi d_lo : BitVec 64}
    (hd_ne : d_lo ≠ 0#64) (hd32 : d_lo.toNat < 2 ^ 32) :
    ptsToUninit sret 32 ⊢
      wpBlockTerm arm64V4Arch .erased u128DivRemEnvCtx { tlsBase := tp } u128DivRem_l2 ab
        (fun _ => |==> (emp ∗ sretPost sret n_lo n_hi d_lo 0#64))
        (fun _ => |==> (emp ∗ sretPost sret n_lo n_hi d_lo 0#64))
        (fun out _ => onExit out)
        7 [Val.int .w64 n_lo, Val.int .w64 n_hi, Val.int .w64 d_lo, Val.int .w64 sret] := by
  obtain ⟨hqlo, hqhi, hrlo, hrhi⟩ := branch3_correct n_lo n_hi hd_ne hd32
  refine Entails.trans (sret_split_4 sret) ?_
  wp_erased_enter
  wp_erased_pure
  simp only [evalBinOp, ite_udiv_w64, mid_or_eq, bvInsertBits_32_32_eq_bfm]
  refine wpOps_store_sret_uninit rfl ?_
  wp_erased_pure
  refine Entails.trans (by sep_perm) ?_
  refine wpOps_store_sret_uninit rfl ?_
  wp_erased_pure
  refine Entails.trans (by sep_perm) ?_
  refine wpOps_store_sret_uninit rfl ?_
  wp_erased_pure
  rw [sret_addr_16_8]
  refine Entails.trans (by sep_perm) ?_
  refine wpOps_store_sret_uninit rfl ?_
  wp_erased_steps
  exact Entails.trans (by sep_perm) (sret_pack_4 hqlo hqhi hrlo hrhi)

/-- Branch 4 adjustment block 18 (`+0248`): decrements `q_hat` by 1 and computes `(n + d) - prod`
    modulo `2^128` whenever `n < q_hat * d < n + d`. -/
private theorem branch4_adjust_blk_ok {onExit : ProcessOutcome → Prop} {tp : BitVec 64}
    {ab : AllocaId → BitVec 64}
    {sret n_lo n_hi d_lo d_hi q_hat p_lo p_hi : BitVec 64}
    (hd_ne : u128OfPair d_lo d_hi ≠ 0#128)
    (hp_mod : ((u128OfPair d_lo d_hi).toNat * q_hat.toNat) % 2 ^ 128 = (u128OfPair p_lo p_hi).toNat)
    (hgt : (u128OfPair n_lo n_hi).toNat < (u128OfPair d_lo d_hi).toNat * q_hat.toNat)
    (hub : (u128OfPair d_lo d_hi).toNat * q_hat.toNat <
      (u128OfPair n_lo n_hi).toNat + (u128OfPair d_lo d_hi).toNat) :
    ptsToUninit sret 32 ⊢
      wpBlockTerm arm64V4Arch .erased u128DivRemEnvCtx { tlsBase := tp } u128DivRem_l2 ab
        (fun _ => |==> (emp ∗ sretPost sret n_lo n_hi d_lo d_hi))
        (fun _ => |==> (emp ∗ sretPost sret n_lo n_hi d_lo d_hi))
        (fun out _ => onExit out)
        18 [Val.int .w64 n_lo, Val.int .w64 n_hi, Val.int .w64 d_lo, Val.int .w64 d_hi,
            Val.int .w64 sret, Val.int .w64 q_hat, Val.int .w64 p_hi, Val.int .w64 p_lo] := by
  have hq_pos : 1 ≤ q_hat.toNat := by
    cases hq : q_hat.toNat with
    | zero => rw [hq, Nat.mul_zero] at hgt; omega
    | succ k => omega
  have hq_sub : (q_hat - 1#64).toNat = q_hat.toNat - 1 := by
    rw [BitVec.toNat_sub]; have := q_hat.isLt
    change (2 ^ 64 - 1 + q_hat.toNat) % 2 ^ 64 = q_hat.toNat - 1
    rw [show 2 ^ 64 - 1 + q_hat.toNat = (q_hat.toNat - 1) + 2 ^ 64 by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hr_val := u128_add_sub_wrap_toNat (a_lo := n_lo) (a_hi := n_hi) (b_lo := d_lo) (b_hi := d_hi)
    (p_lo := p_lo) (p_hi := p_hi) (P := (u128OfPair d_lo d_hi).toNat * q_hat.toNat)
    hp_mod (Nat.le_of_lt hub) (by have := (u128OfPair d_lo d_hi).isLt; omega)
  dsimp only at hr_val
  have heq : (u128OfPair (q_hat - 1#64) 0#64).toNat * (u128OfPair d_lo d_hi).toNat +
      (u128OfPair (d_lo + n_lo - p_lo)
        (sbcVal (adcVal d_hi n_hi (addPState d_lo n_lo).c) p_hi (subPState (d_lo + n_lo) p_lo).c)).toNat =
      (u128OfPair n_lo n_hi).toNat := by
    rw [u128OfPair_toNat, BitVec.toNat_zero, Nat.mul_zero, Nat.add_zero, hq_sub, hr_val]
    have hmul : (q_hat.toNat - 1) * (u128OfPair d_lo d_hi).toNat + (u128OfPair d_lo d_hi).toNat =
        (u128OfPair d_lo d_hi).toNat * q_hat.toNat := by
      rw [Nat.mul_comm (u128OfPair d_lo d_hi).toNat q_hat.toNat,
          show (q_hat.toNat - 1) * (u128OfPair d_lo d_hi).toNat + (u128OfPair d_lo d_hi).toNat =
            (q_hat.toNat - 1 + 1) * (u128OfPair d_lo d_hi).toNat by rw [Nat.add_mul, Nat.one_mul],
          show q_hat.toNat - 1 + 1 = q_hat.toNat by omega]
    omega
  have hr_lt : (u128OfPair (d_lo + n_lo - p_lo)
      (sbcVal (adcVal d_hi n_hi (addPState d_lo n_lo).c) p_hi (subPState (d_lo + n_lo) p_lo).c)).toNat <
      (u128OfPair d_lo d_hi).toNat := by
    rw [hr_val]; omega
  obtain ⟨hqlo, hqhi, hrlo, hrhi⟩ := u128_pair_div_mod_of_eq hd_ne heq hr_lt
  refine Entails.trans (sret_split_4 sret) ?_
  wp_erased_enter
  wp_erased_pure
  simp only [evalOvfPred_addU_w64, evalAdc_w64_eq_adcVal, evalSbb_w64_ult_eq_sbcVal]
  refine wpOps_store_sret_uninit rfl ?_
  wp_erased_pure
  refine Entails.trans (by sep_perm) ?_
  refine wpOps_store_sret_uninit rfl ?_
  wp_erased_pure
  refine Entails.trans (by sep_perm) ?_
  refine wpOps_store_sret_uninit rfl ?_
  wp_erased_pure
  rw [sret_addr_16_8]
  refine Entails.trans (by sep_perm) ?_
  refine wpOps_store_sret_uninit rfl ?_
  wp_erased_steps
  exact Entails.trans (by sep_perm) (sret_pack_4 hqlo hqhi hrlo hrhi)

/-- Branch 4 (block 10, `+00cc`): normalized top-64 division when `lz_n ≤ 63`, `lz_n < lz_d`,
    and `lz_d - lz_n < 32`. -/
private theorem branch4_blk_ok {onExit : ProcessOutcome → Prop} {tp : BitVec 64}
    {ab : AllocaId → BitVec 64}
    {sret n_lo n_hi d_lo d_hi : BitVec 64}
    (hd_ne : u128OfPair d_lo d_hi ≠ 0#128)
    (hn63 : clz128 n_lo n_hi ≤ 63)
    (hlt : clz128 n_lo n_hi < clz128 d_lo d_hi)
    (hdiff : clz128 d_lo d_hi - clz128 n_lo n_hi < 32) :
    ptsToUninit sret 32 ⊢
      wpBlockTerm arm64V4Arch .erased u128DivRemEnvCtx { tlsBase := tp } u128DivRem_l2 ab
        (fun _ => |==> (emp ∗ sretPost sret n_lo n_hi d_lo d_hi))
        (fun _ => |==> (emp ∗ sretPost sret n_lo n_hi d_lo d_hi))
        (fun out _ => onExit out)
        10 [Val.int .w64 n_lo, Val.int .w64 n_hi, Val.int .w64 d_lo, Val.int .w64 d_hi,
            Val.int .w64 sret, Val.int .w64 (BitVec.ofNat 64 (clz128 n_lo n_hi))] := by
  obtain ⟨hs1, hs64, hn_bd, hd_bd, hd_top_ge, hd_top_lt, hq_lt, hq_le, hq_ub⟩ :=
    branch4_qhat_bounds hd_ne hn63 hlt hdiff
  let s := 64 - clz128 n_lo n_hi
  let n_top_nat := (u128OfPair n_lo n_hi).toNat / 2 ^ s
  let d_top_nat := (u128OfPair d_lo d_hi).toNat / 2 ^ s
  let q_hat_nat := n_top_nat / d_top_nat
  change (u128OfPair n_lo n_hi).toNat < 2 ^ (64 + s) at hn_bd
  change (u128OfPair d_lo d_hi).toNat < 2 ^ (64 + s) at hd_bd
  change 2 ^ 32 ≤ d_top_nat at hd_top_ge
  change d_top_nat < 2 ^ 64 at hd_top_lt
  change q_hat_nat < 2 ^ 32 at hq_lt
  have hsh1_64 : (1#64).toNat % 64 = 1 := by decide
  have hs_eq : BitVec.zeroExtend 64 (64#32 - BitVec.truncate 32 (BitVec.ofNat 64 (clz128 n_lo n_hi))) =
      BitVec.ofNat 64 s := zext_sub_trunc_ofNat (c := 64) (by omega) (by decide)
  have hn_top_lt : n_top_nat < 2 ^ 64 :=
    Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add, Nat.add_comm]; exact hn_bd)
  have hn_top_eq : (if ((BitVec.ofNat 64 s &&& 64#64) != 0#64) = true then
      n_hi >>> ((BitVec.ofNat 64 s).toNat % 64)
    else
      n_hi <<< 1 <<<
          ((BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (clz128 n_lo n_hi)) - 1#32)).toNat % 64) |||
        n_lo >>> ((BitVec.ofNat 64 s).toNat % 64)) = BitVec.ofNat 64 n_top_nat := by
    apply BitVec.eq_of_toNat_eq
    refine Eq.trans (shr128_gadget_toNat n_lo n_hi hs1 (by omega) hn_bd
      (fun h64 => shlAmt_sub1_mod64 (by omega) hn63)) ?_
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn_top_lt]
  have hd_top_eq : (if ((BitVec.ofNat 64 s &&& 64#64) != 0#64) = true then
      d_hi >>> ((BitVec.ofNat 64 s).toNat % 64)
    else
      d_hi <<< 1 <<<
          ((BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (clz128 n_lo n_hi)) - 1#32)).toNat % 64) |||
        d_lo >>> ((BitVec.ofNat 64 s).toNat % 64)) = BitVec.ofNat 64 d_top_nat := by
    apply BitVec.eq_of_toNat_eq
    refine Eq.trans (shr128_gadget_toNat d_lo d_hi hs1 (by omega) hd_bd
      (fun h64 => shlAmt_sub1_mod64 (by omega) hn63)) ?_
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd_top_lt]
  have hdiv_eq : BitVec.ofNat 64 n_top_nat / BitVec.ofNat 64 d_top_nat = BitVec.ofNat 64 q_hat_nat := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_udiv, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hn_top_lt, Nat.mod_eq_of_lt hd_top_lt,
        Nat.mod_eq_of_lt (by omega : q_hat_nat < 2 ^ 64)]
  let qh := BitVec.ofNat 64 q_hat_nat
  have hqh_toNat : qh.toNat = q_hat_nat := by
    simp only [qh, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hdecomp := u128_mul_u64_decomp d_lo d_hi qh
  dsimp only at hdecomp
  wp_erased_enter
  wp_erased_pure
  simp only [evalBinOp, ite_udiv_w64, hs_eq, hn_top_eq, hd_top_eq]
  rw [hdiv_eq]
  refine wpOps_cons_umulh_erased (va := d_lo) (vb := qh) rfl ?_
  wp_erased_pure
  refine wpOps_cons_umulh_erased (va := d_hi) (vb := qh) rfl ?_
  wp_erased_steps
  simp only [evalOvfPred_addU_w64]
  let topV := if (!(addPState
      (((d_lo.zeroExtend 128 * qh.zeroExtend 128) >>> 64).truncate 64) (d_hi * qh)).c) = true then
      ((d_hi.zeroExtend 128 * qh.zeroExtend 128) >>> 64).truncate 64
    else ((d_hi.zeroExtend 128 * qh.zeroExtend 128) >>> 64).truncate 64 + 1#64
  change (u128OfPair (d_lo * qh)
    (((d_lo.zeroExtend 128 * qh.zeroExtend 128) >>> 64).truncate 64 + d_hi * qh)).toNat +
    2 ^ 128 * topV.toNat = (u128OfPair d_lo d_hi).toNat * qh.toNat at hdecomp
  dsimp only [qh]
  by_cases htop : topV ≠ 0#64
  · -- top ≠ 0 → d * q_hat ≥ 2^128 > n → adjust block 18
    have htop_bne : (topV != 0#64) = true := bne_iff_ne.mpr htop
    have htop_bne' := htop_bne
    dsimp only [topV, qh] at htop_bne'
    simp only [htop_bne', ↓reduceIte]
    have htop_pos : 0 < topV.toNat :=
      Nat.pos_of_ne_zero fun h0 => htop (BitVec.eq_of_toNat_eq (by simpa using h0))
    have hp_mod : ((u128OfPair d_lo d_hi).toNat * qh.toNat) % 2 ^ 128 =
        (u128OfPair (d_lo * qh) (((d_lo.zeroExtend 128 * qh.zeroExtend 128) >>> 64).truncate 64 + d_hi * qh)).toNat := by
      rw [← hdecomp, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (u128OfPair _ _).isLt
    have hgt : (u128OfPair n_lo n_hi).toNat < (u128OfPair d_lo d_hi).toNat * qh.toNat := by
      have hn_lt := (u128OfPair n_lo n_hi).isLt
      have : 2 ^ 128 ≤ 2 ^ 128 * topV.toNat := Nat.le_mul_of_pos_right _ htop_pos
      omega
    have hub' : (u128OfPair d_lo d_hi).toNat * qh.toNat <
        (u128OfPair n_lo n_hi).toNat + (u128OfPair d_lo d_hi).toNat := by
      rw [hqh_toNat, Nat.mul_comm]; exact hq_ub
    exact branch4_adjust_blk_ok hd_ne hp_mod hgt hub'
  · -- top = 0 → d * q_hat < 2^128 → block 11 (+012c)
    have htop0 : topV = 0#64 := Classical.not_not.mp htop
    have htop_bne : (topV != 0#64) = false := by rw [htop0]; decide
    have htop_bne' := htop_bne
    dsimp only [topV, qh] at htop_bne'
    simp only [htop_bne', Bool.false_eq_true, ↓reduceIte]
    rw [htop0, BitVec.toNat_zero, Nat.mul_zero, Nat.add_zero] at hdecomp
    wp_erased_steps
    simp only [evalSbbBorrow_w64_ult_eq_lt]
    by_cases hlt_np :
        (u128OfPair n_lo n_hi).toNat <
          (u128OfPair (d_lo * qh)
            (((d_lo.zeroExtend 128 * qh.zeroExtend 128) >>> 64).truncate 64 + d_hi * qh)).toNat
    · -- n < prod → adjust block 18
      have hlt_np' := hlt_np
      dsimp only [qh] at hlt_np'
      simp only [hlt_np', decide_true, ↓reduceIte]
      have hgt : (u128OfPair n_lo n_hi).toNat < (u128OfPair d_lo d_hi).toNat * qh.toNat := by
        rw [← hdecomp]; exact hlt_np
      have hp_mod : ((u128OfPair d_lo d_hi).toNat * qh.toNat) % 2 ^ 128 =
          (u128OfPair (d_lo * qh) (((d_lo.zeroExtend 128 * qh.zeroExtend 128) >>> 64).truncate 64 + d_hi * qh)).toNat := by
        rw [← hdecomp]; exact Nat.mod_eq_of_lt (u128OfPair _ _).isLt
      have hub' : (u128OfPair d_lo d_hi).toNat * qh.toNat <
          (u128OfPair n_lo n_hi).toNat + (u128OfPair d_lo d_hi).toNat := by
        rw [hqh_toNat, Nat.mul_comm]; exact hq_ub
      exact branch4_adjust_blk_ok hd_ne hp_mod hgt hub'
    · -- prod ≤ n → block 12 (+0138)
      have hlt_np' := hlt_np
      dsimp only [qh] at hlt_np'
      simp only [hlt_np', decide_false, Bool.false_eq_true, ↓reduceIte]
      have hle : (u128OfPair (d_lo * qh)
          (((d_lo.zeroExtend 128 * qh.zeroExtend 128) >>> 64).truncate 64 + d_hi * qh)).toNat ≤
          (u128OfPair n_lo n_hi).toNat := by omega
      have hsub := u128_sub_toNat hle
      have hr_lt : (u128OfPair (n_lo - d_lo * qh)
          (sbcVal n_hi (((d_lo.zeroExtend 128 * qh.zeroExtend 128) >>> 64).truncate 64 + d_hi * qh)
            (subPState n_lo (d_lo * qh)).c)).toNat < (u128OfPair d_lo d_hi).toNat := by
        rw [hsub, hdecomp, hqh_toNat]
        have hd_pos : 0 < (u128OfPair d_lo d_hi).toNat :=
          Nat.pos_of_ne_zero fun h0 => hd_ne (BitVec.eq_of_toNat_eq (by simpa using h0))
        have hq_eq : q_hat_nat = (u128OfPair n_lo n_hi).toNat / (u128OfPair d_lo d_hi).toNat := by
          have hle_div : q_hat_nat ≤ (u128OfPair n_lo n_hi).toNat / (u128OfPair d_lo d_hi).toNat :=
            (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [Nat.mul_comm, ← hqh_toNat, ← hdecomp]; exact hle)
          change (u128OfPair n_lo n_hi).toNat / (u128OfPair d_lo d_hi).toNat ≤ q_hat_nat at hq_le
          omega
        rw [hq_eq]
        have hdiv := Nat.div_add_mod (u128OfPair n_lo n_hi).toNat (u128OfPair d_lo d_hi).toNat
        have hmod := Nat.mod_lt (u128OfPair n_lo n_hi).toNat hd_pos
        omega
      have heq : (u128OfPair qh 0#64).toNat * (u128OfPair d_lo d_hi).toNat +
          (u128OfPair (n_lo - d_lo * qh)
            (sbcVal n_hi (((d_lo.zeroExtend 128 * qh.zeroExtend 128) >>> 64).truncate 64 + d_hi * qh)
              (subPState n_lo (d_lo * qh)).c)).toNat = (u128OfPair n_lo n_hi).toNat := by
        rw [hdecomp, Nat.mul_comm] at hle
        rw [u128OfPair_toNat, BitVec.toNat_zero, Nat.mul_zero, Nat.add_zero, hsub, hdecomp,
            Nat.mul_comm (u128OfPair d_lo d_hi).toNat qh.toNat]; omega
      obtain ⟨hqlo, hqhi, hrlo, hrhi⟩ := u128_pair_div_mod_of_eq hd_ne heq hr_lt
      refine Entails.trans (sret_split_4 sret) ?_
      wp_erased_enter
      wp_erased_pure
      simp only [evalSbb_w64_ult_eq_sbcVal]
      refine wpOps_store_sret_uninit rfl ?_
      wp_erased_pure
      refine Entails.trans (by sep_perm) ?_
      refine wpOps_store_sret_uninit rfl ?_
      wp_erased_pure
      refine Entails.trans (by sep_perm) ?_
      refine wpOps_store_sret_uninit rfl ?_
      wp_erased_pure
      rw [sret_addr_16_8]
      refine Entails.trans (by sep_perm) ?_
      refine wpOps_store_sret_uninit rfl ?_
      wp_erased_steps
      exact Entails.trans (by sep_perm) (sret_pack_4 hqlo hqhi hrlo hrhi)

/-- Branch 5 setup (block 13, `+014c`): precomputes `d_shift = 96 - lz_d` and
    `d_hat = (d >>> d_shift) + 1`, then enters the main division loop (block 14). -/
private theorem branch5_blk_ok {onExit : ProcessOutcome → Prop} {tp : BitVec 64}
    {ab : AllocaId → BitVec 64}
    {sret n_lo n_hi d_lo d_hi : BitVec 64}
    (hd_ne : u128OfPair d_lo d_hi ≠ 0#128)
    (hn63 : clz128 n_lo n_hi ≤ 63)
    (hd95 : clz128 d_lo d_hi ≤ 95)
    (hdiff : 32 ≤ clz128 d_lo d_hi - clz128 n_lo n_hi) :
    ptsToUninit sret 32 ⊢
      wpBlockTerm arm64V4Arch .erased u128DivRemEnvCtx { tlsBase := tp } u128DivRem_l2 ab
        (fun _ => |==> (emp ∗ sretPost sret n_lo n_hi d_lo d_hi))
        (fun _ => |==> (emp ∗ sretPost sret n_lo n_hi d_lo d_hi))
        (fun out _ => onExit out)
        13 [Val.int .w64 n_lo, Val.int .w64 n_hi, Val.int .w64 d_lo, Val.int .w64 d_hi,
            Val.int .w64 sret, Val.int .w64 (BitVec.ofNat 64 (clz128 d_lo d_hi)),
            Val.int .w64 (BitVec.ofNat 64 (clz128 n_lo n_hi))] := by
  have hsh1_64 : (1#64).toNat % 64 = 1 := by decide
  have hd_shift_eq :
      BitVec.zeroExtend 64 (96#32 - BitVec.truncate 32 (BitVec.ofNat 64 (clz128 d_lo d_hi))) =
      BitVec.ofNat 64 (96 - clz128 d_lo d_hi) :=
    zext_sub_trunc_ofNat (c := 96) (by omega) (by decide)
  have hd_shift_pos : 1 ≤ 96 - clz128 d_lo d_hi := by omega
  obtain ⟨_, _, _, hd_hat_le, _, _⟩ := branch5_dhat_bounds hd_ne hd95
  have hd_top_lt : (u128OfPair d_lo d_hi).toNat < 2 ^ (64 + (96 - clz128 d_lo d_hi)) := by
    have ⟨_, hlt⟩ := clz128_pow2_bounds hd_ne
    have hpow : 2 ^ (128 - clz128 d_lo d_hi) ≤ 2 ^ (64 + (96 - clz128 d_lo d_hi)) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hd_shr_eq :
      (if ((BitVec.ofNat 64 (96 - clz128 d_lo d_hi) &&& 64#64) != 0#64) = true then
        d_hi >>> ((BitVec.ofNat 64 (96 - clz128 d_lo d_hi)).toNat % 64)
      else
        d_hi <<< 1 <<<
            ((BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (clz128 d_lo d_hi)) - 97#32)).toNat % 64) |||
          d_lo >>> ((BitVec.ofNat 64 (96 - clz128 d_lo d_hi)).toNat % 64)) =
      BitVec.ofNat 64 ((u128OfPair d_lo d_hi).toNat / 2 ^ (96 - clz128 d_lo d_hi)) := by
    apply BitVec.eq_of_toNat_eq
    refine Eq.trans (shr128_gadget_toNat d_lo d_hi hd_shift_pos (by omega) hd_top_lt
      (fun h64 => shlAmt_sub97_mod64 (by omega) hd95)) ?_
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hd_hat_eq :
      BitVec.zeroExtend 64
        (BitVec.truncate 32 (BitVec.ofNat 64 ((u128OfPair d_lo d_hi).toNat / 2 ^ (96 - clz128 d_lo d_hi)))) + 1#64 =
      BitVec.ofNat 64 ((u128OfPair d_lo d_hi).toNat / 2 ^ (96 - clz128 d_lo d_hi) + 1) := by
    let q := (u128OfPair d_lo d_hi).toNat / 2 ^ (96 - clz128 d_lo d_hi)
    have hq32 : q < 2 ^ 32 := by omega
    change BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 q)) + 1#64 = BitVec.ofNat 64 (q + 1)
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : q < 2 ^ 64), Nat.mod_eq_of_lt hq32,
        Nat.mod_eq_of_lt (by omega : q < 2 ^ 64), show 1 % 2 ^ 64 = 1 by decide,
        Nat.mod_eq_of_lt (by omega : q + 1 < 2 ^ 64)]
  wp_erased_steps
  simp only [hd_shift_eq, hd_shr_eq, hd_hat_eq]
  exact branch5_loop_ok hd_ne hd95 (u128OfPair n_lo n_hi).toNat 0#64 0#64 n_lo n_hi
    rfl hn63 (by omega) (by simp [u128OfPair_toNat]) (Or.inl hdiff)

/-! ### `SepNoTpidr` Instances & Main Entry Point Theorem -/

private def u128DivRemV4Spec' : V4CallSpec SepProp where
  cc := ccId_sret 4
  pre := fun args =>
    match args with
    | [Val.int .w64 _, Val.int .w64 _, Val.int .w64 d_lo, Val.int .w64 d_hi, Val.int .w64 sret] =>
        ⌜u128OfPair d_lo d_hi ≠ 0#128 ∧ sret.toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsToUninit sret 32
    | _ => ⌜False⌝
  post := fun args _ =>
    match args with
    | [Val.int .w64 n_lo, Val.int .w64 n_hi, Val.int .w64 d_lo, Val.int .w64 d_hi, Val.int .w64 sret] =>
        sretPost sret n_lo n_hi d_lo d_hi
    | _ => ⌜False⌝

private instance u128DivRemV4Spec'_pre_noTpidr (args : List Val) :
    SepNoTpidr (u128DivRemV4Spec'.pre args) := by
  dsimp only [u128DivRemV4Spec']
  split <;> infer_instance

private instance u128DivRemV4Spec'_post_noTpidr (args rets : List Val) :
    SepNoTpidr (u128DivRemV4Spec'.post args rets) := by
  dsimp only [u128DivRemV4Spec']
  split
  · dsimp only [sretPost, ptsToU64]; infer_instance
  · infer_instance

/-- Full placement-generic 128-bit unsigned division-and-remainder proof for
    `compiler_builtins::int::specialized_div_rem::u128_div_rem`. -/
theorem u128_div_rem_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit
      (pl.atomAddr rNvNtNtCs2CEOJDvxtsK_17compiler_builtins3int19specialized_div_rem12u128_div_remAtom.id)
      (CodeAtomLoaded rNvNtNtCs2CEOJDvxtsK_17compiler_builtins3int19specialized_div_rem12u128_div_remAtom pl)
      u128DivRemSpec := by
  refine abiCallOk_of_v4_tpidr
    (envCtx := u128DivRemEnvCtx) (cc := ccSret4) (stackNeed := 0) (flavor := .sysv)
    (fn := u128DivRem_l2) (v4Spec := u128DivRemV4Spec')
    (Nat.le_refl 0)
    (fun rb => by
      simp only [u128DivRemSpec, u128DivRemV4Spec', readCallConvArgs, ccSret4]
      exact Entails.refl _)
    (fun rb rb' => by
      simp only [u128DivRemSpec, u128DivRemV4Spec', readCallConvArgs, ccSret4, sretPost]
      exact Entails.refl _)
    (u128DivRem_lower_l2 pl _ u128DivRemEnvCtx (Entails.refl _))
    ?_
  intro tp args ab
  have halloc : allocaRes u128DivRem_l2.allocas ab = emp := rfl
  have hentry : u128DivRem_l2.entry = 0 := rfl
  dsimp only [wpFnTerm]
  rw [halloc, hentry]
  dsimp only [u128DivRemV4Spec']
  split
  ·   rename_i a1 a2 a3 a4 sret
      refine Entails.trans (by sep_perm :
        (⌜u128OfPair a3 a4 ≠ 0#128 ∧ sret.toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsToUninit sret 32) ∗ emp ⊢
        ⌜u128OfPair a3 a4 ≠ 0#128 ∧ sret.toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsToUninit sret 32) ?_
      refine pure_sepConj_elim_left fun ⟨hd_ne, _⟩ => ?_
      have hclz_n_le : clz128 a1 a2 ≤ 128 := clz128_le a1 a2
      have hclz_d_le : clz128 a3 a4 ≤ 128 := clz128_le a3 a4
      have hule_dn_iff :
          BitVec.ule (BitVec.ofNat 32 (clz128 a3 a4)) (BitVec.ofNat 32 (clz128 a1 a2)) =
            decide (clz128 a3 a4 ≤ clz128 a1 a2) := by
        apply Bool.eq_iff_iff.mpr
        simp only [BitVec.ule, BitVec.toNat_ofNat, decide_eq_true_eq]
        rw [Nat.mod_eq_of_lt (by omega : clz128 a3 a4 < 2 ^ 32),
            Nat.mod_eq_of_lt (by omega : clz128 a1 a2 < 2 ^ 32)]
      wp_erased_steps
      simp only [bvClz_eq_countLeadingZeros, clz128_bv32_eq, hule_dn_iff]
      by_cases hle_lz : clz128 a3 a4 ≤ clz128 a1 a2
      · -- Branch 1 (block 4, `+0054`): `lz_d ≤ lz_n` → `n < 2 * d`
        simp only [hle_lz, decide_true, ↓reduceIte]
        have hlt2d := clz128_le_imp_lt_two_mul hd_ne hle_lz
        wp_erased_steps
        simp only [evalSbbBorrow_w64_ult_eq_lt]
        by_cases hlt_nd : (u128OfPair a1 a2).toNat < (u128OfPair a3 a4).toNat
        · -- `n < d` (block 5, `+0060`): `q = 0, r = n`
          simp only [hlt_nd, decide_true, ↓reduceIte]
          have heq : (u128OfPair 0#64 0#64).toNat * (u128OfPair a3 a4).toNat +
              (u128OfPair a1 a2).toNat = (u128OfPair a1 a2).toNat := by
            simp [u128OfPair_toNat]
          obtain ⟨hqlo, hqhi, hrlo, hrhi⟩ := u128_pair_div_mod_of_eq hd_ne heq hlt_nd
          have h0_128 : (0#128 : BitVec 128) = 0#64 ++ 0#64 := by decide
          refine Entails.trans (sret_split_16_8_8 sret) ?_
          wp_erased_enter
          wp_erased_pure
          rw [sret_addr_16_8]
          refine wpOps_store_sret_uninit rfl ?_
          refine Entails.trans (by sep_perm) ?_
          refine wpOps_store_sret_uninit rfl ?_
          refine Entails.trans (by sep_perm) ?_
          refine wpOps_store_sret_uninit rfl ?_
          wp_erased_steps
          rw [h0_128]
          exact Entails.trans (by sep_perm) (sret_pack_16_8_8 hqlo hqhi hrlo hrhi)
        · -- `d ≤ n` (block 8, `+00ac`): `q = 1, r = n - d`
          simp only [hlt_nd, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hle : (u128OfPair a3 a4).toNat ≤ (u128OfPair a1 a2).toNat := by omega
          have hsub := u128_sub_toNat hle
          have heq : (u128OfPair 1#64 0#64).toNat * (u128OfPair a3 a4).toNat +
              (u128OfPair (a1 - a3) (sbcVal a2 a4 (subPState a1 a3).c)).toNat =
              (u128OfPair a1 a2).toNat := by
            rw [u128OfPair_toNat, BitVec.toNat_zero, Nat.mul_zero, Nat.add_zero, hsub]
            change 1 * _ + _ = _; omega
          have hr_lt : (u128OfPair (a1 - a3) (sbcVal a2 a4 (subPState a1 a3).c)).toNat <
              (u128OfPair a3 a4).toNat := by
            rw [hsub]; omega
          obtain ⟨hqlo, hqhi, hrlo, hrhi⟩ := u128_pair_div_mod_of_eq hd_ne heq hr_lt
          have h1_128 : (1#128 : BitVec 128) = 0#64 ++ 1#64 := by decide
          refine Entails.trans (sret_split_16_8_8 sret) ?_
          wp_erased_enter
          wp_erased_pure
          simp only [evalSbb_w64_ult_eq_sbcVal, sret_addr_16_8]
          refine wpOps_store_sret_uninit rfl ?_
          refine Entails.trans (by sep_perm) ?_
          refine wpOps_store_sret_uninit rfl ?_
          refine Entails.trans (by sep_perm) ?_
          refine wpOps_store_sret_uninit rfl ?_
          wp_erased_steps
          rw [h1_128]
          exact Entails.trans (by sep_perm) (sret_pack_16_8_8 hqlo hqhi hrlo hrhi)
      · -- `lz_n < lz_d` → block 1 (`+0030`)
        simp only [hle_lz, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hlt_lz : clz128 a1 a2 < clz128 a3 a4 := by omega
        have hz_n : BitVec.zeroExtend 64 (BitVec.ofNat 32 (clz128 a1 a2)) =
            BitVec.ofNat 64 (clz128 a1 a2) := zext64_ofNat32_eq (by omega)
        have hz_d : BitVec.zeroExtend 64 (BitVec.ofNat 32 (clz128 a3 a4)) =
            BitVec.ofNat 64 (clz128 a3 a4) := zext64_ofNat32_eq (by omega)
        have hdiff_bv : BitVec.ofNat 32 (clz128 a3 a4) - BitVec.ofNat 32 (clz128 a1 a2) =
            BitVec.ofNat 32 (clz128 a3 a4 - clz128 a1 a2) := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by omega : clz128 a1 a2 < 2 ^ 32),
              Nat.mod_eq_of_lt (by omega : clz128 a3 a4 < 2 ^ 32),
              Nat.mod_eq_of_lt (by omega : clz128 a3 a4 - clz128 a1 a2 < 2 ^ 32),
              show 2 ^ 32 - clz128 a1 a2 + clz128 a3 a4 =
                (clz128 a3 a4 - clz128 a1 a2) + 2 ^ 32 by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hz_diff : BitVec.zeroExtend 64 (BitVec.ofNat 32 (clz128 a3 a4 - clz128 a1 a2)) =
            BitVec.ofNat 64 (clz128 a3 a4 - clz128 a1 a2) := zext64_ofNat32_eq (by omega)
        rw [hz_n, hz_d, hdiff_bv, hz_diff]
        have hule63_iff :
            BitVec.ule (BitVec.truncate 32 (BitVec.ofNat 64 (clz128 a1 a2))) 63#32 =
              decide (clz128 a1 a2 ≤ 63) := by
          apply Bool.eq_iff_iff.mpr
          simp only [BitVec.ule, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
            BitVec.toNat_ofNat, decide_eq_true_eq]
          rw [Nat.mod_eq_of_lt (by omega : clz128 a1 a2 < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : clz128 a1 a2 < 2 ^ 32)]
        wp_erased_steps
        rw [hule63_iff]
        by_cases hn63 : clz128 a1 a2 ≤ 63
        · -- `lz_n ≤ 63` → block 6 (`+006c`)
          simp only [hn63, decide_true, ↓reduceIte]
          have hule95_iff :
              BitVec.ule (BitVec.truncate 32 (BitVec.ofNat 64 (clz128 a3 a4))) 95#32 =
                decide (clz128 a3 a4 ≤ 95) := by
            apply Bool.eq_iff_iff.mpr
            simp only [BitVec.ule, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
              BitVec.toNat_ofNat, decide_eq_true_eq]
            rw [Nat.mod_eq_of_lt (by omega : clz128 a3 a4 < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : clz128 a3 a4 < 2 ^ 32)]
          wp_erased_steps
          rw [hule95_iff]
          by_cases hd95 : clz128 a3 a4 ≤ 95
          · -- `lz_d ≤ 95` → block 9 (`+00c4`)
            simp only [hd95, decide_true, ↓reduceIte]
            have huge32_iff :
                BitVec.ule 32#32
                    (BitVec.truncate 32 (BitVec.ofNat 64 (clz128 a3 a4 - clz128 a1 a2))) =
                  decide (32 ≤ clz128 a3 a4 - clz128 a1 a2) := by
              apply Bool.eq_iff_iff.mpr
              simp only [BitVec.ule, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
                BitVec.toNat_ofNat, decide_eq_true_eq]
              rw [Nat.mod_eq_of_lt (by omega : clz128 a3 a4 - clz128 a1 a2 < 2 ^ 64),
                  Nat.mod_eq_of_lt (by omega : clz128 a3 a4 - clz128 a1 a2 < 2 ^ 32)]
            wp_erased_steps
            rw [huge32_iff]
            by_cases hdiff : 32 ≤ clz128 a3 a4 - clz128 a1 a2
            · -- Branch 5 (block 13, `+014c`): `lz_d - lz_n ≥ 32`
              simp only [hdiff, decide_true, ↓reduceIte]
              exact branch5_blk_ok hd_ne hn63 hd95 hdiff
            · -- Branch 4 (block 10, `+00cc`): `lz_d - lz_n < 32`
              simp only [hdiff, decide_false, Bool.false_eq_true, ↓reduceIte]
              exact branch4_blk_ok hd_ne hn63 hlt_lz (by omega)
          · -- Branch 3 (block 7, `+0074`): `lz_d > 95` (`d < 2^32`)
            simp only [hd95, decide_false, Bool.false_eq_true, ↓reduceIte]
            obtain ⟨ha4_0, ha3_32⟩ := (clz128_gt_95_iff a3 a4).mp (by omega)
            subst ha4_0
            have ha3_ne : a3 ≠ 0#64 := fun h => hd_ne ((u128OfPair_eq_zero_iff a3 0#64).mpr ⟨h, rfl⟩)
            exact branch3_blk_ok ha3_ne ha3_32
        · -- Branch 2 (block 2, `+0038`): `lz_n > 63` (so `n_hi = d_hi = 0`)
          simp only [hn63, decide_false, Bool.false_eq_true, ↓reduceIte]
          have ha2_0 : a2 = 0#64 := (clz128_gt_63_iff a1 a2).mp (by omega)
          have ha4_0 : a4 = 0#64 := (clz128_gt_63_iff a3 a4).mp (by omega)
          subst ha2_0; subst ha4_0
          have ha3_ne : a3 ≠ 0#64 := fun h => hd_ne ((u128OfPair_eq_zero_iff a3 0#64).mpr ⟨h, rfl⟩)
          exact branch2_blk_ok ha3_ne
  · exact pure_sepConj_elim_left fun h => False.elim h

/-- Exported `@[fn_spec]` symbol wrapper for `u128_div_rem`. -/
@[fn_spec "_RNvNtNtCs2CEOJDvxtsK_17compiler_builtins3int19specialized_div_rem12u128_div_rem"]
theorem u128_div_rem_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr u128DivRemSym =
      pl.atomAddr rNvNtNtCs2CEOJDvxtsK_17compiler_builtins3int19specialized_div_rem12u128_div_remAtom.id) :
    AbiCallOk onExit
      (pl.symAddr u128DivRemSym)
      (CodeAtomLoaded rNvNtNtCs2CEOJDvxtsK_17compiler_builtins3int19specialized_div_rem12u128_div_remAtom pl)
      u128DivRemSpec := by
  rw [hsym]
  exact u128_div_rem_atom_ok onExit pl

end VerifiedLibraries.RustStd

end
