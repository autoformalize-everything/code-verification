/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.CompilerBuiltins.U128DivContracts
public import VerifiedLibraries.RustStd.Proofs.CompilerBuiltins.U128DivPure
public import VerifiedLibraries.RustStd.Proofs.CompilerBuiltins.U128DivRemV4
public import ProofLib.Arm64.V4.Upper
public import VerifiedLibraries.RustStd.Proofs.CcTable
import ProofLib.Core.V4.Tactics
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers

/-!
# Branch 5 Long-Division Loop & Shared V4 Helpers (`VerifiedLibraries.RustStd.Proofs.CompilerBuiltins.U128DivLoop`)

Shared ProofLib V4 `sret` postcondition helpers, pure-op bridge lemmas, shared return block
(`B3`, `+0048`), and the full Branch 5 long-division loop proof (`B14..B23`, `+0188..+0308`)
by strong induction on `rem.toNat`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.U128DivLoop

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.RustStd
open VerifiedLibraries.RustStd.U128DivPure

@[expose] def u128DivRemEnvCtx : Arm64EnvCtx where
  symAddr := fun _ => 0#64
  calls := fun _ _ _ => False
  callsInd := fun _ _ _ => False

@[expose] def sretPost (sret n_lo n_hi d_lo d_hi : BitVec 64) : SepProp :=
  let n := u128OfPair n_lo n_hi
  let d := u128OfPair d_lo d_hi
  let q := n / d
  let r := n % d
  ptsToU64 sret .full (u128Lo q) ∗
  ptsToU64 (sret + 8#64) .full (u128Hi q) ∗
  ptsToU64 (sret + 16#64) .full (u128Lo r) ∗
  ptsToU64 (sret + 24#64) .full (u128Hi r)

@[expose] def u128DivRemV4Spec : V4CallSpec SepProp where
  cc := ccId_sret 4
  pre := fun args =>
    match args with
    | [Val.int .w64 _, Val.int .w64 _, Val.int .w64 d_lo, Val.int .w64 d_hi, Val.int .w64 sret] =>
        ⌜u128OfPair d_lo d_hi ≠ 0#128 ∧ sret.toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsToUninit sret 32
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [Val.int .w64 n_lo, Val.int .w64 n_hi, Val.int .w64 d_lo, Val.int .w64 d_hi, Val.int .w64 sret],
      [] => sretPost sret n_lo n_hi d_lo d_hi
    | _, _ => ⌜False⌝

/-! ### Reusable `sret` Buffer & V4 Pure-Op Helpers -/

theorem sret_split_4 (sret : BitVec 64) :
    ptsToUninit sret 32 ⊢
      ptsToUninit sret 8 ∗ ptsToUninit (sret + 8#64) 8 ∗
      ptsToUninit (sret + 16#64) 8 ∗ ptsToUninit (sret + 24#64) 8 := by
  have h1 : ptsToUninit sret 32 = ptsToUninit sret 8 ∗ ptsToUninit (sret + 8#64) 24 :=
    ptsToUninit_split sret 8 24 (by omega)
  have h2 : ptsToUninit (sret + 8#64) 24 = ptsToUninit (sret + 8#64) 8 ∗ ptsToUninit (sret + 16#64) 16 := by
    have := ptsToUninit_split (sret + 8#64) 8 16 (by omega)
    simpa [BitVec.add_assoc] using this
  have h3 : ptsToUninit (sret + 16#64) 16 = ptsToUninit (sret + 16#64) 8 ∗ ptsToUninit (sret + 24#64) 8 := by
    have := ptsToUninit_split (sret + 16#64) 8 8 (by omega)
    simpa [BitVec.add_assoc] using this
  rw [h1, h2, h3]
  exact Entails.refl _

theorem sret_split_16_8_8 (sret : BitVec 64) :
    ptsToUninit sret 32 ⊢
      ptsToUninit sret 16 ∗ ptsToUninit (sret + 16#64) 8 ∗ ptsToUninit (sret + 24#64) 8 := by
  have h1 : ptsToUninit sret 32 = ptsToUninit sret 16 ∗ ptsToUninit (sret + 16#64) 16 :=
    ptsToUninit_split sret 16 16 (by omega)
  have h2 : ptsToUninit (sret + 16#64) 16 = ptsToUninit (sret + 16#64) 8 ∗ ptsToUninit (sret + 24#64) 8 := by
    have := ptsToUninit_split (sret + 16#64) 8 8 (by omega)
    simpa [BitVec.add_assoc] using this
  rw [h1, h2]
  exact Entails.refl _

theorem sret_addr_16_8 (sret : BitVec 64) : sret + 16#64 + 8#64 = sret + 24#64 := by
  rw [BitVec.add_assoc]; rfl

theorem wpOps_store_sret_uninit {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {w : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {a : BitVec 64} {n : Nat} {F : SepProp}
    (hAddr : (envGet env addrVar).as64 = a)
    (hCont : (F ∗ ptsTo a .full (Val.encodeLE w (envGet env valVar))) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k)
    (hn : n = w.bytes := by rfl) :
    (ptsToUninit a n ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k := by
  subst hn
  exact wpOps_store_uninit_erased (A := arm64V4Arch) hAddr
    (Entails.trans (Entails.of_eq (sepConj_comm _ _)) hCont)

theorem encodeLE_w64_int (w : BitVec 64) : Val.encodeLE .w64 (.int .w64 w) = leBytes64 w := rfl

theorem encodeLE_w128_v128 (v : BitVec 128) : Val.encodeLE .w128 (.v128 v) = leBytes128 v := rfl

theorem sret_pack_4 {sret n_lo n_hi d_lo d_hi q_lo q_hi r_lo r_hi : BitVec 64}
    (hqlo : q_lo = u128Lo (u128OfPair n_lo n_hi / u128OfPair d_lo d_hi))
    (hqhi : q_hi = u128Hi (u128OfPair n_lo n_hi / u128OfPair d_lo d_hi))
    (hrlo : r_lo = u128Lo (u128OfPair n_lo n_hi % u128OfPair d_lo d_hi))
    (hrhi : r_hi = u128Hi (u128OfPair n_lo n_hi % u128OfPair d_lo d_hi)) :
    (ptsTo sret .full (leBytes64 q_lo) ∗
     ptsTo (sret + 8#64) .full (leBytes64 q_hi) ∗
     ptsTo (sret + 16#64) .full (leBytes64 r_lo) ∗
     ptsTo (sret + 24#64) .full (leBytes64 r_hi)) ⊢
    |==> (emp ∗ sretPost sret n_lo n_hi d_lo d_hi) := by
  rw [hqlo, hqhi, hrlo, hrhi]
  refine Entails.trans ?_ (bupd_intro _)
  dsimp only [sretPost, ptsToU64]
  exact by sep_perm

theorem sret_pack_16_8_8 {sret n_lo n_hi d_lo d_hi q_lo q_hi r_lo r_hi : BitVec 64}
    (hqlo : q_lo = u128Lo (u128OfPair n_lo n_hi / u128OfPair d_lo d_hi))
    (hqhi : q_hi = u128Hi (u128OfPair n_lo n_hi / u128OfPair d_lo d_hi))
    (hrlo : r_lo = u128Lo (u128OfPair n_lo n_hi % u128OfPair d_lo d_hi))
    (hrhi : r_hi = u128Hi (u128OfPair n_lo n_hi % u128OfPair d_lo d_hi)) :
    (ptsTo sret .full (leBytes128 (q_hi ++ q_lo)) ∗
     ptsTo (sret + 16#64) .full (leBytes64 r_lo) ∗
     ptsTo (sret + 24#64) .full (leBytes64 r_hi)) ⊢
    |==> (emp ∗ sretPost sret n_lo n_hi d_lo d_hi) := by
  have h128 : leBytes128 (q_hi ++ q_lo) = leBytes64 q_lo ++ leBytes64 q_hi := by
    rw [AtomSep.Pure.leBytes128_eq_append_leBytes64, BitVec.extractLsb'_append_eq_right,
        BitVec.extractLsb'_append_eq_left]
  rw [h128, ptsTo_append (by simp), length_leBytes64]
  exact Entails.trans (by sep_perm) (sret_pack_4 hqlo hqhi hrlo hrhi)

theorem val_ite_w64 (b : Bool) (x y : BitVec 64) :
    (if b = true then Val.int W.w64 x else Val.int W.w64 y) =
    Val.int W.w64 (if b = true then x else y) := by
  cases b <;> rfl

theorem val_ite_w32 (b : Bool) (x y : BitVec 32) :
    (if b = true then Val.int W.w32 x else Val.int W.w32 y) =
    Val.int W.w32 (if b = true then x else y) := by
  cases b <;> rfl

theorem ite_udiv_w64 (a b : BitVec 64) :
    (if (b.toNat == 0) = true then 0#64 else a / b) = a / b := by
  split
  · rename_i h
    have hb : b = 0#64 := BitVec.eq_of_toNat_eq (by simpa using h)
    subst hb; simp
  · rfl

theorem evalOvfPred_addU_w64 (a b : BitVec 64) :
    evalOvfPred .addU .w64 a b = (addPState a b).c := by
  simp only [evalOvfPred, W.bits, addPState_c]

theorem evalAdc_w64_eq_adcVal (a b : BitVec 64) (c : Bool) :
    evalAdc .w64 a b c = adcVal a b c := by
  simp only [evalAdc, W.bits, adcVal_eq]
  cases c <;> simp

theorem evalSbb_w64_eq_sbcVal (a b : BitVec 64) (bIn : Bool) :
    evalSbb .w64 a b bIn = sbcVal a b (!bIn) := by
  simp only [evalSbb, W.bits, sbcVal_eq]
  cases bIn <;> simp

theorem evalSbb_w64_ult_eq_sbcVal (a_lo a_hi b_lo b_hi : BitVec 64) :
    evalSbb .w64 a_hi b_hi (a_lo.ult b_lo) = sbcVal a_hi b_hi (subPState a_lo b_lo).c := by
  rw [evalSbb_w64_eq_sbcVal]
  congr 1
  rw [subPState_c]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', BitVec.ult, decide_eq_false_iff_not, decide_eq_true_eq,
    BitVec.le_def]; omega

theorem evalSbbBorrow_w64_ult_eq_lt (a_lo a_hi b_lo b_hi : BitVec 64) :
    evalSbbBorrow .w64 a_hi b_hi (a_lo.ult b_lo) =
      decide ((u128OfPair a_lo a_hi).toNat < (u128OfPair b_lo b_hi).toNat) := by
  simp only [evalSbbBorrow, W.bits, u128OfPair_toNat]
  have ha0 := a_lo.isLt; have hb0 := b_lo.isLt
  apply Bool.eq_iff_iff.mpr
  by_cases hlt : a_lo.toNat < b_lo.toNat
  · have hult : a_lo.ult b_lo = true := by simp [BitVec.ult, hlt]
    simp only [hult, ↓reduceIte, decide_eq_true_eq]; omega
  · have hult : a_lo.ult b_lo = false := by simp [BitVec.ult, hlt]
    simp only [hult, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, decide_eq_true_eq]; omega

theorem bvClz_eq_countLeadingZeros {n : Nat} (v : BitVec n) :
    bvClz v = Arm64.countLeadingZeros v := by
  suffices ∀ k, bvClz.go v k = AsmCore.countLeadingZeros.loop v k from this n
  intro k
  induction k with
  | zero => rfl
  | succ k ih => simp only [bvClz.go, AsmCore.countLeadingZeros.loop, ih]

theorem bv64_msub_udiv_eq_umod (a d : BitVec 64) :
    a - (a / d) * d = a % d := by
  apply BitVec.eq_of_toNat_eq
  by_cases hd : d.toNat = 0
  · have hd0 : d = 0#64 := BitVec.eq_of_toNat_eq (by simpa using hd)
    subst hd0; simp
  · have ha := a.isLt
    have hmul_le : (a.toNat / d.toNat) * d.toNat ≤ a.toNat := by
      have := Nat.div_add_mod a.toNat d.toNat
      rw [Nat.mul_comm] at this; omega
    have hmul_lt : (a.toNat / d.toNat) * d.toNat < 2 ^ 64 := by omega
    rw [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_udiv, BitVec.toNat_umod,
        Nat.mod_eq_of_lt hmul_lt]
    have hdiv := Nat.div_add_mod a.toNat d.toNat
    rw [Nat.mul_comm] at hdiv
    have h1 : 2 ^ 64 - (a.toNat / d.toNat) * d.toNat + a.toNat = a.toNat % d.toNat + 2 ^ 64 := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem cinc_not_c_eq (c : Bool) (x : BitVec 64) :
    (if (!c) = true then x else x + 1#64) = if c = true then x + 1#64 else x := by
  cases c <;> rfl

/-! ### Small BitVec Shift-Amount Helpers -/

theorem zext_sub_trunc_ofNat {c k : Nat} (hk : k ≤ c) (hc : c < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 c - BitVec.truncate 32 (BitVec.ofNat 64 k)) =
      BitVec.ofNat 64 (c - k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega : k < 2 ^ 32),
      Nat.mod_eq_of_lt hc]
  have h4 : (2 ^ 32 - k + c) % 2 ^ 32 = c - k := by
    rw [show 2 ^ 32 - k + c = (c - k) + 2 ^ 32 by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)
  rw [h4, Nat.mod_eq_of_lt (by omega : c - k < 2 ^ 64)]

theorem shlAmt_sub1_mod64 {lz : Nat} (h1 : 1 ≤ lz) (h63 : lz ≤ 63) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 lz) - 1#32)).toNat % 64 =
      63 - (64 - lz) := by
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : lz < 2 ^ 64), Nat.mod_eq_of_lt (by omega : lz < 2 ^ 32),
      show 1 % 2 ^ 32 = 1 by decide]
  have hsub : (2 ^ 32 - 1 + lz) % 2 ^ 32 = lz - 1 := by
    rw [show 2 ^ 32 - 1 + lz = (lz - 1) + 2 ^ 32 by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hsub, Nat.mod_eq_of_lt (by omega)]; omega

theorem shlAmt_sub97_mod64 {lz : Nat} (h33 : 33 ≤ lz) (h95 : lz ≤ 95) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 lz) - 97#32)).toNat % 64 =
      63 - (96 - lz) := by
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : lz < 2 ^ 64), Nat.mod_eq_of_lt (by omega : lz < 2 ^ 32),
      show 97 % 2 ^ 32 = 97 by decide,
      Nat.mod_eq_of_lt (by omega : 2 ^ 32 - 97 + lz < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : 2 ^ 32 - 97 + lz < 2 ^ 64)]
  omega

theorem shlAmt_not32_mod64 {s : Nat} (hs : s < 64) :
    (BitVec.zeroExtend 64 (~~~(BitVec.truncate 32 (BitVec.ofNat 64 s)))).toNat % 64 = 63 - s := by
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : s < 2 ^ 64), Nat.mod_eq_of_lt (by omega : s < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : 2 ^ 32 - 1 - s < 2 ^ 64)]
  omega

theorem bv64_and64_eq_zero_of_lt {s : Nat} (hs : s < 64) :
    BitVec.ofNat 64 s &&& 64#64 = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi_lt
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, Bool.and_eq_false_iff]
  by_cases hi6 : i = 6
  · subst hi6; left
    simp only [BitVec.getLsbD_ofNat, show (6 : Nat) < 64 by omega, decide_true, Bool.true_and,
      Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hs]; decide
  · right
    simp only [BitVec.getLsbD_ofNat, hi_lt, decide_true, Bool.true_and]
    by_cases hlt : i < 6
    · match i, hlt with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => decide
    · rw [Nat.testBit_eq_decide_div_mod_eq,
          Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by omega) (by omega) : 2 ^ 6 < 2 ^ i)]
      decide

theorem zext64_ofNat32_eq {k : Nat} (hk : k < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 k) = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]

/-- Shared return block 3 (`+0048`): stores `(q_lo, q_hi)` at `[sret]` and `(r_lo, r_hi)` at
    `[sret + 16]` and returns. -/
theorem shared_ret_blk_ok {onExit : ProcessOutcome → Prop} {tp : BitVec 64}
    {ab : AllocaId → BitVec 64}
    {sret n_lo n_hi d_lo d_hi q_lo q_hi r_lo r_hi : BitVec 64}
    (hqlo : q_lo = u128Lo (u128OfPair n_lo n_hi / u128OfPair d_lo d_hi))
    (hqhi : q_hi = u128Hi (u128OfPair n_lo n_hi / u128OfPair d_lo d_hi))
    (hrlo : r_lo = u128Lo (u128OfPair n_lo n_hi % u128OfPair d_lo d_hi))
    (hrhi : r_hi = u128Hi (u128OfPair n_lo n_hi % u128OfPair d_lo d_hi)) :
    ptsToUninit sret 32 ⊢
      wpBlockTerm arm64V4Arch .erased u128DivRemEnvCtx { tlsBase := tp } u128DivRem_l2 ab
        (fun _ => |==> (emp ∗ sretPost sret n_lo n_hi d_lo d_hi))
        (fun _ => |==> (emp ∗ sretPost sret n_lo n_hi d_lo d_hi))
        (fun out _ => onExit out)
        3 [Val.int .w64 r_lo, Val.int .w64 r_hi, Val.int .w64 sret,
           Val.int .w64 q_lo, Val.int .w64 q_hi] := by
  refine Entails.trans (sret_split_4 sret) ?_
  wp_erased_enter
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
  refine Entails.trans (by sep_perm : _ ⊢
    ptsTo sret .full (leBytes64 q_lo) ∗ ptsTo (sret + 8#64) .full (leBytes64 q_hi) ∗
    ptsTo (sret + 16#64) .full (leBytes64 r_lo) ∗ ptsTo (sret + 24#64) .full (leBytes64 r_hi)) ?_
  exact sret_pack_4 hqlo hqhi hrlo hrhi

/-! ### Branch 5 Exits (`B17`, `B21`, `B19`) -/

/-- Exit 5.1 (block 17, `+022c`): `rem < 2^64` and `d < 2^64`, finish with 64-bit `udiv`/`msub`. -/
private theorem branch5_exit1_blk_ok {onExit : ProcessOutcome → Prop} {tp : BitVec 64}
    {ab : AllocaId → BitVec 64}
    {sret n_lo n_hi d_lo q_lo q_hi r_lo : BitVec 64}
    (hd_ne : d_lo ≠ 0#64)
    (hinv : (u128OfPair q_lo q_hi).toNat * (u128OfPair d_lo 0#64).toNat +
        (u128OfPair r_lo 0#64).toNat = (u128OfPair n_lo n_hi).toNat) :
    ptsToUninit sret 32 ⊢
      wpBlockTerm arm64V4Arch .erased u128DivRemEnvCtx { tlsBase := tp } u128DivRem_l2 ab
        (fun _ => |==> (emp ∗ sretPost sret n_lo n_hi d_lo 0#64))
        (fun _ => |==> (emp ∗ sretPost sret n_lo n_hi d_lo 0#64))
        (fun out _ => onExit out)
        17 [Val.int .w64 r_lo, Val.int .w64 d_lo, Val.int .w64 sret,
            Val.int .w64 q_lo, Val.int .w64 q_hi] := by
  have hd128 : u128OfPair d_lo 0#64 ≠ 0#128 := fun h => hd_ne ((u128OfPair_eq_zero_iff d_lo 0#64).mp h).1
  have hd_pos : 0 < d_lo.toNat :=
    Nat.pos_of_ne_zero fun h0 => hd_ne (BitVec.eq_of_toNat_eq (by simpa using h0))
  have hr_eq : r_lo - (r_lo / d_lo) * d_lo = r_lo % d_lo := bv64_msub_udiv_eq_umod r_lo d_lo
  have hqadd_lt : (u128OfPair q_lo q_hi).toNat + (r_lo / d_lo).toNat < 2 ^ 128 := by
    have hn_lt := (u128OfPair n_lo n_hi).isLt
    have h1 : (u128OfPair d_lo 0#64).toNat = d_lo.toNat := by simp [u128OfPair_toNat]
    have h2 : (u128OfPair r_lo 0#64).toNat = r_lo.toNat := by simp [u128OfPair_toNat]
    rw [h1, h2] at hinv
    have hdiv := Nat.div_add_mod r_lo.toNat d_lo.toNat
    have hmul : ((u128OfPair q_lo q_hi).toNat + r_lo.toNat / d_lo.toNat) * 1 ≤
        ((u128OfPair q_lo q_hi).toNat + r_lo.toNat / d_lo.toNat) * d_lo.toNat :=
      Nat.mul_le_mul_left _ hd_pos
    rw [Nat.mul_one, Nat.add_mul, Nat.mul_comm (r_lo.toNat / d_lo.toNat)] at hmul
    rw [BitVec.toNat_udiv]; omega
  have hq_val := u128_add_cinc_toNat hqadd_lt
  have heq : (u128OfPair (q_lo + r_lo / d_lo)
        (if (addPState q_lo (r_lo / d_lo)).c = true then q_hi + 1#64 else q_hi)).toNat *
        (u128OfPair d_lo 0#64).toNat +
      (u128OfPair (r_lo - (r_lo / d_lo) * d_lo) 0#64).toNat = (u128OfPair n_lo n_hi).toNat := by
    rw [hq_val, hr_eq, Nat.add_mul]
    have h1 : (u128OfPair d_lo 0#64).toNat = d_lo.toNat := by simp [u128OfPair_toNat]
    have h2 : (u128OfPair (r_lo % d_lo) 0#64).toNat = r_lo.toNat % d_lo.toNat := by
      simp [u128OfPair_toNat, BitVec.toNat_umod]
    have h3 : (u128OfPair r_lo 0#64).toNat = r_lo.toNat := by simp [u128OfPair_toNat]
    rw [h1, h3] at hinv; rw [h1, h2, BitVec.toNat_udiv]
    have hdiv := Nat.div_add_mod r_lo.toNat d_lo.toNat
    rw [Nat.mul_comm] at hdiv; omega
  have hr_lt : (u128OfPair (r_lo - (r_lo / d_lo) * d_lo) 0#64).toNat < (u128OfPair d_lo 0#64).toNat := by
    rw [hr_eq]; simp only [u128OfPair_toNat, BitVec.toNat_zero, Nat.mul_zero, Nat.add_zero, BitVec.toNat_umod]
    exact Nat.mod_lt _ hd_pos
  obtain ⟨hqlo, hqhi, hrlo, hrhi⟩ := u128_pair_div_mod_of_eq hd128 heq hr_lt
  refine Entails.trans (sret_split_4 sret) ?_
  wp_erased_enter
  wp_erased_pure
  simp only [evalBinOp, ite_udiv_w64, evalOvfPred_addU_w64, cinc_not_c_eq]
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

/-- Exit 5.2 (block 21, `+02c8`): `lz_d ≤ lz_r` so `r < 2 * d`, compare `r` with `d` once. -/
private theorem branch5_exit2_blk_ok {onExit : ProcessOutcome → Prop} {tp : BitVec 64}
    {ab : AllocaId → BitVec 64}
    {sret n_lo n_hi d_lo d_hi q_lo q_hi r_lo r_hi : BitVec 64}
    (hd_ne : u128OfPair d_lo d_hi ≠ 0#128)
    (hle_lz : clz128 d_lo d_hi ≤ clz128 r_lo r_hi)
    (hinv : (u128OfPair q_lo q_hi).toNat * (u128OfPair d_lo d_hi).toNat +
        (u128OfPair r_lo r_hi).toNat = (u128OfPair n_lo n_hi).toNat) :
    ptsToUninit sret 32 ⊢
      wpBlockTerm arm64V4Arch .erased u128DivRemEnvCtx { tlsBase := tp } u128DivRem_l2 ab
        (fun _ => |==> (emp ∗ sretPost sret n_lo n_hi d_lo d_hi))
        (fun _ => |==> (emp ∗ sretPost sret n_lo n_hi d_lo d_hi))
        (fun out _ => onExit out)
        21 [Val.int .w64 r_lo, Val.int .w64 r_hi, Val.int .w64 d_lo, Val.int .w64 d_hi,
            Val.int .w64 sret, Val.int .w64 q_lo, Val.int .w64 q_hi] := by
  wp_erased_steps
  simp only [evalSbbBorrow_w64_ult_eq_lt]
  by_cases hlt : (u128OfPair r_lo r_hi).toNat < (u128OfPair d_lo d_hi).toNat
  · simp only [hlt, decide_true, ↓reduceIte]
    obtain ⟨hqlo, hqhi, hrlo, hrhi⟩ := u128_pair_div_mod_of_eq hd_ne hinv hlt
    exact shared_ret_blk_ok hqlo hqhi hrlo hrhi
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hd_le : (u128OfPair d_lo d_hi).toNat ≤ (u128OfPair r_lo r_hi).toNat := by omega
    have hr_lt2d := clz128_le_imp_lt_two_mul hd_ne hle_lz
    have hd_pos : 0 < (u128OfPair d_lo d_hi).toNat :=
      Nat.pos_of_ne_zero fun h0 => hd_ne (BitVec.eq_of_toNat_eq (by simpa using h0))
    have hq1_lt : (u128OfPair q_lo q_hi).toNat + (1#64).toNat < 2 ^ 128 := by
      have hn_lt := (u128OfPair n_lo n_hi).isLt
      have hmul : ((u128OfPair q_lo q_hi).toNat + 1) * 1 ≤
          ((u128OfPair q_lo q_hi).toNat + 1) * (u128OfPair d_lo d_hi).toNat :=
        Nat.mul_le_mul_left _ hd_pos
      rw [Nat.mul_one, Nat.add_mul, Nat.one_mul] at hmul
      rw [show (1#64).toNat = 1 by decide]; omega
    have hq_val := u128_add_cinc_toNat hq1_lt
    have hr_val := u128_sub_toNat hd_le
    have heq : (u128OfPair (q_lo + 1#64)
          (if (addPState q_lo 1#64).c = true then q_hi + 1#64 else q_hi)).toNat *
          (u128OfPair d_lo d_hi).toNat +
        (u128OfPair (r_lo - d_lo) (sbcVal r_hi d_hi (subPState r_lo d_lo).c)).toNat =
        (u128OfPair n_lo n_hi).toNat := by
      rw [hq_val, hr_val, show (1#64).toNat = 1 by decide, Nat.add_mul, Nat.one_mul]; omega
    have hr_lt : (u128OfPair (r_lo - d_lo) (sbcVal r_hi d_hi (subPState r_lo d_lo).c)).toNat <
        (u128OfPair d_lo d_hi).toNat := by rw [hr_val]; omega
    obtain ⟨hqlo, hqhi, hrlo, hrhi⟩ := u128_pair_div_mod_of_eq hd_ne heq hr_lt
    refine Entails.trans (sret_split_4 sret) ?_
    wp_erased_enter
    wp_erased_pure
    simp only [evalOvfPred_addU_w64, evalSbb_w64_ult_eq_sbcVal, cinc_not_c_eq]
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

/-- Exit 5.3 (block 19, `+0268`): `lz_r ≤ 63`, `lz_r < lz_d`, `lz_d - lz_r < 32`, and `r < 2^127`
    (so `q_hat * d < r + d < 2^128` never overflows!). -/
private theorem branch5_exit3_blk_ok {onExit : ProcessOutcome → Prop} {tp : BitVec 64}
    {ab : AllocaId → BitVec 64}
    {sret n_lo n_hi d_lo d_hi q_lo q_hi r_lo r_hi : BitVec 64}
    (hd_ne : u128OfPair d_lo d_hi ≠ 0#128)
    (hr63 : clz128 r_lo r_hi ≤ 63)
    (hlt : clz128 r_lo r_hi < clz128 d_lo d_hi)
    (hdiff : clz128 d_lo d_hi - clz128 r_lo r_hi < 32)
    (hr_small : (u128OfPair r_lo r_hi).toNat < 2 ^ 127)
    (hinv : (u128OfPair q_lo q_hi).toNat * (u128OfPair d_lo d_hi).toNat +
        (u128OfPair r_lo r_hi).toNat = (u128OfPair n_lo n_hi).toNat) :
    let r_shift := 64 - clz128 r_lo r_hi
    let r_top_nat := (u128OfPair r_lo r_hi).toNat / 2 ^ r_shift
    ptsToUninit sret 32 ⊢
      wpBlockTerm arm64V4Arch .erased u128DivRemEnvCtx { tlsBase := tp } u128DivRem_l2 ab
        (fun _ => |==> (emp ∗ sretPost sret n_lo n_hi d_lo d_hi))
        (fun _ => |==> (emp ∗ sretPost sret n_lo n_hi d_lo d_hi))
        (fun out _ => onExit out)
        19 [Val.int .w64 r_lo, Val.int .w64 r_hi, Val.int .w64 d_lo, Val.int .w64 d_hi,
            Val.int .w64 sret, Val.int .w64 q_lo, Val.int .w64 q_hi, Val.int .w64 (d_hi <<< 1),
            Val.int .w64 (BitVec.ofNat 64 r_shift), Val.int .w64 (BitVec.ofNat 64 r_top_nat)] := by
  intro r_shift r_top_nat
  obtain ⟨hs1, hs64, hr_bd, hd_bd, hd_top_ge, hd_top_lt, hq_lt, hq_le, hq_ub⟩ :=
    branch4_qhat_bounds hd_ne hr63 hlt hdiff
  let d_top_nat := (u128OfPair d_lo d_hi).toNat / 2 ^ r_shift
  let q_hat_nat := r_top_nat / d_top_nat
  change (u128OfPair r_lo r_hi).toNat < 2 ^ (64 + r_shift) at hr_bd
  change (u128OfPair d_lo d_hi).toNat < 2 ^ (64 + r_shift) at hd_bd
  change 2 ^ 32 ≤ d_top_nat at hd_top_ge
  change d_top_nat < 2 ^ 64 at hd_top_lt
  change q_hat_nat < 2 ^ 32 at hq_lt
  change (u128OfPair r_lo r_hi).toNat / (u128OfPair d_lo d_hi).toNat ≤ q_hat_nat at hq_le
  change q_hat_nat * (u128OfPair d_lo d_hi).toNat <
    (u128OfPair r_lo r_hi).toNat + (u128OfPair d_lo d_hi).toNat at hq_ub
  have hr_top_lt : r_top_nat < 2 ^ 64 :=
    Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add, Nat.add_comm]; exact hr_bd)
  have hd_top_eq : (if ((BitVec.ofNat 64 r_shift &&& 64#64) != 0#64) = true then
      d_hi >>> ((BitVec.ofNat 64 r_shift).toNat % 64)
    else
      d_hi <<< 1 <<<
          ((BitVec.zeroExtend 64 (~~~BitVec.truncate 32 (BitVec.ofNat 64 r_shift))).toNat % 64) |||
        d_lo >>> ((BitVec.ofNat 64 r_shift).toNat % 64)) = BitVec.ofNat 64 d_top_nat := by
    apply BitVec.eq_of_toNat_eq
    refine Eq.trans (shr128_gadget_toNat d_lo d_hi hs1 (by omega) hd_bd
      (fun h64 => shlAmt_not32_mod64 h64)) ?_
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd_top_lt]
  have hdiv_eq : BitVec.ofNat 64 r_top_nat / BitVec.ofNat 64 d_top_nat = BitVec.ofNat 64 q_hat_nat := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_udiv, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hr_top_lt, Nat.mod_eq_of_lt hd_top_lt,
        Nat.mod_eq_of_lt (by omega : q_hat_nat < 2 ^ 64)]
  let qh := BitVec.ofNat 64 q_hat_nat
  have hqh_toNat : qh.toNat = q_hat_nat := by
    simp only [qh, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hr_ne : u128OfPair r_lo r_hi ≠ 0#128 := fun h0 => by
    have := (clz128_gt_63_iff r_lo r_hi).mpr ((u128OfPair_eq_zero_iff r_lo r_hi).mp h0).2; omega
  have hd_lt_r : (u128OfPair d_lo d_hi).toNat < (u128OfPair r_lo r_hi).toNat :=
    clz128_lt_imp_lt hr_ne hlt
  have hprod_lt128 : (u128OfPair d_lo d_hi).toNat * qh.toNat < 2 ^ 128 := by
    rw [hqh_toNat, Nat.mul_comm]; omega
  have hprod_eq := u128_mul_u64_toNat hprod_lt128
  have hd_pos : 0 < (u128OfPair d_lo d_hi).toNat :=
    Nat.pos_of_ne_zero fun h0 => hd_ne (BitVec.eq_of_toNat_eq (by simpa using h0))
  wp_erased_enter
  wp_erased_pure
  simp only [evalBinOp, ite_udiv_w64, BitVec.zero_or]
  rw [hd_top_eq, hdiv_eq]
  refine wpOps_cons_umulh_erased (va := d_lo) (vb := qh) rfl ?_
  wp_erased_steps
  simp only [evalSbbBorrow_w64_ult_eq_lt]
  dsimp only [qh]
  by_cases hlt_prod :
      (u128OfPair r_lo r_hi).toNat <
        (u128OfPair (d_lo * qh)
          (((d_lo.zeroExtend 128 * qh.zeroExtend 128) >>> 64).truncate 64 + d_hi * qh)).toNat
  · -- r < prod < r + d → block 20 (+02a0): q + (q_hat - 1), (r + d) - prod
    have hlt_prod' := hlt_prod
    dsimp only [qh] at hlt_prod'
    simp only [hlt_prod', decide_true, ↓reduceIte]
    have hgt : (u128OfPair r_lo r_hi).toNat < (u128OfPair d_lo d_hi).toNat * qh.toNat := by
      rw [← hprod_eq]; exact hlt_prod
    have hq_pos : 1 ≤ qh.toNat := by
      cases hq0 : qh.toNat with
      | zero => rw [hq0, Nat.mul_zero] at hgt; omega
      | succ k => omega
    have hq_sub : (qh - 1#64).toNat = qh.toNat - 1 := by
      rw [BitVec.toNat_sub]; have := qh.isLt
      change (2 ^ 64 - 1 + qh.toNat) % 2 ^ 64 = qh.toNat - 1
      rw [show 2 ^ 64 - 1 + qh.toNat = (qh.toNat - 1) + 2 ^ 64 by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hqm1_mul : (qh.toNat - 1) * (u128OfPair d_lo d_hi).toNat + (u128OfPair d_lo d_hi).toNat =
        (u128OfPair d_lo d_hi).toNat * qh.toNat := by
      rw [Nat.mul_comm (u128OfPair d_lo d_hi).toNat qh.toNat,
          show (qh.toNat - 1) * (u128OfPair d_lo d_hi).toNat + (u128OfPair d_lo d_hi).toNat =
            (qh.toNat - 1 + 1) * (u128OfPair d_lo d_hi).toNat by rw [Nat.add_mul, Nat.one_mul],
          show qh.toNat - 1 + 1 = qh.toNat by omega]
    have hqnew_lt : (u128OfPair q_lo q_hi).toNat + (qh - 1#64).toNat < 2 ^ 128 := by
      have hn_lt := (u128OfPair n_lo n_hi).isLt
      have hmul : ((u128OfPair q_lo q_hi).toNat + (qh.toNat - 1)) * 1 ≤
          ((u128OfPair q_lo q_hi).toNat + (qh.toNat - 1)) * (u128OfPair d_lo d_hi).toNat :=
        Nat.mul_le_mul_left _ hd_pos
      rw [Nat.mul_one, Nat.add_mul] at hmul
      have hprod_comm : (u128OfPair d_lo d_hi).toNat * qh.toNat =
          q_hat_nat * (u128OfPair d_lo d_hi).toNat := by rw [hqh_toNat, Nat.mul_comm]
      rw [hq_sub]; omega
    have hq_val := u128_add_cinc_toNat hqnew_lt
    have hp_mod : ((u128OfPair d_lo d_hi).toNat * qh.toNat) % 2 ^ 128 =
        (u128OfPair (d_lo * qh)
          (((d_lo.zeroExtend 128 * qh.zeroExtend 128) >>> 64).truncate 64 + d_hi * qh)).toNat := by
      rw [← hprod_eq]; exact Nat.mod_eq_of_lt (u128OfPair _ _).isLt
    have hub' : (u128OfPair d_lo d_hi).toNat * qh.toNat <
        (u128OfPair r_lo r_hi).toNat + (u128OfPair d_lo d_hi).toNat := by
      rw [hqh_toNat, Nat.mul_comm]; exact hq_ub
    have hr_val := u128_add_sub_wrap_toNat (a_lo := d_lo) (a_hi := d_hi) (b_lo := r_lo) (b_hi := r_hi)
      (p_lo := d_lo * qh)
      (p_hi := ((d_lo.zeroExtend 128 * qh.zeroExtend 128) >>> 64).truncate 64 + d_hi * qh)
      (P := (u128OfPair d_lo d_hi).toNat * qh.toNat)
      hp_mod (by omega) (by have := (u128OfPair d_lo d_hi).isLt; omega)
    dsimp only at hr_val
    have heq : (u128OfPair (q_lo + (qh - 1#64))
          (if (addPState q_lo (qh - 1#64)).c = true then q_hi + 1#64 else q_hi)).toNat *
          (u128OfPair d_lo d_hi).toNat +
        (u128OfPair (r_lo + d_lo - d_lo * qh)
          (sbcVal (adcVal r_hi d_hi (addPState r_lo d_lo).c)
            (((d_lo.zeroExtend 128 * qh.zeroExtend 128) >>> 64).truncate 64 + d_hi * qh)
            (subPState (r_lo + d_lo) (d_lo * qh)).c)).toNat = (u128OfPair n_lo n_hi).toNat := by
      rw [hq_val, hq_sub, hr_val, Nat.add_mul]; omega
    have hr_lt : (u128OfPair (r_lo + d_lo - d_lo * qh)
        (sbcVal (adcVal r_hi d_hi (addPState r_lo d_lo).c)
          (((d_lo.zeroExtend 128 * qh.zeroExtend 128) >>> 64).truncate 64 + d_hi * qh)
          (subPState (r_lo + d_lo) (d_lo * qh)).c)).toNat < (u128OfPair d_lo d_hi).toNat := by
      rw [hr_val]; omega
    obtain ⟨hqlo, hqhi, hrlo, hrhi⟩ := u128_pair_div_mod_of_eq hd_ne heq hr_lt
    refine Entails.trans (sret_split_4 sret) ?_
    wp_erased_enter
    wp_erased_pure
    simp only [evalOvfPred_addU_w64, evalAdc_w64_eq_adcVal, evalSbb_w64_ult_eq_sbcVal, cinc_not_c_eq]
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
  · -- prod ≤ r → block 23 (+02f0): q + q_hat, r - prod
    have hlt_prod' := hlt_prod
    dsimp only [qh] at hlt_prod'
    simp only [hlt_prod', decide_false, Bool.false_eq_true, ↓reduceIte]
    have hle : (u128OfPair (d_lo * qh)
        (((d_lo.zeroExtend 128 * qh.zeroExtend 128) >>> 64).truncate 64 + d_hi * qh)).toNat ≤
        (u128OfPair r_lo r_hi).toNat := by omega
    have hsub := u128_sub_toNat hle
    have hprod_le_r : q_hat_nat * (u128OfPair d_lo d_hi).toNat ≤ (u128OfPair r_lo r_hi).toNat := by
      rw [hprod_eq, hqh_toNat, Nat.mul_comm] at hle; exact hle
    have hq_eq : q_hat_nat = (u128OfPair r_lo r_hi).toNat / (u128OfPair d_lo d_hi).toNat := by
      have hle_div : q_hat_nat ≤ (u128OfPair r_lo r_hi).toNat / (u128OfPair d_lo d_hi).toNat :=
        (Nat.le_div_iff_mul_le hd_pos).mpr hprod_le_r
      omega
    have hqnew_lt : (u128OfPair q_lo q_hi).toNat + qh.toNat < 2 ^ 128 := by
      have hn_lt := (u128OfPair n_lo n_hi).isLt
      have hmul : ((u128OfPair q_lo q_hi).toNat + qh.toNat) * 1 ≤
          ((u128OfPair q_lo q_hi).toNat + qh.toNat) * (u128OfPair d_lo d_hi).toNat :=
        Nat.mul_le_mul_left _ hd_pos
      rw [Nat.mul_one, Nat.add_mul, hqh_toNat] at hmul; omega
    have hq_val := u128_add_cinc_toNat hqnew_lt
    have heq : (u128OfPair (q_lo + qh)
          (if (addPState q_lo qh).c = true then q_hi + 1#64 else q_hi)).toNat *
          (u128OfPair d_lo d_hi).toNat +
        (u128OfPair (r_lo - d_lo * qh)
          (sbcVal r_hi (((d_lo.zeroExtend 128 * qh.zeroExtend 128) >>> 64).truncate 64 + d_hi * qh)
            (subPState r_lo (d_lo * qh)).c)).toNat = (u128OfPair n_lo n_hi).toNat := by
      rw [hq_val, hsub, hprod_eq, hqh_toNat, Nat.add_mul, Nat.mul_comm (u128OfPair d_lo d_hi).toNat]
      omega
    have hr_lt : (u128OfPair (r_lo - d_lo * qh)
        (sbcVal r_hi (((d_lo.zeroExtend 128 * qh.zeroExtend 128) >>> 64).truncate 64 + d_hi * qh)
          (subPState r_lo (d_lo * qh)).c)).toNat < (u128OfPair d_lo d_hi).toNat := by
      rw [hsub, hprod_eq, hqh_toNat, hq_eq]
      have hdiv := Nat.div_add_mod (u128OfPair r_lo r_hi).toNat (u128OfPair d_lo d_hi).toNat
      have hmod := Nat.mod_lt (u128OfPair r_lo r_hi).toNat hd_pos
      omega
    obtain ⟨hqlo, hqhi, hrlo, hrhi⟩ := u128_pair_div_mod_of_eq hd_ne heq hr_lt
    refine Entails.trans (sret_split_4 sret) ?_
    wp_erased_enter
    wp_erased_pure
    simp only [evalOvfPred_addU_w64, evalSbb_w64_ult_eq_sbcVal, cinc_not_c_eq]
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

/-! ### Branch 5 Long-Division Loop (`B14..B16`, `+0188..+0228`) -/

/-- Full Branch 5 loop proof (block 14, `+0188`), proved by strong induction on `rem.toNat`. -/
theorem branch5_loop_ok {onExit : ProcessOutcome → Prop} {tp : BitVec 64}
    {ab : AllocaId → BitVec 64}
    {sret n_lo n_hi d_lo d_hi : BitVec 64}
    (hd_ne : u128OfPair d_lo d_hi ≠ 0#128)
    (hd95 : clz128 d_lo d_hi ≤ 95) :
    ∀ (m : Nat) (q_lo q_hi r_lo r_hi : BitVec 64),
      (u128OfPair r_lo r_hi).toNat = m →
      clz128 r_lo r_hi ≤ 63 →
      clz128 r_lo r_hi < clz128 d_lo d_hi →
      (u128OfPair q_lo q_hi).toNat * (u128OfPair d_lo d_hi).toNat +
        (u128OfPair r_lo r_hi).toNat = (u128OfPair n_lo n_hi).toNat →
      (32 ≤ clz128 d_lo d_hi - clz128 r_lo r_hi ∨ (u128OfPair r_lo r_hi).toNat < 2 ^ 127) →
      let d_shift := 96 - clz128 d_lo d_hi
      let d_hat := (u128OfPair d_lo d_hi).toNat / 2 ^ d_shift + 1
      ptsToUninit sret 32 ⊢
        wpBlockTerm arm64V4Arch .erased u128DivRemEnvCtx { tlsBase := tp } u128DivRem_l2 ab
          (fun _ => |==> (emp ∗ sretPost sret n_lo n_hi d_lo d_hi))
          (fun _ => |==> (emp ∗ sretPost sret n_lo n_hi d_lo d_hi))
          (fun out _ => onExit out)
          14 [Val.int .w64 r_lo, Val.int .w64 r_hi, Val.int .w64 d_lo, Val.int .w64 d_hi,
              Val.int .w64 sret, Val.int .w64 q_lo, Val.int .w64 q_hi,
              Val.int .w64 (BitVec.ofNat 64 (clz128 d_lo d_hi)), Val.int .w64 (d_hi <<< 1),
              Val.int .w64 (BitVec.ofNat 64 d_shift), Val.int .w64 (BitVec.ofNat 64 d_hat),
              Val.int .w64 (BitVec.ofNat 64 (clz128 r_lo r_hi)), Val.int .w64 64#64] := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro q_lo q_hi r_lo r_hi hm hr63 hlt hinv hstep_or_small d_shift d_hat
    let r_shift := 64 - clz128 r_lo r_hi
    let r_top_nat := (u128OfPair r_lo r_hi).toNat / 2 ^ r_shift
    have hr_ne : u128OfPair r_lo r_hi ≠ 0#128 := fun h0 => by
      have := (clz128_gt_63_iff r_lo r_hi).mpr ((u128OfPair_eq_zero_iff r_lo r_hi).mp h0).2; omega
    obtain ⟨_, hr2⟩ := clz128_pow2_bounds hr_ne
    have hr_bd : (u128OfPair r_lo r_hi).toNat < 2 ^ (64 + r_shift) := by
      rw [show 64 + r_shift = 128 - clz128 r_lo r_hi by omega]; exact hr2
    have hr_top_lt : r_top_nat < 2 ^ 64 :=
      Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add, Nat.add_comm]; exact hr_bd)
    have hr_sh32 : BitVec.truncate 32 64#64 - BitVec.truncate 32 (BitVec.ofNat 64 (clz128 r_lo r_hi)) =
        BitVec.ofNat 32 r_shift := by
      have hz := zext_sub_trunc_ofNat (c := 64) (k := clz128 r_lo r_hi) (by omega) (by decide)
      apply BitVec.eq_of_toNat_eq
      have ht := congrArg (fun x => (BitVec.truncate 32 x).toNat) hz
      simpa [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
        BitVec.toNat_ofNat] using ht
    have hr_sh64 : BitVec.zeroExtend 64 (BitVec.ofNat 32 r_shift) = BitVec.ofNat 64 r_shift :=
      zext64_ofNat32_eq (by omega)
    have hsh1_64 : (1#64 : BitVec 64).toNat % 64 = 1 := rfl
    have hr_top_eq : (if ((BitVec.ofNat 64 r_shift &&& 64#64) != 0#64) = true then
        r_hi >>> ((BitVec.ofNat 64 r_shift).toNat % 64)
      else
        r_hi <<< 1 <<<
            ((BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (clz128 r_lo r_hi)) - 1#32)).toNat % 64) |||
          r_lo >>> ((BitVec.ofNat 64 r_shift).toNat % 64)) = BitVec.ofNat 64 r_top_nat := by
      apply BitVec.eq_of_toNat_eq
      refine Eq.trans (shr128_gadget_toNat r_lo r_hi (by omega) (by omega) hr_bd
        (fun h64 => shlAmt_sub1_mod64 (by omega) hr63)) ?_
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr_top_lt]
    have hult_step_iff :
        BitVec.ult (BitVec.ofNat 32 r_shift) (BitVec.truncate 32 (BitVec.ofNat 64 d_shift)) =
          decide (r_shift < d_shift) := by
      apply Bool.eq_iff_iff.mpr
      simp only [BitVec.ult, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
        BitVec.toNat_ofNat, decide_eq_true_eq]
      rw [Nat.mod_eq_of_lt (by omega : r_shift < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : d_shift < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : d_shift < 2 ^ 32)]
    wp_erased_steps
    simp only [hr_sh32, hr_sh64, hr_top_eq, hult_step_iff]
    by_cases hlt_step : r_shift < d_shift
    · -- Exit 5.3 (block 19, `+0268`): r_shift < d_shift, i.e., lz_d - lz_r < 32
      simp only [hlt_step, decide_true, ↓reduceIte]
      have hdiff32 : clz128 d_lo d_hi - clz128 r_lo r_hi < 32 := by omega
      have hr_small : (u128OfPair r_lo r_hi).toNat < 2 ^ 127 := by
        rcases hstep_or_small with hge | hsm
        · omega
        · exact hsm
      exact branch5_exit3_blk_ok hd_ne hr63 hlt hdiff32 hr_small hinv
    · -- Loop body (block 15, `+01b4`): d_shift ≤ r_shift, i.e., 32 ≤ lz_d - lz_r
      simp only [hlt_step, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hge_step : d_shift ≤ r_shift := by omega
      have hdiff32 : 32 ≤ clz128 d_lo d_hi - clz128 r_lo r_hi := by omega
      obtain ⟨_, _, _, _, hstep_lt, hq_ge, hq_lt, hqd_lt, hqadd_lt, hqnew_lt,
              hsub_pos, hsub_lt_r, hnew_inv, hr_dec, hr_lt127⟩ :=
        branch5_step_spec hd_ne hd95 hr63 hdiff32 hinv
      obtain ⟨_, _, _, _, hd_hat_ge, hd_hat_le, _, _⟩ := branch5_dhat_bounds hd_ne hd95
      let shift_step := r_shift - d_shift
      let q_step_nat := r_top_nat / d_hat
      change shift_step < 64 at hstep_lt
      change 1 ≤ q_step_nat at hq_ge
      change q_step_nat < 2 ^ 33 at hq_lt
      change 2 ^ 31 + 1 ≤ d_hat at hd_hat_ge
      change d_hat ≤ 2 ^ 32 at hd_hat_le
      change q_step_nat * (u128OfPair d_lo d_hi).toNat < 2 ^ 128 at hqd_lt
      change q_step_nat * 2 ^ shift_step < 2 ^ 128 at hqadd_lt
      change (u128OfPair q_lo q_hi).toNat + q_step_nat * 2 ^ shift_step < 2 ^ 128 at hqnew_lt
      change q_step_nat * (u128OfPair d_lo d_hi).toNat * 2 ^ shift_step <
        (u128OfPair r_lo r_hi).toNat at hsub_lt_r
      change ((u128OfPair q_lo q_hi).toNat + q_step_nat * 2 ^ shift_step) *
          (u128OfPair d_lo d_hi).toNat +
          ((u128OfPair r_lo r_hi).toNat -
            q_step_nat * (u128OfPair d_lo d_hi).toNat * 2 ^ shift_step) =
          (u128OfPair n_lo n_hi).toNat at hnew_inv
      change (u128OfPair r_lo r_hi).toNat -
          q_step_nat * (u128OfPair d_lo d_hi).toNat * 2 ^ shift_step <
          (u128OfPair r_lo r_hi).toNat at hr_dec
      change (u128OfPair r_lo r_hi).toNat -
          q_step_nat * (u128OfPair d_lo d_hi).toNat * 2 ^ shift_step < 2 ^ 127 at hr_lt127
      have hstep32 : BitVec.ofNat 32 r_shift - BitVec.truncate 32 (BitVec.ofNat 64 d_shift) =
          BitVec.ofNat 32 shift_step := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_sub, BitVec.toNat_setWidth,
          BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : d_shift < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : d_shift < 2 ^ 32),
            Nat.mod_eq_of_lt (by omega : r_shift < 2 ^ 32),
            show 2 ^ 32 - d_shift + r_shift = shift_step + 2 ^ 32 by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : shift_step < 2 ^ 32)]
      have hstep64 : BitVec.zeroExtend 64 (BitVec.ofNat 32 shift_step) = BitVec.ofNat 64 shift_step :=
        zext64_ofNat32_eq (by omega)
      rw [hstep32, hstep64]
      have hd_hat_lt64 : d_hat < 2 ^ 64 := by omega
      have hq_div_eq : BitVec.ofNat 64 r_top_nat / BitVec.ofNat 64 d_hat = BitVec.ofNat 64 q_step_nat := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_udiv, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt hr_top_lt, Nat.mod_eq_of_lt hd_hat_lt64,
            Nat.mod_eq_of_lt (by omega : q_step_nat < 2 ^ 64)]
      have hnot_mod : (BitVec.zeroExtend 64 (~~~BitVec.truncate 32 (BitVec.ofNat 64 shift_step))).toNat % 64 =
          63 - shift_step := shlAmt_not32_mod64 hstep_lt
      have hsh_mod : (BitVec.ofNat 64 shift_step).toNat % 64 = shift_step := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : shift_step < 2 ^ 64),
            Nat.mod_eq_of_lt hstep_lt]
      let qs := BitVec.ofNat 64 q_step_nat
      have hqs_toNat : qs.toNat = q_step_nat := by
        simp only [qs, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      let p_lo := d_lo * qs
      let p_hi := ((d_lo.zeroExtend 128 * qs.zeroExtend 128) >>> 64).truncate 64 + d_hi * qs
      let ps_lo := p_lo <<< shift_step
      let ps_hi := (p_hi <<< shift_step) ||| ((p_lo >>> 1) >>> (63 - shift_step))
      let qa_lo := qs <<< shift_step
      let qa_hi := (qs >>> 1) >>> (63 - shift_step)
      let q_lo' := qa_lo + q_lo
      let q_hi' := adcVal qa_hi q_hi (addPState qa_lo q_lo).c
      let r_lo' := r_lo - ps_lo
      let r_hi' := sbcVal r_hi ps_hi (subPState r_lo ps_lo).c
      have hp_val : (u128OfPair p_lo p_hi).toNat = q_step_nat * (u128OfPair d_lo d_hi).toNat := by
        have h := u128_mul_u64_toNat (d_lo := d_lo) (d_hi := d_hi) (q := qs)
          (by rw [hqs_toNat, Nat.mul_comm]; exact hqd_lt)
        rw [hqs_toNat, Nat.mul_comm] at h; exact h
      have hps_val : (u128OfPair ps_lo ps_hi).toNat =
          q_step_nat * (u128OfPair d_lo d_hi).toNat * 2 ^ shift_step := by
        have h := shl128_gadget_toNat p_lo p_hi hstep_lt
          (by rw [hp_val]; have := (u128OfPair r_lo r_hi).isLt; omega)
        rw [hp_val] at h; exact h
      have hqa_val : (u128OfPair qa_lo qa_hi).toNat = q_step_nat * 2 ^ shift_step := by
        have h := shl128_gadget_toNat qs 0#64 hstep_lt
          (by simp only [u128OfPair_toNat, BitVec.toNat_zero, Nat.mul_zero, Nat.add_zero, hqs_toNat]; exact hqadd_lt)
        have h0 : (0#64 <<< shift_step) ||| qa_hi = qa_hi := by
          rw [BitVec.zero_shiftLeft, BitVec.zero_or]
        change (u128OfPair qa_lo ((0#64 <<< shift_step) ||| qa_hi)).toNat = _ at h
        rw [h0] at h
        rw [u128OfPair_toNat] at h
        rw [u128OfPair_toNat, BitVec.toNat_zero, Nat.mul_zero, Nat.add_zero, hqs_toNat] at h
        rw [u128OfPair_toNat]; exact h
      have hq'_val : (u128OfPair q_lo' q_hi').toNat =
          (u128OfPair q_lo q_hi).toNat + q_step_nat * 2 ^ shift_step := by
        have h := u128_add_toNat (a_lo := qa_lo) (a_hi := qa_hi) (b_lo := q_lo) (b_hi := q_hi)
          (by rw [hqa_val]; omega)
        dsimp only [q_lo', q_hi']; rw [h, hqa_val, Nat.add_comm]
      have hr'_val : (u128OfPair r_lo' r_hi').toNat =
          (u128OfPair r_lo r_hi).toNat - q_step_nat * (u128OfPair d_lo d_hi).toNat * 2 ^ shift_step := by
        have h := u128_sub_toNat (a_lo := r_lo) (a_hi := r_hi) (b_lo := ps_lo) (b_hi := ps_hi)
          (by rw [hps_val]; exact Nat.le_of_lt hsub_lt_r)
        rw [hps_val] at h; exact h
      have hinv' : (u128OfPair q_lo' q_hi').toNat * (u128OfPair d_lo d_hi).toNat +
          (u128OfPair r_lo' r_hi').toNat = (u128OfPair n_lo n_hi).toNat := by
        rw [hq'_val, hr'_val]; exact hnew_inv
      have hr'_dec : (u128OfPair r_lo' r_hi').toNat < m := by rw [hr'_val, ← hm]; exact hr_dec
      have hr'_lt127 : (u128OfPair r_lo' r_hi').toNat < 2 ^ 127 := by rw [hr'_val]; exact hr_lt127
      wp_erased_enter
      wp_erased_pure
      simp only [evalBinOp, ite_udiv_w64, BitVec.zero_or, bv64_and64_eq_zero_of_lt hstep_lt, beq_self_eq_true]
      rw [hq_div_eq]
      refine wpOps_cons_umulh_erased (va := d_lo) (vb := qs) rfl ?_
      wp_erased_steps
      simp only [hnot_mod, hsh_mod, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        evalOvfPred_addU_w64, evalAdc_w64_eq_adcVal, evalSbb_w64_ult_eq_sbcVal,
        bvClz_eq_countLeadingZeros, clz128_bv32_eq]
      have hule_lz_iff :
          BitVec.ule (BitVec.truncate 32 (BitVec.ofNat 64 (clz128 d_lo d_hi)))
            (BitVec.ofNat 32 (clz128 r_lo' r_hi')) =
            decide (clz128 d_lo d_hi ≤ clz128 r_lo' r_hi') := by
        apply Bool.eq_iff_iff.mpr
        have := clz128_le r_lo' r_hi'
        simp only [BitVec.ule, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
          BitVec.toNat_ofNat, decide_eq_true_eq]
        rw [Nat.mod_eq_of_lt (by omega : clz128 d_lo d_hi < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : clz128 d_lo d_hi < 2 ^ 32),
            Nat.mod_eq_of_lt (by omega : clz128 r_lo' r_hi' < 2 ^ 32)]
      have hule_lz_iff' := hule_lz_iff
      dsimp only [r_lo', r_hi', ps_lo, ps_hi, p_lo, p_hi, qs] at hule_lz_iff' ⊢
      rw [hule_lz_iff']
      by_cases hle_lz : clz128 d_lo d_hi ≤ clz128 r_lo' r_hi'
      · -- Exit 5.2 (block 21, `+02c8`): lz_d ≤ lz_r'
        have hle_lz' := hle_lz
        dsimp only [r_lo', r_hi', ps_lo, ps_hi, p_lo, p_hi, qs] at hle_lz'
        simp only [hle_lz', decide_true, ↓reduceIte]
        exact branch5_exit2_blk_ok hd_ne hle_lz hinv'
      · -- Block 16 (`+0224`): lz_r' < lz_d
        have hle_lz' := hle_lz
        dsimp only [r_lo', r_hi', ps_lo, ps_hi, p_lo, p_hi, qs] at hle_lz'
        simp only [hle_lz', decide_false, Bool.false_eq_true, ↓reduceIte]
        have hlt_lz : clz128 r_lo' r_hi' < clz128 d_lo d_hi := by omega
        have hz_lz : BitVec.zeroExtend 64 (BitVec.ofNat 32 (clz128 r_lo' r_hi')) =
            BitVec.ofNat 64 (clz128 r_lo' r_hi') :=
          zext64_ofNat32_eq (by have := clz128_le r_lo' r_hi'; omega)
        dsimp only [r_lo', r_hi', ps_lo, ps_hi, p_lo, p_hi, qs] at hz_lz
        rw [hz_lz]
        have hule63_iff :
            BitVec.ule (BitVec.truncate 32 (BitVec.ofNat 64 (clz128 r_lo' r_hi'))) 63#32 =
              decide (clz128 r_lo' r_hi' ≤ 63) := by
          apply Bool.eq_iff_iff.mpr
          have := clz128_le r_lo' r_hi'
          simp only [BitVec.ule, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
            BitVec.toNat_ofNat, decide_eq_true_eq]
          rw [Nat.mod_eq_of_lt (by omega : clz128 r_lo' r_hi' < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : clz128 r_lo' r_hi' < 2 ^ 32)]
        dsimp only [r_lo', r_hi', ps_lo, ps_hi, p_lo, p_hi, qs] at hule63_iff
        wp_erased_steps
        rw [hule63_iff]
        by_cases hr'_63 : clz128 r_lo' r_hi' ≤ 63
        · -- Back-edge to block 14 (`+0188`): lz_r' ≤ 63
          have hr'_63' := hr'_63
          dsimp only [r_lo', r_hi', ps_lo, ps_hi, p_lo, p_hi, qs] at hr'_63'
          simp only [hr'_63', decide_true, ↓reduceIte]
          exact ih (u128OfPair r_lo' r_hi').toNat hr'_dec q_lo' q_hi' r_lo' r_hi' rfl
            hr'_63 hlt_lz hinv' (Or.inr hr'_lt127)
        · -- Exit 5.1 (block 17, `+022c`): lz_r' > 63 → d_hi = 0, r_hi' = 0
          have hr'_63' := hr'_63
          dsimp only [r_lo', r_hi', ps_lo, ps_hi, p_lo, p_hi, qs] at hr'_63'
          simp only [hr'_63', decide_false, Bool.false_eq_true, ↓reduceIte]
          have hr'_hi0 : r_hi' = 0#64 := (clz128_gt_63_iff r_lo' r_hi').mp (by omega)
          have hd_hi0 : d_hi = 0#64 := (clz128_gt_63_iff d_lo d_hi).mp (by omega)
          have hd_lo_ne : d_lo ≠ 0#64 := fun h0 =>
            hd_ne ((u128OfPair_eq_zero_iff d_lo d_hi).mpr ⟨h0, hd_hi0⟩)
          rw [hr'_hi0, hd_hi0] at hinv'
          subst hd_hi0
          exact branch5_exit1_blk_ok hd_lo_ne hinv'

end VerifiedLibraries.RustStd.U128DivLoop

end
