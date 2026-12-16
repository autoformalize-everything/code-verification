/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.ReallocBase
public import VerifiedLibraries.Mallocng.Proofs.ReallocFallback
import VerifiedLibraries.Mallocng.Proofs.ReallocEntry
import VerifiedLibraries.Mallocng.Proofs.ReallocInPlaceA
import VerifiedLibraries.Mallocng.Proofs.ShallowHelpers
import ProofLib.Core.V4.Tactics
import ProofLib.Arm64.V4.Arm64ErasedSteps

/-!
# `__libc_realloc` V4 In-Place Resize (`blk 40 .. blk 44 -> blk 36`) & `blk 21` Dispatch (`ReallocInPlace`)

Verifies:
1. Shared `wpOps_store_{w8,uninit_w8,w64}_bupd` helpers for executing `|==>` ghost updates before
   the commit stores in in-place and `mremap` resize paths.
2. `wp_realloc_inplace_40_p_at` (`blk 40 .. blk 44 -> blk 36`): updates IB suffix/footer and
   `[ptr - 3]` header in place, advances `ghostNatMap` & `MallocngStateInv` via
   `Pure.inPlaceResize_inv`, and exits via `wp_realloc_epilogue_36`.
3. `wp_realloc_21_pqr_at`: composes `wp_realloc_slack_21_to_28_at`, `wp_realloc_sizeToClass_29_to_33`,
   `wp_realloc_inplace_40_p_at`, and `wp_realloc_fallback_34_pqr_at`, leaving only `blk 45` (`mremap`)
   as a continuation.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng

open VerifiedLibraries.Mallocng.CcTable
open VerifiedLibraries.Mallocng.ShallowHelpers

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open ProofLib.V4
open ProofLib.V4.Tactics
open ProofLib.Arm64.V4
open ProofLib.Arm64.V4.ErasedSteps
open VerifiedLibraries.Mallocng.ReallocV4
open VerifiedLibraries.MuslRust

local macro "v4_pure1" : tactic =>
  `(tactic| (
    apply wpOps_pure_eval
    focus (
      simp (config := { failIfUnchanged := false }) only
        [evalCorePureOp, evalBinOp, evalUnOp, evalCmpPred, evalOvfPred,
         envGetList_cons_v4, envGetList_nil_v4, envGet_zero_v4, envGet_succ_v4,
         val_asInt_self_v4, List.reverse, List.reverseAux]
      rfl)))

local macro "v4_pures" : tactic => `(tactic| repeat v4_pure1)

local macro "v4_rev" : tactic =>
  `(tactic| (simp (config := { failIfUnchanged := false }) only [List.reverse, List.reverseAux]; rfl))

local macro "v4_args" : tactic =>
  `(tactic| (simp (config := { failIfUnchanged := false }) only
      [envGetList_cons_v4, envGetList_nil_v4, envGet_zero_v4, envGet_succ_v4]; try rfl))

local macro "v4_args_norm" : tactic =>
  `(tactic| simp (config := { failIfUnchanged := false }) only
      [envGetList_cons_v4, envGetList_nil_v4, envGet_zero_v4, envGet_succ_v4])

local macro "v4_cond" : tactic =>
  `(tactic| rw [envGet_zero_v4, realloc_val_asBool_bool])

/-! ## 1. `|==>`-Enabled V4 Store Steppers -/

public section

theorem wpOps_store_w8_bupd {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {addr : BitVec 64} {oldV newV : BitVec 8} {P F : SepProp}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hVal : envGet env valVar = .int .w8 newV)
    (hBupd : P ⊢ |==> (ptsToU8 addr .full oldV ∗ F))
    (hCont : (ptsToU8 addr .full newV ∗ F) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store .w8 addrVar valVar :: rest) env k := by
  have hBupd' : P ⊢ |==> (ptsToUninit addr MemW.w8.bytes ∗ F) :=
    Entails.trans hBupd (Entails.trans (bupd_mono (Entails.trans (sepConj_mono_left F (ptsTo_uninit_of_full addr [oldV])) (bupd_frame_r _ F))) (Entails.of_eq (bupd_trans _)))
  refine wpOps_store_bupd_erased (A := arm64V4Arch) hAddr hBupd' ?_
  rw [hVal]
  exact hCont

theorem wpOps_store_uninit_w8_bupd {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {addr : BitVec 64} {newV : BitVec 8} {P F : SepProp}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hVal : envGet env valVar = .int .w8 newV)
    (hBupd : P ⊢ |==> (ptsToUninit addr 1 ∗ F))
    (hCont : (ptsToU8 addr .full newV ∗ F) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store .w8 addrVar valVar :: rest) env k := by
  refine wpOps_store_bupd_erased (A := arm64V4Arch) hAddr hBupd ?_
  rw [hVal]
  exact hCont

theorem wpOps_store_w64_bupd {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {addr oldV newV : BitVec 64} {P F : SepProp}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hVal : envGet env valVar = .int .w64 newV)
    (hBupd : P ⊢ |==> (ptsToU64 addr .full oldV ∗ F))
    (hCont : (ptsToU64 addr .full newV ∗ F) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store .w64 addrVar valVar :: rest) env k := by
  have hU : ptsToU64 addr .full oldV ⊢ |==> ptsToUninit addr MemW.w64.bytes :=
    ptsTo_uninit_of_full addr (leBytes64 oldV)
  have hBupd' : P ⊢ |==> (ptsToUninit addr MemW.w64.bytes ∗ F) :=
    Entails.trans hBupd (Entails.trans (bupd_mono (Entails.trans (sepConj_mono_left F hU) (bupd_frame_r _ F))) (Entails.of_eq (bupd_trans _)))
  refine wpOps_store_bupd_erased (A := arm64V4Arch) hAddr hBupd' ?_
  rw [hVal]
  exact hCont

theorem wp_realloc_epilogue_36_gen {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {post tailPost : List Val → SepProp} {rv : BitVec 64} {P : SepProp}
    (hpost : P ⊢ post [.int .w64 rv]) :
    P ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg libc_realloc_l2 ab post tailPost onExit 36
      [.int .w64 rv] := by
  wp_erased_enter_l2
  wp_erased_pure
  wp_erased_term
  rw [BitVec.zero_or]
  exact hpost

end

/-! ## 2. Pure Bit-Vector Helpers for `blk 40 .. blk 44` -/

private theorem add_neg3_64 (p : BitVec 64) : p + 0xfffffffffffffffd#64 = p - 3#64 := by bv_omega
private theorem add_neg4_64 (p : BitVec 64) : p + 0xfffffffffffffffc#64 = p - 4#64 := by bv_omega
private theorem add_neg5_64 (p : BitVec 64) : p + 0xfffffffffffffffb#64 = p - 5#64 := by bv_omega

private theorem trunc32_ofNat64 (n : Nat) :
    BitVec.truncate W.w32.bits (BitVec.ofNat 64 n) = BitVec.ofNat 32 n := by
  change BitVec.truncate 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n
  apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]

private theorem zext32_ofNat64 {n : Nat} (hn : n < 2 ^ 32) :
    BitVec.zeroExtend W.w64.bits (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.zeroExtend, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt (Nat.lt_trans hn (by decide : 2 ^ 32 < 2 ^ 64))]

private theorem ibHdrByte_le4_v4 {idx s : Nat} (hidx : idx < 32) (hs1 : 1 ≤ s) (hs4 : s ≤ 4) :
    BitVec.truncate W.w8.bits
      (BitVec.zeroExtend W.w64.bits
        ((BitVec.ofNat 32 idx +
          (BitVec.truncate W.w32.bits (BitVec.ofNat 64 s) <<< ((5#32 : BitVec 32).toNat % W.w32.bits))) &&&
          0xff#32)) =
    Pure.ibHdrByte idx s := by
  have hm5 : (5#32 : BitVec 32).toNat % W.w32.bits = 5 := by
    change (5#32 : BitVec 32).toNat % 32 = 5; decide
  rw [trunc32_ofNat64 s, hm5]
  have hsh : BitVec.ofNat 32 s <<< 5 = BitVec.ofNat 32 (32 * s) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm _ 32,
      Nat.mod_eq_of_lt (by omega : s < 2 ^ 32), Nat.mod_eq_of_lt (by omega : 32 * s < 2 ^ 32)]
  rw [hsh]
  have hadd : BitVec.ofNat 32 idx + BitVec.ofNat 32 (32 * s) = BitVec.ofNat 32 (idx + 32 * s) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : idx < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : 32 * s < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : idx + 32 * s < 2 ^ 32)]
  rw [hadd]
  have hand : BitVec.ofNat 32 (idx + 32 * s) &&& 0xff#32 = BitVec.ofNat 32 (idx + 32 * s) := by
    apply BitVec.eq_of_toNat_eq
    change (BitVec.ofNat 32 (idx + 32 * s)).toNat &&& (2 ^ 8 - 1) = (BitVec.ofNat 32 (idx + 32 * s)).toNat
    rw [Nat.and_two_pow_sub_one_eq_mod]
    simp [Nat.mod_eq_of_lt (by omega : idx + 32 * s < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : idx + 32 * s < 256)]
  rw [hand, zext32_ofNat64 (by omega : idx + 32 * s < 2 ^ 32)]
  unfold Pure.ibHdrByte Pure.ibHdrTag5
  simp only [beq_false_of_ne (by omega : s ≠ 0), hs4, Bool.false_eq_true, ↓reduceIte,
    Nat.mod_eq_of_lt hidx]
  have hor : (idx ||| (s <<< 5)) = idx + 32 * s := by
    have : ∀ (a : Fin 32) (b : Fin 5), (a.val ||| (b.val <<< 5)) = a.val + 32 * b.val := by decide
    exact this ⟨idx, hidx⟩ ⟨s, by omega⟩
  rw [hor]; change BitVec.truncate 8 (BitVec.ofNat 64 (idx + 32 * s)) = BitVec.ofNat 8 (idx + 32 * s)
  apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]

private theorem ibHdrByte_ge5_v4 {idx s : Nat} (hidx : idx < 32) (hs5 : 5 ≤ s) :
    BitVec.truncate W.w8.bits
      (BitVec.zeroExtend W.w64.bits ((BitVec.ofNat 32 idx - 0x60#32) &&& 0xff#32)) =
    Pure.ibHdrByte idx s := by
  have hsub : ((BitVec.ofNat 32 idx - 0x60#32) &&& 0xff#32) = BitVec.ofNat 32 (idx + 160) := by
    have hfin : ∀ a : Fin 32,
        ((BitVec.ofNat 32 a.val - 0x60#32) &&& 0xff#32) = BitVec.ofNat 32 (a.val + 160) := by
      intro a; apply BitVec.eq_of_toNat_eq
      change ((BitVec.ofNat 32 a.val - 0x60#32).toNat &&& (2 ^ 8 - 1)) = (BitVec.ofNat 32 (a.val + 160)).toNat
      rw [Nat.and_two_pow_sub_one_eq_mod]
      have ha := a.isLt
      simp [BitVec.toNat_sub, Nat.mod_eq_of_lt (by omega : a.val < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : a.val + 160 < 2 ^ 32)]; omega
    exact hfin ⟨idx, hidx⟩
  rw [hsub, zext32_ofNat64 (by omega : idx + 160 < 2 ^ 32)]
  unfold Pure.ibHdrByte Pure.ibHdrTag5
  simp only [beq_false_of_ne (by omega : s ≠ 0), show ¬(s ≤ 4) by omega,
    Bool.false_eq_true, ↓reduceIte, Nat.mod_eq_of_lt hidx]
  have hor : (idx ||| (5 <<< 5)) = idx + 160 := by
    have : ∀ a : Fin 32, (a.val ||| (5 <<< 5)) = a.val + 160 := by decide
    exact this ⟨idx, hidx⟩
  rw [hor]; change BitVec.truncate 8 (BitVec.ofNat 64 (idx + 160)) = BitVec.ofNat 8 (idx + 160)
  apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]

/-! ## 3. In-Place Slack Update & Commit (`blk 40 .. blk 44 -> blk 36`) -/

private theorem step_blk43_to_36 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {post tailPost : List Val → SepProp}
    {ptr newB3Val : BitVec 64} {oldB3 newB3 : BitVec 8} {F : SepProp}
    (hb3 : BitVec.truncate W.w8.bits newB3Val = newB3)
    (hpost : (ptsToU8 (ptr - 3#64) .full newB3 ∗ F) ⊢ post [.int .w64 ptr]) :
    (ptsToU8 (ptr - 3#64) .full oldB3 ∗ F) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg libc_realloc_l2 ab post tailPost onExit 43
      [.int .w64 ptr, .int .w64 newB3Val] := by
  wp_erased_enter_l2
  v4_pures
  refine wpOps_store_u8_erased (addr := ptr - 3#64) (oldV := oldB3) (newV := newB3)
    (by rw [envGet_succ_v4, envGet_zero_v4, val_as64_int64]; exact add_neg3_64 ptr)
    (by rw [envGet_zero_v4, hb3]) ?_
  v4_pures; apply ErasedSteps.wpOps_nil_erased
  refine realloc_wpTerm_br_eq (by v4_args_norm; rw [BitVec.zero_or]) ?_
  exact wp_realloc_epilogue_36_gen hpost

private theorem step_blk41_slack {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {post tailPost : List Val → SepProp}
    {slotEnd ptr pEndNew : BitVec 64} {idx remSlack newRemSlack : Nat} {P F : SepProp}
    (hidx_lt32 : idx < 32) (hnr_pos : 1 ≤ newRemSlack) (hnr_lt : newRemSlack < 2 ^ 31)
    (hpEndNew_sub : slotEnd - BitVec.ofNat 64 newRemSlack = pEndNew)
    (hBupd : P ⊢ |==> (ptsToUninit pEndNew newRemSlack ∗
        ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx remSlack) ∗ F))
    (hpost : (ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx newRemSlack) ∗
        activeSlotSuffixSep pEndNew slotEnd newRemSlack ∗ F) ⊢ post [.int .w64 ptr]) :
    P ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg libc_realloc_l2 ab post tailPost onExit 41
      [.int .w64 (BitVec.ofNat 64 newRemSlack), .int .w64 ptr, .int .w64 slotEnd] := by
  have haddr_strb : slotEnd +
      BitVec.signExtend W.w64.bits (0#32 - BitVec.truncate W.w32.bits (BitVec.ofNat 64 newRemSlack)) = pEndNew := by
    rw [trunc32_ofNat64 newRemSlack]
    change slotEnd + ((0#32 - BitVec.ofNat 32 newRemSlack).signExtend 64) = pEndNew
    rw [neg32_sxtw_add hnr_pos hnr_lt, hpEndNew_sub]
  have htoInt_nr : (BitVec.ofNat 32 newRemSlack).toInt = ((newRemSlack : Nat) : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    simp [Nat.mod_eq_of_lt (by omega : newRemSlack < 2 ^ 32), show 2 * newRemSlack < 2 ^ 32 by omega]
  have hsplit5_join : ∀ v : BitVec 32,
      (ptsToU8 (slotEnd - 5#64) .full 0#8 ∗ ptsToU32 (slotEnd - 4#64) .full v) =
      ptsTo (slotEnd - 5#64) .full ([0#8] ++ leBytes32 v) := by
    intro v
    have hsub4 : slotEnd - 4#64 = (slotEnd - 5#64) + BitVec.ofNat 64 ([0#8] : List (BitVec 8)).length := by
      dsimp only [List.length]; exact (sub5_add1_eq_sub4 slotEnd).symm
    dsimp only [ptsToU8, ptsToU32]; rw [hsub4]; exact (ptsTo_append (by simp)).symm
  wp_erased_enter_l2
  v4_pures
  have hu_split : ptsToUninit pEndNew newRemSlack =
      (ptsToUninit pEndNew 1 ∗ ptsToUninit (pEndNew + 1#64) (newRemSlack - 1)) := by
    conv => lhs; rw [show newRemSlack = 1 + (newRemSlack - 1) by omega]
    rw [ptsToUninit_add (by omega)]
  refine wpOps_store_uninit_w8_bupd (addr := pEndNew) (newV := 0#8)
    (F := ptsToUninit (pEndNew + 1#64) (newRemSlack - 1) ∗
      ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx remSlack) ∗ F)
    (by rw [envGet_succ_v4, envGet_zero_v4, val_as64_int64]; exact haddr_strb)
    (by rw [envGet_zero_v4])
    (Entails.trans hBupd (bupd_mono (by rw [hu_split]; sep_frame))) ?_
  v4_pures; apply ErasedSteps.wpOps_nil_erased
  by_cases hnr4 : newRemSlack ≤ 4
  · -- `1 ≤ newRemSlack ≤ 4`: `blk 41 -> blk 44 -> blk 43 -> blk 36`
    have hsle_t : BitVec.sle (BitVec.truncate W.w32.bits (BitVec.ofNat 64 newRemSlack)) 4#32 = true := by
      rw [trunc32_ofNat64 newRemSlack, BitVec.sle_eq_decide, decide_eq_true_iff, htoInt_nr]
      change (((newRemSlack : Nat) : Int) ≤ 4); omega
    refine realloc_wpTerm_condBr_true (by v4_cond; exact hsle_t) (by v4_args) ?_
    have hsuf_eq : (ptsToU8 pEndNew .full 0#8 ∗ ptsToUninit (pEndNew + 1#64) (newRemSlack - 1)) =
        activeSlotSuffixSep pEndNew slotEnd newRemSlack := by
      unfold activeSlotSuffixSep ptsToU8
      simp [beq_false_of_ne (by omega : newRemSlack ≠ 0), hnr4]
    wp_erased_enter_l2
    v4_pures
    refine wpOps_load_w8_keep (addr := ptr - 3#64) (dq := .full) (v := Pure.ibHdrByte idx remSlack)
      (by rw [envGet_zero_v4, val_as64_int64]; exact add_neg3_64 ptr)
      (by sep_frame; exact sepImp_intro (by sep_frame)) ?_
    v4_pures; apply ErasedSteps.wpOps_nil_erased
    refine realloc_wpTerm_br_eq (by v4_args_norm; rw [ibHdrByte_and1f_zext32 hidx_lt32]) ?_
    refine Entails.trans (by rw [← hsuf_eq]; sep_frame)
      (step_blk43_to_36 (oldB3 := Pure.ibHdrByte idx remSlack) (newB3 := Pure.ibHdrByte idx newRemSlack)
        (F := activeSlotSuffixSep pEndNew slotEnd newRemSlack ∗ F)
        (ibHdrByte_le4_v4 hidx_lt32 hnr_pos hnr4) hpost)
  · -- `5 ≤ newRemSlack`: `blk 41 -> blk 42 -> blk 43 -> blk 36`
    have hnr5_ge : 5 ≤ newRemSlack := by omega
    have hsle_f : BitVec.sle (BitVec.truncate W.w32.bits (BitVec.ofNat 64 newRemSlack)) 4#32 = false := by
      rw [trunc32_ofNat64 newRemSlack, BitVec.sle_eq_decide, decide_eq_false_iff_not, htoInt_nr]
      change ¬(((newRemSlack : Nat) : Int) ≤ 4); omega
    refine realloc_wpTerm_condBr_false (by v4_cond; exact hsle_f) (by v4_args) ?_
    wp_erased_enter_l2
    v4_pures
    by_cases hnr5 : newRemSlack = 5
    · have hp5 : pEndNew = slotEnd - 5#64 := by rw [← hpEndNew_sub, hnr5]
      have hu4 : ptsToUninit (pEndNew + 1#64) (newRemSlack - 1) = ptsToUninit (slotEnd - 4#64) 4 := by
        rw [hp5, sub5_add1_eq_sub4 slotEnd, hnr5]
      rw [hu4, hp5]
      refine wpOps_store_u8_erased (addr := slotEnd - 5#64) (oldV := 0#8) (newV := 0#8)
        (by rw [envGet_succ_v4, envGet_zero_v4, val_as64_int64]; exact add_neg5_64 slotEnd)
        (by rw [envGet_zero_v4]) ?_
      v4_pures
      refine Entails.trans (by sep_frame)
        (wpOps_store_uninit_u32_erased (addr := slotEnd - 4#64) (newV := BitVec.ofNat 32 newRemSlack)
          (P := ptsToU8 (slotEnd - 5#64) .full 0#8 ∗
            ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx remSlack) ∗ F)
          (by rw [envGet_succ_v4, envGet_zero_v4, val_as64_int64]; exact add_neg4_64 slotEnd)
          (by rw [envGet_zero_v4, trunc32_ofNat64 newRemSlack]) ?_)
      v4_pures
      refine wpOps_load_w8_keep (addr := ptr - 3#64) (dq := .full) (v := Pure.ibHdrByte idx remSlack)
        (by rw [envGet_zero_v4, val_as64_int64]; exact add_neg3_64 ptr)
        (by sep_frame; exact sepImp_intro (by sep_frame)) ?_
      v4_pures; apply ErasedSteps.wpOps_nil_erased
      refine realloc_wpTerm_br_eq (by v4_args_norm; rw [ibHdrByte_and1f_zext32 hidx_lt32]) ?_
      have hsuf5 : (ptsToU8 (slotEnd - 5#64) .full 0#8 ∗ ptsToU32 (slotEnd - 4#64) .full (BitVec.ofNat 32 5)) =
          activeSlotSuffixSep pEndNew slotEnd 5 := by
        rw [hsplit5_join]; unfold activeSlotSuffixSep; simp
      refine Entails.trans (by rw [hnr5, ← hsuf5]; sep_frame)
        (step_blk43_to_36 (oldB3 := Pure.ibHdrByte idx remSlack) (newB3 := Pure.ibHdrByte idx newRemSlack)
          (F := activeSlotSuffixSep pEndNew slotEnd newRemSlack ∗ F)
          (ibHdrByte_ge5_v4 hidx_lt32 hnr5_ge) hpost)
    · have hnr6 : 6 ≤ newRemSlack := by omega
      have hu6 : ptsToUninit (pEndNew + 1#64) (newRemSlack - 1) =
          (ptsToUninit (pEndNew + 1#64) (newRemSlack - 6) ∗
            ptsToUninit (slotEnd - 5#64) 1 ∗ ptsToUninit (slotEnd - 4#64) 4) := by
        have h1 : newRemSlack - 1 = (newRemSlack - 6) + 5 := by omega
        have h2 : (pEndNew + 1#64) + BitVec.ofNat 64 (newRemSlack - 6) = slotEnd - 5#64 := by
          rw [← hpEndNew_sub]; exact sub_add1_add_sub6_eq_sub5 hnr6
        rw [h1, ptsToUninit_add (by omega), h2, show (5 : Nat) = 1 + 4 from rfl,
          ptsToUninit_add (by decide), sub5_add1_eq_sub4 slotEnd]
      rw [hu6]
      refine Entails.trans (by sep_frame)
        (wpOps_store_uninit_u8_erased (addr := slotEnd - 5#64) (newV := 0#8)
          (P := ptsToU8 pEndNew .full 0#8 ∗ ptsToUninit (pEndNew + 1#64) (newRemSlack - 6) ∗
            ptsToUninit (slotEnd - 4#64) 4 ∗
            ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx remSlack) ∗ F)
          (by rw [envGet_succ_v4, envGet_zero_v4, val_as64_int64]; exact add_neg5_64 slotEnd)
          (by rw [envGet_zero_v4]) ?_)
      v4_pures
      refine Entails.trans (by sep_frame)
        (wpOps_store_uninit_u32_erased (addr := slotEnd - 4#64) (newV := BitVec.ofNat 32 newRemSlack)
          (P := ptsToU8 (slotEnd - 5#64) .full 0#8 ∗ ptsToU8 pEndNew .full 0#8 ∗
            ptsToUninit (pEndNew + 1#64) (newRemSlack - 6) ∗
            ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx remSlack) ∗ F)
          (by rw [envGet_succ_v4, envGet_zero_v4, val_as64_int64]; exact add_neg4_64 slotEnd)
          (by rw [envGet_zero_v4, trunc32_ofNat64 newRemSlack]) ?_)
      v4_pures
      refine wpOps_load_w8_keep (addr := ptr - 3#64) (dq := .full) (v := Pure.ibHdrByte idx remSlack)
        (by rw [envGet_zero_v4, val_as64_int64]; exact add_neg3_64 ptr)
        (by sep_frame; exact sepImp_intro (by sep_frame)) ?_
      v4_pures; apply ErasedSteps.wpOps_nil_erased
      refine realloc_wpTerm_br_eq (by v4_args_norm; rw [ibHdrByte_and1f_zext32 hidx_lt32]) ?_
      have hsuf6 :
          (ptsToU8 pEndNew .full 0#8 ∗ ptsToUninit (pEndNew + 1#64) (newRemSlack - 6) ∗
            ptsToU8 (slotEnd - 5#64) .full 0#8 ∗
            ptsToU32 (slotEnd - 4#64) .full (BitVec.ofNat 32 newRemSlack)) =
          activeSlotSuffixSep pEndNew slotEnd newRemSlack := by
        unfold activeSlotSuffixSep
        simp only [beq_false_of_ne (by omega : newRemSlack ≠ 0), show ¬(newRemSlack ≤ 4) by omega,
          beq_false_of_ne (by omega : newRemSlack ≠ 5), Bool.false_eq_true, ↓reduceIte]
        rw [← hsplit5_join]; dsimp only [ptsToU8]
      refine Entails.trans (by rw [← hsuf6]; sep_frame)
        (step_blk43_to_36 (oldB3 := Pure.ibHdrByte idx remSlack) (newB3 := Pure.ibHdrByte idx newRemSlack)
          (F := activeSlotSuffixSep pEndNew slotEnd newRemSlack ∗ F)
          (ibHdrByte_ge5_v4 hidx_lt32 hnr5_ge) hpost)

/-- V4 stepper for `libc_realloc_l2` `blk 40 .. blk 44 -> blk 36`: updates the IB suffix/footer
    and `[ptr - 3]` header in place, advances `ghostNatMap` & `MallocngStateInv` via
    `Pure.inPlaceResize_inv`, and exits via `wp_realloc_epilogue_36`. -/
public theorem wp_realloc_inplace_40_p_at {vg : VaGranularity}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {tailPost : List Val → SepProp}
    {P : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    {st : Pure.MallocngState} {physAvail slotsAvail physExtra slotsExtra : Nat}
    {retiredIds : List Nat} {gPos idx allocId oldReq newReq off : Nat}
    {ptr : BitVec 64} {bs : List (BitVec 8)} {info : Pure.BlockInfo}
    (hinv : Pure.MallocngStateInv st)
    (hcap : 4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
      physAvail + physExtra ≤ maxHeapPhysInit vg)
    (hP_next : P (Pure.inPlaceResizeState st gPos idx allocId newReq off)
      (physAvail - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq)
      (physAvail - (physAvail - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq) + physExtra)
      (slotsAvail - Pure.reallocSlotsCost newReq)
      (slotsAvail - (slotsAvail - Pure.reallocSlotsCost newReq) + slotsExtra))
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId oldReq off)
    (hsc48 : (st.groups[gPos]'hgPos).sc < 48)
    (hptr : ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off))
    (hptr_nz : ptr ≠ 0#64) (hptr_al : ptr.toNat % 16 = 0)
    (hlen_bs : bs.length ≤ oldReq) (hle_grow : oldReq ≤ newReq)
    (hfit_max : newReq ≤ ((st.groups[gPos]'hgPos).stride - 4) - 16 * off)
    (hnew_thr : newReq ≤ 131051)
    (hphys_avail : Pure.reallocPhysCost newReq ≤ physAvail) :
    let g := st.groups[gPos]'hgPos
    let remSlack := (g.stride - 4) - (16 * off + oldReq)
    let maxReq := (g.stride - 4) - 16 * off
    let offset16 := idx * (g.stride / 16) + off
    (ptsTo ptr .full bs ∗
      ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
      ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info) ∗
      ghostNatMapAuth γ st.allocTable ∗
      sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
      mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
      ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
      ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
      brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
      protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
      sepList (metaAreaSep st.secret) st.metaAreas ∗
      sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
      ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
      activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
      activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) (g.slotEndAddr idx) remSlack ∗
      groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
      sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
      sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos) ∗
      physMem (physAvail + physExtra) ∗ vaSlotsAt vg (slotsAvail + slotsExtra)) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg libc_realloc_l2 ab
      (fun rets => |==> (allocaRes libc_realloc_l2.allocas ab ∗
        reallocGrowV4Post (MallocngHeapPAt vg P γ pl) γ bs oldReq newReq physAvail slotsAvail rets))
      tailPost onExit 40
      [.int .w64 (BitVec.ofNat 64 newReq),
       .int .w64 ptr,
       .int .w64 (BitVec.ofNat 64 maxReq),
       .int .w64 (BitVec.ofNat 64 idx),
       .int .w64 (g.slotEndAddr idx)] := by
  intro g remSlack maxReq offset16
  have hg_mem : g ∈ st.groups := List.getElem_mem hgPos
  have hgw : Pure.GroupWf st g := inv_groups_wf hinv g hg_mem
  have hsf := Pure.reallocSlotFacts_of_userAlloc hgw hidx hsl
  have hidx_lt32 : idx < 32 := Nat.lt_of_le_of_lt (Nat.le_trans hsf.idx_le_act hsf.act_le_last) hsf.last_lt32
  have hstr_lt : g.stride < 2 ^ 31 := hinv.stride_lt_2pow31 g hg_mem hsc48
  let newRemSlack := maxReq - newReq
  have hfit_old : 16 * off + oldReq + 4 ≤ g.stride := hsf.fit_stride
  have hfit_max_g : newReq ≤ (g.stride - 4) - 16 * off := hfit_max
  have hnewRem_eq : newRemSlack = (g.stride - 4) - (16 * off + newReq) := by
    dsimp only [newRemSlack, maxReq]; omega
  have hmax_lt : maxReq < 2 ^ 31 := by dsimp only [maxReq]; omega
  have hnewRem_lt : newRemSlack < 2 ^ 31 := by dsimp only [newRemSlack]; omega
  let slotEnd := g.slotEndAddr idx
  let pEndOld := ptr + BitVec.ofNat 64 oldReq
  let pEndNew := ptr + BitVec.ofNat 64 newReq
  have hva_lim_eq : Pure.PURE_USER_VA_LIMIT = USER_VA_LIMIT := rfl
  have hva_end : g.groupAddr.toNat + 12 + (g.lastIdx + 1) * g.stride + 1 ≤ USER_VA_LIMIT := by
    rw [← hva_lim_eq]; exact hsf.va_end_le
  have hcnt_pos : idx + 1 ≤ g.lastIdx + 1 := by
    have := hsf.idx_le_act; have := hsf.act_le_last; omega
  have hmul_le : (idx + 1) * g.stride ≤ (g.lastIdx + 1) * g.stride := Nat.mul_le_mul_right _ hcnt_pos
  have hidx_mul_le : idx * g.stride + g.stride ≤ (g.lastIdx + 1) * g.stride := by
    rw [← Nat.succ_mul idx g.stride]; exact hmul_le
  have hva_lim : USER_VA_LIMIT < 2 ^ 64 := by decide
  have hptr_g : ptr = g.groupAddr + BitVec.ofNat 64 (16 + idx * g.stride + 16 * off) := by
    change ptr = st.groups[gPos].groupAddr + BitVec.ofNat 64 (16 + idx * st.groups[gPos].stride + 16 * off)
    rw [hptr]; dsimp only [Pure.GroupDesc.slotAddr]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hptr_tn : ptr.toNat = g.groupAddr.toNat + 16 + idx * g.stride + 16 * off := by
    rw [hptr_g, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 16 + idx * g.stride + 16 * off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : g.groupAddr.toNat + (16 + idx * g.stride + 16 * off) < 2 ^ 64)]; omega
  have hptr_va : ptr.toNat + newReq ≤ USER_VA_LIMIT := by omega
  have hptr_64 : ptr.toNat + newReq ≤ 2 ^ 64 := by omega
  have hpEndOld_add : pEndOld + BitVec.ofNat 64 remSlack = slotEnd := by
    dsimp only [pEndOld, slotEnd]
    rw [hptr_g]; unfold Pure.GroupDesc.slotEndAddr
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2; dsimp only [remSlack]; rw [Nat.succ_mul idx g.stride]
    have : 16 * off + oldReq + 4 ≤ g.stride := hfit_old
    omega
  have hpEndNew_eq_sub : slotEnd - BitVec.ofNat 64 newRemSlack = pEndNew := by
    have hadd : pEndNew + BitVec.ofNat 64 newRemSlack = slotEnd := by
      dsimp only [pEndNew, slotEnd]
      rw [hptr_g]; unfold Pure.GroupDesc.slotEndAddr
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2; rw [hnewRem_eq, Nat.succ_mul idx g.stride]
      have : newReq ≤ (g.stride - 4) - 16 * off := hfit_max_g
      have : 16 * off + oldReq + 4 ≤ g.stride := hfit_old
      omega
    rw [← hadd, BitVec.add_sub_cancel]
  -- Collapse old suffix & update ghost map
  let st' := Pure.inPlaceResizeState st gPos idx allocId newReq off
  let newInfo : Pure.BlockInfo := {
    ptr := g.slotAddr idx + BitVec.ofNat 64 (16 * off)
    reqSize := newReq
    groupId := g.groupId
    slotIdx := idx
    offUnits := off
    sc := g.sc
    mapPages := g.mapPages
  }
  have ⟨hinv', htbl', hma_len', hphys_sum'⟩ :=
    Pure.inPlaceResize_inv (newReq := newReq) hinv hgPos hidx hsl hsc48
      (by change newReq < 131052; omega) (by dsimp only [g] at *; omega)
  have hrem_collapse := activeSlotSuffixSep_to_uninit pEndOld slotEnd (by dsimp only [remSlack]; omega) hpEndOld_add
  have huninit_resplit :
      (ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
        ptsToUninit pEndOld remSlack) =
      (ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
        ptsToUninit pEndNew newRemSlack) := by
    have ha1 : (ptr + BitVec.ofNat 64 bs.length) + BitVec.ofNat 64 (oldReq - bs.length) = pEndOld := by
      dsimp only [pEndOld]; rw [BitVec.add_assoc, ← BitVec.ofNat_add, show bs.length + (oldReq - bs.length) = oldReq by omega]
    have ha2 : (ptr + BitVec.ofNat 64 bs.length) + BitVec.ofNat 64 (newReq - bs.length) = pEndNew := by
      dsimp only [pEndNew]; rw [BitVec.add_assoc, ← BitVec.ofNat_add, show bs.length + (newReq - bs.length) = newReq by omega]
    have hlen_eq : (oldReq - bs.length) + remSlack = (newReq - bs.length) + newRemSlack := by
      dsimp only [remSlack]; omega
    rw [← ha1, ← ptsToUninit_add (by dsimp only [remSlack]; omega), hlen_eq, ptsToUninit_add (by omega), ha2]
  have hghost_upd :
      (ghostNatMapAuth γ st.allocTable ∗ ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info)) ⊢
        |==> (ghostNatMapAuth γ st'.allocTable ∗ ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo newInfo)) := by
    rw [htbl']; exact ghostNatMap_update (γ := γ) (Pure.encodeBlockInfo info) (Pure.encodeBlockInfo newInfo)
  let RestInv : SepProp :=
    ptsTo ptr .full bs ∗
    ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
    ghostNatMapAuth γ st'.allocTable ∗
    ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo newInfo) ∗
    sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
    mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
    ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
    ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
    brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
    protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
    sepList (metaAreaSep st.secret) st.metaAreas ∗
    sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
    ptsToU8 (ptr - 4#64) .full 0#8 ∗
    ptsTo (ptr - 2#64) .full (leBytes16 (BitVec.ofNat 16 offset16)) ∗
    activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
    groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
    sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
    sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos) ∗
    physMem (physAvail + physExtra) ∗ vaSlotsAt vg (slotsAvail + slotsExtra)
  -- Shared `|==>` update preparing `ptsToUninit pEndNew newRemSlack ∗ ptsToU8 (ptr - 3) ∗ RestInv`
  have hBupd_prep :
      (ptsTo ptr .full bs ∗
        ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
        ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info) ∗
        ghostNatMapAuth γ st.allocTable ∗
        sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
        mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
        ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
        ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
        brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
        protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
        sepList (metaAreaSep st.secret) st.metaAreas ∗
        sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
        ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
        activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
        activeSlotSuffixSep pEndOld slotEnd remSlack ∗
        groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
        sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
        sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos) ∗
        physMem (physAvail + physExtra) ∗ vaSlotsAt vg (slotsAvail + slotsExtra)) ⊢
      |==> (ptsToUninit pEndNew newRemSlack ∗
        ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx remSlack) ∗ RestInv) := by
    rw [ibHeaderBytes_split_b3]
    have hboth :
        ((ghostNatMapAuth γ st.allocTable ∗ ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info)) ∗
          activeSlotSuffixSep pEndOld slotEnd remSlack) ⊢
        |==> ((ghostNatMapAuth γ st'.allocTable ∗ ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo newInfo)) ∗
          ptsToUninit pEndOld remSlack) :=
      Entails.trans (sepConj_mono hghost_upd hrem_collapse) (bupd_sepConj _ _)
    let Frame : SepProp :=
      ptsTo ptr .full bs ∗
      ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
      sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
      mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
      ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
      ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
      brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
      protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
      sepList (metaAreaSep st.secret) st.metaAreas ∗
      sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
      ptsToU8 (ptr - 4#64) .full 0#8 ∗
      ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx remSlack) ∗
      ptsTo (ptr - 2#64) .full (leBytes16 (BitVec.ofNat 16 offset16)) ∗
      activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
      groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
      sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
      sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos) ∗
      physMem (physAvail + physExtra) ∗ vaSlotsAt vg (slotsAvail + slotsExtra)
    refine Entails.trans (show _ ⊢ ((ghostNatMapAuth γ st.allocTable ∗
        ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info)) ∗
        activeSlotSuffixSep pEndOld slotEnd remSlack) ∗ Frame by dsimp only [Frame]; sep_frame) ?_
    refine Entails.trans (Entails.trans (sepConj_mono_left Frame hboth) (bupd_frame_r _ Frame)) (bupd_mono ?_)
    have hreord :
        (((ghostNatMapAuth γ st'.allocTable ∗ ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo newInfo)) ∗
          ptsToUninit pEndOld remSlack) ∗ Frame) ⊢
        ((ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
          ptsToUninit pEndOld remSlack) ∗
         (ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx remSlack) ∗
          ptsTo ptr .full bs ∗
          ghostNatMapAuth γ st'.allocTable ∗
          ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo newInfo) ∗
          sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
          mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
          ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
          ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
          brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
          protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
          sepList (metaAreaSep st.secret) st.metaAreas ∗
          sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
          ptsToU8 (ptr - 4#64) .full 0#8 ∗
          ptsTo (ptr - 2#64) .full (leBytes16 (BitVec.ofNat 16 offset16)) ∗
          activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
          groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
          sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
          sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos) ∗
          physMem (physAvail + physExtra) ∗ vaSlotsAt vg (slotsAvail + slotsExtra))) := by
      dsimp only [Frame]; sep_frame
    refine Entails.trans hreord ?_
    rw [huninit_resplit]; dsimp only [RestInv]; sep_frame
  -- Shared postcondition reassembly once `[ptr - 3]` and `activeSlotSuffixSep` are updated
  have hpost_reasm :
      (ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx newRemSlack) ∗
        activeSlotSuffixSep pEndNew slotEnd newRemSlack ∗ RestInv) ⊢
      |==> (allocaRes libc_realloc_l2.allocas ab ∗
        reallocGrowV4Post (MallocngHeapPAt vg P γ pl) γ bs oldReq newReq physAvail slotsAvail
          [.int .w64 ptr]) := by
    let g' : Pure.GroupDesc := { g with slots := g.slots.set idx (.userAlloc allocId newReq off) }
    have hst'_eq : st' = { st with groups := st.groups.set gPos g' } := by
      simp [st', Pure.inPlaceResizeState, hgPos, g, g']
    have hptr_ga : ptr = g.slotAddr idx + BitVec.ofNat 64 (16 * off) := hptr
    have hpEnd_eq : g.slotAddr idx + BitVec.ofNat 64 (16 * off + newReq) = pEndNew := by
      dsimp only [pEndNew]; rw [hptr_ga, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hslot'_eq :
        (ptsToU8 (ptr - 4#64) .full 0#8 ∗
          ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx newRemSlack) ∗
          ptsTo (ptr - 2#64) .full (leBytes16 (BitVec.ofNat 16 offset16)) ∗
          activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
          activeSlotSuffixSep pEndNew slotEnd newRemSlack) =
        slotSep g (.userAlloc allocId newReq off, idx) := by
      have hib := ibHeaderBytes_split_b3 ptr idx newRemSlack offset16
      have hexp := activeSlotPrefixSep_expose_ibHdr (g.slotAddr idx) idx newRemSlack (idx * (g.stride / 16)) off
      dsimp only at hexp; rw [← hptr_ga] at hexp
      unfold slotSep; dsimp only [offset16, slotEnd] at hib ⊢
      rw [hpEnd_eq, ← hnewRem_eq, hexp, hib]; exact Entails.antisymm (by sep_frame) (by sep_frame)
    have hgroups_eq :
        (slotSep g (.userAlloc allocId newReq off, idx) ∗ groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
          sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
          sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos)) =
        sepList (groupSepAt vg) st'.groups := by
      rw [hst'_eq]; dsimp only
      have hrep := groupSepAt_replace_slot (vg := vg) g idx hidx (.userAlloc allocId newReq off)
      change _ = sepList (groupSepAt vg) (st.groups.set gPos g')
      rw [← sepList_set (groupSepAt vg) st.groups gPos hgPos g']; unfold Pure.eraseAt at hrep ⊢
      rw [← hrep]; exact Entails.antisymm (by sep_frame) (by sep_frame)
    have hctx_eq : mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st =
        mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st' := by
      rw [hst'_eq]; exact (mallocCtxSep_set_group _ st gPos hgPos g' rfl rfl).symm
    have hblk_intro : ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo newInfo) ⊢
        MallocngBlock γ ptr newReq := by
      unfold MallocngBlock
      refine Entails.trans ?_ (sepExists_intro _ allocId)
      refine Entails.trans ?_ (sepExists_intro _ newInfo)
      exact pure_sepConj_intro_left ⟨hptr_nz, hptr_al, hptr_64, hptr_ga.symm, rfl⟩ Entails.rfl
    have ⟨hb_phys, hb_slots⟩ := Pure.realloc_inplace_budget_le (slotsAvail := slotsAvail) hle_grow hphys_avail
    have hheap_intro :
        (ghostNatMapAuth γ st'.allocTable ∗
          sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
          mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st' ∗
          ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
          ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
          brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
          protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
          sepList (metaAreaSep st.secret) st.metaAreas ∗
          sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
          sepList (groupSepAt vg) st'.groups ∗
          physMem (physAvail + physExtra) ∗ vaSlotsAt vg (slotsAvail + slotsExtra)) ⊢
        MallocngHeapPAt vg P γ pl
          (physAvail - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq)
          (slotsAvail - Pure.reallocSlotsCost newReq) := by
      let pa' := physAvail - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq
      let pe' := physAvail - pa' + physExtra
      let sa' := slotsAvail - Pure.reallocSlotsCost newReq
      let se' := slotsAvail - sa' + slotsExtra
      have hpa_eq : physAvail + physExtra = pa' + pe' := by dsimp only [pe']; omega
      have hsa_eq : slotsAvail + slotsExtra = sa' + se' := by dsimp only [se']; omega
      unfold MallocngHeapPAt
      refine Entails.trans ?_ (sepExists_intro _ st')
      refine Entails.trans ?_ (sepExists_intro _ pe')
      refine Entails.trans ?_ (sepExists_intro _ se')
      refine Entails.trans ?_ (sepExists_intro _ retiredIds)
      have hcap' : 4096 * st'.metaAreas.length + (st'.groups.map Pure.GroupDesc.physBytes).sum +
          pa' + pe' ≤ maxHeapPhysInit vg := by
        rw [hma_len', hphys_sum']; omega
      refine pure_sepConj_intro_left ⟨hinv', hcap', hP_next⟩ ?_
      rw [hst'_eq, hpa_eq, hsa_eq]; dsimp only; exact Entails.rfl
    dsimp only [RestInv]; rw [hctx_eq]
    have hreord1 :
        (ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx newRemSlack) ∗
          activeSlotSuffixSep pEndNew slotEnd newRemSlack ∗
          ptsTo ptr .full bs ∗
          ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
          ghostNatMapAuth γ st'.allocTable ∗
          ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo newInfo) ∗
          sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
          mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st' ∗
          ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
          ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
          brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
          protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
          sepList (metaAreaSep st.secret) st.metaAreas ∗
          sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
          ptsToU8 (ptr - 4#64) .full 0#8 ∗
          ptsTo (ptr - 2#64) .full (leBytes16 (BitVec.ofNat 16 offset16)) ∗
          activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
          groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
          sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
          sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos) ∗
          physMem (physAvail + physExtra) ∗ vaSlotsAt vg (slotsAvail + slotsExtra)) ⊢
        (ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo newInfo) ∗
          ((ptsToU8 (ptr - 4#64) .full 0#8 ∗
            ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx newRemSlack) ∗
            ptsTo (ptr - 2#64) .full (leBytes16 (BitVec.ofNat 16 offset16)) ∗
            activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
            activeSlotSuffixSep pEndNew slotEnd newRemSlack) ∗
           groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
           sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
           sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos)) ∗
          (ptsTo ptr .full bs ∗
            ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
            ghostNatMapAuth γ st'.allocTable ∗
            sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
            mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st' ∗
            ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
            ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
            brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
            protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
            sepList (metaAreaSep st.secret) st.metaAreas ∗
            sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
            physMem (physAvail + physExtra) ∗ vaSlotsAt vg (slotsAvail + slotsExtra))) := by sep_frame
    refine Entails.trans hreord1 ?_
    rw [hslot'_eq, hgroups_eq]
    refine Entails.trans (sepConj_mono_left _ hblk_intro) ?_
    refine Entails.trans (show _ ⊢
        (ghostNatMapAuth γ st'.allocTable ∗
          sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
          mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st' ∗
          ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
          ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
          brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
          protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
          sepList (metaAreaSep st.secret) st.metaAreas ∗
          sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
          sepList (groupSepAt vg) st'.groups ∗
          physMem (physAvail + physExtra) ∗ vaSlotsAt vg (slotsAvail + slotsExtra)) ∗
        (ptsTo ptr .full bs ∗
          ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
          MallocngBlock γ ptr newReq) by sep_frame) ?_
    refine Entails.trans (sepConj_mono_left _ hheap_intro) ?_
    refine Entails.trans ?_ (bupd_intro _)
    have halloc : allocaRes libc_realloc_l2.allocas ab = emp := rfl
    rw [halloc, emp_sepConj]
    unfold reallocGrowV4Post
    refine Entails.trans ?_ (sepExists_intro _ ptr)
    refine pure_sepConj_intro_left ⟨rfl, hptr_nz, hptr_al, hptr_va, hptr_64⟩ (by sep_frame)
  -- Now step `blk 40`: `newRemSlack = maxReq - newReq`
  have hsub_nr : BitVec.zeroExtend W.w64.bits
      (BitVec.truncate W.w32.bits (BitVec.ofNat 64 maxReq) -
       BitVec.truncate W.w32.bits (BitVec.ofNat 64 newReq)) =
      BitVec.ofNat 64 newRemSlack := by
    rw [trunc32_ofNat64 maxReq, trunc32_ofNat64 newReq]
    have hsub32 : BitVec.ofNat 32 maxReq - BitVec.ofNat 32 newReq = BitVec.ofNat 32 newRemSlack := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
        simp [Nat.mod_eq_of_lt (by omega : newReq < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : maxReq < 2 ^ 32)]; omega))]
      simp [newRemSlack, Nat.mod_eq_of_lt (by omega : maxReq < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : newReq < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : maxReq - newReq < 2 ^ 32)]
    rw [hsub32]; exact zext32_ofNat64 (by omega)
  wp_erased_enter_l2
  v4_pures; apply ErasedSteps.wpOps_nil_erased
  by_cases hnr0 : newRemSlack = 0
  · -- `newRemSlack = 0`: `blk 40 -> blk 43 -> blk 36`
    have hmax_eq_new : maxReq = newReq := by dsimp only [newRemSlack] at hnr0; omega
    refine realloc_wpTerm_condBr_true
      (by v4_cond; rw [hmax_eq_new, beq_self_eq_true])
      (by v4_args) ?_
    wp_erased_enter_l2
    v4_pures
    have hBupd0 :
        (ptsTo ptr .full bs ∗
          ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
          ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info) ∗
          ghostNatMapAuth γ st.allocTable ∗
          sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
          mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
          ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
          ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
          brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
          protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
          sepList (metaAreaSep st.secret) st.metaAreas ∗
          sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
          ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
          activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
          activeSlotSuffixSep pEndOld slotEnd remSlack ∗
          groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
          sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
          sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos) ∗
          physMem (physAvail + physExtra) ∗ vaSlotsAt vg (slotsAvail + slotsExtra)) ⊢
        |==> (ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx remSlack) ∗
          (activeSlotSuffixSep pEndNew slotEnd newRemSlack ∗ RestInv)) := by
      refine Entails.trans hBupd_prep (bupd_mono ?_)
      have hsuf0 : ptsToUninit pEndNew newRemSlack = activeSlotSuffixSep pEndNew slotEnd newRemSlack := by
        rw [hnr0]; unfold activeSlotSuffixSep; simp
      rw [hsuf0]; sep_frame
    refine wpOps_store_w8_bupd (addr := ptr - 3#64)
      (oldV := Pure.ibHdrByte idx remSlack) (newV := Pure.ibHdrByte idx newRemSlack)
      (by rw [envGet_succ_v4, envGet_zero_v4, val_as64_int64]; exact add_neg3_64 ptr)
      (by rw [envGet_zero_v4, hnr0]; exact congrArg (Val.int .w8) (ibHdrByte_zero_tr8 hidx_lt32))
      hBupd0 ?_
    v4_pures; apply ErasedSteps.wpOps_nil_erased
    refine realloc_wpTerm_br_eq (by v4_args_norm; rw [BitVec.zero_or]) ?_
    exact wp_realloc_epilogue_36_gen hpost_reasm
  · -- `1 ≤ newRemSlack`: `blk 40 -> blk 41 -> (blk 44 | blk 42) -> blk 43 -> blk 36`
    have hnr_pos : 1 ≤ newRemSlack := by omega
    have hneq_f : (BitVec.truncate W.w32.bits (BitVec.ofNat 64 maxReq) ==
        BitVec.truncate W.w32.bits (BitVec.ofNat 64 newReq)) = false := by
      rw [trunc32_ofNat64 maxReq, trunc32_ofNat64 newReq, beq_eq_false_iff_ne]
      intro h; have htn := congrArg BitVec.toNat h
      simp [Nat.mod_eq_of_lt (by omega : maxReq < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : newReq < 2 ^ 32)] at htn; omega
    refine realloc_wpTerm_condBr_false (by v4_cond; exact hneq_f)
      (by v4_args_norm; rw [hsub_nr]) ?_
    exact step_blk41_slack hidx_lt32 hnr_pos hnewRem_lt hpEndNew_eq_sub hBupd_prep hpost_reasm

/-! ## 4. Composed `blk 21` Dispatcher (`slack -> size_to_class -> in-place / fallback / blk 45`) -/

/-- Composes `wp_realloc_slack_21_to_28_at`, `wp_realloc_sizeToClass_29_to_33`,
    `wp_realloc_inplace_40_p_at`, and `wp_realloc_fallback_34_pqr_at` starting at `blk 21`,
    leaving only `blk 45` (`maxReq < newReq ∨ 131051 < newReq`) as `hcont45`. -/
public theorem wp_realloc_21_pqr_at {vg : VaGranularity}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {tailPost : List Val → SepProp}
    {P Q R : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    {st : Pure.MallocngState} {physAvail slotsAvail physExtra slotsExtra : Nat}
    {retiredIds : List Nat} {gPos idx allocId oldReq newReq off : Nat}
    {ptr : BitVec 64} {bs : List (BitVec 8)} {info : Pure.BlockInfo}
    (hSymSc : envCtx.symAddr symSizeClasses = pl.atomAddr malloc_size_classesAtom.id)
    (hSymDeb : envCtx.symAddr symDebruijn5048 = pl.atomAddr debruijn32_5048Atom.id)
    (hR_mono : R.ShiftMono)
    (hCallMalloc : envCtx.calls symMallocImpl ccMallocImpl
      (v4SpecOfAbiSpec1 ccMallocImpl cc1_1
        (mallocReqStepSpec (MallocngHeapPAt vg P γ pl) (MallocngHeapPAt vg Q γ pl)
          (MallocngBlock γ) newReq physAvail slotsAvail 4880)))
    (hCallMemcpy : envCtx.calls symMemcpy ccMemcpy
      (v4SpecOfAbiSpec1 ccMemcpy cc3_1 (memcpyVecPrefixSpec bs oldReq)))
    (hCallFree : envCtx.calls symLibcFree ccLibcFree
      (v4SpecOfAbiSpec0 ccLibcFree cc1_0
        (freeBlockVecPrefixSpec (MallocngHeapPAt vg Q γ pl) (MallocngHeapPAt vg R γ pl)
          (MallocngBlock γ) ptr bs oldReq
          (physAvail - Pure.mallocPhysCost newReq) (slotsAvail - Pure.mallocSlotsCost newReq) 1680)))
    (hinv : Pure.MallocngStateInv st)
    (hcap : 4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
      physAvail + physExtra ≤ maxHeapPhysInit vg)
    (hP : P st physAvail physExtra slotsAvail slotsExtra)
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId oldReq off)
    (hptr : ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off))
    (hptr_nz : ptr ≠ 0#64) (hptr_al : ptr.toNat % 16 = 0) (hptr_64 : ptr.toNat + oldReq ≤ 2 ^ 64)
    (hinfo_ptr : info.ptr = ptr) (hinfo_req : info.reqSize = oldReq)
    (hnew_lo : 1 ≤ newReq) (hnew_hi : newReq ≤ Pure.MAX_MALLOC_REQ)
    (hlen_bs : bs.length ≤ oldReq) (hle_grow : oldReq ≤ newReq)
    (hphys_avail : Pure.reallocPhysCost newReq ≤ physAvail)
    (hslots_avail : Pure.reallocSlotsCost newReq ≤ slotsAvail)
    (hPR_inplace :
      let g := st.groups[gPos]'hgPos
      g.sc < 48 → newReq ≤ (g.stride - 4) - 16 * off → newReq ≤ 131051 →
      R (Pure.inPlaceResizeState st gPos idx allocId newReq off)
        (physAvail - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq)
        (physAvail - (physAvail - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq) + physExtra)
        (slotsAvail - Pure.reallocSlotsCost newReq)
        (slotsAvail - (slotsAvail - Pure.reallocSlotsCost newReq) + slotsExtra))
    (hcont45 :
      let g := st.groups[gPos]'hgPos
      let remSlack := (g.stride - 4) - (16 * off + oldReq)
      let maxReq := (g.stride - 4) - 16 * off
      let offset16 := idx * (g.stride / 16) + off
      let flags := Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages
      (maxReq < newReq ∨ 131051 < newReq) →
      (ptsTo ptr .full bs ∗
        ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
        ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info) ∗
        ghostNatMapAuth γ st.allocTable ∗
        sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
        mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
        ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
        ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
        brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
        protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
        sepList (metaAreaSep st.secret) st.metaAreas ∗
        sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
        ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
        activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
        activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) (g.slotEndAddr idx) remSlack ∗
        groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
        sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
        sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos) ∗
        physMem (physAvail + physExtra) ∗ vaSlotsAt vg (slotsAvail + slotsExtra)) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg libc_realloc_l2 ab
        (fun rets => |==> (allocaRes libc_realloc_l2.allocas ab ∗
          reallocGrowV4Post (MallocngHeapPAt vg R γ pl) γ bs oldReq newReq physAvail slotsAvail rets))
        tailPost onExit 45
        [.int .w64 g.groupAddr,
         .int .w64 flags,
         .int .w64 (BitVec.ofNat 64 newReq),
         .int .w64 ptr,
         .int .w64 (g.slotAddr idx),
         .int .w64 131051#64,
         .int .w64 g.metaAddr,
         .int .w64 (BitVec.ofNat 64 g.sc),
         .int .w64 ((flags.extractLsb' 0 16).zeroExtend 64),
         .int .w64 (ptr + BitVec.ofNat 64 oldReq),
         .int .w64 0#64]) :
    let g := st.groups[gPos]'hgPos
    let remSlack := (g.stride - 4) - (16 * off + oldReq)
    let offset16 := idx * (g.stride / 16) + off
    let flags := Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages
    (RODataAtomLoaded malloc_size_classesAtom pl ∗
      RODataAtomLoaded debruijn32_5048Atom pl ∗
      ptsTo ptr .full bs ∗
      ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
      ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info) ∗
      ghostNatMapAuth γ st.allocTable ∗
      sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
      mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
      ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
      ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
      brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
      protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
      sepList (metaAreaSep st.secret) st.metaAreas ∗
      sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
      ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
      activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
      activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) (g.slotEndAddr idx) remSlack ∗
      groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
      sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
      sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos) ∗
      physMem (physAvail + physExtra) ∗ vaSlotsAt vg (slotsAvail + slotsExtra)) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg libc_realloc_l2 ab
      (fun rets => |==> (allocaRes libc_realloc_l2.allocas ab ∗
        reallocGrowV4Post (MallocngHeapPAt vg R γ pl) γ bs oldReq newReq physAvail slotsAvail rets))
      tailPost onExit 21
      [.int .w64 g.groupAddr,
       .int .w64 flags,
       .int .w64 (BitVec.ofNat 64 newReq),
       .int .w64 ptr,
       .int .w64 ((Pure.ibHdrByte idx remSlack).zeroExtend 64),
       .int .w64 (BitVec.ofNat 64 g.stride),
       .int .w64 (BitVec.ofNat 64 idx),
       .int .w64 g.metaAddr,
       .int .w64 (BitVec.ofNat 64 g.sc),
       .int .w64 ((flags.extractLsb' 0 16).zeroExtend 64)] := by
  intro g remSlack offset16 flags
  have hgw := inv_groups_wf hinv g (List.getElem_mem hgPos)
  have hsf := Pure.reallocSlotFacts_of_userAlloc hgw hidx hsl
  let Rest21 : SepProp :=
    RODataAtomLoaded malloc_size_classesAtom pl ∗
    RODataAtomLoaded debruijn32_5048Atom pl ∗
    ptsTo ptr .full bs ∗
    ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
    ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info) ∗
    ghostNatMapAuth γ st.allocTable ∗
    sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
    mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
    ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
    ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
    brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
    protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
    sepList (metaAreaSep st.secret) st.metaAreas ∗
    sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
    ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
    activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
    groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
    physMem (physAvail + physExtra) ∗ vaSlotsAt vg (slotsAvail + slotsExtra)
  refine Entails.trans (by dsimp only [Rest21]; sep_frame)
    (wp_realloc_slack_21_to_28_at (vg := vg) (F := Rest21) hinv hgPos hidx hsl hptr hnew_hi
      (fun hfit_max hnew_thr => ?_)
      (fun hor => Entails.trans (by dsimp only [Rest21]; sep_frame) (hcont45 hor)))
  let Rest29 : SepProp :=
    ptsTo ptr .full bs ∗
    ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
    ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info) ∗
    ghostNatMapAuth γ st.allocTable ∗
    sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
    mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
    ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
    ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
    brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
    protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
    sepList (metaAreaSep st.secret) st.metaAreas ∗
    sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
    ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
    activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
    activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) (g.slotEndAddr idx) remSlack ∗
    groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
    sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
    sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos) ∗
    physMem (physAvail + physExtra) ∗ vaSlotsAt vg (slotsAvail + slotsExtra)
  refine Entails.trans (by dsimp only [Rest21, Rest29]; sep_frame)
    (wp_realloc_sizeToClass_29_to_33 (F := Rest29) hSymSc hSymDeb hnew_thr hsf.sc_cases
      (fun hsc48 => ?_) ?_)
  · -- In-place `blk 40`
    exact Entails.trans (by dsimp only [Rest29]; sep_frame)
      (wp_realloc_inplace_40_p_at (vg := vg) (P := R) (γ := γ) (pl := pl)
        (retiredIds := retiredIds) (info := info)
        hinv hcap (hPR_inplace hsc48 hfit_max hnew_thr) hgPos hidx hsl hsc48
        hptr hptr_nz hptr_al hlen_bs hle_grow hfit_max hnew_thr hphys_avail)
  · -- Fallback `blk 34`
    have hfb := wp_realloc_fallback_34_pqr_at (vg := vg) (P := P) (Q := Q) (R := R)
      (γ := γ) (pl := pl) (retiredIds := retiredIds) (info := info)
      (envCtx := envCtx) (cfg := cfg) (ab := ab) (onExit := onExit) (tailPost := tailPost)
      hR_mono hCallMalloc hCallMemcpy hCallFree hinv hcap hP hgPos hidx hsl
      hptr hptr_nz hptr_al hptr_64 hinfo_ptr hinfo_req hnew_lo hnew_hi hlen_bs hle_grow
      hphys_avail hslots_avail
    exact Entails.trans (by dsimp only [Rest29]; sep_frame) hfb

end VerifiedLibraries.Mallocng
