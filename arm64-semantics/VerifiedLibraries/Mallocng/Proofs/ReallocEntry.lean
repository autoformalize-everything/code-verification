/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.ReallocBase
import VerifiedLibraries.Mallocng.Proofs.NontrivialFreeSlotSep
import VerifiedLibraries.Mallocng.Proofs.ShallowHelpers
import ProofLib.Core.V4.Tactics
import ProofLib.Arm64.V4.Arm64ErasedSteps

/-!
# `__libc_realloc` V4 Non-Null Entry, IB Header, Meta Validation, & `get_stride` (`blk 0 .. blk 21`)

Verifies `libc_realloc_l2` from `blk 0` to `blk 21` (`+0x00 .. +0x158`) in ProofLib V4:
- Unpacks `MallocngBlock` + `MallocngHeapPAt vg`, resolves the live `.userAlloc` slot via
  `ghostNatMap_lookup` + `Pure.lookupUserAlloc`.
- Steps `blk 0 -> blk 1 -> blk 2 -> blk 3 -> blk 8 -> blk 10 -> blk 11 -> blk 12 -> blk 13 -> blk 14`
  (null check, `MAX_MALLOC_REQ` check, 16-byte alignment, IB header loads, `groupAddr`/`metaAddr`
  verification, `idx ≤ lastIdx`, `availMask`/`freedMask`, `meta_area` secret).
- Steps `blk 15 -> blk 16` (`sc < 48` stride-unit window) or `blk 37 -> blk 38` (`sc = 63` `MMAP_SC`).
- Steps `blk 17 -> (blk 20 | blk 18 -> blk 19 -> (blk 21 | blk 20)) -> blk 21` (`get_stride(g)`).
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

private theorem and_0xf_zero_of_mod16 {v : BitVec 64} (h : v.toNat % 16 = 0) :
    v &&& 0xf#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  change (v.toNat &&& (2 ^ 4 - 1)) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod, h]

private theorem adrp_add_cancel64 (a : BitVec 64) :
    (a &&& 0xfffffffffffff000#64) + (a &&& 0xfff#64) = a := by
  have hlo : (a &&& 0xfff#64).toNat = a.toNat % 4096 := by
    change (a.toNat &&& (2 ^ 12 - 1)) = a.toNat % 4096
    rw [Nat.and_two_pow_sub_one_eq_mod]
  rw [realloc_and_page_mask a]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, hlo,
    Nat.mod_eq_of_lt (by have := a.isLt; omega : a.toNat / 4096 * 4096 < 2 ^ 64)]
  have hdiv : a.toNat / 4096 * 4096 + a.toNat % 4096 = a.toNat := by omega
  rw [hdiv, Nat.mod_eq_of_lt a.isLt]

private theorem zext16_ofNat64 {n : Nat} (hn : n < 65536) :
    BitVec.zeroExtend W.w64.bits (BitVec.ofNat 16 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.zeroExtend, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt (Nat.lt_trans hn (by decide : 65536 < 2 ^ 64))]

private theorem zext32_ofNat64 {n : Nat} (hn : n < 2 ^ 32) :
    BitVec.zeroExtend W.w64.bits (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.zeroExtend, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt (Nat.lt_trans hn (by decide : 2 ^ 32 < 2 ^ 64))]

private theorem sext32_shl4_off16 {offset16 : Nat} (hoff : offset16 ≤ 65535) :
    BitVec.signExtend W.w64.bits
      (BitVec.truncate W.w32.bits (BitVec.ofNat 64 offset16) <<< ((4#32 : BitVec 32).toNat % W.w32.bits)) =
      BitVec.ofNat 64 (16 * offset16) := by
  have hsh : BitVec.truncate 32 (BitVec.ofNat 64 offset16) <<< 4 =
      BitVec.ofNat 32 (16 * offset16) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.truncate, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm _ 16,
      Nat.mod_eq_of_lt (by omega : offset16 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : 16 * offset16 < 2 ^ 32)]
  change BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 offset16) <<< 4) = _
  rw [hsh]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_signExtend]
  have hmsb : (BitVec.ofNat 32 (16 * offset16)).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt]
    simp [Nat.mod_eq_of_lt (by omega : 16 * offset16 < 2 ^ 32)]; omega
  simp [hmsb, Nat.mod_eq_of_lt (by omega : 16 * offset16 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : 16 * offset16 < 2 ^ 64)]

private theorem lshr_mask_bit0_zero {mask : BitVec 32} {idx : Nat}
    (hidx : idx < 32) (hfalse : mask.getLsbD idx = false) :
    BitVec.zeroExtend W.w64.bits
      (mask >>> ((BitVec.truncate W.w32.bits (BitVec.ofNat 64 idx)).toNat % W.w32.bits)) &&& 1#64 = 0#64 := by
  have htr : (BitVec.truncate W.w32.bits (BitVec.ofNat 64 idx)).toNat % W.w32.bits = idx := by
    change (BitVec.truncate 32 (BitVec.ofNat 64 idx)).toNat % 32 = idx
    simp [BitVec.truncate, Nat.mod_eq_of_lt (by omega : idx < 2 ^ 32), Nat.mod_eq_of_lt hidx]
  rw [htr]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases hi0 : i = 0
  · subst hi0; simp [BitVec.zeroExtend, hfalse]
  · have h1 : (1#64 : BitVec 64).getLsbD i = false := by
      rw [BitVec.getLsbD_ofNat]; simp [Nat.testBit_eq_decide_div_mod_eq]
      have : 1 / 2 ^ i = 0 := Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))
      simp [this]
    simp [BitVec.getLsbD_and, h1]

public section

theorem wpOps_pure_eval {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {op : CorePureOp} {argVars : List VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P : SepProp} {v : Val}
    (hv : evalCorePureOp envCtx.symAddr ab cfg.tlsBase op (envGetList env argVars) = v)
    (h : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (v :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.pure op argVars :: rest) env k := by
  rw [← hv] at h; exact wpOps_cons_pure_erased _ _ _ _ _ _ _ _ _ _ h

theorem realloc_wpTerm_condBr_true {envCtx : Arm64EnvCtx} {bid : BlockId}
    {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp}
    {cVar : VarId} {tId fId : BlockId} {tArgs fArgs : List VarId}
    {env args : List Val} {P : SepProp}
    (hc : (envGet env cVar).asBool = true)
    (hArgs : envGetList env tArgs = args)
    (h : P ⊢ jump tId args) :
    P ⊢ wpTerm arm64V4Arch .erased envCtx bid jump post tailPost (.condBr cVar tId tArgs fId fArgs) env := by
  apply ErasedSteps.wpTerm_condBr_erased; rw [hc, hArgs]; exact h

theorem realloc_wpTerm_condBr_false {envCtx : Arm64EnvCtx} {bid : BlockId}
    {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp}
    {cVar : VarId} {tId fId : BlockId} {tArgs fArgs : List VarId}
    {env args : List Val} {P : SepProp}
    (hc : (envGet env cVar).asBool = false)
    (hArgs : envGetList env fArgs = args)
    (h : P ⊢ jump fId args) :
    P ⊢ wpTerm arm64V4Arch .erased envCtx bid jump post tailPost (.condBr cVar tId tArgs fId fArgs) env := by
  apply ErasedSteps.wpTerm_condBr_erased; rw [hc, hArgs]; exact h

theorem realloc_wpTerm_br_eq {envCtx : Arm64EnvCtx} {bid : BlockId}
    {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp}
    {tgt : BlockId} {argVars : List VarId} {env args : List Val} {P : SepProp}
    (hArgs : envGetList env argVars = args)
    (h : P ⊢ jump tgt args) :
    P ⊢ wpTerm arm64V4Arch .erased envCtx bid jump post tailPost (.br tgt argVars) env := by
  apply ErasedSteps.wpTerm_br_erased; rw [hArgs]; exact h

theorem wpBlockTerm_step_erased_env {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {fn : V4Fn} {post tailPost : List Val → SepProp} {blkId : BlockId} {blk : V4Block}
    {args env0 : List Val} {P : SepProp}
    (hBlk : fn.blocks[blkId]? = some blk)
    (hRev : args.reverse = env0)
    (hBody : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit blk.ops env0
      (fun env' => wpTerm arm64V4Arch .erased envCtx blkId
        (wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit)
        post tailPost blk.term env')) :
    P ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit blkId args := by
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) hBlk ?_; rw [hRev]; exact hBody

theorem wpOps_load_w8_keep {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {addr : BitVec 64} {dq : Dfrac} {v : BitVec 8} {P : SepProp}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hHas : P ⊢ ptsToU8 addr dq v ∗ (ptsToU8 addr dq v -∗ P))
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w8 v :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load .w8 addrVar :: rest) env k :=
  Entails.trans hHas (wpOps_load_u8_erased hAddr
    (Entails.trans (Entails.of_eq (sepConj_comm _ _)) (Entails.trans (sepImp_elim Entails.rfl) hCont)))

theorem wpOps_load_w16_keep {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {addr : BitVec 64} {dq : Dfrac} {v : BitVec 16} {P : SepProp}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hHas : P ⊢ ptsToU16 addr dq v ∗ (ptsToU16 addr dq v -∗ P))
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w16 v :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load .w16 addrVar :: rest) env k :=
  Entails.trans hHas (wpOps_load_u16_erased hAddr
    (Entails.trans (Entails.of_eq (sepConj_comm _ _)) (Entails.trans (sepImp_elim Entails.rfl) hCont)))

theorem wpOps_load_w32_keep {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {addr : BitVec 64} {dq : Dfrac} {v : BitVec 32} {P : SepProp}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hHas : P ⊢ ptsToU32 addr dq v ∗ (ptsToU32 addr dq v -∗ P))
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w32 v :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load .w32 addrVar :: rest) env k :=
  Entails.trans hHas (wpOps_load_u32_erased hAddr
    (Entails.trans (Entails.of_eq (sepConj_comm _ _)) (Entails.trans (sepImp_elim Entails.rfl) hCont)))

theorem wpOps_load_w64_keep {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {addr : BitVec 64} {dq : Dfrac} {v : BitVec 64} {P : SepProp}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hHas : P ⊢ ptsToU64 addr dq v ∗ (ptsToU64 addr dq v -∗ P))
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w64 v :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load .w64 addrVar :: rest) env k :=
  Entails.trans hHas (wpOps_load_u64_erased hAddr
    (Entails.trans (Entails.of_eq (sepConj_comm _ _)) (Entails.trans (sepImp_elim Entails.rfl) hCont)))

theorem realloc_val_asBool_bool (b : Bool) : (Val.bool b).asBool = b := rfl
theorem val_as64_int64 (v : BitVec 64) : (Val.int .w64 v).as64 = v := rfl

end

local macro "v4_pure1" : tactic =>
  `(tactic| (
    apply wpOps_pure_eval
    focus (
      simp (config := { failIfUnchanged := false }) only
        [evalCorePureOp, evalBinOp, evalCmpPred, evalOvfPred,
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

private theorem hins_max_req :
    bvInsertBits 48 16 0xffffffffffffeffe#64 0x7fff#64 = 0x7fffffffffffeffe#64 := by
  unfold bvInsertBits
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
  revert hi; decide +revert

private theorem step_entry_0_to_3 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {post tailPost : List Val → SepProp}
    {newReq : Nat} {ptr : BitVec 64} {P : SepProp}
    (hptr_nz : ptr ≠ 0#64) (hptr_al : ptr.toNat % 16 = 0)
    (hnew_hi : newReq ≤ Pure.MAX_MALLOC_REQ)
    (hcont3 : P ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg libc_realloc_l2 ab post tailPost onExit 3
      [.int .w64 (BitVec.ofNat 64 newReq), .int .w64 ptr]) :
    P ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg libc_realloc_l2 ab post tailPost onExit 0
      [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 newReq)] := by
  -- `blk 0 -> blk 1` (`ptr ≠ 0`)
  wp_erased_enter_l2
  v4_pures; apply ErasedSteps.wpOps_nil_erased
  refine realloc_wpTerm_condBr_false (by v4_cond; exact beq_false_of_ne hptr_nz)
    (by v4_args_norm; rw [BitVec.zero_or]) ?_
  -- `blk 1 -> blk 2` (`newReq ≤ MAX_MALLOC_REQ`)
  have hmax_le : Pure.MAX_MALLOC_REQ ≤ 0x7fffffffffffeffe := by decide
  have hugt_false : (0x7fffffffffffeffe#64 : BitVec 64).ult (BitVec.ofNat 64 newReq) = false := by
    rw [BitVec.ult, decide_eq_false_iff_not]
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : newReq < 2 ^ 64)]; omega
  wp_erased_enter_l2
  v4_pures; apply ErasedSteps.wpOps_nil_erased
  refine realloc_wpTerm_condBr_false
    (by v4_cond; rw [hins_max_req]; exact hugt_false)
    (by v4_args_norm; rw [BitVec.zero_or]) ?_
  -- `blk 2 -> blk 3` (`ptr % 16 == 0`)
  wp_erased_enter_l2
  v4_pures; apply ErasedSteps.wpOps_nil_erased
  refine realloc_wpTerm_condBr_false
    (by v4_cond; rw [and_0xf_zero_of_mod16 hptr_al]; rfl)
    (by v4_args) hcont3

private theorem zext32_zero8_beq : (BitVec.zeroExtend W.w32.bits 0#8 == 0#32) = true := by
  have h : BitVec.zeroExtend W.w32.bits 0#8 = 0#32 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.zeroExtend]
  rw [h, beq_self_eq_true]

private theorem add_neg4_64 (p : BitVec 64) : p + 0xfffffffffffffffc#64 = p - 4#64 := by bv_omega
private theorem add_neg3_64 (p : BitVec 64) : p + 0xfffffffffffffffd#64 = p - 3#64 := by bv_omega
private theorem add_neg2_64 (p : BitVec 64) : p + 0xfffffffffffffffe#64 = p - 2#64 := by bv_omega

private theorem group_add16_sub_off16 (gAddr : BitVec 64) (off16 : Nat) :
    (gAddr + BitVec.ofNat 64 (16 + 16 * off16)) +
      (0xfffffffffffffff0#64 - BitVec.ofNat 64 (16 * off16)) = gAddr := by
  rw [BitVec.ofNat_add]; bv_omega

private theorem step_entry_3_to_8 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {post tailPost : List Val → SepProp}
    {idx remSlack offset16 newReq : Nat} {ptr : BitVec 64} {F : SepProp}
    (hidx_lt32 : idx < 32) (hoff16_le : offset16 ≤ 65535)
    (hcont8 :
      (ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg libc_realloc_l2 ab post tailPost onExit 8
        [.int .w64 (BitVec.ofNat 64 newReq),
         .int .w64 ptr,
         .int .w64 ((Pure.ibHdrByte idx remSlack).zeroExtend 64),
         .int .w64 (BitVec.ofNat 64 offset16),
         .int .w64 (BitVec.ofNat 64 idx)]) :
    (ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗ F) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg libc_realloc_l2 ab post tailPost onExit 3
      [.int .w64 (BitVec.ofNat 64 newReq), .int .w64 ptr] := by
  have hsplit_ib := ibHeaderBytes_split_b3 ptr idx remSlack offset16
  rw [hsplit_ib]
  wp_erased_enter_l2
  v4_pures
  refine wpOps_load_w8_keep (addr := ptr - 4#64) (dq := .full) (v := 0#8)
    (by rw [envGet_zero_v4]; exact add_neg4_64 ptr)
    (by sep_frame; exact sepImp_intro (by sep_frame)) ?_
  v4_pures
  refine wpOps_load_w8_keep (addr := ptr - 3#64) (dq := .full) (v := Pure.ibHdrByte idx remSlack)
    (by rw [envGet_zero_v4]; exact add_neg3_64 ptr)
    (by sep_frame; exact sepImp_intro (by sep_frame)) ?_
  v4_pures
  refine wpOps_load_w16_keep (addr := ptr - 2#64) (dq := .full) (v := BitVec.ofNat 16 offset16)
    (by rw [envGet_zero_v4]; exact add_neg2_64 ptr)
    (by dsimp only [ptsToU16]; sep_frame; exact sepImp_intro (by sep_frame)) ?_
  v4_pures; apply ErasedSteps.wpOps_nil_erased
  have hib32 : BitVec.zeroExtend W.w32.bits (Pure.ibHdrByte idx remSlack) &&& 0x1f#32 =
      BitVec.ofNat 32 idx := ibHdrByte_and1f_zext32 hidx_lt32
  refine realloc_wpTerm_condBr_true (by v4_cond; exact zext32_zero8_beq)
    (by v4_args_norm
        rw [hib32, zext16_ofNat64 (by omega : offset16 < 65536),
            zext32_ofNat64 (by omega : idx < 2 ^ 32)]) ?_
  rw [← hsplit_ib]; exact hcont8

private theorem step_entry_8_to_10 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {post tailPost : List Val → SepProp}
    {gAddr metaAddr ptr : BitVec 64} {idx remSlack offset16 newReq : Nat} {F : SepProp}
    (hoff16_le : offset16 ≤ 65535)
    (hptr_grp : ptr + (0xfffffffffffffff0#64 - BitVec.ofNat 64 (16 * offset16)) = gAddr)
    (hcont10 :
      (ptsToU64 gAddr .full metaAddr ∗ ptsToU64 (metaAddr + 16#64) .full gAddr ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg libc_realloc_l2 ab post tailPost onExit 10
        [.int .w64 gAddr,
         .int .w64 (BitVec.ofNat 64 newReq),
         .int .w64 ptr,
         .int .w64 ((Pure.ibHdrByte idx remSlack).zeroExtend 64),
         .int .w64 (BitVec.ofNat 64 offset16),
         .int .w64 (BitVec.ofNat 64 idx),
         .int .w64 metaAddr]) :
    (ptsToU64 gAddr .full metaAddr ∗ ptsToU64 (metaAddr + 16#64) .full gAddr ∗ F) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg libc_realloc_l2 ab post tailPost onExit 8
      [.int .w64 (BitVec.ofNat 64 newReq),
       .int .w64 ptr,
       .int .w64 ((Pure.ibHdrByte idx remSlack).zeroExtend 64),
       .int .w64 (BitVec.ofNat 64 offset16),
       .int .w64 (BitVec.ofNat 64 idx)] := by
  wp_erased_enter_l2
  v4_pures
  refine wpOps_load_w64_keep (addr := gAddr) (dq := .full) (v := metaAddr)
    (by rw [envGet_zero_v4, val_as64_int64, sext32_shl4_off16 hoff16_le, hptr_grp])
    (by sep_frame; exact sepImp_intro (by sep_frame)) ?_
  v4_pures
  refine wpOps_load_w64_keep (addr := metaAddr + 16#64) (dq := .full) (v := gAddr)
    (by rw [envGet_zero_v4, val_as64_int64])
    (by sep_frame; exact sepImp_intro (by sep_frame)) ?_
  v4_pures; apply ErasedSteps.wpOps_nil_erased
  refine realloc_wpTerm_condBr_true
    (by v4_cond; rw [sext32_shl4_off16 hoff16_le, hptr_grp, beq_self_eq_true])
    (by v4_args) hcont10

private theorem step_entry_3_to_10 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {post tailPost : List Val → SepProp}
    {st : Pure.MallocngState} {gPos idx allocId oldReq newReq off : Nat}
    {ptr : BitVec 64} {F : SepProp}
    (hinv : Pure.MallocngStateInv st)
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId oldReq off)
    (hptr : ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off))
    (hcont10 :
      let g := st.groups[gPos]'hgPos
      let remSlack := (g.stride - 4) - (16 * off + oldReq)
      let offset16 := idx * (g.stride / 16) + off
      (ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
        ptsToU64 g.groupAddr .full g.metaAddr ∗
        ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg libc_realloc_l2 ab post tailPost onExit 10
        [.int .w64 g.groupAddr,
         .int .w64 (BitVec.ofNat 64 newReq),
         .int .w64 ptr,
         .int .w64 ((Pure.ibHdrByte idx remSlack).zeroExtend 64),
         .int .w64 (BitVec.ofNat 64 offset16),
         .int .w64 (BitVec.ofNat 64 idx),
         .int .w64 g.metaAddr]) :
    let g := st.groups[gPos]'hgPos
    let remSlack := (g.stride - 4) - (16 * off + oldReq)
    let offset16 := idx * (g.stride / 16) + off
    (ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
      ptsToU64 g.groupAddr .full g.metaAddr ∗
      ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗ F) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg libc_realloc_l2 ab post tailPost onExit 3
      [.int .w64 (BitVec.ofNat 64 newReq), .int .w64 ptr] := by
  intro g remSlack offset16
  have hg_mem : g ∈ st.groups := List.getElem_mem hgPos
  have hgw : Pure.GroupWf st g := inv_groups_wf hinv g hg_mem
  have hsf := Pure.reallocSlotFacts_of_userAlloc hgw hidx hsl
  have hidx_lt32 : idx < 32 := Nat.lt_of_le_of_lt (Nat.le_trans hsf.idx_le_act hsf.act_le_last) hsf.last_lt32
  have hoff16_le : offset16 ≤ 65535 := hsf.offset16_le
  have hptr_grp : ptr + (0xfffffffffffffff0#64 - BitVec.ofNat 64 (16 * offset16)) = g.groupAddr := by
    have hmul16 : 16 * offset16 = idx * g.stride + 16 * off := hsf.offset16_mul16
    have hp_g : ptr = g.groupAddr + BitVec.ofNat 64 (16 + 16 * offset16) := by
      dsimp only [g] at hptr hmul16 ⊢
      rw [hptr]; unfold Pure.GroupDesc.slotAddr
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc 16, ← hmul16]
    rw [hp_g]; exact group_add16_sub_off16 g.groupAddr offset16
  refine step_entry_3_to_8 hidx_lt32 hoff16_le ?_
  refine Entails.trans (by sep_perm)
    (step_entry_8_to_10 hoff16_le hptr_grp (Entails.trans (by sep_perm) hcont10))

private theorem step_entry_10_to_14 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {post tailPost : List Val → SepProp} {pl : LinkPlacement}
    {st : Pure.MallocngState} {ma : Pure.MetaAreaDesc}
    {gPos idx allocId oldReq newReq off k : Nat} {ptr : BitVec 64} {F : SepProp}
    (hSymCtx : envCtx.symAddr symMallocContext = pl.atomAddr malloc_contextAtom.id)
    (hinv : Pure.MallocngStateInv st)
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId oldReq off)
    (hma_mem : ma ∈ st.metaAreas) (hk_lt : k < ma.carvedSlots)
    (hmeta_eq : (st.groups[gPos]'hgPos).metaAddr = ma.base + BitVec.ofNat 64 (24 + 40 * k))
    (hcont14 :
      let g := st.groups[gPos]'hgPos
      let remSlack := (g.stride - 4) - (16 * off + oldReq)
      let offset16 := idx * (g.stride / 16) + off
      let flags := Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages
      (ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
        ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
        ptsToU64 (g.metaAddr + 32#64) .full flags ∗
        ptsToU64 (pl.atomAddr malloc_contextAtom.id) .full st.secret ∗
        ptsToU64 ma.base .full st.secret ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg libc_realloc_l2 ab post tailPost onExit 14
        [.int .w64 g.groupAddr,
         .int .w64 (BitVec.ofNat 64 newReq),
         .int .w64 ptr,
         .int .w64 ((Pure.ibHdrByte idx remSlack).zeroExtend 64),
         .int .w64 (BitVec.ofNat 64 offset16),
         .int .w64 (BitVec.ofNat 64 idx),
         .int .w64 g.metaAddr,
         .int .w64 ((flags.extractLsb' 0 8).zeroExtend 64)]) :
    let g := st.groups[gPos]'hgPos
    let remSlack := (g.stride - 4) - (16 * off + oldReq)
    let offset16 := idx * (g.stride / 16) + off
    let flags := Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages
    (ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
      ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
      ptsToU64 (g.metaAddr + 32#64) .full flags ∗
      ptsToU64 (pl.atomAddr malloc_contextAtom.id) .full st.secret ∗
      ptsToU64 ma.base .full st.secret ∗ F) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg libc_realloc_l2 ab post tailPost onExit 10
      [.int .w64 g.groupAddr,
       .int .w64 (BitVec.ofNat 64 newReq),
       .int .w64 ptr,
       .int .w64 ((Pure.ibHdrByte idx remSlack).zeroExtend 64),
       .int .w64 (BitVec.ofNat 64 offset16),
       .int .w64 (BitVec.ofNat 64 idx),
       .int .w64 g.metaAddr] := by
  intro g remSlack offset16 flags
  have hg_mem : g ∈ st.groups := List.getElem_mem hgPos
  have hgw : Pure.GroupWf st g := inv_groups_wf hinv g hg_mem
  have hsf := Pure.reallocSlotFacts_of_userAlloc hgw hidx hsl
  have hidx_le_last : idx ≤ g.lastIdx := Nat.le_trans hsf.idx_le_act hsf.act_le_last
  have hlast_lt32 : g.lastIdx < 32 := hsf.last_lt32
  have hidx_lt32 : idx < 32 := Nat.lt_of_le_of_lt hidx_le_last hlast_lt32
  have ⟨_, hma_al, _, hma_va, hma_cs⟩ := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ma hma_mem
  have hk_le100 : k < 101 := Nat.lt_of_lt_of_le hk_lt hma_cs
  have hva_val : Pure.PURE_USER_VA_LIMIT = 2 ^ 48 := rfl
  -- `blk 10 -> blk 11` (`idx ≤ lastIdx`)
  wp_erased_enter_l2
  v4_pures
  refine wpOps_load_w8_keep (addr := g.metaAddr + 32#64) (dq := .full) (v := flags.extractLsb' 0 8)
    (by rfl)
    (by rw [realloc_ptsToU64_eq_u8_rest (g.metaAddr + 32#64) .full flags]; sep_frame; exact sepImp_intro (by sep_frame)) ?_
  v4_pures; apply ErasedSteps.wpOps_nil_erased
  have hfl8_and : BitVec.zeroExtend W.w32.bits (flags.extractLsb' 0 8) &&& 0x1f#32 =
      BitVec.ofNat 32 g.lastIdx := realloc_packMetaFlags_lo8_and1f_32 hlast_lt32
  have hsgt_last : BitVec.slt (BitVec.ofNat 32 g.lastIdx)
      (BitVec.truncate W.w32.bits (BitVec.ofNat 64 idx)) = false := by
    have htr : BitVec.ofNat 32 g.lastIdx = BitVec.truncate 32 (BitVec.ofNat 64 g.lastIdx) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]
    rw [htr]; exact slt32_ofNat_false_of_le (by omega) (by omega) hidx_le_last
  refine realloc_wpTerm_condBr_false
    (by v4_cond; rw [hfl8_and, hsgt_last])
    (by v4_args) ?_
  -- `blk 11 -> blk 12` (`availMask` bit `idx` is 0)
  wp_erased_enter_l2
  v4_pures
  refine wpOps_load_w32_keep (addr := g.metaAddr + 24#64) (dq := .full) (v := g.availMask)
    (by rfl)
    (by sep_frame; exact sepImp_intro (by sep_frame)) ?_
  v4_pures; apply ErasedSteps.wpOps_nil_erased
  refine realloc_wpTerm_condBr_false
    (by v4_cond; rw [lshr_mask_bit0_zero hidx_lt32 hsf.avail_false]; rfl)
    (by v4_args) ?_
  -- `blk 12 -> blk 13` (`freedMask` bit `idx` is 0)
  wp_erased_enter_l2
  v4_pures
  refine wpOps_load_w32_keep (addr := g.metaAddr + 28#64) (dq := .full) (v := g.freedMask)
    (by rfl)
    (by sep_frame; exact sepImp_intro (by sep_frame)) ?_
  v4_pures; apply ErasedSteps.wpOps_nil_erased
  refine realloc_wpTerm_condBr_false
    (by v4_cond; rw [lshr_mask_bit0_zero hidx_lt32 hsf.freed_false]; rfl)
    (by v4_args) ?_
  -- `blk 13 -> blk 14` (`meta_area` secret == `__malloc_context.secret`)
  have hpage_ma : g.metaAddr &&& 0xfffffffffffff000#64 = ma.base := by
    dsimp only [g]; rw [hmeta_eq]
    exact realloc_page_and_of_lt4096 hma_al (by omega) (by omega)
  have hSymCtx10 : envCtx.symAddr symMallocContext = pl.atomAddr malloc_contextAtom.id := hSymCtx
  wp_erased_enter_l2
  v4_pures
  refine wpOps_load_w64_keep (addr := pl.atomAddr malloc_contextAtom.id) (dq := .full) (v := st.secret)
    (by rw [envGet_zero_v4]; dsimp only [Val.as64]; rw [hSymCtx10]
        change (pl.atomAddr malloc_contextAtom.id + 0#64 &&& 0xfffffffffffff000#64) +
          (pl.atomAddr malloc_contextAtom.id + 0#64 &&& 0xfff#64) = _
        rw [BitVec.add_zero, adrp_add_cancel64])
    (by sep_frame; exact sepImp_intro (by sep_frame)) ?_
  refine wpOps_load_w64_keep (addr := ma.base) (dq := .full) (v := st.secret)
    (by exact hpage_ma)
    (by sep_frame; exact sepImp_intro (by sep_frame)) ?_
  v4_pures; apply ErasedSteps.wpOps_nil_erased
  refine realloc_wpTerm_condBr_false (by v4_cond; exact bne_self_eq_false _)
    (by v4_args) hcont14

private theorem step_entry_14_to_17 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {post tailPost : List Val → SepProp} {pl : LinkPlacement}
    {st : Pure.MallocngState} {gPos idx allocId oldReq newReq off : Nat}
    {ptr : BitVec 64} {F : SepProp}
    (hSymSc : envCtx.symAddr symSizeClasses = pl.atomAddr malloc_size_classesAtom.id)
    (hinv : Pure.MallocngStateInv st)
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId oldReq off)
    (hcont17 :
      let g := st.groups[gPos]'hgPos
      let remSlack := (g.stride - 4) - (16 * off + oldReq)
      let offset16 := idx * (g.stride / 16) + off
      let flags := Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages
      (RODataAtomLoaded malloc_size_classesAtom pl ∗
        ptsToU64 (g.metaAddr + 32#64) .full flags ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg libc_realloc_l2 ab post tailPost onExit 17
        [.int .w64 g.groupAddr,
         .int .w64 (BitVec.ofNat 64 newReq),
         .int .w64 ptr,
         .int .w64 ((Pure.ibHdrByte idx remSlack).zeroExtend 64),
         .int .w64 (BitVec.ofNat 64 offset16),
         .int .w64 (BitVec.ofNat 64 idx),
         .int .w64 g.metaAddr,
         .int .w64 ((flags.extractLsb' 0 8).zeroExtend 64),
         .int .w64 (BitVec.ofNat 64 g.sc),
         .int .w64 ((flags.extractLsb' 0 16).zeroExtend 64)]) :
    let g := st.groups[gPos]'hgPos
    let remSlack := (g.stride - 4) - (16 * off + oldReq)
    let offset16 := idx * (g.stride / 16) + off
    let flags := Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages
    (RODataAtomLoaded malloc_size_classesAtom pl ∗
      ptsToU64 (g.metaAddr + 32#64) .full flags ∗ F) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg libc_realloc_l2 ab post tailPost onExit 14
      [.int .w64 g.groupAddr,
       .int .w64 (BitVec.ofNat 64 newReq),
       .int .w64 ptr,
       .int .w64 ((Pure.ibHdrByte idx remSlack).zeroExtend 64),
       .int .w64 (BitVec.ofNat 64 offset16),
       .int .w64 (BitVec.ofNat 64 idx),
       .int .w64 g.metaAddr,
       .int .w64 ((flags.extractLsb' 0 8).zeroExtend 64)] := by
  intro g remSlack offset16 flags
  have hg_mem : g ∈ st.groups := List.getElem_mem hgPos
  have hgw : Pure.GroupWf st g := inv_groups_wf hinv g hg_mem
  have hsf := Pure.reallocSlotFacts_of_userAlloc hgw hidx hsl
  have hidx_le_last : idx ≤ g.lastIdx := Nat.le_trans hsf.idx_le_act hsf.act_le_last
  have hidx_lt32 : idx < 32 := Nat.lt_of_le_of_lt hidx_le_last hsf.last_lt32
  have hoff16_le : offset16 ≤ 65535 := hsf.offset16_le
  -- `blk 14 -> (blk 37 | blk 15)` (`sc > 47`)
  have hsc_lt64 : g.sc < 64 := by
    rcases hsf.sc_cases with h | h
    · omega
    · change g.sc = 63 at h; omega
  have hfl_sc : (BitVec.zeroExtend W.w64.bits (flags.extractLsb' 0 16) >>> ((6#64 : BitVec 64).toNat % W.w64.bits)) &&& 0x3f#64 =
      BitVec.ofNat 64 g.sc := realloc_packMetaFlags_lo16_ubfx6 hsc_lt64
  wp_erased_enter_l2
  v4_pures
  refine wpOps_load_w16_keep (addr := g.metaAddr + 32#64) (dq := .full) (v := flags.extractLsb' 0 16)
    (by rfl)
    (by rw [realloc_ptsToU64_eq_u16_rest (g.metaAddr + 32#64) .full flags]; sep_frame; exact sepImp_intro (by sep_frame)) ?_
  v4_pures; apply ErasedSteps.wpOps_nil_erased
  rcases hsf.sc_cases with hsc48 | hsc63
  · -- `g.sc < 48`: `blk 15 -> blk 16 -> blk 17`
    have hugt_sc : (0x2f#32 : BitVec 32).ult (BitVec.truncate W.w32.bits (BitVec.ofNat 64 g.sc)) = false := by
      rw [BitVec.ult, decide_eq_false_iff_not]; simp [BitVec.truncate, Nat.mod_eq_of_lt (by omega : g.sc < 2 ^ 32)]; omega
    refine realloc_wpTerm_condBr_false
      (by v4_cond; rw [hfl_sc, hugt_sc])
      (by v4_args_norm; rw [hfl_sc]) ?_
    have ⟨hu_lo, hu_hi⟩ := hsf.sc48_offset_bounds (hinv.single_mmap_sc_ge28 g hg_mem) hsc48
    let u := Pure.sizeClassUnits g.sc
    have hu_lt16 : u < 65536 := by
      have := (Pure.sizeClassStride_bounds hsc48).2
      unfold Pure.sizeClassStride Pure.UNIT at this; omega
    have hro_u : RODataAtomLoaded malloc_size_classesAtom pl ⊢
        RODataAtomLoaded malloc_size_classesAtom pl ∗
        ptsToU16 (pl.atomAddr malloc_size_classesAtom.id + BitVec.ofNat 64 (2 * g.sc))
          .discarded (BitVec.ofNat 16 u) := by
      conv => lhs; rw [← sepConj_emp (RODataAtomLoaded malloc_size_classesAtom pl),
        pers_dup_left, sepConj_emp]
      exact sepConj_mono_right _ (roData_sizeClass_u16 hsc48)
    refine Entails.trans (sepConj_mono_left _ hro_u) ?_
    wp_erased_enter_l2
    v4_pures
    have hSymSc11 : envCtx.symAddr symSizeClasses = pl.atomAddr malloc_size_classesAtom.id := hSymSc
    have hsh1_sc : BitVec.signExtend W.w64.bits (BitVec.truncate W.w32.bits (BitVec.ofNat 64 g.sc)) <<<
        ((1#64 : BitVec 64).toNat % W.w64.bits) = BitVec.ofNat 64 (2 * g.sc) :=
      realloc_sxtw32_lsl1_ofNat hsc48
    refine wpOps_load_w16_keep
      (addr := pl.atomAddr malloc_size_classesAtom.id + BitVec.ofNat 64 (2 * g.sc))
      (dq := .discarded) (v := BitVec.ofNat 16 u)
      (by rw [envGet_zero_v4]; dsimp only [Val.as64]; rw [hSymSc11, hsh1_sc]
          change pl.atomAddr malloc_size_classesAtom.id + 0#64 + BitVec.ofNat 64 (2 * g.sc) = _
          rw [BitVec.add_zero])
      (by sep_frame; exact sepImp_intro (by sep_frame)) ?_
    v4_pures; apply ErasedSteps.wpOps_nil_erased
    have hiu1_lt : (idx + 1) * u < 2 ^ 21 := by
      calc (idx + 1) * u ≤ 32 * 65535 := Nat.mul_le_mul (by omega) (by omega)
        _ < 2 ^ 21 := by decide
    have hiu_le : idx * u ≤ (idx + 1) * u := Nat.mul_le_mul_right u (by omega)
    have hmul32 : BitVec.truncate W.w32.bits (BitVec.ofNat 64 idx) *
        BitVec.zeroExtend W.w32.bits (BitVec.ofNat 16 u) = BitVec.ofNat 32 (idx * u) := by
      change BitVec.truncate 32 (BitVec.ofNat 64 idx) * BitVec.zeroExtend 32 (BitVec.ofNat 16 u) = _
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_mul,
        Nat.mod_eq_of_lt (by omega : idx < 2 ^ 32), Nat.mod_eq_of_lt (by omega : u < 65536),
        Nat.mod_eq_of_lt (by omega : u < 2 ^ 32), Nat.mod_eq_of_lt (by omega : idx * u < 2 ^ 32)]
    have hslt_u : BitVec.slt (BitVec.truncate W.w32.bits (BitVec.ofNat 64 offset16))
        (BitVec.ofNat 32 (idx * u)) = false := by
      have htr : BitVec.ofNat 32 (idx * u) = BitVec.truncate 32 (BitVec.ofNat 64 (idx * u)) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]
      rw [htr]; exact slt32_ofNat_false_of_le (by omega) (by omega) hu_lo
    refine realloc_wpTerm_condBr_false
      (by v4_cond; rw [hmul32, hslt_u])
      (by v4_args_norm
          rw [hmul32, zext16_ofNat64 hu_lt16, zext32_ofNat64 (by omega : idx * u < 2 ^ 32)]) ?_
    -- `blk 16 -> blk 17`
    wp_erased_enter_l2
    v4_pures; apply ErasedSteps.wpOps_nil_erased
    have hadd32 : BitVec.truncate W.w32.bits (BitVec.ofNat 64 u) +
        BitVec.truncate W.w32.bits (BitVec.ofNat 64 (idx * u)) =
        BitVec.truncate W.w32.bits (BitVec.ofNat 64 ((idx + 1) * u)) := by
      have heq_n : u + idx * u = (idx + 1) * u := by rw [Nat.succ_mul, Nat.add_comm]
      change BitVec.truncate 32 (BitVec.ofNat 64 u) + BitVec.truncate 32 (BitVec.ofNat 64 (idx * u)) =
        BitVec.truncate 32 (BitVec.ofNat 64 ((idx + 1) * u))
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.truncate, BitVec.toNat_add, heq_n,
        Nat.mod_eq_of_lt (by omega : u < 2 ^ 32), Nat.mod_eq_of_lt (by omega : idx * u < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : (idx + 1) * u < 2 ^ 32)]
    have hsge_u : BitVec.sle (BitVec.truncate W.w32.bits (BitVec.ofNat 64 ((idx + 1) * u)))
        (BitVec.truncate W.w32.bits (BitVec.ofNat 64 offset16)) = false :=
      sle32_ofNat_false_of_lt (by omega) (by omega) hu_hi
    refine realloc_wpTerm_condBr_false
      (by v4_cond; rw [hadd32, hsge_u])
      (by v4_args) ?_
    exact Entails.trans (by sep_frame) hcont17
  · -- `g.sc = 63` (`MMAP_SC`): `blk 37 -> blk 38 -> blk 17`
    change g.sc = 63 at hsc63
    have hugt_sc : (0x2f#32 : BitVec 32).ult (BitVec.truncate W.w32.bits (BitVec.ofNat 64 g.sc)) = true := by
      rw [hsc63]; decide
    refine realloc_wpTerm_condBr_true
      (by v4_cond; rw [hfl_sc, hugt_sc])
      (by v4_args_norm; rw [hfl_sc]) ?_
    wp_erased_enter_l2
    v4_pures; apply ErasedSteps.wpOps_nil_erased
    have hfc0 : BitVec.truncate W.w32.bits (BitVec.zeroExtend W.w64.bits (flags.extractLsb' 0 16)) &&& 0xfc0#32 =
        0xfc0#32 := by
      dsimp only [flags]; rw [hsc63]; exact realloc_packMetaFlags_lo16_and_fc0_32
    refine realloc_wpTerm_condBr_false
      (by v4_cond; rw [hfc0]; rfl)
      (by v4_args) ?_
    wp_erased_enter_l2
    apply ErasedSteps.wpOps_nil_erased; refine realloc_wpTerm_br_eq (by v4_args) hcont17

private theorem step_stride_17_to_21 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {post tailPost : List Val → SepProp} {pl : LinkPlacement}
    {st : Pure.MallocngState} {gPos idx allocId oldReq newReq off : Nat} {ptr : BitVec 64} {F : SepProp}
    (hSymSc : envCtx.symAddr symSizeClasses = pl.atomAddr malloc_size_classesAtom.id)
    (hinv : Pure.MallocngStateInv st)
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId oldReq off)
    (hcont21 :
      let g := st.groups[gPos]'hgPos
      let remSlack := (g.stride - 4) - (16 * off + oldReq)
      let flags := Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages
      (RODataAtomLoaded malloc_size_classesAtom pl ∗
        ptsToU64 (g.metaAddr + 32#64) .full flags ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg libc_realloc_l2 ab post tailPost onExit 21
        [.int .w64 g.groupAddr,
         .int .w64 flags,
         .int .w64 (BitVec.ofNat 64 newReq),
         .int .w64 ptr,
         .int .w64 ((Pure.ibHdrByte idx remSlack).zeroExtend 64),
         .int .w64 (BitVec.ofNat 64 g.stride),
         .int .w64 (BitVec.ofNat 64 idx),
         .int .w64 g.metaAddr,
         .int .w64 (BitVec.ofNat 64 g.sc),
         .int .w64 ((flags.extractLsb' 0 16).zeroExtend 64)]) :
    let g := st.groups[gPos]'hgPos
    let remSlack := (g.stride - 4) - (16 * off + oldReq)
    let offset16 := idx * (g.stride / 16) + off
    let flags := Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages
    (RODataAtomLoaded malloc_size_classesAtom pl ∗
      ptsToU64 (g.metaAddr + 32#64) .full flags ∗ F) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg libc_realloc_l2 ab post tailPost onExit 17
      [.int .w64 g.groupAddr,
       .int .w64 (BitVec.ofNat 64 newReq),
       .int .w64 ptr,
       .int .w64 ((Pure.ibHdrByte idx remSlack).zeroExtend 64),
       .int .w64 (BitVec.ofNat 64 offset16),
       .int .w64 (BitVec.ofNat 64 idx),
       .int .w64 g.metaAddr,
       .int .w64 ((flags.extractLsb' 0 8).zeroExtend 64),
       .int .w64 (BitVec.ofNat 64 g.sc),
       .int .w64 ((flags.extractLsb' 0 16).zeroExtend 64)] := by
  intro g remSlack offset16 flags
  have hg_mem : g ∈ st.groups := List.getElem_mem hgPos
  have hgw : Pure.GroupWf st g := inv_groups_wf hinv g hg_mem
  have hsf := Pure.reallocSlotFacts_of_userAlloc hgw hidx hsl
  have hva_val : Pure.PURE_USER_VA_LIMIT = 2 ^ 48 := rfl
  have hmp_lt52 : g.mapPages < 2 ^ 52 := by
    by_cases hmp : 0 < g.mapPages
    · have := (hgw.2.2.2.2.2.2.2.2.2.2.2.1 hmp).2.2.2.2; omega
    · omega
  -- Shared `blk 20 -> blk 21` helper when `g.sc < 48` and `g.stride = Pure.sizeClassStride g.sc`
  have hstep20 : g.sc < 48 → g.stride = Pure.sizeClassStride g.sc →
      (RODataAtomLoaded malloc_size_classesAtom pl ∗
        ptsToU64 (g.metaAddr + 32#64) .full flags ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg libc_realloc_l2 ab post tailPost onExit 20
        [.int .w64 g.groupAddr,
         .int .w64 flags,
         .int .w64 (BitVec.ofNat 64 newReq),
         .int .w64 ptr,
         .int .w64 ((Pure.ibHdrByte idx remSlack).zeroExtend 64),
         .int .w64 (BitVec.ofNat 64 idx),
         .int .w64 g.metaAddr,
         .int .w64 (BitVec.ofNat 64 g.sc),
         .int .w64 ((flags.extractLsb' 0 16).zeroExtend 64)] := by
    intro hsc48 hstr_eq
    let u := Pure.sizeClassUnits g.sc
    have hu_lt16 : u < 65536 := by
      have := (Pure.sizeClassStride_bounds hsc48).2
      unfold Pure.sizeClassStride Pure.UNIT at this; omega
    have hro_u : RODataAtomLoaded malloc_size_classesAtom pl ⊢
        RODataAtomLoaded malloc_size_classesAtom pl ∗
        ptsToU16 (pl.atomAddr malloc_size_classesAtom.id + BitVec.ofNat 64 (2 * g.sc))
          .discarded (BitVec.ofNat 16 u) := by
      conv => lhs; rw [← sepConj_emp (RODataAtomLoaded malloc_size_classesAtom pl),
        pers_dup_left, sepConj_emp]
      exact sepConj_mono_right _ (roData_sizeClass_u16 hsc48)
    refine Entails.trans (sepConj_mono_left _ hro_u) ?_
    wp_erased_enter_l2
    v4_pures
    have hSymSc11 : envCtx.symAddr symSizeClasses = pl.atomAddr malloc_size_classesAtom.id := hSymSc
    have hsh1_sc : BitVec.signExtend W.w64.bits (BitVec.truncate W.w32.bits (BitVec.ofNat 64 g.sc)) <<<
        ((1#64 : BitVec 64).toNat % W.w64.bits) = BitVec.ofNat 64 (2 * g.sc) :=
      realloc_sxtw32_lsl1_ofNat hsc48
    refine wpOps_load_w16_keep
      (addr := pl.atomAddr malloc_size_classesAtom.id + BitVec.ofNat 64 (2 * g.sc))
      (dq := .discarded) (v := BitVec.ofNat 16 u)
      (by rw [envGet_zero_v4]; dsimp only [Val.as64]; rw [hSymSc11, hsh1_sc]
          change pl.atomAddr malloc_size_classesAtom.id + 0#64 + BitVec.ofNat 64 (2 * g.sc) = _
          rw [BitVec.add_zero])
      (by sep_frame; exact sepImp_intro (by sep_frame)) ?_
    v4_pures; apply ErasedSteps.wpOps_nil_erased
    have hsh4 : BitVec.ofNat 64 u <<< ((4#64 : BitVec 64).toNat % W.w64.bits) = BitVec.ofNat 64 g.stride := by
      have hstr16 : g.stride = 16 * u := by
        rw [hstr_eq]; unfold Pure.sizeClassStride Pure.UNIT; rw [Nat.mul_comm]
      rw [hstr16]; apply BitVec.eq_of_toNat_eq
      change (BitVec.ofNat 64 u <<< 4).toNat = (BitVec.ofNat 64 (16 * u)).toNat
      simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm _ 16,
        Nat.mod_eq_of_lt (by omega : u < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 16 * u < 2 ^ 64)]
    refine realloc_wpTerm_br_eq
      (by v4_args_norm; rw [zext16_ofNat64 hu_lt16, hsh4]) ?_
    exact Entails.trans (by sep_frame) hcont21
  -- `blk 17`: load `flags`, branch on `mapPages == 0`
  have hfl_hi : flags &&& 0xfffffffffffff000#64 = BitVec.ofNat 64 (g.mapPages * 4096) :=
    realloc_packMetaFlags_and_hi52 hmp_lt52
  wp_erased_enter_l2
  v4_pures
  refine wpOps_load_w64_keep (addr := g.metaAddr + 32#64) (dq := .full) (v := flags)
    (by rfl)
    (by sep_frame; exact sepImp_intro (by sep_frame)) ?_
  v4_pures; apply ErasedSteps.wpOps_nil_erased
  by_cases hmp0 : g.mapPages = 0
  · have hsc48 : g.sc < 48 := by
      rcases hsf.sc_cases with h | h
      · exact h
      · have := (hgw.2.2.2.2.2.2.2.2.2.1 h).2.1; omega
    have hstr_eq : g.stride = Pure.sizeClassStride g.sc := Pure.groupStride_multi_slot hsc48 (Or.inr hmp0)
    refine realloc_wpTerm_condBr_true
      (by v4_cond; rw [hfl_hi, hmp0]; rfl)
      (by v4_args) (hstep20 hsc48 hstr_eq)
  · have hmp_pos : 0 < g.mapPages := Nat.pos_of_ne_zero hmp0
    have hbeq : (BitVec.ofNat 64 (g.mapPages * 4096) == 0#64) = false := by
      rw [beq_eq_false_iff_ne]
      intro h; have htn := congrArg BitVec.toNat h
      simp [Nat.mod_eq_of_lt (by omega : g.mapPages * 4096 < 2 ^ 64)] at htn; omega
    refine realloc_wpTerm_condBr_false
      (by v4_cond; rw [hfl_hi, hbeq])
      (by v4_args) ?_
    -- `blk 18 -> blk 19` (`offset16 ≤ mapPages * 256 - 1`)
    have hoff_mp : offset16 ≤ g.mapPages * 256 - 1 := hsf.mp_offset_bound hmp_pos
    have hlsr_mp : (BitVec.ofNat 64 (g.mapPages * 4096) >>> ((4#64 : BitVec 64).toNat % W.w64.bits)) - 1#64 =
        BitVec.ofNat 64 (g.mapPages * 256 - 1) := by
      apply BitVec.eq_of_toNat_eq
      have h1 : BitVec.ofNat 64 (g.mapPages * 4096) >>> 4 = BitVec.ofNat 64 (g.mapPages * 256) := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
          Nat.mod_eq_of_lt (by omega : g.mapPages * 4096 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : g.mapPages * 256 < 2 ^ 64)]; omega
      change (BitVec.ofNat 64 (g.mapPages * 4096) >>> 4 - 1#64).toNat = _
      rw [h1, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
          simp [Nat.mod_eq_of_lt (by omega : g.mapPages * 256 < 2 ^ 64)]; omega))]
      simp [Nat.mod_eq_of_lt (by omega : g.mapPages * 256 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : g.mapPages * 256 - 1 < 2 ^ 64)]
    have hsxtw_off : BitVec.signExtend W.w64.bits (BitVec.truncate W.w32.bits (BitVec.ofNat 64 offset16)) =
        BitVec.ofNat 64 offset16 := by
      have htr : BitVec.truncate 32 (BitVec.ofNat 64 offset16) = BitVec.ofNat 32 offset16 := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]
      change BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 offset16)) = _
      rw [htr]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_signExtend]
      have := hsf.offset16_le
      have hmsb : (BitVec.ofNat 32 offset16).msb = false := by
        rw [BitVec.msb_eq_false_iff_two_mul_lt]; simp [Nat.mod_eq_of_lt (by omega : offset16 < 2 ^ 32)]; omega
      simp [hmsb, Nat.mod_eq_of_lt (by omega : offset16 < 2 ^ 32), Nat.mod_eq_of_lt (by omega : offset16 < 2 ^ 64)]
    have hult_mp : (BitVec.ofNat 64 (g.mapPages * 256 - 1)).ult (BitVec.ofNat 64 offset16) = false := by
      have := hsf.offset16_le
      rw [BitVec.ult, decide_eq_false_iff_not]
      simp [Nat.mod_eq_of_lt (by omega : g.mapPages * 256 - 1 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : offset16 < 2 ^ 64)]; omega
    wp_erased_enter_l2
    v4_pures; apply ErasedSteps.wpOps_nil_erased
    refine realloc_wpTerm_condBr_false
      (by v4_cond; rw [hfl_hi, hlsr_mp, hsxtw_off, hult_mp])
      (by v4_args_norm; rw [hfl_hi]) ?_
    -- `blk 19 -> (blk 21 | blk 20)` (`lastIdx == 0`)
    wp_erased_enter_l2
    v4_pures; apply ErasedSteps.wpOps_nil_erased
    have hsub16_mp : BitVec.ofNat 64 (g.mapPages * 4096) - 16#64 =
        BitVec.ofNat 64 (g.mapPages * 4096 - 16) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
          simp [Nat.mod_eq_of_lt (by omega : g.mapPages * 4096 < 2 ^ 64)]; omega))]
      simp [Nat.mod_eq_of_lt (by omega : g.mapPages * 4096 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : g.mapPages * 4096 - 16 < 2 ^ 64)]
    have hfl8_and64 : BitVec.zeroExtend 64 (flags.extractLsb' 0 8) &&& 0x1f#64 =
        BitVec.ofNat 64 g.lastIdx := realloc_packMetaFlags_lo8_and1f hsf.last_lt32
    by_cases hlast0 : g.lastIdx = 0
    · have hstr_mp : g.stride = g.mapPages * 4096 - 16 := by
        unfold Pure.GroupDesc.stride Pure.groupStride; simp [hlast0, hmp_pos]
      refine realloc_wpTerm_condBr_true
        (by v4_cond; rw [hfl8_and64, hlast0]; rfl)
        (by v4_args_norm; rw [hsub16_mp, ← hstr_mp]) hcont21
    · have hsc48 : g.sc < 48 := by
        rcases hsf.sc_cases with h | h
        · exact h
        · exfalso; exact hlast0 (hgw.2.2.2.2.2.2.2.2.2.1 h).1
      have hstr_eq : g.stride = Pure.sizeClassStride g.sc :=
        Pure.groupStride_multi_slot hsc48 (Or.inl hlast0)
      have hbeq0 : (BitVec.ofNat 64 g.lastIdx == 0#64) = false := by
        rw [beq_eq_false_iff_ne]
        intro h; have htn := congrArg BitVec.toNat h
        have := hsf.last_lt32
        simp [Nat.mod_eq_of_lt (by omega : g.lastIdx < 2 ^ 64)] at htn; omega
      refine realloc_wpTerm_condBr_false
        (by v4_cond; rw [hfl8_and64, hbeq0])
        (by v4_args) (hstep20 hsc48 hstr_eq)

public section

/-- Full V4 entry theorem (`blk 0 -> blk 21`): unpacks `MallocngBlock` + `MallocngHeapPAt vg`,
    resolves the live `.userAlloc` slot via `ghostNatMap_lookup` + `Pure.lookupUserAlloc`,
    and steps to `blk 21` (`+0x158`). -/
theorem wp_realloc_entry_to_21_p_at {vg : VaGranularity}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {post tailPost : List Val → SepProp}
    {F : SepProp}
    {P : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    {ptr : BitVec 64} {bs : List (BitVec 8)} {oldReq newReq physAvail slotsAvail : Nat}
    (hSymCtx : envCtx.symAddr symMallocContext = pl.atomAddr malloc_contextAtom.id)
    (hSymSc : envCtx.symAddr symSizeClasses = pl.atomAddr malloc_size_classesAtom.id)
    (hptr_nz : ptr ≠ 0#64) (hnew_hi : newReq ≤ Pure.MAX_MALLOC_REQ)
    (hcont21 : ∀ (st : Pure.MallocngState) (physExtra slotsExtra : Nat)
      (retiredIds : List Nat) (allocId : Nat) (info : Pure.BlockInfo)
      (gPos idx : Nat) (hgPos : gPos < st.groups.length)
      (hidx : idx < (st.groups[gPos]'hgPos).slots.length) (off : Nat),
      let g := st.groups[gPos]'hgPos
      let remSlack := (g.stride - 4) - (16 * off + oldReq)
      let offset16 := idx * (g.stride / 16) + off
      let flags := Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + physExtra ≤ maxHeapPhysInit vg →
      P st physAvail physExtra slotsAvail slotsExtra →
      st.allocTable allocId = some (Pure.encodeBlockInfo info) →
      g.slots[idx]'hidx = .userAlloc allocId oldReq off →
      ptr = g.slotAddr idx + BitVec.ofNat 64 (16 * off) →
      ptr.toNat % 16 = 0 →
      ptr.toNat + oldReq ≤ 2 ^ 64 →
      info.ptr = ptr →
      info.reqSize = oldReq →
      (F ∗ RODataAtomLoaded malloc_size_classesAtom pl ∗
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
      wpBlockTerm arm64V4Arch .erased envCtx cfg libc_realloc_l2 ab post tailPost onExit 21
        [.int .w64 g.groupAddr,
         .int .w64 flags,
         .int .w64 (BitVec.ofNat 64 newReq),
         .int .w64 ptr,
         .int .w64 ((Pure.ibHdrByte idx remSlack).zeroExtend 64),
         .int .w64 (BitVec.ofNat 64 g.stride),
         .int .w64 (BitVec.ofNat 64 idx),
         .int .w64 g.metaAddr,
         .int .w64 (BitVec.ofNat 64 g.sc),
         .int .w64 ((flags.extractLsb' 0 16).zeroExtend 64)]) :
    (F ∗ RODataAtomLoaded malloc_size_classesAtom pl ∗
      ptsTo ptr .full bs ∗
      ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
      MallocngBlock γ ptr oldReq ∗
      MallocngHeapPAt vg P γ pl physAvail slotsAvail) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg libc_realloc_l2 ab post tailPost onExit 0
      [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 newReq)] := by
  simp only [MallocngBlock, sepExists_sepConj_left, sepExists_sepConj_right]
  refine sepExists_elim fun allocId => sepExists_elim fun info => ?_
  simp only [MallocngHeapPAt, sepExists_sepConj_right]
  refine sepExists_elim fun st => sepExists_elim fun physExtra =>
    sepExists_elim fun slotsExtra => sepExists_elim fun retiredIds => ?_
  refine Entails.trans (show _ ⊢
      ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + oldReq ≤ 2 ^ 64 ∧
        info.ptr = ptr ∧ info.reqSize = oldReq⌝ ∗
      (⌜Pure.MallocngStateInv st ∧
        4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
          physAvail + physExtra ≤ maxHeapPhysInit vg ∧
        P st physAvail physExtra slotsAvail slotsExtra⌝ ∗
      (F ∗ RODataAtomLoaded malloc_size_classesAtom pl ∗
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
        sepList (groupSepAt vg) st.groups ∗
        physMem (physAvail + physExtra) ∗ vaSlotsAt vg (slotsAvail + slotsExtra))) by sep_frame)
    (pure_sepConj_elim_left fun ⟨_, hptr_al, hptr_64, hinfo_ptr, hinfo_req⟩ =>
      pure_sepConj_elim_left fun ⟨hinv, hcap, hP⟩ => ?_)
  refine Entails.trans
    (assert_pure_left (Entails.trans (show _ ⊢ ghostNatMapAuth γ st.allocTable ∗
      ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info) by sep_frame) ghostNatMap_lookup))
    (pure_sepConj_elim_left fun htbl => ?_)
  have hreq_lt : info.reqSize < 2 ^ 64 := by
    have : ptr.toNat ≠ 0 := fun h => hptr_nz (BitVec.eq_of_toNat_eq h)
    rw [hinfo_req]; omega
  obtain ⟨gPos, idx, hgPos, hidx, off, _, hsl_raw, hptr_raw, hgw⟩ :=
    Pure.lookupUserAlloc hinv hreq_lt htbl
  have hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId oldReq off := by
    rwa [hinfo_req] at hsl_raw
  have hptr : ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off) := by
    rwa [hinfo_ptr] at hptr_raw
  let g := st.groups[gPos]'hgPos
  let remSlack := (g.stride - 4) - (16 * off + oldReq)
  let offset16 := idx * (g.stride / 16) + off
  have hpEnd : g.slotAddr idx + BitVec.ofNat 64 (16 * off + oldReq) = ptr + BitVec.ofNat 64 oldReq := by
    rw [hptr, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hslot_eq : slotSep g (g.slots[idx]'hidx, idx) =
      (ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
       activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
       activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) (g.slotEndAddr idx) remSlack) := by
    dsimp only [g] at hsl ⊢
    rw [hsl]; unfold slotSep; dsimp only [remSlack, offset16]
    have hexp := activeSlotPrefixSep_expose_ibHdr (g.slotAddr idx) idx
      ((g.stride - 4) - (16 * off + oldReq)) (idx * (g.stride / 16)) off
    dsimp only at hexp; rw [← hptr] at hexp; rw [hexp, hpEnd, sepConj_assoc]
  obtain ⟨ma, hma_mem, k, hk_lt, hmeta_eq⟩ := hgw.2.2.1
  obtain ⟨maIdx, hmaIdx, hma_get⟩ := List.mem_iff_getElem.mp hma_mem
  obtain ⟨HdrRest, hhdr_eq⟩ : ∃ HdrRest : SepProp,
      groupHdrOnlySep g = (ptsToU64 g.groupAddr .full g.metaAddr ∗ HdrRest) := ⟨_, rfl⟩
  obtain ⟨CtxRest, hctx_eq⟩ : ∃ CtxRest : SepProp,
      mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st =
        (ptsToU64 (pl.atomAddr malloc_contextAtom.id) .full st.secret ∗ CtxRest) := ⟨_, rfl⟩
  obtain ⟨MaRest, hma_eq_sep⟩ : ∃ MaRest : SepProp,
      sepList (metaAreaSep st.secret) st.metaAreas =
        (ptsToU64 ma.base .full st.secret ∗ MaRest) := by
    refine ⟨((if ma.next == 0#64 then ptsToUninit (ma.base + 8#64) 8 else ptsToU64 (ma.base + 8#64) .full ma.next) ∗
        ptsToU32 (ma.base + 16#64) .full 101#32 ∗ ptsToUninit (ma.base + 20#64) 4 ∗
        ptsToUninit (ma.base + BitVec.ofNat 64 (24 + 40 * ma.carvedSlots))
          (40 * (Pure.META_AREA_NSLOTS - ma.carvedSlots)) ∗
        ptsToUninit (ma.base + 4064#64) 32 ∗
        (if ma.fromMmap then vaSlotsAt (metaAreaVg ma.vgTag) 2 else emp)) ∗
      sepList (metaAreaSep st.secret) (st.metaAreas.take maIdx ++ st.metaAreas.drop (maIdx + 1)), ?_⟩
    rw [sepList_extract (metaAreaSep st.secret) st.metaAreas maIdx hmaIdx, hma_get]
    unfold metaAreaSep; sep_perm
  let F17 : SepProp :=
    F ∗
    ptsTo ptr .full bs ∗
    ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
    ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info) ∗
    ghostNatMapAuth γ st.allocTable ∗
    sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
    CtxRest ∗
    ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
    ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
    brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
    protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
    MaRest ∗
    sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
    activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
    activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) (g.slotEndAddr idx) remSlack ∗
    ptsToU64 g.metaAddr .full g.prevMeta ∗
    ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
    HdrRest ∗
    sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
    sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos) ∗
    physMem (physAvail + physExtra) ∗ vaSlotsAt vg (slotsAvail + slotsExtra)
  let F0 : SepProp :=
    RODataAtomLoaded malloc_size_classesAtom pl ∗
    ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
    ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
    ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
    ptsToU64 (pl.atomAddr malloc_contextAtom.id) .full st.secret ∗
    ptsToU64 ma.base .full st.secret ∗ F17
  refine Entails.trans ?_
    (step_entry_0_to_3 hptr_nz hptr_al hnew_hi
      (step_entry_3_to_10 (F := F0) hinv hgPos hidx hsl hptr ?_))
  · rw [sepList_extract (groupSepAt vg) st.groups gPos hgPos,
      groupSepAt_extract_slot (vg := vg) g idx hidx, hslot_eq, hhdr_eq, hctx_eq, hma_eq_sep]
    unfold groupMetaOnlySep; dsimp only [F0, F17]; sep_frame
  · let F10 : SepProp :=
      RODataAtomLoaded malloc_size_classesAtom pl ∗
      ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
      ptsToU64 g.groupAddr .full g.metaAddr ∗
      ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗ F17
    refine Entails.trans (by dsimp only [F0, F10]; sep_frame)
      (step_entry_10_to_14 (F := F10) hSymCtx hinv hgPos hidx hsl hma_mem hk_lt hmeta_eq ?_)
    let F14 : SepProp :=
      ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
      ptsToU64 g.groupAddr .full g.metaAddr ∗
      ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
      ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
      ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
      ptsToU64 (pl.atomAddr malloc_contextAtom.id) .full st.secret ∗
      ptsToU64 ma.base .full st.secret ∗ F17
    refine Entails.trans (by dsimp only [F10, F14]; sep_frame)
      (step_entry_14_to_17 (F := F14) hSymSc hinv hgPos hidx hsl ?_)
    refine step_stride_17_to_21 (F := F14) hSymSc hinv hgPos hidx hsl ?_
    refine Entails.trans ?_
      (hcont21 st physExtra slotsExtra retiredIds allocId info gPos idx hgPos hidx off
        hinv hcap hP htbl hsl hptr hptr_al hptr_64 hinfo_ptr hinfo_req)
    dsimp only [g, remSlack, offset16, F14, F17] at hhdr_eq ⊢
    unfold groupMetaOnlySep; rw [hhdr_eq, hctx_eq, hma_eq_sep]; sep_frame

end

end VerifiedLibraries.Mallocng
