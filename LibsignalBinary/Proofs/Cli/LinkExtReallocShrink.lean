/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import
public import ProofLib
-- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng
-- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec
-- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6a
-- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup
import VerifiedLibraries.MuslRust.Proofs.Pure.Mem
import VerifiedLibraries.MuslRust.Proofs.Leaves.SyscallRet
import VerifiedLibraries.MuslRust.Proofs.Leaves.Memcpy
import VerifiedLibraries.RustStd.Proofs.Alloc.RdlAllocZeroed
import VerifiedLibraries.Mallocng.Proofs.CcTable
import VerifiedLibraries.Mallocng.Proofs.ShallowHelpers
import VerifiedLibraries.Mallocng.Proofs.ReallocBase
import VerifiedLibraries.Mallocng.Proofs.ReallocEntry
import VerifiedLibraries.Mallocng.Proofs.ReallocInPlaceA
import VerifiedLibraries.Mallocng.Proofs.ReallocInPlace
import VerifiedLibraries.Mallocng.Proofs.ReallocFallback
import VerifiedLibraries.Mallocng.Proofs.ReallocMremapA
import LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a
import LibsignalBinary.Proofs.Cli.SmallDeserPool0

/-!
# Top-Level Shrinking `realloc` & `RdlReallocShrinkOk` (`Cli.LinkExtReallocShrink`)

Self-contained (`0` `sorry`) ProofLib V4 shrinking `realloc` proof for `libc_reallocAtom`
(`SYS_mremap` shrink leaf, `mremapShrinkPrefixSpecAt` over `RelocatableSlice`, out-of-place
`malloc+memcpy+free` fallback `blk 34..36`, slotted in-place IB-slack update `blk 40..44`,
`MMAP_SC` same-page & `mremap` `blk 45..53`, `realloc`, `_rdl_realloc`, and `___rust_realloc`)
discharging `RdlReallocShrinkOk` on `mkMallocngIfaceGib2` and `cliMkMallocngGib2` for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.LinkExtReallocShrink

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Entails MachineRegs AbiSpec AbiCallOk Reaches
  CalleeSavedPreserved StackBelow GName VaGranularity
  CodeAtomLoaded RODataAtomLoaded codeAt codeAtomLoaded_word_noReloc
  step_atom_tail_jump26_conseq svc0InstrWord pers_dup
  vmaTokenAt vaSlotsAt vaSlotsAt_add anonRange physMem physMem_add brkOwn protNoneRange
  regsOwn emp emp_sepConj sepConj_emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  ptsTo_nil ptsTo_append ptsTo_uninit_of_full ptsToUninit_add ptsToUninit_zero
  ghostNatMapAuth ghostNatMapFrag ghostNatMap_update
  bupd_intro bupd_mono bupd_frame_r bupd_sepConj
  sepExists_intro sepExists_elim sepExists_mono sepExists_sepConj_left sepExists_sepConj_right
  sepOr_intro_left sepOr_intro_right sepOr_elim sepOr_sepConj_left sepOr_sepConj_right
  sepConj_assoc sepConj_elim_left sepConj_elim_right sepConj_mono sepConj_mono_left sepConj_mono_right
  sepImp_intro pure_sepConj_intro_left pure_sepConj_elim_left)
open AtomSep.ObjLink (LinkPlacement)
open ProofLib.V4 (AllocaId SymId CallConvId VarId Op Val Ty W V4CallSpec
  evalCorePureOp evalBinOp evalUnOp evalCmpPred evalOvfPred
  wpBlockTerm wpFnTerm wpOps envGet envGetList)
open ProofLib.Arm64.V4 (Arm64EnvCtx Arm64CallCfg arm64V4Arch allocaRes readCallConvArgs readCallConvRets
  writeCallConvLocs wpOps_cons_pure_erased wpOps_nil_erased
  wpTerm_br_erased wpTerm_condBr_erased)
open CryptoVerification.SignalSession (Inputs Outcome)
open VerifiedLibraries.MuslRust (ErrnoOwn MuslAllocVmaDepsIfaceAt MuslAllocDepsCtx
  LibcPostInitCtx libcPostInitCtx_need_locks_zero
  mremapAtom syscall_retAtom errno_locationAtom
  syscallRetSpec syscallRetSpec_frameX16 syscallRetSpec_frameX30 syscallErrThreshold
  syscall_ret_sym_full_ok)
open VerifiedLibraries.Mallocng.CcTable (cc1_1 cc3_1 cc1_0 cc4_1 cc2_1
  callConvToCallSig?_cc1_1 callConvToCallSig?_cc3_1 callConvToCallSig?_cc1_0
  callConvToCallSig?_cc4_1)
open VerifiedLibraries.Mallocng.ShallowHelpers (abiCallOk_of_v4_noTpidrWith_rb
  wpOps_store_u8_erased wpOps_store_u64_erased
  wpOps_store_uninit_u8_erased wpOps_store_uninit_u32_erased
  wpOps_cons_call_0_erased wpOps_cons_call_1_erased)
open VerifiedLibraries.Mallocng.ReallocV4 (libc_realloc_l2 libc_realloc_lower_l2
  symMallocImpl symMemcpy symLibcFree symMremap symMallocContext symSizeClasses symDebruijn5048
  ccMallocImpl ccMemcpy ccLibcFree ccMremap)
open VerifiedLibraries.Mallocng (MallocngPlacement MallocngIface MallocngDepsIfaceAt
  HeapStatePred MallocngHeapPAt Gib2IfacePred MallocngBlock
  MallocngCodeRodataCtx MallocngLibcAuxvCtx mkMallocngIfaceGib2
  reallocAtom libc_reallocAtom libc_freeAtom nontrivial_freeAtom
  malloc_contextAtom malloc_lockAtom malloc_replacedAtom malloc_size_classesAtom debruijn32_5048Atom
  mallocNonOomSpec freeBlockBudgetSpec freeBlockVecPrefixSpec freeBlockVecPrefix_ok
  memcpyVecPrefixSpec memcpyVecPrefix_ok_at
  reassemble_heap_and_block_p_at libc_free_block_pq_sym_ok_at inv_groups_wf
  mallocCtxSep metaAreaSep freeMetaNodeSep activeSlotPrefixSep activeSlotOuterPrefixSep
  activeSlotSuffixSep activeSlotSuffixSep_to_uninit activeSlotPrefixSep_expose_ibHdr
  groupMetaOnlySep groupHdrOnlySep slotSep groupTailSepAt groupSepAt groupSepAt_replace_slot
  mallocCtxSep_set_group sepList sepList_set maxHeapPhysInit
  RelocatableSlice mmapPrefixAt mmapOldSuffixAt bupd_left_mr bupd_both_mr
  bvInsertBits_packMetaFlags_pages neg32_sxtw_mremap ibHeaderBytes0_split ubfiz32_mremap_le4
  groupHdr_pull_activeByte mmapSame_collapse_uninit page_align_4115 pageAlignUp_mul_4096
  nat_le_sum_of_mem
  v4SpecOfAbiSpec1 v4SpecOfAbiSpec0 fnSpecAt_v4SpecOfAbiSpec1 fnSpecAt_v4SpecOfAbiSpec0
  wpBlockTerm_step_v4 argAt_zero_v4 argAt_succ_v4
  envGet_zero_v4 envGet_succ_v4 envGetList_nil_v4 envGetList_cons_v4 val_asInt_self_v4
  realloc_packMetaFlags_and_hi52 realloc_packMetaFlags_lo16_and_fc0_32
  realloc_and_page_mask add_sub_cancel_left64 sub5_add1_eq_sub4 sub_add1_add_sub6_eq_sub5
  neg32_sxtw_add ibHeaderBytes_split_b3 ibHdrByte_and1f_zext32
  wpOps_pure_eval realloc_wpTerm_condBr_true realloc_wpTerm_condBr_false realloc_wpTerm_br_eq
  wpBlockTerm_step_erased_env wpOps_load_w8_keep wpOps_load_w64_keep
  realloc_val_asBool_bool val_as64_int64
  wp_realloc_entry_to_21_p_at wp_realloc_slack_21_to_28_at wp_realloc_sizeToClass_29_to_33
  wpOps_store_uninit_w8_bupd wpOps_store_w64_bupd wp_realloc_epilogue_36_gen)
open VerifiedLibraries.Mallocng.Pure (MallocngState MallocngStateInv GroupDesc GroupWf BlockInfo
  encodeBlockInfo MAX_MALLOC_REQ MMAP_SC MMAP_THRESHOLD PURE_MMAP_MIN_ADDR PURE_USER_VA_LIMIT
  MAX_HEAP_PHYS_INIT mallocPhysCost mallocSlotsCost freePhysRefund reallocPhysCost reallocSlotsCost
  realloc_fallback_budget_bounds realloc_mremap_budget_bounds reallocSlotFacts_of_userAlloc
  inPlaceResizeState inPlaceResize_inv mremapResizeGroup mremapResizeState mremapResize_inv
  mmapAllocPageBytes mmapAllocPageBytes_mod_page mmapAllocPageBytes_ge mmapAllocPageBytes_slack_lt_page
  groupStride_mmap packMetaFlags ibHeaderBytes ibHdrByte ibHdrTag5 eraseAt)
open VerifiedLibraries.RustStd (rdlReallocSym rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom
  rdlReallocCtx rust_alloc_shim_tail_jump26_sym_ok)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6a (
  rdlReallocShrinkBudgetSpec RdlReallocShrinkOk
)
open LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a (
  abiCallOk_frame_conseq mallocngWithFrame
)
open LibsignalBinary.Proofs.Cli.MainExecStartup1 (CliStartupPlacement cliMuslAllocDepsGib2_ctx)
open LibsignalBinary.Proofs.Cli.MainExecStartup (
  cliShaHwStorageInv cliMkMallocngGib2RawOnExit cliMkMallocngGib2OnExit
  cliMkMallocngGib2Raw cliMkMallocngGib2
)
open LibsignalBinary.Proofs.Cli.SmallDeserPool0 (gib2IfacePred_slot_bound gib2IfacePred_free)

attribute [local simp] syscallRetSpec_frameX16 syscallRetSpec_frameX30

/-! ## 1. Shared Local Helpers & `SYS_mremap` Shrinking VMA Leaf -/

private theorem take_append_of_le {α : Type} {xs ys : List α} {n : Nat} (hle : xs.length ≤ n) :
    (xs ++ ys).take n = xs ++ ys.take (n - xs.length) := by
  induction xs generalizing n with
  | nil => simp
  | cons x xs ih =>
    cases n with
    | zero => simp at hle
    | succ k =>
      simp only [List.cons_append, List.take_succ_cons, List.length_cons] at hle ⊢
      rw [ih (by omega), Nat.succ_sub_succ]

private theorem length_take_of_le {α : Type} {xs : List α} {n : Nat} (hle : n ≤ xs.length) :
    (xs.take n).length = n := by rw [List.length_take]; omega

/-- Shrinking `mremap(oldAddr, oldLen, newLen, MREMAP_MAYMOVE = 1)` (`stackNeed := 144`) over
`vmaTokenAt vg`. -/
@[expose] def mremapShrinkVmaSpecAt (vg : VaGranularity) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 144
  pre := fun rb =>
    let oldPg := Arm64.pageAlignUp rb.x1.toNat
    let newPg := Arm64.pageAlignUp rb.x2.toNat
    ⌜rb.x0.toNat % PAGE_SIZE = 0 ∧ 0 < rb.x1.toNat ∧ 0 < rb.x2.toNat ∧
      newPg ≤ oldPg ∧ newPg ≤ vg.slotBytes ∧ rb.x0.toNat + oldPg ≤ USER_VA_LIMIT ∧
      bs.length ≤ oldPg ∧ rb.x3.truncate 32 = 1#32⌝ ∗
    ptsTo rb.x0 .full bs ∗
    ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldPg - bs.length) ∗
    anonRange rb.x0 oldPg ∗ vmaTokenAt vg rb.x0 oldPg ∗ vaSlotsAt vg 2 ∗ ErrnoOwn
  post := fun rb rb' =>
    let oldPg := Arm64.pageAlignUp rb.x1.toNat
    let newPg := Arm64.pageAlignUp rb.x2.toNat
    ErrnoOwn ∗
    ((⌜rb'.x0 ≠ -1#64 ∧ MMAP_MIN_ADDR ≤ rb'.x0.toNat ∧
        rb'.x0.toNat % PAGE_SIZE = 0 ∧ rb'.x0.toNat + newPg ≤ USER_VA_LIMIT⌝ ∗
      ptsTo rb'.x0 .full (bs.take newPg) ∗
      ptsToUninit (rb'.x0 + BitVec.ofNat 64 (bs.take newPg).length)
        (newPg - (bs.take newPg).length) ∗
      anonRange rb'.x0 newPg ∗ vmaTokenAt vg rb'.x0 newPg ∗
      physMem (oldPg - newPg) ∗ vaSlotsAt vg 2) ∨ₛ
     (⌜rb'.x0 = -1#64⌝ ∗
      ptsTo rb.x0 .full bs ∗
      ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldPg - bs.length) ∗
      anonRange rb.x0 oldPg ∗ vmaTokenAt vg rb.x0 oldPg ∗ vaSlotsAt vg 2))

private #derive_abi_frames mremapShrinkVmaSpecAt

set_option maxRecDepth 8000 in
private theorem mremap_shrink_vma_at_sym_ok (vg : VaGranularity) {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (bs : List (BitVec 8))
    (hsym : pl.symAddr "mremap" = pl.atomAddr mremapAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hsym_errno : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id)
    (hven_ret : pl.veneerAt mremapAtom.id 0x34 = none)
    (hven_errno : pl.veneerAt syscall_retAtom.id 0x24 = none) :
    AbiCallOk onExit (pl.symAddr "mremap")
      (CodeAtomLoaded mremapAtom pl ∗
        (CodeAtomLoaded syscall_retAtom pl ∗ CodeAtomLoaded errno_locationAtom pl))
      (mremapShrinkVmaSpecAt vg bs) := by
  rw [hsym]
  have hret := AbiCallOk.mono_ctx (sepConj_elim_right (CodeAtomLoaded mremapAtom pl) _)
    (syscall_ret_sym_full_ok (onExit := onExit) (pl := pl) hsym_ret hsym_errno hven_errno)
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [mremapShrinkVmaSpecAt]
  sym_open_inv as ⟨hpg, hold_pos, hnew_pos, hshrink, hnew_slot, hold_lim, hbs_le, hflags32⟩
  let oldPg := Arm64.pageAlignUp rb.x1.toNat
  let newPg := Arm64.pageAlignUp rb.x2.toNat
  sym_stack_alloc 112; sym_steps 4; rw [hflags32]; sym_steps 3
  sym_branch hcond
  · exfalso; simp only [decide_eq_true_eq] at hcond
    have hvg : vg.slotBytes ≤ 2 ^ 36 := by cases vg <;> decide
    have hx_le : rb.x2.toNat ≤ Arm64.pageAlignUp rb.x2.toNat := by unfold Arm64.pageAlignUp PAGE_SIZE; omega
    have hlt := BitVec.lt_def.mp hcond; change 0x7ffffffffffffffe < rb.x2.toNat at hlt; omega
  sym_steps; sym_bind_regs rSvc
  have hw0 := codeAtomLoaded_word_noReloc (atom := mremapAtom) (pl := pl)
    (off := 0x30) (by decide) (by decide) (by decide) (by decide)
  have hsvc_code : CodeAtomLoaded mremapAtom pl ⊢
      codeAt (pl.atomAddr mremapAtom.id + BitVec.ofNat 64 0x30) (Arm64.leBytes32 svc0InstrWord) := by
    rw [← (by decide : Arm64.word32OfBytesLE mremapAtom.bytes 0x30 = svc0InstrWord)]
    exact Entails.trans hw0 (sepConj_elim_right _ _)
  refine Reaches.assert_pure
    (Entails.trans (sepConj_elim_left _ _) (Entails.trans hw0 (sepConj_elim_left _ _)))
    fun halign => ?_
  have hstep := AtomSep.Reaches.step_sys_mremap_maymove_shrink_vma_at (onExit := onExit) (bs := bs) vg halign
    (show rSvc.x8 = SYS_MREMAP from rfl) (by dsimp only [rSvc]; decide)
    hpg hold_pos hnew_pos hshrink hnew_slot hold_lim hbs_le
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (Reaches.step_code_in_ctx hsvc_code hstep ?_)
  refine Reaches.or_in_ctx ?_ ?_
  · refine Reaches.exists_in_ctx fun newBase => Reaches.pure_in_ctx fun ⟨hmin, hnew_pg, hnew_lim⟩ => ?_
    dsimp only [rSvc]; rw [BitVec.add_assoc]
    have ⟨hlt_err0, _, hne_neg1⟩ := VerifiedLibraries.MuslRust.Pure.user_va_mmap_facts hmin
      (Nat.le_trans (Nat.le_add_right _ _) hnew_lim)
    have hlt_err : newBase < syscallErrThreshold := hlt_err0
    have hne_m1 : newBase ≠ -1#64 := fun hx => hne_neg1 (by subst hx; decide)
    refine Reaches.mono_pre (by sep_perm) ?_
    sym_call hret
    apply Reaches.assert_pure
      (φ := rb_ret.x0 = if newBase < syscallErrThreshold then newBase else -1#64) (by sep_frame)
    intro hx0_ret; simp only [hlt_err, ↓reduceIte] at hx0_ret; rw [hx0_ret]
    sym_steps; sym_stack_free
    refine Reaches.mono_post (fun _ => sepConj_mono_right _ (AtomSep.sepExists_mono fun _ =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right ErrnoOwn (sepOr_intro_left _ _)))))) ?_
    sym_ret
  · refine Reaches.exists_in_ctx fun errRet => Reaches.pure_in_ctx fun herr => ?_
    dsimp only [rSvc]; rw [BitVec.add_assoc]
    have hnot_lt : ¬ (errRet < syscallErrThreshold) := by rcases herr with rfl | rfl <;> decide
    refine Reaches.mono_pre (by sep_perm) ?_
    sym_call hret
    apply Reaches.assert_pure
      (φ := rb_ret.x0 = if errRet < syscallErrThreshold then errRet else -1#64) (by sep_frame)
    intro hx0_ret; simp only [hnot_lt, ↓reduceIte] at hx0_ret; rw [hx0_ret]
    sym_steps; sym_stack_free
    refine Reaches.mono_post (fun _ => sepConj_mono_right _ (AtomSep.sepExists_mono fun _ =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right ErrnoOwn (sepOr_intro_right _ _)))))) ?_
    sym_ret

/-! ## 2. `reallocShrinkSpec`, V4 Local Tactics, & `mremapShrinkPrefixSpecAt` -/

/-- AAPCS64 contract for shrinking `realloc(oldPtr, bs.length)` (`0 < bs.length < oldReq`). -/
@[expose] def reallocShrinkSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (oldPtr : BitVec 64)
    (bs : List (BitVec 8)) (oldReq physAvail slotsAvail stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = oldPtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧
      oldPtr ≠ 0#64 ∧ 0 < bs.length ∧ bs.length < oldReq ∧
      bs.length ≤ MAX_MALLOC_REQ ∧ reallocPhysCost bs.length ≤ physAvail ∧
      reallocSlotsCost bs.length ≤ slotsAvail⌝ ∗
    ptsTo oldPtr .full bs ∗ ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
    block oldPtr oldReq ∗ heap physAvail slotsAvail
  post := (rdlReallocShrinkBudgetSpec heap block oldPtr bs oldReq physAvail slotsAvail stackNeed).post

private #derive_abi_frames reallocShrinkSpec

private def reallocShrinkV4Post (vg : VaGranularity) (P : HeapStatePred) (γ : GName)
    (pl : LinkPlacement) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (rets : List Val) : SepProp :=
  ∃ₛ (retPtr : BitVec 64) (pa sa : Nat),
    ⌜rets = [.int .w64 retPtr] ∧
      retPtr ≠ 0#64 ∧ retPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      physAvail - reallocPhysCost bs.length ≤ pa ∧
      slotsAvail - reallocSlotsCost bs.length ≤ sa⌝ ∗
    ptsTo retPtr .full bs ∗
    MallocngBlock γ retPtr bs.length ∗
    MallocngHeapPAt vg P γ pl pa sa

private theorem wpOps_call_erased_0 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {sym : SymId} {cc : CallConvId} {argVars : List VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {spec : V4CallSpec SepProp} {P F postBody : SepProp}
    (hCall : envCtx.calls sym cc spec)
    (hPre : P ⊢ spec.pre (envGetList env argVars) ∗ F)
    (hPost : spec.post (envGetList env argVars) [] ⊢ postBody)
    (hPostOther : ∀ r rs, spec.post (envGetList env argVars) (r :: rs) ⊢ ⌜False⌝)
    (hCont : (postBody ∗ F) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.call sym cc argVars :: rest) env k :=
  Entails.trans hPre (wpOps_cons_call_0_erased hCall hPost
    (fun r hr => by cases r with | nil => exact absurd rfl hr | cons x xs => exact hPostOther x xs)
    hCont)

private theorem wpOps_call_erased_1 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {sym : SymId} {cc : CallConvId} {argVars : List VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {spec : V4CallSpec SepProp} {P F : SepProp}
    {postBody : BitVec 64 → SepProp}
    (hCall : envCtx.calls sym cc spec)
    (hPre : P ⊢ spec.pre (envGetList env argVars) ∗ F)
    (hPost : ∀ r : BitVec 64, spec.post (envGetList env argVars) [.int .w64 r] ⊢ postBody r)
    (hPostOther : ∀ retVals, (∀ r : BitVec 64, retVals ≠ [.int .w64 r]) →
      spec.post (envGetList env argVars) retVals ⊢ ⌜False⌝)
    (hCont : ∀ r : BitVec 64, (postBody r ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w64 r :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.call sym cc argVars :: rest) env k :=
  Entails.trans hPre (wpOps_cons_call_1_erased hCall hPost hPostOther hCont)

private theorem abiCallOk_with_pers_pre_loc {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx P : SepProp} [SepPersistent ctx]
    {spec : AbiSpec} (hP : ctx ⊢ P)
    (hok : AbiCallOk onExit entry ctx
      { stackNeed := spec.stackNeed, pre := fun rb => P ∗ spec.pre rb, post := spec.post }) :
    AbiCallOk onExit entry ctx spec := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  refine Reaches.mono_pre ?_ (hok rb spec.stackNeed hsp (Nat.le_refl _))
  dsimp only
  refine Entails.trans (sepConj_mono_left _ (Entails.of_eq (pers_dup ctx))) ?_
  refine Entails.trans (sepConj_mono_left _ (sepConj_mono_right _ hP)) (by sep_frame)

private theorem select_bool_reduce (c a b : Bool) :
    (if (if (Val.bool c).asBool = true then Val.bool a else Val.bool b).ty = Ty.bool then
      if (Val.bool c).asBool = true then Val.bool a else Val.bool b
    else Val.default Ty.bool) = Val.bool (if c then a else b) := by
  cases c <;> simp [Val.asBool, Val.ty]

private theorem val_asInt_w32_self (v : BitVec 32) : (Val.int .w32 v).asInt .w32 = v := rfl
private theorem val_asInt_w8_self (v : BitVec 8) : (Val.int .w8 v).asInt .w8 = v := rfl

private theorem trunc32_ofNat64 (n : Nat) :
    BitVec.truncate W.w32.bits (BitVec.ofNat 64 n) = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  change (BitVec.ofNat 64 n).toNat % 2 ^ 32 = (BitVec.ofNat 32 n).toNat
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd n (by decide : 2 ^ 32 ∣ 2 ^ 64)]

private theorem zext32_ofNat64 {n : Nat} (hn : n < 2 ^ 32) :
    BitVec.zeroExtend W.w64.bits (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.zeroExtend, BitVec.toNat_setWidth, W.bits]
  omega

private theorem add_neg3_64 (a : BitVec 64) : a + 0xfffffffffffffffd#64 = a - 3#64 := by bv_omega
private theorem add_neg4_64 (a : BitVec 64) : a + 0xfffffffffffffffc#64 = a - 4#64 := by bv_omega
private theorem add_neg5_64 (a : BitVec 64) : a + 0xfffffffffffffffb#64 = a - 5#64 := by bv_omega
private theorem bv32_add_sub_cancel_l (a b : BitVec 32) : (a + b) - a = b := by bv_omega
private theorem bv32_eq_zero_of_add_eq (a b : BitVec 32) (h : a + b = a) : b = 0#32 := by bv_omega

private theorem lshr64_12_ofNat {n : Nat} (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n >>> ((12#64 : BitVec 64).toNat % W.w64.bits) = BitVec.ofNat 64 (n / 4096) := by
  apply BitVec.eq_of_toNat_eq
  have hm : (12#64 : BitVec 64).toNat % W.w64.bits = 12 := by decide
  rw [hm, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega : n / 4096 < 2 ^ 64),
    Nat.shiftRight_eq_div_pow]

private theorem shl32_5_mod (v : BitVec 32) :
    v <<< ((5#32 : BitVec 32).toNat % W.w32.bits) = v <<< 5 := by
  have hm : (5#32 : BitVec 32).toNat % W.w32.bits = 5 := by decide
  rw [hm]

private theorem ibHdrByte_le4_v4 {idx s : Nat} (hidx : idx < 32) (hs1 : 1 ≤ s) (hs4 : s ≤ 4) :
    BitVec.truncate W.w8.bits
      (BitVec.zeroExtend W.w64.bits
        ((BitVec.ofNat 32 idx +
          (BitVec.truncate W.w32.bits (BitVec.ofNat 64 s) <<< ((5#32 : BitVec 32).toNat % W.w32.bits))) &&&
          0xff#32)) =
    ibHdrByte idx s := by
  have hm5 : (5#32 : BitVec 32).toNat % W.w32.bits = 5 := by
    change (5#32 : BitVec 32).toNat % 32 = 5; decide
  rw [trunc32_ofNat64 s, hm5]
  have hsh : BitVec.ofNat 32 s <<< 5 = BitVec.ofNat 32 (32 * s) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega
  rw [hsh]
  have hadd : BitVec.ofNat 32 idx + BitVec.ofNat 32 (32 * s) = BitVec.ofNat 32 (idx + 32 * s) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add]
  rw [hadd]
  have hand : BitVec.ofNat 32 (idx + 32 * s) &&& 0xff#32 = BitVec.ofNat 32 (idx + 32 * s) := by
    apply BitVec.eq_of_toNat_eq
    change (BitVec.ofNat 32 (idx + 32 * s)).toNat &&& (2 ^ 8 - 1) = (BitVec.ofNat 32 (idx + 32 * s)).toNat
    rw [Nat.and_two_pow_sub_one_eq_mod]
    simp; omega
  rw [hand, zext32_ofNat64 (by omega : idx + 32 * s < 2 ^ 32)]
  unfold ibHdrByte ibHdrTag5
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
    ibHdrByte idx s := by
  have hsub : ((BitVec.ofNat 32 idx - 0x60#32) &&& 0xff#32) = BitVec.ofNat 32 (idx + 160) := by
    have hfin : ∀ a : Fin 32,
        ((BitVec.ofNat 32 a.val - 0x60#32) &&& 0xff#32) = BitVec.ofNat 32 (a.val + 160) := by
      intro a; apply BitVec.eq_of_toNat_eq
      change ((BitVec.ofNat 32 a.val - 0x60#32).toNat &&& (2 ^ 8 - 1)) = (BitVec.ofNat 32 (a.val + 160)).toNat
      rw [Nat.and_two_pow_sub_one_eq_mod]
      have ha := a.isLt
      simp [BitVec.toNat_sub]; omega
    exact hfin ⟨idx, hidx⟩
  rw [hsub, zext32_ofNat64 (by omega : idx + 160 < 2 ^ 32)]
  unfold ibHdrByte ibHdrTag5
  simp only [beq_false_of_ne (by omega : s ≠ 0), show ¬(s ≤ 4) by omega,
    Bool.false_eq_true, ↓reduceIte, Nat.mod_eq_of_lt hidx]
  have hor : (idx ||| (5 <<< 5)) = idx + 160 := by
    have : ∀ a : Fin 32, (a.val ||| (5 <<< 5)) = a.val + 160 := by decide
    exact this ⟨idx, hidx⟩
  rw [hor]; change BitVec.truncate 8 (BitVec.ofNat 64 (idx + 160)) = BitVec.ofNat 8 (idx + 160)
  apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]

private theorem eval_mremap_blk45_cond {sc newReq : Nat} (hnew_max : newReq ≤ MAX_MALLOC_REQ)
    (hsc_cases : sc < 48 ∨ sc = MMAP_SC) :
    let c_sc := (0x2f#32 : BitVec 32).ult (BitVec.truncate W.w32.bits (BitVec.ofNat 64 sc))
    let c_eq := (BitVec.ofNat 64 newReq == 131051#64)
    let c_uge := (131051#64 : BitVec 64).ule (BitVec.ofNat 64 newReq)
    ((if c_sc = true then c_uge else false) && !(if c_sc = true then c_eq else false)) =
      decide (sc = MMAP_SC ∧ MMAP_THRESHOLD ≤ newReq) := by
  dsimp only
  have hmax_lt : MAX_MALLOC_REQ < 2 ^ 64 := by decide
  rw [trunc32_ofNat64 sc]
  have hlt_sc : (0x2f#32 : BitVec 32).ult (BitVec.ofNat 32 sc) = decide (sc = MMAP_SC) := by
    rcases hsc_cases with h48 | h63
    · have hne : sc ≠ MMAP_SC := by unfold MMAP_SC; omega
      rw [decide_eq_false hne]
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : sc < 2 ^ 32)]
      exact decide_eq_false (by omega)
    · rw [h63]; decide
  rw [hlt_sc]
  by_cases h63 : sc = MMAP_SC
  · simp only [h63, decide_true, ↓reduceIte]
    have hthr : MMAP_THRESHOLD = 131052 := rfl
    have heq : (BitVec.ofNat 64 newReq == 131051#64) = decide (newReq = 131051) := by
      cases h : decide (newReq = 131051)
      · rw [beq_eq_false_iff_ne]; intro hb
        have htn := congrArg BitVec.toNat hb
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at htn
        exact (decide_eq_false_iff_not.mp h) htn
      · rw [decide_eq_true_iff.mp h]; exact beq_self_eq_true _
    have huge : (131051#64 : BitVec 64).ule (BitVec.ofNat 64 newReq) = decide (131051 ≤ newReq) := by
      simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : newReq < 2 ^ 64)]
    rw [heq, huge, hthr]
    by_cases h1 : 131052 ≤ newReq
    · have h2 : 131051 ≤ newReq := by omega
      have h3 : newReq ≠ 131051 := by omega
      simp [h1, h2, h3]
    · by_cases h2 : newReq = 131051
      · simp [h2]
      · have h3 : ¬(131051 ≤ newReq) := by omega
        simp [h1, h3]
  · simp [h63]

private theorem blk45_cond_eval {sc newReq : Nat} (hnew_max : newReq ≤ MAX_MALLOC_REQ)
    (hsc_cases : sc < 48 ∨ sc = MMAP_SC) :
    let c_sc := (0x2f#32 : BitVec 32).ult (BitVec.truncate W.w32.bits (BitVec.ofNat 64 sc))
    let c_eq := (BitVec.ofNat 64 newReq == 131051#64)
    let c_uge := (131051#64 : BitVec 64).ule (BitVec.ofNat 64 newReq)
    ((if (if (Val.bool c_sc).asBool = true then Val.bool c_uge else Val.bool false).ty = Ty.bool then
        if (Val.bool c_sc).asBool = true then Val.bool c_uge else Val.bool false
      else Val.default Ty.bool).asBool &&
     (Val.bool !(if (if (Val.bool c_sc).asBool = true then Val.bool c_eq else Val.bool false).ty = Ty.bool then
        if (Val.bool c_sc).asBool = true then Val.bool c_eq else Val.bool false
      else Val.default Ty.bool).asBool).asBool) =
    decide (sc = MMAP_SC ∧ MMAP_THRESHOLD ≤ newReq) := by
  dsimp only
  rw [select_bool_reduce, select_bool_reduce, realloc_val_asBool_bool,
    realloc_val_asBool_bool, realloc_val_asBool_bool]
  exact eval_mremap_blk45_cond hnew_max hsc_cases

private theorem packMetaFlags_lo16_and_fc0_ne_false {lastIdx mapPages : Nat} {freeable : Bool} :
    ((BitVec.truncate W.w32.bits
        (BitVec.zeroExtend 64
          ((packMetaFlags lastIdx freeable MMAP_SC mapPages).extractLsb' 0 16)) &&&
      0xfc0#32) != 0xfc0#32) = false := by
  have heq : BitVec.truncate W.w32.bits
      (BitVec.zeroExtend 64
        ((packMetaFlags lastIdx freeable MMAP_SC mapPages).extractLsb' 0 16)) &&&
      0xfc0#32 = 0xfc0#32 :=
    realloc_packMetaFlags_lo16_and_fc0_32 (lastIdx := lastIdx) (mapPages := mapPages) (freeable := freeable)
  rw [heq]; rfl

private theorem mremap_ibHdrByte_eq_tag {newRemSlack : Nat} {tag : BitVec 32}
    (htag : BitVec.truncate 8 tag = ibHdrByte 0 newRemSlack) :
    BitVec.truncate W.w8.bits (tag + 0#32) = ibHdrByte 0 newRemSlack := by
  rw [BitVec.add_zero]; exact htag

private theorem mremap_tag0_tr8 :
    BitVec.truncate 8 (BitVec.truncate W.w32.bits 0#64) = ibHdrByte 0 0 := by
  unfold ibHdrByte ibHdrTag5; decide

private theorem mremap_tag_ge5_tr8 {newRemSlack : Nat} (hge5 : 5 ≤ newRemSlack) :
    BitVec.truncate 8 (BitVec.truncate W.w32.bits 0xa0#64) = ibHdrByte 0 newRemSlack := by
  unfold ibHdrByte ibHdrTag5
  simp only [beq_false_of_ne (by omega : newRemSlack ≠ 0), show ¬(newRemSlack ≤ 4) by omega,
    Bool.false_eq_true, ↓reduceIte]
  decide

private theorem mremap_tag_le4_tr8 {newRemSlack : Nat} (hpos : 1 ≤ newRemSlack) (hle4 : newRemSlack ≤ 4) :
    BitVec.truncate 8
      (BitVec.truncate W.w32.bits
        (BitVec.zeroExtend W.w64.bits ((BitVec.ofNat 32 newRemSlack &&& 7#32) <<< 5))) =
    ibHdrByte 0 newRemSlack := by
  have h1 := ubfiz32_mremap_le4 hpos hle4
  rw [trunc32_ofNat64 newRemSlack, shl32_5_mod, BitVec.add_zero] at h1
  exact h1

private theorem neg1_add1_eq_zero : (-1#64 : BitVec 64) + 1#64 = 0#64 := by bv_omega

private theorem add1_eq_zero_iff_neg1 (a : BitVec 64) : (a + 1#64 == 0#64) = (a == -1#64) := by
  cases h : (a == -1#64)
  · rw [beq_eq_false_iff_ne] at h ⊢; intro h0; apply h; bv_omega
  · rw [beq_iff_eq] at h; rw [h, neg1_add1_eq_zero]; rfl

private theorem sle32_4_ofNat {n : Nat} (hn : n < 4096) :
    (BitVec.ofNat 32 n).sle 4#32 = decide (n ≤ 4) := by
  rw [BitVec.sle_eq_decide]
  have htoInt : (BitVec.ofNat 32 n).toInt = ((n : Nat) : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]; simp; omega
  rw [htoInt]
  change decide (((n : Nat) : Int) ≤ 4) = decide (n ≤ 4)
  by_cases h : n ≤ 4 <;> simp [h]

local macro "v4_pure1" : tactic =>
  `(tactic| (
    apply wpOps_pure_eval
    focus (
      simp (config := { failIfUnchanged := false }) only
        [evalCorePureOp, evalBinOp, evalUnOp, evalCmpPred, evalOvfPred,
         ProofLib.V4.L2.cmpPredInvert, ProofLib.V4.L2.Fact.resolveAlias_nil,
         List.reverse, List.reverseAux,
         envGetList_cons_v4, envGetList_nil_v4, envGet_zero_v4, envGet_succ_v4,
         argAt_zero_v4, argAt_succ_v4,
         val_asInt_self_v4, val_asInt_w32_self, val_asInt_w8_self]
      simp (config := { failIfUnchanged := false }) only [select_bool_reduce]
      simp (config := { failIfUnchanged := false }) only [realloc_val_asBool_bool, val_asInt_self_v4]
      rfl)))

local macro "v4_pures" : tactic => `(tactic| repeat v4_pure1)

local macro "v4_rev" : tactic =>
  `(tactic| (simp (config := { failIfUnchanged := false }) only [List.reverse, List.reverseAux]; rfl))

local macro "v4_args_norm" : tactic =>
  `(tactic| simp (config := { failIfUnchanged := false }) only
      [List.reverse, List.reverseAux, envGetList_cons_v4, envGetList_nil_v4, envGet_zero_v4, envGet_succ_v4])

local macro "v4_args" : tactic => `(tactic| (v4_args_norm; rfl))

local macro "v4_cond" : tactic =>
  `(tactic| (simp (config := { failIfUnchanged := false }) only [envGet_zero_v4, envGet_succ_v4]; rw [realloc_val_asBool_bool]))

private theorem relocatable_emp {onExit : ProcessOutcome → Prop} :
    RelocatableSlice onExit (fun _ => emp) 0 := by
  constructor; intro pc R post base _ hk
  have hnil : ∀ b : BitVec 64, ptsTo b .full ([] : List (BitVec 8)) = emp := fun b => ptsTo_nil b .full
  rw [← hnil base]
  exact hk [] rfl fun b' _ => by rw [hnil b']; exact bupd_intro emp

private theorem relocatable_ptsTo {onExit : ProcessOutcome → Prop} (bs0 : List (BitVec 8)) :
    RelocatableSlice onExit (fun b => ptsTo b .full bs0) bs0.length := by
  constructor; intro pc R post base _ hk
  exact hk bs0 rfl fun _ _ => bupd_intro _

private theorem relocatable_uninit {onExit : ProcessOutcome → Prop} (n : Nat) :
    RelocatableSlice onExit (fun b => ptsToUninit b n) n := by
  constructor; intro pc R post base _ hk
  exact AtomSep.Reaches.materialize_uninit base n fun bs hbs =>
    hk bs hbs fun b' _ => hbs ▸ ptsTo_uninit_of_full b' bs

private theorem relocatable_congr {onExit : ProcessOutcome → Prop}
    {P Q : BitVec 64 → SepProp} {len : Nat}
    (hP : RelocatableSlice onExit P len)
    (heq : ∀ b : BitVec 64, b.toNat + len ≤ 2 ^ 64 → P b = Q b) :
    RelocatableSlice onExit Q len := by
  constructor; intro pc R post base hbase hk
  rw [← heq base hbase]
  exact hP.run base hbase fun bs hbs hrec =>
    hk bs hbs fun b' hb' => heq b' hb' ▸ hrec b' hb'

private theorem relocatable_append {onExit : ProcessOutcome → Prop}
    {P1 P2 : BitVec 64 → SepProp} {n1 n2 : Nat}
    (h1 : RelocatableSlice onExit P1 n1) (h2 : RelocatableSlice onExit P2 n2) :
    RelocatableSlice onExit (fun b => P1 b ∗ P2 (b + BitVec.ofNat 64 n1)) (n1 + n2) := by
  constructor; intro pc R post base hbase hk
  have hb1 : base.toNat + n1 ≤ 2 ^ 64 := by omega
  have hb2 : (base + BitVec.ofNat 64 n1).toNat + n2 ≤ 2 ^ 64 := by
    by_cases hn2 : n2 = 0
    · subst hn2; have := (base + BitVec.ofNat 64 n1).isLt; omega
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n1 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : base.toNat + n1 < 2 ^ 64)]; omega
  refine Reaches.mono_pre (show (P1 base ∗ P2 (base + BitVec.ofNat 64 n1)) ∗ R ⊢
    P1 base ∗ (P2 (base + BitVec.ofNat 64 n1) ∗ R) by sep_frame) ?_
  refine h1.run base hb1 fun bs1 hbs1 hrec1 => ?_
  refine Reaches.mono_pre (show ptsTo base .full bs1 ∗ (P2 (base + BitVec.ofNat 64 n1) ∗ R) ⊢
    P2 (base + BitVec.ofNat 64 n1) ∗ (ptsTo base .full bs1 ∗ R) by sep_frame) ?_
  refine h2.run (base + BitVec.ofNat 64 n1) hb2 fun bs2 hbs2 hrec2 => ?_
  have hap : bs1.length + bs2.length ≤ 2 ^ 64 := by omega
  have hjoin : ptsTo (base + BitVec.ofNat 64 n1) .full bs2 ∗ (ptsTo base .full bs1 ∗ R) ⊢
      ptsTo base .full (bs1 ++ bs2) ∗ R := by
    rw [ptsTo_append hap, hbs1]; sep_frame
  refine Reaches.mono_pre hjoin (hk (bs1 ++ bs2) (by simp [hbs1, hbs2]) fun b' hb' => ?_)
  have hb'1 : b'.toNat + n1 ≤ 2 ^ 64 := by omega
  have hb'2 : (b' + BitVec.ofNat 64 n1).toNat + n2 ≤ 2 ^ 64 := by
    by_cases hn2 : n2 = 0
    · subst hn2; have := (b' + BitVec.ofNat 64 n1).isLt; omega
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n1 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : b'.toNat + n1 < 2 ^ 64)]; omega
  rw [ptsTo_append hap, hbs1]
  exact bupd_both_mr (hrec1 b' hb'1) (hrec2 (b' + BitVec.ofNat 64 n1) hb'2)

private theorem relocatable_mmapPrefixAt {onExit : ProcessOutcome → Prop}
    (metaAddr : BitVec 64) (activeByte : BitVec 8) (remSlack off : Nat) (bs : List (BitVec 8)) :
    RelocatableSlice onExit (mmapPrefixAt metaAddr activeByte remSlack off bs)
      (16 + 16 * off + bs.length) := by
  have hhdr : RelocatableSlice onExit
      (fun b => ptsToU64 b .full metaAddr ∗ ptsTo (b + 8#64) .full [activeByte] ∗
        ptsToUninit (b + 9#64) 3) 12 := by
    refine relocatable_congr
      (relocatable_append (relocatable_append (relocatable_ptsTo (leBytes64 metaAddr))
        (relocatable_ptsTo [activeByte])) (relocatable_uninit 3)) fun b _ => ?_
    dsimp only [ptsToU64, leBytes64, List.length]
    have h81 : (8#64 : BitVec 64) + 1#64 = 9#64 := rfl
    change (ptsTo b .full (leBytes64 metaAddr) ∗ ptsTo (b + 8#64) .full [activeByte]) ∗
      ptsToUninit (b + (8#64 + 1#64)) 3 = _
    rw [h81]; exact Entails.antisymm (by sep_frame) (by sep_frame)
  have houter : RelocatableSlice onExit (fun b12 => activeSlotOuterPrefixSep (b12 + 4#64) off)
      (16 * off) := by
    by_cases hoff0 : off = 0
    · subst hoff0
      refine relocatable_congr relocatable_emp fun b12 _ => ?_
      unfold activeSlotOuterPrefixSep; simp
    · have hlen4 : ([0#8, 0xe0#8] ++ leBytes16 (BitVec.ofNat 16 off)).length = 4 := by simp [leBytes16]
      have h1 : RelocatableSlice onExit
          (fun b12 => ptsTo b12 .full ([0#8, 0xe0#8] ++ leBytes16 (BitVec.ofNat 16 off)) ∗
            ptsToUninit (b12 + 4#64) (16 * off - 4)) (4 + (16 * off - 4)) := by
        have := relocatable_append (onExit := onExit)
          (relocatable_ptsTo ([0#8, 0xe0#8] ++ leBytes16 (BitVec.ofNat 16 off)))
          (relocatable_uninit (16 * off - 4))
        simpa only [hlen4] using this
      rw [show 16 * off = 4 + (16 * off - 4) by omega]
      refine relocatable_congr h1 fun b12 _ => ?_
      unfold activeSlotOuterPrefixSep
      simp only [beq_false_of_ne hoff0, Bool.false_eq_true, ↓reduceIte]
      have : (b12 + 4#64) - 4#64 = b12 := by bv_omega
      rw [this]
  have hib : RelocatableSlice onExit
      (fun bIb => ptsTo bIb .full (ibHeaderBytes 0 remSlack off) ∗
        ptsTo (bIb + 4#64) .full bs) (4 + bs.length) := by
    have hlen_ib : (ibHeaderBytes 0 remSlack off).length = 4 := by
      unfold ibHeaderBytes; simp [leBytes16]
    have := relocatable_append (onExit := onExit)
      (relocatable_ptsTo (ibHeaderBytes 0 remSlack off))
      (relocatable_ptsTo bs)
    simpa only [hlen_ib] using this
  have htot := relocatable_append (relocatable_append hhdr houter) hib
  rw [show 16 + 16 * off + bs.length = (12 + 16 * off) + (4 + bs.length) by omega]
  refine relocatable_congr htot fun b _ => ?_
  unfold mmapPrefixAt
  have ha1 : (b + 12#64) + 4#64 = b + 16#64 := by bv_omega
  have ha2 : b + BitVec.ofNat 64 (12 + 16 * off) = (b + 16#64 + BitVec.ofNat 64 (16 * off)) - 4#64 := by
    rw [BitVec.ofNat_add]; bv_omega
  have ha3 : ((b + 16#64 + BitVec.ofNat 64 (16 * off)) - 4#64) + 4#64 =
      b + 16#64 + BitVec.ofNat 64 (16 * off) := by bv_omega
  change ((ptsToU64 b .full metaAddr ∗ ptsTo (b + 8#64) .full [activeByte] ∗ ptsToUninit (b + 9#64) 3) ∗
    activeSlotOuterPrefixSep ((b + 12#64) + 4#64) off) ∗
    (ptsTo (b + BitVec.ofNat 64 (12 + 16 * off)) .full (ibHeaderBytes 0 remSlack off) ∗
      ptsTo ((b + BitVec.ofNat 64 (12 + 16 * off)) + 4#64) .full bs) = _
  rw [ha1, ha2, ha3]; exact Entails.antisymm (by sep_frame) (by sep_frame)

private theorem relocatable_activeSlotSuffix {onExit : ProcessOutcome → Prop} (remSlack : Nat) :
    RelocatableSlice onExit
      (fun pEnd => activeSlotSuffixSep pEnd (pEnd + BitVec.ofNat 64 remSlack) remSlack) remSlack := by
  by_cases hr0 : remSlack = 0
  · subst hr0
    refine relocatable_congr relocatable_emp fun pEnd _ => ?_
    unfold activeSlotSuffixSep; simp
  · by_cases hr4 : remSlack ≤ 4
    · have h1 := relocatable_append (onExit := onExit)
        (relocatable_ptsTo [0#8]) (relocatable_uninit (remSlack - 1))
      rw [show remSlack = 1 + (remSlack - 1) by omega]
      refine relocatable_congr h1 fun pEnd _ => ?_
      unfold activeSlotSuffixSep
      have : ¬(1 + (remSlack - 1) == 0) = true := by simp
      have hle : 1 + (remSlack - 1) ≤ 4 := by omega
      simp [this, hle]
    · by_cases hr5 : remSlack = 5
      · subst hr5
        have hlen5 : ([0#8] ++ leBytes32 5#32).length = 5 := by simp [leBytes32]
        have h5 := hlen5 ▸ relocatable_ptsTo (onExit := onExit) ([0#8] ++ leBytes32 5#32)
        refine relocatable_congr h5 fun pEnd _ => ?_
        have hp5 : pEnd + 5#64 - 5#64 = pEnd := by bv_omega
        unfold activeSlotSuffixSep; simp [hp5]
      · have hlen5 : ([0#8] ++ leBytes32 (BitVec.ofNat 32 remSlack)).length = 5 := by simp [leBytes32]
        have h6 := relocatable_append (onExit := onExit)
          (relocatable_append (onExit := onExit) (relocatable_ptsTo [0#8]) (relocatable_uninit (remSlack - 6)))
          (hlen5 ▸ relocatable_ptsTo (onExit := onExit) ([0#8] ++ leBytes32 (BitVec.ofNat 32 remSlack)))
        have hlen_eq : (1 + (remSlack - 6)) + 5 = remSlack := by omega
        rw [← hlen_eq]
        refine relocatable_congr h6 fun pEnd _ => ?_
        rw [hlen_eq]; unfold activeSlotSuffixSep
        simp only [beq_false_of_ne hr0, hr4, beq_false_of_ne hr5, Bool.false_eq_true, ↓reduceIte,
          List.length_singleton]
        have ha : pEnd + BitVec.ofNat 64 (1 + (remSlack - 6)) =
            (pEnd + BitVec.ofNat 64 remSlack) - 5#64 := by
          have hsub : 1 + (remSlack - 6) + 5 = remSlack := by omega
          conv => rhs; rw [← hsub, BitVec.ofNat_add]
          bv_omega
        rw [ha]; exact Entails.antisymm (by sep_frame) (by sep_frame)

private theorem relocatable_mmapOldSuffixAt {onExit : ProcessOutcome → Prop} (uninitReq remSlack : Nat) :
    RelocatableSlice onExit (mmapOldSuffixAt uninitReq remSlack) (uninitReq + remSlack + 4) := by
  have htail4 : RelocatableSlice onExit
      (fun e => ptsTo e .full [0#8] ∗ ptsToUninit (e + 1#64) 3) 4 :=
    relocatable_append (relocatable_ptsTo [0#8]) (relocatable_uninit 3)
  have htot := relocatable_append
    (relocatable_append (relocatable_uninit uninitReq) (relocatable_activeSlotSuffix remSlack)) htail4
  refine relocatable_congr htot fun bSuf _ => ?_
  unfold mmapOldSuffixAt
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact Entails.antisymm (by sep_frame) (by sep_frame)

private def mremapShrinkPrefixSpecAt (vg : VaGranularity) (metaAddr : BitVec 64)
    (activeByte : BitVec 8) (remSlack off uninitReq : Nat) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 144
  pre := fun rb =>
    let oldPg := Arm64.pageAlignUp rb.x1.toNat
    let newPg := Arm64.pageAlignUp rb.x2.toNat
    let prefLen := 16 + 16 * off + bs.length
    ⌜rb.x0.toNat % PAGE_SIZE = 0 ∧ 0 < rb.x1.toNat ∧ 0 < rb.x2.toNat ∧
      newPg ≤ oldPg ∧ newPg ≤ vg.slotBytes ∧ prefLen ≤ newPg ∧
      rb.x0.toNat + oldPg ≤ USER_VA_LIMIT ∧
      prefLen + (uninitReq + remSlack + 4) = oldPg ∧
      rb.x3.truncate 32 = 1#32⌝ ∗
    mmapPrefixAt metaAddr activeByte remSlack off bs rb.x0 ∗
    mmapOldSuffixAt uninitReq remSlack (rb.x0 + BitVec.ofNat 64 prefLen) ∗
    anonRange rb.x0 oldPg ∗ vmaTokenAt vg rb.x0 oldPg ∗ vaSlotsAt vg 2 ∗ ErrnoOwn
  post := fun rb rb' =>
    let oldPg := Arm64.pageAlignUp rb.x1.toNat
    let newPg := Arm64.pageAlignUp rb.x2.toNat
    let prefLen := 16 + 16 * off + bs.length
    ErrnoOwn ∗
    ((⌜rb'.x0 ≠ -1#64 ∧ MMAP_MIN_ADDR ≤ rb'.x0.toNat ∧
        rb'.x0.toNat % PAGE_SIZE = 0 ∧ rb'.x0.toNat + newPg ≤ USER_VA_LIMIT⌝ ∗
      mmapPrefixAt metaAddr activeByte remSlack off bs rb'.x0 ∗
      ptsToUninit (rb'.x0 + BitVec.ofNat 64 prefLen) (newPg - prefLen) ∗
      anonRange rb'.x0 newPg ∗ vmaTokenAt vg rb'.x0 newPg ∗
      physMem (oldPg - newPg) ∗ vaSlotsAt vg 2) ∨ₛ
     (⌜rb'.x0 = -1#64⌝ ∗
      mmapPrefixAt metaAddr activeByte remSlack off bs rb.x0 ∗
      mmapOldSuffixAt uninitReq remSlack (rb.x0 + BitVec.ofNat 64 prefLen) ∗
      anonRange rb.x0 oldPg ∗ vmaTokenAt vg rb.x0 oldPg ∗ vaSlotsAt vg 2))

private theorem mremapShrinkPrefix_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    (hpl : MallocngPlacement pl)
    (hmremap : ∀ fullBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "mremap") ctx (mremapShrinkVmaSpecAt vg fullBs))
    (metaAddr : BitVec 64) (activeByte : BitVec 8) (remSlack off uninitReq : Nat)
    (bs : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "__mremap") ctx
      (mremapShrinkPrefixSpecAt vg metaAddr activeByte remSlack off uninitReq bs) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [mremapShrinkPrefixSpecAt]
  let oldPg := Arm64.pageAlignUp rb.x1.toNat
  let newPg := Arm64.pageAlignUp rb.x2.toNat
  let prefLen := 16 + 16 * off + bs.length
  let sufLen := uninitReq + remSlack + 4
  refine Reaches.assert_pure
    (φ := rb.x0.toNat % PAGE_SIZE = 0 ∧ 0 < rb.x1.toNat ∧ 0 < rb.x2.toNat ∧
      newPg ≤ oldPg ∧ newPg ≤ vg.slotBytes ∧ prefLen ≤ newPg ∧
      rb.x0.toNat + oldPg ≤ USER_VA_LIMIT ∧ prefLen + sufLen = oldPg ∧ rb.x3.truncate 32 = 1#32)
    (by sep_frame) ?_
  rintro ⟨hbase_pg, hx1_pos, hx2_pos, hshrink, hnew_slot, hpref_le, hbase_va, hlen_tot, hx3_1⟩
  have hva_lt64 : USER_VA_LIMIT < 2 ^ 64 := by decide
  have hbase_pref : rb.x0.toNat + prefLen ≤ 2 ^ 64 := by omega
  have hbSuf_bnd : (rb.x0 + BitVec.ofNat 64 prefLen).toNat + sufLen ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : prefLen < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : rb.x0.toNat + prefLen < 2 ^ 64)]; omega
  refine Reaches.mono_pre (show _ ⊢ mmapPrefixAt metaAddr activeByte remSlack off bs rb.x0 ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 144 ∗
        mmapOldSuffixAt uninitReq remSlack (rb.x0 + BitVec.ofNat 64 prefLen) ∗
        anonRange rb.x0 oldPg ∗ vmaTokenAt vg rb.x0 oldPg ∗ vaSlotsAt vg 2 ∗ ErrnoOwn) by sep_frame) ?_
  refine (relocatable_mmapPrefixAt metaAddr activeByte remSlack off bs).run rb.x0 hbase_pref
    fun bsPref hbsPref hrecPref => ?_
  refine Reaches.mono_pre (show _ ⊢ mmapOldSuffixAt uninitReq remSlack (rb.x0 + BitVec.ofNat 64 prefLen) ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 144 ∗ ptsTo rb.x0 .full bsPref ∗
        anonRange rb.x0 oldPg ∗ vmaTokenAt vg rb.x0 oldPg ∗ vaSlotsAt vg 2 ∗ ErrnoOwn) by sep_frame) ?_
  refine (relocatable_mmapOldSuffixAt uninitReq remSlack).run (rb.x0 + BitVec.ofNat 64 prefLen) hbSuf_bnd
    fun bsSuf hbsSuf hrecSuf => ?_
  let fullBs := bsPref ++ bsSuf
  have hfull_len : fullBs.length = oldPg := by simp [fullBs, hbsPref, hbsSuf]; exact hlen_tot
  have hap_full : bsPref.length + bsSuf.length ≤ 2 ^ 64 := by omega
  have hjoin_full : (ptsTo rb.x0 .full bsPref ∗ ptsTo (rb.x0 + BitVec.ofNat 64 prefLen) .full bsSuf) =
      ptsTo rb.x0 .full fullBs := by
    dsimp only [fullBs]; rw [ptsTo_append hap_full, hbsPref]
  rw [hpl.sym_mremap_alias]
  have hcall := hmremap fullBs rb 144 hsp (Nat.le_refl _)
  refine Reaches.bupd_post (Reaches.conseq ?_ (fun pc' => ?_) hcall)
  · dsimp only [mremapShrinkVmaSpecAt]
    have hp' : rb.x0.toNat % PAGE_SIZE = 0 ∧ 0 < rb.x1.toNat ∧ 0 < rb.x2.toNat ∧
        newPg ≤ oldPg ∧ newPg ≤ vg.slotBytes ∧ rb.x0.toNat + oldPg ≤ USER_VA_LIMIT ∧
        oldPg ≤ oldPg ∧ rb.x3.truncate 32 = 1#32 :=
      ⟨hbase_pg, hx1_pos, hx2_pos, hshrink, hnew_slot, hbase_va, Nat.le_refl _, hx3_1⟩
    rw [hfull_len, Nat.sub_self, ptsToUninit_zero, ← hjoin_full]
    sep_frame
  · dsimp only [mremapShrinkVmaSpecAt]
    rw [hfull_len]
    refine pure_sepConj_elim_left fun hpc' => ?_
    refine sepExists_elim fun rb'_reg => ?_
    refine pure_sepConj_elim_left fun hcs => ?_
    have htake_len : (fullBs.take newPg).length = newPg :=
      length_take_of_le (by rw [hfull_len]; exact hshrink)
    refine Entails.trans (show _ ⊢ (regsOwn rb'_reg ∗ StackBelow rb.sp 144 ∗ ErrnoOwn) ∗
      ((⌜rb'_reg.x0 ≠ -1#64 ∧ MMAP_MIN_ADDR ≤ rb'_reg.x0.toNat ∧
          rb'_reg.x0.toNat % PAGE_SIZE = 0 ∧ rb'_reg.x0.toNat + newPg ≤ USER_VA_LIMIT⌝ ∗
        ptsTo rb'_reg.x0 .full (fullBs.take newPg) ∗
        ptsToUninit (rb'_reg.x0 + BitVec.ofNat 64 (fullBs.take newPg).length)
          (newPg - (fullBs.take newPg).length) ∗
        anonRange rb'_reg.x0 newPg ∗ vmaTokenAt vg rb'_reg.x0 newPg ∗
        physMem (oldPg - newPg) ∗ vaSlotsAt vg 2) ∨ₛ
       (⌜rb'_reg.x0 = -1#64⌝ ∗
        ptsTo rb.x0 .full fullBs ∗ ptsToUninit (rb.x0 + BitVec.ofNat 64 oldPg) (oldPg - oldPg) ∗
        anonRange rb.x0 oldPg ∗ vmaTokenAt vg rb.x0 oldPg ∗ vaSlotsAt vg 2)) by sep_frame) ?_
    rw [sepOr_sepConj_right]
    refine sepOr_elim ?_ ?_
    · rw [htake_len, Nat.sub_self, ptsToUninit_zero]
      refine Entails.trans (show _ ⊢ ⌜rb'_reg.x0 ≠ -1#64 ∧ MMAP_MIN_ADDR ≤ rb'_reg.x0.toNat ∧
          rb'_reg.x0.toNat % PAGE_SIZE = 0 ∧ rb'_reg.x0.toNat + newPg ≤ USER_VA_LIMIT⌝ ∗
        (ptsTo rb'_reg.x0 .full (fullBs.take newPg) ∗
         (regsOwn rb'_reg ∗ StackBelow rb.sp 144 ∗ ErrnoOwn ∗
          anonRange rb'_reg.x0 newPg ∗ vmaTokenAt vg rb'_reg.x0 newPg ∗
          physMem (oldPg - newPg) ∗ vaSlotsAt vg 2)) by sep_frame) ?_
      refine pure_sepConj_elim_left fun ⟨hne1, hmin, hpg, hva⟩ => ?_
      have hnb_pref : rb'_reg.x0.toNat + prefLen ≤ 2 ^ 64 := by omega
      have htake_eq : fullBs.take newPg = bsPref ++ bsSuf.take (newPg - prefLen) := by
        dsimp only [fullBs]
        rw [take_append_of_le (by rw [hbsPref]; exact hpref_le), hbsPref]
      have hsuf_take_len : (bsSuf.take (newPg - prefLen)).length = newPg - prefLen :=
        length_take_of_le (by rw [hbsSuf]; omega)
      have hsplit_nb : ptsTo rb'_reg.x0 .full (fullBs.take newPg) =
          (ptsTo rb'_reg.x0 .full bsPref ∗
           ptsTo (rb'_reg.x0 + BitVec.ofNat 64 prefLen) .full (bsSuf.take (newPg - prefLen))) := by
        rw [htake_eq, ptsTo_append (by rw [hbsPref, hsuf_take_len]; omega), hbsPref]
      have hdemote :
          ptsTo (rb'_reg.x0 + BitVec.ofNat 64 prefLen) .full (bsSuf.take (newPg - prefLen)) ⊢
          |==> ptsToUninit (rb'_reg.x0 + BitVec.ofNat 64 prefLen) (newPg - prefLen) := by
        simpa only [hsuf_take_len] using
          ptsTo_uninit_of_full (rb'_reg.x0 + BitVec.ofNat 64 prefLen) (bsSuf.take (newPg - prefLen))
      have hboth := bupd_both_mr (hrecPref rb'_reg.x0 hnb_pref) hdemote
      rw [hsplit_nb]
      refine Entails.trans (bupd_left_mr hboth) (bupd_mono ?_)
      refine pure_sepConj_intro_left hpc' ?_
      refine Entails.trans ?_ (sepExists_intro _ rb'_reg)
      refine pure_sepConj_intro_left hcs ?_
      refine Entails.trans (show _ ⊢ (regsOwn rb'_reg ∗ StackBelow rb.sp 144 ∗ ErrnoOwn) ∗
        (⌜rb'_reg.x0 ≠ -1#64 ∧ MMAP_MIN_ADDR ≤ rb'_reg.x0.toNat ∧
            rb'_reg.x0.toNat % PAGE_SIZE = 0 ∧ rb'_reg.x0.toNat + newPg ≤ USER_VA_LIMIT⌝ ∗
          mmapPrefixAt metaAddr activeByte remSlack off bs rb'_reg.x0 ∗
          ptsToUninit (rb'_reg.x0 + BitVec.ofNat 64 prefLen) (newPg - prefLen) ∗
          anonRange rb'_reg.x0 newPg ∗ vmaTokenAt vg rb'_reg.x0 newPg ∗
          physMem (oldPg - newPg) ∗ vaSlotsAt vg 2) by
        have hp : rb'_reg.x0 ≠ -1#64 ∧ MMAP_MIN_ADDR ≤ rb'_reg.x0.toNat ∧
            rb'_reg.x0.toNat % PAGE_SIZE = 0 ∧ rb'_reg.x0.toNat + newPg ≤ USER_VA_LIMIT :=
          ⟨hne1, hmin, hpg, hva⟩
        sep_frame) ?_
      dsimp only [oldPg, newPg, prefLen]
      simp only [sepConj_assoc]
      exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepOr_intro_left _ _)))
    · refine Entails.trans (show _ ⊢ ⌜rb'_reg.x0 = -1#64⌝ ∗
        (ptsTo rb.x0 .full fullBs ∗
         (regsOwn rb'_reg ∗ StackBelow rb.sp 144 ∗ ErrnoOwn ∗
          ptsToUninit (rb.x0 + BitVec.ofNat 64 oldPg) (oldPg - oldPg) ∗
          anonRange rb.x0 oldPg ∗ vmaTokenAt vg rb.x0 oldPg ∗ vaSlotsAt vg 2)) by sep_frame) ?_
      refine pure_sepConj_elim_left fun hneg1 => ?_
      rw [Nat.sub_self, ptsToUninit_zero, ← hjoin_full]
      have hboth := bupd_both_mr (hrecPref rb.x0 hbase_pref) (hrecSuf (rb.x0 + BitVec.ofNat 64 prefLen) hbSuf_bnd)
      refine Entails.trans (bupd_left_mr hboth) (bupd_mono ?_)
      refine pure_sepConj_intro_left hpc' ?_
      refine Entails.trans ?_ (sepExists_intro _ rb'_reg)
      refine pure_sepConj_intro_left hcs ?_
      refine Entails.trans (show _ ⊢ (regsOwn rb'_reg ∗ StackBelow rb.sp 144 ∗ ErrnoOwn) ∗
        (⌜rb'_reg.x0 = -1#64⌝ ∗
          mmapPrefixAt metaAddr activeByte remSlack off bs rb.x0 ∗
          mmapOldSuffixAt uninitReq remSlack (rb.x0 + BitVec.ofNat 64 prefLen) ∗
          anonRange rb.x0 oldPg ∗ vmaTokenAt vg rb.x0 oldPg ∗ vaSlotsAt vg 2) by sep_frame) ?_
      dsimp only [oldPg, prefLen]
      simp only [sepConj_assoc]
      exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepOr_intro_right _ _)))

/-! ## 3. V4 Shrink Fallback (`blk 34 -> blk 35 -> blk 36`) & In-Place (`blk 40 .. 44 -> blk 36`) -/

section ReallocShrinkImpl

variable {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
  {ctx : SepProp} [SepPersistent ctx] {P : HeapStatePred} {γ : GName} {pl : LinkPlacement}

private theorem wp_realloc_shrink_fallback_34_at
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExitV4 : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {tailPost : List Val → SepProp}
    {st : MallocngState} {physAvail slotsAvail physExtra slotsExtra : Nat}
    {retiredIds : List Nat} {gPos idx allocId oldReq off : Nat}
    {ptr : BitVec 64} {bs : List (BitVec 8)} {info : BlockInfo}
    (hCallMalloc : envCtx.calls symMallocImpl ccMallocImpl
      (v4SpecOfAbiSpec1 ccMallocImpl cc1_1
        (mallocNonOomSpec (MallocngHeapPAt vg P γ pl) (MallocngBlock γ) physAvail slotsAvail 4880)))
    (hCallMemcpy : envCtx.calls symMemcpy ccMemcpy
      (v4SpecOfAbiSpec1 ccMemcpy cc3_1 (memcpyVecPrefixSpec bs bs.length)))
    (hCallFree : envCtx.calls symLibcFree ccLibcFree
      (v4SpecOfAbiSpec0 ccLibcFree cc1_0
        (freeBlockVecPrefixSpec (MallocngHeapPAt vg P γ pl) (MallocngHeapPAt vg P γ pl)
          (MallocngBlock γ) ptr bs oldReq
          (physAvail - mallocPhysCost bs.length) (slotsAvail - mallocSlotsCost bs.length) 1680)))
    (hinv : MallocngStateInv st)
    (hcap : 4096 * st.metaAreas.length + (st.groups.map GroupDesc.physBytes).sum +
      physAvail + physExtra ≤ maxHeapPhysInit vg)
    (hP : P st physAvail physExtra slotsAvail slotsExtra)
    (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId oldReq off)
    (hptr : ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off))
    (hptr_nz : ptr ≠ 0#64) (hptr_al : ptr.toNat % 16 = 0) (hptr_64 : ptr.toNat + oldReq ≤ 2 ^ 64)
    (hinfo_ptr : info.ptr = ptr) (hinfo_req : info.reqSize = oldReq)
    (hnew_pos : 0 < bs.length) (hnew_max : bs.length ≤ MAX_MALLOC_REQ)
    (hlt_shrink : bs.length < oldReq)
    (hphys_avail : reallocPhysCost bs.length ≤ physAvail)
    (hslots_avail : reallocSlotsCost bs.length ≤ slotsAvail) :
    let g := st.groups[gPos]'hgPos
    let remSlack := (g.stride - 4) - (16 * off + oldReq)
    let offset16 := idx * (g.stride / 16) + off
    (ptsTo ptr .full bs ∗
      ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
      ghostNatMapFrag γ allocId .full (encodeBlockInfo info) ∗
      ghostNatMapAuth γ st.allocTable ∗
      sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
      mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
      ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
      ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
      brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
      protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
      sepList (metaAreaSep st.secret) st.metaAreas ∗
      sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
      ptsTo (ptr - 4#64) .full (ibHeaderBytes idx remSlack offset16) ∗
      activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
      activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) (g.slotEndAddr idx) remSlack ∗
      groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
      sepList (slotSep g) (eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
      sepList (groupSepAt vg) (eraseAt st.groups gPos) ∗
      physMem (physAvail + physExtra) ∗ vaSlotsAt vg (slotsAvail + slotsExtra)) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg libc_realloc_l2 ab
      (fun rets => |==> (allocaRes libc_realloc_l2.allocas ab ∗
        reallocShrinkV4Post vg P γ pl bs physAvail slotsAvail rets))
      tailPost onExitV4 34
      [.int .w64 (BitVec.ofNat 64 bs.length), .int .w64 ptr, .int .w64 (ptr + BitVec.ofNat 64 oldReq)] := by
  intro g remSlack offset16
  have hreas := reassemble_heap_and_block_p_at (vg := vg) (P := P) (γ := γ) (pl := pl)
    (retiredIds := retiredIds) hinv hcap hP hgPos hidx hsl hptr hptr_nz hptr_al hptr_64
    hinfo_ptr hinfo_req
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ hreas)) ?_
  have hmax_lt64 : MAX_MALLOC_REQ < 2 ^ 64 := by decide
  have hptr_pos : 0 < ptr.toNat := by
    by_contra h0; exact hptr_nz (BitVec.eq_of_toNat_eq (by simp; omega))
  have ⟨hm_phys, hm_slots, hfb_phys, hfb_slots⟩ :=
    realloc_fallback_budget_bounds (oldReq := oldReq) hphys_avail hslots_avail
  have hbs_toNat : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hold_toNat : (BitVec.ofNat 64 oldReq).toNat = oldReq := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine wpBlockTerm_step_v4 (blkId := 34) (by rfl) ?_
  apply wpOps_cons_pure_erased; apply wpOps_cons_pure_erased
  let malSpec := v4SpecOfAbiSpec1 ccMallocImpl cc1_1
    (mallocNonOomSpec (MallocngHeapPAt vg P γ pl) (MallocngBlock γ) physAvail slotsAvail 4880)
  refine wpOps_call_erased_1 (spec := malSpec)
    (F := ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
      MallocngBlock γ ptr oldReq)
    (postBody := fun newPtr =>
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + bs.length ≤ USER_VA_LIMIT ∧ newPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
      ptsToUninit newPtr bs.length ∗ MallocngBlock γ newPtr bs.length ∗
      MallocngHeapPAt vg P γ pl (physAvail - mallocPhysCost bs.length)
        (slotsAvail - mallocSlotsCost bs.length))
    hCallMalloc ?_ ?_ ?_ ?_
  · simp only [evalCorePureOp, evalBinOp, envGetList_cons_v4, envGetList_nil_v4,
      envGet_zero_v4, envGet_succ_v4, val_asInt_self_v4, List.reverse, List.reverseAux, BitVec.zero_or]
    have hPreEq : malSpec.pre [.int .w64 (BitVec.ofNat 64 bs.length)] =
        (⌜1 ≤ (BitVec.ofNat 64 bs.length).toNat ∧
          (BitVec.ofNat 64 bs.length).toNat ≤ MAX_MALLOC_REQ ∧
          mallocPhysCost (BitVec.ofNat 64 bs.length).toNat ≤ physAvail ∧
          mallocSlotsCost (BitVec.ofNat 64 bs.length).toNat ≤ slotsAvail⌝ ∗
          MallocngHeapPAt vg P γ pl physAvail slotsAvail) := rfl
    rw [hPreEq, hbs_toNat]
    have hp : 1 ≤ bs.length ∧ bs.length ≤ MAX_MALLOC_REQ ∧
        mallocPhysCost bs.length ≤ physAvail ∧ mallocSlotsCost bs.length ≤ slotsAvail :=
      ⟨hnew_pos, hnew_max, hm_phys, hm_slots⟩
    sep_frame
  · intro newPtr
    simp only [evalCorePureOp, evalBinOp, envGetList_cons_v4, envGetList_nil_v4,
      envGet_zero_v4, envGet_succ_v4, val_asInt_self_v4, List.reverse, List.reverseAux, BitVec.zero_or]
    dsimp only [malSpec, v4SpecOfAbiSpec1]
    refine sepExists_elim fun rv => pure_sepConj_elim_left fun hEq => ?_
    have hrv : newPtr = rv := by injection hEq with h1; injection h1
    subst hrv
    have hPostEq :
        (mallocNonOomSpec (MallocngHeapPAt vg P γ pl) (MallocngBlock γ) physAvail slotsAvail 4880).post
          (writeCallConvLocs {} cc1_1.argLocs [.int .w64 (BitVec.ofNat 64 bs.length)])
          (writeCallConvLocs {} [.x 0] [.int .w64 newPtr]) =
        (⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
          newPtr.toNat + (BitVec.ofNat 64 bs.length).toNat ≤ USER_VA_LIMIT ∧
          newPtr.toNat + (BitVec.ofNat 64 bs.length).toNat ≤ 2 ^ 64⌝ ∗
          ptsToUninit newPtr (BitVec.ofNat 64 bs.length).toNat ∗
          MallocngBlock γ newPtr (BitVec.ofNat 64 bs.length).toNat ∗
          MallocngHeapPAt vg P γ pl (physAvail - mallocPhysCost (BitVec.ofNat 64 bs.length).toNat)
            (slotsAvail - mallocSlotsCost (BitVec.ofNat 64 bs.length).toNat)) := rfl
    rw [hPostEq, hbs_toNat]; exact Entails.rfl
  · intro rets hne
    dsimp only [malSpec, v4SpecOfAbiSpec1]
    exact sepExists_elim fun rv => pure_sepConj_elim_left fun hEq => False.elim (hne rv hEq)
  intro newPtr
  refine Entails.trans (show _ ⊢
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + bs.length ≤ USER_VA_LIMIT ∧ newPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
      (ptsToUninit newPtr bs.length ∗ MallocngBlock γ newPtr bs.length ∗
        MallocngHeapPAt vg P γ pl (physAvail - mallocPhysCost bs.length)
          (slotsAvail - mallocSlotsCost bs.length) ∗
        ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
        MallocngBlock γ ptr oldReq) by sep_frame) ?_
  refine pure_sepConj_elim_left fun ⟨hnp_nz, _hnp_al, _hnp_va, hnp_64⟩ => ?_
  apply wpOps_cons_pure_erased; apply wpOps_cons_pure_erased; apply wpOps_cons_pure_erased; apply wpOps_cons_pure_erased
  apply wpOps_nil_erased; apply wpTerm_condBr_erased
  simp only [evalCorePureOp, evalBinOp, evalCmpPred, envGetList_cons_v4, envGetList_nil_v4,
    envGet_zero_v4, envGet_succ_v4, val_asInt_self_v4, List.reverse, List.reverseAux, BitVec.zero_or,
    beq_iff_eq, hnp_nz, ↓reduceIte]
  refine wpBlockTerm_step_v4 (blkId := 35) (by rfl) ?_
  apply wpOps_cons_pure_erased; apply wpOps_cons_pure_erased; apply wpOps_cons_pure_erased; apply wpOps_cons_pure_erased
  apply wpOps_cons_pure_erased; apply wpOps_cons_pure_erased; apply wpOps_cons_pure_erased; apply wpOps_cons_pure_erased
  apply wpOps_cons_pure_erased; apply wpOps_cons_pure_erased; apply wpOps_cons_pure_erased; apply wpOps_cons_pure_erased
  apply wpOps_cons_pure_erased
  have hsub_old : (ptr + BitVec.ofNat 64 oldReq) - ptr = BitVec.ofNat 64 oldReq := by bv_omega
  have hule_old : (BitVec.ofNat 64 oldReq).ule (BitVec.ofNat 64 bs.length) = false := by
    simp only [BitVec.ule, hold_toNat, hbs_toNat, decide_eq_false_iff_not]; omega
  let cpSpec := v4SpecOfAbiSpec1 ccMemcpy cc3_1 (memcpyVecPrefixSpec bs bs.length)
  refine wpOps_call_erased_1 (spec := cpSpec)
    (F := ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
      MallocngBlock γ newPtr bs.length ∗ MallocngBlock γ ptr oldReq ∗
      MallocngHeapPAt vg P γ pl (physAvail - mallocPhysCost bs.length)
        (slotsAvail - mallocSlotsCost bs.length))
    (postBody := fun _ => ptsTo newPtr .full bs ∗ ptsTo ptr .full bs)
    hCallMemcpy ?_ ?_ ?_ ?_
  · simp only [evalCorePureOp, evalBinOp, evalCmpPred, evalOvfPred, ProofLib.V4.L2.cmpPredInvert,
      ProofLib.V4.L2.Fact.resolveAlias_nil,
      envGetList_cons_v4, envGetList_nil_v4, envGet_zero_v4, envGet_succ_v4,
      val_asInt_self_v4, List.reverse,
      List.reverseAux, BitVec.zero_or, hsub_old, hule_old, Bool.false_eq_true, Val.ty, ↓reduceIte]
    have hPreEq : cpSpec.pre [.int .w64 newPtr, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 bs.length)] =
        (⌜bs.length ≤ bs.length ∧ (BitVec.ofNat 64 bs.length).toNat = bs.length ∧
          newPtr.toNat + bs.length ≤ 2 ^ 64 ∧ ptr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
          ptsToUninit newPtr bs.length ∗ ptsTo ptr .full bs ∗
          ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (bs.length - bs.length)) := rfl
    rw [hPreEq, hbs_toNat, Nat.sub_self, ptsToUninit_zero]
    have hp : bs.length ≤ bs.length ∧ bs.length = bs.length ∧
        newPtr.toNat + bs.length ≤ 2 ^ 64 ∧ ptr.toNat + bs.length ≤ 2 ^ 64 :=
      ⟨Nat.le_refl _, rfl, hnp_64, by omega⟩
    sep_frame
  · intro rv
    simp only [evalCorePureOp, evalBinOp, evalCmpPred, evalOvfPred, ProofLib.V4.L2.cmpPredInvert,
      ProofLib.V4.L2.Fact.resolveAlias_nil,
      envGetList_cons_v4, envGetList_nil_v4, envGet_zero_v4, envGet_succ_v4,
      val_asInt_self_v4, List.reverse,
      List.reverseAux, BitVec.zero_or, hsub_old, hule_old, Bool.false_eq_true, Val.ty, ↓reduceIte]
    dsimp only [cpSpec, v4SpecOfAbiSpec1]
    refine sepExists_elim fun rv' => pure_sepConj_elim_left fun _ => ?_
    have hPostEq :
        (memcpyVecPrefixSpec bs bs.length).post
          (writeCallConvLocs {} cc3_1.argLocs [.int .w64 newPtr, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 bs.length)])
          (writeCallConvLocs {} [.x 0] [.int .w64 rv']) =
        (⌜rv' = newPtr⌝ ∗ ptsTo newPtr .full bs ∗
          ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (bs.length - bs.length) ∗
          ptsTo ptr .full bs ∗
          ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (bs.length - bs.length)) := rfl
    rw [hPostEq]; sep_frame
  · intro rets hne
    dsimp only [cpSpec, v4SpecOfAbiSpec1]
    exact sepExists_elim fun rv => pure_sepConj_elim_left fun hEq => False.elim (hne rv hEq)
  intro _
  apply wpOps_cons_pure_erased; apply wpOps_cons_pure_erased
  let frSpec := v4SpecOfAbiSpec0 ccLibcFree cc1_0
    (freeBlockVecPrefixSpec (MallocngHeapPAt vg P γ pl) (MallocngHeapPAt vg P γ pl)
      (MallocngBlock γ) ptr bs oldReq
      (physAvail - mallocPhysCost bs.length) (slotsAvail - mallocSlotsCost bs.length) 1680)
  refine wpOps_call_erased_0 (spec := frSpec)
    (F := ptsTo newPtr .full bs ∗ MallocngBlock γ newPtr bs.length)
    (postBody := MallocngHeapPAt vg P γ pl
      (physAvail - mallocPhysCost bs.length + freePhysRefund oldReq)
      (slotsAvail - mallocSlotsCost bs.length))
    hCallFree ?_ ?_ ?_ ?_
  · simp only [evalCorePureOp, evalBinOp, envGetList_cons_v4, envGetList_nil_v4,
      envGet_zero_v4, envGet_succ_v4, val_asInt_self_v4, List.reverse, List.reverseAux, BitVec.zero_or]
    have hPreEq : frSpec.pre [.int .w64 ptr] =
        (⌜ptr = ptr ∧ ptr ≠ 0#64 ∧ bs.length ≤ oldReq ∧ oldReq ≤ 2 ^ 64⌝ ∗
          ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
          MallocngBlock γ ptr oldReq ∗
          MallocngHeapPAt vg P γ pl (physAvail - mallocPhysCost bs.length)
            (slotsAvail - mallocSlotsCost bs.length)) := rfl
    rw [hPreEq]
    have hp : ptr = ptr ∧ ptr ≠ 0#64 ∧ bs.length ≤ oldReq ∧ oldReq ≤ 2 ^ 64 :=
      ⟨rfl, hptr_nz, Nat.le_of_lt hlt_shrink, by omega⟩
    sep_frame
  · simp only [evalCorePureOp, evalBinOp, envGetList_cons_v4, envGetList_nil_v4,
      envGet_zero_v4, envGet_succ_v4, val_asInt_self_v4, List.reverse, List.reverseAux, BitVec.zero_or]
    dsimp only [frSpec, v4SpecOfAbiSpec0]
    exact pure_sepConj_elim_left fun _ => Entails.rfl
  · intro r rs
    dsimp only [frSpec, v4SpecOfAbiSpec0]
    exact pure_sepConj_elim_left fun h => False.elim (by cases h)
  apply wpOps_nil_erased; apply wpTerm_br_erased
  simp only [envGetList_cons_v4, envGetList_nil_v4, envGet_zero_v4, envGet_succ_v4,
    List.reverse, List.reverseAux]
  refine wp_realloc_epilogue_36_gen ?_
  refine Entails.trans ?_ (bupd_intro _)
  have halloc : allocaRes libc_realloc_l2.allocas ab = emp := rfl
  rw [halloc, emp_sepConj]
  unfold reallocShrinkV4Post
  refine Entails.trans ?_ (sepExists_intro _ newPtr)
  refine Entails.trans ?_ (sepExists_intro _ (physAvail - mallocPhysCost bs.length + freePhysRefund oldReq))
  refine Entails.trans ?_ (sepExists_intro _ (slotsAvail - mallocSlotsCost bs.length))
  exact pure_sepConj_intro_left ⟨rfl, hnp_nz, hnp_64, by omega, hfb_slots⟩ (by sep_frame)

private theorem step_blk43_to_36 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExitV4 : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {post tailPost : List Val → SepProp}
    {ptr newB3Val : BitVec 64} {oldB3 newB3 : BitVec 8} {F : SepProp}
    (hb3 : BitVec.truncate W.w8.bits newB3Val = newB3)
    (hpost : (ptsToU8 (ptr - 3#64) .full newB3 ∗ F) ⊢ post [.int .w64 ptr]) :
    (ptsToU8 (ptr - 3#64) .full oldB3 ∗ F) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg libc_realloc_l2 ab post tailPost onExitV4 43
      [.int .w64 ptr, .int .w64 newB3Val] := by
  refine wpBlockTerm_step_erased_env (blkId := 43) (by rfl) (by v4_rev) ?_
  v4_pures
  refine wpOps_store_u8_erased (addr := ptr - 3#64) (oldV := oldB3) (newV := newB3)
    (by rw [envGet_succ_v4, envGet_zero_v4, val_as64_int64]; exact add_neg3_64 ptr)
    (by rw [envGet_zero_v4, hb3]) ?_
  v4_pures; apply wpOps_nil_erased
  refine realloc_wpTerm_br_eq (by v4_args_norm; rw [BitVec.zero_or]) ?_
  exact wp_realloc_epilogue_36_gen hpost

private theorem step_blk41_slack {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExitV4 : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {post tailPost : List Val → SepProp}
    {slotEnd ptr pEndNew : BitVec 64} {idx remSlack newRemSlack : Nat} {P0 F : SepProp}
    (hidx_lt32 : idx < 32) (hnr_pos : 1 ≤ newRemSlack) (hnr_lt : newRemSlack < 2 ^ 31)
    (hpEndNew_sub : slotEnd - BitVec.ofNat 64 newRemSlack = pEndNew)
    (hBupd : P0 ⊢ |==> (ptsToUninit pEndNew newRemSlack ∗
        ptsToU8 (ptr - 3#64) .full (ibHdrByte idx remSlack) ∗ F))
    (hpost : (ptsToU8 (ptr - 3#64) .full (ibHdrByte idx newRemSlack) ∗
        activeSlotSuffixSep pEndNew slotEnd newRemSlack ∗ F) ⊢ post [.int .w64 ptr]) :
    P0 ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg libc_realloc_l2 ab post tailPost onExitV4 41
      [.int .w64 (BitVec.ofNat 64 newRemSlack), .int .w64 ptr, .int .w64 slotEnd] := by
  have haddr_strb : slotEnd +
      BitVec.signExtend W.w64.bits (0#32 - BitVec.truncate W.w32.bits (BitVec.ofNat 64 newRemSlack)) = pEndNew := by
    rw [trunc32_ofNat64 newRemSlack]
    change slotEnd + ((0#32 - BitVec.ofNat 32 newRemSlack).signExtend 64) = pEndNew
    rw [neg32_sxtw_add hnr_pos hnr_lt, hpEndNew_sub]
  have htoInt_nr : (BitVec.ofNat 32 newRemSlack).toInt = ((newRemSlack : Nat) : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]; simp; omega
  have hsplit5_join : ∀ v : BitVec 32,
      (ptsToU8 (slotEnd - 5#64) .full 0#8 ∗ ptsToU32 (slotEnd - 4#64) .full v) =
      ptsTo (slotEnd - 5#64) .full ([0#8] ++ leBytes32 v) := by
    intro v
    have hsub4 : slotEnd - 4#64 = (slotEnd - 5#64) + BitVec.ofNat 64 ([0#8] : List (BitVec 8)).length := by
      dsimp only [List.length]; exact (sub5_add1_eq_sub4 slotEnd).symm
    dsimp only [ptsToU8, ptsToU32]; rw [hsub4]; exact (ptsTo_append (by simp)).symm
  refine wpBlockTerm_step_erased_env (blkId := 41) (by rfl) (by v4_rev) ?_
  v4_pures
  have hu_split : ptsToUninit pEndNew newRemSlack =
      (ptsToUninit pEndNew 1 ∗ ptsToUninit (pEndNew + 1#64) (newRemSlack - 1)) := by
    conv => lhs; rw [show newRemSlack = 1 + (newRemSlack - 1) by omega]
    rw [ptsToUninit_add (by omega)]
  refine wpOps_store_uninit_w8_bupd (addr := pEndNew) (newV := 0#8)
    (F := ptsToUninit (pEndNew + 1#64) (newRemSlack - 1) ∗
      ptsToU8 (ptr - 3#64) .full (ibHdrByte idx remSlack) ∗ F)
    (by rw [envGet_succ_v4, envGet_zero_v4, val_as64_int64]; exact haddr_strb)
    (by rw [envGet_zero_v4]; rfl)
    (Entails.trans hBupd (bupd_mono (by rw [hu_split]; sep_frame))) ?_
  v4_pures; apply wpOps_nil_erased
  by_cases hnr4 : newRemSlack ≤ 4
  · have hsle_t : BitVec.sle (BitVec.truncate W.w32.bits (BitVec.ofNat 64 newRemSlack)) 4#32 = true := by
      rw [trunc32_ofNat64 newRemSlack, BitVec.sle_eq_decide, decide_eq_true_iff, htoInt_nr]
      change (((newRemSlack : Nat) : Int) ≤ 4); omega
    refine realloc_wpTerm_condBr_true (by v4_cond; exact hsle_t) (by v4_args) ?_
    have hsuf_eq : (ptsToU8 pEndNew .full 0#8 ∗ ptsToUninit (pEndNew + 1#64) (newRemSlack - 1)) =
        activeSlotSuffixSep pEndNew slotEnd newRemSlack := by
      unfold activeSlotSuffixSep ptsToU8
      simp [beq_false_of_ne (by omega : newRemSlack ≠ 0), hnr4]
    refine wpBlockTerm_step_erased_env (blkId := 44) (by rfl) (by v4_rev) ?_
    v4_pures
    refine wpOps_load_w8_keep (addr := ptr - 3#64) (dq := .full) (v := ibHdrByte idx remSlack)
      (by rw [envGet_zero_v4, val_as64_int64]; exact add_neg3_64 ptr)
      (by sep_frame; exact sepImp_intro (by sep_frame)) ?_
    v4_pures; apply wpOps_nil_erased
    refine realloc_wpTerm_br_eq (by v4_args_norm; rw [ibHdrByte_and1f_zext32 hidx_lt32]) ?_
    refine Entails.trans (by rw [← hsuf_eq]; sep_frame)
      (step_blk43_to_36 (oldB3 := ibHdrByte idx remSlack) (newB3 := ibHdrByte idx newRemSlack)
        (F := activeSlotSuffixSep pEndNew slotEnd newRemSlack ∗ F)
        (ibHdrByte_le4_v4 hidx_lt32 hnr_pos hnr4) hpost)
  · have hnr5_ge : 5 ≤ newRemSlack := by omega
    have hsle_f : BitVec.sle (BitVec.truncate W.w32.bits (BitVec.ofNat 64 newRemSlack)) 4#32 = false := by
      rw [trunc32_ofNat64 newRemSlack, BitVec.sle_eq_decide, decide_eq_false_iff_not, htoInt_nr]
      change ¬(((newRemSlack : Nat) : Int) ≤ 4); omega
    refine realloc_wpTerm_condBr_false (by v4_cond; exact hsle_f) (by v4_args) ?_
    refine wpBlockTerm_step_erased_env (blkId := 42) (by rfl) (by v4_rev) ?_
    v4_pures
    by_cases hnr5 : newRemSlack = 5
    · have hp5 : pEndNew = slotEnd - 5#64 := by rw [← hpEndNew_sub, hnr5]
      have hu4 : ptsToUninit (pEndNew + 1#64) (newRemSlack - 1) = ptsToUninit (slotEnd - 4#64) 4 := by
        rw [hp5, sub5_add1_eq_sub4 slotEnd, hnr5]
      rw [hu4, hp5]
      refine wpOps_store_u8_erased (addr := slotEnd - 5#64) (oldV := 0#8) (newV := 0#8)
        (by rw [envGet_succ_v4, envGet_zero_v4, val_as64_int64]; exact add_neg5_64 slotEnd)
        (by rw [envGet_zero_v4]; rfl) ?_
      v4_pures
      refine Entails.trans (by sep_frame)
        (wpOps_store_uninit_u32_erased (addr := slotEnd - 4#64) (newV := BitVec.ofNat 32 newRemSlack)
          (P := ptsToU8 (slotEnd - 5#64) .full 0#8 ∗
            ptsToU8 (ptr - 3#64) .full (ibHdrByte idx remSlack) ∗ F)
          (by rw [envGet_succ_v4, envGet_zero_v4, val_as64_int64]; exact add_neg4_64 slotEnd)
          (by rw [envGet_zero_v4, trunc32_ofNat64 newRemSlack]) ?_)
      v4_pures
      refine wpOps_load_w8_keep (addr := ptr - 3#64) (dq := .full) (v := ibHdrByte idx remSlack)
        (by rw [envGet_zero_v4, val_as64_int64]; exact add_neg3_64 ptr)
        (by sep_frame; exact sepImp_intro (by sep_frame)) ?_
      v4_pures; apply wpOps_nil_erased
      refine realloc_wpTerm_br_eq (by v4_args_norm; rw [ibHdrByte_and1f_zext32 hidx_lt32]) ?_
      have hsuf5 : (ptsToU8 (slotEnd - 5#64) .full 0#8 ∗ ptsToU32 (slotEnd - 4#64) .full (BitVec.ofNat 32 5)) =
          activeSlotSuffixSep pEndNew slotEnd 5 := by
        rw [hsplit5_join]; unfold activeSlotSuffixSep; simp
      refine Entails.trans (by rw [hnr5, ← hsuf5]; sep_frame)
        (step_blk43_to_36 (oldB3 := ibHdrByte idx remSlack) (newB3 := ibHdrByte idx newRemSlack)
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
            ptsToU8 (ptr - 3#64) .full (ibHdrByte idx remSlack) ∗ F)
          (by rw [envGet_succ_v4, envGet_zero_v4, val_as64_int64]; exact add_neg5_64 slotEnd)
          (by rw [envGet_zero_v4]; rfl) ?_)
      v4_pures
      refine Entails.trans (by sep_frame)
        (wpOps_store_uninit_u32_erased (addr := slotEnd - 4#64) (newV := BitVec.ofNat 32 newRemSlack)
          (P := ptsToU8 (slotEnd - 5#64) .full 0#8 ∗ ptsToU8 pEndNew .full 0#8 ∗
            ptsToUninit (pEndNew + 1#64) (newRemSlack - 6) ∗
            ptsToU8 (ptr - 3#64) .full (ibHdrByte idx remSlack) ∗ F)
          (by rw [envGet_succ_v4, envGet_zero_v4, val_as64_int64]; exact add_neg4_64 slotEnd)
          (by rw [envGet_zero_v4, trunc32_ofNat64 newRemSlack]) ?_)
      v4_pures
      refine wpOps_load_w8_keep (addr := ptr - 3#64) (dq := .full) (v := ibHdrByte idx remSlack)
        (by rw [envGet_zero_v4, val_as64_int64]; exact add_neg3_64 ptr)
        (by sep_frame; exact sepImp_intro (by sep_frame)) ?_
      v4_pures; apply wpOps_nil_erased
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
        (step_blk43_to_36 (oldB3 := ibHdrByte idx remSlack) (newB3 := ibHdrByte idx newRemSlack)
          (F := activeSlotSuffixSep pEndNew slotEnd newRemSlack ∗ F)
          (ibHdrByte_ge5_v4 hidx_lt32 hnr5_ge) hpost)

private theorem wp_realloc_shrink_inplace_40_at
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExitV4 : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {tailPost : List Val → SepProp}
    {st : MallocngState} {physAvail slotsAvail physExtra slotsExtra : Nat}
    {retiredIds : List Nat} {gPos idx allocId oldReq off : Nat}
    {ptr : BitVec 64} {bs : List (BitVec 8)} {info : BlockInfo}
    (hinv : MallocngStateInv st)
    (hcap : 4096 * st.metaAreas.length + (st.groups.map GroupDesc.physBytes).sum +
      physAvail + physExtra ≤ maxHeapPhysInit vg)
    (hP_next : P (inPlaceResizeState st gPos idx allocId bs.length off)
      physAvail physExtra slotsAvail slotsExtra)
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId oldReq off)
    (hsc48 : (st.groups[gPos]'hgPos).sc < 48)
    (hptr : ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off))
    (hptr_nz : ptr ≠ 0#64) (hptr_al : ptr.toNat % 16 = 0)
    (hlt_shrink : bs.length < oldReq)
    (hfit_max : bs.length ≤ ((st.groups[gPos]'hgPos).stride - 4) - 16 * off)
    (hnew_thr : bs.length ≤ 131051) :
    let g := st.groups[gPos]'hgPos
    let remSlack := (g.stride - 4) - (16 * off + oldReq)
    let maxReq := (g.stride - 4) - 16 * off
    let offset16 := idx * (g.stride / 16) + off
    (ptsTo ptr .full bs ∗
      ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
      ghostNatMapFrag γ allocId .full (encodeBlockInfo info) ∗
      ghostNatMapAuth γ st.allocTable ∗
      sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
      mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
      ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
      ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
      brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
      protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
      sepList (metaAreaSep st.secret) st.metaAreas ∗
      sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
      ptsTo (ptr - 4#64) .full (ibHeaderBytes idx remSlack offset16) ∗
      activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
      activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) (g.slotEndAddr idx) remSlack ∗
      groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
      sepList (slotSep g) (eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
      sepList (groupSepAt vg) (eraseAt st.groups gPos) ∗
      physMem (physAvail + physExtra) ∗ vaSlotsAt vg (slotsAvail + slotsExtra)) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg libc_realloc_l2 ab
      (fun rets => |==> (allocaRes libc_realloc_l2.allocas ab ∗
        reallocShrinkV4Post vg P γ pl bs physAvail slotsAvail rets))
      tailPost onExitV4 40
      [.int .w64 (BitVec.ofNat 64 bs.length), .int .w64 ptr,
       .int .w64 (BitVec.ofNat 64 maxReq), .int .w64 (BitVec.ofNat 64 idx),
       .int .w64 (g.slotEndAddr idx)] := by
  intro g remSlack maxReq offset16
  have hg_mem : g ∈ st.groups := List.getElem_mem hgPos
  have hgw : GroupWf st g := inv_groups_wf hinv g hg_mem
  have hsf := reallocSlotFacts_of_userAlloc hgw hidx hsl
  have hidx_lt32 : idx < 32 := Nat.lt_of_le_of_lt (Nat.le_trans hsf.idx_le_act hsf.act_le_last) hsf.last_lt32
  have hstr_lt : g.stride < 2 ^ 31 := hinv.stride_lt_2pow31 g hg_mem hsc48
  let newRemSlack := maxReq - bs.length
  have hfit_old : 16 * off + oldReq + 4 ≤ g.stride := hsf.fit_stride
  have hfit_max_g : bs.length ≤ (g.stride - 4) - 16 * off := hfit_max
  have hnewRem_eq : newRemSlack = (g.stride - 4) - (16 * off + bs.length) := by
    dsimp only [newRemSlack, maxReq]; omega
  have hnr_pos : 1 ≤ newRemSlack := by dsimp only [newRemSlack, maxReq]; omega
  have hmax_lt : maxReq < 2 ^ 31 := by dsimp only [maxReq]; omega
  have hnewRem_lt : newRemSlack < 2 ^ 31 := by dsimp only [newRemSlack]; omega
  let slotEnd := g.slotEndAddr idx
  let pEndOld := ptr + BitVec.ofNat 64 oldReq
  let pEndNew := ptr + BitVec.ofNat 64 bs.length
  have hva_lim_eq : PURE_USER_VA_LIMIT = USER_VA_LIMIT := rfl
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
    rw [hptr]; dsimp only [GroupDesc.slotAddr]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hptr_tn : ptr.toNat = g.groupAddr.toNat + 16 + idx * g.stride + 16 * off := by
    rw [hptr_g, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 16 + idx * g.stride + 16 * off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : g.groupAddr.toNat + (16 + idx * g.stride + 16 * off) < 2 ^ 64)]; omega
  have hptr_64 : ptr.toNat + bs.length ≤ 2 ^ 64 := by omega
  have hpEndOld_add : pEndOld + BitVec.ofNat 64 remSlack = slotEnd := by
    dsimp only [pEndOld, slotEnd]
    rw [hptr_g]; unfold GroupDesc.slotEndAddr
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2; dsimp only [remSlack]; rw [Nat.succ_mul idx g.stride]; omega
  have hpEndNew_eq_sub : slotEnd - BitVec.ofNat 64 newRemSlack = pEndNew := by
    have hadd : pEndNew + BitVec.ofNat 64 newRemSlack = slotEnd := by
      dsimp only [pEndNew, slotEnd]
      rw [hptr_g]; unfold GroupDesc.slotEndAddr
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2; rw [hnewRem_eq, Nat.succ_mul idx g.stride]; omega
    rw [← hadd, BitVec.add_sub_cancel]
  let st' := inPlaceResizeState st gPos idx allocId bs.length off
  let newInfo : BlockInfo := {
    ptr := g.slotAddr idx + BitVec.ofNat 64 (16 * off)
    reqSize := bs.length
    groupId := g.groupId
    slotIdx := idx
    offUnits := off
    sc := g.sc
    mapPages := g.mapPages
  }
  have ⟨hinv', htbl', hma_len', hphys_sum'⟩ :=
    inPlaceResize_inv (newReq := bs.length) hinv hgPos hidx hsl hsc48
      (by change bs.length < 131052; omega) (by dsimp only [g] at *; omega)
  have hrem_collapse := activeSlotSuffixSep_to_uninit pEndOld slotEnd (by dsimp only [remSlack]; omega) hpEndOld_add
  have huninit_merge :
      (ptsToUninit pEndNew (oldReq - bs.length) ∗ ptsToUninit pEndOld remSlack) =
      ptsToUninit pEndNew newRemSlack := by
    have ha1 : pEndNew + BitVec.ofNat 64 (oldReq - bs.length) = pEndOld := by
      dsimp only [pEndNew, pEndOld]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show bs.length + (oldReq - bs.length) = oldReq by omega]
    have hlen_eq : (oldReq - bs.length) + remSlack = newRemSlack := by
      dsimp only [remSlack, newRemSlack, maxReq]; omega
    rw [← ha1, ← ptsToUninit_add (by omega), hlen_eq]
  have hghost_upd :
      (ghostNatMapAuth γ st.allocTable ∗ ghostNatMapFrag γ allocId .full (encodeBlockInfo info)) ⊢
        |==> (ghostNatMapAuth γ st'.allocTable ∗ ghostNatMapFrag γ allocId .full (encodeBlockInfo newInfo)) := by
    rw [htbl']; exact ghostNatMap_update (γ := γ) (encodeBlockInfo info) (encodeBlockInfo newInfo)
  let RestInv : SepProp :=
    ptsTo ptr .full bs ∗
    ghostNatMapAuth γ st'.allocTable ∗
    ghostNatMapFrag γ allocId .full (encodeBlockInfo newInfo) ∗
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
    sepList (slotSep g) (eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
    sepList (groupSepAt vg) (eraseAt st.groups gPos) ∗
    physMem (physAvail + physExtra) ∗ vaSlotsAt vg (slotsAvail + slotsExtra)
  have hBupd_prep :
      (ptsTo ptr .full bs ∗
        ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
        ghostNatMapFrag γ allocId .full (encodeBlockInfo info) ∗
        ghostNatMapAuth γ st.allocTable ∗
        sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
        mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
        ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
        ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
        brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
        protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
        sepList (metaAreaSep st.secret) st.metaAreas ∗
        sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
        ptsTo (ptr - 4#64) .full (ibHeaderBytes idx remSlack offset16) ∗
        activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
        activeSlotSuffixSep pEndOld slotEnd remSlack ∗
        groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
        sepList (slotSep g) (eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
        sepList (groupSepAt vg) (eraseAt st.groups gPos) ∗
        physMem (physAvail + physExtra) ∗ vaSlotsAt vg (slotsAvail + slotsExtra)) ⊢
      |==> (ptsToUninit pEndNew newRemSlack ∗
        ptsToU8 (ptr - 3#64) .full (ibHdrByte idx remSlack) ∗ RestInv) := by
    rw [ibHeaderBytes_split_b3]
    have hboth :
        ((ghostNatMapAuth γ st.allocTable ∗ ghostNatMapFrag γ allocId .full (encodeBlockInfo info)) ∗
          activeSlotSuffixSep pEndOld slotEnd remSlack) ⊢
        |==> ((ghostNatMapAuth γ st'.allocTable ∗ ghostNatMapFrag γ allocId .full (encodeBlockInfo newInfo)) ∗
          ptsToUninit pEndOld remSlack) :=
      Entails.trans (sepConj_mono hghost_upd hrem_collapse) (bupd_sepConj _ _)
    let Frame : SepProp :=
      ptsTo ptr .full bs ∗
      ptsToUninit pEndNew (oldReq - bs.length) ∗
      sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
      mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
      ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
      ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
      brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
      protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
      sepList (metaAreaSep st.secret) st.metaAreas ∗
      sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
      ptsToU8 (ptr - 4#64) .full 0#8 ∗
      ptsToU8 (ptr - 3#64) .full (ibHdrByte idx remSlack) ∗
      ptsTo (ptr - 2#64) .full (leBytes16 (BitVec.ofNat 16 offset16)) ∗
      activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
      groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
      sepList (slotSep g) (eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
      sepList (groupSepAt vg) (eraseAt st.groups gPos) ∗
      physMem (physAvail + physExtra) ∗ vaSlotsAt vg (slotsAvail + slotsExtra)
    refine Entails.trans (show _ ⊢ ((ghostNatMapAuth γ st.allocTable ∗
        ghostNatMapFrag γ allocId .full (encodeBlockInfo info)) ∗
        activeSlotSuffixSep pEndOld slotEnd remSlack) ∗ Frame by dsimp only [Frame, pEndNew]; sep_frame) ?_
    refine Entails.trans (Entails.trans (sepConj_mono_left Frame hboth) (bupd_frame_r _ Frame)) (bupd_mono ?_)
    have hreord :
        (((ghostNatMapAuth γ st'.allocTable ∗ ghostNatMapFrag γ allocId .full (encodeBlockInfo newInfo)) ∗
          ptsToUninit pEndOld remSlack) ∗ Frame) ⊢
        ((ptsToUninit pEndNew (oldReq - bs.length) ∗ ptsToUninit pEndOld remSlack) ∗
         (ptsToU8 (ptr - 3#64) .full (ibHdrByte idx remSlack) ∗ RestInv)) := by
      dsimp only [Frame, RestInv]; sep_frame
    refine Entails.trans hreord ?_
    rw [huninit_merge]; exact Entails.rfl
  have hpost_reasm :
      (ptsToU8 (ptr - 3#64) .full (ibHdrByte idx newRemSlack) ∗
        activeSlotSuffixSep pEndNew slotEnd newRemSlack ∗ RestInv) ⊢
      |==> (allocaRes libc_realloc_l2.allocas ab ∗
        reallocShrinkV4Post vg P γ pl bs physAvail slotsAvail [.int .w64 ptr]) := by
    let g' : GroupDesc := { g with slots := g.slots.set idx (.userAlloc allocId bs.length off) }
    have hst'_eq : st' = { st with groups := st.groups.set gPos g' } := by
      simp [st', inPlaceResizeState, hgPos, g, g']
    have hptr_ga : ptr = g.slotAddr idx + BitVec.ofNat 64 (16 * off) := hptr
    have hpEnd_eq : g.slotAddr idx + BitVec.ofNat 64 (16 * off + bs.length) = pEndNew := by
      dsimp only [pEndNew]; rw [hptr_ga, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hslot'_eq :
        (ptsToU8 (ptr - 4#64) .full 0#8 ∗
          ptsToU8 (ptr - 3#64) .full (ibHdrByte idx newRemSlack) ∗
          ptsTo (ptr - 2#64) .full (leBytes16 (BitVec.ofNat 16 offset16)) ∗
          activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
          activeSlotSuffixSep pEndNew slotEnd newRemSlack) =
        slotSep g (.userAlloc allocId bs.length off, idx) := by
      have hib := ibHeaderBytes_split_b3 ptr idx newRemSlack offset16
      have hexp := activeSlotPrefixSep_expose_ibHdr (g.slotAddr idx) idx newRemSlack (idx * (g.stride / 16)) off
      dsimp only at hexp; rw [← hptr_ga] at hexp
      unfold slotSep; dsimp only [offset16, slotEnd] at hib ⊢
      rw [hpEnd_eq, ← hnewRem_eq, hexp, hib]; exact Entails.antisymm (by sep_frame) (by sep_frame)
    have hgroups_eq :
        (slotSep g (.userAlloc allocId bs.length off, idx) ∗ groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
          sepList (slotSep g) (eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
          sepList (groupSepAt vg) (eraseAt st.groups gPos)) =
        sepList (groupSepAt vg) st'.groups := by
      rw [hst'_eq]; dsimp only
      have hrep := groupSepAt_replace_slot (vg := vg) g idx hidx (.userAlloc allocId bs.length off)
      change _ = sepList (groupSepAt vg) (st.groups.set gPos g')
      rw [← sepList_set (groupSepAt vg) st.groups gPos hgPos g']; unfold eraseAt at hrep ⊢
      rw [← hrep]; exact Entails.antisymm (by sep_frame) (by sep_frame)
    have hctx_eq : mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st =
        mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st' := by
      rw [hst'_eq]; exact (mallocCtxSep_set_group _ st gPos hgPos g' rfl rfl).symm
    have hblk_intro : ghostNatMapFrag γ allocId .full (encodeBlockInfo newInfo) ⊢
        MallocngBlock γ ptr bs.length := by
      unfold MallocngBlock
      refine Entails.trans ?_ (sepExists_intro _ allocId)
      refine Entails.trans ?_ (sepExists_intro _ newInfo)
      exact pure_sepConj_intro_left ⟨hptr_nz, hptr_al, hptr_64, hptr_ga.symm, rfl⟩ Entails.rfl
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
        MallocngHeapPAt vg P γ pl physAvail slotsAvail := by
      unfold MallocngHeapPAt
      refine Entails.trans ?_ (sepExists_intro _ st')
      refine Entails.trans ?_ (sepExists_intro _ physExtra)
      refine Entails.trans ?_ (sepExists_intro _ slotsExtra)
      refine Entails.trans ?_ (sepExists_intro _ retiredIds)
      have hcap' : 4096 * st'.metaAreas.length + (st'.groups.map GroupDesc.physBytes).sum +
          physAvail + physExtra ≤ maxHeapPhysInit vg := by
        rw [hma_len', hphys_sum']; omega
      refine pure_sepConj_intro_left ⟨hinv', hcap', hP_next⟩ ?_
      rw [hst'_eq]; dsimp only; exact Entails.rfl
    dsimp only [RestInv]; rw [hctx_eq]
    have hreord1 :
        (ptsToU8 (ptr - 3#64) .full (ibHdrByte idx newRemSlack) ∗
          activeSlotSuffixSep pEndNew slotEnd newRemSlack ∗
          ptsTo ptr .full bs ∗
          ghostNatMapAuth γ st'.allocTable ∗
          ghostNatMapFrag γ allocId .full (encodeBlockInfo newInfo) ∗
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
          sepList (slotSep g) (eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
          sepList (groupSepAt vg) (eraseAt st.groups gPos) ∗
          physMem (physAvail + physExtra) ∗ vaSlotsAt vg (slotsAvail + slotsExtra)) ⊢
        (ghostNatMapFrag γ allocId .full (encodeBlockInfo newInfo) ∗
          ((ptsToU8 (ptr - 4#64) .full 0#8 ∗
            ptsToU8 (ptr - 3#64) .full (ibHdrByte idx newRemSlack) ∗
            ptsTo (ptr - 2#64) .full (leBytes16 (BitVec.ofNat 16 offset16)) ∗
            activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
            activeSlotSuffixSep pEndNew slotEnd newRemSlack) ∗
           groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
           sepList (slotSep g) (eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
           sepList (groupSepAt vg) (eraseAt st.groups gPos)) ∗
          (ptsTo ptr .full bs ∗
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
        (ptsTo ptr .full bs ∗ MallocngBlock γ ptr bs.length) by sep_frame) ?_
    refine Entails.trans (sepConj_mono_left _ hheap_intro) ?_
    refine Entails.trans ?_ (bupd_intro _)
    have halloc : allocaRes libc_realloc_l2.allocas ab = emp := rfl
    rw [halloc, emp_sepConj]
    unfold reallocShrinkV4Post
    refine Entails.trans ?_ (sepExists_intro _ ptr)
    refine Entails.trans ?_ (sepExists_intro _ physAvail)
    refine Entails.trans ?_ (sepExists_intro _ slotsAvail)
    exact pure_sepConj_intro_left ⟨rfl, hptr_nz, hptr_64, Nat.sub_le _ _, Nat.sub_le _ _⟩ (by sep_frame)
  have hsub_nr : BitVec.zeroExtend W.w64.bits
      (BitVec.truncate W.w32.bits (BitVec.ofNat 64 maxReq) -
       BitVec.truncate W.w32.bits (BitVec.ofNat 64 bs.length)) =
      BitVec.ofNat 64 newRemSlack := by
    rw [trunc32_ofNat64 maxReq, trunc32_ofNat64 bs.length]
    have hsub32 : BitVec.ofNat 32 maxReq - BitVec.ofNat 32 bs.length = BitVec.ofNat 32 newRemSlack := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp; omega))]
      simp [newRemSlack]; omega
    rw [hsub32]; exact zext32_ofNat64 (by omega)
  refine wpBlockTerm_step_erased_env (blkId := 40) (by rfl) (by v4_rev) ?_
  v4_pures; apply wpOps_nil_erased
  have hneq_f : (BitVec.truncate W.w32.bits (BitVec.ofNat 64 maxReq) ==
      BitVec.truncate W.w32.bits (BitVec.ofNat 64 bs.length)) = false := by
    rw [trunc32_ofNat64 maxReq, trunc32_ofNat64 bs.length, beq_eq_false_iff_ne]
    intro h; have htn := congrArg BitVec.toNat h
    simp at htn; omega
  refine realloc_wpTerm_condBr_false (by v4_cond; exact hneq_f)
    (by v4_args_norm; rw [hsub_nr]) ?_
  exact step_blk41_slack hidx_lt32 hnr_pos hnewRem_lt hpEndNew_eq_sub hBupd_prep hpost_reasm

/-! ## 4. V4 `MMAP_SC` Same-Page & Shrinking `mremap` (`blk 45 .. blk 53`) -/

private theorem step_mremap_blk52_to_36 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExitV4 : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {post tailPost : List Val → SepProp}
    {F : SepProp} {newPtr : BitVec 64} {remSlack newRemSlack : Nat} {tag64 : BitVec 64}
    (htag : BitVec.truncate 8 (BitVec.truncate W.w32.bits tag64) = ibHdrByte 0 newRemSlack)
    (hpost : (ptsToU8 (newPtr - 3#64) .full (ibHdrByte 0 newRemSlack) ∗ F) ⊢
      post [.int .w64 newPtr]) :
    (ptsToU8 (newPtr - 3#64) .full (ibHdrByte 0 remSlack) ∗ F) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg libc_realloc_l2 ab post tailPost onExitV4 52
      [.int .w64 newPtr, .int .w64 tag64] := by
  refine wpBlockTerm_step_erased_env (blkId := 52) (by rfl) (by v4_rev) ?_
  v4_pures
  refine wpOps_load_w8_keep (addr := newPtr - 3#64) (dq := .full) (v := ibHdrByte 0 remSlack)
    (by rw [envGet_zero_v4, val_as64_int64]; exact add_neg3_64 newPtr)
    (by sep_frame; exact sepImp_intro (by sep_frame)) ?_
  v4_pures
  refine wpOps_store_u8_erased (addr := newPtr - 3#64)
    (oldV := ibHdrByte 0 remSlack) (newV := ibHdrByte 0 newRemSlack)
    (by rw [envGet_succ_v4, envGet_zero_v4, val_as64_int64]; exact add_neg3_64 newPtr)
    (by rw [envGet_zero_v4, ibHdrByte_and1f_zext32 (by decide), mremap_ibHdrByte_eq_tag htag]) ?_
  apply wpOps_nil_erased
  refine realloc_wpTerm_br_eq (by v4_args) ?_
  exact wp_realloc_epilogue_36_gen hpost

private theorem step_mremap_slack_50_to_36 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExitV4 : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {post tailPost : List Val → SepProp}
    {F : SepProp} {newPtr pEndNew newEndAll : BitVec 64} {remSlack newRemSlack : Nat}
    (hnr_pos : 1 ≤ newRemSlack) (hnr_lt : newRemSlack < 4096)
    (hpEndNew_sub : newEndAll - BitVec.ofNat 64 newRemSlack = pEndNew)
    (hpost : (ptsToU8 (newPtr - 3#64) .full (ibHdrByte 0 newRemSlack) ∗
      activeSlotSuffixSep pEndNew newEndAll newRemSlack ∗ F) ⊢ post [.int .w64 newPtr]) :
    (ptsToUninit pEndNew newRemSlack ∗
      ptsToU8 (newPtr - 3#64) .full (ibHdrByte 0 remSlack) ∗ F) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg libc_realloc_l2 ab post tailPost onExitV4 50
      [.int .w64 (BitVec.ofNat 64 newRemSlack), .int .w64 newPtr, .int .w64 newEndAll] := by
  have hu_split : ptsToUninit pEndNew newRemSlack =
      (ptsToUninit pEndNew 1 ∗ ptsToUninit (pEndNew + 1#64) (newRemSlack - 1)) := by
    conv => lhs; rw [show newRemSlack = 1 + (newRemSlack - 1) by omega]
    rw [ptsToUninit_add (by omega)]
  have haddr_strb : newEndAll +
      BitVec.signExtend W.w64.bits (0#32 - BitVec.truncate W.w32.bits (BitVec.ofNat 64 newRemSlack)) =
      pEndNew := by
    rw [trunc32_ofNat64 newRemSlack]
    change newEndAll + (0#32 - BitVec.ofNat 32 newRemSlack).signExtend 64 = pEndNew
    rw [neg32_sxtw_mremap hnr_pos hnr_lt, hpEndNew_sub]
  rw [hu_split]
  refine wpBlockTerm_step_erased_env (blkId := 50) (by rfl) (by v4_rev) ?_
  v4_pures
  refine Entails.trans (by sep_frame)
    (wpOps_store_uninit_u8_erased (addr := pEndNew) (newV := 0#8)
      (P := ptsToUninit (pEndNew + 1#64) (newRemSlack - 1) ∗
        ptsToU8 (newPtr - 3#64) .full (ibHdrByte 0 remSlack) ∗ F)
      (by rw [envGet_succ_v4, envGet_zero_v4, val_as64_int64]; exact haddr_strb)
      (by rw [envGet_zero_v4]; rfl) ?_)
  v4_pures; apply wpOps_nil_erased
  by_cases hnr4 : newRemSlack ≤ 4
  · refine realloc_wpTerm_condBr_true
      (by v4_cond; rw [trunc32_ofNat64 newRemSlack, sle32_4_ofNat hnr_lt, decide_eq_true hnr4])
      (by v4_args_norm; rw [trunc32_ofNat64 newRemSlack, shl32_5_mod]) ?_
    have hsuf_eq : (ptsToU8 pEndNew .full 0#8 ∗ ptsToUninit (pEndNew + 1#64) (newRemSlack - 1)) =
        activeSlotSuffixSep pEndNew newEndAll newRemSlack := by
      unfold activeSlotSuffixSep ptsToU8
      simp [beq_false_of_ne (by omega : newRemSlack ≠ 0), hnr4]
    refine Entails.trans (by rw [← hsuf_eq]; sep_frame)
      (step_mremap_blk52_to_36 (F := activeSlotSuffixSep pEndNew newEndAll newRemSlack ∗ F)
        (mremap_tag_le4_tr8 hnr_pos hnr4) hpost)
  · have hnr5_ge : 5 ≤ newRemSlack := by omega
    refine realloc_wpTerm_condBr_false
      (by v4_cond; rw [trunc32_ofNat64 newRemSlack, sle32_4_ofNat hnr_lt, decide_eq_false hnr4])
      (by v4_args) ?_
    refine wpBlockTerm_step_erased_env (blkId := 51) (by rfl) (by v4_rev) ?_
    v4_pures
    have hsplit5_join : ∀ v : BitVec 32,
        (ptsToU8 (newEndAll - 5#64) .full 0#8 ∗ ptsToU32 (newEndAll - 4#64) .full v) =
        ptsTo (newEndAll - 5#64) .full ([0#8] ++ leBytes32 v) := by
      intro v; unfold ptsToU8 ptsToU32
      have hsub4 : newEndAll - 4#64 =
          (newEndAll - 5#64) + BitVec.ofNat 64 ([0#8] : List (BitVec 8)).length := by
        dsimp only [List.length]; exact (sub5_add1_eq_sub4 newEndAll).symm
      rw [hsub4]; exact (ptsTo_append (by simp)).symm
    by_cases hnr5 : newRemSlack = 5
    · have hp5 : pEndNew = newEndAll - 5#64 := by rw [← hpEndNew_sub, hnr5]
      have hu4 : ptsToUninit (pEndNew + 1#64) (newRemSlack - 1) = ptsToUninit (newEndAll - 4#64) 4 := by
        rw [hp5, sub5_add1_eq_sub4 newEndAll, hnr5]
      rw [hu4, hp5]
      refine wpOps_store_u8_erased (addr := newEndAll - 5#64) (oldV := 0#8) (newV := 0#8)
        (by rw [envGet_succ_v4, envGet_zero_v4, val_as64_int64]; exact add_neg5_64 newEndAll)
        (by rw [envGet_zero_v4]; rfl) ?_
      v4_pures
      refine Entails.trans (by sep_frame)
        (wpOps_store_uninit_u32_erased (addr := newEndAll - 4#64) (newV := BitVec.ofNat 32 newRemSlack)
          (P := ptsToU8 (newEndAll - 5#64) .full 0#8 ∗
            ptsToU8 (newPtr - 3#64) .full (ibHdrByte 0 remSlack) ∗ F)
          (by rw [envGet_succ_v4, envGet_zero_v4, val_as64_int64]; exact add_neg4_64 newEndAll)
          (by rw [envGet_zero_v4, trunc32_ofNat64 newRemSlack]) ?_)
      apply wpOps_nil_erased
      refine realloc_wpTerm_br_eq (by v4_args) ?_
      have hsuf5 : (ptsToU8 (newEndAll - 5#64) .full 0#8 ∗
          ptsToU32 (newEndAll - 4#64) .full (BitVec.ofNat 32 5)) =
          activeSlotSuffixSep pEndNew newEndAll 5 := by
        rw [hsplit5_join]; unfold activeSlotSuffixSep; simp
      refine Entails.trans (by rw [hnr5, ← hsuf5]; sep_frame)
        (step_mremap_blk52_to_36 (F := activeSlotSuffixSep pEndNew newEndAll newRemSlack ∗ F)
          (mremap_tag_ge5_tr8 hnr5_ge) hpost)
    · have hnr6 : 6 ≤ newRemSlack := by omega
      have hu6 : ptsToUninit (pEndNew + 1#64) (newRemSlack - 1) =
          (ptsToUninit (pEndNew + 1#64) (newRemSlack - 6) ∗
            ptsToUninit (newEndAll - 5#64) 1 ∗ ptsToUninit (newEndAll - 4#64) 4) := by
        have h1 : newRemSlack - 1 = (newRemSlack - 6) + 5 := by omega
        have h2 : (pEndNew + 1#64) + BitVec.ofNat 64 (newRemSlack - 6) = newEndAll - 5#64 := by
          rw [← hpEndNew_sub]; exact sub_add1_add_sub6_eq_sub5 hnr6
        rw [h1, ptsToUninit_add (by omega), h2, show (5 : Nat) = 1 + 4 from rfl,
          ptsToUninit_add (by decide), sub5_add1_eq_sub4 newEndAll]
      rw [hu6]
      refine Entails.trans (by sep_frame)
        (wpOps_store_uninit_u8_erased (addr := newEndAll - 5#64) (newV := 0#8)
          (P := ptsToU8 pEndNew .full 0#8 ∗ ptsToUninit (pEndNew + 1#64) (newRemSlack - 6) ∗
            ptsToUninit (newEndAll - 4#64) 4 ∗
            ptsToU8 (newPtr - 3#64) .full (ibHdrByte 0 remSlack) ∗ F)
          (by rw [envGet_succ_v4, envGet_zero_v4, val_as64_int64]; exact add_neg5_64 newEndAll)
          (by rw [envGet_zero_v4]; rfl) ?_)
      v4_pures
      refine Entails.trans (by sep_frame)
        (wpOps_store_uninit_u32_erased (addr := newEndAll - 4#64) (newV := BitVec.ofNat 32 newRemSlack)
          (P := ptsToU8 (newEndAll - 5#64) .full 0#8 ∗ ptsToU8 pEndNew .full 0#8 ∗
            ptsToUninit (pEndNew + 1#64) (newRemSlack - 6) ∗
            ptsToU8 (newPtr - 3#64) .full (ibHdrByte 0 remSlack) ∗ F)
          (by rw [envGet_succ_v4, envGet_zero_v4, val_as64_int64]; exact add_neg4_64 newEndAll)
          (by rw [envGet_zero_v4, trunc32_ofNat64 newRemSlack]) ?_)
      apply wpOps_nil_erased
      refine realloc_wpTerm_br_eq (by v4_args) ?_
      have hsuf6 :
          (ptsToU8 pEndNew .full 0#8 ∗ ptsToUninit (pEndNew + 1#64) (newRemSlack - 6) ∗
            ptsToU8 (newEndAll - 5#64) .full 0#8 ∗
            ptsToU32 (newEndAll - 4#64) .full (BitVec.ofNat 32 newRemSlack)) =
          activeSlotSuffixSep pEndNew newEndAll newRemSlack := by
        unfold activeSlotSuffixSep
        simp only [beq_false_of_ne (by omega : newRemSlack ≠ 0), show ¬(newRemSlack ≤ 4) by omega,
          beq_false_of_ne (by omega : newRemSlack ≠ 5), Bool.false_eq_true, ↓reduceIte]
        rw [← hsplit5_join]; dsimp only [ptsToU8]
      refine Entails.trans (by rw [← hsuf6]; sep_frame)
        (step_mremap_blk52_to_36 (F := activeSlotSuffixSep pEndNew newEndAll newRemSlack ∗ F)
          (mremap_tag_ge5_tr8 hnr5_ge) hpost)

private def mremapHeapTail (vg : VaGranularity) (γ : GName) (pl : LinkPlacement)
    (st : MallocngState) (retiredIds : List Nat)
    (physRem physExtra slotsRem slotsExtra : Nat) : SepProp :=
  sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
  mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
  ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
  ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
  brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
  protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
  sepList (metaAreaSep st.secret) st.metaAreas ∗
  sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
  physMem (physRem + physExtra) ∗ vaSlotsAt vg (slotsRem + slotsExtra)

private theorem mremapHeapTail_intro_heap {st : MallocngState}
    {gPos allocId newReq off newPages : Nat} {newBase : BitVec 64} {retiredIds : List Nat}
    {physRem physExtra slotsRem slotsExtra : Nat}
    (hgPos : gPos < st.groups.length)
    (hinv' : MallocngStateInv (mremapResizeState st gPos newBase newPages allocId newReq off))
    (hcap' : 4096 * (mremapResizeState st gPos newBase newPages allocId newReq off).metaAreas.length +
      ((mremapResizeState st gPos newBase newPages allocId newReq off).groups.map GroupDesc.physBytes).sum +
      physRem + physExtra ≤ maxHeapPhysInit vg)
    (hP_next : P (mremapResizeState st gPos newBase newPages allocId newReq off)
      physRem physExtra slotsRem slotsExtra) :
    let st' := mremapResizeState st gPos newBase newPages allocId newReq off
    (ghostNatMapAuth γ st'.allocTable ∗
      sepList (groupSepAt vg) st'.groups ∗
      mremapHeapTail vg γ pl st retiredIds physRem physExtra slotsRem slotsExtra) ⊢
    MallocngHeapPAt vg P γ pl physRem slotsRem := by
  intro st'
  let g := st.groups[gPos]'hgPos
  let g' := mremapResizeGroup g newBase newPages allocId newReq off
  have hst'_eq : st' = { st with groups := st.groups.set gPos g' } := by
    dsimp only [st', mremapResizeState, g, g']
    rw [List.getElem?_eq_getElem hgPos]
  have hctx_eq : mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st =
      mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st' := by
    rw [hst'_eq]
    exact (mallocCtxSep_set_group (pl.atomAddr malloc_contextAtom.id) st gPos hgPos g' rfl rfl).symm
  unfold MallocngHeapPAt mremapHeapTail
  refine Entails.trans ?_ (sepExists_intro _ st')
  refine Entails.trans ?_ (sepExists_intro _ physExtra)
  refine Entails.trans ?_ (sepExists_intro _ slotsExtra)
  refine Entails.trans ?_ (sepExists_intro _ retiredIds)
  refine pure_sepConj_intro_left ⟨hinv', hcap', hP_next⟩ ?_
  rw [hctx_eq, hst'_eq]
  sep_frame

private theorem step_shrink_mremap_commit_49_at
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExitV4 : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {tailPost : List Val → SepProp}
    {st : MallocngState} {physRem slotsRem physAvail slotsAvail physExtra slotsExtra : Nat}
    {retiredIds : List Nat} {gPos allocId oldReq off newPages : Nat}
    {newBase : BitVec 64} {activeByte : BitVec 8}
    {bs : List (BitVec 8)} {info : BlockInfo} {P_suf : SepProp}
    (hinv : MallocngStateInv st)
    (hgPos : gPos < st.groups.length)
    (hidx0 : 0 < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[0]'hidx0 = .userAlloc allocId oldReq off)
    (hsc63 : (st.groups[gPos]'hgPos).sc = MMAP_SC)
    (hact_byte : activeByte &&& 0x1f#8 = BitVec.ofNat 8 ((st.groups[gPos]'hgPos).activeIdx % 32))
    (hnew_pg : newPages * 4096 = mmapAllocPageBytes bs.length (16 * off))
    (haddr_min : PURE_MMAP_MIN_ADDR ≤ newBase.toNat)
    (haddr_pg : newBase.toNat % 4096 = 0)
    (haddr_va : newBase.toNat + newPages * 4096 ≤ PURE_USER_VA_LIMIT)
    (hcap_new : 4096 * st.metaAreas.length +
      ((st.groups.map GroupDesc.physBytes).sum + newPages * 4096 -
        (st.groups[gPos]'hgPos).mapPages * 4096) + physRem + physExtra ≤ maxHeapPhysInit vg)
    (hP_next : P (mremapResizeState st gPos newBase newPages allocId bs.length off)
      physRem physExtra slotsRem slotsExtra)
    (hb_phys : physAvail - reallocPhysCost bs.length ≤ physRem)
    (hb_slots : slotsAvail - reallocSlotsCost bs.length ≤ slotsRem)
    (hnew_max : bs.length ≤ MAX_MALLOC_REQ)
    (hSufBupd : P_suf ⊢ |==> ptsToUninit ((newBase + 16#64 + BitVec.ofNat 64 (16 * off)) + BitVec.ofNat 64 bs.length)
      (newPages * 4096 - (16 + 16 * off + bs.length))) :
    let g := st.groups[gPos]'hgPos
    let remSlack := (g.stride - 4) - (16 * off + oldReq)
    let newLen := newPages * 4096
    (mmapPrefixAt g.metaAddr activeByte remSlack off bs newBase ∗
      P_suf ∗
      anonRange newBase newLen ∗
      vmaTokenAt vg newBase newLen ∗
      groupMetaOnlySep g ∗
      sepList (groupSepAt vg) (eraseAt st.groups gPos) ∗
      ghostNatMapFrag γ allocId .full (encodeBlockInfo info) ∗
      ghostNatMapAuth γ st.allocTable ∗
      mremapHeapTail vg γ pl st retiredIds physRem physExtra slotsRem slotsExtra) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg libc_realloc_l2 ab
      (fun rets => |==> (allocaRes libc_realloc_l2.allocas ab ∗
        reallocShrinkV4Post vg P γ pl bs physAvail slotsAvail rets))
      tailPost onExitV4 49
      [.int .w64 newBase, .int .w64 (BitVec.ofNat 64 bs.length),
       .int .w64 (BitVec.ofNat 64 (16 * off)), .int .w64 g.metaAddr, .int .w64 0#64,
       .int .w64 (BitVec.ofNat 64 (bs.length + 4115 + 16 * off)), .int .w64 (BitVec.ofNat 64 newLen)] := by
  intro g remSlack newLen
  have hg_mem : g ∈ st.groups := List.getElem_mem hgPos
  have hgw : GroupWf st g := inv_groups_wf hinv g hg_mem
  have hsf := reallocSlotFacts_of_userAlloc hgw hidx0 hsl
  obtain ⟨hlast0, _, _⟩ := hgw.2.2.2.2.2.2.2.2.2.1 hsc63
  have hva_val : PURE_USER_VA_LIMIT = 2 ^ 48 := rfl
  have hmax_req_val : MAX_MALLOC_REQ < 2 ^ 63 := by decide
  have hnewLen_ge := mmapAllocPageBytes_ge bs.length (16 * off)
  have hnewLen_sl := mmapAllocPageBytes_slack_lt_page bs.length (16 * off)
  rw [← hnew_pg] at hnewLen_ge hnewLen_sl
  have hnp_pos : 0 < newPages := by omega
  have hnp_lt52 : newPages < 2 ^ 52 := by omega
  have hcap0 : 4096 * st.metaAreas.length +
      ((st.groups.map GroupDesc.physBytes).sum + newPages * 4096 - g.mapPages * 4096) ≤
        MAX_HEAP_PHYS_INIT := by
    have hvg_le : maxHeapPhysInit vg ≤ MAX_HEAP_PHYS_INIT := by cases vg <;> decide
    dsimp only [g]; omega
  have ⟨hinv', htbl', hma_len', hphys_sum'⟩ :=
    mremapResize_inv hinv hgPos hidx0 hsl hsc63 hnew_pg haddr_min haddr_pg haddr_va hcap0
  let g' := mremapResizeGroup g newBase newPages allocId bs.length off
  let st' := mremapResizeState st gPos newBase newPages allocId bs.length off
  let newPtr := newBase + 16#64 + BitVec.ofNat 64 (16 * off)
  let newInfo : BlockInfo := {
    ptr := g'.slotAddr 0 + BitVec.ofNat 64 (16 * off)
    reqSize := bs.length
    groupId := g.groupId
    slotIdx := 0
    offUnits := off
    sc := MMAP_SC
    mapPages := newPages
  }
  have hnewPtr_eq : g'.slotAddr 0 + BitVec.ofNat 64 (16 * off) = newPtr := by
    unfold GroupDesc.slotAddr; dsimp only [g', mremapResizeGroup, newPtr]; simp
  have hstr_new : g'.stride = newLen - 16 := by
    unfold GroupDesc.stride; dsimp only [g', mremapResizeGroup, newLen]
    rw [hsc63]; exact groupStride_mmap
  let newMaxReq := (newLen - 20) - 16 * off
  let newRemSlack := newMaxReq - bs.length
  have hnr_eq : newRemSlack = (g'.stride - 4) - (16 * off + bs.length) := by omega
  have hnr_lt : newRemSlack < 4096 := by omega
  let newEndAll := newBase + BitVec.ofNat 64 (newLen - 4)
  let pEndNew := newPtr + BitVec.ofNat 64 bs.length
  have hslotEnd_eq : g'.slotEndAddr 0 = newEndAll := by
    unfold GroupDesc.slotEndAddr
    rw [hstr_new]; dsimp only [g', mremapResizeGroup, newEndAll]; congr 2; omega
  have hpEndNew_add : pEndNew + BitVec.ofNat 64 newRemSlack = newEndAll := by
    dsimp only [pEndNew, newPtr, newEndAll]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  have hpEndNew_sub : newEndAll - BitVec.ofNat 64 newRemSlack = pEndNew := by
    rw [← hpEndNew_add, BitVec.add_sub_cancel]
  have hnewPtr_tn : newPtr.toNat = newBase.toNat + 16 + 16 * off := by
    dsimp only [newPtr]; rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 16 + 16 * off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : newBase.toNat + (16 + 16 * off) < 2 ^ 64)]; omega
  have hnewPtr_nz : newPtr ≠ 0#64 := by
    intro h0; have := congrArg BitVec.toNat h0
    have hmin_v : PURE_MMAP_MIN_ADDR = 65536 := rfl
    rw [hnewPtr_tn] at this
    change newBase.toNat + 16 + 16 * off = 0 at this; omega
  have hnewPtr_al : newPtr.toNat % 16 = 0 := by rw [hnewPtr_tn]; omega
  have hnewPtr_64 : newPtr.toNat + bs.length ≤ 2 ^ 64 := by
    have : USER_VA_LIMIT < 2 ^ 64 := by decide
    have : PURE_USER_VA_LIMIT = USER_VA_LIMIT := rfl
    rw [hnewPtr_tn]; omega
  have huninit_split :
      ptsToUninit pEndNew (newLen - (16 + 16 * off + bs.length)) =
      (ptsToUninit pEndNew newRemSlack ∗ ptsToUninit newEndAll 1 ∗ ptsToUninit (newEndAll + 1#64) 3) := by
    have hlen_sum : newLen - (16 + 16 * off + bs.length) = newRemSlack + (1 + 3) := by omega
    conv => lhs; rw [hlen_sum]
    rw [ptsToUninit_add (by omega), hpEndNew_add, ptsToUninit_add (by decide)]
  let flags := packMetaFlags g.lastIdx g.freeable g.sc g.mapPages
  let newFlags := packMetaFlags g.lastIdx g.freeable g.sc newPages
  let MetaOther : SepProp :=
    ptsToU64 g.metaAddr .full g.prevMeta ∗
    ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
    ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
    ptsToU32 (g.metaAddr + 28#64) .full g.freedMask
  let HdrNew : SepProp :=
    ptsToU64 newBase .full g.metaAddr ∗
    ptsTo (newBase + 8#64) .full [activeByte] ∗
    ptsToUninit (newBase + 9#64) 3
  let SlotStatic : SepProp :=
    activeSlotOuterPrefixSep (newBase + 16#64) off ∗
    ptsToU8 (newPtr - 4#64) .full 0#8 ∗
    ptsTo (newPtr - 2#64) .full (leBytes16 (BitVec.ofNat 16 off))
  let TailRest : SepProp :=
    ptsToUninit (newEndAll + 1#64) 3 ∗ anonRange newBase newLen ∗ vmaTokenAt vg newBase newLen
  let RestM : SepProp :=
    MetaOther ∗ HdrNew ∗ SlotStatic ∗ TailRest ∗ ptsTo newPtr .full bs ∗
    sepList (groupSepAt vg) (eraseAt st.groups gPos) ∗
    ghostNatMapFrag γ allocId .full (encodeBlockInfo newInfo) ∗
    ghostNatMapAuth γ st'.allocTable ∗
    mremapHeapTail vg γ pl st retiredIds physRem physExtra slotsRem slotsExtra
  have hpost_reasm :
      (ptsToU8 (newPtr - 3#64) .full (ibHdrByte 0 newRemSlack) ∗
        activeSlotSuffixSep pEndNew newEndAll newRemSlack ∗
        ptsToU64 (g.metaAddr + 16#64) .full newBase ∗
        ptsToU64 (g.metaAddr + 32#64) .full newFlags ∗
        ptsToU8 newEndAll .full 0#8 ∗ RestM) ⊢
      |==> (allocaRes libc_realloc_l2.allocas ab ∗
        reallocShrinkV4Post vg P γ pl bs physAvail slotsAvail [.int .w64 newPtr]) := by
    have hmeta'_in :
        (MetaOther ∗ ptsToU64 (g.metaAddr + 16#64) .full newBase ∗
          ptsToU64 (g.metaAddr + 32#64) .full newFlags) ⊢ groupMetaOnlySep g' := by
      dsimp only [MetaOther]; unfold groupMetaOnlySep
      dsimp only [g', mremapResizeGroup, newFlags]; sep_frame
    have hhdr'_in : HdrNew ⊢ groupHdrOnlySep g' := by
      dsimp only [HdrNew]; unfold groupHdrOnlySep; dsimp only [g', mremapResizeGroup]
      refine sepConj_mono_right _ (sepConj_mono_left _ ?_)
      exact Entails.trans (pure_sepConj_intro_left hact_byte Entails.rfl)
        (sepExists_intro (fun ab => ⌜ab &&& 0x1f#8 = BitVec.ofNat 8 (g.activeIdx % 32)⌝ ∗
          ptsTo (newBase + 8#64) .full [ab]) activeByte)
    have htail'_eq : (ptsToU8 newEndAll .full 0#8 ∗ TailRest) = groupTailSepAt vg g' := by
      dsimp only [TailRest]; unfold groupTailSepAt ptsToU8
      have hmp' : 0 < g'.mapPages := hnp_pos
      have hgl' : g'.lastIdx = 0 := hlast0
      have hend' : g'.groupAddr + BitVec.ofNat 64 (12 + (g'.lastIdx + 1) * g'.stride) = newEndAll := by
        rw [← hslotEnd_eq]; unfold GroupDesc.slotEndAddr; rw [hgl']
      have hrem3 : g'.mapPages * 4096 - (13 + (g'.lastIdx + 1) * g'.stride) = 3 := by
        have hmp_val : g'.mapPages = newPages := rfl
        rw [hgl', Nat.zero_add, Nat.one_mul, hstr_new, hmp_val]; omega
      simp only [hmp', ↓reduceIte, hend', hrem3]
      dsimp only [g', mremapResizeGroup, newLen]
    have hslots'_in :
        (SlotStatic ∗ ptsToU8 (newPtr - 3#64) .full (ibHdrByte 0 newRemSlack) ∗
          activeSlotSuffixSep pEndNew newEndAll newRemSlack) ⊢
        sepList (slotSep g') g'.slots.zipIdx := by
      have hg's : g'.slots = [.userAlloc allocId bs.length off] := rfl
      rw [hg's]; simp only [List.zipIdx, sepList, slotSep, Nat.zero_mul, sepConj_emp]
      dsimp only [SlotStatic]
      have hsa0 : g'.slotAddr 0 = newBase + 16#64 := by
        unfold GroupDesc.slotAddr; dsimp only [g', mremapResizeGroup]; simp
      rw [hsa0, hslotEnd_eq, ← hnr_eq]
      unfold activeSlotPrefixSep; dsimp only [pEndNew, newPtr]
      rw [Nat.zero_add, BitVec.add_assoc (newBase + 16#64), ← BitVec.ofNat_add]
      by_cases hoff0 : off = 0
      · subst hoff0; unfold activeSlotOuterPrefixSep; simp only [Nat.mul_zero, BitVec.add_zero, beq_self_eq_true, ↓reduceIte]
        rw [ibHeaderBytes0_split (newBase + 16#64) newRemSlack 0]; sep_frame
      · unfold activeSlotOuterPrefixSep; simp only [beq_false_of_ne hoff0, Bool.false_eq_true, ↓reduceIte]
        rw [ibHeaderBytes0_split (newBase + 16#64 + BitVec.ofNat 64 (16 * off)) newRemSlack off]; sep_frame
    have hgroups_eq : (groupSepAt vg g' ∗ sepList (groupSepAt vg) (eraseAt st.groups gPos)) =
        sepList (groupSepAt vg) st'.groups := by
      have hst'_g : st'.groups = st.groups.set gPos g' := by
        dsimp only [st', mremapResizeState]; rw [List.getElem?_eq_getElem hgPos]
      rw [hst'_g, ← sepList_set (groupSepAt vg) st.groups gPos hgPos g']
      exact Entails.antisymm (by sep_frame) (by sep_frame)
    have hblk_in : ghostNatMapFrag γ allocId .full (encodeBlockInfo newInfo) ⊢
        MallocngBlock γ newPtr bs.length := by
      unfold MallocngBlock
      refine Entails.trans ?_ (sepExists_intro _ allocId)
      refine Entails.trans ?_ (sepExists_intro _ newInfo)
      exact pure_sepConj_intro_left ⟨hnewPtr_nz, hnewPtr_al, hnewPtr_64, hnewPtr_eq, rfl⟩ Entails.rfl
    have hcap' : 4096 * st'.metaAreas.length + (st'.groups.map GroupDesc.physBytes).sum +
        physRem + physExtra ≤ maxHeapPhysInit vg := by
      have hg_phys : g.physBytes = g.mapPages * 4096 := rfl
      have hg_le_sum : g.mapPages * 4096 ≤ (st.groups.map GroupDesc.physBytes).sum := by
        rw [← hg_phys]; exact nat_le_sum_of_mem (List.mem_map_of_mem hg_mem)
      dsimp only [st']; rw [hma_len']; omega
    have hheap_in := mremapHeapTail_intro_heap (vg := vg) (P := P) (γ := γ) (pl := pl)
      (st := st) (gPos := gPos) (allocId := allocId) (newReq := bs.length) (off := off)
      (newPages := newPages) (newBase := newBase) (retiredIds := retiredIds)
      (physRem := physRem) (physExtra := physExtra) (slotsRem := slotsRem) (slotsExtra := slotsExtra)
      hgPos hinv' hcap' hP_next
    dsimp only [RestM]
    refine Entails.trans (show _ ⊢
        (MetaOther ∗ ptsToU64 (g.metaAddr + 16#64) .full newBase ∗
          ptsToU64 (g.metaAddr + 32#64) .full newFlags) ∗
        HdrNew ∗
        (SlotStatic ∗ ptsToU8 (newPtr - 3#64) .full (ibHdrByte 0 newRemSlack) ∗
          activeSlotSuffixSep pEndNew newEndAll newRemSlack) ∗
        (ptsToU8 newEndAll .full 0#8 ∗ TailRest) ∗
        sepList (groupSepAt vg) (eraseAt st.groups gPos) ∗
        ghostNatMapFrag γ allocId .full (encodeBlockInfo newInfo) ∗
        ghostNatMapAuth γ st'.allocTable ∗
        mremapHeapTail vg γ pl st retiredIds physRem physExtra slotsRem slotsExtra ∗
        ptsTo newPtr .full bs by sep_frame) ?_
    rw [htail'_eq]
    refine Entails.trans (sepConj_mono hmeta'_in (sepConj_mono hhdr'_in (sepConj_mono hslots'_in Entails.rfl))) ?_
    have hgrp_in :
        (groupMetaOnlySep g' ∗ groupHdrOnlySep g' ∗ sepList (slotSep g') g'.slots.zipIdx ∗
          groupTailSepAt vg g') = groupSepAt vg g' := by
      unfold groupSepAt groupMetaOnlySep groupHdrOnlySep groupTailSepAt
      simp only [sepConj_assoc]
    refine Entails.trans (show _ ⊢
        ((groupMetaOnlySep g' ∗ groupHdrOnlySep g' ∗ sepList (slotSep g') g'.slots.zipIdx ∗
          groupTailSepAt vg g') ∗ sepList (groupSepAt vg) (eraseAt st.groups gPos)) ∗
        ghostNatMapFrag γ allocId .full (encodeBlockInfo newInfo) ∗
        ghostNatMapAuth γ st'.allocTable ∗
        mremapHeapTail vg γ pl st retiredIds physRem physExtra slotsRem slotsExtra ∗
        ptsTo newPtr .full bs by sep_frame) ?_
    rw [hgrp_in, hgroups_eq]
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hblk_in)) ?_
    refine Entails.trans (show _ ⊢
        (ghostNatMapAuth γ st'.allocTable ∗ sepList (groupSepAt vg) st'.groups ∗
          mremapHeapTail vg γ pl st retiredIds physRem physExtra slotsRem slotsExtra) ∗
        (ptsTo newPtr .full bs ∗ MallocngBlock γ newPtr bs.length) by sep_frame) ?_
    refine Entails.trans (sepConj_mono_left _ hheap_in) ?_
    refine Entails.trans ?_ (bupd_intro _)
    have halloc : allocaRes libc_realloc_l2.allocas ab = emp := rfl
    rw [halloc, emp_sepConj]; unfold reallocShrinkV4Post
    refine Entails.trans ?_ (sepExists_intro _ newPtr)
    refine Entails.trans ?_ (sepExists_intro _ physRem)
    refine Entails.trans ?_ (sepExists_intro _ slotsRem)
    exact pure_sepConj_intro_left ⟨rfl, hnewPtr_nz, hnewPtr_64, hb_phys, hb_slots⟩ (by sep_frame)
  have hlen_sub20 : BitVec.ofNat 64 newLen - 0x14#64 = BitVec.ofNat 64 (newLen - 20) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : newLen < 2 ^ 64)]; omega)),
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : newLen < 2 ^ 64), Nat.mod_eq_of_lt (by omega : newLen - 20 < 2 ^ 64)]
  have hmaxReq_sub : BitVec.ofNat 64 newLen - 0x14#64 - BitVec.ofNat 64 (16 * off) =
      BitVec.ofNat 64 newMaxReq := by
    rw [hlen_sub20]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 16 * off < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : newLen - 20 < 2 ^ 64)]; omega)),
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : newLen - 20 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 16 * off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : newMaxReq < 2 ^ 64)]
  have hnewEnd_eq : (newBase + 0x10#64) + (BitVec.ofNat 64 newLen - 0x14#64) = newEndAll := by
    rw [hlen_sub20]; dsimp only [newEndAll]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 16 + (newLen - 20) = newLen - 4 by omega]
  have hlshr_np : BitVec.ofNat 64 (bs.length + 4115 + 16 * off) >>> ((0xc#64 : BitVec 64).toNat % W.w64.bits) =
      BitVec.ofNat 64 newPages := by
    rw [lshr64_12_ofNat (by omega)]
    congr 1; have hp := page_align_4115 bs.length off; rw [← hnew_pg] at hp; omega
  have hsub_nr : BitVec.zeroExtend W.w64.bits
      (BitVec.truncate W.w32.bits (BitVec.ofNat 64 newMaxReq) -
       BitVec.truncate W.w32.bits (BitVec.ofNat 64 bs.length)) =
      BitVec.ofNat 64 newRemSlack := by
    rw [trunc32_ofNat64 newMaxReq, trunc32_ofNat64 bs.length]
    have hsub32 : BitVec.ofNat 32 newMaxReq - BitVec.ofNat 32 bs.length = BitVec.ofNat 32 newRemSlack := by
      have h1 : BitVec.ofNat 32 newMaxReq = BitVec.ofNat 32 bs.length + BitVec.ofNat 32 newRemSlack := by
        rw [← BitVec.ofNat_add, show bs.length + newRemSlack = newMaxReq by omega]
      rw [h1]; exact bv32_add_sub_cancel_l _ _
    rw [hsub32]; exact zext32_ofNat64 (by omega)
  have hBupd49 :
      (mmapPrefixAt g.metaAddr activeByte remSlack off bs newBase ∗
        P_suf ∗ anonRange newBase newLen ∗ vmaTokenAt vg newBase newLen ∗
        groupMetaOnlySep g ∗ sepList (groupSepAt vg) (eraseAt st.groups gPos) ∗
        ghostNatMapFrag γ allocId .full (encodeBlockInfo info) ∗
        ghostNatMapAuth γ st.allocTable ∗
        mremapHeapTail vg γ pl st retiredIds physRem physExtra slotsRem slotsExtra) ⊢
      |==> (ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
        (ptsToU64 (g.metaAddr + 32#64) .full flags ∗
          ptsToU8 (newPtr - 3#64) .full (ibHdrByte 0 remSlack) ∗
          ptsToUninit newEndAll 1 ∗ ptsToUninit pEndNew newRemSlack ∗ RestM)) := by
    have hghost_upd :
        (ghostNatMapAuth γ st.allocTable ∗ ghostNatMapFrag γ allocId .full (encodeBlockInfo info)) ⊢
        |==> (ghostNatMapAuth γ st'.allocTable ∗ ghostNatMapFrag γ allocId .full (encodeBlockInfo newInfo)) := by
      rw [htbl']; exact ghostNatMap_update (γ := γ) (encodeBlockInfo info) (encodeBlockInfo newInfo)
    have hboth := bupd_both_mr hSufBupd hghost_upd
    have hmeta_un : groupMetaOnlySep g ⊢
        (ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗ ptsToU64 (g.metaAddr + 32#64) .full flags ∗ MetaOther) := by
      unfold groupMetaOnlySep; dsimp only [MetaOther, flags]; sep_frame
    have hpref_un : mmapPrefixAt g.metaAddr activeByte remSlack off bs newBase ⊢
        (HdrNew ∗ SlotStatic ∗ ptsToU8 (newPtr - 3#64) .full (ibHdrByte 0 remSlack) ∗ ptsTo newPtr .full bs) := by
      unfold mmapPrefixAt; dsimp only [HdrNew, SlotStatic, newPtr]
      rw [ibHeaderBytes0_split newPtr remSlack off]; sep_frame
    refine Entails.trans (show _ ⊢
        (P_suf ∗ (ghostNatMapAuth γ st.allocTable ∗ ghostNatMapFrag γ allocId .full (encodeBlockInfo info))) ∗
        mmapPrefixAt g.metaAddr activeByte remSlack off bs newBase ∗
        groupMetaOnlySep g ∗
        anonRange newBase newLen ∗ vmaTokenAt vg newBase newLen ∗
        sepList (groupSepAt vg) (eraseAt st.groups gPos) ∗
        mremapHeapTail vg γ pl st retiredIds physRem physExtra slotsRem slotsExtra by sep_frame) ?_
    refine Entails.trans (bupd_left_mr hboth) (bupd_mono ?_)
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono hpref_un (sepConj_mono_left _ hmeta_un))) ?_
    dsimp only [RestM, TailRest, pEndNew, newPtr, newLen] at huninit_split ⊢
    rw [huninit_split]; sep_frame
  refine wpBlockTerm_step_erased_env (blkId := 49) (by rfl) (by v4_rev) ?_
  v4_pures
  refine wpOps_load_w64_keep (addr := g.metaAddr + 32#64) (dq := .full) (v := flags)
    (by rw [envGet_zero_v4, val_as64_int64])
    (by unfold groupMetaOnlySep; sep_frame; exact sepImp_intro (by sep_frame)) ?_
  v4_pures
  refine wpOps_store_w64_bupd (addr := g.metaAddr + 16#64) (oldV := g.groupAddr) (newV := newBase)
    (by rw [envGet_zero_v4, val_as64_int64])
    (by rw [envGet_succ_v4, envGet_succ_v4, envGet_succ_v4, envGet_succ_v4, envGet_succ_v4,
            envGet_succ_v4, envGet_succ_v4, envGet_succ_v4, envGet_succ_v4, envGet_succ_v4,
            envGet_succ_v4, envGet_succ_v4, envGet_succ_v4, envGet_succ_v4, envGet_succ_v4,
            envGet_succ_v4, envGet_succ_v4, envGet_zero_v4])
    hBupd49 ?_
  v4_pures
  refine Entails.trans (by sep_frame)
    (wpOps_store_u64_erased (addr := g.metaAddr + 32#64) (oldV := flags) (newV := newFlags)
      (P := ptsToU64 (g.metaAddr + 16#64) .full newBase ∗
        ptsToU8 (newPtr - 3#64) .full (ibHdrByte 0 remSlack) ∗
        ptsToUninit newEndAll 1 ∗ ptsToUninit pEndNew newRemSlack ∗ RestM)
      (by rw [envGet_zero_v4, val_as64_int64])
      (by rw [envGet_succ_v4, envGet_succ_v4, envGet_zero_v4, hlshr_np]
          exact congrArg (Val.int .w64) (bvInsertBits_packMetaFlags_pages hnp_lt52)) ?_)
  v4_pures
  refine Entails.trans (by sep_frame)
    (wpOps_store_uninit_u8_erased (addr := newEndAll) (newV := 0#8)
      (P := ptsToU64 (g.metaAddr + 32#64) .full newFlags ∗
        ptsToU64 (g.metaAddr + 16#64) .full newBase ∗
        ptsToU8 (newPtr - 3#64) .full (ibHdrByte 0 remSlack) ∗
        ptsToUninit pEndNew newRemSlack ∗ RestM)
      (by rw [envGet_succ_v4, envGet_zero_v4, val_as64_int64]; exact hnewEnd_eq)
      (by rw [envGet_zero_v4]; rfl) ?_)
  v4_pures; apply wpOps_nil_erased
  by_cases hnr0 : newRemSlack = 0
  · have hmax_eq_new : newMaxReq = bs.length := by dsimp only [newRemSlack] at hnr0; omega
    refine realloc_wpTerm_condBr_true
      (by v4_cond; rw [hmaxReq_sub, hmax_eq_new, beq_self_eq_true])
      (by v4_args) ?_
    have hsuf0 : ptsToUninit pEndNew newRemSlack = activeSlotSuffixSep pEndNew newEndAll newRemSlack := by
      rw [hnr0]; unfold activeSlotSuffixSep; simp
    refine Entails.trans (by rw [hsuf0]; dsimp only [newPtr]; sep_frame)
      (step_mremap_blk52_to_36 (remSlack := remSlack)
        (F := activeSlotSuffixSep pEndNew newEndAll newRemSlack ∗
          ptsToU64 (g.metaAddr + 16#64) .full newBase ∗
          ptsToU64 (g.metaAddr + 32#64) .full newFlags ∗
          ptsToU8 newEndAll .full 0#8 ∗ RestM)
        (by rw [hnr0]; exact mremap_tag0_tr8) hpost_reasm)
  · have hnr_pos : 1 ≤ newRemSlack := by omega
    have hneq_f : (BitVec.truncate W.w32.bits (BitVec.ofNat 64 newMaxReq) ==
        BitVec.truncate W.w32.bits (BitVec.ofNat 64 bs.length)) = false := by
      rw [trunc32_ofNat64 newMaxReq, trunc32_ofNat64 bs.length, beq_eq_false_iff_ne]
      intro h
      have h2 : BitVec.ofNat 32 newMaxReq = BitVec.ofNat 32 bs.length + BitVec.ofNat 32 newRemSlack := by
        rw [← BitVec.ofNat_add, show bs.length + newRemSlack = newMaxReq by omega]
      have h3 : BitVec.ofNat 32 newRemSlack = 0#32 :=
        bv32_eq_zero_of_add_eq (BitVec.ofNat 32 bs.length) (BitVec.ofNat 32 newRemSlack) (h2.symm.trans h)
      have htn := congrArg BitVec.toNat h3
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : newRemSlack < 2 ^ 32)] at htn
      change newRemSlack = 0 at htn; omega
    refine realloc_wpTerm_condBr_false
      (by v4_cond; rw [hmaxReq_sub]; exact hneq_f)
      (by v4_args_norm; rw [hmaxReq_sub, hsub_nr, hnewEnd_eq]) ?_
    refine Entails.trans (by dsimp only [newPtr]; sep_frame)
      (step_mremap_slack_50_to_36 (remSlack := remSlack) hnr_pos hnr_lt hpEndNew_sub
        (F := ptsToU64 (g.metaAddr + 16#64) .full newBase ∗
          ptsToU64 (g.metaAddr + 32#64) .full newFlags ∗
          ptsToU8 newEndAll .full 0#8 ∗ RestM) hpost_reasm)

private theorem wp_realloc_shrink_mremap_45_at
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExitV4 : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {tailPost : List Val → SepProp}
    {st : MallocngState} {physAvail slotsAvail physExtra slotsExtra : Nat}
    {retiredIds : List Nat} {gPos idx allocId oldReq off : Nat}
    {ptr : BitVec 64} {bs : List (BitVec 8)} {info : BlockInfo}
    (hCallMalloc : envCtx.calls symMallocImpl ccMallocImpl
      (v4SpecOfAbiSpec1 ccMallocImpl cc1_1
        (mallocNonOomSpec (MallocngHeapPAt vg P γ pl) (MallocngBlock γ) physAvail slotsAvail 4880)))
    (hCallMemcpy : envCtx.calls symMemcpy ccMemcpy
      (v4SpecOfAbiSpec1 ccMemcpy cc3_1 (memcpyVecPrefixSpec bs bs.length)))
    (hCallFree : envCtx.calls symLibcFree ccLibcFree
      (v4SpecOfAbiSpec0 ccLibcFree cc1_0
        (freeBlockVecPrefixSpec (MallocngHeapPAt vg P γ pl) (MallocngHeapPAt vg P γ pl)
          (MallocngBlock γ) ptr bs oldReq
          (physAvail - mallocPhysCost bs.length) (slotsAvail - mallocSlotsCost bs.length) 1680)))
    (hCallMremap : ∀ (metaAddr : BitVec 64) (activeByte : BitVec 8) (remSlack off' uninitReq : Nat),
      envCtx.calls symMremap ccMremap
        (v4SpecOfAbiSpec1 ccMremap cc4_1
          (mremapShrinkPrefixSpecAt vg metaAddr activeByte remSlack off' uninitReq bs)))
    (hinv : MallocngStateInv st)
    (hcap : 4096 * st.metaAreas.length + (st.groups.map GroupDesc.physBytes).sum +
      physAvail + physExtra ≤ maxHeapPhysInit vg)
    (hP_cur : P st physAvail physExtra slotsAvail slotsExtra)
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId oldReq off)
    (hptr : ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off))
    (hptr_nz : ptr ≠ 0#64) (hptr_al : ptr.toNat % 16 = 0) (hptr_64 : ptr.toNat + oldReq ≤ 2 ^ 64)
    (hinfo_ptr : info.ptr = ptr) (hinfo_req : info.reqSize = oldReq)
    (hnew_pos : 0 < bs.length) (hlt_shrink : bs.length < oldReq) (hnew_max : bs.length ≤ MAX_MALLOC_REQ)
    (hphys_avail : reallocPhysCost bs.length ≤ physAvail) (hslots_avail : reallocSlotsCost bs.length ≤ slotsAvail)
    (hpa_slot : physAvail ≤ vg.slotBytes)
    (hP_mremap : ∀ (newBase : BitVec 64) (newPages : Nat)
      (hidx0 : 0 < (st.groups[gPos]'hgPos).slots.length),
      (st.groups[gPos]'hgPos).slots[0]'hidx0 = .userAlloc allocId oldReq off →
      (st.groups[gPos]'hgPos).sc = MMAP_SC → newPages ≤ (st.groups[gPos]'hgPos).mapPages →
      newPages * 4096 = mmapAllocPageBytes bs.length (16 * off) →
      PURE_MMAP_MIN_ADDR ≤ newBase.toNat → newBase.toNat % 4096 = 0 →
      newBase.toNat + newPages * 4096 ≤ PURE_USER_VA_LIMIT →
      P (mremapResizeState st gPos newBase newPages allocId bs.length off)
        (physAvail + ((st.groups[gPos]'hgPos).mapPages * 4096 - newPages * 4096)) physExtra slotsAvail slotsExtra) :
    let g := st.groups[gPos]'hgPos
    let remSlack := (g.stride - 4) - (16 * off + oldReq)
    let offset16 := idx * (g.stride / 16) + off
    let flags := packMetaFlags g.lastIdx g.freeable g.sc g.mapPages
    (ptsTo ptr .full bs ∗
      ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
      ghostNatMapFrag γ allocId .full (encodeBlockInfo info) ∗
      ghostNatMapAuth γ st.allocTable ∗
      sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
      mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
      ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
      ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
      brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
      protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
      sepList (metaAreaSep st.secret) st.metaAreas ∗
      sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
      ptsTo (ptr - 4#64) .full (ibHeaderBytes idx remSlack offset16) ∗
      activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
      activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) (g.slotEndAddr idx) remSlack ∗
      groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
      sepList (slotSep g) (eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
      sepList (groupSepAt vg) (eraseAt st.groups gPos) ∗
      physMem (physAvail + physExtra) ∗ vaSlotsAt vg (slotsAvail + slotsExtra)) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg libc_realloc_l2 ab
      (fun rets => |==> (allocaRes libc_realloc_l2.allocas ab ∗
        reallocShrinkV4Post vg P γ pl bs physAvail slotsAvail rets))
      tailPost onExitV4 45
      [.int .w64 g.groupAddr, .int .w64 flags, .int .w64 (BitVec.ofNat 64 bs.length),
       .int .w64 ptr, .int .w64 (g.slotAddr idx), .int .w64 131051#64,
       .int .w64 g.metaAddr, .int .w64 (BitVec.ofNat 64 g.sc),
       .int .w64 ((flags.extractLsb' 0 16).zeroExtend 64),
       .int .w64 (ptr + BitVec.ofNat 64 oldReq), .int .w64 0#64] := by
  intro g remSlack offset16 flags
  have hg_mem : g ∈ st.groups := List.getElem_mem hgPos
  have hgw : GroupWf st g := inv_groups_wf hinv g hg_mem
  have hsf := reallocSlotFacts_of_userAlloc hgw hidx hsl
  have hfb34 := wp_realloc_shrink_fallback_34_at (vg := vg) (envCtx := envCtx) (cfg := cfg) (ab := ab)
    (onExitV4 := onExitV4) (tailPost := tailPost) (P := P) (γ := γ) (pl := pl)
    (retiredIds := retiredIds) (info := info)
    hCallMalloc hCallMemcpy hCallFree hinv hcap hP_cur hgPos hidx hsl
    hptr hptr_nz hptr_al hptr_64 hinfo_ptr hinfo_req hnew_pos hnew_max hlt_shrink
    hphys_avail hslots_avail
  refine wpBlockTerm_step_erased_env (blkId := 45) (by rfl) (by v4_rev) ?_
  v4_pures; apply wpOps_nil_erased
  by_cases hmmap : g.sc = MMAP_SC ∧ MMAP_THRESHOLD ≤ bs.length
  · rcases hmmap with ⟨hsc63, hnew_thr⟩
    refine realloc_wpTerm_condBr_true
      (by v4_cond; exact (blk45_cond_eval hnew_max hsf.sc_cases).trans (decide_eq_true ⟨hsc63, hnew_thr⟩))
      (by v4_args) ?_
    refine wpBlockTerm_step_erased_env (blkId := 46) (by rfl) (by v4_rev) ?_
    v4_pures; apply wpOps_nil_erased
    refine realloc_wpTerm_condBr_false
      (by v4_cond; dsimp only [flags]; rw [hsc63]; exact packMetaFlags_lo16_and_fc0_ne_false)
      (by v4_args) ?_
    obtain ⟨hlast0, hmp_pos, _⟩ := hgw.2.2.2.2.2.2.2.2.2.1 hsc63
    have hidx_eq0 : idx = 0 := by have := hsf.slots_len; dsimp only [g] at *; omega
    subst hidx_eq0
    obtain ⟨_, hbase_min, hbase_pg, _, hbase_va⟩ := hgw.2.2.2.2.2.2.2.2.2.2.2.1 hmp_pos
    have hva_val : PURE_USER_VA_LIMIT = 2 ^ 48 := rfl
    have hmax_req_val : MAX_MALLOC_REQ < 2 ^ 63 := by decide
    have hstr_old : g.stride = g.mapPages * 4096 - 16 := by
      unfold GroupDesc.stride; rw [hsc63]; exact groupStride_mmap
    let oldLen := g.mapPages * 4096
    let newLen := mmapAllocPageBytes bs.length (16 * off)
    let newPages := newLen / 4096
    have hnew_pg : newPages * 4096 = newLen :=
      Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero (mmapAllocPageBytes_mod_page bs.length (16 * off)))
    have hnewLen_ge := mmapAllocPageBytes_ge bs.length (16 * off)
    have hnewLen_sl := mmapAllocPageBytes_slack_lt_page bs.length (16 * off)
    have hmp_lt52 : g.mapPages < 2 ^ 52 := by omega
    have hshrink_len : newLen ≤ oldLen := by
      have hfit0 := hsf.fit_stride; rw [hstr_old] at hfit0
      dsimp only [newLen, oldLen]; unfold mmapAllocPageBytes Arm64.Process.pageAlignUp Arm64.Obj.pageSize; omega
    have hg_le_sum : oldLen ≤ (st.groups.map GroupDesc.physBytes).sum := by
      have hg_phys : g.physBytes = oldLen := rfl; rw [← hg_phys]; exact nat_le_sum_of_mem (List.mem_map_of_mem hg_mem)
    have ⟨_, _, _, hnew_le_cost, _, hslots_ge2⟩ :=
      realloc_mremap_budget_bounds (mapPages := newPages) (Nat.le_refl bs.length) hnew_max hnew_thr (hsf.off_ok.1 hsc63)
        (by rw [hnew_pg]; omega) (by rw [hnew_pg]; omega)
    have hnew_le_slot : newLen ≤ vg.slotBytes := by omega
    have hsub_off : ptr - g.slotAddr 0 = BitVec.ofNat 64 (16 * off) := by rw [hptr, add_sub_cancel_left64]
    have hadd_4115 : BitVec.ofNat 64 bs.length + 0x1013#64 + BitVec.ofNat 64 (16 * off) =
        BitVec.ofNat 64 (bs.length + 4115 + 16 * off) := by
      simp only [← BitVec.ofNat_add]
    have hnewLen_bv : BitVec.ofNat 64 (bs.length + 4115 + 16 * off) &&& 0xfffffffffffff000#64 =
        BitVec.ofNat 64 newLen := by
      have := (hsf.off_ok.1 hsc63)
      rw [realloc_and_page_mask, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : bs.length + 4115 + 16 * off < 2 ^ 64), page_align_4115]
    have holdLen_bv : flags &&& 0xfffffffffffff000#64 = BitVec.ofNat 64 oldLen :=
      realloc_packMetaFlags_and_hi52 hmp_lt52
    have hslot0_eq : g.slotAddr 0 = g.groupAddr + 16#64 := by unfold GroupDesc.slotAddr; simp
    have hoff16_eq : offset16 = off := by dsimp only [offset16]; simp
    have herase_slots : sepList (slotSep g) (eraseAt g.slots.zipIdx 0) = emp := by
      have hlen1 : g.slots.length = 1 := by rw [hsf.slots_len, hlast0]
      cases hs : g.slots with
      | nil => simp [hs] at hlen1
      | cons x xs =>
        cases xs with
        | nil => simp [eraseAt]
        | cons y ys => simp [hs] at hlen1
    have hendAll_eq : g.groupAddr + BitVec.ofNat 64 (12 + (g.lastIdx + 1) * g.stride) =
        g.slotEndAddr 0 := by unfold GroupDesc.slotEndAddr; rw [hlast0]
    have htail_eq : groupTailSepAt vg g =
        (ptsTo (g.slotEndAddr 0) .full [0#8] ∗
          ptsToUninit (g.slotEndAddr 0 + 1#64) 3 ∗
          anonRange g.groupAddr oldLen ∗
          vmaTokenAt vg g.groupAddr oldLen) := by
      unfold groupTailSepAt
      simp only [hmp_pos, ↓reduceIte, hendAll_eq]
      have : oldLen - (13 + (g.lastIdx + 1) * g.stride) = 3 := by
        rw [hlast0, Nat.zero_add, Nat.one_mul, hstr_old]; omega
      rw [this]
    have hpEnd_add : (ptr + BitVec.ofNat 64 oldReq) + BitVec.ofNat 64 remSlack = g.slotEndAddr 0 := by
      have hfit0 := hsf.fit_stride
      unfold GroupDesc.slotEndAddr; rw [hptr, hslot0_eq]
      dsimp only [remSlack, g] at *
      simp only [Nat.zero_add, Nat.one_mul, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2; omega
    let prefLen := 16 + 16 * off + bs.length
    let sufLen := (oldReq - bs.length) + remSlack + 4
    have hlen_tot : prefLen + sufLen = oldLen := by
      have := hsf.fit_stride; dsimp only [prefLen, sufLen, remSlack]; rw [hstr_old]; omega
    have hbSuf_eq : g.groupAddr + BitVec.ofNat 64 prefLen = ptr + BitVec.ofNat 64 bs.length := by
      dsimp only [prefLen]; rw [hptr, hslot0_eq]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hsuf_assemble :
        (ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
          activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) (g.slotEndAddr 0) remSlack ∗
          ptsTo (g.slotEndAddr 0) .full [0#8] ∗
          ptsToUninit (g.slotEndAddr 0 + 1#64) 3) =
        mmapOldSuffixAt (oldReq - bs.length) remSlack (g.groupAddr + BitVec.ofNat 64 prefLen) := by
      unfold mmapOldSuffixAt
      have ha1 : (g.groupAddr + BitVec.ofNat 64 prefLen) + BitVec.ofNat 64 (oldReq - bs.length) =
          ptr + BitVec.ofNat 64 oldReq := by
        rw [hbSuf_eq, BitVec.add_assoc, ← BitVec.ofNat_add,
          show bs.length + (oldReq - bs.length) = oldReq by omega]
      have ha2 : (g.groupAddr + BitVec.ofNat 64 prefLen) + BitVec.ofNat 64 ((oldReq - bs.length) + remSlack) =
          g.slotEndAddr 0 := by
        rw [show BitVec.ofNat 64 ((oldReq - bs.length) + remSlack) =
            BitVec.ofNat 64 (oldReq - bs.length) + BitVec.ofNat 64 remSlack from BitVec.ofNat_add _ _,
          ← BitVec.add_assoc, ha1, hpEnd_add]
      rw [← hbSuf_eq, ha1, ha2]
    let HeapCoreNoBudget : SepProp :=
      sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
      mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
      ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
      ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
      brkOwn st.brkStart st.brkCur ∗
      protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
      sepList (metaAreaSep st.secret) st.metaAreas ∗
      sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx
    let StaticGrp : SepProp :=
      ghostNatMapFrag γ allocId .full (encodeBlockInfo info) ∗
      ghostNatMapAuth γ st.allocTable ∗
      groupMetaOnlySep g ∗
      sepList (groupSepAt vg) (eraseAt st.groups gPos) ∗
      HeapCoreNoBudget
    refine Entails.trans (show _ ⊢ groupHdrOnlySep g ∗
        (ptsTo ptr .full bs ∗
          ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
          ptsTo (ptr - 4#64) .full (ibHeaderBytes 0 remSlack offset16) ∗
          activeSlotOuterPrefixSep (g.slotAddr 0) off ∗
          activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) (g.slotEndAddr 0) remSlack ∗
          sepList (slotSep g) (eraseAt g.slots.zipIdx 0) ∗ groupTailSepAt vg g ∗
          ErrnoOwn ∗ physMem (physAvail + physExtra) ∗ vaSlotsAt vg (slotsAvail + slotsExtra) ∗
          StaticGrp) by dsimp only [StaticGrp, HeapCoreNoBudget]; sep_frame) ?_
    refine Entails.trans (by unfold groupHdrOnlySep; exact groupHdr_pull_activeByte g.groupAddr g.metaAddr g.activeIdx _) ?_
    refine sepExists_elim fun activeByte => pure_sepConj_elim_left fun hact_byte => ?_
    have hpack_io :
        (ptsToU64 g.groupAddr .full g.metaAddr ∗ ptsTo (g.groupAddr + 8#64) .full [activeByte] ∗
          ptsToUninit (g.groupAddr + 9#64) 3 ∗
          ptsTo ptr .full bs ∗
          ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
          ptsTo (ptr - 4#64) .full (ibHeaderBytes 0 remSlack offset16) ∗
          activeSlotOuterPrefixSep (g.slotAddr 0) off ∗
          activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) (g.slotEndAddr 0) remSlack ∗
          sepList (slotSep g) (eraseAt g.slots.zipIdx 0) ∗ groupTailSepAt vg g ∗
          ErrnoOwn ∗ physMem (physAvail + physExtra) ∗ vaSlotsAt vg (slotsAvail + slotsExtra) ∗
          StaticGrp) =
        (mmapPrefixAt g.metaAddr activeByte remSlack off bs g.groupAddr ∗
          mmapOldSuffixAt (oldReq - bs.length) remSlack (g.groupAddr + BitVec.ofNat 64 prefLen) ∗
          anonRange g.groupAddr oldLen ∗ vmaTokenAt vg g.groupAddr oldLen ∗
          ErrnoOwn ∗ physMem (physAvail + physExtra) ∗ vaSlotsAt vg (slotsAvail + slotsExtra) ∗
          StaticGrp) := by
      rw [herase_slots, htail_eq, ← hsuf_assemble]
      unfold mmapPrefixAt
      rw [← hslot0_eq, ← hptr, hoff16_eq]
      exact Entails.antisymm (by sep_frame) (by sep_frame)
    rw [hpack_io]
    refine wpBlockTerm_step_erased_env (blkId := 47) (by rfl) (by v4_rev) ?_
    v4_pures; apply wpOps_nil_erased
    by_cases heq_len : oldLen = newLen
    · refine realloc_wpTerm_condBr_false
        (by v4_cond; rw [holdLen_bv, hsub_off, hadd_4115, hnewLen_bv, heq_len]; exact bne_self_eq_false _)
        (by v4_args_norm; rw [hsub_off, hadd_4115, hnewLen_bv]) ?_
      have hnp_eq_mp : newPages = g.mapPages := by dsimp only [oldLen] at heq_len; omega
      have hgrp_ne_neg1 : g.groupAddr ≠ -1#64 := by
        intro hneg
        have htn := congrArg BitVec.toNat hneg
        have : (-1#64 : BitVec 64).toNat = 2 ^ 64 - 1 := by decide
        rw [this] at htn; omega
      refine wpBlockTerm_step_erased_env (blkId := 48) (by rfl) (by v4_rev) ?_
      v4_pures; apply wpOps_nil_erased
      refine realloc_wpTerm_condBr_false
        (by v4_cond; rw [add1_eq_zero_iff_neg1, beq_false_of_ne hgrp_ne_neg1])
        (by v4_args_norm; rw [← hnew_pg]) ?_
      have hcap_same : 4096 * st.metaAreas.length +
          ((st.groups.map GroupDesc.physBytes).sum + newPages * 4096 - g.mapPages * 4096) +
          physAvail + physExtra ≤ maxHeapPhysInit vg := by
        rw [hnp_eq_mp, Nat.add_sub_cancel]; exact hcap
      have hP_same : P (mremapResizeState st gPos g.groupAddr newPages allocId bs.length off)
          physAvail physExtra slotsAvail slotsExtra := by
        have h1 := hP_mremap g.groupAddr newPages hidx hsl hsc63 (by rw [hnp_eq_mp]) hnew_pg
          hbase_min hbase_pg (by rw [hnp_eq_mp]; exact hbase_va)
        rw [show g.mapPages * 4096 - newPages * 4096 = 0 by rw [hnp_eq_mp, Nat.sub_self],
          Nat.add_zero] at h1
        exact h1
      have hSufSame :
          mmapOldSuffixAt (oldReq - bs.length) remSlack (g.groupAddr + BitVec.ofNat 64 prefLen) ⊢
          |==> ptsToUninit ((g.groupAddr + 16#64 + BitVec.ofNat 64 (16 * off)) + BitVec.ofNat 64 bs.length)
            (newPages * 4096 - (16 + 16 * off + bs.length)) := by
        rw [← hsuf_assemble, hnp_eq_mp, show g.groupAddr + 16#64 + BitVec.ofNat 64 (16 * off) = ptr by
          rw [hptr, hslot0_eq]]
        have hlen_eq : (oldReq - bs.length) + (remSlack + (1 + 3)) =
            g.mapPages * 4096 - (16 + 16 * off + bs.length) := by
          have := hsf.fit_stride; dsimp only [remSlack]; rw [hstr_old]; omega
        exact mmapSame_collapse_uninit (Nat.le_of_lt hlt_shrink) (by omega) (by omega) hlen_eq hpEnd_add
      refine Entails.trans ?_
        (step_shrink_mremap_commit_49_at (vg := vg) (newBase := g.groupAddr) (newPages := newPages)
          (physRem := physAvail) (slotsRem := slotsAvail) (slotsExtra := slotsExtra)
          (retiredIds := retiredIds) (info := info)
          hinv hgPos hidx hsl hsc63 hact_byte hnew_pg hbase_min hbase_pg
          (by rw [hnp_eq_mp]; exact hbase_va) hcap_same hP_same
          (Nat.sub_le _ _) (Nat.sub_le _ _) hnew_max hSufSame)
      rw [hnp_eq_mp]
      dsimp only [StaticGrp, HeapCoreNoBudget, oldLen]; unfold mremapHeapTail; sep_frame
    · have hne_bv : (BitVec.ofNat 64 oldLen != BitVec.ofNat 64 newLen) = true := by
        rw [bne_iff_ne]; intro hb
        have htn := congrArg BitVec.toNat hb
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : oldLen < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : newLen < 2 ^ 64)] at htn
        exact heq_len htn
      refine realloc_wpTerm_condBr_true
        (by v4_cond; rw [holdLen_bv, hsub_off, hadd_4115, hnewLen_bv]; exact hne_bv)
        (by v4_args_norm; rw [holdLen_bv, hsub_off, hadd_4115, hnewLen_bv]) ?_
      let dRefund := oldLen - newLen
      have hva_split : vaSlotsAt vg (slotsAvail + slotsExtra) =
          (vaSlotsAt vg 2 ∗ vaSlotsAt vg (slotsAvail + slotsExtra - 2)) := by
        rw [← vaSlotsAt_add, show 2 + (slotsAvail + slotsExtra - 2) = slotsAvail + slotsExtra by omega]
      have hold_tn : (BitVec.ofNat 64 oldLen).toNat = oldLen := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hnew_tn : (BitVec.ofNat 64 newLen).toNat = newLen := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hold_pg_eq : Arm64.pageAlignUp (BitVec.ofNat 64 oldLen).toNat = oldLen := by
        rw [hold_tn]; exact pageAlignUp_mul_4096 g.mapPages
      have hnew_pg_eq : Arm64.pageAlignUp (BitVec.ofNat 64 newLen).toNat = newLen := by
        rw [hnew_tn, ← hnew_pg]; exact pageAlignUp_mul_4096 newPages
      refine wpBlockTerm_step_erased_env (blkId := 53) (by rfl) (by v4_rev) ?_
      v4_pures
      let mrSpec := v4SpecOfAbiSpec1 ccMremap cc4_1
        (mremapShrinkPrefixSpecAt vg g.metaAddr activeByte remSlack off (oldReq - bs.length) bs)
      refine wpOps_call_erased_1 (spec := mrSpec)
        (F := StaticGrp ∗ physMem (physAvail + physExtra) ∗ vaSlotsAt vg (slotsAvail + slotsExtra - 2))
        (postBody := fun newBase =>
          ErrnoOwn ∗
          ((⌜newBase ≠ -1#64 ∧ MMAP_MIN_ADDR ≤ newBase.toNat ∧
              newBase.toNat % PAGE_SIZE = 0 ∧ newBase.toNat + newLen ≤ USER_VA_LIMIT⌝ ∗
            mmapPrefixAt g.metaAddr activeByte remSlack off bs newBase ∗
            ptsToUninit (newBase + BitVec.ofNat 64 prefLen) (newLen - prefLen) ∗
            anonRange newBase newLen ∗ vmaTokenAt vg newBase newLen ∗
            physMem dRefund ∗ vaSlotsAt vg 2) ∨ₛ
           (⌜newBase = -1#64⌝ ∗
            mmapPrefixAt g.metaAddr activeByte remSlack off bs g.groupAddr ∗
            mmapOldSuffixAt (oldReq - bs.length) remSlack (g.groupAddr + BitVec.ofNat 64 prefLen) ∗
            anonRange g.groupAddr oldLen ∗ vmaTokenAt vg g.groupAddr oldLen ∗ vaSlotsAt vg 2)))
        (hCallMremap g.metaAddr activeByte remSlack off (oldReq - bs.length)) ?_ ?_ ?_ ?_
      · have hz1 : BitVec.zeroExtend W.w64.bits 1#32 = 1#64 := rfl
        simp only [List.reverse, List.reverseAux, envGetList_cons_v4, envGetList_nil_v4,
          envGet_zero_v4, envGet_succ_v4, BitVec.zero_or, hz1]
        have hPreEq : mrSpec.pre
            [.int .w64 g.groupAddr, .int .w64 (BitVec.ofNat 64 oldLen),
             .int .w64 (BitVec.ofNat 64 newLen), .int .w64 1#64] =
            (⌜g.groupAddr.toNat % PAGE_SIZE = 0 ∧
              0 < (BitVec.ofNat 64 oldLen).toNat ∧ 0 < (BitVec.ofNat 64 newLen).toNat ∧
              Arm64.pageAlignUp (BitVec.ofNat 64 newLen).toNat ≤
                Arm64.pageAlignUp (BitVec.ofNat 64 oldLen).toNat ∧
              Arm64.pageAlignUp (BitVec.ofNat 64 newLen).toNat ≤ vg.slotBytes ∧
              prefLen ≤ Arm64.pageAlignUp (BitVec.ofNat 64 newLen).toNat ∧
              g.groupAddr.toNat + Arm64.pageAlignUp (BitVec.ofNat 64 oldLen).toNat ≤ USER_VA_LIMIT ∧
              prefLen + ((oldReq - bs.length) + remSlack + 4) =
                Arm64.pageAlignUp (BitVec.ofNat 64 oldLen).toNat ∧
              (1#64 : BitVec 64).truncate 32 = 1#32⌝ ∗
            mmapPrefixAt g.metaAddr activeByte remSlack off bs g.groupAddr ∗
            mmapOldSuffixAt (oldReq - bs.length) remSlack (g.groupAddr + BitVec.ofNat 64 prefLen) ∗
            anonRange g.groupAddr (Arm64.pageAlignUp (BitVec.ofNat 64 oldLen).toNat) ∗
            vmaTokenAt vg g.groupAddr (Arm64.pageAlignUp (BitVec.ofNat 64 oldLen).toNat) ∗
            vaSlotsAt vg 2 ∗ ErrnoOwn) := rfl
        rw [hPreEq, hold_pg_eq, hnew_pg_eq, hold_tn, hnew_tn, hva_split]
        have hp_mr : g.groupAddr.toNat % PAGE_SIZE = 0 ∧ 0 < oldLen ∧ 0 < newLen ∧
            newLen ≤ oldLen ∧ newLen ≤ vg.slotBytes ∧ prefLen ≤ newLen ∧
            g.groupAddr.toNat + oldLen ≤ USER_VA_LIMIT ∧
            prefLen + ((oldReq - bs.length) + remSlack + 4) = oldLen ∧
            (1#64 : BitVec 64).truncate 32 = 1#32 :=
          ⟨hbase_pg, by omega, by omega, hshrink_len, hnew_le_slot, by dsimp only [prefLen]; omega,
           hbase_va, hlen_tot, rfl⟩
        sep_frame
      · intro newBase
        have hz1 : BitVec.zeroExtend W.w64.bits 1#32 = 1#64 := rfl
        simp only [List.reverse, List.reverseAux, envGetList_cons_v4, envGetList_nil_v4,
          envGet_zero_v4, envGet_succ_v4, BitVec.zero_or, hz1]
        dsimp only [mrSpec, v4SpecOfAbiSpec1]
        refine sepExists_elim fun rv => pure_sepConj_elim_left fun hEq => ?_
        have hrv : newBase = rv := by injection hEq with h1; injection h1
        subst hrv
        have hPostEq :
            (mremapShrinkPrefixSpecAt vg g.metaAddr activeByte remSlack off (oldReq - bs.length) bs).post
              (writeCallConvLocs {} cc4_1.argLocs
                [.int .w64 g.groupAddr, .int .w64 (BitVec.ofNat 64 oldLen),
                 .int .w64 (BitVec.ofNat 64 newLen), .int .w64 1#64])
              (writeCallConvLocs {} [.x 0] [.int .w64 newBase]) =
            (ErrnoOwn ∗
              ((⌜newBase ≠ -1#64 ∧ MMAP_MIN_ADDR ≤ newBase.toNat ∧
                  newBase.toNat % PAGE_SIZE = 0 ∧
                  newBase.toNat + Arm64.pageAlignUp (BitVec.ofNat 64 newLen).toNat ≤ USER_VA_LIMIT⌝ ∗
                mmapPrefixAt g.metaAddr activeByte remSlack off bs newBase ∗
                ptsToUninit (newBase + BitVec.ofNat 64 prefLen)
                  (Arm64.pageAlignUp (BitVec.ofNat 64 newLen).toNat - prefLen) ∗
                anonRange newBase (Arm64.pageAlignUp (BitVec.ofNat 64 newLen).toNat) ∗
                vmaTokenAt vg newBase (Arm64.pageAlignUp (BitVec.ofNat 64 newLen).toNat) ∗
                physMem (Arm64.pageAlignUp (BitVec.ofNat 64 oldLen).toNat -
                  Arm64.pageAlignUp (BitVec.ofNat 64 newLen).toNat) ∗
                vaSlotsAt vg 2) ∨ₛ
               (⌜newBase = -1#64⌝ ∗
                mmapPrefixAt g.metaAddr activeByte remSlack off bs g.groupAddr ∗
                mmapOldSuffixAt (oldReq - bs.length) remSlack (g.groupAddr + BitVec.ofNat 64 prefLen) ∗
                anonRange g.groupAddr (Arm64.pageAlignUp (BitVec.ofNat 64 oldLen).toNat) ∗
                vmaTokenAt vg g.groupAddr (Arm64.pageAlignUp (BitVec.ofNat 64 oldLen).toNat) ∗
                vaSlotsAt vg 2))) := rfl
        rw [hPostEq, hold_pg_eq, hnew_pg_eq]; exact Entails.rfl
      · intro rets hne
        dsimp only [mrSpec, v4SpecOfAbiSpec1]
        exact sepExists_elim fun rv => pure_sepConj_elim_left fun hEq => False.elim (hne rv hEq)
      intro newBase
      apply wpOps_nil_erased
      refine realloc_wpTerm_br_eq
        (args := [.int .w64 newBase, .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 ptr,
          .int .w64 (BitVec.ofNat 64 (16 * off)), .int .w64 g.metaAddr,
          .int .w64 (ptr + BitVec.ofNat 64 oldReq), .int .w64 0#64,
          .int .w64 (BitVec.ofNat 64 (bs.length + 4115 + 16 * off)), .int .w64 (BitVec.ofNat 64 newLen)])
        (by rfl) ?_
      refine Entails.trans (show _ ⊢
          ((⌜newBase ≠ -1#64 ∧ MMAP_MIN_ADDR ≤ newBase.toNat ∧
              newBase.toNat % PAGE_SIZE = 0 ∧ newBase.toNat + newLen ≤ USER_VA_LIMIT⌝ ∗
            mmapPrefixAt g.metaAddr activeByte remSlack off bs newBase ∗
            ptsToUninit (newBase + BitVec.ofNat 64 prefLen) (newLen - prefLen) ∗
            anonRange newBase newLen ∗ vmaTokenAt vg newBase newLen ∗
            physMem dRefund ∗ vaSlotsAt vg 2) ∨ₛ
           (⌜newBase = -1#64⌝ ∗
            mmapPrefixAt g.metaAddr activeByte remSlack off bs g.groupAddr ∗
            mmapOldSuffixAt (oldReq - bs.length) remSlack (g.groupAddr + BitVec.ofNat 64 prefLen) ∗
            anonRange g.groupAddr oldLen ∗ vmaTokenAt vg g.groupAddr oldLen ∗ vaSlotsAt vg 2)) ∗
          (ErrnoOwn ∗ StaticGrp ∗ physMem (physAvail + physExtra) ∗
            vaSlotsAt vg (slotsAvail + slotsExtra - 2)) by sep_frame) ?_
      rw [sepOr_sepConj_left]
      refine sepOr_elim ?_ ?_
      · rw [sepConj_assoc]
        refine pure_sepConj_elim_left fun ⟨hne1, hnb_min, hnb_pg, hnb_va⟩ => ?_
        refine wpBlockTerm_step_erased_env (blkId := 48) (by rfl) (by v4_rev) ?_
        v4_pures; apply wpOps_nil_erased
        refine realloc_wpTerm_condBr_false
          (by v4_cond; rw [add1_eq_zero_iff_neg1, beq_false_of_ne hne1])
          (by v4_args_norm; rw [← hnew_pg]) ?_
        have hcap_mr : 4096 * st.metaAreas.length +
            ((st.groups.map GroupDesc.physBytes).sum + newPages * 4096 - g.mapPages * 4096) +
            (physAvail + dRefund) + physExtra ≤ maxHeapPhysInit vg := by
          dsimp only [dRefund, oldLen]; rw [hnew_pg]; omega
        have hP_mr : P (mremapResizeState st gPos newBase newPages allocId bs.length off)
            (physAvail + dRefund) physExtra slotsAvail slotsExtra := by
          have hnp_le_mp : newPages ≤ g.mapPages := by
            have := Nat.le_trans (Nat.le_of_eq hnew_pg) hshrink_len; omega
          have hd_eq : dRefund = g.mapPages * 4096 - newPages * 4096 := by
            dsimp only [dRefund, oldLen]; rw [hnew_pg]
          rw [hd_eq]
          exact hP_mremap newBase newPages hidx hsl hsc63 hnp_le_mp hnew_pg
            hnb_min hnb_pg (by rw [hnew_pg]; exact hnb_va)
        have hnewPtr_bs : newBase + BitVec.ofNat 64 prefLen =
            (newBase + 16#64 + BitVec.ofNat 64 (16 * off)) + BitVec.ofNat 64 bs.length := by
          dsimp only [prefLen]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
        have hSufMr :
            ptsToUninit (newBase + BitVec.ofNat 64 prefLen) (newLen - prefLen) ⊢
            |==> ptsToUninit ((newBase + 16#64 + BitVec.ofNat 64 (16 * off)) + BitVec.ofNat 64 bs.length)
              (newPages * 4096 - (16 + 16 * off + bs.length)) := by
          rw [hnewPtr_bs, hnew_pg]; exact bupd_intro _
        have hphys_join : (physMem dRefund ∗ physMem (physAvail + physExtra)) =
            physMem ((physAvail + dRefund) + physExtra) := by
          rw [← physMem_add, show dRefund + (physAvail + physExtra) = (physAvail + dRefund) + physExtra by omega]
        refine Entails.trans ?_
          (step_shrink_mremap_commit_49_at (vg := vg) (newBase := newBase) (newPages := newPages)
            (physRem := physAvail + dRefund) (slotsRem := slotsAvail) (slotsExtra := slotsExtra)
            (retiredIds := retiredIds) (info := info)
            hinv hgPos hidx hsl hsc63 hact_byte hnew_pg hnb_min hnb_pg
            (by rw [hnew_pg]; exact hnb_va) hcap_mr hP_mr
            (by omega) (Nat.sub_le _ _) hnew_max hSufMr)
        rw [hnew_pg]
        dsimp only [StaticGrp, HeapCoreNoBudget]; unfold mremapHeapTail
        rw [← hphys_join, hva_split]; sep_frame
      · rw [sepConj_assoc]
        refine pure_sepConj_elim_left fun hneg1 => ?_
        refine wpBlockTerm_step_erased_env (blkId := 48) (by rfl) (by v4_rev) ?_
        v4_pures; apply wpOps_nil_erased
        refine realloc_wpTerm_condBr_true
          (by v4_cond; rw [hneg1, neg1_add1_eq_zero]; rfl)
          (by v4_args) ?_
        refine Entails.trans ?_ hfb34
        have hhdr_in :
            (ptsToU64 g.groupAddr .full g.metaAddr ∗ ptsTo (g.groupAddr + 8#64) .full [activeByte] ∗
              ptsToUninit (g.groupAddr + 9#64) 3) ⊢ groupHdrOnlySep g := by
          unfold groupHdrOnlySep
          refine sepConj_mono_right _ (sepConj_mono_left _ ?_)
          exact Entails.trans (pure_sepConj_intro_left hact_byte Entails.rfl)
            (sepExists_intro (fun ab => ⌜ab &&& 0x1f#8 = BitVec.ofNat 8 (g.activeIdx % 32)⌝ ∗
              ptsTo (g.groupAddr + 8#64) .full [ab]) activeByte)
        refine Entails.trans (show _ ⊢
            (mmapPrefixAt g.metaAddr activeByte remSlack off bs g.groupAddr ∗
              mmapOldSuffixAt (oldReq - bs.length) remSlack (g.groupAddr + BitVec.ofNat 64 prefLen) ∗
              anonRange g.groupAddr oldLen ∗ vmaTokenAt vg g.groupAddr oldLen ∗
              ErrnoOwn ∗ physMem (physAvail + physExtra) ∗ vaSlotsAt vg (slotsAvail + slotsExtra) ∗
              StaticGrp) by rw [hva_split]; sep_frame) ?_
        rw [← hpack_io]
        refine Entails.trans (show _ ⊢
            (ptsToU64 g.groupAddr .full g.metaAddr ∗ ptsTo (g.groupAddr + 8#64) .full [activeByte] ∗
              ptsToUninit (g.groupAddr + 9#64) 3) ∗
            (ptsTo ptr .full bs ∗
              ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
              ptsTo (ptr - 4#64) .full (ibHeaderBytes 0 remSlack offset16) ∗
              activeSlotOuterPrefixSep (g.slotAddr 0) off ∗
              activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) (g.slotEndAddr 0) remSlack ∗
              sepList (slotSep g) (eraseAt g.slots.zipIdx 0) ∗ groupTailSepAt vg g ∗
              ErrnoOwn ∗ physMem (physAvail + physExtra) ∗ vaSlotsAt vg (slotsAvail + slotsExtra) ∗
              StaticGrp) by sep_frame) ?_
        refine Entails.trans (sepConj_mono_left _ hhdr_in) ?_
        dsimp only [StaticGrp, HeapCoreNoBudget]; sep_frame
  · refine realloc_wpTerm_condBr_false
      (by v4_cond; exact (blk45_cond_eval hnew_max hsf.sc_cases).trans (decide_eq_false hmmap))
      (by v4_args) ?_
    exact hfb34

/-! ## 5. `__libc_realloc` / `realloc` / `_rdl_realloc` Shrink Composition -/

private theorem realloc_shrink_sym_ok_at (hpl : MallocngPlacement pl)
    (deps : MallocngDepsIfaceAt vg onExit pl)
    (hcode_wrap : ctx ⊢ CodeAtomLoaded reallocAtom pl)
    (hcode_lr : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hdeb_ro : ctx ⊢ RODataAtomLoaded debruijn32_5048Atom pl)
    (hdeps_ctx : ctx ⊢ deps.Ctx)
    (hmremap : ∀ fullBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "mremap") ctx (mremapShrinkVmaSpecAt vg fullBs))
    (h_malloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocNonOomSpec (MallocngHeapPAt vg P γ pl) (MallocngBlock γ) pa sa 4880))
    (h_free : ∀ p r pa sa, AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeBlockBudgetSpec (MallocngHeapPAt vg P γ pl) (MallocngBlock γ) p r pa sa 1680))
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq physAvail slotsAvail : Nat)
    (hP_slot : ∀ st pe se, MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map GroupDesc.physBytes).sum + physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se → physAvail ≤ vg.slotBytes)
    (hP_inplace : ∀ st pe se allocId gPos idx off
      (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length),
      MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map GroupDesc.physBytes).sum + physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId oldReq off →
      (st.groups[gPos]'hgPos).sc < 48 → bs.length ≤ 131051 →
      16 * off + bs.length + 4 ≤ (st.groups[gPos]'hgPos).stride →
      P (inPlaceResizeState st gPos idx allocId bs.length off) physAvail pe slotsAvail se)
    (hP_mremap : ∀ st pe se allocId gPos off
      (hgPos : gPos < st.groups.length) (hidx0 : 0 < (st.groups[gPos]'hgPos).slots.length)
      (newBase : BitVec 64) (newPages : Nat),
      MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map GroupDesc.physBytes).sum + physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      (st.groups[gPos]'hgPos).slots[0]'hidx0 = .userAlloc allocId oldReq off →
      (st.groups[gPos]'hgPos).sc = MMAP_SC → newPages ≤ (st.groups[gPos]'hgPos).mapPages →
      newPages * 4096 = mmapAllocPageBytes bs.length (16 * off) →
      PURE_MMAP_MIN_ADDR ≤ newBase.toNat → newBase.toNat % 4096 = 0 →
      newBase.toNat + newPages * 4096 ≤ PURE_USER_VA_LIMIT →
      P (mremapResizeState st gPos newBase newPages allocId bs.length off)
        (physAvail + ((st.groups[gPos]'hgPos).mapPages * 4096 - newPages * 4096)) pe slotsAvail se) :
    AbiCallOk onExit (pl.symAddr "realloc") ctx
      (reallocShrinkSpec (MallocngHeapPAt vg P γ pl) (MallocngBlock γ) ptr bs oldReq physAvail slotsAvail 4960) := by
  have hlibc : AbiCallOk onExit (pl.symAddr "__libc_realloc") ctx
      (reallocShrinkSpec (MallocngHeapPAt vg P γ pl) (MallocngBlock γ) ptr bs oldReq physAvail slotsAvail 4960) := by
    rw [hpl.sym_libc_realloc]
    let roPair : SepProp := RODataAtomLoaded malloc_size_classesAtom pl ∗ RODataAtomLoaded debruijn32_5048Atom pl
    have hro_pair : ctx ⊢ roPair := Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono hsc_ro hdeb_ro)
    refine abiCallOk_with_pers_pre_loc hro_pair ?_
    let malV4 := v4SpecOfAbiSpec1 ccMallocImpl cc1_1
      (mallocNonOomSpec (MallocngHeapPAt vg P γ pl) (MallocngBlock γ) physAvail slotsAvail 4880)
    let mcpV4 := v4SpecOfAbiSpec1 ccMemcpy cc3_1 (memcpyVecPrefixSpec bs bs.length)
    let freV4 := v4SpecOfAbiSpec0 ccLibcFree cc1_0
      (freeBlockVecPrefixSpec (MallocngHeapPAt vg P γ pl) (MallocngHeapPAt vg P γ pl)
        (MallocngBlock γ) ptr bs oldReq
        (physAvail - mallocPhysCost bs.length) (slotsAvail - mallocSlotsCost bs.length) 1680)
    let envCtx : Arm64EnvCtx := {
      symAddr := fun sym =>
        if sym == symMallocContext then pl.symAddr "__malloc_context"
        else if sym == symSizeClasses then pl.symAddr "__malloc_size_classes"
        else pl.atomAddr debruijn32_5048Atom.id
      calls := fun sym cc s =>
        (sym = symMallocImpl ∧ cc = ccMallocImpl ∧ s = malV4) ∨
        (sym = symMemcpy ∧ cc = ccMemcpy ∧ s = mcpV4) ∨
        (sym = symLibcFree ∧ cc = ccLibcFree ∧ s = freV4) ∨
        (sym = symMremap ∧ cc = ccMremap ∧
          ∃ metaAddr activeByte remSlack off' uninitReq,
            s = v4SpecOfAbiSpec1 ccMremap cc4_1
              (mremapShrinkPrefixSpecAt vg metaAddr activeByte remSlack off' uninitReq bs))
      callsInd := fun _ _ _ => False
    }
    have hSymCtx : envCtx.symAddr symMallocContext = pl.atomAddr malloc_contextAtom.id := hpl.sym_malloc_context
    have hSymSc : envCtx.symAddr symSizeClasses = pl.atomAddr malloc_size_classesAtom.id := hpl.sym_size_classes
    have hSymDeb : envCtx.symAddr symDebruijn5048 = pl.atomAddr debruijn32_5048Atom.id := rfl
    have hLower := libc_realloc_lower_l2 onExit pl ctx envCtx hpl hcode_lr
      (fun s h => by
        rcases h with ⟨_, _, rfl⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
        · exact fnSpecAt_v4SpecOfAbiSpec1 ccMallocImpl (callConvToCallSig?_cc1_1 4880) rfl (Nat.le_refl _) rfl
            (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (h_malloc physAvail slotsAvail)
        · exact absurd h0 (by decide)
        · exact absurd h0 (by decide)
        · exact absurd h0 (by decide))
      (fun s h => by
        rcases h with ⟨h0, _⟩ | ⟨_, _, rfl⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
        · exact absurd h0 (by decide)
        · exact fnSpecAt_v4SpecOfAbiSpec1 ccMemcpy (callConvToCallSig?_cc3_1 0) rfl (Nat.le_refl _) rfl
            (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
            (AbiCallOk.mono_ctx hdeps_ctx (memcpyVecPrefix_ok_at deps bs bs.length))
        · exact absurd h0 (by decide)
        · exact absurd h0 (by decide))
      (fun s h => by
        rcases h with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, _, rfl⟩ | ⟨h0, _⟩
        · exact absurd h0 (by decide)
        · exact absurd h0 (by decide)
        · exact fnSpecAt_v4SpecOfAbiSpec0 ccLibcFree (callConvToCallSig?_cc1_0 1680) rfl (Nat.le_refl _) rfl
            (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
            (freeBlockVecPrefix_ok (h_free ptr oldReq (physAvail - mallocPhysCost bs.length) (slotsAvail - mallocSlotsCost bs.length)))
        · exact absurd h0 (by decide))
      (fun s h => by
        rcases h with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, _, metaAddr, activeByte, remSlack, off', uninitReq, rfl⟩
        · exact absurd h0 (by decide)
        · exact absurd h0 (by decide)
        · exact absurd h0 (by decide)
        · exact fnSpecAt_v4SpecOfAbiSpec1 ccMremap (callConvToCallSig?_cc4_1 144) rfl (Nat.le_refl _) rfl
            (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
            (mremapShrinkPrefix_ok_at hpl hmremap metaAddr activeByte remSlack off' uninitReq bs))
      (fun s h => by
        rcases h with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;> exact absurd h0 (by decide))
      rfl rfl rfl
    refine abiCallOk_of_v4_noTpidrWith_rb
      (post := fun _ rets => reallocShrinkV4Post vg P γ pl bs physAvail slotsAvail rets)
      (Nat.le_refl _)
      (fun _ rb' _ => ?_) hLower ?_
    · unfold reallocShrinkV4Post
      refine sepExists_elim fun retPtr => sepExists_elim fun pa => sepExists_elim fun sa =>
        pure_sepConj_elim_left fun ⟨hEq, hnz, h64, hpa, hsa⟩ => ?_
      have hret : rb'.x0 = retPtr := by injection hEq with h1; injection h1
      subst hret
      dsimp only [reallocShrinkSpec, rdlReallocShrinkBudgetSpec]
      refine Entails.trans ?_ (sepExists_intro _ pa)
      refine Entails.trans ?_ (sepExists_intro _ sa)
      exact pure_sepConj_intro_left ⟨hnz, h64, hpa, hsa⟩ (by sep_frame)
    · intro rb ab _hab
      have halloc : allocaRes libc_realloc_l2.allocas ab = emp := rfl
      rw [halloc, sepConj_emp]
      dsimp only [reallocShrinkSpec, roPair]
      refine Entails.trans (show _ ⊢
          ⌜rb.x0 = ptr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧
            ptr ≠ 0#64 ∧ 0 < bs.length ∧ bs.length < oldReq ∧
            bs.length ≤ MAX_MALLOC_REQ ∧ reallocPhysCost bs.length ≤ physAvail ∧
            reallocSlotsCost bs.length ≤ slotsAvail⌝ ∗
          (RODataAtomLoaded malloc_size_classesAtom pl ∗ RODataAtomLoaded debruijn32_5048Atom pl ∗
            ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
            MallocngBlock γ ptr oldReq ∗ MallocngHeapPAt vg P γ pl physAvail slotsAvail) by sep_frame) ?_
      refine pure_sepConj_elim_left fun
        ⟨hx0, hx1, hptr_nz, hnew_lo, hlt_shrink, hnew_hi, hphys_avail, hslots_avail⟩ => ?_
      have hargs : readCallConvArgs cc2_1 rb = [Val.int .w64 ptr, Val.int .w64 (BitVec.ofNat 64 bs.length)] := by
        change [Val.int .w64 rb.x0, Val.int .w64 rb.x1] = _
        rw [hx0, hx1]
      rw [hargs]
      have hCallMalloc : envCtx.calls symMallocImpl ccMallocImpl malV4 := Or.inl ⟨rfl, rfl, rfl⟩
      have hCallMemcpy : envCtx.calls symMemcpy ccMemcpy mcpV4 := Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
      have hCallFree : envCtx.calls symLibcFree ccLibcFree freV4 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
      have hCallMremap : ∀ (metaAddr : BitVec 64) (activeByte : BitVec 8) (remSlack off' uninitReq : Nat),
          envCtx.calls symMremap ccMremap
            (v4SpecOfAbiSpec1 ccMremap cc4_1
              (mremapShrinkPrefixSpecAt vg metaAddr activeByte remSlack off' uninitReq bs)) :=
        fun metaAddr activeByte remSlack off' uninitReq =>
          Or.inr (Or.inr (Or.inr ⟨rfl, rfl, metaAddr, activeByte, remSlack, off', uninitReq, rfl⟩))
      dsimp only [wpFnTerm]
      refine Entails.trans (by sep_frame)
        (wp_realloc_entry_to_21_p_at (vg := vg) (F := RODataAtomLoaded debruijn32_5048Atom pl)
          hSymCtx hSymSc hptr_nz hnew_hi ?_)
      intro st physExtra slotsExtra retiredIds allocId info gPos idx hgPos hidx off
        g remSlack offset16 flags hinv hcap hP _htbl hsl hptr hptr_al hptr_64 hinfo_ptr hinfo_req
      have hgw := inv_groups_wf hinv g (List.getElem_mem hgPos)
      have hsf := reallocSlotFacts_of_userAlloc hgw hidx hsl
      let Rest21 : SepProp :=
        RODataAtomLoaded malloc_size_classesAtom pl ∗
        RODataAtomLoaded debruijn32_5048Atom pl ∗
        ptsTo ptr .full bs ∗
        ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
        ghostNatMapFrag γ allocId .full (encodeBlockInfo info) ∗
        ghostNatMapAuth γ st.allocTable ∗
        sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
        mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
        ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
        ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
        brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
        protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
        sepList (metaAreaSep st.secret) st.metaAreas ∗
        sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
        ptsTo (ptr - 4#64) .full (ibHeaderBytes idx remSlack offset16) ∗
        activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
        groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
        physMem (physAvail + physExtra) ∗ vaSlotsAt vg (slotsAvail + slotsExtra)
      refine Entails.trans (by dsimp only [Rest21]; sep_frame)
        (wp_realloc_slack_21_to_28_at (vg := vg) (F := Rest21) hinv hgPos hidx hsl hptr hnew_hi
          (fun hfit_max hnew_thr => ?_)
          (fun _hor => ?_))
      · let Rest29 : SepProp :=
          ptsTo ptr .full bs ∗
          ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
          ghostNatMapFrag γ allocId .full (encodeBlockInfo info) ∗
          ghostNatMapAuth γ st.allocTable ∗
          sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
          mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
          ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
          ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
          brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
          protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
          sepList (metaAreaSep st.secret) st.metaAreas ∗
          sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
          ptsTo (ptr - 4#64) .full (ibHeaderBytes idx remSlack offset16) ∗
          activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
          activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) (g.slotEndAddr idx) remSlack ∗
          groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
          sepList (slotSep g) (eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
          sepList (groupSepAt vg) (eraseAt st.groups gPos) ∗
          physMem (physAvail + physExtra) ∗ vaSlotsAt vg (slotsAvail + slotsExtra)
        refine Entails.trans (by dsimp only [Rest21, Rest29]; sep_frame)
          (wp_realloc_sizeToClass_29_to_33 (F := Rest29) hSymSc hSymDeb hnew_thr hsf.sc_cases
            (fun hsc48 => ?_) ?_)
        · exact Entails.trans (by dsimp only [Rest29]; sep_frame)
            (wp_realloc_shrink_inplace_40_at (vg := vg) (P := P) (γ := γ) (pl := pl)
              (retiredIds := retiredIds) (info := info) hinv hcap
              (hP_inplace st physExtra slotsExtra allocId gPos idx off hgPos hidx hinv hcap hP hsl hsc48
                hnew_thr (by have := hsf.fit_stride; omega))
              hgPos hidx hsl hsc48 hptr hptr_nz hptr_al hlt_shrink hfit_max hnew_thr)
        · exact Entails.trans (by dsimp only [Rest29]; sep_frame)
            (wp_realloc_shrink_fallback_34_at (vg := vg) (P := P) (γ := γ) (pl := pl)
              (retiredIds := retiredIds) (info := info)
              hCallMalloc hCallMemcpy hCallFree hinv hcap hP hgPos hidx hsl
              hptr hptr_nz hptr_al hptr_64 hinfo_ptr hinfo_req hnew_lo hnew_hi hlt_shrink
              hphys_avail hslots_avail)
      · exact Entails.trans (by dsimp only [Rest21]; sep_frame)
          (wp_realloc_shrink_mremap_45_at (vg := vg) (P := P) (γ := γ) (pl := pl)
            (retiredIds := retiredIds) (info := info)
            hCallMalloc hCallMemcpy hCallFree hCallMremap hinv hcap hP hgPos hidx hsl
            hptr hptr_nz hptr_al hptr_64 hinfo_ptr hinfo_req hnew_lo hlt_shrink hnew_hi
            hphys_avail hslots_avail (hP_slot st physExtra slotsExtra hinv hcap hP)
            (fun newBase newPages hidx0 hsl0 hsc63 hle_pg hnew_pg hmin hpg hva =>
              hP_mremap st physExtra slotsExtra allocId gPos off hgPos hidx0 newBase newPages
                hinv hcap hP hsl0 hsc63 hle_pg hnew_pg hmin hpg hva))
  rw [hpl.sym_realloc]; apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  have hpc0 : pl.atomAddr reallocAtom.id = pl.atomAddr reallocAtom.id + BitVec.ofNat 64 0 := by simp
  rw [hpc0]
  refine Reaches.mono_pre (by sep_frame)
    (step_atom_tail_jump26_conseq (atom := reallocAtom) (pl := pl) (off := 0x0)
      (rb0 := rb0) (rb := rb0) (cap := 4960) (R := emp)
      hcode_wrap rfl rfl rfl rfl (by decide) (by decide) rfl {} hsp0 (Nat.le_refl _)
      (by simp [LinkPlacement.callTarget, hpl.ven_realloc, LinkPlacement.targetBase]; exact hlibc)
      fun _ _ => by sep_frame)

end ReallocShrinkImpl

/-- `_RNvCs1njKG4L9aB3_7___rustc13___rdl_realloc` shrink contract delegating `align = 1` to `realloc`. -/
theorem rdl_realloc_shrink_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (bs : List (BitVec 8))
    (oldReq physAvail slotsAvail : Nat)
    (hsym : pl.symAddr rdlReallocSym = pl.atomAddr rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom.id)
    (hven : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom.id 0x40 = none)
    (hrealloc : AbiCallOk onExit (pl.symAddr "realloc") m.Ctx
      (reallocShrinkSpec m.Heap m.Block ptr bs oldReq physAvail slotsAvail m.reallocStackNeed)) :
    AbiCallOk onExit (pl.symAddr rdlReallocSym) (rdlReallocCtx pl m)
      (rdlReallocShrinkBudgetSpec m.Heap m.Block ptr bs oldReq physAvail slotsAvail
        (Nat.max 64 m.reallocStackNeed)) := by
  rw [hsym]
  have hm_ctx : rdlReallocCtx pl m ⊢ m.Ctx := sepConj_elim_right _ _
  have hrealloc' := AbiCallOk.mono_ctx hm_ctx hrealloc
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [rdlReallocShrinkBudgetSpec]
  sym_open_inv as ⟨hx0, _hx1, hx2, hx3, hne, hpos, hlt, hnewMax, hphys, hslots⟩
  have hmax_lt64 : MAX_MALLOC_REQ < 2 ^ 64 := by decide
  subst hx0
  sym_stack_alloc 64; sym_steps; sym_branch hbr
  · exfalso; rw [hx2] at hbr; simp [BitVec.lt_def] at hbr
  · sym_steps; sym_branch hbr2
    · exfalso; rw [hx2, hx3] at hbr2; simp [BitVec.lt_def] at hbr2; omega
    · sym_steps; sym_stack_free
      have hx19_restore :
          word64OfBytesLE (AtomSep.Pure.readSlice (leBytes64 rb.x20 ++ leBytes64 rb.x19) 0 16) 8 = rb.x19 := by
        simp [AtomSep.Pure.readSlice, List.take_of_length_le]
      have hx20_restore :
          word64OfBytesLE (AtomSep.Pure.readSlice (leBytes64 rb.x20 ++ leBytes64 rb.x19) 0 16) 0 = rb.x20 := by
        simp [AtomSep.Pure.readSlice, List.take_of_length_le]
      rw [hx19_restore, hx20_restore, hx3]; sym_call hrealloc'

/-! ## 6. Public Entrypoints: `RdlReallocShrinkOk` on `.gib2` & `cliMkMallocngGib2` -/

/-- Discharges `RdlReallocShrinkOk ctx (mkMallocngIfaceGib2 ...)` for any `.gib2` `mallocng`
interface whose `muslDeps.Ctx` provides `MuslAllocDepsCtx pl`. -/
theorem rdlReallocShrinkOk_mkMallocngIfaceGib2 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (hplR : RuntimePlacement pl)
    (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (hmusl_ctx : muslDeps.Ctx ⊢ MuslAllocDepsCtx pl)
    (hsym_mremap : pl.symAddr "mremap" = pl.atomAddr mremapAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hsym_errno_alias : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id)
    (hven_mremap_ret : pl.veneerAt mremapAtom.id 0x34 = none)
    (hven_syscall_ret_errno : pl.veneerAt syscall_retAtom.id 0x24 = none) :
    RdlReallocShrinkOk ctx
      (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ) := by
  let m := mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
  let deps : MallocngDepsIfaceAt .gib2 onExit pl := MallocngDepsIfaceAt.ofMuslAllocDeps muslDeps
  have hm_raw : m.Ctx = MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte := rfl
  have hcode_wrap : m.Ctx ⊢ CodeAtomLoaded reallocAtom pl := by rw [hm_raw]; unfold MallocngCodeRodataCtx; sep_frame
  have hcode_lr : m.Ctx ⊢ CodeAtomLoaded libc_reallocAtom pl := by rw [hm_raw]; unfold MallocngCodeRodataCtx; sep_frame
  have hsc_ro : m.Ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl := by rw [hm_raw]; unfold MallocngCodeRodataCtx; sep_frame
  have hdeb_ro : m.Ctx ⊢ RODataAtomLoaded debruijn32_5048Atom pl := by rw [hm_raw]; unfold MallocngCodeRodataCtx; sep_frame
  have hdeps_ctx : m.Ctx ⊢ deps.Ctx := by rw [hm_raw]; unfold MallocngCodeRodataCtx; sep_frame
  have hmremap_atoms : m.Ctx ⊢
      (CodeAtomLoaded mremapAtom pl ∗ (CodeAtomLoaded syscall_retAtom pl ∗ CodeAtomLoaded errno_locationAtom pl)) :=
    Entails.trans hdeps_ctx (Entails.trans hmusl_ctx (by unfold MuslAllocDepsCtx; sep_cancel))
  have hmremap : ∀ fullBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "mremap") m.Ctx (mremapShrinkVmaSpecAt .gib2 fullBs) :=
    fun fullBs => AbiCallOk.mono_ctx hmremap_atoms
      (mremap_shrink_vma_at_sym_ok .gib2 fullBs hsym_mremap hsym_ret hsym_errno_alias hven_mremap_ret hven_syscall_ret_errno)
  have hcode_lf : m.Ctx ⊢ CodeAtomLoaded libc_freeAtom pl := by rw [hm_raw]; unfold MallocngCodeRodataCtx; sep_frame
  have hcode_nf : m.Ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl := by rw [hm_raw]; unfold MallocngCodeRodataCtx; sep_frame
  have hnl0 : m.Ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] :=
    Entails.trans (show m.Ctx ⊢ LibcPostInitCtx (pl.symAddr "__libc") auxvPtr secureByte by
      rw [hm_raw]; unfold MallocngCodeRodataCtx MallocngLibcAuxvCtx; sep_frame) libcPostInitCtx_need_locks_zero
  have h_free_blk : ∀ (p : BitVec 64) (r pa sa : Nat),
      AbiCallOk onExit (pl.symAddr "__libc_free") m.Ctx
        (freeBlockBudgetSpec (MallocngHeapPAt .gib2 Gib2IfacePred γ pl) (MallocngBlock γ) p r pa sa 1680) :=
    fun p r pa sa => libc_free_block_pq_sym_ok_at (vg := .gib2) (P := Gib2IfacePred) (Q := Gib2IfacePred) (γ := γ)
      hplM deps hcode_lf hcode_nf hsc_ro hnl0 hdeps_ctx p r pa sa
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ hP _ _ hpost => gib2IfacePred_free hP hpost)
  have hshim_code : ctx ⊢ CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvCs1njKG4L9aB3_7_rustc14_rust_reallocAtom pl :=
    Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel)
  have hrdl_code : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom pl :=
    Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel)
  have hctx_rdl : ctx ⊢ rdlReallocCtx pl m := by
    unfold rdlReallocCtx; conv => lhs; rw [pers_dup ctx]
    exact sepConj_mono hrdl_code hm
  intro oldPtr bs oldCap pa sa _hpos _hlt _hmax
  have hrealloc_m : AbiCallOk onExit (pl.symAddr "realloc") m.Ctx
      (reallocShrinkSpec m.Heap m.Block oldPtr bs oldCap pa sa m.reallocStackNeed) :=
    realloc_shrink_sym_ok_at (vg := .gib2) (P := Gib2IfacePred) (γ := γ) hplM deps
      hcode_wrap hcode_lr hsc_ro hdeb_ro hdeps_ctx hmremap m.libc_malloc_impl_ok h_free_blk
      oldPtr bs oldCap pa sa (fun _ _ _ _ _ hP => gib2IfacePred_slot_bound hP)
      (fun st pe se allocId gPos idx off hgPos hidx hinv _ hP hsl hsc48 hthr hfit => by
        have ⟨_, _, hma_len', hphys_sum'⟩ :=
          inPlaceResize_inv (newReq := bs.length) hinv hgPos hidx hsl hsc48 (by change bs.length < 131052; omega) hfit
        dsimp only [Gib2IfacePred] at hP ⊢; rw [hma_len', hphys_sum']; exact hP)
      (fun st pe se allocId gPos off hgPos hidx0 newBase newPages hinv hcap hP hsl hsc63 hle_pg hnew_pg hmin hpg hva => by
        have hcap0 : 4096 * st.metaAreas.length +
            ((st.groups.map GroupDesc.physBytes).sum + newPages * 4096 -
              (st.groups[gPos]'hgPos).mapPages * 4096) ≤ MAX_HEAP_PHYS_INIT := by
          have : maxHeapPhysInit .gib2 ≤ MAX_HEAP_PHYS_INIT := by decide
          omega
        have ⟨_, _, hma_len', hphys_sum'⟩ :=
          mremapResize_inv (newReq := bs.length) hinv hgPos hidx0 hsl hsc63 hnew_pg hmin hpg hva hcap0
        dsimp only [Gib2IfacePred] at hma_len' hphys_sum' hP ⊢; rw [hma_len']; omega)
  exact rust_alloc_shim_tail_jump26_sym_ok hplR.sym_rust_realloc hshim_code
    (by decide) (by decide) (by decide) hplR.ven_rust_realloc
    (AbiCallOk.mono_ctx hctx_rdl
      (rdl_realloc_shrink_sym_ok m oldPtr bs oldCap pa sa hplR.sym_rdl_realloc hplR.ven_rdl_realloc hrealloc_m))

/-- `onExit`-polymorphic raw `.gib2` specialization of `rdlReallocShrinkOk_mkMallocngIfaceGib2`. -/
theorem rdlReallocShrinkOk_cliMkMallocngGib2RawOnExit {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {entryAddr : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr) (sp0 : BitVec 64) (i : Inputs)
    (phdrAddr : BitVec 64) (phnum : Nat) (γ : GName)
    {ctx : SepProp} [SepPersistent ctx]
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (cliMkMallocngGib2RawOnExit onExit hpl sp0 i phdrAddr phnum γ).Ctx) :
    RdlReallocShrinkOk ctx (cliMkMallocngGib2RawOnExit onExit hpl sp0 i phdrAddr phnum γ) := by
  dsimp only [cliMkMallocngGib2RawOnExit] at hm ⊢
  exact rdlReallocShrinkOk_mkMallocngIfaceGib2 hpl.full.mallocng hpl.full.runtime _ _ _ _ _ 0#8 γ hrt hm
    (by rw [cliMuslAllocDepsGib2_ctx]; exact Entails.rfl)
    hpl.cliAll.sym_mremap hpl.cliAll.sym_ret hpl.cliAll.sym_errno_alias
    hpl.cliAll.ven_mremap_ret hpl.cliAll.ven_syscall_ret_errno

/-- `onExit`-polymorphic specialization of `rdlReallocShrinkOk_mkMallocngIfaceGib2` to `cliMkMallocngGib2OnExit`. -/
theorem rdlReallocShrinkOk_cliMkMallocngGib2OnExit {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {entryAddr : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr) (sp0 : BitVec 64) (i : Inputs)
    (phdrAddr : BitVec 64) (phnum : Nat) (γ : GName)
    {ctx : SepProp} [SepPersistent ctx]
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (cliMkMallocngGib2OnExit onExit hpl sp0 i phdrAddr phnum γ).Ctx) :
    RdlReallocShrinkOk ctx (cliMkMallocngGib2OnExit onExit hpl sp0 i phdrAddr phnum γ) := by
  intro oldPtr bs oldCap pa sa hpos hlt hmax
  refine abiCallOk_frame_conseq (cliShaHwStorageInv pl)
    (rdlReallocShrinkOk_cliMkMallocngGib2RawOnExit hpl sp0 i phdrAddr phnum γ hrt hm oldPtr bs oldCap pa sa hpos hlt hmax)
    (Nat.le_refl _)
    (fun _ => by dsimp only [rdlReallocShrinkBudgetSpec, cliMkMallocngGib2OnExit, mallocngWithFrame]; sep_perm)
    (fun _ _ => by
      dsimp only [rdlReallocShrinkBudgetSpec, cliMkMallocngGib2OnExit, mallocngWithFrame]
      simp only [AtomSep.sepExists_sepConj_left]
      exact AtomSep.sepExists_mono fun _ => AtomSep.sepExists_mono fun _ => by sep_perm)

/-- Raw `.gib2` specialization of `rdlReallocShrinkOk_mkMallocngIfaceGib2` to `cliMkMallocngGib2Raw`. -/
theorem rdlReallocShrinkOk_cliMkMallocngGib2Raw {pl : LinkPlacement} {entryAddr : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr) (sp0 : BitVec 64) (i : Inputs)
    (P : Outcome → Prop) (phdrAddr : BitVec 64) (phnum : Nat) (γ : GName)
    {ctx : SepProp} [SepPersistent ctx]
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (cliMkMallocngGib2Raw hpl sp0 i P phdrAddr phnum γ).Ctx) :
    RdlReallocShrinkOk ctx (cliMkMallocngGib2Raw hpl sp0 i P phdrAddr phnum γ) :=
  rdlReallocShrinkOk_cliMkMallocngGib2RawOnExit hpl sp0 i phdrAddr phnum γ hrt hm

/-- Turnkey specialization of `rdlReallocShrinkOk_mkMallocngIfaceGib2` to `cliMkMallocngGib2`. -/
theorem rdlReallocShrinkOk_cliMkMallocngGib2 {pl : LinkPlacement} {entryAddr : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr) (sp0 : BitVec 64) (i : Inputs)
    (P : Outcome → Prop) (phdrAddr : BitVec 64) (phnum : Nat) (γ : GName)
    {ctx : SepProp} [SepPersistent ctx]
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ).Ctx) :
    RdlReallocShrinkOk ctx (cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ) :=
  rdlReallocShrinkOk_cliMkMallocngGib2OnExit hpl sp0 i phdrAddr phnum γ hrt hm

end LibsignalBinary.Proofs.Cli.LinkExtReallocShrink
