/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Chain
public import LibsignalBinary.Proofs.Spqr.Defs
public import LibsignalBinary.Proofs.Spqr.ChainDefs
public import LibsignalBinary.Proofs.Spqr.KeyHistory -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KeyHistoryGrow -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainAddEpochPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainRecvKeyPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainRecvKeyReserve -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainRecvKeyAdvance -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainRecvKeyTail -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.KeyHistoryDrop
import LibsignalBinary.Proofs.Spqr.ChainSendPure
import LibsignalBinary.Proofs.Spqr.ChainRecvKeyGet
import LibsignalBinary.Proofs.Spqr.RawVec
import LibsignalBinary.Proofs.Spqr.RawVecBase
import LibsignalBinary.Proofs.Common.AtomSepHoareBase
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.Lift.AbiBridge
import GeneratedLean.VDec.SpqrChainRecvKeyDecomp
meta import LibsignalBinary.Proofs.Spqr.ChainRecvKeyReserve

/-!
# SPQR v1.6.0 `Chain::recv_key` (`LibsignalBinary.Proofs.Spqr.ChainRecvKey`)

Proves the `0-sorry` `AbiCallOk` contract `chain_recv_key_atom_ok` for `chainRecvKeyAtom`
(`Chain::recv_key(sret @ x0, &mut self @ x1, epoch @ x2, idx @ w3)`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChainRecvKey

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk Dfrac SepProp SepPersistent Entails Reaches emp ptsTo ptsToU32 ptsToU64
  ptsToUninit regsOwn sepExists_intro sepConj_mono_left pure_sepConj_intro_left ptsTo_nil
  ptsTo_append ptsTo_uninit_of_full)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost
  reallocSlotsCost freePhysRefund)
open VerifiedLibraries.RustStd (rustNoAllocShimSym rustNoAllocShimSpec rustAllocSym rdlAllocSpec
  rustReallocSym rdlReallocGrowSpec rustDeallocSym doReserveFreshSpec doReserveGrowSpec
  rawVecGrowCapGen rawVecGrowCapGen_ge_req)
open CryptoGames.HMAC (ShaState toBEBytes)
open CryptoVerification.LibsignalSpqrV1 (ChainError ChainResult Error KeyHistory ChainEpochDirection
  ChainEpoch Chain spqrHkdfWith ChainParamsPB)
open LibsignalBinary.Proofs.Spqr.Defs (SpqrByteVecOwn ChainEpochDirOwn ChainEpochOwn
  VecDequeChainEpochOwn ChainOwn ByteVecResultOwn)
open LibsignalBinary.Proofs.Spqr.ChainDefs (chainRecvKeyAtom sliceConcatAtom hkdfToSliceAtom
  cst32Off0Atom cst16Off100Atom nextKeyInternalAtom
  SpqrChainPlacement SpqrChainCodeCtx hkdfToSliceCallSpec
  sliceConcat2CallSpec vecDequeChainEpochOwn_eq_exists_cap add_ofNat_bound addr_add_nat_add
  roDataAtomLoaded_ptsTo_bounds cst16Off100Atom_bytes128)
open LibsignalBinary.Proofs.Spqr.RawVec (SpqrRawVecCodeCtx)
open LibsignalBinary.Proofs.Spqr.RawVecBase (spqrDoReserveAtom spqrFinishGrowAtom
  spqr_do_reserve_fresh_atom_ok spqr_do_reserve_grow_atom_ok)
open LibsignalBinary.Proofs.Spqr.KeyHistory (add_one_32_beq_zero_false nextKeyInternalSpec
  next_key_internal_atom_ok)
open LibsignalBinary.Proofs.Spqr.KeyHistoryDrop (reaches_bind_framed reaches_forget_ptsTo
  reaches_merge_uninit)
open LibsignalBinary.Proofs.Spqr.KeyHistoryGrow (reaches_materialize_uninit reaches_split_uninit
  reaches_join_ptsTo reaches_split_ptsTo)
open LibsignalBinary.Proofs.Spqr.ChainAddEpochPure (VecTail spqrByteVec_body_eq csel_slotIdx_madd)
open LibsignalBinary.Proofs.Spqr.ChainSendPure (VecDequeAt vecDequeWithCap_eq_exists_at
  pack_vecDequeOwn_of_at vecDequeAt_focus_nth mvn_add_epochIdx split_bytes32_as_u128x2)
open LibsignalBinary.Proofs.Spqr.ChainRecvKeyPure (recvMaxCap recvStepPhys recvStepSlots
  ChainRecvKeyValid chainRecvKeyExcept chainRecvKeyPhysCost chainRecvKeySlotsCost chainRecvKeySpec
  pack_recvKey_ok_empty pack_recvKey_ok_32 pack_recvKey_err_oor pack_recvKey_err_jump
  pack_recvKey_err_u32 bv_trimSize_mul36_eq csel_maxJump_eq csel_maxOoo_eq rev32U32
  leBytes32_rev32U32 rev32U32_involutive word32_eq_rev32_iff_take4_eq_be rev32_lt_iff_bytesLt_be
  mallocPhysCost_le_bound reallocPhysCost_le_bound mallocSlotsCost_le_36 reallocSlotsCost_le_36)
open LibsignalBinary.Proofs.Spqr.ChainRecvKeyReserve (RecvCsPreserved ctr_ne_max_of_lt
  max_malloc_req_lt_pow63 growCap_u8_le_maxCap)
open LibsignalBinary.Proofs.Spqr.ChainRecvKeyAdvance (exactAbiPost reaches_exactAbiPost
  bv64_umulh_eq bv_umulh_div36_mul36_eq tr32_ze64 csel64_maxJump_eq csel64_maxOoo_eq
  recv_lt_extract recv_gt_extract ord_cmp_u32_flags RecvLinkCtx RecvChainRest
  repack_chainOwn_from_recv chain_set_self_eq VecDequeBody unpack_vecDequeAt
  keyAdvanceLoop_done keyAdvanceLoop_step)
open LibsignalBinary.Proofs.Spqr.ChainRecvKeyGet (getLoop_step getLoop_done
  gcLoop_step gcLoop_done word32OfBytesLE_readSlice_drop)
open LibsignalBinary.Proofs.Spqr.ChainRecvKeyTail (CalleeSavedSlotsRecv128 recv_epilogue_f8)
open LibsignalBinary.Proofs.Common.AtomSepHoareBase (
  UninitSegments listNatSum ptsToUninit_eq_segments
)
open GeneratedLean.VDec.SpqrChainRecvKeyDecomp (
  spqrChainRecvKeyMachCFG spqrChainRecvKeyHints spqrChainRecvKeyIR
  spqrChainRecvKey_decompiled spqrChainRecvKey_all64 spqrChainRecvKey_relocs_eq
)
open VDec.IR (CalleeEnv IRReaches Val)
open VDec.Lift (
  calleeEnvOfList calleeAbiEnv_ofList calleeEntryOk_abi calleeEntryOk_abi_atom calleeEntryOk_data
  abiCallSpec abiCallPost liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds_ctx
)

private theorem sp128_toNat {sp : BitVec 64} (h : 128 ≤ sp.toNat) :
    (sp - 128#64).toNat = sp.toNat - 128 := by
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 128 ≤ sp.toNat; omega)]; rfl

private abbrev ordCmpWord (ctr idx : BitVec 32) : BitVec 32 :=
  (if decide (ctr ≤ idx) = true then
      if decide (ctr < idx) = true then 1#32 else 0#32
    else 4294967295#32) &&& 255#32

abbrev recvGtSelf0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} (c : RecvLinkCtx m) : ChainEpochDirection :=
  if c.idx > c.targetLink.recv.ctr + c.ch.params.maxOooKeysOrDefault then
    { c.targetLink.recv with prev := c.targetLink.recv.prev.clear }
  else c.targetLink.recv

private abbrev RecvLinkPreAt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} (c : RecvLinkCtx m)
    (ctx : SepProp) (rb : AtomSep.MachineRegs) (paAvail saAvail stackNeed : Nat) : SepProp :=
  let spF := c.rb0.sp - 128#64
  ctx ∗ regsOwn rb ∗ AtomSep.StackBelow spF (stackNeed - 128) ∗
    ptsToUninit spF 48 ∗ CalleeSavedSlotsRecv128 c.rb0 ∗
    SpqrByteVecOwn m.Block (c.linkPtr + 0x38#64) .full c.targetLink.recv.next ∗
    ptsToU64 (c.linkPtr + 0x50#64) .full (BitVec.ofNat 64 c.capP) ∗
    ptsToU64 (c.linkPtr + 0x58#64) .full c.prevPtr ∗
    ptsToU64 (c.linkPtr + 0x60#64) .full (BitVec.ofNat 64 c.targetLink.recv.prev.data.length) ∗
    ptsToU32 (c.linkPtr + 0x68#64) .full c.targetLink.recv.ctr ∗
    (if c.capP = 0 then emp
     else ptsTo c.prevPtr .full c.targetLink.recv.prev.data ∗
       ptsToUninit (c.prevPtr + BitVec.ofNat 64 c.targetLink.recv.prev.data.length)
         (c.capP - c.targetLink.recv.prev.data.length) ∗ m.Block c.prevPtr c.capP) ∗
    RecvChainRest m.Block c.selfPtr c.linkPtr c.ch c.targetLink c.padSelf c.padR c.Rfocus ∗
    ptsToUninit c.sretPtr 0x20 ∗ m.Heap paAvail saAvail

/-! ## Shared AtomSep Prefix Lemmas (for External Panic/Pool Callers) -/

section RecvKeyBranches
attribute [local irreducible] spqrHkdfWith

set_option maxHeartbeats 800000 in
/-- Shared `targetLink.recv.ctr < idx` path (`0xac .. 0x1c0` plus the `keyJump` error exit)
parameterized over an arbitrary `postSpec`, jump-error post bridge, and `0x1c0` continuation. -/
theorem recv_key_gt_ac_gen {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {F : ShaState → List (BitVec 8) → ShaState} {m : MallocngIface onExit pl}
    (hcode : ctx ⊢ CodeAtomLoaded chainRecvKeyAtom pl)
    (c : RecvLinkCtx m) (rb : AtomSep.MachineRegs) (paAvail saAvail stackNeed : Nat)
    (postSpec : AbiSpec) (hsn_eq : postSpec.stackNeed = stackNeed) (hsn_ge : 128 ≤ stackNeed)
    (hgt_ctr : c.targetLink.recv.ctr < c.idx)
    (hnoP : !(c.ch.recvKey (spqrHkdfWith F) c.epoch c.idx).isPanic)
    (hsp : rb.sp = c.rb0.sp - 128#64) (hx29 : rb.x29 = c.rb0.sp - 128#64 + 0x30#64)
    (hx1 : rb.x1 = c.selfPtr) (hx8 : rb.x8.truncate 32 = c.targetLink.recv.ctr)
    (hx10 : rb.x10.truncate 32 = c.ch.params.maxOooKeys) (hx19 : rb.x19 = c.sretPtr)
    (hx20 : rb.x20.truncate 32 = c.idx) (hx21 : rb.x21 = c.linkPtr + 0x68#64)
    (hx22 : rb.x22 = c.linkPtr) (hcs : RecvCsPreserved c.rb0 rb)
    (hjump_post : c.idx - c.targetLink.recv.ctr > c.ch.params.maxJumpOrDefault →
      chainRecvKeyExcept F c.ch c.epoch c.idx = .error (.keyJump c.targetLink.recv.ctr c.idx) →
      ∀ rb',
        ChainOwn m.Block c.selfPtr .full c.ch ∗
          ByteVecResultOwn m.Block c.sretPtr .full (.error (.keyJump c.targetLink.recv.ctr c.idx)) ∗
          m.Heap paAvail saAvail ⊢ postSpec.post c.rb0 rb')
    (hcont_1c0 : ¬ (c.idx - c.targetLink.recv.ctr > c.ch.params.maxJumpOrDefault) →
      ∀ (capN : Nat) (nextPtr : BitVec 64)
        (self1 : ChainEpochDirection) (prevGc : KeyHistory)
        (rb1c0 : AtomSep.MachineRegs),
        c.targetLink.recv.next.length = 32 →
        32 ≤ capN → capN < 2 ^ 63 → nextPtr ≠ 0#64 → nextPtr.toNat + capN ≤ 2 ^ 64 →
        (recvGtSelf0 c).next.length = 32 →
        ChainEpochDirection.keyAdvanceLoop (spqrHkdfWith F) (recvGtSelf0 c) c.idx c.ch.params = .ok self1 →
        self1.prev.gc self1.ctr c.ch.params = .ok prevGc →
        (∀ n' ok' c',
          ChainEpochDirection.nextKeyInternal (spqrHkdfWith F) self1.next self1.ctr =
            .ok (n', c', (c', ok')) →
          chainRecvKeyExcept F c.ch c.epoch c.idx = .ok
            ({ c.ch with
                 links := c.ch.links.set c.epochIndex
                   { c.targetLink with recv := { ctr := c', next := n', prev := prevGc } } }, ok')) →
        rb1c0.sp = c.rb0.sp - 128#64 → rb1c0.x29 = c.rb0.sp - 128#64 + 0x30#64 →
        rb1c0.x8.truncate 32 = (recvGtSelf0 c).ctr → rb1c0.x19 = c.sretPtr →
        rb1c0.x20.truncate 32 = c.idx → rb1c0.x21 = c.linkPtr + 0x68#64 →
        rb1c0.x22 = c.linkPtr → rb1c0.x23 = BitVec.zeroExtend 64 c.ch.params.maxOooKeysOrDefault →
        rb1c0.x24 = c.rb0.sp - 128#64 + 8#64 → RecvCsPreserved c.rb0 rb1c0 →
        Reaches onExit (pl.atomAddr chainRecvKeyAtom.id + 0x1c0#64)
          (ctx ∗ regsOwn rb1c0 ∗ AtomSep.StackBelow (c.rb0.sp - 128#64) (stackNeed - 128) ∗
            ptsToUninit (c.rb0.sp - 128#64) 8 ∗ ptsToUninit (c.rb0.sp - 128#64 + 8#64) 36 ∗
            ptsToUninit (c.rb0.sp - 128#64 + 44#64) 4 ∗ CalleeSavedSlotsRecv128 c.rb0 ∗
            ptsToU64 (c.linkPtr + 0x38#64) .full (BitVec.ofNat 64 capN) ∗
            ptsTo (c.linkPtr + 0x40#64) .full (leBytes64 nextPtr ++ leBytes64 32#64) ∗
            ptsTo nextPtr .full (recvGtSelf0 c).next ∗ VecTail m.Block capN nextPtr 32 ∗
            ptsToU64 (c.linkPtr + 0x50#64) .full (BitVec.ofNat 64 c.capP) ∗
            ptsToU64 (c.linkPtr + 0x58#64) .full c.prevPtr ∗
            ptsToU64 (c.linkPtr + 0x60#64) .full (BitVec.ofNat 64 (recvGtSelf0 c).prev.data.length) ∗
            ptsToU32 (c.linkPtr + 0x68#64) .full (recvGtSelf0 c).ctr ∗
            (if c.capP = 0 then emp
             else ptsTo c.prevPtr .full (recvGtSelf0 c).prev.data ∗
               ptsToUninit (c.prevPtr + BitVec.ofNat 64 (recvGtSelf0 c).prev.data.length)
                 (c.capP - (recvGtSelf0 c).prev.data.length) ∗ m.Block c.prevPtr c.capP) ∗
            RecvChainRest m.Block c.selfPtr c.linkPtr c.ch c.targetLink c.padSelf c.padR c.Rfocus ∗
            ptsToUninit c.sretPtr 0x20 ∗ m.Heap paAvail saAvail)
          (exactAbiPost c.rb0 postSpec)) :
    Reaches onExit (pl.atomAddr chainRecvKeyAtom.id + 0xac#64)
      (ctx ∗ regsOwn rb ∗ AtomSep.StackBelow (c.rb0.sp - 128#64) (stackNeed - 128) ∗
        ptsToUninit (c.rb0.sp - 128#64) 48 ∗ CalleeSavedSlotsRecv128 c.rb0 ∗
        SpqrByteVecOwn m.Block (c.linkPtr + 0x38#64) .full c.targetLink.recv.next ∗
        ptsToU64 (c.linkPtr + 0x50#64) .full (BitVec.ofNat 64 c.capP) ∗
        ptsToU64 (c.linkPtr + 0x58#64) .full c.prevPtr ∗
        ptsToU64 (c.linkPtr + 0x60#64) .full (BitVec.ofNat 64 c.targetLink.recv.prev.data.length) ∗
        ptsToU32 (c.linkPtr + 0x68#64) .full c.targetLink.recv.ctr ∗
        (if c.capP = 0 then emp
         else ptsTo c.prevPtr .full c.targetLink.recv.prev.data ∗
           ptsToUninit (c.prevPtr + BitVec.ofNat 64 c.targetLink.recv.prev.data.length)
             (c.capP - c.targetLink.recv.prev.data.length) ∗ m.Block c.prevPtr c.capP) ∗
        RecvChainRest m.Block c.selfPtr c.linkPtr c.ch c.targetLink c.padSelf c.padR c.Rfocus ∗
        ptsToUninit c.sretPtr 0x20 ∗ m.Heap paAvail saAvail)
      (exactAbiPost c.rb0 postSpec) := by
  let spF := c.rb0.sp - 128#64; have hsp0_lt := c.rb0.sp.isLt; have hsp0 := c.hsp0; have hsp_ge := c.hsp_ge
  have hspF_toNat : spF.toNat = c.rb0.sp.toNat - 128 := sp128_toNat hsp_ge
  have hspF_al : spF.toNat % 16 = 0 := by omega
  have hlt_false : ¬ (c.idx < c.targetLink.recv.ctr) := by bv_omega
  have heq_false : (c.idx == c.targetLink.recv.ctr) = false := beq_false_of_ne (by intro h; rw [h] at hgt_ctr; exact BitVec.lt_irrefl _ hgt_ctr)
  let w8Full := rb.x8; let w10Full := rb.x10; let w20Full := rb.x20
  have hw8_tr : w8Full.truncate 32 = c.targetLink.recv.ctr := hx8
  have hw10_tr : w10Full.truncate 32 = c.ch.params.maxOooKeys := hx10
  have hw20_tr : w20Full.truncate 32 = c.idx := hx20
  have hrb : rb = { rb with
      sp := spF, x29 := spF + 0x30#64, x1 := c.selfPtr, x8 := w8Full, x10 := w10Full,
      x19 := c.sretPtr, x20 := w20Full, x21 := c.linkPtr + 0x68#64, x22 := c.linkPtr } := by
    cases rb; dsimp only [spF, w8Full, w10Full, w20Full] at *; simp only [hsp, hx29, hx1, hx19, hx21, hx22]
  conv in regsOwn rb => rw [hrb]
  have hblo_ac : decide (w20Full.truncate 32 < w8Full.truncate 32) = false := by rw [hw20_tr, hw8_tr, decide_eq_false_iff_not]; exact hlt_false
  dsimp only [RecvChainRest]; sym_steps to 0xc4
  conv in regsOwn _ => simp (config := { failIfUnchanged := false }) only [hw8_tr, hw20_tr]; rw [csel64_maxJump_eq]; simp (config := { failIfUnchanged := false }) only [tr32_ze64]
  by_cases hjump : c.idx - c.targetLink.recv.ctr > c.ch.params.maxJumpOrDefault
  · have hbls_jump : decide (c.idx - c.targetLink.recv.ctr ≤ c.ch.params.maxJumpOrDefault) = false := by dsimp only [GT.gt] at hjump; rw [decide_eq_false_iff_not]; bv_omega
    have hsret_seg : ptsToUninit c.sretPtr 0x20 = (ptsToUninit c.sretPtr 8 ∗ ptsToUninit (c.sretPtr + 8#64) 1 ∗ ptsToUninit (c.sretPtr + 9#64) 3 ∗
        ptsToUninit (c.sretPtr + 0x0c#64) 8 ∗ ptsToUninit (c.sretPtr + 0x14#64) 12) := by
      have h := ptsToUninit_eq_segments [8, 1, 3, 8, 12] c.sretPtr (by decide); dsimp only [listNatSum, UninitSegments] at h
      rw [addr_add_nat_add c.sretPtr 8 1, addr_add_nat_add c.sretPtr 9 3, addr_add_nat_add c.sretPtr 12 8] at h; exact h
    sep_rw [Entails.of_eq hsret_seg]; sym_steps to 0xf8; conv in ptsTo (c.sretPtr + 0x0c#64) _ _ => rw [hw8_tr, hw20_tr]
    refine reaches_materialize_uninit (c.sretPtr + 9#64) 3 (by sep_frame; exact Entails.rfl) fun pad3 hp3 => ?_
    refine reaches_materialize_uninit (c.sretPtr + 0x14#64) 12 (by sep_frame; exact Entails.rfl) fun pad12 hp12 => ?_
    sep_rw [pack_recvKey_err_jump m.Block c.sretPtr c.targetLink.recv.ctr c.idx pad3 pad12 c.hsret_bnd hp3 hp12]
    have hpack0 := repack_chainOwn_from_recv c c.targetLink.recv.prev c.hprev_le
    dsimp only [RecvChainRest] at hpack0; rw [chain_set_self_eq c.hlink_ok] at hpack0; sep_rw [hpack0]
    have hexc_j : chainRecvKeyExcept F c.ch c.epoch c.idx = .error (.keyJump c.targetLink.recv.ctr c.idx) := by
      unfold chainRecvKeyExcept Chain.recvKey ChainEpochDirection.key
      simp [c.hne0, c.hepoch_ok, c.hlink_ok, hlt_false, heq_false, hjump, ChainResult.ofError, Bind.bind, Except.bind]
    sym_bind_regs rbf8
    have hepi := recv_epilogue_f8 (onExit := onExit) (stackNeed := postSpec.stackNeed) hcode
      (ChainOwn m.Block c.selfPtr .full c.ch ∗ ByteVecResultOwn m.Block c.sretPtr .full (.error (.keyJump c.targetLink.recv.ctr c.idx)) ∗ m.Heap paAvail saAvail)
      c.rb0 rbf8 hsp0 hsp_ge (by omega) rfl (by by_recv_cs)
    exact reaches_exactAbiPost (Reaches.mono_pre (by rw [hsn_eq]; sep_perm) hepi) (hjump_post hjump hexc_j)
  · have hbls_jump : decide (c.idx - c.targetLink.recv.ctr ≤ c.ch.params.maxJumpOrDefault) = true := by dsimp only [GT.gt] at hjump; rw [decide_eq_true_iff]; bv_omega
    obtain ⟨hadd_ooo_lt32, self1, prevGc, _, _, _, hn0_len, hloop_ok, hgc_ok, _, hbridge_ok⟩ := recv_gt_extract c.hne0 c.hepoch_ok c.hlink_ok hgt_ctr hjump hnoP
    let maxOoo := c.ch.params.maxOooKeysOrDefault
    let self0 := if c.idx > c.targetLink.recv.ctr + maxOoo then { c.targetLink.recv with prev := c.targetLink.recv.prev.clear } else c.targetLink.recv
    have hnext_recv_len : c.targetLink.recv.next.length = 32 := by dsimp only [self0] at hn0_len; split at hn0_len <;> exact hn0_len
    conv in SpqrByteVecOwn _ (c.linkPtr + 0x38#64) _ _ => unfold SpqrByteVecOwn
    sym_open_inv as ⟨capN, nextPtr, _, hcN_le, hcN_lt63, hnext_ne, hnext_cap_bnd⟩
    rw [spqrByteVec_body_eq m.Block hcN_le, hnext_recv_len, show c.linkPtr + 0x38#64 + 8#64 = c.linkPtr + 0x40#64 from addr_add_nat_add c.linkPtr 56 8,
      show c.linkPtr + 0x38#64 + 16#64 = c.linkPtr + 0x48#64 from addr_add_nat_add c.linkPtr 56 16, show BitVec.ofNat 64 32 = 32#64 from rfl]
    refine reaches_join_ptsTo (c.linkPtr + 0x40#64) (leBytes64 nextPtr) (leBytes64 32#64) (by simp)
      (by rw [show c.linkPtr + 0x40#64 + BitVec.ofNat 64 (leBytes64 nextPtr).length = c.linkPtr + 0x48#64 from addr_add_nat_add c.linkPtr 64 8]; sep_frame; exact Entails.rfl) ?_
    have hsp_seg := ptsToUninit_eq_segments [8, 36, 4] spF (by decide); dsimp only [listNatSum, UninitSegments] at hsp_seg; simp only [BitVec.add_assoc] at hsp_seg
    sep_rw [Entails.of_eq hsp_seg]; sym_steps to 0x174
    conv in regsOwn _ => simp (config := { failIfUnchanged := false }) only [hw8_tr, hw10_tr, hw20_tr]; rw [csel64_maxOoo_eq]; simp (config := { failIfUnchanged := false }) only [tr32_ze64]
    have hbhs_ovf2 : decide (4294967296 ≤ (w8Full.truncate 32).toNat + c.ch.params.maxOooKeysOrDefault.toNat) = false := by rw [hw8_tr, decide_eq_false_iff_not]; omega
    have hctr_lt_idx : c.targetLink.recv.ctr.toNat < c.idx.toNat := BitVec.lt_def.mp hgt_ctr
    have hcmn_ctr : (w8Full.truncate 32 + BitVec.truncate 32 1#64 == 0#32) = false := by rw [hw8_tr]; exact add_one_32_beq_zero_false (ctr_ne_max_of_lt (idx := c.idx) hctr_lt_idx)
    have hprev_le := c.hprev_le; have hcall1c0 := hcont_1c0 hjump capN nextPtr self1 prevGc
    by_cases hclear : c.idx > c.targetLink.recv.ctr + maxOoo
    · have hbls_clr : decide (w20Full.truncate 32 ≤ w8Full.truncate 32 + c.ch.params.maxOooKeysOrDefault) = false := by dsimp only [GT.gt, maxOoo] at hclear; rw [hw20_tr, hw8_tr, decide_eq_false_iff_not]; bv_omega
      have hself0_eq : recvGtSelf0 c = { c.targetLink.recv with prev := c.targetLink.recv.prev.clear } := by dsimp only [recvGtSelf0]; exact ite_eq_left_iff.mpr fun h => absurd hclear h
      sym_steps to 0x1c0; sym_bind_regs rb1c0
      have hh := hcall1c0 rb1c0 hnext_recv_len (by omega) hcN_lt63 hnext_ne hnext_cap_bnd hn0_len hloop_ok hgc_ok hbridge_ok rfl rfl (by rw [hself0_eq]; exact hw8_tr) rfl hw20_tr rfl rfl rfl rfl (by by_recv_cs)
      rw [hself0_eq] at hh; simp only [KeyHistory.clear, List.length_nil] at hh; dsimp only [RecvChainRest] at hh
      by_cases hcP0 : c.capP = 0
      · simp only [hcP0, ite_true] at hh ⊢; exact Reaches.mono_pre (by sep_perm) hh
      · simp only [hcP0, ite_false] at hh ⊢
        refine reaches_forget_ptsTo c.prevPtr c.targetLink.recv.prev.data.length (by sep_frame; exact Entails.rfl) rfl ?_
        have hprev_bnd := c.hprev_bnd
        refine reaches_merge_uninit c.prevPtr c.targetLink.recv.prev.data.length (c.capP - c.targetLink.recv.prev.data.length) (by omega) (by sep_frame; exact Entails.rfl) ?_
        rw [Nat.add_sub_of_le hprev_le]
        have hemp_nil : ptsToUninit c.prevPtr c.capP = (ptsTo c.prevPtr .full ([] : List (BitVec 8)) ∗ ptsToUninit (c.prevPtr + 0#64) (c.capP - 0)) := by rw [ptsTo_nil, BitVec.add_zero, Nat.sub_zero, AtomSep.emp_sepConj]
        conv in ptsToUninit c.prevPtr c.capP => rw [hemp_nil]
        exact Reaches.mono_pre (by sep_perm) hh
    · have hbls_clr : decide (w20Full.truncate 32 ≤ w8Full.truncate 32 + c.ch.params.maxOooKeysOrDefault) = true := by dsimp only [GT.gt, maxOoo] at hclear; rw [hw20_tr, hw8_tr, decide_eq_true_iff]; bv_omega
      have hself0_eq : recvGtSelf0 c = c.targetLink.recv := by dsimp only [recvGtSelf0]; exact ite_eq_right_iff.mpr fun h => absurd h hclear
      sym_steps to 0x1c0; sym_bind_regs rb1c0
      have hh := hcall1c0 rb1c0 hnext_recv_len (by omega) hcN_lt63 hnext_ne hnext_cap_bnd hn0_len hloop_ok hgc_ok hbridge_ok rfl rfl (by rw [hself0_eq]; exact hw8_tr) rfl hw20_tr rfl rfl rfl rfl (by by_recv_cs)
      rw [hself0_eq] at hh; dsimp only [RecvChainRest] at hh; exact Reaches.mono_pre (by sep_perm) hh

set_option maxHeartbeats 800000 in
/-- Shared `0x40 .. 0x9c` dispatch on an in-range `ch.epochIdx epoch = .ok epochIndex`: focuses
`targetLink`, computes `linkPtr`, and normalizes `x9` to `ord_cmp_u32_flags idx targetLink.recv.ctr`. -/
private theorem recv_key_40_to_9c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hcode : ctx ⊢ CodeAtomLoaded chainRecvKeyAtom pl) (sretPtr selfPtr : BitVec 64) (ch : Chain) (epoch : BitVec 64) (idx : BitVec 32)
    (epochIndex : Nat) (targetLink : ChainEpoch) (paAvail saAvail cPhys cSlots stackNeed : Nat) (rb0 rb : AtomSep.MachineRegs) (post : BitVec 64 → SepProp)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_ge : 128 ≤ rb0.sp.toNat) (hsret_bnd : sretPtr.toNat + 0x20 ≤ 2 ^ 64)
    (hne0 : (epoch == 0#64 && idx == 0#32) = false) (hepoch_ok : ch.epochIdx epoch = .ok epochIndex) (hlink_ok : ch.links[epochIndex]? = some targetLink)
    (hphys : chainRecvKeyPhysCost ch epoch idx ≤ cPhys) (hslots : chainRecvKeySlotsCost ch epoch idx ≤ cSlots)
    (hsp : rb.sp = rb0.sp - 128#64) (hx29 : rb.x29 = rb0.sp - 128#64 + 0x30#64) (hx1 : rb.x1 = selfPtr) (hx2 : rb.x2 = epoch)
    (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20.truncate 32 = idx) (hcs : RecvCsPreserved rb0 rb)
    (hcont_9c : ∀ (c : RecvLinkCtx m) (rb9c : AtomSep.MachineRegs),
      c.sretPtr = sretPtr → c.selfPtr = selfPtr → c.ch = ch → c.epoch = epoch → c.idx = idx → c.epochIndex = epochIndex → c.targetLink = targetLink →
      c.physAvail = cPhys → c.slotsAvail = cSlots → c.rb0 = rb0 → rb9c.sp = rb0.sp - 128#64 → rb9c.x29 = rb0.sp - 128#64 + 0x30#64 →
      rb9c.x1 = selfPtr → rb9c.x8.truncate 32 = targetLink.recv.ctr → rb9c.x9 = BitVec.zeroExtend 64 (ordCmpWord targetLink.recv.ctr idx) →
      rb9c.pstate = AtomSep.logicalPState (ordCmpWord targetLink.recv.ctr idx) → rb9c.x19 = sretPtr → rb9c.x20.truncate 32 = idx →
      rb9c.x21 = c.linkPtr + 0x68#64 → rb9c.x22 = c.linkPtr → RecvCsPreserved rb0 rb9c →
      Reaches onExit (pl.atomAddr chainRecvKeyAtom.id + 0x9c#64) (RecvLinkPreAt c ctx rb9c paAvail saAvail stackNeed) post) :
    Reaches onExit (pl.atomAddr chainRecvKeyAtom.id + 0x40#64)
      (ctx ∗ regsOwn rb ∗ AtomSep.StackBelow (rb0.sp - 128#64) (stackNeed - 128) ∗ ptsToUninit (rb0.sp - 128#64) 48 ∗
        CalleeSavedSlotsRecv128 rb0 ∗ ChainOwn m.Block selfPtr .full ch ∗ ptsToUninit sretPtr 0x20 ∗ m.Heap paAvail saAvail) post := by
  let spF := rb0.sp - 128#64; let w20Full := rb.x20; have hw20_tr : w20Full.truncate 32 = idx := hx20
  have hrb : rb = { rb with
      sp := spF, x29 := spF + 0x30#64, x1 := selfPtr, x2 := epoch, x19 := sretPtr, x20 := w20Full } := by
    cases rb; dsimp only [spF, w20Full] at *; simp only [hsp, hx29, hx1, hx2, hx19]
  conv in regsOwn rb => rw [hrb]
  sym_open_inv [ChainOwn] as ⟨padSelf, hself_bnd, hpadSelf⟩
  rw [vecDequeChainEpochOwn_eq_exists_cap]; sym_open_inv as ⟨cap⟩
  rw [vecDequeWithCap_eq_exists_at]; sym_open_inv as ⟨head, bufPtr⟩
  obtain ⟨Body, hBody_eq, hvd_eq, _⟩ := unpack_vecDequeAt m.Block selfPtr bufPtr cap head ch.links
  rw [hvd_eq]; sym_open_inv as ⟨hhdr_bnd, hlen_le, hcap_lt63, _, hhd_pos, hbuf_ne, hbuf_al, hbuf_bnd⟩
  have ⟨hng_cur, hback_lt, heI_eq, hidx_lt⟩ : ¬ (epoch > ch.currentEpoch) ∧ (ch.currentEpoch - epoch).toNat < ch.links.length ∧
      epochIndex = ch.links.length - 1 - (ch.currentEpoch - epoch).toNat ∧ epochIndex < ch.links.length := by
    unfold Chain.epochIdx at hepoch_ok; split at hepoch_ok; · cases hepoch_ok
    · rename_i hng; dsimp only at hepoch_ok; split at hepoch_ok; · cases hepoch_ok
      · rename_i hnb; cases hepoch_ok; exact ⟨hng, Nat.lt_of_not_ge hnb, rfl, by omega⟩
  let back := (ch.currentEpoch - epoch).toNat
  have hle_cur : epoch ≤ ch.currentEpoch := by dsimp only [GT.gt] at hng_cur; bv_omega
  have hblo48 : decide (ch.currentEpoch < epoch) = false := by dsimp only [GT.gt] at hng_cur; exact decide_eq_false hng_cur
  have hbhs54 : decide (BitVec.ofNat 64 ch.links.length ≤ ch.currentEpoch - epoch) = false := by
    rw [decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have hhd_lt : head < cap := hhd_pos (by omega); have hidx_lt_cap : epochIndex < cap := Nat.lt_of_lt_of_le hidx_lt hlen_le
  have hblo60 : decide ((BitVec.ofNat 64 ch.links.length).toNat + (~~~(ch.currentEpoch - epoch)).toNat < 18446744073709551616) = false := by
    rw [decide_eq_false_iff_not, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), BitVec.toNat_not]; omega
  rw [hBody_eq]; dsimp only [VecDequeBody]
  obtain ⟨_, Rfocus, hex_focus, hrep_focus⟩ := vecDequeAt_focus_nth m.Block selfPtr bufPtr cap head epochIndex ch.links hhdr_bnd hlen_le hcap_lt63 hhd_lt hbuf_ne hbuf_al hbuf_bnd hlink_ok
  sep_rw [hex_focus]
  let linkIdx := if head + epochIndex < cap then head + epochIndex else head + epochIndex - cap
  let linkPtr := bufPtr + BitVec.ofNat 64 (linkIdx * 112)
  have hlink_bnd : linkPtr.toNat + 0x70 ≤ 2 ^ 64 := add_ofNat_bound (n1 := linkIdx * 112) (n2 := 112) (by omega)
  dsimp only [ChainEpochOwn]; conv in ChainEpochDirOwn _ (linkPtr + 0x38#64) _ _ => unfold ChainEpochDirOwn
  rw [show linkPtr + 0x38#64 + 0x18#64 = linkPtr + 0x50#64 from addr_add_nat_add linkPtr 56 24,
    show linkPtr + 0x38#64 + 0x30#64 = linkPtr + 0x68#64 from addr_add_nat_add linkPtr 56 48,
    show linkPtr + 0x38#64 + 0x34#64 = linkPtr + 0x6c#64 from addr_add_nat_add linkPtr 56 52]
  conv in SpqrByteVecOwn _ (linkPtr + 0x50#64) _ _ => unfold SpqrByteVecOwn
  sym_open_inv as ⟨padR, capP, prevPtr, _, _, hpadR, _, hprev_le, hcapP_lt63, hprev_ne, hprev_bnd⟩
  rw [show linkPtr + 0x50#64 + 8#64 = linkPtr + 0x58#64 from addr_add_nat_add linkPtr 80 8,
    show linkPtr + 0x50#64 + 16#64 = linkPtr + 0x60#64 from addr_add_nat_add linkPtr 80 16]; simp only [↓reduceIte]
  refine reaches_join_ptsTo (selfPtr + 8#64) (leBytes64 bufPtr) (leBytes64 (BitVec.ofNat 64 head)) (by simp)
    (by rw [show selfPtr + 8#64 + BitVec.ofNat 64 (leBytes64 bufPtr).length = selfPtr + 0x10#64 from addr_add_nat_add selfPtr 8 8]; sep_frame; exact Entails.rfl) ?_
  obtain ⟨_, hcsel_madd⟩ := csel_slotIdx_madd (bufPtr := bufPtr) hhd_lt hidx_lt_cap hcap_lt63
  sym_steps to 0x64; have hmvn := mvn_add_epochIdx hle_cur hback_lt (by omega); rw [← heI_eq] at hmvn
  conv in regsOwn _ => rw [hmvn]
  sym_steps to 0x88
  refine reaches_split_ptsTo (selfPtr + 8#64) (leBytes64 bufPtr) (leBytes64 (BitVec.ofNat 64 head)) (by simp) (by sep_frame; exact Entails.rfl) ?_
  rw [show selfPtr + 8#64 + BitVec.ofNat 64 (leBytes64 bufPtr).length = selfPtr + 0x10#64 from addr_add_nat_add selfPtr 8 8]
  conv in ptsTo (selfPtr + 8#64) .full (leBytes64 bufPtr) => change ptsToU64 (selfPtr + 8#64) .full bufPtr
  conv in ptsTo (selfPtr + 0x10#64) .full (leBytes64 (BitVec.ofNat 64 head)) => change ptsToU64 (selfPtr + 0x10#64) .full (BitVec.ofNat 64 head)
  have hx22_link : bufPtr + ((BitVec.ofNat 64 head + BitVec.ofNat 64 epochIndex) -
      (if decide (BitVec.ofNat 64 head + BitVec.ofNat 64 epochIndex < BitVec.ofNat 64 cap) = true then 0#64 else BitVec.ofNat 64 cap)) *
        BitVec.zeroExtend 64 (BitVec.truncate 32 112#64) = linkPtr := by
    change bufPtr + (_ - (if _ = true then _ else _)) * 112#64 = _
    rw [show ∀ (b : Bool) (x y : BitVec 64), (if b = true then x else y) = cond b x y by intro b x y; cases b <;> rfl]; exact hcsel_madd
  conv in regsOwn _ => rw [hx22_link]
  sym_steps to 0x9c
  have hx9_norm : (BitVec.zeroExtend 64 (BitVec.truncate 32 (if decide (targetLink.recv.ctr ≤ BitVec.truncate 32 w20Full) = true then
      BitVec.zeroExtend 64 (BitVec.truncate 32 (if decide (BitVec.truncate 32 w20Full ≤ targetLink.recv.ctr) = true then
        BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) else BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) + 1#64))
      else 18446744073709551615#64)) &&& 1095216660735#64) = BitVec.zeroExtend 64 (ordCmpWord targetLink.recv.ctr idx) := by
    rw [hw20_tr]; unfold ordCmpWord
    by_cases h1 : targetLink.recv.ctr ≤ idx
    · by_cases h2 : idx ≤ targetLink.recv.ctr
      · rw [decide_eq_true h1, decide_eq_true h2, show decide (targetLink.recv.ctr < idx) = false by rw [decide_eq_false_iff_not, BitVec.lt_def]; rw [BitVec.le_def] at h1 h2; omega]; rfl
      · rw [decide_eq_true h1, decide_eq_false h2, show decide (targetLink.recv.ctr < idx) = true by rw [decide_eq_true_iff, BitVec.lt_def]; rw [BitVec.le_def] at h1 h2; omega]; rfl
    · rw [decide_eq_false h1]; simp only [Bool.false_eq_true, ↓reduceIte]; rfl
  conv in regsOwn _ => rw [hx9_norm]
  let RfocusFull : SepProp := ptsToU64 selfPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (selfPtr + 8#64) .full bufPtr ∗
    ptsToU64 (selfPtr + 0x10#64) .full (BitVec.ofNat 64 head) ∗ ptsToU64 (selfPtr + 0x18#64) .full (BitVec.ofNat 64 ch.links.length) ∗ Rfocus
  have hrep_focus_full : ∀ ep', ChainEpochOwn m.Block linkPtr .full ep' ∗ RfocusFull ⊢ VecDequeAt m.Block selfPtr bufPtr cap head (ch.links.set epochIndex ep') :=
    fun ep' => Entails.trans (by dsimp only [RfocusFull, linkPtr, linkIdx]; sep_cancel) (hrep_focus ep')
  sym_bind_regs rb9c
  let cLink : RecvLinkCtx m :=
    { sretPtr, selfPtr, bufPtr, linkPtr, prevPtr, cap, head, epochIndex, capP, physAvail := cPhys, slotsAvail := cSlots, ch, targetLink, epoch, idx,
      padSelf, padR, Rfocus := RfocusFull, rb0, hsp0, hsp_ge, hsret_bnd, hself_bnd, hlink_bnd, hprev_le, hcapP_lt63, hprev_ne, hprev_bnd, hpadSelf, hpadR, hne0, hepoch_ok, hlink_ok,
      hphys, hslots, hrep_focus := hrep_focus_full }
  have hcall := hcont_9c cLink rb9c rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by dsimp only [rb9c]; exact tr32_ze64 _) rfl rfl rfl (by dsimp only [rb9c]; exact hw20_tr) rfl rfl (by by_recv_cs)
  exact Reaches.mono_pre (by dsimp only [RecvLinkPreAt, RecvChainRest, RfocusFull, cLink, spF]; sep_cancel) hcall

private theorem recv_prologue_to_40_ne0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hcode : ctx ⊢ CodeAtomLoaded chainRecvKeyAtom pl)
    (sretPtr selfPtr epoch : BitVec 64) (idx : BitVec 32) (stackNeed : Nat) (R : SepProp) (rb0 : AtomSep.MachineRegs) (post : BitVec 64 → SepProp)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsn128 : 128 ≤ stackNeed) (hx0 : rb0.x0 = sretPtr) (hx1 : rb0.x1 = selfPtr) (hx2 : rb0.x2 = epoch)
    (hx3_tr : rb0.x3.truncate 32 = idx) (hne0 : (epoch == 0#64 && idx == 0#32) = false)
    (hcont : ∀ rb40 : AtomSep.MachineRegs, 128 ≤ rb0.sp.toNat → rb40.sp = rb0.sp - 128#64 → rb40.x29 = rb0.sp - 128#64 + 0x30#64 →
      rb40.x1 = selfPtr → rb40.x2 = epoch → rb40.x19 = sretPtr → rb40.x20.truncate 32 = idx → RecvCsPreserved rb0 rb40 →
      Reaches onExit (pl.atomAddr chainRecvKeyAtom.id + 0x40#64)
        (ctx ∗ regsOwn rb40 ∗ AtomSep.StackBelow (rb0.sp - 128#64) (stackNeed - 128) ∗ ptsToUninit (rb0.sp - 128#64) 48 ∗ CalleeSavedSlotsRecv128 rb0 ∗ R) post) :
    Reaches onExit (pl.atomAddr chainRecvKeyAtom.id) (ctx ∗ regsOwn rb0 ∗ AtomSep.StackBelow rb0.sp stackNeed ∗ R) post := by
  subst hx0 hx1 hx2; sym_stack_alloc 128; let spF := rb0.sp - 128#64; sym_steps to 0x24
  have hor_idx : (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 idx) = BitVec.zeroExtend 64 idx := by simp
  conv in regsOwn _ => simp (config := { failIfUnchanged := false }) only [hx3_tr, hor_idx]
  have hpack_cs : (ptsTo (spF + 0x30#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗ ptsTo (spF + 0x40#64) .full (leBytes64 rb0.x25) ∗
      ptsToUninit (spF + 0x48#64) 8 ∗ ptsTo (spF + 0x50#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
      ptsTo (spF + 0x60#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗ ptsTo (spF + 0x70#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)) ⊢
      CalleeSavedSlotsRecv128 rb0 := by unfold CalleeSavedSlotsRecv128; dsimp only; sep_perm
  dsimp only [spF] at hpack_cs; sep_rw [hpack_cs]
  by_cases hex2_0 : rb0.x2 = 0#64
  · have hcbnz_w20 : (idx != 0#32) = true := bne_iff_ne.mpr fun hz => by simp [hex2_0, hz] at hne0
    conv in regsOwn _ => rw [hex2_0]
    sym_steps to 0x40; sym_bind_regs rb40
    exact Reaches.mono_pre (by sep_perm) (hcont rb40 (by omega) rfl rfl rfl (by dsimp only [rb40]; exact hex2_0.symm) rfl (by dsimp only [rb40]; simp) (AtomSep.CalleeSavedPreserved.refl rb0))
  · have hcbnz_x2 : (rb0.x2 != 0#64) = true := bne_iff_ne.mpr hex2_0
    sym_steps to 0x40; sym_bind_regs rb40
    exact Reaches.mono_pre (by sep_perm) (hcont rb40 (by omega) rfl rfl rfl rfl rfl (by dsimp only [rb40]; simp) (AtomSep.CalleeSavedPreserved.refl rb0))

/-- Shared `0x00 .. 0xac` prologue for `Chain::recv_key` on the in-range `targetLink.recv.ctr < idx`
path, handing `c : RecvLinkCtx m` and `rbac` directly to a `0xac` continuation. -/
theorem recv_key_prologue_to_ac_gt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hcode : ctx ⊢ CodeAtomLoaded chainRecvKeyAtom pl)
    (sretPtr selfPtr : BitVec 64) (ch : Chain) (epoch : BitVec 64) (idx : BitVec 32)
    (epochIndex : Nat) (targetLink : ChainEpoch)
    (paAvail saAvail stackNeed : Nat) (rb0 : AtomSep.MachineRegs)
    (post : BitVec 64 → SepProp)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_ge : stackNeed ≤ rb0.sp.toNat) (hsn128 : 128 ≤ stackNeed)
    (hx0 : rb0.x0 = sretPtr) (hx1 : rb0.x1 = selfPtr) (hx2 : rb0.x2 = epoch)
    (hx3_tr : rb0.x3.truncate 32 = idx)
    (hsret_bnd : sretPtr.toNat + 0x20 ≤ 2 ^ 64)
    (hne0 : (epoch == 0#64 && idx == 0#32) = false)
    (hepoch_ok : ch.epochIdx epoch = .ok epochIndex)
    (hlink_ok : ch.links[epochIndex]? = some targetLink)
    (hgt_ctr : targetLink.recv.ctr < idx)
    (hcont_ac : ∀ (c : RecvLinkCtx m) (rbac : AtomSep.MachineRegs),
      c.sretPtr = sretPtr → c.selfPtr = selfPtr → c.ch = ch → c.epoch = epoch → c.idx = idx →
      c.epochIndex = epochIndex → c.targetLink = targetLink → c.rb0 = rb0 →
      rbac.sp = rb0.sp - 128#64 → rbac.x29 = rb0.sp - 128#64 + 0x30#64 →
      rbac.x1 = selfPtr → rbac.x8.truncate 32 = targetLink.recv.ctr →
      rbac.x10.truncate 32 = ch.params.maxOooKeys → rbac.x19 = sretPtr →
      rbac.x20.truncate 32 = idx → rbac.x21 = c.linkPtr + 0x68#64 →
      rbac.x22 = c.linkPtr → RecvCsPreserved rb0 rbac →
      Reaches onExit (pl.atomAddr chainRecvKeyAtom.id + 0xac#64)
        (ctx ∗ regsOwn rbac ∗ AtomSep.StackBelow (rb0.sp - 128#64) (stackNeed - 128) ∗
          ptsToUninit (rb0.sp - 128#64) 48 ∗ CalleeSavedSlotsRecv128 rb0 ∗
          SpqrByteVecOwn m.Block (c.linkPtr + 0x38#64) .full targetLink.recv.next ∗
          ptsToU64 (c.linkPtr + 0x50#64) .full (BitVec.ofNat 64 c.capP) ∗
          ptsToU64 (c.linkPtr + 0x58#64) .full c.prevPtr ∗
          ptsToU64 (c.linkPtr + 0x60#64) .full (BitVec.ofNat 64 targetLink.recv.prev.data.length) ∗
          ptsToU32 (c.linkPtr + 0x68#64) .full targetLink.recv.ctr ∗
          (if c.capP = 0 then emp
           else ptsTo c.prevPtr .full targetLink.recv.prev.data ∗
             ptsToUninit (c.prevPtr + BitVec.ofNat 64 targetLink.recv.prev.data.length)
               (c.capP - targetLink.recv.prev.data.length) ∗ m.Block c.prevPtr c.capP) ∗
          RecvChainRest m.Block selfPtr c.linkPtr ch targetLink c.padSelf c.padR c.Rfocus ∗
          ptsToUninit sretPtr 0x20 ∗ m.Heap paAvail saAvail)
        post) :
    Reaches onExit (pl.atomAddr chainRecvKeyAtom.id)
      (ctx ∗ regsOwn rb0 ∗ AtomSep.StackBelow rb0.sp stackNeed ∗
        ChainOwn m.Block selfPtr .full ch ∗ ptsToUninit sretPtr 0x20 ∗ m.Heap paAvail saAvail)
      post := by
  refine recv_prologue_to_40_ne0 hcode sretPtr selfPtr epoch idx stackNeed _ rb0 post
    hsp0 hsn128 hx0 hx1 hx2 hx3_tr hne0 fun rb40 _ hsp40 hx29_40 hx1_40 hx2_40 hx19_40 hx20_40 hcs40 => ?_
  refine recv_key_40_to_9c hcode sretPtr selfPtr ch epoch idx epochIndex targetLink
    paAvail saAvail (chainRecvKeyPhysCost ch epoch idx) (chainRecvKeySlotsCost ch epoch idx)
    stackNeed rb0 rb40 post hsp0 (Nat.le_trans hsn128 hsp_ge) hsret_bnd hne0 hepoch_ok hlink_ok
    (Nat.le_refl _) (Nat.le_refl _) hsp40 hx29_40 hx1_40 hx2_40 hx19_40 hx20_40 hcs40 ?_
  intro c rb9c hsret hself hch hep hidx heI hlk _ _ hrb0 hsp9 hx29_9 hx1_9 hx8_9 hx9_9
    hpst9 hx19_9 hx20_9 hx21_9 hx22_9 hcs9
  obtain ⟨_, _, hcmp_gt⟩ := ord_cmp_u32_flags idx targetLink.recv.ctr
  have hw9_1 : ordCmpWord targetLink.recv.ctr idx = 1#32 := hcmp_gt hgt_ctr
  have hrb9c : rb9c = { rb9c with
      x1 := selfPtr, x9 := BitVec.zeroExtend 64 (1#32 : BitVec 32),
      pstate := AtomSep.logicalPState (1#32 : BitVec 32) } := by
    cases rb9c; dsimp only at *; rw [hw9_1] at hx9_9 hpst9; simp [hx1_9, hx9_9, hpst9]
  dsimp only [RecvLinkPreAt, RecvChainRest]; rw [hself, hch]
  conv in regsOwn rb9c => rw [hrb9c]
  sym_steps to 0xac; sym_bind_regs rbac
  have hc_call := hcont_ac c rbac hsret hself hch hep hidx heI hlk hrb0
    hsp9 hx29_9 rfl hx8_9 (by dsimp only [rbac]; exact tr32_ze64 _) hx19_9 hx20_9 hx21_9 hx22_9 hcs9
  exact Reaches.mono_pre (by dsimp only [RecvChainRest]; rw [hsret, hlk, hrb0]; sep_cancel) hc_call

end RecvKeyBranches

/-! ## VDec Proof of `chain_recv_key_atom_ok` (`GeneratedLean.VDec.SpqrChainRecvKeyDecomp`) -/

section VDecRecvKey
attribute [local irreducible] spqrHkdfWith

private abbrev recvKeyCallees {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaState → List (BitVec 8) → ShaState) (m : MallocngIface onExit pl) (cs hs as_ rs fs : Nat) : CalleeEnv :=
  calleeEnvOfList pl spqrChainRecvKeyMachCFG.symSigs [
    fun s => ∃ pa sa, s = abiCallSpec 2 1 (rdlAllocSpec m.Heap m.Block pa sa as_),
    fun s => s = abiCallSpec 0 0 rustNoAllocShimSpec,
    fun s => (∃ sp op pa sa, s = abiCallSpec 5 0 (doReserveFreshSpec m.Heap m.Block sp op 1 1 pa sa as_)) ∨
      (∃ sp op oc bs pa sa, s = abiCallSpec 5 0 (doReserveGrowSpec m.Heap m.Block sp op 1 1 oc bs pa sa rs)),
    fun s => ∃ op np cp nxt ctr pa sa, s = abiCallSpec 4 0 (nextKeyInternalSpec F m.Heap op np cp nxt ctr pa sa cs hs fs),
    fun _ => False]

private abbrev PrevBufOwn (block : BitVec 64 → Nat → SepProp) (capP : Nat) (prevPtr : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  if capP = 0 then emp else ptsTo prevPtr .full bs ∗ ptsToUninit (prevPtr + BitVec.ofNat 64 bs.length) (capP - bs.length) ∗ block prevPtr capP

private theorem sub_c_true {n : Nat} {x y : BitVec n} (h : (AtomSep.subPState x y).c = true) : y ≤ x := by
  change ConditionHolds CondCode.CS (AtomSep.subPState x y) = true at h; rw [AtomSep.conditionHolds_CS_subPState, decide_eq_true_iff] at h; exact h
private theorem sub_c_false {n : Nat} {x y : BitVec n} (h : (AtomSep.subPState x y).c = false) : x < y := by
  change ConditionHolds CondCode.CS (AtomSep.subPState x y) = false at h; rw [AtomSep.conditionHolds_CS_subPState, decide_eq_false_iff_not] at h; bv_omega
private theorem sub_not_c_true {n : Nat} {x y : BitVec n} (h : (!(AtomSep.subPState x y).c) = true) : x < y := sub_c_false (Bool.not_eq_true' _ |>.mp h)
private theorem sub_not_c_false {n : Nat} {x y : BitVec n} (h : (!(AtomSep.subPState x y).c) = false) : y ≤ x := sub_c_true (Bool.not_eq_false' _ |>.mp h)
private theorem sub_hi_true {n : Nat} {x y : BitVec n} (h : ((AtomSep.subPState x y).c && !(x == y)) = true) : y < x := by
  have hc := sub_c_true (Bool.and_eq_true _ _ |>.mp h).1; have hne : x ≠ y := by have := (Bool.and_eq_true _ _ |>.mp h).2; simp at this; exact this
  bv_omega
private theorem sub_hi_false {n : Nat} {x y : BitVec n} (h : ((AtomSep.subPState x y).c && !(x == y)) = false) : x ≤ y := by
  by_cases hc : (AtomSep.subPState x y).c = true
  · rw [hc, Bool.true_and] at h; have heq : x = y := by simpa using h
    rw [heq]; exact BitVec.le_refl _
  · have := sub_c_false (Bool.eq_false_iff.mpr hc); bv_omega
private theorem sub_ls_true {n : Nat} {x y : BitVec n} (h : (!((AtomSep.subPState x y).c && !(x == y))) = true) : x ≤ y := sub_hi_false (Bool.not_eq_true' _ |>.mp h)
private theorem sub_ls_false {n : Nat} {x y : BitVec n} (h : (!((AtomSep.subPState x y).c && !(x == y))) = false) : y < x := sub_hi_true (Bool.not_eq_false' _ |>.mp h)
private theorem add32_c_eq {x y : BitVec 32} : (AtomSep.addPState x y).c = decide (2 ^ 32 ≤ x.toNat + y.toNat) := by
  simp only [AtomSep.addPState, AtomSep.AddWithCarry, Bool.false_eq_true, ↓reduceIte, BitVec.msb_eq_decide, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have hx := x.isLt; have hy := y.isLt
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  by_cases h : 2 ^ 32 ≤ x.toNat + y.toNat <;> simp <;> omega
private theorem add64_orn_c_true {len back : BitVec 64} (hlt : back < len) : (!(AtomSep.addPState len (~~~back)).c) = false := by
  simp only [AtomSep.addPState, AtomSep.AddWithCarry, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_false', BitVec.msb_eq_decide, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat, decide_eq_true_iff]
  rw [BitVec.lt_def] at hlt; have hl := len.isLt; have hb := back.isLt
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
private theorem add32_z_eq {x y : BitVec 32} : (AtomSep.addPState x y).z = (x + y == 0#32) := by simp [AtomSep.addPState, AtomSep.AddWithCarry]; bv_omega
private theorem word64_pair_fst (a b : BitVec 64) : word64OfBytesLE (leBytes64 a ++ leBytes64 b) 0 = a := by
  rw [show word64OfBytesLE (leBytes64 a ++ leBytes64 b) 0 = word64OfBytesLE (leBytes64 a) 0 by unfold word64OfBytesLE word32OfBytesLE; simp [leBytes64], AtomSep.Pure.word64OfBytesLE_leBytes64]
private theorem word64_pair_snd (a b : BitVec 64) : word64OfBytesLE (leBytes64 a ++ leBytes64 b) 8 = b := by
  rw [show word64OfBytesLE (leBytes64 a ++ leBytes64 b) 8 = word64OfBytesLE (leBytes64 b) 0 by unfold word64OfBytesLE word32OfBytesLE; simp [leBytes64], AtomSep.Pure.word64OfBytesLE_leBytes64]
private theorem ofNat64_add_eq {a b : Nat} (h : a + b < 2 ^ 64) : BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := a) (by omega), Nat.mod_eq_of_lt (a := b) (by omega), Nat.mod_eq_of_lt (a := a + b) h]
private theorem ofNat64_lt_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : (BitVec.ofNat 64 a < BitVec.ofNat 64 b) ↔ a < b := by
  rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
private theorem ptsToU32_rev32_eq (p : BitVec 64) (w : BitVec 32) : ptsToU32 p .full (BitVec.truncate 32 (Arm64.rev32_64 (BitVec.zeroExtend 64 w))) = ptsTo p .full (toBEBytes 4 w) := by
  dsimp only [ptsToU32]; congr 1; exact leBytes32_rev32U32 w
private theorem leBytes128_take16 {bs : List (BitVec 8)} (h : bs.length = 32) : leBytes128 (word128OfBytesLE (bs.take 16) 0) = bs.take 16 := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [h]), List.drop_zero, List.take_of_length_le (by simp [h])]
private theorem leBytes128_drop16 {bs : List (BitVec 8)} (h : bs.length = 32) : leBytes128 (word128OfBytesLE (bs.drop 16) 0) = bs.drop 16 := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [h]), List.drop_zero, List.take_of_length_le (by simp [h])]
private theorem uninit_of_ptsTo {p : BitVec 64} {bs : List (BitVec 8)} {n : Nat} (h : bs.length = n) : ptsTo p .full bs ⊢ |==> ptsToUninit p n := h ▸ ptsTo_uninit_of_full p bs
private theorem uninit_split2 (p : BitVec 64) (a b : Nat) (hbnd : p.toNat + (a + b) ≤ 2 ^ 64) : ptsToUninit p (a + b) ⊢ ptsToUninit p a ∗ ptsToUninit (p + BitVec.ofNat 64 a) b := by
  have h := ptsToUninit_eq_segments [a, b] p (by dsimp only [listNatSum]; omega); dsimp only [listNatSum, UninitSegments] at h; rw [show a + (b + 0) = a + b by omega] at h; rw [h]; sep_perm
private theorem uninit_join2 (p : BitVec 64) (a b : Nat) (hbnd : p.toNat + (a + b) ≤ 2 ^ 64) : (ptsToUninit p a ∗ ptsToUninit (p + BitVec.ofNat 64 a) b) ⊢ ptsToUninit p (a + b) := by
  have h := ptsToUninit_eq_segments [a, b] p (by dsimp only [listNatSum]; omega); dsimp only [listNatSum, UninitSegments] at h; rw [show a + (b + 0) = a + b by omega] at h; rw [h]; sep_perm
private theorem ptsTo_split_at (p : BitVec 64) (bs : List (BitVec 8)) (k : Nat) (hk : k ≤ bs.length) (hbnd : bs.length ≤ 2 ^ 64) : ptsTo p .full bs ⊢ ptsTo p .full (bs.take k) ∗ ptsTo (p + BitVec.ofNat 64 k) .full (bs.drop k) := by
  have h := ptsTo_append (addr := p) (dq := .full) (bs1 := bs.take k) (bs2 := bs.drop k) (by rw [List.length_take_of_le hk, List.length_drop]; omega); rw [List.take_append_drop, List.length_take_of_le hk] at h; exact Entails.of_eq h
private theorem ptsTo_join_at (p : BitVec 64) (l1 l2 : List (BitVec 8)) (k : Nat) (hk : l1.length = k) (hbnd : l1.length + l2.length ≤ 2 ^ 64) : (ptsTo p .full l1 ∗ ptsTo (p + BitVec.ofNat 64 k) .full l2) ⊢ ptsTo p .full (l1 ++ l2) := by
  subst hk; exact Entails.of_eq (ptsTo_append (addr := p) (dq := .full) (bs1 := l1) (bs2 := l2) hbnd).symm
private theorem ptsToU64_pair_join (p a b : BitVec 64) : (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) ⊢ ptsTo p .full (leBytes64 a ++ leBytes64 b) := ptsTo_join_at p (leBytes64 a) (leBytes64 b) 8 (by simp) (by simp)
private theorem ptsToU64_pair_split (p a b : BitVec 64) : ptsTo p .full (leBytes64 a ++ leBytes64 b) ⊢ ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b := by
  have h := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 a) (bs2 := leBytes64 b) (by simp); rw [show (leBytes64 a).length = 8 by simp] at h; exact Entails.of_eq h

private theorem sret_split_u32_err (p : BitVec 64) : ptsToUninit p 0x20 ⊢ ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 1 ∗ ptsToUninit (p + 9#64) 3 ∗ ptsToUninit (p + 0xc#64) 4 ∗ ptsToUninit (p + 0x10#64) 16 := by
  have h1 := ptsToUninit_eq_segments [8, 1, 3, 4, 16] p (by decide); dsimp only [listNatSum, UninitSegments] at h1; simp only [BitVec.add_assoc] at h1
  rw [show (0x20 : Nat) = 8 + (1 + (3 + (4 + (16 + 0)))) from rfl, h1, show (8#64 : BitVec 64) + 1#64 = 9#64 from rfl, show (8#64 : BitVec 64) + (1#64 + 3#64) = 0xc#64 from rfl, show (8#64 : BitVec 64) + (1#64 + (3#64 + 4#64)) = 0x10#64 from rfl]; sep_perm
private theorem sret_split_jump (p : BitVec 64) : ptsToUninit p 0x20 ⊢ ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 1 ∗ ptsToUninit (p + 9#64) 3 ∗ ptsToUninit (p + 0xc#64) 8 ∗ ptsToUninit (p + 0x14#64) 12 := by
  have h1 := ptsToUninit_eq_segments [8, 1, 3, 8, 12] p (by decide); dsimp only [listNatSum, UninitSegments] at h1; simp only [BitVec.add_assoc] at h1
  rw [show (0x20 : Nat) = 8 + (1 + (3 + (8 + (12 + 0)))) from rfl, h1, show (8#64 : BitVec 64) + 1#64 = 9#64 from rfl, show (8#64 : BitVec 64) + (1#64 + 3#64) = 0xc#64 from rfl, show (8#64 : BitVec 64) + (1#64 + (3#64 + 8#64)) = 0x14#64 from rfl]; sep_perm
private theorem sret_split_oor (p : BitVec 64) : ptsToUninit p 0x20 ⊢ ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 1 ∗ ptsToUninit (p + 9#64) 7 ∗ ptsToUninit (p + 0x10#64) 8 ∗ ptsToUninit (p + 0x18#64) 8 := by
  have h1 := ptsToUninit_eq_segments [8, 1, 7, 8, 8] p (by decide); dsimp only [listNatSum, UninitSegments] at h1; simp only [BitVec.add_assoc] at h1
  rw [show (0x20 : Nat) = 8 + (1 + (7 + (8 + (8 + 0)))) from rfl, h1, show (8#64 : BitVec 64) + 1#64 = 9#64 from rfl, show (8#64 : BitVec 64) + (1#64 + 7#64) = 0x10#64 from rfl, show (8#64 : BitVec 64) + (1#64 + (7#64 + 8#64)) = 0x18#64 from rfl]; sep_perm
private theorem sret_split_8_8_16 (p : BitVec 64) : ptsToUninit p 0x20 ⊢ ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 0x10#64) 16 := by
  have h1 := ptsToUninit_eq_segments [8, 8, 16] p (by decide); dsimp only [listNatSum, UninitSegments] at h1; simp only [BitVec.add_assoc] at h1
  rw [show (0x20 : Nat) = 8 + (8 + (16 + 0)) from rfl, h1, show (8#64 : BitVec 64) + 8#64 = 0x10#64 from rfl]; sep_perm
private theorem leBytes64_or_shl32 (lo hi : BitVec 32) :
    leBytes64 (BitVec.zeroExtend 64 lo ||| BitVec.zeroExtend 64 hi <<< 32) = leBytes32 lo ++ leBytes32 hi := by
  have hlo (k : Nat) (hk : k + 8 ≤ 32) : BitVec.extractLsb' k 8 (BitVec.zeroExtend 64 lo ||| BitVec.zeroExtend 64 hi <<< 32) = BitVec.extractLsb' k 8 lo := by
    ext i hi'; simp [show k + i < 32 by omega, show k + i < 64 by omega]
  have hhi (k : Nat) (hk : k + 8 ≤ 32) : BitVec.extractLsb' (k + 32) 8 (BitVec.zeroExtend 64 lo ||| BitVec.zeroExtend 64 hi <<< 32) = BitVec.extractLsb' k 8 hi := by
    ext i hi'; simp [show ¬ (k + 32 + i < 32) by omega, show 32 ≤ k + 32 + i by omega, show k + 32 + i - 32 = k + i by omega, show k + i < 32 by omega, show k + 32 + i < 64 by omega]
  simp only [leBytes64, leBytes32, List.cons_append, List.nil_append, List.cons.injEq, and_true]
  exact ⟨hlo 0 (by omega), hlo 8 (by omega), hlo 16 (by omega), hlo 24 (by omega),
    hhi 0 (by omega), hhi 8 (by omega), hhi 16 (by omega), hhi 24 (by omega)⟩

private theorem leBytes128_pair32_eq {bs : List (BitVec 8)} (h : bs.length = 32) :
    leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16) = bs := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
    List.drop_zero, show (bs.drop 16).take 16 = bs.drop 16 from List.take_of_length_le (by rw [List.length_drop]; omega),
    List.take_append_drop]

private theorem list_swap36_take_eq (self : KeyHistory) (i : Nat) (params : ChainParamsPB) (hlt : i + 36 < self.data.length) :
    let newEnd := self.data.length - 36
    let upd := self.data.take i ++ self.data.drop newEnd ++ self.data.drop (i + 36)
    upd.length = self.data.length ∧ upd.take newEnd = (self.remove i params).data := by
  intro newEnd upd
  have hlen : upd.length = self.data.length := by dsimp only [upd, newEnd]; simp; omega
  refine ⟨hlen, ?_⟩
  unfold KeyHistory.remove KeyHistory.KEY_SIZE
  simp only [show i + (4 + 32) < self.data.length from hlt, show (4 : Nat) + 32 = 36 from rfl, ↓reduceIte]
  dsimp only [upd, newEnd]
  have hti : (self.data.take i).length = i := List.length_take_of_le (by omega)
  simp only [List.take_append, List.length_append, hti, List.length_drop,
    show self.data.length - (self.data.length - 36) = 36 by omega, List.drop_take, List.take_take, Nat.min_self]

private theorem ptsTo_rejoin_write36 (p : BitVec 64) (bs : List (BitVec 8)) (i : Nat) (w32 w4 : List (BitVec 8))
    (hi : i + 36 ≤ bs.length) (hw32 : w32.length = 32) (hw4 : w4.length = 4) (hbnd : bs.length < 2 ^ 63) :
    (ptsTo p .full (bs.take i) ∗ ptsTo (p + BitVec.ofNat 64 i) .full w32 ∗
      ptsTo (p + BitVec.ofNat 64 i + 32#64) .full w4 ∗
      ptsTo (p + BitVec.ofNat 64 i + 32#64 + 4#64) .full (((bs.drop i).drop 32).drop 4)) ⊢
      ptsTo p .full (bs.take i ++ (w32 ++ w4) ++ bs.drop (i + 36)) := by
  have h1 := ptsTo_join_at (p + BitVec.ofNat 64 i) w32 w4 32 hw32 (by omega)
  have h2 := ptsTo_join_at (p + BitVec.ofNat 64 i) (w32 ++ w4) (((bs.drop i).drop 32).drop 4) 36
    (by simp [hw32, hw4]) (by simp [hw32, hw4]; omega)
  have h3 := ptsTo_join_at p (bs.take i) ((w32 ++ w4) ++ (((bs.drop i).drop 32).drop 4)) i
    (by simp; omega) (by simp [hw32, hw4]; omega)
  rw [show p + BitVec.ofNat 64 i + 36#64 = p + BitVec.ofNat 64 i + 32#64 + 4#64 by rw [addr_add_nat_add, addr_add_nat_add, addr_add_nat_add]] at h2
  rw [List.drop_drop, List.drop_drop, show i + (32 + 4) = i + 36 by omega, ← List.append_assoc] at h3
  rw [show (((bs.drop i).drop 32).drop 4) = bs.drop (i + 36) by rw [List.drop_drop, List.drop_drop]] at h2 ⊢
  refine Entails.trans ?_ h3
  refine Entails.trans ?_ (AtomSep.sepConj_mono Entails.rfl h2)
  refine Entails.trans ?_ (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono h1 Entails.rfl)); sep_perm

private theorem remove_len_le (self : KeyHistory) (i : Nat) (params : ChainParamsPB) :
    (self.remove i params).data.length ≤ self.data.length := by
  unfold KeyHistory.remove; split <;> simp [KeyHistory.KEY_SIZE]

private theorem remove_len_sub36 (self : KeyHistory) (i : Nat) (params : ChainParamsPB) (hi : i + 36 < self.data.length) :
    (self.remove i params).data.length = self.data.length - 36 := by
  unfold KeyHistory.remove; simp only [KeyHistory.KEY_SIZE, hi, ↓reduceIte, List.length_take, List.length_append, List.length_drop]; omega

private theorem gcLoop_len_le {self prevGc : KeyHistory} {h : List (BitVec 8)} {params : ChainParamsPB} {i : Nat}
    (hgc : self.gcLoop h params i = .ok prevGc) : prevGc.data.length ≤ self.data.length := by
  induction hk : self.data.length - i using Nat.strong_induction_on generalizing i self with
  | ind d ihd =>
    unfold KeyHistory.gcLoop at hgc; split at hgc
    · split at hgc; · cases hgc
      · dsimp only at hgc; split at hgc
        · have hlt := KeyHistory.remove_length_lt self i params (by omega)
          exact Nat.le_trans (ihd ((self.remove i params).data.length - i) (by omega) (i := i) (self := self.remove i params) hgc rfl) (remove_len_le self i params)
        · exact ihd (self.data.length - (i + KeyHistory.KEY_SIZE)) (by dsimp only [KeyHistory.KEY_SIZE]; omega) (i := i + KeyHistory.KEY_SIZE) (self := self) hgc rfl
    · cases hgc; exact Nat.le_refl _

private theorem getLoop_len_le {self self' : KeyHistory} {idx : BitVec 32} {w key : List (BitVec 8)} {params : ChainParamsPB} {i : Nat}
    (hgl : self.getLoop idx w params i = .ok (self', key)) : self'.data.length ≤ self.data.length := by
  induction hk : self.data.length - i using Nat.strong_induction_on generalizing i with
  | ind d ihd =>
    unfold KeyHistory.getLoop at hgl; split at hgl
    · dsimp only at hgl; split at hgl
      · cases hgl; exact remove_len_le self i params
      · exact ihd (self.data.length - (i + KeyHistory.KEY_SIZE)) (by dsimp only [KeyHistory.KEY_SIZE]; omega) (i := i + KeyHistory.KEY_SIZE) hgl rfl
    · cases hgl

private theorem vdec_ord_cmp_eq (idx ctr : BitVec 32) :
    ((if ConditionHolds CondCode.CS (AtomSep.subPState idx ctr) then
        if ConditionHolds CondCode.LS (AtomSep.subPState idx ctr) then 0#32 else 0#32 + 1#32 else ~~~0#32) &&& 0xff#32) =
      if ctr = idx then 0#32 else if ctr < idx then 1#32 else 0xff#32 := by
  rw [AtomSep.conditionHolds_CS_subPState, AtomSep.conditionHolds_LS_subPState]
  by_cases he : ctr = idx
  · subst he; simp
  · by_cases hlt : ctr < idx
    · simp [he, hlt, show ctr ≤ idx by bv_omega, show ¬ idx ≤ ctr by bv_omega]
    · simp [he, hlt, show ¬ ctr ≤ idx by bv_omega]
private theorem vdec_csel_maxJump_eq (params : ChainParamsPB) :
    (if ConditionHolds CondCode.EQ (AtomSep.subPState params.maxJump 0#32) then 0x61a8#32 else params.maxJump) = params.maxJumpOrDefault := by
  rw [AtomSep.conditionHolds_EQ_subPState]; exact csel_maxJump_eq params
private theorem vdec_csel_maxOoo_eq (params : ChainParamsPB) :
    (if ConditionHolds CondCode.EQ (AtomSep.subPState params.maxOooKeys 0#32) then 0x7d0#32 else params.maxOooKeys) = params.maxOooKeysOrDefault := by
  rw [AtomSep.conditionHolds_EQ_subPState]; exact csel_maxOoo_eq params
private theorem vdec_div36_eq {n : Nat} (hn : n < 2 ^ 63) :
    let magic : BitVec 64 := ((((((0x000000000000e38f#64 &&& 0xffffffff0000ffff#64) ||| 0x000000008e380000#64) &&&
      0xffff0000ffffffff#64) ||| 0x000038e300000000#64) &&& 0x0000ffffffffffff#64) ||| 0xe38e000000000000#64)
    let r : BitVec 64 := ((((BitVec.ofNat 64 n).zeroExtend 128 * magic.zeroExtend 128) >>> 64).truncate 64) >>> 5
    (r + (r <<< 3)) <<< 2 = BitVec.ofNat 64 (n / 36 * 36) := by
  intro magic r; have hm : magic.zeroExtend 128 = 0xe38e38e38e38e38f#128 := by decide
  dsimp only [r]; rw [hm]; exact bv_umulh_div36_mul36_eq hn
private theorem vdec_trimSize_eq (params : ChainParamsPB) :
    let prod : BitVec 64 := 0#64 + params.maxOooKeysOrDefault.zeroExtend 64 * (11#32 : BitVec 32).zeroExtend 64
    let magic : BitVec 64 := 0x9999999999999999#64 ^^^ 0x8000000000000003#64
    36#64 + (((prod.zeroExtend 128 * magic.zeroExtend 128) >>> 64).truncate 64) * (36#32 : BitVec 32).zeroExtend 64 =
      BitVec.ofNat 64 (params.trimSize * 36) := by
  intro prod magic; rw [bv64_umulh_eq prod magic, show prod = params.maxOooKeysOrDefault.zeroExtend 64 * 11#64 by dsimp only [prod]; rw [BitVec.zero_add]; rfl,
    show ((36#32 : BitVec 32).zeroExtend 64) = 36#64 from rfl]
  exact bv_trimSize_mul36_eq params

private theorem pack_next_vec (block : BitVec 64 → Nat → SepProp) (linkPtr nextPtr : BitVec 64) (capN : Nat) (next' : List (BitVec 8))
    (hhdr : (linkPtr + 0x38#64).toNat + 24 ≤ 2 ^ 64) (hlen : next'.length = 32) (hle : 32 ≤ capN)
    (hc : capN < 2 ^ 63) (hne : nextPtr ≠ 0#64) (hbnd : nextPtr.toNat + capN ≤ 2 ^ 64) :
    (ptsToU64 (linkPtr + 0x38#64) .full (BitVec.ofNat 64 capN) ∗ ptsTo (linkPtr + 0x40#64) .full (leBytes64 nextPtr ++ leBytes64 32#64) ∗
      ptsTo nextPtr .full next' ∗ ptsToUninit (nextPtr + 32#64) (capN - 32) ∗ block nextPtr capN) ⊢
      SpqrByteVecOwn block (linkPtr + 0x38#64) .full next' := by
  unfold SpqrByteVecOwn; refine Entails.trans ?_ (sepExists_intro _ capN); refine Entails.trans ?_ (sepExists_intro _ nextPtr)
  refine Entails.trans ?_ (pure_sepConj_intro_left ⟨hhdr, by omega, hc, hne, hbnd⟩ Entails.rfl)
  rw [ptsTo_append (by simp), show (leBytes64 nextPtr).length = 8 by simp,
    show linkPtr + 0x38#64 + 8#64 = linkPtr + 0x40#64 from addr_add_nat_add linkPtr 0x38 8,
    show linkPtr + 0x38#64 + 16#64 = linkPtr + 0x40#64 + 8#64 by rw [addr_add_nat_add, addr_add_nat_add], hlen]
  simp only [show capN ≠ 0 by omega, ↓reduceIte]; sep_perm

private theorem vdec_tail_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {cs hs as_ rs fs : Nat}
    (F : ShaState → List (BitVec 8) → ShaState) (m : MallocngIface onExit pl) (hro_cst16 : ctx ⊢ RODataAtomLoaded cst16Off100Atom pl)
    (ab : VDec.IR.AllocaId → BitVec 64) (post tailPost : List Val → SepProp) (sretPtr linkPtr : BitVec 64)
    (self1 : ChainEpochDirection) (paRem saRem : Nat) (Frame : SepProp)
    (hab_bnd : (ab 0).toNat + 40 ≤ 2 ^ 64) (hlink_bnd : linkPtr.toNat + 0x70 ≤ 2 ^ 64) (hsret_bnd : sretPtr.toNat + 0x20 ≤ 2 ^ 64)
    (hnext_len : self1.next.length = 32) (hctr_ne : self1.ctr ≠ 0xffffffff#32)
    (hpa : mallocPhysCost 35 + mallocPhysCost 32 ≤ paRem) (hsa : mallocSlotsCost 35 + mallocSlotsCost 32 ≤ saRem)
    (hpost : ∀ next' outKey ctr',
      ChainEpochDirection.nextKeyInternal (spqrHkdfWith F) self1.next self1.ctr = .ok (next', ctr', (ctr', outKey)) →
      (SpqrByteVecOwn m.Block (linkPtr + 0x38#64) .full next' ∗ ptsToU32 (linkPtr + 0x68#64) .full ctr' ∗
        ByteVecResultOwn m.Block sretPtr .full (.ok outKey) ∗
        m.Heap (paRem - (mallocPhysCost 35 + mallocPhysCost 32)) (saRem - (mallocSlotsCost 35 + mallocSlotsCost 32)) ∗
        ptsToUninit (ab 0) 40 ∗ Frame) ⊢ post []) :
    IRReaches spqrChainRecvKeyIR (recvKeyCallees F m cs hs as_ rs fs) ab post 34 [.i64 linkPtr, .i64 (linkPtr + 0x68#64), .i64 sretPtr]
      (ctx ∗ SpqrByteVecOwn m.Block (linkPtr + 0x38#64) .full self1.next ∗ ptsToU32 (linkPtr + 0x68#64) .full self1.ctr ∗
        ptsToUninit (ab 0) 40 ∗ ptsToUninit sretPtr 0x20 ∗ m.Heap paRem saRem ∗ Frame) tailPost := by
  conv => arg 7; dsimp only [SpqrByteVecOwn]
  ir_exists capN; ir_exists nextPtr; ir_pure_left ⟨hnext_hdr_bnd, hnext_len_le, hcapN_lt63, hnext_ne, hnext_bnd⟩
  have hcapN_ne0 : capN ≠ 0 := by omega
  ir_enter
  rw [show linkPtr + 0x38#64 + 8#64 = linkPtr + 0x40#64 from addr_add_nat_add linkPtr 0x38 8,
    show linkPtr + 0x38#64 + 16#64 = linkPtr + 0x48#64 from addr_add_nat_add linkPtr 0x38 16, hnext_len,
    show linkPtr + 0x48#64 = linkPtr + 0x40#64 + 8#64 from (addr_add_nat_add linkPtr 0x40 8).symm]
  ir_sep_rw [ptsToU64_pair_join (linkPtr + 0x40#64) nextPtr 32#64,
    uninit_split2 (ab 0) 36 4 (by omega),
    show (if capN = 0 then emp else ptsTo nextPtr .full self1.next ∗ if Dfrac.full = Dfrac.full then ptsToUninit (nextPtr + 32#64) (capN - 32) ∗ m.Block nextPtr capN else emp) =
      (ptsTo nextPtr .full self1.next ∗ ptsToUninit (nextPtr + 32#64) (capN - 32) ∗ m.Block nextPtr capN) by simp [hcapN_ne0]]
  ir_steps
  apply VDec.IR.wpOps_call0 (spec := abiCallSpec 4 0 (nextKeyInternalSpec F m.Heap (ab 0) nextPtr (linkPtr + 0x68#64) self1.next self1.ctr paRem saRem cs hs fs))
  · exact ⟨ab 0, nextPtr, linkPtr + 0x68#64, self1.next, self1.ctr, paRem, saRem, rfl⟩
  · ir_abi_simp; dsimp only [nextKeyInternalSpec]
    exact Entails.trans (by sep_perm) (AtomSep.sepConj_mono (pure_sepConj_intro_left ⟨rfl, word64_pair_fst _ _, word64_pair_snd _ _, rfl, hnext_len, hctr_ne, by omega, by omega,
      add_ofNat_bound (n1 := 0x68) (n2 := 4) (by omega), by omega, by omega⟩ Entails.rfl) Entails.rfl)
  ir_abi_simp; dsimp only [VDec.Lift.abiCallPost, nextKeyInternalSpec]; ir_pure_left ⟨hnki_ok, hnext'_len, houtKey_len⟩
  generalize (spqrHkdfWith F (List.replicate 32 0#8) self1.next (toBEBytes 4 (self1.ctr + 1#32) ++ CryptoVerification.LibsignalSpqrV1.chainNextInfo) 64) = genr8r at hnki_ok hnext'_len houtKey_len ⊢
  let ctr' := self1.ctr + 1#32; let next' := genr8r.take 32; let outKey := (genr8r.drop 32).take 32
  change next'.length = 32 at hnext'_len; change outKey.length = 32 at houtKey_len
  ir_steps
  apply VDec.IR.wpOps_call0 (spec := abiCallSpec 0 0 rustNoAllocShimSpec)
  · rfl
  · dsimp only [abiCallSpec, VDec.Lift.abiCallPre, rustNoAllocShimSpec]; exact Entails.of_eq (AtomSep.emp_sepConj _).symm
  dsimp only [abiCallSpec, VDec.Lift.abiCallPost, rustNoAllocShimSpec]; simp only []; rw [AtomSep.emp_sepConj]; ir_steps
  apply VDec.IR.wpOps_call1 (spec := abiCallSpec 2 1 (rdlAllocSpec m.Heap m.Block (paRem - mallocPhysCost 35) (saRem - mallocSlotsCost 35) as_))
  · exact ⟨paRem - mallocPhysCost 35, saRem - mallocSlotsCost 35, rfl⟩
  · ir_abi_simp; dsimp only [rdlAllocSpec]
    exact Entails.trans (by sep_perm) (AtomSep.sepConj_mono (pure_sepConj_intro_left
      ⟨by decide, by decide, by decide, by decide, by change mallocPhysCost 32 ≤ _; omega, by change mallocSlotsCost 32 ≤ _; omega⟩ Entails.rfl) Entails.rfl)
  intro outBufPtr; ir_abi_simp; dsimp only [VDec.Lift.abiCallPost, rdlAllocSpec]
  rw [AtomSep.sepConj_assoc]; ir_pure_left ⟨hout_ne, _, _, hout_bnd⟩
  rw [show (BitVec.zeroExtend 64 (32#32 : BitVec 32)).toNat = 32 from rfl] at hout_bnd ⊢
  ir_steps
  ir_branch hnull
  · exfalso; exact hout_ne (beq_iff_eq.mp hnull)
  · ir_enter
    ir_sep_rw [ptsTo_split_at (ab 0 + 4#64) outKey 16 (by omega) (by omega),
      show ptsTo (ab 0 + 4#64 + 16#64) .full (outKey.drop 16) = ptsTo (ab 0 + 20#64) .full (outKey.drop 16) by rw [addr_add_nat_add],
      uninit_split2 outBufPtr 16 16 (by omega), uninit_split2 sretPtr 16 16 (by omega)]
    have hro_ext : ctx ⊢ ctx ∗ ptsTo (pl.atomAddr cst16Off100Atom.id) .discarded (leBytes128 0x0000000000000020_0000000000000000#128) := by
      refine Entails.trans (by sep_cancel : ctx ⊢ ctx ∗ ctx) (AtomSep.sepConj_mono Entails.rfl
        (Entails.trans hro_cst16 (Entails.trans (roDataAtomLoaded_ptsTo_bounds (atom := cst16Off100Atom)) ?_)))
      rw [cst16Off100Atom_bytes128]; apply AtomSep.pure_sepConj_elim_left; intro _; exact Entails.rfl
    ir_sep_rw [hro_ext]; ir_steps
    rw [show (recvKeyCallees F m cs hs as_ rs fs).symAddr 4 = pl.atomAddr cst16Off100Atom.id by
      simp [recvKeyCallees, calleeEnvOfList, VDec.Lift.symAddrOfSigs, spqrChainRecvKeyMachCFG, cst16Off100Atom]; rfl]
    ir_steps
    rw [leBytes128_take16 houtKey_len, leBytes128_drop16 houtKey_len,
      AtomSep.Pure.leBytes128_word128OfBytesLE (by decide), List.drop_zero, List.take_of_length_le (by decide),
      show leBytes128 0x0000000000000020_0000000000000000#128 = leBytes64 0#64 ++ leBytes64 32#64 by decide,
      show BitVec.zeroExtend 64 (32#32 : BitVec 32) = 32#64 from rfl]
    ir_sep_rw [ptsTo_join_at outBufPtr (outKey.take 16) (outKey.drop 16) 16 (by simp [houtKey_len]) (by simp [houtKey_len]),
      ptsToU64_pair_split sretPtr 0#64 32#64, ptsToU64_pair_join (sretPtr + 0x10#64) outBufPtr 32#64,
      show ptsTo (ab 0 + 20#64) .full (outKey.drop 16) = ptsTo (ab 0 + 4#64 + 16#64) .full (outKey.drop 16) by rw [addr_add_nat_add]]
    rw [List.take_append_drop]
    ir_sep_rw [pack_recvKey_ok_32 m.Block sretPtr outBufPtr outKey hsret_bnd houtKey_len hout_ne hout_bnd,
      ptsTo_join_at (ab 0 + 4#64) (outKey.take 16) (outKey.drop 16) 16 (by rw [List.length_take_of_le (by omega)]) (by simp [houtKey_len])]
    rw [List.take_append_drop]
    ir_sep_rw [ptsTo_join_at (ab 0) (leBytes32 ctr') outKey 4 rfl (by simp [houtKey_len])]
    ir_sep_apply (uninit_of_ptsTo (p := ab 0) (bs := leBytes32 ctr' ++ outKey) (n := 36) (by simp [houtKey_len]))
    ir_sep_rw [uninit_join2 (ab 0) 36 4 (by omega),
      pack_next_vec m.Block linkPtr nextPtr capN next' hnext_hdr_bnd hnext'_len (by omega) hcapN_lt63 hnext_ne hnext_bnd]
    ir_enter
    refine Entails.trans ?_ (hpost next' outKey ctr' hnki_ok)
    rw [Nat.sub_sub]; sep_cancel

private theorem vdec_gc_loop_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {cs hs as_ rs fs : Nat}
    (F : ShaState → List (BitVec 8) → ShaState) (m : MallocngIface onExit pl)
    (ab : VDec.IR.AllocaId → BitVec 64) (post tailPost : List Val → SepProp) (sretPtr linkPtr prevPtr : BitVec 64)
    (capP : Nat) (params : ChainParamsPB) (horizon : BitVec 32) (prevGc : KeyHistory) (Frame : SepProp)
    (hab_bnd : (ab 0).toNat + 40 ≤ 2 ^ 64) (hcapP_lt63 : capP < 2 ^ 63) (hprev_bnd : prevPtr.toNat + capP ≤ 2 ^ 64)
    (hcont : IRReaches spqrChainRecvKeyIR (recvKeyCallees F m cs hs as_ rs fs) ab post 34 [.i64 linkPtr, .i64 (linkPtr + 0x68#64), .i64 sretPtr]
      (ptsToU64 (linkPtr + 0x60#64) .full (BitVec.ofNat 64 prevGc.data.length) ∗ PrevBufOwn m.Block capP prevPtr prevGc.data ∗ ptsToUninit (ab 0) 40 ∗ Frame) tailPost) :
    ∀ (k i : Nat) (self : KeyHistory),
      i + k = self.data.length → i < self.data.length → self.data.length ≤ capP →
      self.gcLoop (toBEBytes 4 horizon) params i = .ok prevGc →
      IRReaches spqrChainRecvKeyIR (recvKeyCallees F m cs hs as_ rs fs) ab post 53
        [.i64 (BitVec.ofNat 64 i), .i64 (BitVec.ofNat 64 self.data.length), .i64 prevPtr, .i64 linkPtr, .i64 (linkPtr + 0x68#64), .i64 sretPtr]
        (ptsToU64 (linkPtr + 0x60#64) .full (BitVec.ofNat 64 self.data.length) ∗ PrevBufOwn m.Block capP prevPtr self.data ∗
          ptsToU32 (ab 0) .full (rev32U32 horizon) ∗ ptsToUninit (ab 0 + 4#64) 36 ∗ Frame) tailPost := by
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro i self hk hilt hlen_le hgc
    have hcapP_ne0 : capP ≠ 0 := by omega
    have hi4_le : i + 4 ≤ self.data.length := by
      by_contra h; rw [gcLoop_step hilt] at hgc; simp [show self.data.length < i + 4 by omega] at hgc
    ir_enter
    ir_branch hhi53
    · exfalso; have hlt := sub_hi_true hhi53
      rw [BitVec.lt_def, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), show (4#64 : BitVec 64).toNat = 4 from rfl,
        Nat.mod_eq_of_lt (by omega)] at hlt; omega
    · ir_enter
      ir_sep_rw [show PrevBufOwn m.Block capP prevPtr self.data =
          (ptsTo prevPtr .full self.data ∗ ptsToUninit (prevPtr + BitVec.ofNat 64 self.data.length) (capP - self.data.length) ∗ m.Block prevPtr capP) by
        dsimp only [PrevBufOwn]; simp [hcapP_ne0],
        ptsTo_split_at prevPtr self.data i (by omega) (by omega),
        ptsTo_split_at (prevPtr + BitVec.ofNat 64 i) (self.data.drop i) 4 (by simp; omega) (by simp; omega)]
      ir_steps
      have hw_eq : word32OfBytesLE ((self.data.drop i).take 4) 0 = word32OfBytesLE self.data i := by
        simpa [AtomSep.Pure.readSlice] using word32OfBytesLE_readSlice_drop (bs := self.data) (k := i) (m := 0) (by omega)
      have hblt := rev32_lt_iff_bytesLt_be (bs := self.data) (i := i) horizon (by omega)
      ir_branch hls54
      · ir_sep_rw [ptsTo_join_at (prevPtr + BitVec.ofNat 64 i) ((self.data.drop i).take 4) ((self.data.drop i).drop 4) 4 (by simp; omega) (by simp; omega)]
        rw [List.take_append_drop]
        ir_sep_rw [ptsTo_join_at prevPtr (self.data.take i) (self.data.drop i) i (by simp; omega) (by simp; omega)]
        rw [List.take_append_drop]
        have hle := sub_ls_true hls54; change rev32U32 (rev32U32 horizon) ≤ rev32U32 _ at hle; rw [rev32U32_involutive, hw_eq] at hle
        have hblt_f : CryptoVerification.LibsignalSpqrV1.bytesLt ((self.data.drop i).take 4) (toBEBytes 4 horizon) = false := by
          rw [← hblt, decide_eq_false_iff_not]; bv_omega
        rw [gcLoop_step (by omega), hblt_f] at hgc; simp only [show ¬ (self.data.length < i + 4) by omega, Bool.false_eq_true, ↓reduceIte] at hgc
        ir_enter; ir_enter
        ir_branch hcs52
        · have hge := sub_c_true hcs52
          rw [BitVec.le_def, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), show (36#64 : BitVec 64).toNat = 36 from rfl,
            Nat.mod_eq_of_lt (by omega)] at hge
          rw [gcLoop_done (by omega)] at hgc; cases hgc
          ir_sep_apply (uninit_of_ptsTo (p := ab 0) (bs := leBytes32 (rev32U32 horizon)) (n := 4) rfl)
          ir_sep_rw [uninit_join2 (ab 0) 4 36 (by omega)]
          exact IRReaches.conseq (by dsimp only [PrevBufOwn]; simp [hcapP_ne0]; sep_perm) hcont
        · have hlt := sub_c_false hcs52
          rw [show (36#64 : BitVec 64) = BitVec.ofNat 64 36 from rfl, ofNat64_add_eq (by omega), ofNat64_lt_iff (by omega) (by omega)] at hlt
          rw [show BitVec.ofNat 64 i + 36#64 = BitVec.ofNat 64 (i + 36) from ofNat64_add_eq (by omega)]
          exact IRReaches.conseq (by dsimp only [PrevBufOwn]; simp [hcapP_ne0]; sep_perm)
            (ih (k - 36) (by omega) (i + 36) self (by omega) (by omega) hlen_le hgc)
      · ir_sep_rw [ptsTo_join_at (prevPtr + BitVec.ofNat 64 i) ((self.data.drop i).take 4) ((self.data.drop i).drop 4) 4 (by simp; omega) (by simp; omega)]
        rw [List.take_append_drop]
        ir_sep_rw [ptsTo_join_at prevPtr (self.data.take i) (self.data.drop i) i (by simp; omega) (by simp; omega)]
        rw [List.take_append_drop]
        have hlt := sub_ls_false hls54; change rev32U32 _ < rev32U32 (rev32U32 horizon) at hlt; rw [rev32U32_involutive, hw_eq] at hlt
        have hblt_t : CryptoVerification.LibsignalSpqrV1.bytesLt ((self.data.drop i).take 4) (toBEBytes 4 horizon) = true := by
          rw [← hblt, decide_eq_true_iff]; exact hlt
        rw [gcLoop_step (by omega), hblt_t] at hgc; simp only [show ¬ (self.data.length < i + 4) by omega, ↓reduceIte] at hgc
        let newEnd := self.data.length - 36
        ir_enter
        ir_branch hcs55
        · have hge := sub_c_true hcs55
          rw [BitVec.le_def, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), show (36#64 : BitVec 64).toNat = 36 from rfl,
            Nat.mod_eq_of_lt (by omega)] at hge
          have hrem_d : (self.remove i params).data = self.data.take i := by
            unfold KeyHistory.remove; simp [KeyHistory.KEY_SIZE, show ¬ i + 36 < self.data.length by omega]
          ir_enter
          ir_branch hhi57
          · exfalso; have h := sub_hi_true hhi57; rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega
          · ir_enter; ir_steps
            ir_branch hcc58
            · exfalso; exact BitVec.lt_irrefl _ (sub_not_c_true hcc58)
            · ir_enter
              rw [gcLoop_done (by rw [hrem_d, List.length_take_of_le (by omega)]; omega)] at hgc; cases hgc
              ir_sep_rw [ptsTo_split_at prevPtr self.data i (by omega) (by omega)]
              ir_sep_apply (uninit_of_ptsTo (p := prevPtr + BitVec.ofNat 64 i) (bs := self.data.drop i) (n := self.data.length - i) (by rw [List.length_drop]))
              ir_sep_apply (uninit_of_ptsTo (p := ab 0) (bs := leBytes32 (rev32U32 horizon)) (n := 4) rfl)
              ir_sep_rw [show ptsToUninit (prevPtr + BitVec.ofNat 64 self.data.length) (capP - self.data.length) =
                  ptsToUninit (prevPtr + BitVec.ofNat 64 i + BitVec.ofNat 64 (self.data.length - i)) (capP - self.data.length) by
                rw [addr_add_nat_add, show i + (self.data.length - i) = self.data.length by omega],
                uninit_join2 (prevPtr + BitVec.ofNat 64 i) (self.data.length - i) (capP - self.data.length)
                  (add_ofNat_bound (n1 := i) (n2 := (self.data.length - i) + (capP - self.data.length)) (by omega)),
                uninit_join2 (ab 0) 4 36 (by omega)]
              exact IRReaches.conseq (by
                dsimp only [PrevBufOwn]; simp only [hcapP_ne0, ↓reduceIte]
                rw [hrem_d, List.length_take_of_le (by omega), show (self.data.length - i) + (capP - self.data.length) = capP - i by omega]; sep_perm) hcont
        · have hlt55 := sub_c_false hcs55
          rw [show (36#64 : BitVec 64) = BitVec.ofNat 64 36 from rfl, ofNat64_add_eq (by omega), ofNat64_lt_iff (by omega) (by omega)] at hlt55
          have hnewEnd_bv : BitVec.ofNat 64 self.data.length - 36#64 = BitVec.ofNat 64 newEnd := ChainRecvKeyReserve.ofNat64_sub (by omega) (by omega)
          ir_sep_rw [ptsTo_split_at prevPtr self.data newEnd (by omega) (by omega),
            ptsTo_split_at (prevPtr + BitVec.ofNat 64 newEnd) (self.data.drop newEnd) 32 (by simp; omega) (by simp; omega)]
          ir_enter; rw [hnewEnd_bv]; ir_steps
          ir_sep_rw [ptsTo_join_at (prevPtr + BitVec.ofNat 64 newEnd) ((self.data.drop newEnd).take 32) ((self.data.drop newEnd).drop 32) 32 (by simp; omega) (by simp; omega)]
          rw [List.take_append_drop]
          ir_sep_rw [ptsTo_join_at prevPtr (self.data.take newEnd) (self.data.drop newEnd) newEnd (by simp; omega) (by simp; omega)]
          rw [List.take_append_drop]
          ir_sep_rw [ptsTo_split_at prevPtr self.data i (by omega) (by omega),
            ptsTo_split_at (prevPtr + BitVec.ofNat 64 i) (self.data.drop i) 32 (by simp; omega) (by simp; omega),
            ptsTo_split_at (prevPtr + BitVec.ofNat 64 i + 32#64) ((self.data.drop i).drop 32) 4 (by simp; omega) (by simp; omega)]
          ir_steps
          rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by rw [List.length_drop, List.length_drop]; omega), List.drop_zero,
            List.take_of_length_le (i := 4) (by rw [List.length_drop, List.length_drop]; omega)]
          ir_sep_rw [ptsTo_rejoin_write36 prevPtr self.data i ((self.data.drop newEnd).take 32) ((self.data.drop newEnd).drop 32) (by omega) (by simp; omega) (by simp; omega) (by omega)]
          rw [List.take_append_drop]
          obtain ⟨hupd_len, hupd_take⟩ := list_swap36_take_eq self i params (by omega)
          let upd := self.data.take i ++ self.data.drop newEnd ++ self.data.drop (i + 36)
          ir_sep_rw [ptsTo_split_at prevPtr upd newEnd (by rw [hupd_len]; omega) (by rw [hupd_len]; omega)]
          rw [hupd_take]
          have hrem_len : (self.remove i params).data.length = newEnd := remove_len_sub36 self i params (by omega)
          ir_enter
          ir_branch hhi57
          · exfalso; have h := sub_hi_true hhi57; rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega
          · ir_enter; ir_steps
            ir_branch hcc58
            · ir_sep_apply (uninit_of_ptsTo (p := prevPtr + BitVec.ofNat 64 newEnd) (bs := upd.drop newEnd) (n := 36) (by rw [List.length_drop, hupd_len]; omega))
              ir_sep_rw [show ptsToUninit (prevPtr + BitVec.ofNat 64 self.data.length) (capP - self.data.length) =
                  ptsToUninit (prevPtr + BitVec.ofNat 64 newEnd + 36#64) (capP - self.data.length) by
                rw [show self.data.length = newEnd + 36 by omega, ← addr_add_nat_add, show BitVec.ofNat 64 36 = 36#64 from rfl],
                uninit_join2 (prevPtr + BitVec.ofNat 64 newEnd) 36 (capP - self.data.length)
                  (add_ofNat_bound (n1 := newEnd) (n2 := 36 + (capP - self.data.length)) (by omega))]
              have hrec := ih (k - 36) (by omega) i (self.remove i params) (by omega) (by omega) (by omega) hgc
              rw [hrem_len] at hrec
              exact IRReaches.conseq (by dsimp only [PrevBufOwn]; simp only [hcapP_ne0, ↓reduceIte]; rw [hrem_len, show 36 + (capP - self.data.length) = capP - newEnd by omega]; sep_perm) hrec
            · exfalso; have h := sub_not_c_false hcc58; rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega

set_option maxHeartbeats 800000 in
private theorem vdec_advance_loop_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {cs hs as_ rs fs : Nat}
    (F : ShaState → List (BitVec 8) → ShaState) (m : MallocngIface onExit pl)
    (ab : VDec.IR.AllocaId → BitVec 64) (post tailPost : List Val → SepProp) (sretPtr linkPtr : BitVec 64)
    (idx : BitVec 32) (params : ChainParamsPB) (maxBase maxCap paMin saMin : Nat) (self1 : ChainEpochDirection) (Frame : SepProp)
    (hab_bnd : (ab 0).toNat + 40 ≤ 2 ^ 64) (hlink_bnd : linkPtr.toNat + 0x70 ≤ 2 ^ 64)
    (hmaxCap_eq : Nat.max (2 * maxBase) 8 = maxCap) (hmaxCap_le : maxCap ≤ MAX_MALLOC_REQ)
    (hcont : ∀ capP' prevPtr' paEnd saEnd,
      self1.next.length = 32 → self1.ctr.toNat + 1 = idx.toNat → self1.prev.data.length ≤ capP' → capP' < 2 ^ 63 →
      prevPtr' ≠ 0#64 → prevPtr'.toNat + capP' ≤ 2 ^ 64 → paMin ≤ paEnd → saMin ≤ saEnd →
      IRReaches spqrChainRecvKeyIR (recvKeyCallees F m cs hs as_ rs fs) ab post 33
        [.i64 (BitVec.zeroExtend 64 params.maxOooKeysOrDefault), .i64 linkPtr, .i64 (BitVec.zeroExtend 64 self1.ctr), .i64 (linkPtr + 0x68#64), .i64 sretPtr]
        (SpqrByteVecOwn m.Block (linkPtr + 0x38#64) .full self1.next ∗ ptsToU64 (linkPtr + 0x50#64) .full (BitVec.ofNat 64 capP') ∗
          ptsToU64 (linkPtr + 0x58#64) .full prevPtr' ∗ ptsToU64 (linkPtr + 0x60#64) .full (BitVec.ofNat 64 self1.prev.data.length) ∗
          ptsToU32 (linkPtr + 0x68#64) .full self1.ctr ∗ PrevBufOwn m.Block capP' prevPtr' self1.prev.data ∗
          ptsToUninit (ab 0) 40 ∗ m.Heap paEnd saEnd ∗ Frame) tailPost) :
    ∀ (steps capP : Nat) (prevPtr : BitVec 64) (self : ChainEpochDirection) (pa sa : Nat),
      self.ctr.toNat + 1 + steps = idx.toNat → self.next.length = 32 → self.prev.data.length + 36 * steps ≤ maxBase →
      self.prev.data.length ≤ capP → capP < 2 ^ 63 → prevPtr ≠ 0#64 → prevPtr.toNat + capP ≤ 2 ^ 64 →
      paMin + steps * recvStepPhys maxCap ≤ pa → saMin + steps * recvStepSlots ≤ sa →
      self.keyAdvanceLoop (spqrHkdfWith F) idx params = .ok self1 →
      IRReaches spqrChainRecvKeyIR (recvKeyCallees F m cs hs as_ rs fs) ab post 26
        [.i64 (BitVec.zeroExtend 64 self.ctr), .i64 (BitVec.zeroExtend 64 idx), .i64 (BitVec.zeroExtend 64 params.maxOooKeysOrDefault),
          .i64 linkPtr, .i64 (linkPtr + 0x68#64), .i64 sretPtr]
        (SpqrByteVecOwn m.Block (linkPtr + 0x38#64) .full self.next ∗ ptsToU64 (linkPtr + 0x50#64) .full (BitVec.ofNat 64 capP) ∗
          ptsToU64 (linkPtr + 0x58#64) .full prevPtr ∗ ptsToU64 (linkPtr + 0x60#64) .full (BitVec.ofNat 64 self.prev.data.length) ∗
          ptsToU32 (linkPtr + 0x68#64) .full self.ctr ∗ PrevBufOwn m.Block capP prevPtr self.prev.data ∗
          ptsToUninit (ab 0) 40 ∗ m.Heap pa sa ∗ Frame) tailPost := by
  intro steps; induction steps with
  | zero =>
    intro capP prevPtr self pa sa hsteps hnext_len _ hprev_le hcapP_lt63 hprev_ne hprev_bnd hpa0 hsa0 hloop
    have hidx_lt := idx.isLt
    have hctr1_eq : self.ctr + 1#32 = idx := by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
    rw [keyAdvanceLoop_done (spqrHkdfWith F) self idx params (by omega) (by omega)] at hloop; cases hloop
    ir_enter
    ir_branch hls26
    · exact hcont capP prevPtr pa sa hnext_len (by omega) hprev_le hcapP_lt63 hprev_ne hprev_bnd (by omega) (by omega)
    · exfalso; have h := sub_ls_false hls26; rw [tr32_ze64, tr32_ze64, hctr1_eq] at h; exact BitVec.lt_irrefl _ h
  | succ steps' ih =>
    intro capP prevPtr self pa sa hsteps hnext_len hbase hprev_le hcapP_lt63 hprev_ne hprev_bnd hpa hsa hloop
    have hidx_lt := idx.isLt; have hmaxReq_lt63 := max_malloc_req_lt_pow63
    have hctr_lt_idx : self.ctr.toNat < idx.toNat := by omega
    have hctr_ne : self.ctr ≠ 0xffffffff#32 := ctr_ne_max_of_lt hctr_lt_idx
    let ctr' := self.ctr + 1#32
    let genr8r := spqrHkdfWith F (List.replicate 32 0#8) self.next (toBEBytes 4 ctr' ++ CryptoVerification.LibsignalSpqrV1.chainNextInfo) 64
    let next' := genr8r.take 32; let outKey := (genr8r.drop 32).take 32
    have hnext'_len : next'.length = 32 := by dsimp only [next', genr8r]; rw [List.length_take, ChainDefs.spqrHkdfWith_length]; omega
    have houtKey_len : outKey.length = 32 := by dsimp only [outKey, genr8r]; rw [List.length_take, List.length_drop, ChainDefs.spqrHkdfWith_length]; omega
    have hnki_ok := LibsignalBinary.Proofs.Spqr.KeyHistory.nextKeyInternal_eq_ok F hnext_len hctr_ne
    have hno_ovf : ctr'.toNat + params.maxOooKeysOrDefault.toNat < 2 ^ 32 := by
      by_contra hge
      have hge' : (self.ctr + 1#32).toNat + params.maxOooKeysOrDefault.toNat ≥ 2 ^ 32 := by dsimp only [ctr'] at hge; omega
      rw [ChainEpochDirection.keyAdvanceLoop, dite_eq_left (by omega)] at hloop
      split at hloop
      · rename_i p hp; rw [hnki_ok] at hp; cases hp
      · rename_i n1 c1 k1 hnk1; rw [hnki_ok] at hnk1; cases hnk1; simp only [hge', ↓reduceIte] at hloop; cases hloop
    rw [keyAdvanceLoop_step (spqrHkdfWith F) self idx params (by omega) hnki_ok hno_ovf] at hloop
    have hpa_step : paMin + recvStepPhys maxCap + steps' * recvStepPhys maxCap ≤ pa := by
      have : (steps' + 1) * recvStepPhys maxCap = recvStepPhys maxCap + steps' * recvStepPhys maxCap := by ring
      omega
    have hsa_step : saMin + recvStepSlots + steps' * recvStepSlots ≤ sa := by
      have : (steps' + 1) * recvStepSlots = recvStepSlots + steps' * recvStepSlots := by ring
      omega
    have hstepP_def : recvStepPhys maxCap = mallocPhysCost 35 + 2 * (1081344 + maxCap) := rfl
    have hstepS_def : recvStepSlots = mallocSlotsCost 35 + 72 := rfl
    ir_enter
    ir_branch hls26
    · exfalso; have h := sub_ls_true hls26; rw [tr32_ze64, tr32_ze64] at h
      rw [BitVec.le_def, BitVec.toNat_add] at h; change idx.toNat ≤ (self.ctr.toNat + 1) % 2 ^ 32 at h; omega
    · conv => arg 7; dsimp only [SpqrByteVecOwn]
      ir_exists capN; ir_exists nextPtr; ir_pure_left ⟨hnext_hdr_bnd, hnext_len_le, hcapN_lt63, hnext_ne, hnext_bnd⟩
      have hcapN_ne0 : capN ≠ 0 := by omega
      ir_enter
      rw [show linkPtr + 0x38#64 + 8#64 = linkPtr + 0x40#64 from addr_add_nat_add linkPtr 0x38 8,
        show linkPtr + 0x38#64 + 16#64 = linkPtr + 0x48#64 from addr_add_nat_add linkPtr 0x38 16, hnext_len,
        show linkPtr + 0x48#64 = linkPtr + 0x40#64 + 8#64 from (addr_add_nat_add linkPtr 0x40 8).symm]
      ir_sep_rw [ptsToU64_pair_join (linkPtr + 0x40#64) nextPtr 32#64,
        uninit_split2 (ab 0) 36 4 (by omega),
        show (if capN = 0 then emp else ptsTo nextPtr .full self.next ∗ if Dfrac.full = Dfrac.full then ptsToUninit (nextPtr + 32#64) (capN - 32) ∗ m.Block nextPtr capN else emp) =
          (ptsTo nextPtr .full self.next ∗ ptsToUninit (nextPtr + 32#64) (capN - 32) ∗ m.Block nextPtr capN) by simp [hcapN_ne0]]
      ir_steps
      apply VDec.IR.wpOps_call0 (spec := abiCallSpec 4 0 (nextKeyInternalSpec F m.Heap (ab 0) nextPtr (linkPtr + 0x68#64) self.next self.ctr pa sa cs hs fs))
      · exact ⟨ab 0, nextPtr, linkPtr + 0x68#64, self.next, self.ctr, pa, sa, rfl⟩
      · ir_abi_simp; dsimp only [nextKeyInternalSpec]
        exact Entails.trans (by sep_perm) (AtomSep.sepConj_mono (pure_sepConj_intro_left ⟨rfl, word64_pair_fst _ _, word64_pair_snd _ _, rfl, hnext_len, hctr_ne, by omega, by omega,
          add_ofNat_bound (n1 := 0x68) (n2 := 4) (by omega), by omega, by omega⟩ Entails.rfl) Entails.rfl)
      ir_abi_simp; dsimp only [VDec.Lift.abiCallPost, nextKeyInternalSpec]; ir_pure_left ⟨_, _, _⟩
      ir_sep_rw [pack_next_vec m.Block linkPtr nextPtr capN next' hnext_hdr_bnd hnext'_len (by omega) hcapN_lt63 hnext_ne hnext_bnd]
      ir_steps
      ir_branch hcs27
      · exfalso; rw [tr32_ze64, add32_c_eq, decide_eq_true_iff] at hcs27; dsimp only [ctr'] at hno_ovf; omega
      · ir_enter
        have hctr'_add_eq : ctr'.toNat = self.ctr.toNat + 1 := by dsimp only [ctr']; rw [BitVec.toNat_add]; change (self.ctr.toNat + 1) % 2 ^ 32 = _; omega
        have hB25 : ∀ (capP2 : Nat) (prevPtr2 : BitVec 64) (self2 : ChainEpochDirection) (pa2 sa2 : Nat),
            self2.ctr = ctr' → self2.next = next' → self2.prev.data.length + 36 * steps' ≤ maxBase →
            self2.prev.data.length ≤ capP2 → capP2 < 2 ^ 63 → prevPtr2 ≠ 0#64 → prevPtr2.toNat + capP2 ≤ 2 ^ 64 →
            paMin + steps' * recvStepPhys maxCap ≤ pa2 → saMin + steps' * recvStepSlots ≤ sa2 →
            self2.keyAdvanceLoop (spqrHkdfWith F) idx params = .ok self1 →
            IRReaches spqrChainRecvKeyIR (recvKeyCallees F m cs hs as_ rs fs) ab post 25
              [.i64 (BitVec.zeroExtend 64 ctr'), .i64 (BitVec.zeroExtend 64 idx), .i64 (BitVec.zeroExtend 64 params.maxOooKeysOrDefault),
                .i64 linkPtr, .i64 (linkPtr + 0x68#64), .i64 sretPtr]
              (SpqrByteVecOwn m.Block (linkPtr + 0x38#64) .full self2.next ∗ ptsToU64 (linkPtr + 0x50#64) .full (BitVec.ofNat 64 capP2) ∗
                ptsToU64 (linkPtr + 0x58#64) .full prevPtr2 ∗ ptsToU64 (linkPtr + 0x60#64) .full (BitVec.ofNat 64 self2.prev.data.length) ∗
                ptsToU32 (linkPtr + 0x68#64) .full self2.ctr ∗ PrevBufOwn m.Block capP2 prevPtr2 self2.prev.data ∗
                ptsToUninit (ab 0) 40 ∗ m.Heap pa2 sa2 ∗ Frame) tailPost := by
          intro capP2 prevPtr2 self2 pa2 sa2 hsc hsn hbase2 hpl2 hc2 hpne2 hpb2 hpa2 hsa2 hl2
          ir_enter
          ir_branch heq25
          · exfalso; rw [tr32_ze64, add32_z_eq, add_one_32_beq_zero_false (ctr_ne_max_of_lt (idx := idx) (by omega))] at heq25; cases heq25
          · rw [← hsc]; exact ih capP2 prevPtr2 self2 pa2 sa2 (by rw [hsc]; omega) (by rw [hsn]; exact hnext'_len) hbase2 hpl2 hc2 hpne2 hpb2 hpa2 hsa2 hl2
        ir_branch hcc28
        · have hlt := sub_not_c_true hcc28; simp only [tr32_ze64] at hlt
          simp only [show ¬ (self.ctr + 1#32 + params.maxOooKeysOrDefault ≥ idx) by bv_omega, ↓reduceIte] at hloop
          ir_sep_rw [ptsTo_join_at (ab 0) (leBytes32 ctr') outKey 4 rfl (by simp [houtKey_len])]
          ir_sep_apply (uninit_of_ptsTo (p := ab 0) (bs := leBytes32 ctr' ++ outKey) (n := 36) (by simp [houtKey_len]))
          ir_sep_rw [uninit_join2 (ab 0) 36 4 (by omega)]
          exact IRReaches.conseq (by sep_perm) (hB25 capP prevPtr { self with next := next', ctr := ctr' }
            (pa - mallocPhysCost 35) (sa - mallocSlotsCost 35) rfl rfl (by dsimp only; omega) hprev_le hcapP_lt63 hprev_ne hprev_bnd (by omega) (by omega) hloop)
        · have hle := sub_not_c_false hcc28; simp only [tr32_ze64] at hle
          simp only [show self.ctr + 1#32 + params.maxOooKeysOrDefault ≥ idx by bv_omega, ↓reduceIte] at hloop
          have hB24 : ∀ (capP2 : Nat) (prevPtr2 : BitVec 64) (pa2 sa2 : Nat),
              self.prev.data.length + 36 ≤ capP2 → capP2 < 2 ^ 63 → prevPtr2 ≠ 0#64 → prevPtr2.toNat + capP2 ≤ 2 ^ 64 →
              paMin + steps' * recvStepPhys maxCap ≤ pa2 → saMin + steps' * recvStepSlots ≤ sa2 →
              IRReaches spqrChainRecvKeyIR (recvKeyCallees F m cs hs as_ rs fs) ab post 24
                [.i64 prevPtr2, .i64 (BitVec.ofNat 64 (self.prev.data.length + 4)), .i64 linkPtr,
                  .i64 (BitVec.zeroExtend 64 idx), .i64 (BitVec.zeroExtend 64 params.maxOooKeysOrDefault), .i64 (linkPtr + 0x68#64), .i64 sretPtr]
                (SpqrByteVecOwn m.Block (linkPtr + 0x38#64) .full next' ∗ ptsToU64 (linkPtr + 0x50#64) .full (BitVec.ofNat 64 capP2) ∗
                  ptsToU64 (linkPtr + 0x58#64) .full prevPtr2 ∗ ptsToU64 (linkPtr + 0x60#64) .full (BitVec.ofNat 64 (self.prev.data.length + 4)) ∗
                  ptsToU32 (linkPtr + 0x68#64) .full ctr' ∗ ptsTo prevPtr2 .full (self.prev.data ++ toBEBytes 4 ctr') ∗
                  ptsToUninit (prevPtr2 + BitVec.ofNat 64 (self.prev.data.length + 4)) (capP2 - (self.prev.data.length + 4)) ∗
                  m.Block prevPtr2 capP2 ∗ ptsToU32 (ab 0) .full ctr' ∗ ptsTo (ab 0 + 4#64) .full outKey ∗ ptsToUninit (ab 0 + 36#64) 4 ∗ m.Heap pa2 sa2 ∗ Frame) tailPost := by
            intro capP2 prevPtr2 pa2 sa2 hcap36 hc2 hpne2 hpb2 hpa2 hsa2
            ir_enter
            rw [show capP2 - (self.prev.data.length + 4) = 16 + (16 + (capP2 - (self.prev.data.length + 36))) by omega]
            ir_sep_rw [ptsTo_split_at (ab 0 + 4#64) outKey 16 (by omega) (by omega),
              show ptsTo (ab 0 + 4#64 + 16#64) .full (outKey.drop 16) = ptsTo (ab 0 + 20#64) .full (outKey.drop 16) by rw [addr_add_nat_add],
              uninit_split2 (prevPtr2 + BitVec.ofNat 64 (self.prev.data.length + 4)) 16 (16 + (capP2 - (self.prev.data.length + 36)))
                (add_ofNat_bound (n1 := self.prev.data.length + 4) (n2 := 16 + (16 + (capP2 - (self.prev.data.length + 36)))) (by omega)),
              uninit_split2 (prevPtr2 + BitVec.ofNat 64 (self.prev.data.length + 4) + 16#64) 16 (capP2 - (self.prev.data.length + 36))
                (by have := add_ofNat_bound (ptr := prevPtr2) (n1 := self.prev.data.length + 4) (n2 := 32 + (capP2 - (self.prev.data.length + 36))) (by omega)
                    exact add_ofNat_bound (n1 := 16) (n2 := 16 + (capP2 - (self.prev.data.length + 36))) (by omega))]
            ir_steps
            rw [leBytes128_take16 houtKey_len, leBytes128_drop16 houtKey_len]
            ir_sep_rw [show ptsTo (ab 0 + 20#64) .full (outKey.drop 16) = ptsTo (ab 0 + 4#64 + 16#64) .full (outKey.drop 16) by rw [addr_add_nat_add],
              ptsTo_join_at (prevPtr2 + BitVec.ofNat 64 (self.prev.data.length + 4)) (outKey.take 16) (outKey.drop 16) 16 (by rw [List.length_take_of_le (by omega)]) (by simp [houtKey_len])]
            rw [List.take_append_drop]
            ir_sep_rw [ptsTo_join_at prevPtr2 (self.prev.data ++ toBEBytes 4 ctr') outKey (self.prev.data.length + 4) (by rw [List.length_append]; rfl) (by rw [List.length_append, houtKey_len]; change self.prev.data.length + 4 + 32 ≤ _; omega),
              ptsTo_join_at (ab 0 + 4#64) (outKey.take 16) (outKey.drop 16) 16 (by rw [List.length_take_of_le (by omega)]) (by simp [houtKey_len])]
            rw [List.take_append_drop]
            ir_sep_rw [ptsTo_join_at (ab 0) (leBytes32 ctr') outKey 4 rfl (by simp [houtKey_len])]
            ir_sep_apply (uninit_of_ptsTo (p := ab 0) (bs := leBytes32 ctr' ++ outKey) (n := 36) (by simp [houtKey_len]))
            ir_sep_rw [uninit_join2 (ab 0) 36 4 (by omega)]
            let self2 : ChainEpochDirection := { self with next := next', prev := self.prev.add (ctr', outKey) params, ctr := ctr' }
            have hs2_d : self2.prev.data = (self.prev.data ++ toBEBytes 4 ctr') ++ outKey := rfl
            have hs2_l : self2.prev.data.length = self.prev.data.length + 36 := by
              rw [hs2_d, List.length_append, List.length_append, houtKey_len, show (toBEBytes 4 ctr').length = 4 from rfl]
            ir_sep_rw [show ptsToU64 (linkPtr + 0x60#64) .full (BitVec.ofNat 64 (self.prev.data.length + 4) + 32#64) =
                ptsToU64 (linkPtr + 0x60#64) .full (BitVec.ofNat 64 self2.prev.data.length) by rw [hs2_l, ofNat64_add_eq (by omega)],
              show ptsToUninit (prevPtr2 + BitVec.ofNat 64 (self.prev.data.length + 4) + 16#64 + 16#64) (capP2 - (self.prev.data.length + 36)) =
                ptsToUninit (prevPtr2 + BitVec.ofNat 64 (self.prev.data.length + 36)) (capP2 - (self.prev.data.length + 36)) by
                rw [addr_add_nat_add, addr_add_nat_add, show self.prev.data.length + 4 + 16 + 16 = self.prev.data.length + 36 by omega]]
            exact IRReaches.conseq (by dsimp only [PrevBufOwn]; simp only [show capP2 ≠ 0 by omega, ↓reduceIte]; rw [← hs2_d, hs2_l]; sep_perm)
              (hB25 capP2 prevPtr2 self2 pa2 sa2 rfl rfl (by rw [hs2_l]; omega) (by rw [hs2_l]; omega) hc2 hpne2 hpb2 hpa2 hsa2 hloop)
          have hB30 : ∀ (capP1 : Nat) (prevPtr1 : BitVec 64) (pa1 sa1 : Nat),
              self.prev.data.length + 4 ≤ capP1 → capP1 < 2 ^ 63 → prevPtr1 ≠ 0#64 → prevPtr1.toNat + capP1 ≤ 2 ^ 64 →
              paMin + (1081344 + maxCap) + steps' * recvStepPhys maxCap ≤ pa1 →
              saMin + 36 + steps' * recvStepSlots ≤ sa1 →
              IRReaches spqrChainRecvKeyIR (recvKeyCallees F m cs hs as_ rs fs) ab post 30
                [.i64 (BitVec.ofNat 64 self.prev.data.length), .i64 linkPtr, .i64 (BitVec.zeroExtend 64 ctr'), .i64 (BitVec.ofNat 64 capP1),
                  .i64 (BitVec.zeroExtend 64 idx), .i64 (BitVec.zeroExtend 64 params.maxOooKeysOrDefault), .i64 (linkPtr + 0x68#64), .i64 sretPtr]
                (SpqrByteVecOwn m.Block (linkPtr + 0x38#64) .full next' ∗ ptsToU64 (linkPtr + 0x50#64) .full (BitVec.ofNat 64 capP1) ∗
                  ptsToU64 (linkPtr + 0x58#64) .full prevPtr1 ∗ ptsToU64 (linkPtr + 0x60#64) .full (BitVec.ofNat 64 self.prev.data.length) ∗
                  ptsToU32 (linkPtr + 0x68#64) .full ctr' ∗ ptsTo prevPtr1 .full self.prev.data ∗
                  ptsToUninit (prevPtr1 + BitVec.ofNat 64 self.prev.data.length) (capP1 - self.prev.data.length) ∗
                  m.Block prevPtr1 capP1 ∗ ptsToU32 (ab 0) .full ctr' ∗ ptsTo (ab 0 + 4#64) .full outKey ∗ ptsToUninit (ab 0 + 36#64) 4 ∗ m.Heap pa1 sa1 ∗ Frame) tailPost := by
            intro capP1 prevPtr1 pa1 sa1 hcap4 hc1 hpne1 hpb1 hpa1 hsa1
            ir_enter
            rw [show capP1 - self.prev.data.length = 4 + (capP1 - (self.prev.data.length + 4)) by omega]
            ir_sep_rw [uninit_split2 (prevPtr1 + BitVec.ofNat 64 self.prev.data.length) 4 (capP1 - (self.prev.data.length + 4))
                (add_ofNat_bound (n1 := self.prev.data.length) (n2 := 4 + (capP1 - (self.prev.data.length + 4))) (by omega))]
            ir_steps
            have hlen4_bv : BitVec.ofNat 64 self.prev.data.length + 4#64 = BitVec.ofNat 64 (self.prev.data.length + 4) := ofNat64_add_eq (by omega)
            ir_branch hhi30
            · rw [hlen4_bv] at hhi30; rw [tr32_ze64, hlen4_bv]
              ir_sep_rw [show ptsToUninit (prevPtr1 + BitVec.ofNat 64 self.prev.data.length + 4#64) (capP1 - (self.prev.data.length + 4)) =
                  ptsToUninit (prevPtr1 + BitVec.ofNat 64 (self.prev.data.length + 4)) (capP1 - (self.prev.data.length + 4)) by rw [addr_add_nat_add],
                ptsToU32_rev32_eq (prevPtr1 + BitVec.ofNat 64 self.prev.data.length) ctr',
                ptsTo_join_at prevPtr1 self.prev.data (toBEBytes 4 ctr') self.prev.data.length rfl (by change self.prev.data.length + 4 ≤ _; omega)]
              have hgt31 := sub_hi_true hhi30
              rw [ChainRecvKeyReserve.ofNat64_sub (by omega) (by omega), ofNat64_lt_iff (by omega) (by omega)] at hgt31
              exact IRReaches.conseq (by sep_perm) (hB24 capP1 prevPtr1 pa1 sa1 (by omega) hc1 hpne1 hpb1 (by omega) (by omega))
            · rw [hlen4_bv] at hhi30; rw [tr32_ze64, hlen4_bv]
              ir_sep_rw [show ptsToUninit (prevPtr1 + BitVec.ofNat 64 self.prev.data.length + 4#64) (capP1 - (self.prev.data.length + 4)) =
                  ptsToUninit (prevPtr1 + BitVec.ofNat 64 (self.prev.data.length + 4)) (capP1 - (self.prev.data.length + 4)) by rw [addr_add_nat_add],
                ptsToU32_rev32_eq (prevPtr1 + BitVec.ofNat 64 self.prev.data.length) ctr',
                ptsTo_join_at prevPtr1 self.prev.data (toBEBytes 4 ctr') self.prev.data.length rfl (by change self.prev.data.length + 4 ≤ _; omega)]
              have hle31 := sub_hi_false hhi30
              rw [ChainRecvKeyReserve.ofNat64_sub (by omega) (by omega), BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hle31
              let newCap := rawVecGrowCapGen 1 capP1 (self.prev.data.length + 36)
              have hnewCap_ge : self.prev.data.length + 36 ≤ newCap := rawVecGrowCapGen_ge_req 1 capP1 _
              have hnewCap_le : newCap ≤ maxCap := growCap_u8_le_maxCap hmaxCap_eq (by omega) (by omega)
              have hp2 : reallocPhysCost (rawVecGrowCapGen 1 capP1 (self.prev.data.length + 36)) ≤ 1081344 + maxCap := reallocPhysCost_le_bound hnewCap_le
              have hs2 : reallocSlotsCost (rawVecGrowCapGen 1 capP1 (self.prev.data.length + 36)) ≤ 36 := reallocSlotsCost_le_36 _
              have hln : (BitVec.ofNat 64 (self.prev.data.length + 4)).toNat + (BitVec.zeroExtend 64 (32#32 : BitVec 32)).toNat = self.prev.data.length + 36 := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (BitVec.zeroExtend 64 (32#32 : BitVec 32)).toNat = 32 from rfl]
              ir_enter
              apply VDec.IR.wpOps_call0 (spec := abiCallSpec 5 0 (doReserveGrowSpec m.Heap m.Block (linkPtr + 0x50#64) prevPtr1 1 1 capP1 (self.prev.data ++ toBEBytes 4 ctr') pa1 sa1 rs))
              · exact Or.inr ⟨linkPtr + 0x50#64, prevPtr1, capP1, self.prev.data ++ toBEBytes 4 ctr', pa1, sa1, rfl⟩
              · ir_abi_simp; dsimp only [doReserveGrowSpec, RawVecBase.doReserveGrowUnifiedSpec]; rw [hln, Nat.one_mul, Nat.one_mul]
                rw [show linkPtr + 0x50#64 + 8#64 = linkPtr + 0x58#64 from addr_add_nat_add linkPtr 0x50 8,
                  show (self.prev.data ++ toBEBytes 4 ctr').length = self.prev.data.length + 4 by rw [List.length_append]; rfl]
                exact Entails.trans (by sep_perm) (AtomSep.sepConj_mono (pure_sepConj_intro_left ⟨rfl, add_ofNat_bound (n1 := 0x50) (n2 := 16) (by omega), rfl, rfl,
                  by omega, by omega, by omega, by omega, hpne1, by omega, by omega, by omega, by omega⟩ Entails.rfl) Entails.rfl)
              ir_abi_simp; dsimp only [VDec.Lift.abiCallPost, doReserveGrowSpec, RawVecBase.doReserveGrowUnifiedSpec]; rw [hln, Nat.one_mul, Nat.one_mul]
              ir_exists prevPtr2; ir_pure_left ⟨hpne2, _, _, hpb2⟩
              rw [show linkPtr + 0x50#64 + 8#64 = linkPtr + 0x58#64 from addr_add_nat_add linkPtr 0x50 8]
              ir_sep_rw [show ptsToU64 (linkPtr + 0x60#64) .full (BitVec.ofNat 64 (self.prev.data.length + 4)) =
                  ptsToU64 (linkPtr + 0x58#64 + 8#64) .full (BitVec.ofNat 64 (self.prev.data.length + 4)) by rw [addr_add_nat_add],
                ptsToU64_pair_join (linkPtr + 0x58#64) prevPtr2 (BitVec.ofNat 64 (self.prev.data.length + 4))]
              ir_steps
              rw [word64_pair_fst, word64_pair_snd]
              ir_sep_rw [ptsToU64_pair_split (linkPtr + 0x58#64) prevPtr2 (BitVec.ofNat 64 (self.prev.data.length + 4)),
                show ptsToU64 (linkPtr + 0x58#64 + 8#64) .full (BitVec.ofNat 64 (self.prev.data.length + 4)) =
                  ptsToU64 (linkPtr + 0x60#64) .full (BitVec.ofNat 64 (self.prev.data.length + 4)) by rw [addr_add_nat_add]]
              rw [show (self.prev.data ++ toBEBytes 4 ctr').length = self.prev.data.length + 4 by rw [List.length_append]; rfl]
              exact IRReaches.conseq (by sep_perm) (hB24 newCap prevPtr2 (pa1 - reallocPhysCost newCap + freePhysRefund capP1) (sa1 - reallocSlotsCost newCap)
                hnewCap_ge (by omega) hpne2 hpb2 (by dsimp only [newCap]; omega) (by dsimp only [newCap]; omega))
          ir_enter; ir_steps
          ir_branch hls29
          · have hle3 := sub_ls_true hls29
            rw [ChainRecvKeyReserve.ofNat64_sub (by omega) (by omega), BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hle3
            let newCap := rawVecGrowCapGen 1 capP (self.prev.data.length + 4)
            have hnewCap_ge : self.prev.data.length + 4 ≤ newCap := rawVecGrowCapGen_ge_req 1 capP _
            have hnewCap_le : newCap ≤ maxCap := growCap_u8_le_maxCap hmaxCap_eq (by omega) (by omega)
            have hln : (BitVec.ofNat 64 self.prev.data.length).toNat + (BitVec.zeroExtend 64 (4#32 : BitVec 32)).toNat = self.prev.data.length + 4 := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (BitVec.zeroExtend 64 (4#32 : BitVec 32)).toNat = 4 from rfl]
            ir_enter
            by_cases hcap0 : capP = 0
            · subst hcap0; have hlen0 : self.prev.data.length = 0 := by omega
              have hdata0 : self.prev.data = [] := List.eq_nil_of_length_eq_zero hlen0
              have hp1 : mallocPhysCost (rawVecGrowCapGen 1 0 (self.prev.data.length + 4)) ≤ 1081344 + maxCap := mallocPhysCost_le_bound hnewCap_le
              have hs1 : mallocSlotsCost (rawVecGrowCapGen 1 0 (self.prev.data.length + 4)) ≤ 36 := mallocSlotsCost_le_36 _
              apply VDec.IR.wpOps_call0 (spec := abiCallSpec 5 0 (doReserveFreshSpec m.Heap m.Block (linkPtr + 0x50#64) prevPtr 1 1 (pa - mallocPhysCost 35) (sa - mallocSlotsCost 35) as_))
              · exact Or.inl ⟨linkPtr + 0x50#64, prevPtr, pa - mallocPhysCost 35, sa - mallocSlotsCost 35, rfl⟩
              · ir_abi_simp; dsimp only [doReserveFreshSpec, RawVecBase.doReserveFreshUnifiedSpec]; rw [hln, Nat.one_mul]
                rw [show linkPtr + 0x50#64 + 8#64 = linkPtr + 0x58#64 from addr_add_nat_add linkPtr 0x50 8]
                exact Entails.trans (by sep_perm) (AtomSep.sepConj_mono (pure_sepConj_intro_left ⟨rfl, add_ofNat_bound (n1 := 0x50) (n2 := 16) (by omega), rfl, rfl,
                  by omega, by omega, by omega, by omega, by omega, by omega⟩ Entails.rfl) Entails.rfl)
              ir_abi_simp; dsimp only [VDec.Lift.abiCallPost, doReserveFreshSpec, RawVecBase.doReserveFreshUnifiedSpec]; rw [hln, Nat.one_mul]
              ir_exists prevPtr1; ir_pure_left ⟨hpne1, _, _, hpb1⟩
              rw [show linkPtr + 0x50#64 + 8#64 = linkPtr + 0x58#64 from addr_add_nat_add linkPtr 0x50 8]; ir_steps
              exact IRReaches.conseq (by
                  dsimp only [PrevBufOwn, newCap]; simp only [↓reduceIte]; rw [hdata0]; simp only [List.length_nil, Nat.sub_zero, BitVec.add_zero, ptsTo_nil]; sep_perm)
                (hB30 newCap prevPtr1 (pa - mallocPhysCost 35 - mallocPhysCost newCap) (sa - mallocSlotsCost 35 - mallocSlotsCost newCap) hnewCap_ge (by omega) hpne1 hpb1 (by dsimp only [newCap]; omega) (by dsimp only [newCap]; omega))
            · have hp1 : reallocPhysCost (rawVecGrowCapGen 1 capP (self.prev.data.length + 4)) ≤ 1081344 + maxCap := reallocPhysCost_le_bound hnewCap_le
              have hs1 : reallocSlotsCost (rawVecGrowCapGen 1 capP (self.prev.data.length + 4)) ≤ 36 := reallocSlotsCost_le_36 _
              ir_sep_rw [show PrevBufOwn m.Block capP prevPtr self.prev.data =
                  (ptsTo prevPtr .full self.prev.data ∗ ptsToUninit (prevPtr + BitVec.ofNat 64 self.prev.data.length) (capP - self.prev.data.length) ∗ m.Block prevPtr capP) by dsimp only [PrevBufOwn]; simp [hcap0]]
              apply VDec.IR.wpOps_call0 (spec := abiCallSpec 5 0 (doReserveGrowSpec m.Heap m.Block (linkPtr + 0x50#64) prevPtr 1 1 capP self.prev.data (pa - mallocPhysCost 35) (sa - mallocSlotsCost 35) rs))
              · exact Or.inr ⟨linkPtr + 0x50#64, prevPtr, capP, self.prev.data, pa - mallocPhysCost 35, sa - mallocSlotsCost 35, rfl⟩
              · ir_abi_simp; dsimp only [doReserveGrowSpec, RawVecBase.doReserveGrowUnifiedSpec]; rw [hln, Nat.one_mul, Nat.one_mul]
                rw [show linkPtr + 0x50#64 + 8#64 = linkPtr + 0x58#64 from addr_add_nat_add linkPtr 0x50 8]
                exact Entails.trans (by sep_perm) (AtomSep.sepConj_mono (pure_sepConj_intro_left ⟨rfl, add_ofNat_bound (n1 := 0x50) (n2 := 16) (by omega), rfl, rfl,
                  by omega, by omega, by omega, by omega, hprev_ne, hprev_le, by omega, by omega, by omega⟩ Entails.rfl) Entails.rfl)
              ir_abi_simp; dsimp only [VDec.Lift.abiCallPost, doReserveGrowSpec, RawVecBase.doReserveGrowUnifiedSpec]; rw [hln, Nat.one_mul, Nat.one_mul]
              ir_exists prevPtr1; ir_pure_left ⟨hpne1, _, _, hpb1⟩
              rw [show linkPtr + 0x50#64 + 8#64 = linkPtr + 0x58#64 from addr_add_nat_add linkPtr 0x50 8]; ir_steps
              exact IRReaches.conseq (by sep_perm) (hB30 newCap prevPtr1 (pa - mallocPhysCost 35 - reallocPhysCost newCap + freePhysRefund capP) (sa - mallocSlotsCost 35 - reallocSlotsCost newCap) hnewCap_ge (by omega) hpne1 hpb1 (by dsimp only [newCap]; omega) (by dsimp only [newCap]; omega))
          · have hgt3 := sub_ls_false hls29
            rw [ChainRecvKeyReserve.ofNat64_sub (by omega) (by omega), ofNat64_lt_iff (by omega) (by omega)] at hgt3
            ir_sep_rw [show PrevBufOwn m.Block capP prevPtr self.prev.data =
                (ptsTo prevPtr .full self.prev.data ∗ ptsToUninit (prevPtr + BitVec.ofNat 64 self.prev.data.length) (capP - self.prev.data.length) ∗ m.Block prevPtr capP) by
              dsimp only [PrevBufOwn]; simp [show capP ≠ 0 by omega]]
            exact IRReaches.conseq (by sep_perm) (hB30 capP prevPtr (pa - mallocPhysCost 35) (sa - mallocSlotsCost 35) (by omega) hcapP_lt63 hprev_ne hprev_bnd (by omega) (by omega))

set_option maxHeartbeats 800000 in
private theorem vdec_get_loop_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {cs hs as_ rs fs : Nat}
    (F : ShaState → List (BitVec 8) → ShaState) (m : MallocngIface onExit pl)
    (ab : VDec.IR.AllocaId → BitVec 64) (post tailPost : List Val → SepProp) (sretPtr linkPtr prevPtr : BitVec 64)
    (capP pa sa : Nat) (idx : BitVec 32) (params : ChainParamsPB) (self0 : KeyHistory)
    (res : Except ChainError (KeyHistory × CryptoVerification.LibsignalSpqrV1.Bytes)) (Frame : SepProp)
    (hsret_bnd : sretPtr.toNat + 0x20 ≤ 2 ^ 64) (hcapP_lt63 : capP < 2 ^ 63) (hprev_bnd : prevPtr.toNat + capP ≤ 2 ^ 64)
    (hpa : mallocPhysCost 32 ≤ pa) (hsa : mallocSlotsCost 32 ≤ sa)
    (hpost_ok : ∀ self' key, res = .ok (self', key) →
      (ptsToU64 (linkPtr + 0x60#64) .full (BitVec.ofNat 64 self'.data.length) ∗ PrevBufOwn m.Block capP prevPtr self'.data ∗
        ByteVecResultOwn m.Block sretPtr .full (.ok key) ∗ m.Heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32) ∗ Frame) ⊢ post [])
    (hpost_err : res = .error (.err (.keyAlreadyRequested idx)) →
      (ptsToU64 (linkPtr + 0x60#64) .full (BitVec.ofNat 64 self0.data.length) ∗ PrevBufOwn m.Block capP prevPtr self0.data ∗
        ByteVecResultOwn m.Block sretPtr .full (.error (.keyAlreadyRequested idx)) ∗ m.Heap pa sa ∗ Frame) ⊢ post []) :
    ∀ (k i : Nat), i + 36 * k = self0.data.length → i % 36 = 0 → self0.data.length % 36 = 0 → self0.data.length ≤ capP →
      self0.getLoop idx (toBEBytes 4 idx) params i = res →
      IRReaches spqrChainRecvKeyIR (recvKeyCallees F m cs hs as_ rs fs) ab post 37
        [.i64 (BitVec.ofNat 64 i - 36#64), .i64 (BitVec.ofNat 64 self0.data.length), .i64 (BitVec.ofNat 64 self0.data.length),
          .i64 sretPtr, .i64 (BitVec.zeroExtend 64 idx), .i64 (prevPtr + BitVec.ofNat 64 i - 36#64),
          .i64 (BitVec.zeroExtend 64 (rev32U32 idx)), .i64 prevPtr, .i64 linkPtr]
        (ptsToU64 (linkPtr + 0x60#64) .full (BitVec.ofNat 64 self0.data.length) ∗ PrevBufOwn m.Block capP prevPtr self0.data ∗
          ptsToUninit sretPtr 0x20 ∗ m.Heap pa sa ∗ Frame) tailPost := by
  intro k; induction k with
  | zero =>
    intro i hk _ _ _ hgl_eq
    have hi_bv : BitVec.ofNat 64 i - 36#64 + 36#64 = BitVec.ofNat 64 self0.data.length := by rw [BitVec.sub_add_cancel, show i = self0.data.length by omega]
    have hdone : res = .error (.err (.keyAlreadyRequested idx)) := by rw [← hgl_eq]; exact getLoop_done (by omega)
    ir_enter
    ir_branch heq37
    · ir_enter; ir_enter; ir_sep_rw [sret_split_u32_err sretPtr]; ir_steps
      ir_materialize_uninit (sretPtr + 9#64), p3, hp3; ir_materialize_uninit (sretPtr + 0x10#64), p16, hp16
      ir_enter; ir_steps; ir_enter; rw [tr32_ze64]
      refine Entails.trans ?_ (hpost_err hdone)
      refine Entails.trans ?_ (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl
        (AtomSep.sepConj_mono (pack_recvKey_err_u32 m.Block sretPtr (.keyAlreadyRequested idx) 11#8 idx p3 p16 hsret_bnd (Or.inr ⟨rfl, rfl⟩) hp3 hp16) Entails.rfl))); sep_cancel
    · exfalso; rw [hi_bv, beq_self_eq_true] at heq37; cases heq37
  | succ k' ih =>
    intro i hk hi36 hlen36 hlen_le hgl_eq
    have hcapP_ne0 : capP ≠ 0 := by omega
    have hlen_lt64 : self0.data.length < 2 ^ 64 := by omega
    have hi_lt64 : i < 2 ^ 64 := by omega
    have hi_bv : BitVec.ofNat 64 i - 36#64 + 36#64 = BitVec.ofNat 64 i := BitVec.sub_add_cancel _ _
    have hpi_bv : prevPtr + BitVec.ofNat 64 i - 36#64 + 36#64 = prevPtr + BitVec.ofNat 64 i := BitVec.sub_add_cancel _ _
    ir_enter
    ir_branch heq37
    · exfalso; rw [hi_bv, beq_iff_eq] at heq37
      have htn := congrArg BitVec.toNat heq37
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi_lt64, Nat.mod_eq_of_lt hlen_lt64] at htn; omega
    · ir_enter
      ir_branch hhi38
      · exfalso; have h := sub_hi_true hhi38
        have hi4_lt64 : i + 4 < 2 ^ 64 := by omega
        have h4 : BitVec.ofNat 64 i - 36#64 + 40#64 = BitVec.ofNat 64 (i + 4) := by
          rw [show (40#64 : BitVec 64) = 36#64 + 4#64 from rfl, ← BitVec.add_assoc, BitVec.sub_add_cancel]
          exact ofNat64_add_eq (by omega)
        rw [h4, ofNat64_lt_iff hlen_lt64 hi4_lt64] at h; omega
      · ir_enter
        ir_sep_rw [show PrevBufOwn m.Block capP prevPtr self0.data =
            (ptsTo prevPtr .full self0.data ∗ ptsToUninit (prevPtr + BitVec.ofNat 64 self0.data.length) (capP - self0.data.length) ∗ m.Block prevPtr capP) by
          dsimp only [PrevBufOwn]; simp [hcapP_ne0],
          ptsTo_split_at prevPtr self0.data i (by omega) (by omega),
          ptsTo_split_at (prevPtr + BitVec.ofNat 64 i) (self0.data.drop i) 4 (by simp; omega) (by simp; omega)]
        rw [hpi_bv]; ir_steps
        have hw_eq : word32OfBytesLE ((self0.data.drop i).take 4) 0 = word32OfBytesLE self0.data i := by
          simpa [AtomSep.Pure.readSlice] using word32OfBytesLE_readSlice_drop (bs := self0.data) (k := i) (m := 0) (by omega)
        have hbeq := word32_eq_rev32_iff_take4_eq_be (bs := self0.data) (i := i) idx (by omega)
        ir_branch hne39
        · ir_sep_rw [ptsTo_join_at (prevPtr + BitVec.ofNat 64 i) ((self0.data.drop i).take 4) ((self0.data.drop i).drop 4) 4 (by simp; omega) (by simp; omega)]
          rw [List.take_append_drop]
          ir_sep_rw [ptsTo_join_at prevPtr (self0.data.take i) (self0.data.drop i) i (by simp; omega) (by simp; omega)]
          rw [List.take_append_drop]
          have hneq : (word32OfBytesLE self0.data i == rev32U32 idx) = false := by rw [hw_eq, tr32_ze64] at hne39; simpa using hne39
          have hstep := getLoop_step (self := self0) (i := i) (atIdx := idx) (want := toBEBytes 4 idx) (params := params) (by omega)
          rw [show ((self0.data.drop i).take 4 == toBEBytes 4 idx) = false by rw [← hbeq, hneq]] at hstep
          simp only [Bool.false_eq_true, ↓reduceIte] at hstep
          have hrec := ih (i + 36) (by omega) (by omega) hlen36 hlen_le (by rw [← hstep, hgl_eq])
          have hi36_bv : BitVec.ofNat 64 (i + 36) - 36#64 = BitVec.ofNat 64 i := by
            rw [ChainRecvKeyReserve.ofNat64_sub (by omega) (by omega), Nat.add_sub_cancel]
          have hpi36_bv : prevPtr + BitVec.ofNat 64 (i + 36) - 36#64 = prevPtr + BitVec.ofNat 64 i := by
            rw [← ofNat64_add_eq (a := i) (b := 36) (by omega), ← BitVec.add_assoc]; bv_omega
          rw [hi_bv, hpi_bv]; rw [hi36_bv, hpi36_bv] at hrec
          exact IRReaches.conseq (by dsimp only [PrevBufOwn]; simp [hcapP_ne0]; sep_perm) hrec
        · ir_sep_rw [ptsTo_join_at (prevPtr + BitVec.ofNat 64 i) ((self0.data.drop i).take 4) ((self0.data.drop i).drop 4) 4 (by simp; omega) (by simp; omega)]
          rw [List.take_append_drop]
          ir_sep_rw [ptsTo_join_at prevPtr (self0.data.take i) (self0.data.drop i) i (by simp; omega) (by simp; omega)]
          rw [List.take_append_drop]
          have heq : (word32OfBytesLE self0.data i == rev32U32 idx) = true := by rw [hw_eq, tr32_ze64] at hne39; simpa using hne39
          have hstep := getLoop_step (self := self0) (i := i) (atIdx := idx) (want := toBEBytes 4 idx) (params := params) (by omega)
          rw [show ((self0.data.drop i).take 4 == toBEBytes 4 idx) = true by rw [← hbeq, heq]] at hstep
          simp only [↓reduceIte] at hstep
          have hgl_ok : res = .ok (self0.remove i params, (self0.data.drop (i + 4)).take 32) := by rw [← hgl_eq, hstep]
          let outKey := (self0.data.drop (i + 4)).take 32
          have houtKey_len : outKey.length = 32 := by dsimp only [outKey]; rw [List.length_take_of_le (by simp; omega)]
          ir_enter; rw [hi_bv]
          ir_branch hhi40
          · exfalso; have h := sub_hi_true hhi40
            rw [BitVec.lt_def, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
              show (36#64 : BitVec 64).toNat = 36 from rfl, Nat.mod_eq_of_lt (by omega)] at h; omega
          · ir_enter
            apply VDec.IR.wpOps_call0 (spec := abiCallSpec 0 0 rustNoAllocShimSpec)
            · rfl
            · dsimp only [abiCallSpec, VDec.Lift.abiCallPre, rustNoAllocShimSpec]; exact Entails.of_eq (AtomSep.emp_sepConj _).symm
            dsimp only [abiCallSpec, VDec.Lift.abiCallPost, rustNoAllocShimSpec]; simp only []; rw [AtomSep.emp_sepConj]; ir_steps
            apply VDec.IR.wpOps_call1 (spec := abiCallSpec 2 1 (rdlAllocSpec m.Heap m.Block pa sa as_))
            · exact ⟨pa, sa, rfl⟩
            · ir_abi_simp; dsimp only [rdlAllocSpec]
              exact Entails.trans (by sep_perm) (AtomSep.sepConj_mono (pure_sepConj_intro_left
                ⟨by decide, by decide, by decide, by decide, by change mallocPhysCost 32 ≤ _; omega, by change mallocSlotsCost 32 ≤ _; omega⟩ Entails.rfl) Entails.rfl)
            intro outBufPtr; ir_abi_simp; dsimp only [VDec.Lift.abiCallPost, rdlAllocSpec]
            rw [AtomSep.sepConj_assoc]; ir_pure_left ⟨hout_ne, _, _, hout_bnd⟩
            rw [show (BitVec.zeroExtend 64 (32#32 : BitVec 32)).toNat = 32 from rfl] at hout_bnd ⊢
            ir_steps
            ir_branch hnull41
            · exfalso; exact hout_ne (beq_iff_eq.mp hnull41)
            · ir_enter
              ir_sep_rw [uninit_split2 outBufPtr 16 16 (by omega),
                ptsTo_split_at prevPtr self0.data i (by omega) (by omega),
                ptsTo_split_at (prevPtr + BitVec.ofNat 64 i) (self0.data.drop i) 4 (by simp; omega) (by simp; omega),
                ptsTo_split_at (prevPtr + BitVec.ofNat 64 i + 4#64) ((self0.data.drop i).drop 4) 16 (by simp; omega) (by simp; omega),
                show ptsTo (prevPtr + BitVec.ofNat 64 i + 4#64 + 16#64) .full (((self0.data.drop i).drop 4).drop 16) =
                  ptsTo (prevPtr + BitVec.ofNat 64 i + 20#64) .full (((self0.data.drop i).drop 4).drop 16) by rw [addr_add_nat_add],
                ptsTo_split_at (prevPtr + BitVec.ofNat 64 i + 20#64) (((self0.data.drop i).drop 4).drop 16) 16 (by simp; omega) (by simp; omega)]
              ir_steps
              have hk0 : (((self0.data.drop i).drop 4).take 16) = outKey.take 16 := by dsimp only [outKey]; rw [List.drop_drop, List.take_take]; rfl
              have hk1 : ((((self0.data.drop i).drop 4).drop 16).take 16) = outKey.drop 16 := by dsimp only [outKey]; rw [List.drop_drop, List.drop_drop, List.drop_take, List.drop_drop, show i + (4 + 16) = i + 4 + 16 by omega]
              let newEnd := self0.data.length - 36
              have hfin : (self0.remove i params).data.length = newEnd →
                  IRReaches spqrChainRecvKeyIR (recvKeyCallees F m cs hs as_ rs fs) ab post 44
                    [.i64 (BitVec.ofNat 64 newEnd), .i64 (BitVec.ofNat 64 self0.data.length), .i64 sretPtr, .i64 outBufPtr, .i64 linkPtr]
                    (ptsToU64 (linkPtr + 0x60#64) .full (BitVec.ofNat 64 self0.data.length) ∗ ptsTo prevPtr .full (self0.remove i params).data ∗
                      ptsToUninit (prevPtr + BitVec.ofNat 64 newEnd) (capP - newEnd) ∗ m.Block prevPtr capP ∗ ptsTo outBufPtr .full outKey ∗
                      m.Block outBufPtr 32 ∗ ptsToUninit sretPtr 0x20 ∗ m.Heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32) ∗ Frame) tailPost := by
                intro hrem_len; ir_enter
                ir_branch hhi44
                · exfalso; have h := sub_hi_true hhi44; rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega
                · ir_enter; ir_steps; ir_enter; ir_sep_rw [sret_split_8_8_16 sretPtr]; ir_steps; ir_enter; ir_steps; ir_enter
                  rw [show BitVec.zeroExtend 64 (32#32 : BitVec 32) = 32#64 from rfl]
                  sep_rw [ptsToU64_pair_join (sretPtr + 0x10#64) outBufPtr 32#64]
                  refine Entails.trans ?_ (hpost_ok (self0.remove i params) outKey hgl_ok)
                  dsimp only [PrevBufOwn]; simp only [hcapP_ne0, ↓reduceIte]; rw [hrem_len]
                  refine Entails.trans ?_ (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl
                    (AtomSep.sepConj_mono (pack_recvKey_ok_32 m.Block sretPtr outBufPtr outKey hsret_bnd houtKey_len hout_ne hout_bnd) Entails.rfl))); sep_cancel
              have hrejoin_self0 :
                  (ptsTo prevPtr .full (self0.data.take i) ∗ ptsTo (prevPtr + BitVec.ofNat 64 i) .full ((self0.data.drop i).take 4) ∗
                    ptsTo (prevPtr + BitVec.ofNat 64 i + 4#64) .full (((self0.data.drop i).drop 4).take 16) ∗
                    ptsTo (prevPtr + BitVec.ofNat 64 i + 20#64) .full ((((self0.data.drop i).drop 4).drop 16).take 16) ∗
                    ptsTo (prevPtr + BitVec.ofNat 64 i + 20#64 + 16#64) .full ((((self0.data.drop i).drop 4).drop 16).drop 16)) ⊢
                    ptsTo prevPtr .full self0.data := by
                have j1 := ptsTo_join_at (prevPtr + BitVec.ofNat 64 i + 20#64) ((((self0.data.drop i).drop 4).drop 16).take 16) ((((self0.data.drop i).drop 4).drop 16).drop 16) 16 (by simp; omega) (by simp; omega)
                rw [List.take_append_drop] at j1
                have j2 := ptsTo_join_at (prevPtr + BitVec.ofNat 64 i + 4#64) (((self0.data.drop i).drop 4).take 16) (((self0.data.drop i).drop 4).drop 16) 16 (by simp; omega) (by simp; omega)
                rw [List.take_append_drop, show prevPtr + BitVec.ofNat 64 i + 4#64 + 16#64 = prevPtr + BitVec.ofNat 64 i + 20#64 from addr_add_nat_add _ 4 16] at j2
                have j3 := ptsTo_join_at (prevPtr + BitVec.ofNat 64 i) ((self0.data.drop i).take 4) ((self0.data.drop i).drop 4) 4 (by simp; omega) (by simp; omega)
                rw [List.take_append_drop] at j3
                have j4 := ptsTo_join_at prevPtr (self0.data.take i) (self0.data.drop i) i (by simp; omega) (by simp; omega)
                rw [List.take_append_drop] at j4
                refine Entails.trans ?_ j4; refine Entails.trans ?_ (AtomSep.sepConj_mono Entails.rfl j3)
                refine Entails.trans ?_ (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl j2))
                refine Entails.trans ?_ (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl j1))); sep_perm
              ir_branch hcs42
              · ir_sep_rw [show ptsTo outBufPtr .full (leBytes128 (word128OfBytesLE (List.take 16 ((self0.data.drop i).drop 4)) 0)) = ptsTo outBufPtr .full (outKey.take 16) by rw [hk0, leBytes128_take16 houtKey_len],
                  show ptsTo (outBufPtr + 16#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (((self0.data.drop i).drop 4).drop 16)) 0)) = ptsTo (outBufPtr + 16#64) .full (outKey.drop 16) by rw [hk1, leBytes128_drop16 houtKey_len],
                  ptsTo_join_at outBufPtr (outKey.take 16) (outKey.drop 16) 16 (by simp [houtKey_len]) (by simp [houtKey_len])]
                rw [List.take_append_drop]; ir_sep_rw [hrejoin_self0]
                have hge := sub_c_true hcs42
                rw [show (36#64 : BitVec 64) = BitVec.ofNat 64 36 from rfl, ofNat64_add_eq (by omega), BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen_lt64, Nat.mod_eq_of_lt (by omega)] at hge
                have hi_eq : i = newEnd := by omega
                have hrem_d : (self0.remove i params).data = self0.data.take i := by unfold KeyHistory.remove; simp [KeyHistory.KEY_SIZE, show ¬ i + 36 < self0.data.length by omega]
                ir_sep_rw [ptsTo_split_at prevPtr self0.data i (by omega) (by omega)]
                ir_sep_apply (uninit_of_ptsTo (p := prevPtr + BitVec.ofNat 64 i) (bs := self0.data.drop i) (n := 36) (by rw [List.length_drop]; omega))
                ir_sep_rw [show ptsToUninit (prevPtr + BitVec.ofNat 64 self0.data.length) (capP - self0.data.length) = ptsToUninit (prevPtr + BitVec.ofNat 64 i + 36#64) (capP - self0.data.length) by
                    rw [show self0.data.length = i + 36 by omega, ← addr_add_nat_add, show BitVec.ofNat 64 36 = 36#64 from rfl],
                  uninit_join2 (prevPtr + BitVec.ofNat 64 i) 36 (capP - self0.data.length) (add_ofNat_bound (n1 := i) (n2 := 36 + (capP - self0.data.length)) (by omega))]
                rw [← hrem_d, show 36 + (capP - self0.data.length) = capP - newEnd by omega]
                ir_sep_rw [show ptsToUninit (prevPtr + BitVec.ofNat 64 i) (capP - newEnd) = ptsToUninit (prevPtr + BitVec.ofNat 64 newEnd) (capP - newEnd) by rw [hi_eq]]
                conv => arg 6; rw [hi_eq]
                exact IRReaches.conseq (by sep_perm) (hfin (by rw [hrem_d, List.length_take_of_le (by omega)]; omega))
              · ir_sep_rw [show ptsTo outBufPtr .full (leBytes128 (word128OfBytesLE (List.take 16 ((self0.data.drop i).drop 4)) 0)) = ptsTo outBufPtr .full (outKey.take 16) by rw [hk0, leBytes128_take16 houtKey_len],
                  show ptsTo (outBufPtr + 16#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (((self0.data.drop i).drop 4).drop 16)) 0)) = ptsTo (outBufPtr + 16#64) .full (outKey.drop 16) by rw [hk1, leBytes128_drop16 houtKey_len],
                  ptsTo_join_at outBufPtr (outKey.take 16) (outKey.drop 16) 16 (by simp [houtKey_len]) (by simp [houtKey_len])]
                rw [List.take_append_drop]; ir_sep_rw [hrejoin_self0]
                have hlt42 := sub_c_false hcs42
                rw [show (36#64 : BitVec 64) = BitVec.ofNat 64 36 from rfl, ofNat64_add_eq (by omega), ofNat64_lt_iff (by omega) hlen_lt64] at hlt42
                have hnewEnd_bv : BitVec.ofNat 64 self0.data.length - 36#64 = BitVec.ofNat 64 newEnd := ChainRecvKeyReserve.ofNat64_sub (by omega) hlen_lt64
                ir_sep_rw [ptsTo_split_at prevPtr self0.data newEnd (by omega) (by omega),
                  ptsTo_split_at (prevPtr + BitVec.ofNat 64 newEnd) (self0.data.drop newEnd) 32 (by simp; omega) (by simp; omega)]
                ir_enter; rw [hnewEnd_bv, hpi_bv]; ir_steps
                ir_sep_rw [ptsTo_join_at (prevPtr + BitVec.ofNat 64 newEnd) ((self0.data.drop newEnd).take 32) ((self0.data.drop newEnd).drop 32) 32 (by simp; omega) (by simp; omega)]
                rw [List.take_append_drop]
                ir_sep_rw [ptsTo_join_at prevPtr (self0.data.take newEnd) (self0.data.drop newEnd) newEnd (by simp; omega) (by simp; omega)]
                rw [List.take_append_drop]
                ir_sep_rw [ptsTo_split_at prevPtr self0.data i (by omega) (by omega),
                  ptsTo_split_at (prevPtr + BitVec.ofNat 64 i) (self0.data.drop i) 32 (by simp; omega) (by simp; omega),
                  ptsTo_split_at (prevPtr + BitVec.ofNat 64 i + 32#64) ((self0.data.drop i).drop 32) 4 (by simp; omega) (by simp; omega)]
                ir_steps
                rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by rw [List.length_drop, List.length_drop]; omega), List.drop_zero,
                  List.take_of_length_le (i := 4) (by rw [List.length_drop, List.length_drop]; omega)]
                ir_sep_rw [ptsTo_rejoin_write36 prevPtr self0.data i ((self0.data.drop newEnd).take 32) ((self0.data.drop newEnd).drop 32) (by omega) (by simp; omega) (by simp; omega) (by omega)]
                rw [List.take_append_drop]
                obtain ⟨hupd_len, hupd_take⟩ := list_swap36_take_eq self0 i params (by omega)
                let upd := self0.data.take i ++ self0.data.drop newEnd ++ self0.data.drop (i + 36)
                ir_sep_rw [ptsTo_split_at prevPtr upd newEnd (by rw [hupd_len]; omega) (by rw [hupd_len]; omega)]
                rw [hupd_take]
                ir_sep_apply (uninit_of_ptsTo (p := prevPtr + BitVec.ofNat 64 newEnd) (bs := upd.drop newEnd) (n := 36) (by rw [List.length_drop, hupd_len]; omega))
                ir_sep_rw [show ptsToUninit (prevPtr + BitVec.ofNat 64 self0.data.length) (capP - self0.data.length) = ptsToUninit (prevPtr + BitVec.ofNat 64 newEnd + 36#64) (capP - self0.data.length) by
                    rw [show self0.data.length = newEnd + 36 by omega, ← addr_add_nat_add, show BitVec.ofNat 64 36 = 36#64 from rfl],
                  uninit_join2 (prevPtr + BitVec.ofNat 64 newEnd) 36 (capP - self0.data.length) (add_ofNat_bound (n1 := newEnd) (n2 := 36 + (capP - self0.data.length)) (by omega))]
                rw [show 36 + (capP - self0.data.length) = capP - newEnd by omega]
                exact IRReaches.conseq (by sep_perm) (hfin (remove_len_sub36 self0 i params (by omega)))

set_option maxHeartbeats 1200000 in
/-- Verified `AbiCallOk` contract for `chainRecvKeyAtom` (`Chain::recv_key`). -/
public theorem chain_recv_key_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaState → List (BitVec 8) → ShaState) (m : MallocngIface onExit pl)
    (sretPtr selfPtr : BitVec 64) (ch : Chain) (epoch : BitVec 64) (idx : BitVec 32)
    (physAvail slotsAvail cs hs as_ rs fs : Nat)
    (hpl : SpqrChainPlacement pl) (hctx : ctx ⊢ SpqrChainCodeCtx pl)
    (hro_cst32 : ctx ⊢ RODataAtomLoaded cst32Off0Atom pl)
    (hro_cst16_100 : ctx ⊢ RODataAtomLoaded cst16Off100Atom pl)
    (hconcat : ∀ dq0 dq1 outVecPtr slicesPtr p0 p1 bs0 bs1 pa sa,
      AbiCallOk onExit (pl.atomAddr sliceConcatAtom.id) ctx
        (sliceConcat2CallSpec m.Heap m.Block dq0 dq1 outVecPtr slicesPtr p0 p1 bs0 bs1 pa sa cs))
    (hhkdf : ∀ pa sa dqS dqK dqI sPtr kPtr iPtr oPtr salt ikm info okmLen,
      AbiCallOk onExit (pl.atomAddr hkdfToSliceAtom.id) ctx
        (hkdfToSliceCallSpec F (m.Heap pa sa) dqS dqK dqI sPtr kPtr iPtr oPtr salt ikm info okmLen hs))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocSpec m.Heap m.Block pa sa as_))
    (hrealloc : ∀ oldPtr bs oldReq pa sa,
      AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
        (rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq pa sa rs))
    (hdealloc : ∀ ptr req pa sa,
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block ptr req pa sa fs)) :
    AbiCallOk onExit (pl.atomAddr chainRecvKeyAtom.id) ctx
      (chainRecvKeySpec F m.Heap m.Block sretPtr selfPtr ch epoch idx
        physAvail slotsAvail cs hs as_ rs fs) := by
  have hcode : ctx ⊢ CodeAtomLoaded chainRecvKeyAtom pl := Entails.trans hctx (by unfold SpqrChainCodeCtx; sep_cancel)
  have hcode_res : ctx ⊢ CodeAtomLoaded spqrDoReserveAtom pl := Entails.trans hctx (by unfold SpqrChainCodeCtx; sep_cancel)
  have hcode_fg : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl := Entails.trans hctx (by unfold SpqrChainCodeCtx SpqrRawVecCodeCtx; sep_cancel)
  let mcs := 176 + cs + hs + as_ + rs + fs; let callees := recvKeyCallees F m cs hs as_ rs fs
  have hven_all : ∀ {r t},
      r ∈ chainRecvKeyAtom.relocs → (r.kind = Arm64.Obj.RelocKind.call26 ∨ r.kind = Arm64.Obj.RelocKind.jump26) → r.target = t →
      (t = .sym rustAllocSym false ∨ t = .sym rustNoAllocShimSym false ∨
       t = .atom spqrDoReserveAtom.id 0 ∨ t = .atom nextKeyInternalAtom.id 0) →
      pl.veneerAt chainRecvKeyAtom.id r.offset = none := by
    intro r t hr hk ht htok
    dsimp only [chainRecvKeyAtom, rustAllocSym, rustNoAllocShimSym, spqrDoReserveAtom, nextKeyInternalAtom] at hr ht htok
    rw [spqrChainRecvKey_relocs_eq] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact hpl.ven_recv_nki1 | exact hpl.ven_recv_reserve1 | exact hpl.ven_recv_reserve2 |
        exact hpl.ven_recv_nki2 | exact hpl.ven_recv_shim1 | exact hpl.ven_recv_alloc1 |
        exact hpl.ven_recv_shim2 | exact hpl.ven_recv_alloc2 | (subst ht; simp at hk htok)
  have hcallees : VDec.Lift.CalleeAbiEnv onExit chainRecvKeyAtom pl ctx mcs
      spqrChainRecvKeyMachCFG.symSigs callees spqrChainRecvKeyMachCFG.sretSyms := by
    refine calleeAbiEnv_ofList ?_; intro i specP hget
    match i with
    | 0 =>
      cases hget; exact calleeEntryOk_abi (symId := 0) (symName := rustAllocSym) (argCount := 2) (retCount := 1) (sretSyms := []) rfl
        (fun r hr hk ht => hven_all hr hk ht (Or.inl rfl))
        (by rintro _ ⟨pa, sa, rfl⟩; exact ⟨_, rfl, {}, by dsimp only [rdlAllocSpec, mcs]; omega, halloc pa sa⟩)
    | 1 =>
      cases hget; exact calleeEntryOk_abi (symId := 1) (symName := rustNoAllocShimSym) (argCount := 0) (retCount := 0) (sretSyms := []) rfl
        (fun r hr hk ht => hven_all hr hk ht (Or.inr (Or.inl rfl)))
        (by rintro _ rfl; exact ⟨_, rfl, {}, by dsimp only [rustNoAllocShimSpec, mcs]; omega, hshim⟩)
    | 2 =>
      cases hget; exact calleeEntryOk_abi_atom (symId := 2) (calleeId := spqrDoReserveAtom.id) (argCount := 5) (retCount := 0) (sretSyms := []) rfl
        (fun r hr hk ht => hven_all hr hk ht (Or.inr (Or.inr (Or.inl rfl))))
        (by rintro _ (⟨sp, op, pa, sa, rfl⟩ | ⟨sp, op, oc, bs, pa, sa, rfl⟩)
            · exact ⟨_, rfl, {}, by dsimp only [doReserveFreshSpec, RawVecBase.doReserveFreshUnifiedSpec, mcs]; omega,
                spqr_do_reserve_fresh_atom_ok m sp op 1 1 pa sa as_ hcode_res hcode_fg hpl.rawVec.ven_do_res_fg hpl.rawVec.ven_fg_shim hpl.rawVec.ven_fg_alloc hshim (halloc pa sa)⟩
            · exact ⟨_, rfl, {}, by dsimp only [doReserveGrowSpec, RawVecBase.doReserveGrowUnifiedSpec, mcs]; omega,
                spqr_do_reserve_grow_atom_ok m sp op 1 1 oc bs pa sa rs hcode_res hcode_fg hpl.rawVec.ven_do_res_fg hpl.rawVec.ven_fg_realloc (fun oldReq => hrealloc op bs oldReq pa sa)⟩)
    | 3 =>
      cases hget; exact calleeEntryOk_abi_atom (symId := 3) (calleeId := nextKeyInternalAtom.id) (argCount := 4) (retCount := 0) (sretSyms := []) rfl
        (fun r hr hk ht => hven_all hr hk ht (Or.inr (Or.inr (Or.inr rfl))))
        (by rintro _ ⟨op, np, cp, nxt, ctr, pa, sa, rfl⟩
            exact ⟨_, rfl, {}, by dsimp only [nextKeyInternalSpec, mcs]; omega,
              next_key_internal_atom_ok F m op np cp nxt ctr pa sa cs hs fs hpl hctx hro_cst32 hconcat hhkdf hdealloc⟩)
    | 4 => cases hget; exact calleeEntryOk_data
    | _ + 5 => cases hget
  refine liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds_ctx chainRecvKeyAtom
    spqrChainRecvKeyMachCFG spqrChainRecvKeyHints spqrChainRecvKeyIR callees _ 4 0 mcs
    hcode spqrChainRecvKey_decompiled spqrChainRecvKey_all64 rfl rfl rfl
    (by dsimp only [chainRecvKeySpec, mcs, spqrChainRecvKeyHints]; omega) {} hcallees ?_
    (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by dsimp only [mcs]; omega))
  intro ab args hab
  rcases args with _ | ⟨sretArg, _ | ⟨selfArg, _ | ⟨epArg, _ | ⟨idxArg, _ | _⟩⟩⟩⟩
  · exact IRReaches.conseq (by dsimp only [abiCallSpec, VDec.Lift.abiCallPre, VDec.Lift.packArgsAux, Option.elim]; sep_perm) (IRReaches.pure_left False.elim)
  · cases sretArg <;> exact IRReaches.conseq (by dsimp only [abiCallSpec, VDec.Lift.abiCallPre, VDec.Lift.packArgsAux, Option.elim]; sep_perm) (IRReaches.pure_left False.elim)
  · cases sretArg <;> cases selfArg <;> exact IRReaches.conseq (by dsimp only [abiCallSpec, VDec.Lift.abiCallPre, VDec.Lift.packArgsAux, Option.elim]; sep_perm) (IRReaches.pure_left False.elim)
  · cases sretArg <;> cases selfArg <;> cases epArg <;> exact IRReaches.conseq (by dsimp only [abiCallSpec, VDec.Lift.abiCallPre, VDec.Lift.packArgsAux, Option.elim]; sep_perm) (IRReaches.pure_left False.elim)
  case cons.cons.cons.cons.cons =>
    cases sretArg <;> cases selfArg <;> cases epArg <;> cases idxArg <;> exact IRReaches.conseq (by dsimp only [abiCallSpec, VDec.Lift.abiCallPre, VDec.Lift.packArgsAux, Option.elim]; sep_perm) (IRReaches.pure_left False.elim)
  cases sretArg <;> try exact IRReaches.conseq (by dsimp only [abiCallSpec, VDec.Lift.abiCallPre, VDec.Lift.packArgsAux, Option.elim]; sep_perm) (IRReaches.pure_left False.elim)
  cases selfArg <;> try exact IRReaches.conseq (by dsimp only [abiCallSpec, VDec.Lift.abiCallPre, VDec.Lift.packArgsAux, Option.elim]; sep_perm) (IRReaches.pure_left False.elim)
  cases epArg <;> try exact IRReaches.conseq (by dsimp only [abiCallSpec, VDec.Lift.abiCallPre, VDec.Lift.packArgsAux, Option.elim]; sep_perm) (IRReaches.pure_left False.elim)
  cases idxArg <;> try exact IRReaches.conseq (by dsimp only [abiCallSpec, VDec.Lift.abiCallPre, VDec.Lift.packArgsAux, Option.elim]; sep_perm) (IRReaches.pure_left False.elim)
  rename_i sretV selfV epV idx64V
  rcases hab 0 40 rfl with ⟨_, hab_bnd⟩; dsimp only [Arm64.USER_VA_LIMIT] at hab_bnd
  have hab_bnd64 : (ab 0).toNat + 40 ≤ 2 ^ 64 := by omega
  conv => arg 7; dsimp only [abiCallSpec, VDec.Lift.abiCallPre, VDec.Lift.packArgsAux, Option.elim, chainRecvKeySpec, spqrChainRecvKeyIR, VDec.IR.allocasUninit]
  ir_pure_left ⟨hx0, hx1, hx2, hx3_tr, hsret_bnd, hvalid, hphys, hslots⟩
  change sretV = sretPtr at hx0; change selfV = selfPtr at hx1; change epV = epoch at hx2; change idx64V.truncate 32 = idx at hx3_tr
  subst sretV selfV epV
  let tailPost := abiCallPost (chainRecvKeySpec F m.Heap m.Block sretPtr selfPtr ch epoch idx physAvail slotsAvail cs hs as_ rs fs) [.i64 sretPtr, .i64 selfPtr, .i64 epoch, .i64 idx64V] 0
  let fullPost : List Val → SepProp := fun rv => tailPost rv ∗ ptsToUninit (ab 0) 40 ∗ emp
  change IRReaches spqrChainRecvKeyIR callees ab fullPost 0 [.i64 sretPtr, .i64 selfPtr, .i64 epoch, .i64 idx64V] _ tailPost
  have hB4 : (epoch == 0#64 && idx == 0#32) = false →
      IRReaches spqrChainRecvKeyIR callees ab fullPost 4 [.i64 selfPtr, .i64 epoch, .i64 sretPtr, .i64 (BitVec.zeroExtend 64 idx)]
        (ptsToUninit (ab 0) 40 ∗ ChainOwn m.Block selfPtr .full ch ∗ ptsToUninit sretPtr 0x20 ∗ m.Heap physAvail slotsAvail ∗ ctx) tailPost := by
    intro hne0
    conv => arg 7; dsimp only [ChainOwn]
    ir_exists padSelf; ir_pure_left ⟨hself_bnd, hpadSelf⟩
    rw [vecDequeChainEpochOwn_eq_exists_cap]; ir_exists cap
    rw [vecDequeWithCap_eq_exists_at]; ir_exists head; ir_exists bufPtr
    obtain ⟨Body, hBody_eq, hvd_eq, hvd_pack⟩ := unpack_vecDequeAt m.Block selfPtr bufPtr cap head ch.links
    rw [hvd_eq]; ir_pure_left ⟨hhdr_bnd, hlen_le, hcap_lt63, hhd0, hhd_pos, hbuf_ne, hbuf_al, hbuf_bnd⟩
    have hpack_chain : (ptsToU64 selfPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (selfPtr + 8#64) .full bufPtr ∗
        ptsToU64 (selfPtr + 0x10#64) .full (BitVec.ofNat 64 head) ∗ ptsToU64 (selfPtr + 0x18#64) .full (BitVec.ofNat 64 ch.links.length) ∗
        Body ∗ SpqrByteVecOwn m.Block (selfPtr + 0x20#64) .full ch.nextRoot ∗ ptsToU64 (selfPtr + 0x38#64) .full ch.currentEpoch ∗
        ptsToU64 (selfPtr + 0x40#64) .full ch.sendEpoch ∗ ptsToU32 (selfPtr + 0x48#64) .full ch.params.maxJump ∗
        ptsToU32 (selfPtr + 0x4c#64) .full ch.params.maxOooKeys ∗ ptsToU32 (selfPtr + 0x50#64) .full ch.dir.toI32 ∗
        ptsTo (selfPtr + 0x54#64) .full padSelf) ⊢ ChainOwn m.Block selfPtr .full ch := by
      unfold ChainOwn; refine Entails.trans ?_ (sepExists_intro _ padSelf)
      refine Entails.trans ?_ (pure_sepConj_intro_left ⟨hself_bnd, hpadSelf⟩ Entails.rfl)
      refine Entails.trans ?_ (AtomSep.sepConj_mono (pack_vecDequeOwn_of_at m.Block selfPtr bufPtr cap head ch.links) Entails.rfl)
      refine Entails.trans ?_ (AtomSep.sepConj_mono (hvd_pack ⟨hhdr_bnd, hlen_le, hcap_lt63, hhd0, hhd_pos, hbuf_ne, hbuf_al, hbuf_bnd⟩) Entails.rfl); sep_perm
    have hB12 : ch.epochIdx epoch = .error (.epochOutOfRange epoch) →
        IRReaches spqrChainRecvKeyIR callees ab fullPost 12 [.i64 sretPtr, .i64 epoch]
          (ptsToUninit (ab 0) 40 ∗ ChainOwn m.Block selfPtr .full ch ∗ ptsToUninit sretPtr 0x20 ∗ m.Heap physAvail slotsAvail ∗ ctx) tailPost := by
      intro herr_ep; ir_enter; ir_sep_rw [sret_split_oor sretPtr]; ir_steps
      ir_materialize_uninit (sretPtr + 9#64), p7, hp7; ir_materialize_uninit (sretPtr + 0x18#64), p8, hp8
      ir_enter; ir_steps; ir_enter
      have hexc : chainRecvKeyExcept F ch epoch idx = .error (.epochOutOfRange epoch) := by unfold chainRecvKeyExcept Chain.recvKey; simp [hne0, herr_ep, ChainResult.ofError, Bind.bind, Except.bind]
      dsimp only [fullPost, tailPost, abiCallPost, chainRecvKeySpec]
      rw [hexc, show chainRecvKeyPhysCost ch epoch idx = 0 by simp [chainRecvKeyPhysCost, hne0, herr_ep],
        show chainRecvKeySlotsCost ch epoch idx = 0 by simp [chainRecvKeySlotsCost, hne0, herr_ep], Nat.sub_zero, Nat.sub_zero]; dsimp only
      refine Entails.trans ?_ (AtomSep.sepConj_mono (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono (pack_recvKey_err_oor m.Block sretPtr epoch p7 p8 hsret_bnd hp7 hp8) Entails.rfl)) Entails.rfl); sep_cancel
    ir_enter; ir_steps
    ir_branch hcc4
    · have hgt := sub_not_c_true hcc4; ir_sep_rw [hpack_chain]
      exact IRReaches.conseq (by sep_perm) (hB12 (by unfold Chain.epochIdx; simp [show epoch > ch.currentEpoch from hgt]))
    · have hle_ep := sub_not_c_false hcc4; ir_enter; ir_steps
      ir_branch hcs5
      · have hge := sub_c_true hcs5; rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hge
        ir_sep_rw [hpack_chain]
        exact IRReaches.conseq (by sep_perm) (hB12 (by unfold Chain.epochIdx; simp only [show ¬ (epoch > ch.currentEpoch) by bv_omega, show (ch.currentEpoch - epoch).toNat ≥ ch.links.length from hge, ↓reduceIte]))
      · have hlt_len := sub_c_false hcs5; rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hlt_len
        have hback_lt : (ch.currentEpoch - epoch) < BitVec.ofNat 64 ch.links.length := by rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hlt_len
        let epochIndex := ch.links.length - 1 - (ch.currentEpoch - epoch).toNat
        have hepoch_ok : ch.epochIdx epoch = .ok epochIndex := by
          unfold Chain.epochIdx; simp only [show ¬ (epoch > ch.currentEpoch) by bv_omega, show ¬ ((ch.currentEpoch - epoch).toNat ≥ ch.links.length) by omega, ↓reduceIte, epochIndex]
        have hidx_lt : epochIndex < ch.links.length := by omega
        let targetLink := ch.links[epochIndex]'hidx_lt
        have hlink_ok : ch.links[epochIndex]? = some targetLink := List.getElem?_eq_getElem hidx_lt
        ir_enter
        ir_branch hcc6
        · exfalso; rw [add64_orn_c_true hback_lt] at hcc6; cases hcc6
        · rw [mvn_add_epochIdx hle_ep hlt_len (by omega)]
          let elemIdx := if head + epochIndex < cap then head + epochIndex else head + epochIndex - cap
          let linkPtr := bufPtr + BitVec.ofNat 64 (elemIdx * 112)
          obtain ⟨helem_lt, Rfocus, hfocus, hrep_focus⟩ :=
            vecDequeAt_focus_nth m.Block selfPtr bufPtr cap head epochIndex ch.links hhdr_bnd hlen_le hcap_lt63 (hhd_pos (by omega)) hbuf_ne hbuf_al hbuf_bnd hlink_ok
          have hlink_bnd : linkPtr.toNat + 0x70 ≤ 2 ^ 64 := add_ofNat_bound (n1 := elemIdx * 112) (n2 := 112) (by omega)
          rw [hBody_eq]; conv => arg 7; dsimp only [VecDequeBody]
          ir_sep_rw [hfocus]
          have hunpack_ce : ChainEpochOwn m.Block linkPtr .full targetLink =
              (⌜linkPtr.toNat + 0x70 ≤ 2 ^ 64⌝ ∗ ChainEpochDirOwn m.Block linkPtr .full targetLink.send ∗
                (∃ₛ padR : List (BitVec 8), ⌜(linkPtr + 0x38#64).toNat + 0x38 ≤ 2 ^ 64 ∧ padR.length = 4⌝ ∗
                  SpqrByteVecOwn m.Block (linkPtr + 0x38#64) .full targetLink.recv.next ∗
                  SpqrByteVecOwn m.Block (linkPtr + 0x38#64 + 0x18#64) .full targetLink.recv.prev.data ∗
                  ptsToU32 (linkPtr + 0x38#64 + 0x30#64) .full targetLink.recv.ctr ∗ ptsTo (linkPtr + 0x38#64 + 0x34#64) .full padR)) := rfl
          rw [hunpack_ce]; ir_pure_left _; ir_exists padR; ir_pure_left ⟨hlink38_bnd, hpadR⟩
          rw [show linkPtr + 0x38#64 + 0x18#64 = linkPtr + 0x50#64 from addr_add_nat_add linkPtr 0x38 0x18,
            show linkPtr + 0x38#64 + 0x30#64 = linkPtr + 0x68#64 from addr_add_nat_add linkPtr 0x38 0x30,
            show linkPtr + 0x38#64 + 0x34#64 = linkPtr + 0x6c#64 from addr_add_nat_add linkPtr 0x38 0x34]
          have hunpack_prev : SpqrByteVecOwn m.Block (linkPtr + 0x50#64) .full targetLink.recv.prev.data =
              (∃ₛ capP : Nat, ∃ₛ prevPtr : BitVec 64,
                ⌜(linkPtr + 0x50#64).toNat + 24 ≤ 2 ^ 64 ∧ targetLink.recv.prev.data.length ≤ capP ∧ capP < 2 ^ 63 ∧ prevPtr ≠ 0#64 ∧ prevPtr.toNat + capP ≤ 2 ^ 64⌝ ∗
                ptsToU64 (linkPtr + 0x50#64) .full (BitVec.ofNat 64 capP) ∗ ptsToU64 (linkPtr + 0x50#64 + 8#64) .full prevPtr ∗
                ptsToU64 (linkPtr + 0x50#64 + 16#64) .full (BitVec.ofNat 64 targetLink.recv.prev.data.length) ∗
                PrevBufOwn m.Block capP prevPtr targetLink.recv.prev.data) := by
            unfold SpqrByteVecOwn PrevBufOwn; simp only [↓reduceIte]
          rw [hunpack_prev]; ir_exists capP; ir_exists prevPtr; ir_pure_left ⟨hprev_hdr_bnd, hprev_le, hcapP_lt63, hprev_ne, hprev_bnd⟩
          rw [show linkPtr + 0x50#64 + 8#64 = linkPtr + 0x58#64 from addr_add_nat_add linkPtr 0x50 8,
            show linkPtr + 0x50#64 + 16#64 = linkPtr + 0x60#64 from addr_add_nat_add linkPtr 0x50 16]
          ir_sep_rw [show ptsToU64 (selfPtr + 0x10#64) .full (BitVec.ofNat 64 head) = ptsToU64 (selfPtr + 8#64 + 8#64) .full (BitVec.ofNat 64 head) by rw [addr_add_nat_add],
            ptsToU64_pair_join (selfPtr + 8#64) bufPtr (BitVec.ofNat 64 head)]
          have hlink_madd : bufPtr + ((BitVec.ofNat 64 head + BitVec.ofNat 64 epochIndex) -
              if ConditionHolds CondCode.CC (AtomSep.subPState (BitVec.ofNat 64 head + BitVec.ofNat 64 epochIndex) (BitVec.ofNat 64 cap))
              then 0#64 else BitVec.ofNat 64 cap) * BitVec.zeroExtend 64 (0x70#32 : BitVec 32) = linkPtr := by
            obtain ⟨_, hm⟩ := csel_slotIdx_madd (bufPtr := bufPtr) (len := epochIndex) (hhd_pos (by omega)) (by omega) hcap_lt63
            rw [AtomSep.conditionHolds_CC_subPState]
            change bufPtr + (_ - (if _ = true then _ else _)) * 112#64 = _
            rw [show ∀ (b : Bool) (x y : BitVec 64), (if b = true then x else y) = cond b x y by intro b x y; cases b <;> rfl]
            exact hm
          let ChainRest : SepProp :=
            ptsToU64 selfPtr .full (BitVec.ofNat 64 cap) ∗ ptsTo (selfPtr + 8#64) .full (leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 head)) ∗
            ptsToU64 (selfPtr + 0x18#64) .full (BitVec.ofNat 64 ch.links.length) ∗ Rfocus ∗ ChainEpochDirOwn m.Block linkPtr .full targetLink.send ∗
            ptsTo (linkPtr + 0x6c#64) .full padR ∗ SpqrByteVecOwn m.Block (selfPtr + 0x20#64) .full ch.nextRoot ∗
            ptsToU64 (selfPtr + 0x38#64) .full ch.currentEpoch ∗ ptsToU64 (selfPtr + 0x40#64) .full ch.sendEpoch ∗
            ptsToU32 (selfPtr + 0x48#64) .full ch.params.maxJump ∗ ptsToU32 (selfPtr + 0x4c#64) .full ch.params.maxOooKeys ∗
            ptsToU32 (selfPtr + 0x50#64) .full ch.dir.toI32 ∗ ptsTo (selfPtr + 0x54#64) .full padSelf
          have hrepack : ∀ (newNext : List (BitVec 8)) (newPrev : KeyHistory) (newCtr : BitVec 32) (capP' : Nat) (prevPtr' : BitVec 64),
              newPrev.data.length ≤ capP' → capP' < 2 ^ 63 → prevPtr' ≠ 0#64 → prevPtr'.toNat + capP' ≤ 2 ^ 64 →
              (ChainRest ∗ SpqrByteVecOwn m.Block (linkPtr + 0x38#64) .full newNext ∗
                ptsToU64 (linkPtr + 0x50#64) .full (BitVec.ofNat 64 capP') ∗ ptsToU64 (linkPtr + 0x58#64) .full prevPtr' ∗
                ptsToU64 (linkPtr + 0x60#64) .full (BitVec.ofNat 64 newPrev.data.length) ∗ ptsToU32 (linkPtr + 0x68#64) .full newCtr ∗
                PrevBufOwn m.Block capP' prevPtr' newPrev.data) ⊢
                ChainOwn m.Block selfPtr .full { ch with links := ch.links.set epochIndex { targetLink with recv := { next := newNext, prev := newPrev, ctr := newCtr } } } := by
            intro newNext newPrev newCtr capP' prevPtr' hpl' hc' hpne' hpb'
            have hp1 : (ptsToU64 (linkPtr + 0x50#64) .full (BitVec.ofNat 64 capP') ∗ ptsToU64 (linkPtr + 0x58#64) .full prevPtr' ∗
                ptsToU64 (linkPtr + 0x60#64) .full (BitVec.ofNat 64 newPrev.data.length) ∗ PrevBufOwn m.Block capP' prevPtr' newPrev.data) ⊢
                SpqrByteVecOwn m.Block (linkPtr + 0x50#64) .full newPrev.data := by
              unfold SpqrByteVecOwn; refine Entails.trans ?_ (sepExists_intro _ capP'); refine Entails.trans ?_ (sepExists_intro _ prevPtr')
              refine Entails.trans ?_ (pure_sepConj_intro_left ⟨hprev_hdr_bnd, hpl', hc', hpne', hpb'⟩ Entails.rfl)
              rw [show linkPtr + 0x50#64 + 8#64 = linkPtr + 0x58#64 from addr_add_nat_add linkPtr 0x50 8,
                show linkPtr + 0x50#64 + 16#64 = linkPtr + 0x60#64 from addr_add_nat_add linkPtr 0x50 16]
              dsimp only [PrevBufOwn]; simp only [↓reduceIte]; sep_perm
            have hp2 : (SpqrByteVecOwn m.Block (linkPtr + 0x38#64) .full newNext ∗ SpqrByteVecOwn m.Block (linkPtr + 0x50#64) .full newPrev.data ∗
                ptsToU32 (linkPtr + 0x68#64) .full newCtr ∗ ptsTo (linkPtr + 0x6c#64) .full padR) ⊢
                ChainEpochDirOwn m.Block (linkPtr + 0x38#64) .full { next := newNext, prev := newPrev, ctr := newCtr } := by
              unfold ChainEpochDirOwn; refine Entails.trans ?_ (sepExists_intro _ padR)
              rw [show linkPtr + 0x38#64 + 0x18#64 = linkPtr + 0x50#64 from addr_add_nat_add linkPtr 0x38 0x18,
                show linkPtr + 0x38#64 + 0x30#64 = linkPtr + 0x68#64 from addr_add_nat_add linkPtr 0x38 0x30,
                show linkPtr + 0x38#64 + 0x34#64 = linkPtr + 0x6c#64 from addr_add_nat_add linkPtr 0x38 0x34]
              exact Entails.trans (by sep_perm) (pure_sepConj_intro_left ⟨hlink38_bnd, hpadR⟩ Entails.rfl)
            have hp3 : (ChainEpochDirOwn m.Block linkPtr .full targetLink.send ∗
                ChainEpochDirOwn m.Block (linkPtr + 0x38#64) .full { next := newNext, prev := newPrev, ctr := newCtr }) ⊢
                ChainEpochOwn m.Block linkPtr .full { targetLink with recv := { next := newNext, prev := newPrev, ctr := newCtr } } := by
              unfold ChainEpochOwn; exact Entails.trans (by sep_perm) (pure_sepConj_intro_left hlink_bnd Entails.rfl)
            dsimp only [ChainRest]; unfold ChainOwn; refine Entails.trans ?_ (sepExists_intro _ padSelf)
            refine Entails.trans ?_ (pure_sepConj_intro_left ⟨hself_bnd, hpadSelf⟩ Entails.rfl)
            refine Entails.trans ?_ (AtomSep.sepConj_mono (pack_vecDequeOwn_of_at m.Block selfPtr bufPtr cap head _) Entails.rfl)
            refine Entails.trans ?_ (AtomSep.sepConj_mono (hrep_focus _) Entails.rfl)
            rw [ptsTo_append (by simp), show (leBytes64 bufPtr).length = 8 by simp, show selfPtr + 8#64 + 8#64 = selfPtr + 0x10#64 from addr_add_nat_add selfPtr 8 8]
            refine Entails.trans (Entails.trans (by sep_perm) (AtomSep.sepConj_mono hp1 Entails.rfl)) ?_
            refine Entails.trans (Entails.trans (by sep_perm) (AtomSep.sepConj_mono hp2 Entails.rfl)) ?_
            refine Entails.trans (Entails.trans (by sep_perm) (AtomSep.sepConj_mono hp3 Entails.rfl)) (by sep_perm)
          ir_enter; ir_steps; rw [word64_pair_fst, word64_pair_snd, hlink_madd]; ir_steps
          rw [tr32_ze64, vdec_ord_cmp_eq]
          have hB48 : ∀ (err : Error) (tag : BitVec 8) (tagW : BitVec 32),
              ((err = .keyTrimmed idx ∧ tag = 10#8 ∧ tagW = 10#32) ∨ (err = .keyAlreadyRequested idx ∧ tag = 11#8 ∧ tagW = 11#32)) →
              chainRecvKeyExcept F ch epoch idx = .error err →
              IRReaches spqrChainRecvKeyIR callees ab fullPost 48 [.i64 sretPtr, .i64 (BitVec.zeroExtend 64 idx), .i64 (BitVec.zeroExtend 64 tagW)]
                (ptsToUninit (ab 0) 40 ∗ ChainOwn m.Block selfPtr .full ch ∗ ptsToUninit sretPtr 0x20 ∗ m.Heap physAvail slotsAvail ∗ ctx) tailPost := by
            intro err tag tagW htag hexc; ir_enter; ir_sep_rw [sret_split_u32_err sretPtr]
            ir_steps; ir_materialize_uninit (sretPtr + 9#64), p3, hp3; ir_materialize_uninit (sretPtr + 0x10#64), p16, hp16
            ir_enter; ir_steps; ir_enter
            have htb : (BitVec.zeroExtend 64 tagW).truncate 8 = tag := by rcases htag with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> rfl
            have hto : (err = .keyTrimmed idx ∧ tag = 10#8) ∨ (err = .keyAlreadyRequested idx ∧ tag = 11#8) := by
              rcases htag with ⟨a, b, _⟩ | ⟨a, b, _⟩; exact Or.inl ⟨a, b⟩; exact Or.inr ⟨a, b⟩
            dsimp only [fullPost, tailPost, abiCallPost, chainRecvKeySpec]; rw [hexc, tr32_ze64, htb]; dsimp only
            refine Entails.trans ?_ (AtomSep.sepConj_mono (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono
              (pack_recvKey_err_u32 m.Block sretPtr err tag idx p3 p16 hsret_bnd hto hp3 hp16) (m.Heap_mono (Nat.sub_le _ _) (Nat.sub_le _ _)))) Entails.rfl); sep_cancel
          ir_branch heq7
          · have heq_ctr : idx = targetLink.recv.ctr := by
              by_cases h1 : targetLink.recv.ctr = idx
              · exact h1.symm
              · by_cases h2 : targetLink.recv.ctr < idx <;> simp [h1, h2] at heq7
            ir_enter
            have hpk0 := hrepack targetLink.recv.next targetLink.recv.prev targetLink.recv.ctr capP prevPtr hprev_le hcapP_lt63 hprev_ne hprev_bnd
            rw [chain_set_self_eq hlink_ok] at hpk0
            exact IRReaches.conseq (Entails.trans (Entails.trans (by dsimp only [ChainRest]; sep_perm) (AtomSep.sepConj_mono hpk0 Entails.rfl)) (by sep_perm))
              (hB48 (.keyAlreadyRequested idx) 11#8 11#32 (Or.inr ⟨rfl, rfl, rfl⟩)
                (by subst heq_ctr; unfold chainRecvKeyExcept Chain.recvKey ChainEpochDirection.key; simp [hne0, hepoch_ok, hlink_ok, ChainResult.ofError, Bind.bind, Except.bind]))
          · have hne_ctr : idx ≠ targetLink.recv.ctr := by intro h; subst h; simp at heq7
            ir_enter; ir_steps; rw [tr32_ze64]
            ir_branch hne8
            · have hlt_ctr : idx < targetLink.recv.ctr := by
                by_contra hge; simp [Ne.symm hne_ctr, show targetLink.recv.ctr < idx by bv_omega] at hne8
              obtain ⟨hprev36, hno_ovf_lt, _⟩ := recv_lt_extract hne0 hepoch_ok hlink_ok hlt_ctr hvalid.1
              ir_enter; ir_sep_rw [uninit_split2 (ab 0) 8 32 (by omega)]; ir_steps
              ir_branch hne15
              · exfalso; rw [vdec_div36_eq (n := targetLink.recv.prev.data.length) (by omega), show targetLink.recv.prev.data.length / 36 * 36 = targetLink.recv.prev.data.length by omega] at hne15; simp at hne15
              · ir_sep_apply (show ∀ v : BitVec 64, ptsToU64 (ab 0) .full v ⊢ |==> ptsToUninit (ab 0) 8 from fun v => uninit_of_ptsTo (p := ab 0) (bs := leBytes64 v) (n := 8) rfl)
                ir_sep_rw [uninit_join2 (ab 0) 8 32 (by omega)]
                ir_enter; rw [tr32_ze64, tr32_ze64, vdec_csel_maxOoo_eq]
                ir_branch hcs16
                · exfalso; rw [add32_c_eq, decide_eq_true_iff] at hcs16; omega
                · ir_enter; rw [tr32_ze64, tr32_ze64]
                  ir_branch hcs17
                  · have hge_oo := sub_c_true hcs17; have htoo_f : ¬ (idx + ch.params.maxOooKeysOrDefault < targetLink.recv.ctr) := by bv_omega
                    have hcostP : chainRecvKeyPhysCost ch epoch idx = mallocPhysCost 32 := by simp [chainRecvKeyPhysCost, hne0, hepoch_ok, hlink_ok, hlt_ctr]
                    have hcostS : chainRecvKeySlotsCost ch epoch idx = mallocSlotsCost 32 := by simp [chainRecvKeySlotsCost, hne0, hepoch_ok, hlink_ok, hlt_ctr]
                    have hget_eq : targetLink.recv.prev.get idx targetLink.recv.ctr ch.params = targetLink.recv.prev.getLoop idx (toBEBytes 4 idx) ch.params 0 := by
                      unfold KeyHistory.get KeyHistory.KEY_SIZE
                      simp [hprev36, show ¬ (4294967296 ≤ idx.toNat + ch.params.maxOooKeysOrDefault.toNat) by omega, htoo_f]
                    ir_enter; ir_steps
                    rw [tr32_ze64, vdec_div36_eq (n := targetLink.recv.prev.data.length) (by omega),
                      show targetLink.recv.prev.data.length / 36 * 36 = targetLink.recv.prev.data.length by omega,
                      show BitVec.truncate 32 (Arm64.rev32_64 (BitVec.zeroExtend 64 idx)) = rev32U32 idx from rfl,
                      show (0xffffffffffffffdc#64 : BitVec 64) = BitVec.ofNat 64 0 - 36#64 from rfl,
                      show prevPtr - 36#64 = prevPtr + BitVec.ofNat 64 0 - 36#64 by simp]
                    exact IRReaches.conseq (by sep_perm)
                      (vdec_get_loop_ok (cs := cs) (hs := hs) (as_ := as_) (rs := rs) (fs := fs)
                        F m ab fullPost tailPost sretPtr linkPtr prevPtr capP physAvail slotsAvail idx ch.params targetLink.recv.prev (targetLink.recv.prev.getLoop idx (toBEBytes 4 idx) ch.params 0) _ hsret_bnd hcapP_lt63 hprev_bnd (by omega) (by omega)
                        (fun self' key hok => by
                          have hexc : chainRecvKeyExcept F ch epoch idx = .ok ({ ch with links := ch.links.set epochIndex { targetLink with recv := { targetLink.recv with prev := self' } } }, key) := by
                            unfold chainRecvKeyExcept Chain.recvKey ChainEpochDirection.key
                            simp [hne0, Bool.false_eq_true, hepoch_ok, hlink_ok, hlt_ctr, hget_eq, hok, ChainResult.ofError, Bind.bind, Except.bind, Pure.pure, Except.pure]
                          have hpk := hrepack targetLink.recv.next self' targetLink.recv.ctr capP prevPtr (Nat.le_trans (getLoop_len_le hok) hprev_le) hcapP_lt63 hprev_ne hprev_bnd
                          dsimp only [ChainRest] at hpk; dsimp only [fullPost, tailPost, abiCallPost, chainRecvKeySpec]; rw [hexc, hcostP, hcostS]; dsimp only
                          refine Entails.trans ?_ (AtomSep.sepConj_mono (AtomSep.sepConj_mono hpk Entails.rfl) Entails.rfl); sep_cancel)
                        (fun herr => by
                          have hexc : chainRecvKeyExcept F ch epoch idx = .error (.keyAlreadyRequested idx) := by
                            unfold chainRecvKeyExcept Chain.recvKey ChainEpochDirection.key
                            simp [hne0, Bool.false_eq_true, hepoch_ok, hlink_ok, hlt_ctr, hget_eq, herr, ChainResult.ofError, Bind.bind, Except.bind]
                          have hpk := hrepack targetLink.recv.next targetLink.recv.prev targetLink.recv.ctr capP prevPtr hprev_le hcapP_lt63 hprev_ne hprev_bnd
                          rw [chain_set_self_eq hlink_ok] at hpk; dsimp only [ChainRest] at hpk; dsimp only [fullPost, tailPost, abiCallPost, chainRecvKeySpec]; rw [hexc, hcostP, hcostS]; dsimp only
                          refine Entails.trans ?_ (AtomSep.sepConj_mono (AtomSep.sepConj_mono hpk (AtomSep.sepConj_mono Entails.rfl (m.Heap_mono (Nat.sub_le _ _) (Nat.sub_le _ _)))) Entails.rfl); sep_cancel)
                        (targetLink.recv.prev.data.length / 36) 0 (by omega) (by omega) hprev36 hprev_le rfl)
                  · have hlt_oo := sub_c_false hcs17; have htoo : idx + ch.params.maxOooKeysOrDefault < targetLink.recv.ctr := by bv_omega
                    ir_enter
                    have hpk0 := hrepack targetLink.recv.next targetLink.recv.prev targetLink.recv.ctr capP prevPtr hprev_le hcapP_lt63 hprev_ne hprev_bnd
                    rw [chain_set_self_eq hlink_ok] at hpk0
                    exact IRReaches.conseq (Entails.trans (Entails.trans (by dsimp only [ChainRest]; sep_perm) (AtomSep.sepConj_mono hpk0 Entails.rfl)) (by sep_perm))
                      (hB48 (.keyTrimmed idx) 10#8 10#32 (Or.inl ⟨rfl, rfl, rfl⟩)
                        (by unfold chainRecvKeyExcept Chain.recvKey ChainEpochDirection.key KeyHistory.get KeyHistory.KEY_SIZE
                            simp [hne0, Bool.false_eq_true, hepoch_ok, hlink_ok, hlt_ctr, hprev36, htoo, show ¬ (4294967296 ≤ idx.toNat + ch.params.maxOooKeysOrDefault.toNat) by omega, ChainResult.ofError, Bind.bind, Except.bind]))
            · have hgt_ctr : targetLink.recv.ctr < idx := by
                by_contra hle; simp [Ne.symm hne_ctr, hle] at hne8
              have hlt_false : ¬ (idx < targetLink.recv.ctr) := by bv_omega
              have heq_false : (idx == targetLink.recv.ctr) = false := beq_false_of_ne hne_ctr
              ir_enter; rw [tr32_ze64, tr32_ze64]
              ir_branch hcc9
              · exfalso; have := sub_not_c_true hcc9; bv_omega
              · ir_enter; ir_steps; rw [tr32_ze64, vdec_csel_maxJump_eq]
                ir_branch hls10
                · have hnjump : ¬ (idx - targetLink.recv.ctr > ch.params.maxJumpOrDefault) := by have := sub_ls_true hls10; bv_omega
                  obtain ⟨hno_ovf_gt, self1, prevGc, next', outKey, ctr', hnext0_len, hloop_ok, hgc_ok, _, hbridge_ok⟩ :=
                    recv_gt_extract hne0 hepoch_ok hlink_ok hgt_ctr hnjump hvalid.1
                  have hmaxCap_le : recvMaxCap targetLink idx ≤ MAX_MALLOC_REQ := hvalid.2 epochIndex targetLink hepoch_ok hlink_ok
                  have hctr_lt_idx : targetLink.recv.ctr.toNat < idx.toNat := BitVec.lt_def.mp hgt_ctr
                  let steps := idx.toNat - targetLink.recv.ctr.toNat - 1
                  let maxBase := targetLink.recv.prev.data.length + 36 * (idx.toNat - targetLink.recv.ctr.toNat)
                  let maxCap := recvMaxCap targetLink idx
                  have hcostP : chainRecvKeyPhysCost ch epoch idx = (idx.toNat - targetLink.recv.ctr.toNat) * recvStepPhys maxCap + mallocPhysCost 35 + mallocPhysCost 32 := by
                    simp [chainRecvKeyPhysCost, hne0, hepoch_ok, hlink_ok, hlt_false, heq_false, hnjump, maxCap]
                  have hcostS : chainRecvKeySlotsCost ch epoch idx = (idx.toNat - targetLink.recv.ctr.toNat) * recvStepSlots + mallocSlotsCost 35 + mallocSlotsCost 32 := by
                    simp [chainRecvKeySlotsCost, hne0, hepoch_ok, hlink_ok, hlt_false, heq_false, hnjump]
                  have hstepsP_le := Nat.mul_le_mul_right (recvStepPhys maxCap) (show steps ≤ idx.toNat - targetLink.recv.ctr.toNat by omega)
                  have hstepsS_le := Nat.mul_le_mul_right recvStepSlots (show steps ≤ idx.toNat - targetLink.recv.ctr.toNat by omega)
                  ir_enter; rw [tr32_ze64, tr32_ze64, vdec_csel_maxOoo_eq]
                  ir_branch hcs19
                  · exfalso; rw [add32_c_eq, decide_eq_true_iff] at hcs19; omega
                  · ir_enter; rw [tr32_ze64, tr32_ze64]
                    have hB22 : ∀ (self0 : ChainEpochDirection),
                        self0 = (if idx > targetLink.recv.ctr + ch.params.maxOooKeysOrDefault then { targetLink.recv with prev := targetLink.recv.prev.clear } else targetLink.recv) →
                        IRReaches spqrChainRecvKeyIR callees ab fullPost 22
                          [.i64 (BitVec.zeroExtend 64 targetLink.recv.ctr), .i64 (BitVec.zeroExtend 64 idx), .i64 (BitVec.zeroExtend 64 ch.params.maxOooKeysOrDefault),
                            .i64 linkPtr, .i64 (linkPtr + 0x68#64), .i64 sretPtr]
                          (ChainRest ∗ SpqrByteVecOwn m.Block (linkPtr + 0x38#64) .full self0.next ∗ ptsToU64 (linkPtr + 0x50#64) .full (BitVec.ofNat 64 capP) ∗
                            ptsToU64 (linkPtr + 0x58#64) .full prevPtr ∗ ptsToU64 (linkPtr + 0x60#64) .full (BitVec.ofNat 64 self0.prev.data.length) ∗
                            ptsToU32 (linkPtr + 0x68#64) .full self0.ctr ∗ PrevBufOwn m.Block capP prevPtr self0.prev.data ∗
                            ptsToUninit (ab 0) 40 ∗ ptsToUninit sretPtr 0x20 ∗ m.Heap physAvail slotsAvail ∗ ctx) tailPost := by
                      intro self0 hself0
                      have hctr0_eq : self0.ctr = targetLink.recv.ctr := by rw [hself0]; split <;> rfl
                      have hprev0_le : self0.prev.data.length ≤ targetLink.recv.prev.data.length := by rw [hself0]; split <;> simp [KeyHistory.clear]
                      ir_enter
                      ir_branch heq22
                      · exfalso; rw [tr32_ze64, add32_z_eq, add_one_32_beq_zero_false (ctr_ne_max_of_lt hctr_lt_idx)] at heq22; cases heq22
                      · ir_enter; rw [← hctr0_eq]
                        refine IRReaches.conseq (by sep_perm)
                          (vdec_advance_loop_ok (cs := cs) (hs := hs) (as_ := as_) (rs := rs) (fs := fs)
                            F m ab fullPost tailPost sretPtr linkPtr idx ch.params maxBase maxCap (physAvail - steps * recvStepPhys maxCap) (slotsAvail - steps * recvStepSlots) self1 _
                            hab_bnd64 hlink_bnd rfl hmaxCap_le
                            (fun capP' prevPtr' paEnd saEnd hn1_len hctr1_st hpl1' hc1' hpne1' hpb1' hpaE hsaE => by
                              have hctr1_ne : self1.ctr ≠ 0xffffffff#32 := ctr_ne_max_of_lt (idx := idx) (by omega)
                              have hgc_len_le : prevGc.data.length ≤ capP' := by
                                have : prevGc.data.length ≤ self1.prev.data.length := by
                                  unfold KeyHistory.gc KeyHistory.KEY_SIZE at hgc_ok; dsimp only [GE.ge] at hgc_ok
                                  split at hgc_ok
                                  · split at hgc_ok; · cases hgc_ok
                                    · exact gcLoop_len_le hgc_ok
                                  · cases hgc_ok; exact Nat.le_refl _
                                omega
                              have hpaEnd_ge : mallocPhysCost 35 + mallocPhysCost 32 ≤ paEnd := by
                                have h1 := hphys; rw [hcostP] at h1; dsimp only [maxCap, steps] at hstepsP_le hpaE h1 ⊢; omega
                              have hsaEnd_ge : mallocSlotsCost 35 + mallocSlotsCost 32 ≤ saEnd := by
                                have h1 := hslots; rw [hcostS] at h1; dsimp only [steps] at hstepsS_le hsaE h1 ⊢; omega
                              have htail_cont : IRReaches spqrChainRecvKeyIR callees ab fullPost 34 [.i64 linkPtr, .i64 (linkPtr + 0x68#64), .i64 sretPtr]
                                  (ptsToU64 (linkPtr + 0x60#64) .full (BitVec.ofNat 64 prevGc.data.length) ∗ PrevBufOwn m.Block capP' prevPtr' prevGc.data ∗ ptsToUninit (ab 0) 40 ∗
                                    (ctx ∗ SpqrByteVecOwn m.Block (linkPtr + 0x38#64) .full self1.next ∗ ptsToU32 (linkPtr + 0x68#64) .full self1.ctr ∗
                                      ptsToUninit sretPtr 0x20 ∗ m.Heap paEnd saEnd ∗ ChainRest ∗
                                      ptsToU64 (linkPtr + 0x50#64) .full (BitVec.ofNat 64 capP') ∗ ptsToU64 (linkPtr + 0x58#64) .full prevPtr')) tailPost := by
                                refine IRReaches.conseq (by sep_perm)
                                  (vdec_tail_ok (cs := cs) (hs := hs) (as_ := as_) (rs := rs) (fs := fs)
                                    F m hro_cst16_100 ab fullPost tailPost sretPtr linkPtr self1 paEnd saEnd _ hab_bnd64 hlink_bnd hsret_bnd hn1_len hctr1_ne hpaEnd_ge hsaEnd_ge ?_)
                                intro n' ok' c' hnki'
                                have hpk := hrepack n' prevGc c' capP' prevPtr' hgc_len_le hc1' hpne1' hpb1'
                                have hhm : m.Heap (paEnd - (mallocPhysCost 35 + mallocPhysCost 32)) (saEnd - (mallocSlotsCost 35 + mallocSlotsCost 32)) ⊢
                                    m.Heap (physAvail - ((idx.toNat - targetLink.recv.ctr.toNat) * recvStepPhys maxCap + mallocPhysCost 35 + mallocPhysCost 32))
                                      (slotsAvail - ((idx.toNat - targetLink.recv.ctr.toNat) * recvStepSlots + mallocSlotsCost 35 + mallocSlotsCost 32)) :=
                                  m.Heap_mono (by dsimp only [maxCap, steps] at hstepsP_le hpaE ⊢; omega) (by dsimp only [steps] at hstepsS_le hsaE ⊢; omega)
                                dsimp only [fullPost, tailPost, abiCallPost, chainRecvKeySpec]
                                rw [hbridge_ok n' ok' c' hnki', hcostP, hcostS]; dsimp only
                                refine Entails.trans ?_ (AtomSep.sepConj_mono (AtomSep.sepConj_mono hpk (AtomSep.sepConj_mono Entails.rfl hhm)) Entails.rfl); sep_cancel
                              ir_enter; ir_steps; rw [tr32_ze64, vdec_trimSize_eq]
                              have htrim_lt64 : ch.params.trimSize * 36 < 2 ^ 64 := by
                                unfold CryptoVerification.LibsignalSpqrV1.ChainParamsPB.trimSize; dsimp only; have := ch.params.maxOooKeysOrDefault.isLt; omega
                              ir_branch hcs33
                              · have hge_tr := sub_c_true hcs33
                                rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htrim_lt64, Nat.mod_eq_of_lt (by omega)] at hge_tr
                                have hgc_un := hgc_ok; unfold KeyHistory.gc KeyHistory.KEY_SIZE at hgc_un; dsimp only [GE.ge] at hgc_un
                                simp only [show ch.params.trimSize * (4 + 32) = ch.params.trimSize * 36 from rfl, hge_tr, ↓reduceIte] at hgc_un
                                have hge_oo : ch.params.maxOooKeysOrDefault ≤ self1.ctr := by by_contra hlt; simp [show self1.ctr < ch.params.maxOooKeysOrDefault by bv_omega] at hgc_un
                                simp only [show ¬ (self1.ctr < ch.params.maxOooKeysOrDefault) by bv_omega, ↓reduceIte] at hgc_un
                                have hpos_len : 0 < self1.prev.data.length := by
                                  unfold CryptoVerification.LibsignalSpqrV1.ChainParamsPB.trimSize at hge_tr; dsimp only at hge_tr; omega
                                ir_enter; rw [tr32_ze64, tr32_ze64]
                                ir_branch hcc49
                                · exfalso; have := sub_not_c_true hcc49; bv_omega
                                · ir_enter; ir_sep_rw [uninit_split2 (ab 0) 4 36 (by omega)]; ir_steps; rw [tr32_ze64]
                                  exact IRReaches.conseq (by sep_perm)
                                    (vdec_gc_loop_ok (cs := cs) (hs := hs) (as_ := as_) (rs := rs) (fs := fs)
                                      F m ab fullPost tailPost sretPtr linkPtr prevPtr' capP' ch.params (self1.ctr - ch.params.maxOooKeysOrDefault) prevGc _ hab_bnd64 hc1' hpb1' htail_cont
                                      self1.prev.data.length 0 self1.prev (by omega) hpos_len hpl1' hgc_un)
                              · have hlt_tr := sub_c_false hcs33
                                rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt htrim_lt64] at hlt_tr
                                have hgc_eq : prevGc = self1.prev := by
                                  unfold KeyHistory.gc KeyHistory.KEY_SIZE at hgc_ok; dsimp only [GE.ge] at hgc_ok
                                  simp only [show ch.params.trimSize * (4 + 32) = ch.params.trimSize * 36 from rfl, show ¬ (ch.params.trimSize * 36 ≤ self1.prev.data.length) by omega, ↓reduceIte] at hgc_ok
                                  cases hgc_ok; rfl
                                rw [hgc_eq] at htail_cont; exact IRReaches.conseq (by sep_perm) htail_cont)
                            steps capP prevPtr self0 physAvail slotsAvail (by rw [hctr0_eq]; omega) (by rw [hself0]; exact hnext0_len)
                            (by dsimp only [maxBase]; omega) (Nat.le_trans hprev0_le hprev_le) hcapP_lt63 hprev_ne hprev_bnd (by omega) (by omega) (by rw [hself0]; exact hloop_ok))
                    ir_branch hls20
                    · have hle_oo := sub_ls_true hls20
                      exact IRReaches.conseq (by dsimp only [ChainRest]; sep_perm) (hB22 targetLink.recv (by simp [show ¬ (idx > targetLink.recv.ctr + ch.params.maxOooKeysOrDefault) by bv_omega]))
                    · have hgt_oo := sub_ls_false hls20; ir_enter; ir_steps
                      by_cases hcap0 : capP = 0
                      · subst hcap0; exact IRReaches.conseq (by dsimp only [ChainRest, PrevBufOwn]; simp only [KeyHistory.clear, List.length_nil, ↓reduceIte]; sep_perm)
                          (hB22 { targetLink.recv with prev := targetLink.recv.prev.clear } (by simp [show idx > targetLink.recv.ctr + ch.params.maxOooKeysOrDefault from hgt_oo]))
                      · ir_sep_rw [show PrevBufOwn m.Block capP prevPtr targetLink.recv.prev.data =
                            (ptsTo prevPtr .full targetLink.recv.prev.data ∗ ptsToUninit (prevPtr + BitVec.ofNat 64 targetLink.recv.prev.data.length)
                              (capP - targetLink.recv.prev.data.length) ∗ m.Block prevPtr capP) by dsimp only [PrevBufOwn]; simp [hcap0]]
                        ir_sep_apply (uninit_of_ptsTo (p := prevPtr) (n := targetLink.recv.prev.data.length) rfl)
                        ir_sep_rw [uninit_join2 prevPtr targetLink.recv.prev.data.length (capP - targetLink.recv.prev.data.length) (by omega)]
                        exact IRReaches.conseq (by
                          dsimp only [ChainRest, PrevBufOwn, KeyHistory.clear]; simp only [hcap0, ↓reduceIte, List.length_nil, Nat.sub_zero, BitVec.add_zero, ptsTo_nil]
                          rw [show targetLink.recv.prev.data.length + (capP - targetLink.recv.prev.data.length) = capP by omega]; sep_perm)
                          (hB22 { targetLink.recv with prev := targetLink.recv.prev.clear } (by simp [show idx > targetLink.recv.ctr + ch.params.maxOooKeysOrDefault from hgt_oo]))
                · have hjump : idx - targetLink.recv.ctr > ch.params.maxJumpOrDefault := sub_ls_false hls10
                  ir_enter; ir_sep_rw [sret_split_jump sretPtr]; ir_steps
                  ir_materialize_uninit (sretPtr + 9#64), p3, hp3; ir_materialize_uninit (sretPtr + 0x14#64), p12, hp12
                  ir_enter; rw [tr32_ze64, tr32_ze64]
                  ir_sep_rw [show ptsToU64 (sretPtr + 12#64) .full (BitVec.zeroExtend 64 targetLink.recv.ctr ||| BitVec.zeroExtend 64 idx <<< 32) =
                      ptsTo (sretPtr + 12#64) .full (leBytes32 targetLink.recv.ctr ++ leBytes32 idx) by unfold ptsToU64; rw [leBytes64_or_shl32]]
                  have hpk0 := hrepack targetLink.recv.next targetLink.recv.prev targetLink.recv.ctr capP prevPtr hprev_le hcapP_lt63 hprev_ne hprev_bnd
                  rw [chain_set_self_eq hlink_ok] at hpk0
                  have hexc : chainRecvKeyExcept F ch epoch idx = .error (.keyJump targetLink.recv.ctr idx) := by
                    unfold chainRecvKeyExcept Chain.recvKey ChainEpochDirection.key; simp [hne0, hepoch_ok, hlink_ok, hlt_false, heq_false, hjump, ChainResult.ofError, Bind.bind, Except.bind]
                  dsimp only [fullPost, tailPost, abiCallPost, chainRecvKeySpec]
                  rw [hexc, show chainRecvKeyPhysCost ch epoch idx = 0 by simp [chainRecvKeyPhysCost, hne0, hepoch_ok, hlink_ok, hlt_false, heq_false, hjump],
                    show chainRecvKeySlotsCost ch epoch idx = 0 by simp [chainRecvKeySlotsCost, hne0, hepoch_ok, hlink_ok, hlt_false, heq_false, hjump], Nat.sub_zero, Nat.sub_zero]; dsimp only
                  refine Entails.trans (Entails.trans (by dsimp only [ChainRest]; sep_perm) (AtomSep.sepConj_mono hpk0 Entails.rfl)) ?_
                  refine Entails.trans ?_ (AtomSep.sepConj_mono (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono (pack_recvKey_err_jump m.Block sretPtr targetLink.recv.ctr idx p3 p12 hsret_bnd hp3 hp12) Entails.rfl)) Entails.rfl); sep_cancel
  ir_enter
  ir_branch hep0
  · have hne0 : (epoch == 0#64 && idx == 0#32) = false := by rw [show (epoch == 0#64) = false from by simpa using hep0]; rfl
    rw [hx3_tr]; exact IRReaches.conseq (by sep_perm) (hB4 hne0)
  · have hep_z : epoch = 0#64 := by simpa using hep0
    ir_enter
    ir_branch hidx0
    · have hidx_ne : idx ≠ 0#32 := by rw [tr32_ze64, hx3_tr] at hidx0; simpa using hidx0
      rw [hx3_tr]; exact IRReaches.conseq (by sep_perm) (hB4 (by rw [beq_false_of_ne hidx_ne, Bool.and_false]))
    · have hidx_z : idx = 0#32 := by rw [tr32_ze64, hx3_tr] at hidx0; simpa using hidx0
      ir_enter; ir_sep_rw [sret_split_8_8_16 sretPtr]; ir_steps; ir_enter; ir_steps; ir_enter
      rw [show BitVec.zeroExtend 64 (1#32 : BitVec 32) = 1#64 from rfl]
      sep_rw [ptsToU64_pair_join (sretPtr + 0x10#64) 1#64 0#64]
      dsimp only [fullPost, tailPost, abiCallPost, chainRecvKeySpec]
      rw [show chainRecvKeyExcept F ch epoch idx = .ok (ch, []) by rw [hep_z, hidx_z]; rfl,
        show chainRecvKeyPhysCost ch epoch idx = 0 by rw [hep_z, hidx_z]; rfl,
        show chainRecvKeySlotsCost ch epoch idx = 0 by rw [hep_z, hidx_z]; rfl, Nat.sub_zero, Nat.sub_zero]; dsimp only
      refine Entails.trans ?_ (AtomSep.sepConj_mono (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono (pack_recvKey_ok_empty m.Block sretPtr hsret_bnd) Entails.rfl)) Entails.rfl); sep_cancel

end VDecRecvKey

end LibsignalBinary.Proofs.Spqr.ChainRecvKey
