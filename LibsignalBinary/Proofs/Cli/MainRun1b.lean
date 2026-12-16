/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.HrmSpecs
public import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunDefs
public import LibsignalBinary.Proofs.Cli.MainRunEpilogue1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunInit5 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRun1a -- proof-setup: allow-public-import
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.Coins
import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.StoresDropSpe
import LibsignalBinary.Proofs.Cli.MainRunReloc
import LibsignalBinary.Proofs.Cli.MainRunReloc2
import LibsignalBinary.Proofs.Cli.MainRunBundleLeaves
import LibsignalBinary.Proofs.Cli.MainRunEpilogue
import LibsignalBinary.Proofs.Cli.MainRunRecv1
import LibsignalBinary.Proofs.Cli.MainRunInit1
import LibsignalBinary.Proofs.Cli.MainRunInit2
import LibsignalBinary.Proofs.Cli.MainRunInit3

/-!
# `libsignal_cli::run` `Call::Init` Stage C Part 2 (`+0x28f0..+0x2c84`) (`Cli.MainRun1b`)

Proves Stage C Part 2 (`run_init_1b0_to_2c84_at`: `handshake::initiate` dispatch + ok/err cleanup) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainRun1b

open Arm64
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (SepProp SepPersistent CalleeSavedPreserved Dfrac Qp Entails Reaches MachineRegs regsOwn StackBelow emp ptsTo ptsToU32 ptsToU64 ptsToU128 ptsToUninit ptsTo_nil ptsToUninit_add fdCredit fsEntries emp_sepConj sepConj_mono_left)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (resultOkNeg2Word RustVecU8Own SignalProtocolErrorAnyOwn)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (sessionStoreVtAtom identityStoreVtAtom)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (PreKeyBundleData PollReadyUnitResultOwn CliAddressOwn StoresState StoresOwn CliRunResultOwn CliHwStorageInv)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.HrmSpecs (CliAllPlacement CliAllLoadedCtx cliAllLoadedCtx_to_storesDrop CliHrmModelOps CliHrmContracts handshakeInitiateSpec_frameX16 handshakeInitiateSpec_frameX30 cliRunAtom)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 dealloc_no_refund_in_runtime_ctx reaches_bind_framed reaches_forget_ptsTo reaches_merge_uninit ofNat64_eq_zero_iff)
open LibsignalBinary.Proofs.Cli.StoresDropSpe (dropGlueSpeAnySpec_frameX16 dropGlueSpeAnySpec_frameX30 cli_drop_glue_spe_any_atom_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (shiftAtomPl shiftAtomPl_atomAddr_self shiftAtomPl_no_veneers)
open LibsignalBinary.Proofs.Cli.MainRunDefs (resolveOwnAddress? readBundleData? cliRunEval cliRunPhys cliRunSlots VecU8Tail rustVecU8Own_close_slice)
open LibsignalBinary.Proofs.Cli.MainRunReloc (speAnyOwn_detach6 speAnyOwn_reattach6)
open LibsignalBinary.Proofs.Cli.MainRunReloc2 (reaches_cliAddr_unborrow_raw reaches_open_cliAddr_raw storesOwn_unsplit3)
open LibsignalBinary.Proofs.Cli.MainRunBundleLeaves (pers_pair reaches_drop_ro aligned_off_props ptsToU64_pair_eq readSlice_leBytes64_pair)
open LibsignalBinary.Proofs.Cli.MainRunEpilogue1 (RunSimdSaved runSimdSaved_step RunSpecPost RunPassthroughFrame pack_runSpecPost_err pack_runSpecPost_ok reaches_pack_err_sret RawHeapBuf rawHeapBuf_zero reaches_raw_ne_zero run_err_cleanup_2c54_at)
open LibsignalBinary.Proofs.Cli.MainRunEpilogue (run_ok_memcpy_0f8c_at run_ok_dealloc_0f84_at)
open LibsignalBinary.Proofs.Cli.MainRunRecv1 (ptsToU64_pair_u128)
open LibsignalBinary.Proofs.Cli.MainRunInit1 (sp_off_props hrm_to_memcpy reaches_forget_u64 reaches_forget_u32 reaches_forget_u64_2 liftRunSymOk liftRunAtomOk)
open LibsignalBinary.Proofs.Cli.MainRunInit2 (reaches_merge_frame2_full)
open LibsignalBinary.Proofs.Cli.MainRunInit3 (w64_pair_0 w64_pair_8)
open LibsignalBinary.Proofs.Cli.MainRunInit5 (cliRunSub2740Atom reaches_exit_cliRunSub_bv InitGapRest InitGapMidCarved unsplit_init_gap_full)
open LibsignalBinary.Proofs.Cli.MainRun1a (reaches_preKeyBundle_unborrow_raw StageCInitPre)
attribute [local irreducible] CliHwStorageInv

attribute [local simp] freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 handshakeInitiateSpec_frameX16 handshakeInitiateSpec_frameX30 dropGlueSpeAnySpec_frameX16 dropGlueSpeAnySpec_frameX30 readSlice_leBytes64_pair w64_pair_0 w64_pair_8

private theorem reaches_merge_stageC_frame {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (spF : BitVec 64) (qTail : BitVec 128)
    (hperm : P ⊢ (ptsToUninit spF 4 ∗
      ptsToUninit (spF + 0x0e0#64) 16 ∗ ptsToUninit (spF + 0x0f0#64) 32 ∗
      ptsToUninit (spF + 0x110#64) 8 ∗ ptsToUninit (spF + 0x118#64) 8 ∗ ptsToUninit (spF + 0x120#64) 16 ∗
      ptsToUninit (spF + 0x130#64) 0xa0 ∗ ptsToUninit (spF + 0x1d0#64) 16 ∗
      ptsToUninit (spF + 0x1e8#64) 8 ∗ ptsToUninit (spF + 0x1f0#64) 1 ∗ ptsToUninit (spF + 0x1f8#64) 4 ∗
      ptsToUninit (spF + 0x1fc#64) 2 ∗ ptsToUninit (spF + 0x200#64) 7 ∗ ptsToUninit (spF + 0x208#64) 24 ∗
      ptsToUninit (spF + 0x220#64) 9 ∗ ptsToU128 (spF + 0x260#64) .full qTail ∗
      ptsToUninit (spF + 0x2a0#64) 32 ∗ ptsToUninit (spF + 0x300#64) 6 ∗ ptsToUninit (spF + 0x320#64) 32 ∗
      ptsToUninit (spF + 0x380#64) 7 ∗ ptsToUninit (spF + 0x3b8#64) 7 ∗ ptsToUninit (spF + 0x3d8#64) 6 ∗
      ptsToUninit (spF + 0x4d0#64) 344 ∗ ptsToUninit (spF + 0x1750#64) 48 ∗ ptsToUninit (spF + 0x23b0#64) 48 ∗
      InitGapRest spF) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit spF 10736 ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  rw [ptsToUninit_add (addr := spF + 0x118#64) (m := 4) (n := 4) (by decide),
      ptsToUninit_add (addr := spF + 0x4d0#64) (m := 48) (n := 296) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hunsplit := unsplit_init_gap_full spF; dsimp only [InitGapMidCarved] at hunsplit
  sep_rw [hunsplit]
  exact reaches_merge_frame2_full spF qTail (by sep_frame; exact Entails.rfl) (Reaches.mono_pre (by sep_cancel) hk)

private theorem reaches_forget_stageC_slots {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (spF spkSigPtr kpkSigPtr kpkBoxPtr lPtr : BitVec 64) (kpkLen : Nat)
    (hperm : P ⊢ (ptsToU64 (spF + 0x110#64) .full spkSigPtr ∗ ptsToUninit (spF + 0x118#64) 8 ∗
      ptsToU64 (spF + 0x120#64) .full 64#64 ∗ ptsToUninit (spF + 0x128#64) 8 ∗
      ptsToUninit (spF + 0x130#64) 8 ∗ ptsToU64 (spF + 0x138#64) .full kpkSigPtr ∗
      ptsToU64 (spF + 0x140#64) .full (BitVec.ofNat 64 kpkLen) ∗ ptsToUninit (spF + 0x148#64) 16 ∗
      ptsToU64 (spF + 0x158#64) .full 64#64 ∗ ptsToUninit (spF + 0x160#64) 24 ∗
      ptsToU64 (spF + 0x178#64) .full kpkBoxPtr ∗ ptsToUninit (spF + 0x180#64) 56 ∗
      ptsToU64 (spF + 0x1b8#64) .full lPtr ∗ ptsToUninit (spF + 0x1c0#64) 16) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit (spF + 0x110#64) 8 ∗ ptsToUninit (spF + 0x118#64) 8 ∗
      ptsToUninit (spF + 0x120#64) 16 ∗ ptsToUninit (spF + 0x130#64) 0xa0 ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  refine reaches_forget_u64 (spF + 0x110#64) spkSigPtr (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x120#64) 64#64 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x120#64) 8 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64_2 (spF + 0x138#64) kpkSigPtr (BitVec.ofNat 64 kpkLen) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x158#64) 64#64 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x178#64) kpkBoxPtr (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x1b8#64) lPtr (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x130#64) 8 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x130#64) 24 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x130#64) 40 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x130#64) 48 24 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x130#64) 72 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x130#64) 80 56 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x130#64) 136 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x130#64) 144 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  dsimp only [Nat.reduceAdd]; exact Reaches.mono_pre (by sep_cancel) hk

private theorem reaches_exit_cliRunSub_any {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    {P rest : SepProp} {post : BitVec 64 → SepProp}
    (subAtom : CodeAtom) (startOff : Nat) {pc : BitVec 64} (targetOff : BitVec 64)
    (hpc : pc = pl.atomAddr cliRunAtom.id + targetOff)
    (hperm : P ⊢ CodeAtomLoaded subAtom (shiftAtomPl pl cliRunAtom.id subAtom.id startOff) ∗ rest)
    (hk : Reaches onExit (pl.atomAddr cliRunAtom.id + targetOff) rest post) :
    Reaches onExit pc P post := by
  rw [hpc]; exact Reaches.mono_pre (Entails.trans hperm (AtomSep.sepConj_elim_right _ _)) hk

private theorem pollReadyUnit_true (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) :
    PollReadyUnitResultOwn block ptr true =
      (∃ₛ tail40 : List (BitVec 8),
        ⌜ptr.toNat + 48 ≤ 2 ^ 64 ∧ tail40.length = 40⌝ ∗
        ptsToU64 ptr .full 0xfffffffffffffffe#64 ∗
        ptsTo (ptr + 8#64) .full tail40) := rfl

private theorem pollReadyUnit_false (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) :
    PollReadyUnitResultOwn block ptr false =
      SignalProtocolErrorAnyOwn block ptr .full := rfl


set_option maxHeartbeats 400000 in
private theorem run_init_ok_234_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (ops : CliProtocolModelOps) (hops : CliHrmModelOps) (rb0 rbL : MachineRegs)
    (spF sretPtr callPtr storesPtr inputPtr np' lPtr bPtr spkSigPtr kpkSigPtr kpkBoxPtr : BitVec 64)
    (bCap : Nat) (qTail : BitVec 128) (dqIn dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (rName input tp' : List (BitVec 8)) (rDev : BitVec 8) (b : PreKeyBundleData)
    (st : StoresState) (cIdOwn cIdPeers cSess : List (List (BitVec 8) × List (BitVec 8)))
    (pa7 sa7 pa8 sa8 physAvail slotsAvail remCap : Nat)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64)
    (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64) (hstores : storesPtr.toNat + 320 ≤ 2 ^ 64)
    (hb63 : bCap < 2 ^ 63) (hstack : 96 + m.freeStackNeed + hops.hrmStack ≤ remCap)
    (hpa_fl : physAvail - cliRunPhys ops hops input.length ≤ pa7 - hops.initPhys)
    (hsa_fl : slotsAvail - cliRunSlots ops hops input.length ≤ sa7 - hops.initSlots)
    (hpa8 : pa7 - hops.initPhys ≤ pa8) (hsa8 : sa7 - hops.initSlots ≤ sa8)
    (hspL : rbL.sp = spF) (h19L : rbL.x19 = storesPtr) (h20L : rbL.x20 = sretPtr) (hsimdL : RunSimdSaved rb0 rbL) :
    Reaches onExit ((shiftAtomPl pl cliRunAtom.id cliRunSub2740Atom.id 0x2740).atomAddr cliRunSub2740Atom.id + 0x234#64)
      (ctx ∗ CodeAtomLoaded cliRunSub2740Atom (shiftAtomPl pl cliRunAtom.id cliRunSub2740Atom.id 0x2740) ∗ CodeAtomLoaded cliRunAtom pl ∗
        regsOwn rbL ∗ StackBelow spF remCap ∗ ptsToUninit spF 4 ∗
        ptsToU64 (spF + 0x110#64) .full spkSigPtr ∗ ptsToUninit (spF + 0x118#64) 8 ∗ ptsToU64 (spF + 0x120#64) .full 64#64 ∗ ptsToUninit (spF + 0x128#64) 8 ∗
        ptsToUninit (spF + 0x130#64) 8 ∗ ptsToU64 (spF + 0x138#64) .full kpkSigPtr ∗ ptsToU64 (spF + 0x140#64) .full (BitVec.ofNat 64 b.kyberPreKeyPublicRaw.length) ∗
        ptsToUninit (spF + 0x148#64) 16 ∗ ptsToU64 (spF + 0x158#64) .full 64#64 ∗ ptsToUninit (spF + 0x160#64) 24 ∗ ptsToU64 (spF + 0x178#64) .full kpkBoxPtr ∗
        ptsToUninit (spF + 0x180#64) 56 ∗ ptsToU64 (spF + 0x1b8#64) .full lPtr ∗ ptsToU64 (spF + 0x1c0#64) .full (BitVec.ofNat 64 bCap) ∗
        ptsToU64 (spF + 0x1c8#64) .full bPtr ∗ ptsToUninit (spF + 0x1d0#64) 16 ∗
        ptsToUninit (spF + 0x0e0#64) 16 ∗ ptsToUninit (spF + 0x0f0#64) 32 ∗ ptsToUninit (spF + 0x1e8#64) 8 ∗ ptsToUninit (spF + 0x1f0#64) 1 ∗
        ptsToUninit (spF + 0x1f8#64) 4 ∗ ptsToUninit (spF + 0x1fc#64) 2 ∗ ptsToUninit (spF + 0x200#64) 7 ∗ RustVecU8Own m.Block (spF + 0x208#64) .full [] ∗
        ptsToUninit (spF + 0x220#64) 9 ∗ ptsToU128 (spF + 0x260#64) .full qTail ∗ CliAddressOwn m.Block (spF + 0x2a0#64) .full rName rDev ∗
        ptsToUninit (spF + 0x300#64) 6 ∗ ptsToUninit (spF + 0x320#64) 32 ∗ ptsToUninit (spF + 0x380#64) 7 ∗ ptsToUninit (spF + 0x3b8#64) 7 ∗ ptsToUninit (spF + 0x3d8#64) 6 ∗
        ptsToUninit (spF + 0x4d0#64) 344 ∗ ptsToUninit (spF + 0x1750#64) 48 ∗ ptsToUninit (spF + 0x23b0#64) 48 ∗ InitGapRest spF ∗
        RawHeapBuf m.Block bCap bPtr ∗ ptsToUninit sretPtr 344 ∗
        StoresOwn pl m.Block storesPtr .full { st with identityOwn := cIdOwn, identityPeers := cIdPeers, sessions := cSess } ∗
        ptsToUninit callPtr 56 ∗ ptsTo inputPtr dqIn input ∗ CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa8 sa8)
      (fun pc' => ⌜pc' = pl.atomAddr cliRunAtom.id + 0x2c84#64⌝ ∗
        ∃ₛ rb1 : MachineRegs, ⌜rb1.sp = spF ∧ RunSimdSaved rb0 rb1⌝ ∗
          CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗ ptsToUninit spF 10736 ∗
          RunSpecPost m sretPtr callPtr storesPtr inputPtr dqIn dqFs dqTape entries input
            (physAvail - cliRunPhys ops hops input.length) (slotsAvail - cliRunSlots ops hops input.length)
            (.ok ({ st with identityOwn := cIdOwn, identityPeers := cIdPeers, sessions := cSess }, []))) := by
  have hpl_d := hpl.storesDrop
  have v244 := shiftAtomPl_no_veneers (parentId := cliRunAtom.id) (subId := cliRunSub2740Atom.id) (startOff := 0x2740) hpl.hrm.no_veneers cliRunSub2740Atom.id 0x244
  have hrbL : rbL = { rbL with sp := spF, x19 := storesPtr, x20 := sretPtr } := by cases rbL; dsimp only at *; rw [hspL, h19L, h20L]
  rw [hrbL]; sym_steps to 0x238
  have hjoin_248 : ∀ (rbB : MachineRegs), rbB.sp = spF → rbB.x19 = storesPtr → rbB.x20 = sretPtr → RunSimdSaved rb0 rbB →
      Reaches onExit ((shiftAtomPl pl cliRunAtom.id cliRunSub2740Atom.id 0x2740).atomAddr cliRunSub2740Atom.id + 0x248#64)
        (ctx ∗ CodeAtomLoaded cliRunSub2740Atom (shiftAtomPl pl cliRunAtom.id cliRunSub2740Atom.id 0x2740) ∗ CodeAtomLoaded cliRunAtom pl ∗
          regsOwn rbB ∗ StackBelow spF remCap ∗ ptsToUninit spF 4 ∗
          ptsToUninit (spF + 0x110#64) 8 ∗ ptsToUninit (spF + 0x118#64) 8 ∗ ptsToUninit (spF + 0x120#64) 16 ∗ ptsToUninit (spF + 0x130#64) 0xa0 ∗ ptsToUninit (spF + 0x1d0#64) 16 ∗
          ptsToUninit (spF + 0x0e0#64) 16 ∗ ptsToUninit (spF + 0x0f0#64) 32 ∗ ptsToUninit (spF + 0x1e8#64) 8 ∗ ptsToUninit (spF + 0x1f0#64) 1 ∗
          ptsToUninit (spF + 0x1f8#64) 4 ∗ ptsToUninit (spF + 0x1fc#64) 2 ∗ ptsToUninit (spF + 0x200#64) 7 ∗ RustVecU8Own m.Block (spF + 0x208#64) .full [] ∗
          ptsToUninit (spF + 0x220#64) 9 ∗ ptsToU128 (spF + 0x260#64) .full qTail ∗ CliAddressOwn m.Block (spF + 0x2a0#64) .full rName rDev ∗
          ptsToUninit (spF + 0x300#64) 6 ∗ ptsToUninit (spF + 0x320#64) 32 ∗ ptsToUninit (spF + 0x380#64) 7 ∗ ptsToUninit (spF + 0x3b8#64) 7 ∗ ptsToUninit (spF + 0x3d8#64) 6 ∗
          ptsToUninit (spF + 0x4d0#64) 344 ∗ ptsToUninit (spF + 0x1750#64) 48 ∗ ptsToUninit (spF + 0x23b0#64) 48 ∗ InitGapRest spF ∗
          ptsToUninit sretPtr 344 ∗
          StoresOwn pl m.Block storesPtr .full { st with identityOwn := cIdOwn, identityPeers := cIdPeers, sessions := cSess } ∗
          ptsToUninit callPtr 56 ∗ ptsTo inputPtr dqIn input ∗ CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa8 sa8)
        (fun pc' => ⌜pc' = pl.atomAddr cliRunAtom.id + 0x2c84#64⌝ ∗
          ∃ₛ rb1 : MachineRegs, ⌜rb1.sp = spF ∧ RunSimdSaved rb0 rb1⌝ ∗
            CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗ ptsToUninit spF 10736 ∗
            RunSpecPost m sretPtr callPtr storesPtr inputPtr dqIn dqFs dqTape entries input
              (physAvail - cliRunPhys ops hops input.length) (slotsAvail - cliRunSlots ops hops input.length)
              (.ok ({ st with identityOwn := cIdOwn, identityPeers := cIdPeers, sessions := cSess }, []))) := by
    intro rbB hspB h19B h20B hsimdB
    have hrbB : rbB = { rbB with sp := spF, x19 := storesPtr, x20 := sretPtr } := by cases rbB; dsimp only at *; rw [hspB, h19B, h20B]
    rw [hrbB]
    refine reaches_open_cliAddr_raw m.Block (spF + 0x2a0#64) rName rDev (by sep_frame; exact Entails.rfl) fun pCap pPtr hp63 hp_ne => ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x24c; sym_branch hcbzP
    · have hp0 : pCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcbzP; subst hp0; rw [rawHeapBuf_zero, emp_sepConj]
      refine reaches_exit_cliRunSub_any pl cliRunSub2740Atom 0x2740 0x0f8c#64 (by rw [shiftAtomPl_atomAddr_self]; bv_omega) (by sep_frame; exact Entails.rfl) ?_
      refine Reaches.mono_pre (Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ctx ∗ _) (sepConj_mono_left _ (pers_pair Entails.rfl (hrm_to_memcpy hctx)))) ?_
      refine reaches_forget_u64_2 (spF + 0x2a0#64) 0#64 pPtr (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x2a0#64) 16 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      sym_bind_regs rbOk
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
        (run_ok_memcpy_0f8c_at m rb0 rbOk spF sretPtr storesPtr { st with identityOwn := cIdOwn, identityPeers := cIdPeers, sessions := cSess } [] remCap hpl.hrm hsp_al hsp_bnd hsret hstores rfl rfl rfl hsimdB) ?_
      sym_open_inv as ⟨rb1, hsp1, hsimd1⟩; refine reaches_drop_ro ctx (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_stageC_frame spF qTail (by dsimp only [Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      have hpack := pack_runSpecPost_ok m (sretPtr := sretPtr) (callPtr := callPtr) (storesPtr := storesPtr) (inputPtr := inputPtr) (np' := np') (dqIn := dqIn) (dqFs := dqFs) (dqTape := dqTape) (entries := entries) (st' := { st with identityOwn := cIdOwn, identityPeers := cIdPeers, sessions := cSess }) (input := input) (out := []) (tp' := tp') (physFloor := physAvail - cliRunPhys ops hops input.length) (slotsFloor := slotsAvail - cliRunSlots ops hops input.length) (pa := pa8) (sa := sa8) (by omega) (by omega)
      dsimp only [RunPassthroughFrame] at hpack; sep_rw [hpack]; sym_pack_post [rb1]
    · have hp_nz : pCap ≠ 0 := fun h0 => by subst h0; simp at hcbzP
      refine reaches_raw_ne_zero m.Block pPtr hp_nz (by sep_frame; exact Entails.rfl) fun _ => ?_
      sym_steps to 0x254; sym_step
      refine reaches_exit_cliRunSub_any pl cliRunSub2740Atom 0x2740 0x0f84#64 (by rw [shiftAtomPl_atomAddr_self]; bv_omega) (by sep_frame; exact Entails.rfl) ?_
      refine Reaches.mono_pre (Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ctx ∗ _) (sepConj_mono_left _ (pers_pair Entails.rfl (hrm_to_memcpy hctx)))) ?_
      refine reaches_forget_u64_2 (spF + 0x2a0#64) (BitVec.ofNat 64 pCap) pPtr (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x2a0#64) 16 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      sym_bind_regs rbOk
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
        (run_ok_dealloc_0f84_at m rb0 rbOk spF sretPtr storesPtr pPtr pCap { st with identityOwn := cIdOwn, identityPeers := cIdPeers, sessions := cSess } [] pa8 sa8 remCap hpl.hrm hpl_d hrt hm hsp_al hsp_bnd hsret hstores (by omega) rfl rfl rfl rfl hp_ne hsimdB) ?_
      sym_open_inv as ⟨rb1, hsp1, hsimd1⟩; refine reaches_drop_ro ctx (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_stageC_frame spF qTail (by dsimp only [Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      have hpack := pack_runSpecPost_ok m (sretPtr := sretPtr) (callPtr := callPtr) (storesPtr := storesPtr) (inputPtr := inputPtr) (np' := np') (dqIn := dqIn) (dqFs := dqFs) (dqTape := dqTape) (entries := entries) (st' := { st with identityOwn := cIdOwn, identityPeers := cIdPeers, sessions := cSess }) (input := input) (out := []) (tp' := tp') (physFloor := physAvail - cliRunPhys ops hops input.length) (slotsFloor := slotsAvail - cliRunSlots ops hops input.length) (pa := pa8) (sa := sa8) (by omega) (by omega)
      dsimp only [RunPassthroughFrame] at hpack; sep_rw [hpack]; sym_pack_post [rb1]
  sym_branch hcbzB
  · have hb0 : bCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcbzB; subst hb0; rw [rawHeapBuf_zero, emp_sepConj]
    refine reaches_forget_u64_2 (spF + 0x1c0#64) 0#64 bPtr (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_stageC_slots spF spkSigPtr kpkSigPtr kpkBoxPtr lPtr b.kyberPreKeyPublicRaw.length (by sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rbB; exact Reaches.mono_pre (by sep_cancel) (hjoin_248 rbB rfl rfl rfl hsimdL)
  · have hb_nz : bCap ≠ 0 := fun h0 => by subst h0; simp at hcbzB
    refine reaches_raw_ne_zero m.Block bPtr hb_nz (by sep_frame; exact Entails.rfl) fun _ => ?_
    have hp1c0 := ptsToU64_pair_eq (spF + 0x1c0#64) (BitVec.ofNat 64 bCap) bPtr; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp1c0; sep_rw [Entails.of_eq hp1c0]
    sym_steps to 0x244; sep_rw [Entails.of_eq hp1c0.symm]
    sym_call (liftRunSymOk cliRunSub2740Atom 0x2740 (dealloc_no_refund_in_runtime_ctx m bPtr bCap pa8 sa8 hpl_d hrt hm))
    have hcsB := ‹CalleeSavedPreserved _ _›
    refine reaches_forget_u64_2 (spF + 0x1c0#64) (BitVec.ofNat 64 bCap) bPtr (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_stageC_slots spF spkSigPtr kpkSigPtr kpkBoxPtr lPtr b.kyberPreKeyPublicRaw.length (by sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rbB; exact Reaches.mono_pre (by sep_cancel) (hjoin_248 rbB rfl rfl rfl (runSimdSaved_step hcsB hsimdL))

set_option maxHeartbeats 400000 in
theorem run_init_1b0_to_2c84_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortEnv : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ops : CliProtocolModelOps) (hops : CliHrmModelOps)
    (hrm : CliHrmContracts onExit pl ctx m hops abortEnv)
    (rb0 rbI : MachineRegs) (spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr bPtr spkSigPtr kpkSigPtr kpkBoxPtr : BitVec 64)
    (lCap bCap : Nat) (qTail : BitVec 128) (padMe7 opkPkBytes padSpk4 padKpk4 padEnd2 : List (BitVec 8))
    (opkIdWord : BitVec 32) (dqIn dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (rName bundleDir lName input tape : List (BitVec 8)) (rDev lDev : BitVec 8)
    (b : PreKeyBundleData) (st : StoresState) (pa7 sa7 physAvail slotsAvail remCap : Nat)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_nz : spF ≠ 0#64) (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64)
    (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hstores_nz : storesPtr ≠ 0#64) (hstores_al : storesPtr.toNat % 8 = 0) (hstores : storesPtr.toNat + 320 ≤ 2 ^ 64)
    (hl63 : lCap < 2 ^ 63) (hb63 : bCap < 2 ^ 63) (hkraw : b.kyberPreKeyPublicRaw.length = 1568)
    (hstack : 96 + m.freeStackNeed + hops.hrmStack ≤ remCap)
    (hme : resolveOwnAddress? entries st.identityOwn = some (lName, lDev))
    (hread : readBundleData? entries bundleDir rDev = some b)
    (hidom : hops.initDom entries rName rDev lName lDev st.identityOwn st.identityPeers st.sessions b tape)
    (hpa_in : hops.initPhys ≤ pa7) (hsa_in : hops.initSlots ≤ sa7)
    (hpa_fl : physAvail - cliRunPhys ops hops input.length ≤ pa7 - hops.initPhys)
    (hsa_fl : slotsAvail - cliRunSlots ops hops input.length ≤ sa7 - hops.initSlots)
    (hsp : rbI.sp = spF) (hx8 : rbI.x8 = spF + 0x23b0#64) (hx0 : rbI.x0 = spF + 0x2a0#64) (hx1 : rbI.x1 = spF + 0x320#64)
    (hx2 : rbI.x2 = storesPtr + 240#64) (hx3 : rbI.x3 = pl.atomAddr sessionStoreVtAtom.id)
    (hx4 : rbI.x4 = storesPtr) (hx5 : rbI.x5 = pl.atomAddr identityStoreVtAtom.id)
    (hx6 : rbI.x6 = spF + 0x4d0#64) (hx7 : rbI.x7 = 0#64)
    (hx19 : rbI.x19 = storesPtr) (hx20 : rbI.x20 = sretPtr) (hx21 : rbI.x21 = BitVec.ofNat 64 lCap) (hsimd : RunSimdSaved rb0 rbI) :
    let pan := (hops.initEval entries rName rDev lName lDev st.identityOwn st.identityPeers st.sessions b tape).isPanic
    Reaches onExit ((shiftAtomPl pl cliRunAtom.id cliRunSub2740Atom.id 0x2740).atomAddr cliRunSub2740Atom.id + 0x1b0#64)
      (StageCInitPre ctx abortEnv m pan rbI spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr bPtr spkSigPtr kpkSigPtr kpkBoxPtr lCap bCap qTail padMe7 opkPkBytes padSpk4 padKpk4 padEnd2 opkIdWord dqIn dqFs dqTape entries rName lName input tape rDev lDev b st pa7 sa7 remCap)
      (fun pc' => ⌜pc' = pl.atomAddr cliRunAtom.id + 0x2c84#64⌝ ∗
        ∃ₛ rb1 : MachineRegs, ⌜rb1.sp = spF ∧ RunSimdSaved rb0 rb1⌝ ∗
          CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗ ptsToUninit spF 10736 ∗
          RunSpecPost m sretPtr callPtr storesPtr inputPtr dqIn dqFs dqTape entries input
            (physAvail - cliRunPhys ops hops input.length) (slotsAvail - cliRunSlots ops hops input.length)
            (cliRunEval hops entries (.init rName rDev bundleDir) st input tape)) := by
  intro pan
  rcases sp_off_props 0x23b0 48 hsp_nz hsp_al hsp_bnd (by decide) (by decide) (by decide) with ⟨h23b0_nz, h23b0_al, h23b0_bnd⟩
  rcases sp_off_props 0x2a0 32 hsp_nz hsp_al hsp_bnd (by decide) (by decide) (by decide) with ⟨h2a0_nz, h2a0_al, _⟩
  rcases sp_off_props 0x320 32 hsp_nz hsp_al hsp_bnd (by decide) (by decide) (by decide) with ⟨h320_nz, h320_al, _⟩
  rcases sp_off_props 0x4d0 192 hsp_nz hsp_al hsp_bnd (by decide) (by decide) (by decide) with ⟨h4d0_nz, h4d0_al, _⟩
  rcases sp_off_props 0x1750 48 hsp_nz hsp_al hsp_bnd (by decide) (by decide) (by decide) with ⟨_, _, h1750_bnd⟩
  rcases sp_off_props 0x208 24 hsp_nz hsp_al hsp_bnd (by decide) (by decide) (by decide) with ⟨_, _, h208_bnd⟩
  rcases aligned_off_props (base := storesPtr) (off := 240) (sz := 40) hstores_al (by decide) (by decide) (by clear * - hstores; omega) (Or.inl hstores_nz) with ⟨hsess_nz, hsess_al, _⟩
  have hstores80 : storesPtr.toNat + 80 ≤ 2 ^ 64 := by clear * - hstores; omega
  have hstk_hrm : hops.hrmStack ≤ remCap := by clear * - hstack; omega
  have hstk_free : 96 + m.freeStackNeed ≤ remCap := by clear * - hstack; omega
  have hpl_d := hpl.storesDrop; have hctx_d := cliAllLoadedCtx_to_storesDrop hctx
  have v27 := shiftAtomPl_no_veneers (parentId := cliRunAtom.id) (subId := cliRunSub2740Atom.id) (startOff := 0x2740) hpl.hrm.no_veneers
  have v1b0 := v27 cliRunSub2740Atom.id 0x1b0
  have v1ec := v27 cliRunSub2740Atom.id 0x1ec; have v204 := v27 cliRunSub2740Atom.id 0x204; have v21c := v27 cliRunSub2740Atom.id 0x21c
  have v230 := v27 cliRunSub2740Atom.id 0x230; have v28c := v27 cliRunSub2740Atom.id 0x28c
  have v2ac := v27 cliRunSub2740Atom.id 0x2ac; have v2c4 := v27 cliRunSub2740Atom.id 0x2c4; have v2dc := v27 cliRunSub2740Atom.id 0x2dc; have v2f0 := v27 cliRunSub2740Atom.id 0x2f0
  have hrbI : rbI = { rbI with sp := spF, x8 := spF + 0x23b0#64, x0 := spF + 0x2a0#64, x1 := spF + 0x320#64, x2 := storesPtr + 240#64, x3 := pl.atomAddr sessionStoreVtAtom.id, x4 := storesPtr, x5 := pl.atomAddr identityStoreVtAtom.id, x6 := spF + 0x4d0#64, x7 := 0#64, x19 := storesPtr, x20 := sretPtr, x21 := BitVec.ofNat 64 lCap } := by
    cases rbI; dsimp only at *; rw [hsp, hx8, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx19, hx20, hx21]
  dsimp only [StageCInitPre, pan]; rw [hrbI]
  sym_call (liftRunSymOk cliRunSub2740Atom 0x2740 (hrm.initiate_ok (spF + 0x23b0#64) (spF + 0x2a0#64) (spF + 0x320#64) (storesPtr + 240#64) storesPtr (spF + 0x4d0#64) nextPtr .full (.own Qp.half) (.own Qp.half) dqFs dqTape .full entries rName rDev lName lDev st.identityOwn st.identityPeers st.sessions b tape pa7 sa7))
  have hcsH := ‹CalleeSavedPreserved _ _›; have hsimdH := runSimdSaved_step hcsH hsimd
  cases heval : hops.initEval entries rName rDev lName lDev st.identityOwn st.identityPeers st.sessions b tape with
  | panic =>
    dsimp only; exact Reaches.assert_pure (φ := False) (by sep_cancel) False.elim
  | ok st3 =>
    rcases st3 with ⟨cIdOwn, cIdPeers, cSess⟩; dsimp only
    have hrun_eq : cliRunEval hops entries (.init rName rDev bundleDir) st input tape =
        .ok ({ st with identityOwn := cIdOwn, identityPeers := cIdPeers, sessions := cSess }, []) := by
      simp [cliRunEval, hme, hread, heval]
    rw [hrun_eq]; sym_open_inv as ⟨pa8, sa8, np', tp', hpa8, hsa8⟩
    rw [pollReadyUnit_true]; sym_open_inv as ⟨tail40, _, htail40⟩
    refine reaches_preKeyBundle_unborrow_raw m.Block (spF + 0x4d0#64) spkSigPtr kpkSigPtr kpkBoxPtr b opkIdWord opkPkBytes padSpk4 padKpk4 padEnd2 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x4d0#64) 192 152 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_cliAddr_unborrow_raw m.Block (spF + 0x320#64) lCap lPtr lName lDev padMe7 (by sep_frame; exact Entails.rfl) ?_
    sep_rw [storesOwn_unsplit3 pl m.Block storesPtr st cIdOwn cIdPeers cSess]
    refine reaches_forget_u32 spF 0#32 (by sep_frame; exact Entails.rfl) ?_
    rw [ptsToUninit_add (addr := spF + 0x208#64) (m := 8) (n := 16) (by decide), ptsToUninit_add (addr := (spF + 0x208#64) + 8#64) (m := 8) (n := 8) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sym_steps to 0x1bc; sym_branch hpend
    sym_steps to 0x1c4; sym_branch herr_br
    refine reaches_forget_u64 (spF + 0x23b0#64) 0xfffffffffffffffe#64 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo (spF + 0x23b8#64) 40 (by sep_frame; exact Entails.rfl) htail40 ?_
    refine reaches_merge_uninit (spF + 0x23b0#64) 8 40 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    sym_steps to 0x1dc; sym_branch hz1
    have hvec_nil : (ptsToU64 (spF + 0x208#64) .full 0#64 ∗ ptsToU64 (spF + 0x210#64) .full 1#64 ∗ ptsToU64 (spF + 0x218#64) .full 0#64) ⊢ RustVecU8Own m.Block (spF + 0x208#64) .full [] := by
      have hc := rustVecU8Own_close_slice m.Block (hdrPtr := spF + 0x208#64) (bufPtr := 1#64) (cap := 0) (dq := .full) (bs := []) h208_bnd (Nat.le_refl _) (by decide) (by decide) (by decide)
      dsimp only [VecU8Tail, List.length_nil] at hc; simp only [↓reduceIte, ptsTo_nil, BitVec.add_assoc, BitVec.reduceAdd] at hc
      exact Entails.trans (by sep_perm) hc
    sep_rw [hvec_nil]
    refine reaches_raw_ne_zero m.Block spkSigPtr (by decide : 64 ≠ 0) (by sep_frame; exact Entails.rfl) fun _ => ?_
    sym_steps to 0x1ec; sym_call (liftRunSymOk cliRunSub2740Atom 0x2740 (dealloc_no_refund_in_runtime_ctx m spkSigPtr 64 pa8 sa8 hpl_d hrt hm))
    have hcs1 := ‹CalleeSavedPreserved _ _›
    have hk_ne0 : BitVec.ofNat 64 b.kyberPreKeyPublicRaw.length ≠ 0#64 := by rw [hkraw]; decide
    refine reaches_raw_ne_zero m.Block kpkBoxPtr (by omega : b.kyberPreKeyPublicRaw.length ≠ 0) (by sep_frame; exact Entails.rfl) fun _ => ?_
    sym_steps to 0x1f4; sym_branch hz2
    · exfalso; exact hk_ne0 (beq_iff_eq.mp hz2)
    · sym_steps to 0x204; sym_call (liftRunSymOk cliRunSub2740Atom 0x2740 (dealloc_no_refund_in_runtime_ctx m kpkBoxPtr b.kyberPreKeyPublicRaw.length pa8 sa8 hpl_d hrt hm))
      have hcs2 := ‹CalleeSavedPreserved _ _›
      refine reaches_raw_ne_zero m.Block kpkSigPtr (by decide : 64 ≠ 0) (by sep_frame; exact Entails.rfl) fun _ => ?_
      sym_steps to 0x20c; sym_branch hz3
      sym_steps to 0x21c; sym_call (liftRunSymOk cliRunSub2740Atom 0x2740 (dealloc_no_refund_in_runtime_ctx m kpkSigPtr 64 pa8 sa8 hpl_d hrt hm))
      have hcs3 := ‹CalleeSavedPreserved _ _›; have hsimd3 := runSimdSaved_step hcs3 (runSimdSaved_step hcs2 (runSimdSaved_step hcs1 hsimdH))
      sym_branch hcbzL
      · have hl0 : lCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcbzL; subst hl0; rw [rawHeapBuf_zero, emp_sepConj]
        sym_bind_regs rbL; exact Reaches.mono_pre (by dsimp only [Nat.reduceAdd]; sep_cancel) (run_init_ok_234_at m ops hops rb0 rbL spF sretPtr callPtr storesPtr inputPtr np' lPtr bPtr spkSigPtr kpkSigPtr kpkBoxPtr bCap qTail dqIn dqFs dqTape entries rName input tp' rDev b st cIdOwn cIdPeers cSess pa7 sa7 pa8 sa8 physAvail slotsAvail remCap hpl hctx hrt hm hsp_al hsp_bnd hsret hstores hb63 hstack hpa_fl hsa_fl hpa8 hsa8 rfl rfl rfl hsimd3)
      · have hl_nz : lCap ≠ 0 := fun h0 => by subst h0; simp at hcbzL
        refine reaches_raw_ne_zero m.Block lPtr hl_nz (by sep_frame; exact Entails.rfl) fun _ => ?_
        sym_steps to 0x230; sym_call (liftRunSymOk cliRunSub2740Atom 0x2740 (dealloc_no_refund_in_runtime_ctx m lPtr lCap pa8 sa8 hpl_d hrt hm))
        have hcsL := ‹CalleeSavedPreserved _ _›; sym_bind_regs rbL
        exact Reaches.mono_pre (by dsimp only [Nat.reduceAdd]; sep_cancel) (run_init_ok_234_at m ops hops rb0 rbL spF sretPtr callPtr storesPtr inputPtr np' lPtr bPtr spkSigPtr kpkSigPtr kpkBoxPtr bCap qTail dqIn dqFs dqTape entries rName input tp' rDev b st cIdOwn cIdPeers cSess pa7 sa7 pa8 sa8 physAvail slotsAvail remCap hpl hctx hrt hm hsp_al hsp_bnd hsret hstores hb63 hstack hpa_fl hsa_fl hpa8 hsa8 rfl rfl rfl (runSimdSaved_step hcsL hsimd3))
  | err =>
    dsimp only
    have hrun_eq : cliRunEval hops entries (.init rName rDev bundleDir) st input tape = .err := by
      simp [cliRunEval, hme, hread, heval]
    rw [hrun_eq]; sym_open_inv as ⟨pa8, sa8, cIdOwn', cIdPeers', cSess', np', tp', hpa8, hsa8⟩
    rw [pollReadyUnit_false]; sep_rw [speAnyOwn_detach6 m.Block (spF + 0x23b0#64)]
    sym_open_inv as ⟨w0, w1, w2, w3, w4, w5, _, hw0_ne2, hw0_ne3⟩
    have hw0_add3 : w0 + 3#64 ≠ 0#64 := by clear * - hw0_ne3; bv_omega
    have hw0_add2 : w0 + 2#64 ≠ 0#64 := by dsimp [resultOkNeg2Word] at hw0_ne2; clear * - hw0_ne2; bv_omega
    refine reaches_preKeyBundle_unborrow_raw m.Block (spF + 0x4d0#64) spkSigPtr kpkSigPtr kpkBoxPtr b opkIdWord opkPkBytes padSpk4 padKpk4 padEnd2 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x4d0#64) 192 152 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_cliAddr_unborrow_raw m.Block (spF + 0x320#64) lCap lPtr lName lDev padMe7 (by sep_frame; exact Entails.rfl) ?_
    sep_rw [storesOwn_unsplit3 pl m.Block storesPtr st cIdOwn' cIdPeers' cSess']
    refine reaches_forget_u32 spF 0#32 (by sep_frame; exact Entails.rfl) ?_
    have hq23b8 := ptsToU64_pair_u128 (spF + 0x23b8#64) w1 w2
    have hq23c8 := ptsToU64_pair_u128 (spF + 0x23c8#64) w3 w4
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hq23b8 hq23c8 ⊢
    sep_rw [Entails.of_eq hq23b8]; sep_rw [Entails.of_eq hq23c8]
    rw [ptsToUninit_add (addr := spF + 0x1750#64) (m := 8) (n := 40) (by decide),
        ptsToUninit_add (addr := (spF + 0x1750#64) + 8#64) (m := 16) (n := 24) (by decide),
        ptsToUninit_add (addr := ((spF + 0x1750#64) + 8#64) + 16#64) (m := 16) (n := 8) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sym_steps to 0x1bc; sym_branch hpend
    · exfalso; exact hw0_add3 (beq_iff_eq.mp hpend)
    · sym_steps to 0x1c4; sym_branch herr_br
      · sym_steps to 0x28c
        have hq1758 := (ptsToU64_pair_u128 (spF + 0x1758#64) w1 w2).symm
        have hq1768 := (ptsToU64_pair_u128 (spF + 0x1768#64) w3 w4).symm
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at hq1758 hq1768
        sep_rw [Entails.of_eq hq1758]; sep_rw [Entails.of_eq hq1768]
        have hre_spe := speAnyOwn_reattach6 m.Block (dst := spF + 0x1750#64) (w0 := w0) (w1 := w1) (w2 := w2) (w3 := w3) (w4 := w4) (w5 := w5) h1750_bnd
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at hre_spe; sep_rw [hre_spe]
        refine reaches_forget_u64 (spF + 0x23b0#64) w0 (by sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_ptsTo (spF + 0x23b8#64) 16 (by dsimp only [ptsToU128]; sep_frame; exact Entails.rfl) (by simp) ?_
        refine reaches_forget_ptsTo (spF + 0x23c8#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
        refine reaches_forget_u64 (spF + 0x23d8#64) w5 (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit (spF + 0x23b0#64) 8 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit (spF + 0x23b0#64) 24 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit (spF + 0x23b0#64) 40 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        sym_call (liftRunAtomOk cliRunSub2740Atom 0x2740 (cli_drop_glue_spe_any_atom_ok m (spF + 0x1750#64) pa8 sa8 hpl_d hctx_d hrt hm))
        have hcsD := ‹CalleeSavedPreserved _ _›
        rw [ptsToUninit_add (addr := sretPtr) (m := 8) (n := 336) (by decide)]
        sym_steps to 0x298
        refine reaches_pack_err_sret pl m.Block sretPtr hsret (by sep_frame; exact Entails.rfl) ?_
        refine reaches_raw_ne_zero m.Block spkSigPtr (by decide : 64 ≠ 0) (by sep_frame; exact Entails.rfl) fun _ => ?_
        sym_steps to 0x29c; sym_branch hzE1
        sym_steps to 0x2ac; sym_call (liftRunSymOk cliRunSub2740Atom 0x2740 (dealloc_no_refund_in_runtime_ctx m spkSigPtr 64 pa8 sa8 hpl_d hrt hm))
        have hcsE1 := ‹CalleeSavedPreserved _ _›
        have hk_ne0 : BitVec.ofNat 64 b.kyberPreKeyPublicRaw.length ≠ 0#64 := by rw [hkraw]; decide
        refine reaches_raw_ne_zero m.Block kpkBoxPtr (by omega : b.kyberPreKeyPublicRaw.length ≠ 0) (by sep_frame; exact Entails.rfl) fun _ => ?_
        sym_steps to 0x2b4; sym_branch hzE2
        · exfalso; exact hk_ne0 (beq_iff_eq.mp hzE2)
        · sym_steps to 0x2c4; sym_call (liftRunSymOk cliRunSub2740Atom 0x2740 (dealloc_no_refund_in_runtime_ctx m kpkBoxPtr b.kyberPreKeyPublicRaw.length pa8 sa8 hpl_d hrt hm))
          have hcsE2 := ‹CalleeSavedPreserved _ _›
          refine reaches_raw_ne_zero m.Block kpkSigPtr (by decide : 64 ≠ 0) (by sep_frame; exact Entails.rfl) fun _ => ?_
          sym_steps to 0x2cc; sym_branch hzE3
          sym_steps to 0x2dc; sym_call (liftRunSymOk cliRunSub2740Atom 0x2740 (dealloc_no_refund_in_runtime_ctx m kpkSigPtr 64 pa8 sa8 hpl_d hrt hm))
          have hcsE3 := ‹CalleeSavedPreserved _ _›
          have hsimdE3 := runSimdSaved_step hcsE3 (runSimdSaved_step hcsE2 (runSimdSaved_step hcsE1 (runSimdSaved_step hcsD hsimdH)))
          have hjoin_2f4 : ∀ (rbL : MachineRegs), rbL.sp = spF → rbL.x19 = storesPtr → RunSimdSaved rb0 rbL →
              Reaches onExit ((shiftAtomPl pl cliRunAtom.id cliRunSub2740Atom.id 0x2740).atomAddr cliRunSub2740Atom.id + 0x2f4#64)
                (ctx ∗ CodeAtomLoaded cliRunSub2740Atom (shiftAtomPl pl cliRunAtom.id cliRunSub2740Atom.id 0x2740) ∗ CodeAtomLoaded cliRunAtom pl ∗
                  regsOwn rbL ∗ StackBelow spF remCap ∗ ptsToUninit spF 4 ∗
                  ptsToU64 (spF + 0x110#64) .full spkSigPtr ∗ ptsToUninit (spF + 0x118#64) 8 ∗ ptsToU64 (spF + 0x120#64) .full 64#64 ∗ ptsToUninit (spF + 0x128#64) 8 ∗
                  ptsToUninit (spF + 0x130#64) 8 ∗ ptsToU64 (spF + 0x138#64) .full kpkSigPtr ∗ ptsToU64 (spF + 0x140#64) .full (BitVec.ofNat 64 b.kyberPreKeyPublicRaw.length) ∗
                  ptsToUninit (spF + 0x148#64) 16 ∗ ptsToU64 (spF + 0x158#64) .full 64#64 ∗ ptsToUninit (spF + 0x160#64) 24 ∗ ptsToU64 (spF + 0x178#64) .full kpkBoxPtr ∗
                  ptsToUninit (spF + 0x180#64) 56 ∗ ptsToU64 (spF + 0x1b8#64) .full lPtr ∗ ptsToU64 (spF + 0x1c0#64) .full (BitVec.ofNat 64 bCap) ∗
                  ptsToU64 (spF + 0x1c8#64) .full bPtr ∗ ptsToUninit (spF + 0x1d0#64) 16 ∗
                  ptsToUninit (spF + 0x0e0#64) 16 ∗ ptsToUninit (spF + 0x0f0#64) 32 ∗ ptsToUninit (spF + 0x1e8#64) 8 ∗ ptsToUninit (spF + 0x1f0#64) 1 ∗
                  ptsToUninit (spF + 0x1f8#64) 4 ∗ ptsToUninit (spF + 0x1fc#64) 2 ∗ ptsToUninit (spF + 0x200#64) 7 ∗ ptsToUninit (spF + 0x208#64) 24 ∗
                  ptsToUninit (spF + 0x220#64) 9 ∗ ptsToU128 (spF + 0x260#64) .full qTail ∗ CliAddressOwn m.Block (spF + 0x2a0#64) .full rName rDev ∗
                  ptsToUninit (spF + 0x300#64) 6 ∗ ptsToUninit (spF + 0x320#64) 32 ∗ ptsToUninit (spF + 0x380#64) 7 ∗ ptsToUninit (spF + 0x3b8#64) 7 ∗ ptsToUninit (spF + 0x3d8#64) 6 ∗
                  ptsToUninit (spF + 0x4d0#64) 344 ∗ ptsToUninit (spF + 0x1750#64) 48 ∗ ptsToUninit (spF + 0x23b0#64) 48 ∗ InitGapRest spF ∗
                  RawHeapBuf m.Block bCap bPtr ∗ CliRunResultOwn pl m.Block sretPtr none ∗
                  StoresOwn pl m.Block storesPtr .full { st with identityOwn := cIdOwn', identityPeers := cIdPeers', sessions := cSess' } ∗
                  ptsToUninit callPtr 56 ∗ ptsTo inputPtr dqIn input ∗ CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa8 sa8)
                (fun pc' => ⌜pc' = pl.atomAddr cliRunAtom.id + 0x2c84#64⌝ ∗
                  ∃ₛ rb1 : MachineRegs, ⌜rb1.sp = spF ∧ RunSimdSaved rb0 rb1⌝ ∗
                    CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗ ptsToUninit spF 10736 ∗
                    RunSpecPost m sretPtr callPtr storesPtr inputPtr dqIn dqFs dqTape entries input
                      (physAvail - cliRunPhys ops hops input.length) (slotsAvail - cliRunSlots ops hops input.length) .err) := by
            intro rbL hspL h19L hsimdL
            have hrbL : rbL = { rbL with sp := spF, x19 := storesPtr } := by cases rbL; dsimp only at *; rw [hspL, h19L]
            rw [hrbL]
            have hp1c0 := ptsToU64_pair_eq (spF + 0x1c0#64) (BitVec.ofNat 64 bCap) bPtr; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp1c0; sep_rw [Entails.of_eq hp1c0]
            sym_steps to 0x2f8; sym_step; sep_rw [Entails.of_eq hp1c0.symm]
            refine reaches_exit_cliRunSub_bv cliRunSub2740Atom 0x2740 0x514#64 0x2c54#64 rfl (by sep_frame; exact Entails.rfl) ?_
            refine reaches_forget_u64_2 (spF + 0x1c0#64) (BitVec.ofNat 64 bCap) bPtr (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
            refine reaches_forget_stageC_slots spF spkSigPtr kpkSigPtr kpkBoxPtr lPtr b.kyberPreKeyPublicRaw.length (by sep_frame; exact Entails.rfl) ?_
            refine reaches_open_cliAddr_raw m.Block (spF + 0x2a0#64) rName rDev (by sep_frame; exact Entails.rfl) fun pCap pPtr hp63 _ => ?_
            simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_bind_regs rbC
            refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
              (run_err_cleanup_2c54_at m rb0 rbC spF storesPtr bPtr pPtr bCap pCap { st with identityOwn := cIdOwn', identityPeers := cIdPeers', sessions := cSess' } pa8 sa8 remCap hpl_d hctx_d hrt hm hsp_al hsp_bnd hstk_free hb63 hp63 rfl rfl rfl rfl hsimdL) ?_
            sym_open_inv as ⟨rb1, hsp1, hsimd1⟩; refine reaches_drop_ro ctx (by sep_frame; exact Entails.rfl) ?_
            refine reaches_forget_u64_2 (spF + 0x2a0#64) (BitVec.ofNat 64 pCap) pPtr (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
            refine reaches_merge_uninit (spF + 0x2a0#64) 16 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
            refine reaches_merge_stageC_frame spF qTail (by dsimp only [Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
            have hpack := pack_runSpecPost_err m (sretPtr := sretPtr) (callPtr := callPtr) (storesPtr := storesPtr) (inputPtr := inputPtr) (np' := np') (dqIn := dqIn) (dqFs := dqFs) (dqTape := dqTape) (entries := entries) (input := input) (tp' := tp') (physFloor := physAvail - cliRunPhys ops hops input.length) (slotsFloor := slotsAvail - cliRunSlots ops hops input.length) (pa := pa8) (sa := sa8) (by omega) (by omega)
            dsimp only [RunPassthroughFrame] at hpack; sep_rw [hpack]; sym_pack_post [rb1]
          sym_branch hcbzEL
          · have hl0 : lCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcbzEL; subst hl0; rw [rawHeapBuf_zero, emp_sepConj]
            sym_bind_regs rbL; exact Reaches.mono_pre (by dsimp only [Nat.reduceAdd]; sep_cancel) (hjoin_2f4 rbL rfl rfl hsimdE3)
          · have hl_nz : lCap ≠ 0 := fun h0 => by subst h0; simp at hcbzEL
            refine reaches_raw_ne_zero m.Block lPtr hl_nz (by sep_frame; exact Entails.rfl) fun _ => ?_
            sym_steps to 0x2f0; sym_call (liftRunSymOk cliRunSub2740Atom 0x2740 (dealloc_no_refund_in_runtime_ctx m lPtr lCap pa8 sa8 hpl_d hrt hm))
            have hcsEL := ‹CalleeSavedPreserved _ _›; sym_bind_regs rbL
            exact Reaches.mono_pre (by dsimp only [Nat.reduceAdd]; sep_cancel) (hjoin_2f4 rbL rfl rfl (runSimdSaved_step hcsEL hsimdE3))
      · exfalso; exact hw0_add2 (bne_eq_false_iff_eq.mp herr_br)

end LibsignalBinary.Proofs.Cli.MainRun1b
