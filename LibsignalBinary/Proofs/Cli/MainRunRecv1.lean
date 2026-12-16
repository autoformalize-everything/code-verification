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
import LibsignalBinary.Proofs.Cli.HrmSpecs
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunDefs
public import LibsignalBinary.Proofs.Cli.MainRunReloc2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunEpilogue1 -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.StoresDropSpe
import LibsignalBinary.Proofs.Cli.MainRunReloc
import LibsignalBinary.Proofs.Cli.MainRunBundleLeaves
import LibsignalBinary.Proofs.Cli.MainRunEpilogue

/-!
# `libsignal_cli::run` `Call::Recv` Base Helpers & Post-Decrypt Join (`Cli.MainRunRecv1`)

Proves the `Call::Recv` `me = none` early-exit arm (`+0x07a4..+0x2c84`) and the shared post-decrypt
continuation (`+0x0d94..+0x2c84`) used by both `SignalMessage` (`Ratchet::decrypt_signal`) and
`PreKeySignalMessage` (`Handshake::decrypt_prekey`) arms in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainRunRecv1

open Arm64
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (SepProp SepPersistent CalleeSavedPreserved Dfrac Entails Reaches ReachesAt
  MachineRegs regsOwn StackBelow ptsTo ptsToU64 ptsToU128 ptsToUninit
  ptsTo_append ptsToUninit_add fdCredit fsEntries)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.MuslRust (memcpyAtom)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord resultOkNeg2Word speTagBaseWord SignalProtocolErrorAnyOwn RustVecU8Own
)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  CliAddressOwn PollReadyVecResultOwn StoresState StoresOwn CliCallOwn CliRunResultOwn CliHwStorageInv
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.HrmSpecs (
  CliAllPlacement CliAllLoadedCtx cliAllLoadedCtx_to_mainCore cliAllLoadedCtx_to_storesDrop CliHrmModelOps cliRunAtom
)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_in_runtime_ctx reaches_bind_framed
  reaches_forget_ptsTo reaches_merge_uninit ofNat64_eq_zero_iff
)
open LibsignalBinary.Proofs.Cli.StoresDropSpe (
  dropGlueSpeAnySpec_frameX16 dropGlueSpeAnySpec_frameX30 cli_drop_glue_spe_any_atom_ok
)
open LibsignalBinary.Proofs.Cli.MainRunDefs (
  resolveOwnAddress? cliRunEval cliRunPhys cliRunSlots
  rustVecU8Own_open_slice rustVecU8Own_close_slice
)
open LibsignalBinary.Proofs.Cli.MainRunReloc (speAnyOwn_detach6 speAnyOwn_reattach6)
open LibsignalBinary.Proofs.Cli.MainRunReloc2 (
  leBytes128_append64 CliAddrDetached cliAddr_detach_qpair cliAddr_reattach_qpair
  reaches_open_cliAddr_raw
)
open LibsignalBinary.Proofs.Cli.MainRunBundleLeaves (reaches_drop_ro aligned_off_props)
open LibsignalBinary.Proofs.Cli.MainRunEpilogue1 (
  RunSimdSaved runSimdSaved_step RunSpecPost RunPassthroughFrame
  pack_runSpecPost_err reaches_pack_err_sret
  RawHeapBuf rawHeapBuf_zero reaches_raw_ne_zero
)
open LibsignalBinary.Proofs.Cli.MainRunEpilogue (
  run_err_cleanup_1008_at run_err_cleanup_0fec_at run_ok_memcpy_0f8c_at run_ok_dealloc_0f84_at
)
attribute [local irreducible] CliHwStorageInv

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dropGlueSpeAnySpec_frameX16 dropGlueSpeAnySpec_frameX30

/-! ## 1. Shared Word-Pair, `CliCallOwn`, & `Recv` Stack-Frame Helpers -/

theorem ptsToU64_pair_u128 (p lo hi : BitVec 64) :
    (ptsToU64 p .full lo ∗ ptsToU64 (p + 8#64) .full hi) = ptsToU128 p .full (hi ++ lo) := by
  dsimp only [ptsToU64, ptsToU128]; rw [leBytes128_append64 hi lo, ptsTo_append (addr := p) (by simp)]; rfl

theorem cliAddr_reattach_stp (block : BitVec 64 → Nat → SepProp)
    {dst : BitVec 64} {name : List (BitVec 8)} {dev : BitVec 8} {q0 q1 : BitVec 128}
    (hdst : dst.toNat + 32 ≤ 2 ^ 64) :
    (ptsTo dst .full (leBytes128 q0 ++ leBytes128 q1) ∗
      CliAddrDetached block name dev q0 q1) ⊢ CliAddressOwn block dst .full name dev := by
  rw [ptsTo_append (addr := dst) (by simp)]
  simpa only [ptsToU128, AtomSep.length_leBytes128, AtomSep.sepConj_assoc] using
    cliAddr_reattach_qpair block (dst := dst) (name := name) (dev := dev) (q0 := q0) (q1 := q1) hdst

theorem reaches_forget_u64_2 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (p w0 w1 : BitVec 64)
    (hperm : P ⊢ (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 16 ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; dsimp only [ptsToU64]
  refine reaches_forget_ptsTo p 8 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo (p + 8#64) 8 (by sep_frame; exact Entails.rfl) rfl ?_
  exact reaches_merge_uninit p 8 8 (by decide) (by sep_perm) hk

theorem reaches_reclaim_call56 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (callPtr tag : BitVec 64) (q0 q1 : BitVec 128) {tail16 : List (BitVec 8)} (htail : tail16.length = 16)
    (hperm : P ⊢ (ptsToU64 callPtr .full tag ∗ ptsToU128 (callPtr + 8#64) .full q0 ∗
      ptsToU128 (callPtr + 24#64) .full q1 ∗ ptsTo (callPtr + 40#64) .full tail16) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit callPtr 56 ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; dsimp only [ptsToU64, ptsToU128]
  refine reaches_forget_ptsTo callPtr 8 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo (callPtr + 8#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_merge_uninit callPtr 8 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (callPtr + 24#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_merge_uninit callPtr 24 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (callPtr + 40#64) 16 (by sep_frame; exact Entails.rfl) htail ?_
  exact reaches_merge_uninit callPtr 40 16 (by decide) (by sep_perm) hk

/-! ## 2. `Call::Recv` `me = none` Early-Exit Arm (`+0x07a4..+0x2c84`) -/

/-- `Call::Recv` when `resolveOwnAddress? entries st.identityOwn = none` (`rb.x21 = -1#64`). -/
theorem run_recv_none_07a4_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (ops : CliProtocolModelOps) (hops : CliHrmModelOps) (rb0 rb : MachineRegs)
    (spF sretPtr callPtr storesPtr inputPtr nextPtr : BitVec 64)
    (dqIn dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (rName : List (BitVec 8)) (rDev : BitVec 8) (st : StoresState) (input tape : List (BitVec 8))
    (paCur saCur physAvail slotsAvail remCap : Nat)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64)
    (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64) (hstack : 96 + m.freeStackNeed ≤ remCap)
    (hme : resolveOwnAddress? entries st.identityOwn = none)
    (hpa : physAvail - cliRunPhys ops hops input.length ≤ paCur)
    (hsa : slotsAvail - cliRunSlots ops hops input.length ≤ saCur)
    (hsp : rb.sp = spF) (hx19 : rb.x19 = storesPtr) (hx20 : rb.x20 = sretPtr)
    (hx21 : rb.x21 = vecNoneNicheWord) (hx25 : rb.x25 = callPtr) (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x07a4#64) (pl.atomAddr cliRunAtom.id + 0x2c84#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToUninit spF 10736 ∗ ptsToUninit sretPtr 344 ∗
        CliCallOwn m.Block callPtr .full (.recv rName rDev) ∗
        StoresOwn pl m.Block storesPtr .full st ∗ ptsTo inputPtr dqIn input ∗
        CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap paCur saCur)
      (∃ₛ rb1 : MachineRegs, ⌜rb1.sp = spF ∧ RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗ ptsToUninit spF 10736 ∗
        RunSpecPost m sretPtr callPtr storesPtr inputPtr dqIn dqFs dqTape entries input
          (physAvail - cliRunPhys ops hops input.length)
          (slotsAvail - cliRunSlots ops hops input.length)
          (cliRunEval hops entries (.recv rName rDev) st input tape)) := by
  unfold ReachesAt
  have h220_bnd : (spF + 0x220#64).toNat + 32 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (0x220#64 : BitVec 64).toNat = 0x220 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have hrb : rb = { rb with sp := spF, x19 := storesPtr, x20 := sretPtr, x21 := vecNoneNicheWord, x25 := callPtr } := by
    cases rb; dsimp only at hsp hx19 hx20 hx21 hx25; rw [hsp, hx19, hx20, hx21, hx25]
  rw [hrb]; dsimp only [CliCallOwn]; sym_open_inv as ⟨tail16, _, htail16⟩
  sep_rw [cliAddr_detach_qpair m.Block (callPtr + 8#64) rName rDev]; sym_open_inv as ⟨q0, q1, _, _⟩
  rw [ptsToUninit_add (addr := spF) (m := 0x220) (n := 10736 - 0x220) (by decide),
      ptsToUninit_add (addr := spF + 0x220#64) (m := 32) (n := 10736 - 0x240) (by decide),
      ptsToUninit_add (addr := sretPtr) (m := 8) (n := 336) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x07b4
  refine reaches_reclaim_call56 callPtr (speTagBaseWord + 3#64) q0 q1 htail16 (by sep_frame; exact Entails.rfl) ?_
  sep_rw [cliAddr_reattach_stp m.Block (dst := spF + 0x220#64) (name := rName) (dev := rDev) (q0 := q0) (q1 := q1) h220_bnd]
  refine reaches_open_cliAddr_raw m.Block (spF + 0x220#64) rName rDev (by sep_frame; exact Entails.rfl) fun pCap pPtr hp63 _ => ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x0874
  refine reaches_pack_err_sret pl m.Block sretPtr hsret (by sep_frame; exact Entails.rfl) ?_
  sym_step; sym_bind_regs rbE
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (run_err_cleanup_1008_at m rb0 rbE spF storesPtr pPtr pCap st paCur saCur remCap
      hpl.storesDrop (cliAllLoadedCtx_to_storesDrop hctx) hrt hm hsp_al hsp_bnd hstack hp63 rfl rfl hsimd) ?_
  sym_open_inv as ⟨rb1, hsp1, hsimd1⟩; refine reaches_drop_ro ctx (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64_2 (spF + 0x220#64) (BitVec.ofNat 64 pCap) pPtr
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x220#64) 16 16 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x220#64) 32 (10736 - 0x240) (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x220 (10736 - 0x220) (by decide) (by sep_frame; exact Entails.rfl) ?_
  rw [show cliRunEval hops entries (.recv rName rDev) st input tape = .err by simp [cliRunEval, hme]]
  have hpack := pack_runSpecPost_err m (sretPtr := sretPtr) (callPtr := callPtr)
    (storesPtr := storesPtr) (inputPtr := inputPtr) (np' := nextPtr) (dqIn := dqIn) (dqFs := dqFs)
    (dqTape := dqTape) (entries := entries) (input := input) (tp' := tape) hpa hsa
  dsimp only [RunPassthroughFrame] at hpack
  refine Reaches.mono_pre (by sep_rw [hpack]; exact Entails.rfl) ?_; sym_pack_post [rb1]

/-! ## 3. Shared Post-Decrypt Continuation (`+0x0d94..+0x2c84`) -/

set_option maxHeartbeats 400000 in
private theorem run_recv_post_decrypt_none_0d94_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (rb0 rb : MachineRegs) (spF sretPtr storesPtr lPtr pPtr : BitVec 64) (lCap pCap : Nat)
    (st' : StoresState) (pa sa remCap : Nat)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64)
    (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64) (hstack : 96 + m.freeStackNeed ≤ remCap)
    (hl63 : lCap < 2 ^ 63) (hp63 : pCap < 2 ^ 63)
    (hsp : rb.sp = spF) (hx19 : rb.x19 = storesPtr) (hx20 : rb.x20 = sretPtr)
    (hx21 : rb.x21 = BitVec.ofNat 64 lCap) (hx26 : rb.x26 = spF + 0x4d0#64) (hx28 : rb.x28 = lPtr)
    (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x0d94#64) (pl.atomAddr cliRunAtom.id + 0x2c84#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗
        regsOwn rb ∗ StackBelow spF remCap ∗ ptsToUninit (spF + 0x208#64) 24 ∗
        ptsToU64 (spF + 0x220#64) .full (BitVec.ofNat 64 pCap) ∗
        ptsToU64 (spF + 0x228#64) .full pPtr ∗
        PollReadyVecResultOwn m.Block (spF + 0x320#64) none ∗
        ptsToUninit (spF + 0x380#64) 16 ∗ ptsToUninit (spF + 0x4d0#64) 344 ∗
        RawHeapBuf m.Block lCap lPtr ∗ RawHeapBuf m.Block pCap pPtr ∗
        ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st' ∗ m.Heap pa sa)
      (∃ₛ rb1 : MachineRegs, ⌜rb1.sp = spF ∧ RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x208#64) 24 ∗
        ptsToU64 (spF + 0x220#64) .full (BitVec.ofNat 64 pCap) ∗
        ptsToU64 (spF + 0x228#64) .full pPtr ∗
        ptsToUninit (spF + 0x320#64) 48 ∗ ptsToUninit (spF + 0x380#64) 16 ∗
        ptsToUninit (spF + 0x4d0#64) 344 ∗
        CliRunResultOwn pl m.Block sretPtr none ∗
        ptsToUninit storesPtr 320 ∗ m.Heap pa sa) := by
  unfold ReachesAt
  have hpl_d := hpl.storesDrop; have hctx_d := cliAllLoadedCtx_to_storesDrop hctx
  have v0fe8 := hpl_d.no_veneers cliRunAtom.id 0x0fe8
  have b4d0 := (aligned_off_props (base := spF) (off := 0x4d0) (sz := 48) (by omega) (by decide) (by decide) (by omega) (Or.inr (by decide))).2.2
  have hrb : rb = { rb with sp := spF, x19 := storesPtr, x20 := sretPtr,
                            x21 := BitVec.ofNat 64 lCap, x26 := spF + 0x4d0#64, x28 := lPtr } := by
    cases rb; dsimp only at hsp hx19 hx20 hx21 hx26 hx28; rw [hsp, hx19, hx20, hx21, hx26, hx28]
  rw [hrb]; dsimp only [PollReadyVecResultOwn]
  sep_rw [speAnyOwn_detach6 m.Block (spF + 0x320#64)]
  sym_open_inv as ⟨w0, w1, w2, w3, w4, w5, _, hw_ne2, hw_ne3⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hq12 := ptsToU64_pair_u128 (spF + 0x328#64) w1 w2
  have hq45 := ptsToU64_pair_u128 (spF + 0x340#64) w4 w5
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hq12 hq45
  sep_rw [Entails.of_eq hq12]; sep_rw [Entails.of_eq hq45]
  rw [ptsToUninit_add (addr := spF + 0x4d0#64) (m := 48) (n := 296) (by decide),
      ptsToUninit_add (addr := spF + 0x4d0#64) (m := 8) (n := 40) (by decide),
      ptsToUninit_add (m := 16) (n := 24) (by decide),
      ptsToUninit_add (m := 8) (n := 16) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps to 0x0d9c; sym_branch hb3
  · exfalso; apply hw_ne3; have h := beq_iff_eq.mp hb3; bv_omega
  · sym_steps to 0x0da4; sym_branch hb2
    · sym_steps to 0x0fe8
      have hd12 := (ptsToU64_pair_u128 (spF + 0x4d8#64) w1 w2).symm
      have hd45 := (ptsToU64_pair_u128 (spF + 0x4f0#64) w4 w5).symm
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hd12 hd45
      sep_rw [Entails.of_eq hd12]; sep_rw [Entails.of_eq hd45]
      have hre := speAnyOwn_reattach6 m.Block (dst := spF + 0x4d0#64) (w0 := w0) (w1 := w1) (w2 := w2)
        (w3 := w3) (w4 := w4) (w5 := w5) b4d0
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hre; sep_rw [hre]
      refine reaches_forget_ptsTo (spF + 0x320#64) 8 (by dsimp (config := { failIfUnchanged := false }) only [ptsToU64]; sep_frame; exact Entails.rfl) rfl ?_
      refine reaches_forget_ptsTo (spF + 0x328#64) 16 (by dsimp (config := { failIfUnchanged := false }) only [ptsToU128]; sep_frame; exact Entails.rfl) rfl ?_
      refine reaches_merge_uninit (spF + 0x320#64) 8 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_ptsTo (spF + 0x338#64) 8 (by sep_frame; exact Entails.rfl) rfl ?_
      refine reaches_merge_uninit (spF + 0x320#64) 24 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_ptsTo (spF + 0x340#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
      refine reaches_merge_uninit (spF + 0x320#64) 32 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      sym_call (cli_drop_glue_spe_any_atom_ok m (spF + 0x4d0#64) pa sa hpl_d hctx_d hrt hm)
      have hcs_sp := ‹CalleeSavedPreserved _ _›; sym_bind_regs rbS
      refine reaches_merge_uninit (spF + 0x4d0#64) 48 296 (by decide)
        (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      exact reaches_bind_framed (by sep_frame; exact Entails.rfl)
        (run_err_cleanup_0fec_at m rb0 rbS spF sretPtr storesPtr lPtr pPtr lCap pCap
          st' pa sa remCap hpl_d hctx_d hrt hm hsp_al hsp_bnd hsret hstack hl63 hp63
          rfl rfl rfl rfl rfl (runSimdSaved_step hcs_sp hsimd))
        (by sym_open_inv as ⟨rb1, hsp1, hsimd1⟩; sym_pack_post [rb1])
    · exfalso; apply hw_ne2
      have h : w0 + 2#64 = 0#64 := by simpa using hb2
      change w0 = -2#64; bv_omega

set_option maxHeartbeats 400000 in
private theorem run_recv_post_decrypt_some_0d94_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (rb0 rb : MachineRegs) (spF sretPtr storesPtr lPtr pPtr : BitVec 64) (lCap pCap : Nat)
    (st' : StoresState) (pt : List (BitVec 8)) (pa sa remCap : Nat)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64)
    (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64) (hstores : storesPtr.toNat + 320 ≤ 2 ^ 64)
    (hstack : 96 + m.freeStackNeed ≤ remCap) (hl63 : lCap < 2 ^ 63) (hp63 : pCap < 2 ^ 63)
    (hsp : rb.sp = spF) (hx19 : rb.x19 = storesPtr) (hx20 : rb.x20 = sretPtr)
    (hx21 : rb.x21 = BitVec.ofNat 64 lCap) (hx26 : rb.x26 = spF + 0x4d0#64) (hx28 : rb.x28 = lPtr)
    (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x0d94#64) (pl.atomAddr cliRunAtom.id + 0x2c84#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗
        regsOwn rb ∗ StackBelow spF remCap ∗ ptsToUninit (spF + 0x208#64) 24 ∗
        ptsToU64 (spF + 0x220#64) .full (BitVec.ofNat 64 pCap) ∗
        ptsToU64 (spF + 0x228#64) .full pPtr ∗
        PollReadyVecResultOwn m.Block (spF + 0x320#64) (some pt) ∗
        ptsToUninit (spF + 0x380#64) 16 ∗ ptsToUninit (spF + 0x4d0#64) 344 ∗
        RawHeapBuf m.Block lCap lPtr ∗ RawHeapBuf m.Block pCap pPtr ∗
        ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st' ∗ m.Heap pa sa)
      (∃ₛ rb1 : MachineRegs, ⌜rb1.sp = spF ∧ RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x208#64) 24 ∗
        ptsToU64 (spF + 0x220#64) .full (BitVec.ofNat 64 pCap) ∗
        ptsToU64 (spF + 0x228#64) .full pPtr ∗
        ptsToUninit (spF + 0x320#64) 48 ∗ ptsToUninit (spF + 0x380#64) 16 ∗
        ptsToUninit (spF + 0x4d0#64) 344 ∗
        CliRunResultOwn pl m.Block sretPtr (some (st', pt)) ∗
        ptsToUninit storesPtr 320 ∗ m.Heap pa sa) := by
  unfold ReachesAt
  have hpl_d := hpl.storesDrop
  have hctx_mc : ctx ⊢ CodeAtomLoaded memcpyAtom pl :=
    Entails.trans (cliAllLoadedCtx_to_mainCore hctx) (by unfold LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliMainCoreLoadedCtx; sep_cancel)
  have v0ddc := hpl_d.no_veneers cliRunAtom.id 0x0ddc
  have b208 := (aligned_off_props (base := spF) (off := 0x208) (sz := 24) (by omega) (by decide) (by decide) (by omega) (Or.inr (by decide))).2.2
  have hrb : rb = { rb with sp := spF, x19 := storesPtr, x20 := sretPtr,
                            x21 := BitVec.ofNat 64 lCap, x26 := spF + 0x4d0#64, x28 := lPtr } := by
    cases rb; dsimp only at hsp hx19 hx20 hx21 hx26 hx28; rw [hsp, hx19, hx20, hx21, hx26, hx28]
  rw [hrb]; dsimp only [PollReadyVecResultOwn]
  sym_open_inv as ⟨tail16, _, htail16⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [rustVecU8Own_open_slice m.Block (spF + 0x328#64) .full pt]
  sym_open_inv as ⟨ptCap, ptPtr, _, hpt_le, hpt63, hpt_ne, hpt_bnd, _⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hq_pt := ptsToU64_pair_u128 (spF + 0x330#64) ptPtr (BitVec.ofNat 64 pt.length)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hq_pt; sep_rw [Entails.of_eq hq_pt]
  rw [ptsToUninit_add (addr := spF + 0x208#64) (m := 8) (n := 16) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hpt_ne_neg1 : BitVec.ofNat 64 ptCap + 1#64 ≠ 0#64 := by bv_omega
  sym_steps to 0x0db8; sym_branch hb1
  · exfalso; exact hpt_ne_neg1 (beq_iff_eq.mp hb1)
  · sym_steps to 0x0dcc
    have hd_pt := (ptsToU64_pair_u128 (spF + 0x210#64) ptPtr (BitVec.ofNat 64 pt.length)).symm
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hd_pt; sep_rw [Entails.of_eq hd_pt]
    have hclose_pt := rustVecU8Own_close_slice m.Block (hdrPtr := spF + 0x208#64) (bufPtr := ptPtr)
      (cap := ptCap) (dq := .full) (bs := pt) b208 hpt_le hpt63 hpt_ne hpt_bnd
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hclose_pt; sep_rw [hclose_pt]
    refine reaches_forget_u64_2 (spF + 0x320#64) resultOkNeg2Word (BitVec.ofNat 64 ptCap)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo (spF + 0x330#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
    refine reaches_merge_uninit (spF + 0x320#64) 16 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo (spF + 0x340#64) 16 (by sep_frame; exact Entails.rfl) htail16 ?_
    refine reaches_merge_uninit (spF + 0x320#64) 32 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo (spF + 0x380#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
    sym_bind_regs rbPreM
    have h_me : ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x0dcc#64) (pl.atomAddr cliRunAtom.id + 0x0de0#64)
        (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rbPreM ∗
          StackBelow spF remCap ∗ RawHeapBuf m.Block lCap lPtr ∗ m.Heap pa sa)
        (∃ₛ rM : MachineRegs, ⌜rM.sp = spF ∧ rM.x19 = storesPtr ∧ rM.x20 = sretPtr ∧ RunSimdSaved rb0 rM⌝ ∗
          ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rM ∗ StackBelow spF remCap ∗ m.Heap pa sa) := by
      unfold ReachesAt; sym_branch hcbzL
      · have hz : lCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcbzL
        subst hz; rw [rawHeapBuf_zero]; sym_bind_regs rM; sym_pack_post [rM]
      · have hnz : lCap ≠ 0 := fun h0 => by subst h0; simp at hcbzL
        refine reaches_raw_ne_zero m.Block lPtr hnz (by sep_frame; exact Entails.rfl) fun _ => ?_
        sym_steps to 0x0ddc
        sym_call (dealloc_no_refund_in_runtime_ctx m lPtr lCap pa sa hpl_d hrt hm)
        have hcsM := ‹CalleeSavedPreserved _ _›; sym_bind_regs rM
        have hsimdM : RunSimdSaved rb0 rM := runSimdSaved_step hcsM hsimd
        sym_pack_post [rM]
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl) h_me ?_
    sym_open_inv as ⟨rM, hspM, hx19M, hx20M, hsimdM⟩
    have hrM : rM = { rM with sp := spF, x19 := storesPtr, x20 := sretPtr } := by
      cases rM; dsimp only at hspM hx19M hx20M; rw [hspM, hx19M, hx20M]
    rw [hrM]; sym_steps to 0x0de4; sym_branch hcbzP
    · have hzP : pCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcbzP
      subst hzP; rw [rawHeapBuf_zero]; sep_rw [hctx_mc]
      refine reaches_drop_ro ctx (by sep_frame; exact Entails.rfl) ?_
      sym_bind_regs rP
      exact reaches_bind_framed (by sep_frame; try exact Entails.rfl)
        (run_ok_memcpy_0f8c_at m rb0 rP spF sretPtr storesPtr st' pt remCap
          hpl.hrm hsp_al hsp_bnd hsret hstores rfl rfl rfl hsimdM)
        (by sym_open_inv as ⟨rb1, h1, h2⟩; sym_pack_post [rb1])
    · have hnzP : pCap ≠ 0 := fun h0 => by subst h0; simp at hcbzP
      refine reaches_raw_ne_zero m.Block pPtr hnzP (by sep_frame; exact Entails.rfl) fun hp_ne => ?_
      sep_rw [hctx_mc]; sym_steps to 0x0f84; sym_bind_regs rP
      exact reaches_bind_framed (by sep_frame; try exact Entails.rfl)
        (run_ok_dealloc_0f84_at m rb0 rP spF sretPtr storesPtr pPtr pCap st' pt pa sa remCap
          hpl.hrm hpl_d hrt hm hsp_al hsp_bnd hsret hstores (by omega) rfl rfl rfl rfl hp_ne hsimdM)
        (by sym_open_inv as ⟨rb1, h1, h2⟩; sym_pack_post [rb1])

/-- Shared `+0x0d94..+0x2c84` continuation after `decrypt_signal` or `decrypt_prekey` and message drop. -/
theorem run_recv_post_decrypt_0d94_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (rb0 rb : MachineRegs) (spF sretPtr storesPtr lPtr pPtr : BitVec 64) (lCap pCap : Nat)
    (st' : StoresState) (optPt : Option (List (BitVec 8))) (pa sa remCap : Nat)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64)
    (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64) (hstores : storesPtr.toNat + 320 ≤ 2 ^ 64)
    (hstack : 96 + m.freeStackNeed ≤ remCap) (hl63 : lCap < 2 ^ 63) (hp63 : pCap < 2 ^ 63)
    (hsp : rb.sp = spF) (hx19 : rb.x19 = storesPtr) (hx20 : rb.x20 = sretPtr)
    (hx21 : rb.x21 = BitVec.ofNat 64 lCap) (hx26 : rb.x26 = spF + 0x4d0#64) (hx28 : rb.x28 = lPtr)
    (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x0d94#64) (pl.atomAddr cliRunAtom.id + 0x2c84#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗
        regsOwn rb ∗ StackBelow spF remCap ∗ ptsToUninit (spF + 0x208#64) 24 ∗
        ptsToU64 (spF + 0x220#64) .full (BitVec.ofNat 64 pCap) ∗
        ptsToU64 (spF + 0x228#64) .full pPtr ∗
        PollReadyVecResultOwn m.Block (spF + 0x320#64) optPt ∗
        ptsToUninit (spF + 0x380#64) 16 ∗ ptsToUninit (spF + 0x4d0#64) 344 ∗
        RawHeapBuf m.Block lCap lPtr ∗ RawHeapBuf m.Block pCap pPtr ∗
        ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st' ∗ m.Heap pa sa)
      (∃ₛ rb1 : MachineRegs, ⌜rb1.sp = spF ∧ RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x208#64) 24 ∗
        ptsToU64 (spF + 0x220#64) .full (BitVec.ofNat 64 pCap) ∗
        ptsToU64 (spF + 0x228#64) .full pPtr ∗
        ptsToUninit (spF + 0x320#64) 48 ∗ ptsToUninit (spF + 0x380#64) 16 ∗
        ptsToUninit (spF + 0x4d0#64) 344 ∗
        CliRunResultOwn pl m.Block sretPtr (optPt.map fun pt => (st', pt)) ∗
        ptsToUninit storesPtr 320 ∗ m.Heap pa sa) := by
  cases optPt with
  | none =>
    dsimp only [Option.map]
    exact run_recv_post_decrypt_none_0d94_at (ctx := ctx) m rb0 rb spF sretPtr storesPtr lPtr pPtr lCap pCap
      st' pa sa remCap hpl hctx hrt hm hsp_al hsp_bnd hsret hstack hl63 hp63 hsp hx19 hx20 hx21 hx26 hx28 hsimd
  | some pt =>
    dsimp only [Option.map]
    exact run_recv_post_decrypt_some_0d94_at (ctx := ctx) m rb0 rb spF sretPtr storesPtr lPtr pPtr lCap pCap
      st' pt pa sa remCap hpl hctx hrt hm hsp_al hsp_bnd hsret hstores hstack hl63 hp63 hsp hx19 hx20 hx21 hx26 hx28 hsimd

end LibsignalBinary.Proofs.Cli.MainRunRecv1
