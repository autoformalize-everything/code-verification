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
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.HrmSpecs
public import LibsignalBinary.Proofs.Cli.MainRunDefs
public import LibsignalBinary.Proofs.Cli.MainRunEpilogue1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunInit1 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.ParseDefs
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.MainRunReloc
import LibsignalBinary.Proofs.Cli.MainRunReloc2
import LibsignalBinary.Proofs.Cli.MainRunBundleLeaves

/-!
# `libsignal_cli::run` `Call::Init` Error-Unwind Stages & Frame Helpers (`Cli.MainRunInit2`)

Proves `run_init_err_2b28_at`, `run_init_err_2adc_at`, `run_init_err_2aa8_at`, SROA bit/slice
helpers, `InitFrame2Gap`, `InitBundlePass`, and `reaches_finish_{2bf0,2b78,2b28,2adc}` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainRunInit2

open Arm64
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (
  SepProp SepPersistent CalleeSavedPreserved Dfrac Entails Reaches ReachesAt MachineRegs
  regsOwn StackBelow emp ptsTo ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  ptsTo_append ptsToUninit_add fdCredit fsEntries
  sepConj_emp sepConj_assoc sepConj_mono_right
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (speTagBaseWord)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.ParseDefs (ofLe32 splitId splitSigned)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (
  CliStoresDropPlacement CliStoresDropLoadedCtx freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_in_runtime_ctx reaches_bind_framed reaches_forget_ptsTo reaches_merge_uninit ofNat64_eq_zero_iff
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CliAddressOwn StoresState StoresOwn CliRunResultOwn CliHwStorageInv)
open LibsignalBinary.Proofs.Cli.HrmSpecs (cliRunAtom)
open LibsignalBinary.Proofs.Cli.MainRunDefs (VecU8Tail)
open LibsignalBinary.Proofs.Cli.MainRunReloc (SpeDetached6)
open LibsignalBinary.Proofs.Cli.MainRunReloc2 (reaches_open_cliAddr_raw)
open LibsignalBinary.Proofs.Cli.MainRunBundleLeaves (
  reaches_drop_ro len_leBytes64 ptsToU64_pair_eq readSlice_leBytes64_pair
)
open LibsignalBinary.Proofs.Cli.MainRunEpilogue1 (
  RunSimdSaved runSimdSaved_step RunSpecPost RunPassthroughFrame pack_runSpecPost_err
  RawHeapBuf rawHeapBuf_zero reaches_raw_ne_zero reaches_vecTail_to_raw
)
open LibsignalBinary.Proofs.Cli.MainRunInit1 (
  reaches_forget_u64 reaches_forget_u32 reaches_forget_u64_2 reaches_forget_u64_3
  SroaSpe2bf0 SroaSpe2b78 SroaSpe2adc SroaSpe2aa8 pack_spe_string_detached6
  liftRunSymOk reaches_enter_cliRunSub reaches_exit_cliRunSub
  cliRunSub2aa8Atom cliRunSub2aa8Atom_ok run_init_err_2bf0_at run_init_err_2b78_at
)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (shiftAtomPl_no_veneers)
attribute [local irreducible] CliHwStorageInv

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 readSlice_leBytes64_pair

/-! ## 1. Error-Unwind Stages `+0x2b28` & `+0x2adc` -/

theorem run_init_err_2b28_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (rb0 rb : MachineRegs)
    (spF sretPtr storesPtr sPtr rPtr lPtr bPtr pPtr : BitVec 64) (sCap rCap lCap bCap pCap : Nat)
    (w0 w1 w2 w3 w4 w5 : BitVec 64) (st : StoresState) (pa sa remCap : Nat)
    (hpl_d : CliStoresDropPlacement pl) (hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64)
    (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64) (hstack : 96 + m.freeStackNeed ≤ remCap)
    (hs63 : sCap < 2 ^ 63) (hr63 : rCap < 2 ^ 63) (hl63 : lCap < 2 ^ 63) (hb63 : bCap < 2 ^ 63) (hp63 : pCap < 2 ^ 63)
    (hsp : rb.sp = spF) (hx19 : rb.x19 = storesPtr) (hx20 : rb.x20 = sretPtr)
    (hx21 : rb.x21 = BitVec.ofNat 64 lCap) (hsroa : SroaSpe2b78 rb w0 w1 w2 w3 w4 w5) (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x2b28#64) (pl.atomAddr cliRunAtom.id + 0x2c84#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x4d0#64) 48 ∗ ptsToU64 (spF + 0x168#64) .full sPtr ∗
        ptsToU64 (spF + 0x170#64) .full (BitVec.ofNat 64 sCap) ∗ ptsToUninit (spF + 0x178#64) 8 ∗
        ptsToUninit (spF + 0x188#64) 16 ∗ ptsToU64 (spF + 0x198#64) .full (BitVec.ofNat 64 rCap) ∗
        ptsToU64 (spF + 0x1a0#64) .full rPtr ∗ ptsToUninit (spF + 0x1a8#64) 16 ∗
        ptsToU64 (spF + 0x1b8#64) .full lPtr ∗ ptsToU64 (spF + 0x1c0#64) .full (BitVec.ofNat 64 bCap) ∗
        ptsToU64 (spF + 0x1c8#64) .full bPtr ∗ ptsToU64 (spF + 0x2a0#64) .full (BitVec.ofNat 64 pCap) ∗
        ptsToU64 (spF + 0x2a8#64) .full pPtr ∗ SpeDetached6 m.Block w0 w1 w2 w3 w4 w5 ∗
        RawHeapBuf m.Block sCap sPtr ∗ RawHeapBuf m.Block rCap rPtr ∗ RawHeapBuf m.Block lCap lPtr ∗
        RawHeapBuf m.Block bCap bPtr ∗ RawHeapBuf m.Block pCap pPtr ∗
        ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗ m.Heap pa sa)
      (∃ₛ rb1 : MachineRegs, ⌜rb1.sp = spF ∧ RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x4d0#64) 48 ∗ ptsToUninit (spF + 0x168#64) 24 ∗
        ptsToUninit (spF + 0x188#64) 72 ∗ ptsToUninit (spF + 0x2a0#64) 16 ∗
        CliRunResultOwn pl m.Block sretPtr none ∗ ptsToUninit storesPtr 320 ∗ m.Heap pa sa) := by
  unfold ReachesAt
  have v0ac := shiftAtomPl_no_veneers (parentId := cliRunAtom.id)
    (subId := cliRunSub2aa8Atom.id) (startOff := 0x2aa8) hpl_d.no_veneers cliRunSub2aa8Atom.id 0x0ac
  rcases hsroa with ⟨hx12, hx10, hx23, hx27, hx16, hx2, hx15, hx14, hx28, hx11, hx13⟩
  have hrb : rb = { rb with sp := spF, x19 := storesPtr, x20 := sretPtr, x21 := BitVec.ofNat 64 lCap } := by
    cases rb; dsimp only at hsp hx19 hx20 hx21; rw [hsp, hx19, hx20, hx21]
  have hp16 := ptsToU64_pair_eq (spF + 0x168#64) sPtr (BitVec.ofNat 64 sCap)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp16; rw [hrb]; sep_rw [Entails.of_eq hp16]
  refine reaches_enter_cliRunSub cliRunSub2aa8Atom 0x2aa8 0x080 cliRunSub2aa8Atom_ok rfl (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x084; sym_branch hcbzS
  · have hs0 : sCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcbzS
    subst hs0; rw [rawHeapBuf_zero, AtomSep.emp_sepConj]
    refine reaches_exit_cliRunSub cliRunSub2aa8Atom 0x2aa8 0x0d0 0x2b78#64 rfl (by sep_frame; exact Entails.rfl) ?_
    rw [ptsToUninit_add (addr := spF + 0x188#64) (m := 8) (n := 8) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_bind_regs rbA
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
      (run_init_err_2b78_at m rb0 rbA spF sretPtr storesPtr rPtr lPtr bPtr pPtr rCap lCap bCap pCap
        w0 w1 w2 w3 w4 w5 st pa sa remCap hpl_d hctx_d hrt hm hsp_al hsp_bnd hsret hstack hr63 hl63 hb63 hp63
        rfl rfl rfl rfl ⟨hx12, hx10, hx23, hx27, hx16, hx2, hx15, hx14, hx28, hx11, hx13⟩ hsimd) ?_
    sym_open_inv as ⟨rb1, hsp1, hsimd1⟩
    refine reaches_forget_ptsTo (spF + 0x168#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
    refine reaches_merge_uninit (spF + 0x168#64) 16 8 (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x188#64) 8 8 (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x188#64) 16 56 (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    sym_pack_post [rb1]
  · have hs_ne : sCap ≠ 0 := fun h0 => by subst h0; simp at hcbzS
    refine reaches_raw_ne_zero m.Block sPtr hs_ne (by sep_frame; exact Entails.rfl) fun hs_ptr_ne => ?_
    sym_steps to 0x0ac
    sym_call (liftRunSymOk cliRunSub2aa8Atom 0x2aa8 (dealloc_no_refund_in_runtime_ctx m sPtr sCap pa sa hpl_d hrt hm))
    have hcs := ‹CalleeSavedPreserved _ _›; sym_steps to 0x0d0
    refine reaches_exit_cliRunSub cliRunSub2aa8Atom 0x2aa8 0x0d0 0x2b78#64 rfl (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo (spF + 0x168#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
    refine reaches_forget_ptsTo (spF + 0x188#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
    refine reaches_forget_ptsTo (spF + 0x1a8#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
    rw [ptsToUninit_add (addr := spF + 0x188#64) (m := 8) (n := 8) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_bind_regs rbA
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
      (run_init_err_2b78_at m rb0 rbA spF sretPtr storesPtr rPtr lPtr bPtr pPtr rCap lCap bCap pCap
        w0 w1 w2 w3 w4 w5 st pa sa remCap hpl_d hctx_d hrt hm hsp_al hsp_bnd hsret hstack hr63 hl63 hb63 hp63
        rfl rfl rfl rfl ⟨hx12, hx10, hx23, hx27, hx16, hx2, hx15, hx14, hx28, hx11, hx13⟩
        (runSimdSaved_step hcs hsimd)) ?_
    sym_open_inv as ⟨rb1, hsp1, hsimd1⟩
    refine reaches_merge_uninit (spF + 0x168#64) 16 8 (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x188#64) 8 8 (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x188#64) 16 56 (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    sym_pack_post [rb1]

theorem run_init_err_2adc_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (rb0 rb : MachineRegs)
    (spF sretPtr storesPtr kPtr sPtr rPtr lPtr bPtr pPtr : BitVec 64) (kCap sCap rCap lCap bCap pCap : Nat)
    (m188 w0 w1 w2 w3 w4 w5 : BitVec 64) (st : StoresState) (pa sa remCap : Nat)
    (hpl_d : CliStoresDropPlacement pl) (hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64)
    (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64) (hstack : 96 + m.freeStackNeed ≤ remCap)
    (hk63 : kCap < 2 ^ 63) (hs63 : sCap < 2 ^ 63) (hr63 : rCap < 2 ^ 63)
    (hl63 : lCap < 2 ^ 63) (hb63 : bCap < 2 ^ 63) (hp63 : pCap < 2 ^ 63)
    (hsp : rb.sp = spF) (hx1 : rb.x1 = BitVec.ofNat 64 kCap) (hx19 : rb.x19 = storesPtr)
    (hx20 : rb.x20 = sretPtr) (hx21 : rb.x21 = BitVec.ofNat 64 lCap) (hx26 : rb.x26 = kPtr)
    (hsroa : SroaSpe2adc rb m188 w0 w1 w2 w3 w4 w5) (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x2adc#64) (pl.atomAddr cliRunAtom.id + 0x2c84#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x4d0#64) 48 ∗ ptsToU64 (spF + 0x168#64) .full sPtr ∗
        ptsToU64 (spF + 0x170#64) .full (BitVec.ofNat 64 sCap) ∗ ptsToUninit (spF + 0x178#64) 8 ∗
        ptsToU64 (spF + 0x188#64) .full m188 ∗ ptsToUninit (spF + 0x190#64) 8 ∗
        ptsToU64 (spF + 0x198#64) .full (BitVec.ofNat 64 rCap) ∗
        ptsToU64 (spF + 0x1a0#64) .full rPtr ∗ ptsToUninit (spF + 0x1a8#64) 16 ∗
        ptsToU64 (spF + 0x1b8#64) .full lPtr ∗ ptsToU64 (spF + 0x1c0#64) .full (BitVec.ofNat 64 bCap) ∗
        ptsToU64 (spF + 0x1c8#64) .full bPtr ∗ ptsToU64 (spF + 0x2a0#64) .full (BitVec.ofNat 64 pCap) ∗
        ptsToU64 (spF + 0x2a8#64) .full pPtr ∗ SpeDetached6 m.Block w0 w1 w2 w3 w4 w5 ∗
        RawHeapBuf m.Block kCap kPtr ∗ RawHeapBuf m.Block sCap sPtr ∗ RawHeapBuf m.Block rCap rPtr ∗
        RawHeapBuf m.Block lCap lPtr ∗ RawHeapBuf m.Block bCap bPtr ∗ RawHeapBuf m.Block pCap pPtr ∗
        ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗ m.Heap pa sa)
      (∃ₛ rb1 : MachineRegs, ⌜rb1.sp = spF ∧ RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x4d0#64) 48 ∗ ptsToUninit (spF + 0x168#64) 24 ∗
        ptsToUninit (spF + 0x188#64) 72 ∗ ptsToUninit (spF + 0x2a0#64) 16 ∗
        CliRunResultOwn pl m.Block sretPtr none ∗ ptsToUninit storesPtr 320 ∗ m.Heap pa sa) := by
  unfold ReachesAt
  have v05c := shiftAtomPl_no_veneers (parentId := cliRunAtom.id)
    (subId := cliRunSub2aa8Atom.id) (startOff := 0x2aa8) hpl_d.no_veneers cliRunSub2aa8Atom.id 0x05c
  rcases hsroa with ⟨hx12, hx10, hx23, hx27, hx16, hm188, hx15, hx14, hx28, hx11, hx13⟩
  have hrb : rb = { rb with sp := spF, x1 := BitVec.ofNat 64 kCap, x19 := storesPtr,
                            x20 := sretPtr, x21 := BitVec.ofNat 64 lCap, x26 := kPtr } := by
    cases rb; dsimp only at hsp hx1 hx19 hx20 hx21 hx26; rw [hsp, hx1, hx19, hx20, hx21, hx26]
  rw [hrb]
  refine reaches_enter_cliRunSub cliRunSub2aa8Atom 0x2aa8 0x034 cliRunSub2aa8Atom_ok rfl (by sep_frame; exact Entails.rfl) ?_
  sym_branch hcbzK
  · have hk0 : kCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcbzK
    subst hk0; rw [rawHeapBuf_zero, AtomSep.emp_sepConj]; sym_steps to 0x080
    refine reaches_exit_cliRunSub cliRunSub2aa8Atom 0x2aa8 0x080 0x2b28#64 rfl (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x188#64) m188 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x188#64) 8 8 (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rbA
    exact reaches_bind_framed (by sep_frame; exact Entails.rfl)
      (run_init_err_2b28_at m rb0 rbA spF sretPtr storesPtr sPtr rPtr lPtr bPtr pPtr sCap rCap lCap bCap pCap
        w0 w1 w2 w3 w4 w5 st pa sa remCap hpl_d hctx_d hrt hm hsp_al hsp_bnd hsret hstack hs63 hr63 hl63 hb63 hp63
        rfl rfl rfl rfl ⟨hx12, hx10, hx23, hx27, hx16, hm188, hx15, hx14, hx28, hx11, hx13⟩ hsimd)
      (by sym_open_inv as ⟨rb1, h1, h2⟩; sym_pack_post [rb1])
  · have hk_ne : kCap ≠ 0 := fun h0 => by subst h0; simp at hcbzK
    refine reaches_raw_ne_zero m.Block kPtr hk_ne (by sep_frame; exact Entails.rfl) fun hk_ptr_ne => ?_
    sym_steps to 0x05c
    sym_call (liftRunSymOk cliRunSub2aa8Atom 0x2aa8 (dealloc_no_refund_in_runtime_ctx m kPtr kCap pa sa hpl_d hrt hm))
    have hcs := ‹CalleeSavedPreserved _ _›; sym_steps to 0x080
    refine reaches_exit_cliRunSub cliRunSub2aa8Atom 0x2aa8 0x080 0x2b28#64 rfl (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x188#64) m188 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x190#64) rb.x11 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo (spF + 0x1a8#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
    refine reaches_merge_uninit (spF + 0x188#64) 8 8 (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rbA
    exact reaches_bind_framed (by sep_frame; exact Entails.rfl)
      (run_init_err_2b28_at m rb0 rbA spF sretPtr storesPtr sPtr rPtr lPtr bPtr pPtr sCap rCap lCap bCap pCap
        w0 w1 w2 w3 w4 w5 st pa sa remCap hpl_d hctx_d hrt hm hsp_al hsp_bnd hsret hstack hs63 hr63 hl63 hb63 hp63
        rfl rfl rfl rfl ⟨hx12, hx10, hx23, hx27, hx16, hm188, hx15, hx14, hx28, hx11, hx13⟩
        (runSimdSaved_step hcs hsimd))
      (by sym_open_inv as ⟨rb1, h1, h2⟩; sym_pack_post [rb1])

/-! ## 2. Pure Bitvector SROA Lemmas, Slice Splitters, & `InitFrame2Gap` -/

theorem mov_lsr32_tr32 (w : BitVec 64) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 (BitVec.truncate 32 (w >>> 32))))) =
      (w >>> 32).truncate 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, show i < 64 by omega]

theorem mov_w_zext_tr32 (w : BitVec 64) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 (BitVec.truncate 32 w)))) =
      w.truncate 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, show i < 64 by omega]

theorem mov_w_zext_tr8 (w : BitVec 64) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 (BitVec.truncate 32 w)))) =
      w.truncate 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, show i < 64 by omega]

theorem mov_lsr56_tr8 (w : BitVec 64) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 (BitVec.truncate 32 (w >>> 56))))) =
      (w >>> 56).truncate 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, show i < 64 by omega]

theorem mov_lsr32_w_tr24 (w : BitVec 64) :
    BitVec.truncate 24 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 (BitVec.truncate 32 (w >>> 32))))) =
      (w >>> 32).truncate 24 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, show i < 64 by omega]

theorem lsr_w8_tr24 (w : BitVec 64) :
    BitVec.truncate 24 (BitVec.zeroExtend 64 (BitVec.truncate 32 w >>> 8)) = (w >>> 8).truncate 24 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi, show i < 64 by omega, show 8 + i < 32 by omega, show 8 + i < 64 by omega]

theorem mov_lsr_w8_tr24 (w : BitVec 64) :
    BitVec.truncate 24 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
        BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 w >>> 8)))))) =
      (w >>> 8).truncate 24 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi, show i < 64 by omega, show 8 + i < 32 by omega, show 8 + i < 64 by omega]

theorem lsr_hi32_24_tr8 (w : BitVec 64) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 ((w >>> 32).truncate 32)) >>> 24)) = (w >>> 56).truncate 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> (try omega) <;> simp

private theorem leBytes32_split_u64 (w : BitVec 64) :
    leBytes32 (w.truncate 32) ++ leBytes32 ((w >>> 32).truncate 32) = leBytes64 w := by
  have hb (a b : BitVec 8) (h : ∀ i < 8, a.getLsbD i = b.getLsbD i) : a = b := BitVec.eq_of_getLsbD_eq h
  dsimp only [leBytes32, leBytes64, List.cons_append, List.nil_append]
  repeat refine congrArg₂ List.cons (hb _ _ fun i hi => by rcases i with _|_ | _|_ | _|_ | _|_ | i <;> (try omega) <;> simp) ?_
  rfl

theorem ptsToU64_eq_u32_pair (p : BitVec 64) (dq : Dfrac) (w : BitVec 64) :
    ptsToU64 p dq w = (ptsToU32 p dq (w.truncate 32) ∗ ptsToU32 (p + 4#64) dq ((w >>> 32).truncate 32)) := by
  dsimp only [ptsToU64, ptsToU32]; rw [← leBytes32_split_u64 w, ptsTo_append (addr := p) (by simp)]; simp

theorem ptsTo_reg4_eq (p : BitVec 64) (b0 b1 b2 b3 : BitVec 8) :
    ptsTo p .full [b0, b1, b2, b3] = ptsToU32 p .full (ofLe32 b0 b1 b2 b3) := by
  have hle : leBytes32 (ofLe32 b0 b1 b2 b3) = [b0, b1, b2, b3] :=
    AtomSep.Pure.leBytes32_word32OfBytesLE (xs := [b0, b1, b2, b3]) (off := 0) (by simp)
  dsimp only [ptsToU32]; rw [hle]

theorem ptsTo_32_to_4u64 (p : BitVec 64) {bs : List (BitVec 8)} (h32 : bs.length = 32) :
    ptsTo p .full bs =
      (ptsToU64 p .full (word64OfBytesLE bs 0) ∗ ptsToU64 (p + 8#64) .full (word64OfBytesLE bs 8) ∗
       ptsToU64 (p + 16#64) .full (word64OfBytesLE bs 16) ∗ ptsToU64 (p + 24#64) .full (word64OfBytesLE bs 24)) := by
  have hcat : bs = leBytes64 (word64OfBytesLE bs 0) ++ (leBytes64 (word64OfBytesLE bs 8) ++
      (leBytes64 (word64OfBytesLE bs 16) ++ leBytes64 (word64OfBytesLE bs 24))) := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), AtomSep.Pure.leBytes64_word64OfBytesLE (by omega),
        AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), AtomSep.Pure.leBytes64_word64OfBytesLE (by omega),
        List.drop_zero, List.take_of_length_le (l := bs.drop 24) (by simp [h32])]
    have s0 := (List.take_append_drop 8 bs).symm
    have s1 : bs.drop 8 = (bs.drop 8).take 8 ++ bs.drop 16 := by
      (conv_lhs => rw [← List.take_append_drop 8 (bs.drop 8)]); rw [List.drop_drop]
    have s2 : bs.drop 16 = (bs.drop 16).take 8 ++ bs.drop 24 := by
      (conv_lhs => rw [← List.take_append_drop 8 (bs.drop 16)]); rw [List.drop_drop]
    rw [s2] at s1; rw [s1] at s0; exact s0
  (conv_lhs => rw [hcat]); repeat rw [ptsTo_append (by simp)]
  simp only [len_leBytes64, BitVec.add_assoc, BitVec.reduceAdd]; rfl

theorem splitSigned_eq {file keyRaw sig : List (BitVec 8)} {id : BitVec 32}
    (h : splitSigned file = some (id, keyRaw, sig)) :
    file = file.take 4 ++ keyRaw ++ sig ∧ (file.take 4).length = 4 ∧ sig.length = 64 ∧
      4 + keyRaw.length + 64 = file.length := by
  unfold splitSigned at h
  rcases file with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩ <;> dsimp only [splitId] at h <;> try contradiction
  split_ifs at h with hle
  injection h with hp; injection hp with _ hp; injection hp with hk hs; subst hk hs
  refine ⟨?_, rfl, by simp; omega, by simp; omega⟩
  have hcat := List.take_append_drop (rest.length - 64) rest
  dsimp only [List.take]; simp only [List.cons_append, List.nil_append]; rw [hcat]

theorem le128_w128_le128 (q : BitVec 128) :
    leBytes128 (word128OfBytesLE (leBytes128 q) 0) = leBytes128 q := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (xs := leBytes128 q) (off := 0) (by simp)]; simp

theorem le32_tr32_ze64 (b : BitVec 8) :
    leBytes32 (BitVec.truncate 32 (BitVec.zeroExtend 64 b)) = leBytes32 (b.zeroExtend 32) := by
  congr 1; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

theorem reachesAt_mono_post {onExit : ProcessOutcome → Prop} {pc endPc : BitVec 64}
    {P Q1 Q2 : SepProp} (h : Q1 ⊢ Q2) (hr : ReachesAt onExit pc endPc P Q1) :
    ReachesAt onExit pc endPc P Q2 :=
  Reaches.mono_post (fun _ => sepConj_mono_right _ h) hr

@[expose] def InitFrame2Gap (spF : BitVec 64) : SepProp :=
  ptsToUninit spF 0x130 ∗ ptsToUninit (spF + 0x1e0#64) 0x80 ∗
  ptsToUninit (spF + 0x270#64) 0x30 ∗ ptsToUninit (spF + 0x2c0#64) 0x210 ∗
  ptsToUninit (spF + 0x500#64) 0x1250 ∗ ptsToUninit (spF + 0x1780#64) 0xc30 ∗
  ptsToUninit (spF + 0x23e0#64) 0x610

theorem carve_init_frame2 (spF : BitVec 64) :
    (ptsToUninit spF 0x1d0 ∗ ptsToUninit (spF + 0x1e0#64) (10736 - 0x1e0)) ⊢
      ptsToUninit (spF + 0x130#64) 0x80 ∗ ptsToUninit (spF + 0x1b0#64) 8 ∗
      ptsToUninit (spF + 0x1b8#64) 8 ∗ ptsToUninit (spF + 0x1c0#64) 8 ∗
      ptsToUninit (spF + 0x1c8#64) 8 ∗ ptsToUninit (spF + 0x260#64) 16 ∗
      ptsToUninit (spF + 0x2a0#64) 32 ∗ ptsToUninit (spF + 0x4d0#64) 48 ∗
      ptsToUninit (spF + 0x1750#64) 48 ∗ ptsToUninit (spF + 0x23b0#64) 48 ∗ InitFrame2Gap spF := by
  dsimp only [InitFrame2Gap]
  rw [ptsToUninit_add (addr := spF) (m := 0x130) (n := 0xa0) (by decide),
      ptsToUninit_add (addr := spF + 0x130#64) (m := 0x80) (n := 0x20) (by decide),
      ptsToUninit_add (addr := (spF + 0x130#64) + 0x80#64) (m := 8) (n := 24) (by decide),
      ptsToUninit_add (addr := ((spF + 0x130#64) + 0x80#64) + 8#64) (m := 8) (n := 16) (by decide),
      ptsToUninit_add (addr := (((spF + 0x130#64) + 0x80#64) + 8#64) + 8#64) (m := 8) (n := 8) (by decide),
      ptsToUninit_add (addr := spF + 0x1e0#64) (m := 0x80) (n := 10736 - 0x260) (by decide),
      ptsToUninit_add (addr := (spF + 0x1e0#64) + 0x80#64) (m := 16) (n := 10736 - 0x270) (by decide),
      ptsToUninit_add (addr := ((spF + 0x1e0#64) + 0x80#64) + 16#64) (m := 0x30) (n := 10736 - 0x2a0) (by decide),
      ptsToUninit_add (addr := (((spF + 0x1e0#64) + 0x80#64) + 16#64) + 0x30#64) (m := 32) (n := 10736 - 0x2c0) (by decide),
      ptsToUninit_add (addr := ((((spF + 0x1e0#64) + 0x80#64) + 16#64) + 0x30#64) + 32#64) (m := 0x210) (n := 10736 - 0x4d0) (by decide),
      ptsToUninit_add (addr := (((((spF + 0x1e0#64) + 0x80#64) + 16#64) + 0x30#64) + 32#64) + 0x210#64) (m := 48) (n := 10736 - 0x500) (by decide),
      ptsToUninit_add (addr := ((((((spF + 0x1e0#64) + 0x80#64) + 16#64) + 0x30#64) + 32#64) + 0x210#64) + 48#64) (m := 0x1250) (n := 10736 - 0x1750) (by decide),
      ptsToUninit_add (addr := (((((((spF + 0x1e0#64) + 0x80#64) + 16#64) + 0x30#64) + 32#64) + 0x210#64) + 48#64) + 0x1250#64) (m := 48) (n := 10736 - 0x1780) (by decide),
      ptsToUninit_add (addr := ((((((((spF + 0x1e0#64) + 0x80#64) + 16#64) + 0x30#64) + 32#64) + 0x210#64) + 48#64) + 0x1250#64) + 48#64) (m := 0xc30) (n := 10736 - 0x23b0) (by decide),
      ptsToUninit_add (addr := (((((((((spF + 0x1e0#64) + 0x80#64) + 16#64) + 0x30#64) + 32#64) + 0x210#64) + 48#64) + 0x1250#64) + 48#64) + 0xc30#64) (m := 48) (n := 0x610) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

theorem reaches_merge_frame2_full {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (spF : BitVec 64) (qTail : BitVec 128)
    (hperm : P ⊢ (ptsToUninit (spF + 0x130#64) 0xa0 ∗ ptsToUninit (spF + 0x1d0#64) 16 ∗
      ptsToU128 (spF + 0x260#64) .full qTail ∗ ptsToUninit (spF + 0x2a0#64) 32 ∗
      ptsToUninit (spF + 0x4d0#64) 48 ∗ ptsToUninit (spF + 0x1750#64) 48 ∗
      ptsToUninit (spF + 0x23b0#64) 48 ∗ InitFrame2Gap spF) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit spF 10736 ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; dsimp only [InitFrame2Gap, ptsToU128]
  refine reaches_forget_ptsTo (spF + 0x260#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_merge_uninit spF 0x130 0xa0 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x1d0 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x1e0 0x80 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x260 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x270 0x30 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x2a0 32 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x2c0 0x210 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x4d0 48 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x500 0x1250 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x1750 48 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x1780 0xc30 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x23b0 48 (by decide) (by sep_frame; exact Entails.rfl) ?_
  dsimp only [Nat.reduceAdd]
  exact reaches_merge_uninit spF 0x23e0 0x610 (by decide) (by sep_frame) hk

/-! ## 3. Shared `InitBundlePass`, `InitErrPost`, & Error-Unwind Finishers -/

@[expose] def InitBundlePass (pl : LinkPlacement) {abortEnv : SepProp} (pan : Bool)
    (callPtr inputPtr nextPtr : BitVec 64) (dqIn dqTape : Dfrac)
    (input tape : List (BitVec 8)) (spF : BitVec 64) (qTail : BitVec 128) : SepProp :=
  ptsToUninit (spF + 0x1d0#64) 16 ∗ ptsToU128 (spF + 0x260#64) .full qTail ∗
  InitFrame2Gap spF ∗ ptsToUninit callPtr 56 ∗ ptsTo inputPtr dqIn input ∗
  CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ (if pan then abortEnv else emp)

@[expose] def InitErrPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (rb0 : MachineRegs) (spF sretPtr callPtr storesPtr inputPtr : BitVec 64)
    (dqIn dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (input : List (BitVec 8)) (physFloor slotsFloor remCap : Nat) : SepProp :=
  ∃ₛ rb1 : MachineRegs, ⌜rb1.sp = spF ∧ RunSimdSaved rb0 rb1⌝ ∗
    CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗ ptsToUninit spF 10736 ∗
    RunSpecPost m sretPtr callPtr storesPtr inputPtr dqIn dqFs dqTape entries input physFloor slotsFloor .err

theorem pack_overlap_spe6 {block : BitVec 64 → Nat → SepProp}
    {bufPtr w4 w5 : BitVec 64} {a b : List (BitVec 8)} {n : Nat}
    (ha : a.length = n - 8) (hb : b.length = 8) (hn8 : 8 < n) (hn63 : n < 2 ^ 63)
    (hne : bufPtr ≠ 0#64) (hbnd : bufPtr.toNat + n ≤ 2 ^ 64) :
    (ptsTo bufPtr .full a ∗ ptsTo (bufPtr + BitVec.ofNat 64 (n - 8)) .full b ∗ block bufPtr n) ⊢
      SpeDetached6 block (speTagBaseWord + 1#64) (BitVec.ofNat 64 n) bufPtr (BitVec.ofNat 64 n) w4 w5 := by
  have hlen : (a ++ b).length = n := by rw [List.length_append, ha, hb]; omega
  have happ := ptsTo_append (addr := bufPtr) (dq := .full) (bs1 := a) (bs2 := b) (by omega)
  rw [ha] at happ; rw [← sepConj_assoc, ← happ, ← hlen]
  exact pack_spe_string_detached6 (by omega) (by omega) hne (by omega)

theorem reaches_forget_u64_6 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (p w0 w1 w2 w3 w4 w5 : BitVec 64)
    (hperm : P ⊢ (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2 ∗
      ptsToU64 (p + 24#64) .full w3 ∗ ptsToU64 (p + 32#64) .full w4 ∗ ptsToU64 (p + 40#64) .full w5) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 48 ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  refine reaches_forget_u64_3 p w0 w1 w2 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64_3 (p + 24#64) w3 w4 w5 (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  exact reaches_merge_uninit p 24 24 (by decide) (by sep_frame) hk

theorem reaches_finish_err_post {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {abortEnv P : SepProp} (m : MallocngIface onExit pl) (pan : Bool) (rb0 rb1 : MachineRegs)
    (spF sretPtr callPtr storesPtr inputPtr nextPtr : BitVec 64) (qTail : BitVec 128)
    (dqIn dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (input tape : List (BitVec 8)) (physFloor slotsFloor pa sa remCap : Nat)
    (hpan : pan = false) (hpa : physFloor ≤ pa) (hsa : slotsFloor ≤ sa)
    (hsp1 : rb1.sp = spF) (hsimd1 : RunSimdSaved rb0 rb1)
    (hperm : P ⊢ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
      ptsToUninit (spF + 0x130#64) 0xa0 ∗ ptsToUninit (spF + 0x2a0#64) 32 ∗
      ptsToUninit (spF + 0x4d0#64) 48 ∗ ptsToUninit (spF + 0x1750#64) 48 ∗ ptsToUninit (spF + 0x23b0#64) 48 ∗
      CliRunResultOwn pl m.Block sretPtr none ∗ ptsToUninit storesPtr 320 ∗
      openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa sa ∗
      InitBundlePass pl (abortEnv := abortEnv) pan callPtr inputPtr nextPtr dqIn dqTape input tape spF qTail) :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x2c84#64) (pl.atomAddr cliRunAtom.id + 0x2c84#64)
      P (InitErrPost m rb0 spF sretPtr callPtr storesPtr inputPtr dqIn dqFs dqTape entries input
        physFloor slotsFloor remCap) := by
  unfold ReachesAt InitErrPost; refine Reaches.mono_pre hperm ?_
  subst hpan; dsimp only [InitBundlePass]; rw [show (if false = true then abortEnv else emp) = emp from rfl, sepConj_emp]
  refine reaches_merge_frame2_full spF qTail (by sep_frame; exact Entails.rfl) ?_
  have hpack := pack_runSpecPost_err m (sretPtr := sretPtr) (callPtr := callPtr) (storesPtr := storesPtr)
    (inputPtr := inputPtr) (np' := nextPtr) (dqIn := dqIn) (dqFs := dqFs) (dqTape := dqTape)
    (entries := entries) (input := input) (tp' := tape) hpa hsa
  dsimp only [RunPassthroughFrame] at hpack
  refine Reaches.mono_pre (by sep_rw [hpack]; exact Entails.rfl) ?_; sym_pack_post [rb1]

theorem reaches_finish_2bf0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortEnv : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (pan : Bool) (rb0 rb : MachineRegs)
    (spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr bPtr : BitVec 64) (lCap bCap : Nat) (qTail : BitVec 128)
    (w0 w1 w2 w3 w4 w5 : BitVec 64) (dqIn dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (rName lName input tape : List (BitVec 8)) (rDev : BitVec 8) (st : StoresState) (physFloor slotsFloor pa sa remCap : Nat)
    (hpl_d : CliStoresDropPlacement pl) (hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64)
    (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64) (hstack : 96 + m.freeStackNeed ≤ remCap)
    (hl_le : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63) (hl_ne : lPtr ≠ 0#64) (hl_bnd : lPtr.toNat + lCap ≤ 2 ^ 64)
    (hb63 : bCap < 2 ^ 63) (hpan : pan = false) (hpa : physFloor ≤ pa) (hsa : slotsFloor ≤ sa)
    (hsp : rb.sp = spF) (hx19 : rb.x19 = storesPtr) (hx20 : rb.x20 = sretPtr)
    (hx21 : rb.x21 = BitVec.ofNat 64 lCap) (hsroa : SroaSpe2bf0 rb w0 w1 w2 w3 w4 w5) (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x2bf0#64) (pl.atomAddr cliRunAtom.id + 0x2c84#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x130#64) 0x88 ∗ ptsToU64 (spF + 0x1b8#64) .full lPtr ∗
        ptsToU64 (spF + 0x1c0#64) .full (BitVec.ofNat 64 bCap) ∗ ptsToU64 (spF + 0x1c8#64) .full bPtr ∗
        CliAddressOwn m.Block (spF + 0x2a0#64) .full rName rDev ∗
        ptsToUninit (spF + 0x4d0#64) 48 ∗ ptsToUninit (spF + 0x1750#64) 48 ∗ ptsToUninit (spF + 0x23b0#64) 48 ∗
        SpeDetached6 m.Block w0 w1 w2 w3 w4 w5 ∗ ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
        RawHeapBuf m.Block bCap bPtr ∗ ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa sa ∗
        InitBundlePass pl (abortEnv := abortEnv) pan callPtr inputPtr nextPtr dqIn dqTape input tape spF qTail)
      (InitErrPost m rb0 spF sretPtr callPtr storesPtr inputPtr dqIn dqFs dqTape entries input physFloor slotsFloor remCap) := by
  unfold ReachesAt
  refine reaches_vecTail_to_raw m.Block lCap lPtr lName hl_le hl_ne hl_bnd (by sep_frame; exact Entails.rfl) ?_
  refine reaches_open_cliAddr_raw m.Block (spF + 0x2a0#64) rName rDev (by sep_frame; exact Entails.rfl) fun pCap pPtr hp63 _ => ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (run_init_err_2bf0_at m rb0 rb spF sretPtr storesPtr lPtr bPtr pPtr lCap bCap pCap w0 w1 w2 w3 w4 w5 st
      pa sa remCap hpl_d hctx_d hrt hm hsp_al hsp_bnd hsret hstack hl63 hb63 hp63 hsp hx19 hx20 hx21 hsroa hsimd) ?_
  sym_open_inv as ⟨rb1, hsp1, hsimd1⟩; refine reaches_drop_ro ctx (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x130#64) 0x88 24 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x2a0#64) 16 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  exact reaches_finish_err_post m pan rb0 rb1 spF sretPtr callPtr storesPtr inputPtr nextPtr qTail
    dqIn dqFs dqTape entries input tape physFloor slotsFloor pa sa remCap hpan hpa hsa hsp1 hsimd1 (by sep_frame)


theorem reaches_finish_2b78 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortEnv : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (pan : Bool) (rb0 rb : MachineRegs)
    (spF sretPtr callPtr storesPtr inputPtr nextPtr rPtr lPtr bPtr : BitVec 64) (rCap lCap bCap : Nat) (qTail : BitVec 128)
    (w0 w1 w2 w3 w4 w5 : BitVec 64) (dqIn dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (rName lName input tape : List (BitVec 8)) (rDev : BitVec 8) (st : StoresState) (physFloor slotsFloor pa sa remCap : Nat)
    (hpl_d : CliStoresDropPlacement pl) (hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64)
    (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64) (hstack : 96 + m.freeStackNeed ≤ remCap)
    (hr63 : rCap < 2 ^ 63) (hl_le : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63)
    (hl_ne : lPtr ≠ 0#64) (hl_bnd : lPtr.toNat + lCap ≤ 2 ^ 64)
    (hb63 : bCap < 2 ^ 63) (hpan : pan = false) (hpa : physFloor ≤ pa) (hsa : slotsFloor ≤ sa)
    (hsp : rb.sp = spF) (hx19 : rb.x19 = storesPtr) (hx20 : rb.x20 = sretPtr)
    (hx21 : rb.x21 = BitVec.ofNat 64 lCap) (hsroa : SroaSpe2b78 rb w0 w1 w2 w3 w4 w5) (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x2b78#64) (pl.atomAddr cliRunAtom.id + 0x2c84#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x130#64) 0x48 ∗ ptsToUninit (spF + 0x178#64) 8 ∗
        ptsToUninit (spF + 0x180#64) 8 ∗ ptsToUninit (spF + 0x188#64) 8 ∗ ptsToUninit (spF + 0x190#64) 8 ∗
        ptsToU64 (spF + 0x198#64) .full (BitVec.ofNat 64 rCap) ∗ ptsToU64 (spF + 0x1a0#64) .full rPtr ∗
        ptsToUninit (spF + 0x1a8#64) 16 ∗ ptsToU64 (spF + 0x1b8#64) .full lPtr ∗
        ptsToU64 (spF + 0x1c0#64) .full (BitVec.ofNat 64 bCap) ∗ ptsToU64 (spF + 0x1c8#64) .full bPtr ∗
        CliAddressOwn m.Block (spF + 0x2a0#64) .full rName rDev ∗
        ptsToUninit (spF + 0x4d0#64) 48 ∗ ptsToUninit (spF + 0x1750#64) 48 ∗ ptsToUninit (spF + 0x23b0#64) 48 ∗
        SpeDetached6 m.Block w0 w1 w2 w3 w4 w5 ∗ RawHeapBuf m.Block rCap rPtr ∗
        ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
        RawHeapBuf m.Block bCap bPtr ∗ ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa sa ∗
        InitBundlePass pl (abortEnv := abortEnv) pan callPtr inputPtr nextPtr dqIn dqTape input tape spF qTail)
      (InitErrPost m rb0 spF sretPtr callPtr storesPtr inputPtr dqIn dqFs dqTape entries input physFloor slotsFloor remCap) := by
  unfold ReachesAt
  refine reaches_vecTail_to_raw m.Block lCap lPtr lName hl_le hl_ne hl_bnd (by sep_frame; exact Entails.rfl) ?_
  refine reaches_open_cliAddr_raw m.Block (spF + 0x2a0#64) rName rDev (by sep_frame; exact Entails.rfl) fun pCap pPtr hp63 _ => ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (run_init_err_2b78_at m rb0 rb spF sretPtr storesPtr rPtr lPtr bPtr pPtr rCap lCap bCap pCap w0 w1 w2 w3 w4 w5 st
      pa sa remCap hpl_d hctx_d hrt hm hsp_al hsp_bnd hsret hstack hr63 hl63 hb63 hp63 hsp hx19 hx20 hx21 hsroa hsimd) ?_
  sym_open_inv as ⟨rb1, hsp1, hsimd1⟩; refine reaches_drop_ro ctx (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x130#64) 0x48 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x130#64) 0x50 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x130#64) 0x58 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x130#64) 0x60 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x130#64) 0x68 56 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x2a0#64) 16 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  exact reaches_finish_err_post m pan rb0 rb1 spF sretPtr callPtr storesPtr inputPtr nextPtr qTail
    dqIn dqFs dqTape entries input tape physFloor slotsFloor pa sa remCap hpan hpa hsa hsp1 hsimd1 (by sep_frame)


theorem reaches_finish_2b28 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortEnv : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (pan : Bool) (rb0 rb : MachineRegs)
    (spF sretPtr callPtr storesPtr inputPtr nextPtr sPtr rPtr lPtr bPtr : BitVec 64) (sCap rCap lCap bCap : Nat) (qTail : BitVec 128)
    (w0 w1 w2 w3 w4 w5 : BitVec 64) (dqIn dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (rName lName input tape : List (BitVec 8)) (rDev : BitVec 8) (st : StoresState) (physFloor slotsFloor pa sa remCap : Nat)
    (hpl_d : CliStoresDropPlacement pl) (hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64)
    (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64) (hstack : 96 + m.freeStackNeed ≤ remCap)
    (hs63 : sCap < 2 ^ 63) (hr63 : rCap < 2 ^ 63) (hl_le : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63)
    (hl_ne : lPtr ≠ 0#64) (hl_bnd : lPtr.toNat + lCap ≤ 2 ^ 64)
    (hb63 : bCap < 2 ^ 63) (hpan : pan = false) (hpa : physFloor ≤ pa) (hsa : slotsFloor ≤ sa)
    (hsp : rb.sp = spF) (hx19 : rb.x19 = storesPtr) (hx20 : rb.x20 = sretPtr)
    (hx21 : rb.x21 = BitVec.ofNat 64 lCap) (hsroa : SroaSpe2b78 rb w0 w1 w2 w3 w4 w5) (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x2b28#64) (pl.atomAddr cliRunAtom.id + 0x2c84#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x130#64) 0x38 ∗ ptsToU64 (spF + 0x168#64) .full sPtr ∗
        ptsToU64 (spF + 0x170#64) .full (BitVec.ofNat 64 sCap) ∗ ptsToUninit (spF + 0x178#64) 8 ∗
        ptsToUninit (spF + 0x180#64) 8 ∗ ptsToUninit (spF + 0x188#64) 16 ∗
        ptsToU64 (spF + 0x198#64) .full (BitVec.ofNat 64 rCap) ∗ ptsToU64 (spF + 0x1a0#64) .full rPtr ∗
        ptsToUninit (spF + 0x1a8#64) 16 ∗ ptsToU64 (spF + 0x1b8#64) .full lPtr ∗
        ptsToU64 (spF + 0x1c0#64) .full (BitVec.ofNat 64 bCap) ∗ ptsToU64 (spF + 0x1c8#64) .full bPtr ∗
        CliAddressOwn m.Block (spF + 0x2a0#64) .full rName rDev ∗
        ptsToUninit (spF + 0x4d0#64) 48 ∗ ptsToUninit (spF + 0x1750#64) 48 ∗ ptsToUninit (spF + 0x23b0#64) 48 ∗
        SpeDetached6 m.Block w0 w1 w2 w3 w4 w5 ∗ RawHeapBuf m.Block sCap sPtr ∗ RawHeapBuf m.Block rCap rPtr ∗
        ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
        RawHeapBuf m.Block bCap bPtr ∗ ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa sa ∗
        InitBundlePass pl (abortEnv := abortEnv) pan callPtr inputPtr nextPtr dqIn dqTape input tape spF qTail)
      (InitErrPost m rb0 spF sretPtr callPtr storesPtr inputPtr dqIn dqFs dqTape entries input physFloor slotsFloor remCap) := by
  unfold ReachesAt
  refine reaches_vecTail_to_raw m.Block lCap lPtr lName hl_le hl_ne hl_bnd (by sep_frame; exact Entails.rfl) ?_
  refine reaches_open_cliAddr_raw m.Block (spF + 0x2a0#64) rName rDev (by sep_frame; exact Entails.rfl) fun pCap pPtr hp63 _ => ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (run_init_err_2b28_at m rb0 rb spF sretPtr storesPtr sPtr rPtr lPtr bPtr pPtr sCap rCap lCap bCap pCap w0 w1 w2 w3 w4 w5 st
      pa sa remCap hpl_d hctx_d hrt hm hsp_al hsp_bnd hsret hstack hs63 hr63 hl63 hb63 hp63 hsp hx19 hx20 hx21 hsroa hsimd) ?_
  sym_open_inv as ⟨rb1, hsp1, hsimd1⟩; refine reaches_drop_ro ctx (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x130#64) 0x38 24 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x130#64) 0x50 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x130#64) 0x58 72 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x2a0#64) 16 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  exact reaches_finish_err_post m pan rb0 rb1 spF sretPtr callPtr storesPtr inputPtr nextPtr qTail
    dqIn dqFs dqTape entries input tape physFloor slotsFloor pa sa remCap hpan hpa hsa hsp1 hsimd1 (by sep_frame)


theorem reaches_finish_2adc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortEnv : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (pan : Bool) (rb0 rb : MachineRegs)
    (spF sretPtr callPtr storesPtr inputPtr nextPtr kPtr sPtr rPtr lPtr bPtr : BitVec 64)
    (kCap sCap rCap lCap bCap : Nat) (qTail : BitVec 128) (m188 w0 w1 w2 w3 w4 w5 : BitVec 64)
    (dqIn dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (rName lName input tape : List (BitVec 8)) (rDev : BitVec 8) (st : StoresState) (physFloor slotsFloor pa sa remCap : Nat)
    (hpl_d : CliStoresDropPlacement pl) (hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64)
    (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64) (hstack : 96 + m.freeStackNeed ≤ remCap)
    (hk63 : kCap < 2 ^ 63) (hs63 : sCap < 2 ^ 63) (hr63 : rCap < 2 ^ 63)
    (hl_le : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63) (hl_ne : lPtr ≠ 0#64) (hl_bnd : lPtr.toNat + lCap ≤ 2 ^ 64)
    (hb63 : bCap < 2 ^ 63) (hpan : pan = false) (hpa : physFloor ≤ pa) (hsa : slotsFloor ≤ sa)
    (hsp : rb.sp = spF) (hx1 : rb.x1 = BitVec.ofNat 64 kCap) (hx19 : rb.x19 = storesPtr)
    (hx20 : rb.x20 = sretPtr) (hx21 : rb.x21 = BitVec.ofNat 64 lCap) (hx26 : rb.x26 = kPtr)
    (hsroa : SroaSpe2adc rb m188 w0 w1 w2 w3 w4 w5) (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x2adc#64) (pl.atomAddr cliRunAtom.id + 0x2c84#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x130#64) 0x38 ∗ ptsToU64 (spF + 0x168#64) .full sPtr ∗
        ptsToU64 (spF + 0x170#64) .full (BitVec.ofNat 64 sCap) ∗ ptsToUninit (spF + 0x178#64) 8 ∗
        ptsToUninit (spF + 0x180#64) 8 ∗ ptsToU64 (spF + 0x188#64) .full m188 ∗
        ptsToUninit (spF + 0x190#64) 8 ∗ ptsToU64 (spF + 0x198#64) .full (BitVec.ofNat 64 rCap) ∗
        ptsToU64 (spF + 0x1a0#64) .full rPtr ∗ ptsToUninit (spF + 0x1a8#64) 16 ∗
        ptsToU64 (spF + 0x1b8#64) .full lPtr ∗ ptsToU64 (spF + 0x1c0#64) .full (BitVec.ofNat 64 bCap) ∗
        ptsToU64 (spF + 0x1c8#64) .full bPtr ∗ CliAddressOwn m.Block (spF + 0x2a0#64) .full rName rDev ∗
        ptsToUninit (spF + 0x4d0#64) 48 ∗ ptsToUninit (spF + 0x1750#64) 48 ∗ ptsToUninit (spF + 0x23b0#64) 48 ∗
        SpeDetached6 m.Block w0 w1 w2 w3 w4 w5 ∗ RawHeapBuf m.Block kCap kPtr ∗
        RawHeapBuf m.Block sCap sPtr ∗ RawHeapBuf m.Block rCap rPtr ∗
        ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
        RawHeapBuf m.Block bCap bPtr ∗ ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa sa ∗
        InitBundlePass pl (abortEnv := abortEnv) pan callPtr inputPtr nextPtr dqIn dqTape input tape spF qTail)
      (InitErrPost m rb0 spF sretPtr callPtr storesPtr inputPtr dqIn dqFs dqTape entries input physFloor slotsFloor remCap) := by
  unfold ReachesAt
  refine reaches_vecTail_to_raw m.Block lCap lPtr lName hl_le hl_ne hl_bnd (by sep_frame; exact Entails.rfl) ?_
  refine reaches_open_cliAddr_raw m.Block (spF + 0x2a0#64) rName rDev (by sep_frame; exact Entails.rfl) fun pCap pPtr hp63 _ => ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (run_init_err_2adc_at m rb0 rb spF sretPtr storesPtr kPtr sPtr rPtr lPtr bPtr pPtr kCap sCap rCap lCap bCap pCap
      m188 w0 w1 w2 w3 w4 w5 st pa sa remCap hpl_d hctx_d hrt hm hsp_al hsp_bnd hsret hstack
      hk63 hs63 hr63 hl63 hb63 hp63 hsp hx1 hx19 hx20 hx21 hx26 hsroa hsimd) ?_
  sym_open_inv as ⟨rb1, hsp1, hsimd1⟩; refine reaches_drop_ro ctx (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x130#64) 0x38 24 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x130#64) 0x50 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x130#64) 0x58 72 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x2a0#64) 16 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  exact reaches_finish_err_post m pan rb0 rb1 spF sretPtr callPtr storesPtr inputPtr nextPtr qTail
    dqIn dqFs dqTape entries input tape physFloor slotsFloor pa sa remCap hpan hpa hsa hsp1 hsimd1 (by sep_frame)

/-! ## 4. Error-Unwind Stage `+0x2aa8` (`opkFile` Free -> `+0x2adc`) -/

theorem run_init_err_2aa8_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (rb0 rb : MachineRegs)
    (spF sretPtr storesPtr oPtr kPtr sPtr rPtr lPtr bPtr pPtr : BitVec 64)
    (oCap kCap sCap rCap lCap bCap pCap : Nat) (m11c : BitVec 32)
    (m188 m190 m1b0 w0 w1 w2 w3 w4 w5 : BitVec 64) (st : StoresState) (pa sa remCap : Nat)
    (hpl_d : CliStoresDropPlacement pl) (hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64)
    (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64) (hstack : 96 + m.freeStackNeed ≤ remCap)
    (ho63 : oCap < 2 ^ 63) (hk63 : kCap < 2 ^ 63) (hs63 : sCap < 2 ^ 63) (hr63 : rCap < 2 ^ 63)
    (hl63 : lCap < 2 ^ 63) (hb63 : bCap < 2 ^ 63) (hp63 : pCap < 2 ^ 63)
    (hsp : rb.sp = spF) (hx19 : rb.x19 = storesPtr) (hx20 : rb.x20 = sretPtr)
    (hx21 : rb.x21 = BitVec.ofNat 64 lCap)
    (hsroa : SroaSpe2aa8 rb m11c m188 m190 m1b0 w1 w2 w3 w4) (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x2aa8#64) (pl.atomAddr cliRunAtom.id + 0x2c84#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x4d0#64) 48 ∗
        ptsToU64 (spF + 0x110#64) .full (BitVec.ofNat 64 oCap) ∗ ptsToUninit (spF + 0x118#64) 4 ∗
        ptsToU32 (spF + 0x11c#64) .full m11c ∗ ptsToU64 (spF + 0x120#64) .full oPtr ∗
        ptsToU64 (spF + 0x128#64) .full kPtr ∗
        ptsToU64 (spF + 0x150#64) .full (BitVec.ofNat 64 kCap) ∗ ptsToU64 (spF + 0x158#64) .full w0 ∗
        ptsToU64 (spF + 0x168#64) .full sPtr ∗ ptsToU64 (spF + 0x170#64) .full (BitVec.ofNat 64 sCap) ∗
        ptsToUninit (spF + 0x178#64) 8 ∗ ptsToU64 (spF + 0x188#64) .full m188 ∗
        ptsToU64 (spF + 0x190#64) .full m190 ∗ ptsToU64 (spF + 0x198#64) .full (BitVec.ofNat 64 rCap) ∗
        ptsToU64 (spF + 0x1a0#64) .full rPtr ∗ ptsToU64 (spF + 0x1a8#64) .full w5 ∗
        ptsToU64 (spF + 0x1b0#64) .full m1b0 ∗ ptsToU64 (spF + 0x1b8#64) .full lPtr ∗
        ptsToU64 (spF + 0x1c0#64) .full (BitVec.ofNat 64 bCap) ∗ ptsToU64 (spF + 0x1c8#64) .full bPtr ∗
        ptsToU64 (spF + 0x2a0#64) .full (BitVec.ofNat 64 pCap) ∗ ptsToU64 (spF + 0x2a8#64) .full pPtr ∗
        SpeDetached6 m.Block w0 w1 w2 w3 w4 w5 ∗ RawHeapBuf m.Block oCap oPtr ∗
        RawHeapBuf m.Block kCap kPtr ∗ RawHeapBuf m.Block sCap sPtr ∗ RawHeapBuf m.Block rCap rPtr ∗
        RawHeapBuf m.Block lCap lPtr ∗ RawHeapBuf m.Block bCap bPtr ∗ RawHeapBuf m.Block pCap pPtr ∗
        ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗ m.Heap pa sa)
      (∃ₛ rb1 : MachineRegs, ⌜rb1.sp = spF ∧ RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x4d0#64) 48 ∗ ptsToUninit (spF + 0x110#64) 32 ∗ ptsToUninit (spF + 0x150#64) 16 ∗
        ptsToUninit (spF + 0x168#64) 24 ∗ ptsToUninit (spF + 0x188#64) 72 ∗ ptsToUninit (spF + 0x2a0#64) 16 ∗
        CliRunResultOwn pl m.Block sretPtr none ∗ ptsToUninit storesPtr 320 ∗ m.Heap pa sa) := by
  unfold ReachesAt
  have v010 := shiftAtomPl_no_veneers (parentId := cliRunAtom.id)
    (subId := cliRunSub2aa8Atom.id) (startOff := 0x2aa8) hpl_d.no_veneers cliRunSub2aa8Atom.id 0x010
  rcases hsroa with ⟨hm11c, hm1b0, hx27, hm190, hm188, hx23, hx24, hx28, hx22⟩
  have hrb : rb = { rb with sp := spF, x19 := storesPtr, x20 := sretPtr, x21 := BitVec.ofNat 64 lCap, x22 := w4 } := by
    cases rb; dsimp only at hsp hx19 hx20 hx21 hx22; rw [hsp, hx19, hx20, hx21, hx22]
  have hp150 := ptsToU64_pair_eq (spF + 0x150#64) (BitVec.ofNat 64 kCap) w0
  have hp1a8 := ptsToU64_pair_eq (spF + 0x1a8#64) w5 m1b0
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp150 hp1a8
  have htr11c : (BitVec.zeroExtend 64 m11c).truncate 32 = w1.truncate 32 := by
    rw [hm11c]; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, show i < 64 by omega]
  rw [hrb]; sep_rw [Entails.of_eq hp150]; sep_rw [Entails.of_eq hp1a8]
  refine reaches_enter_cliRunSub cliRunSub2aa8Atom 0x2aa8 0x000 cliRunSub2aa8Atom_ok rfl (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x004; sym_branch hcbzO
  · have ho0 : oCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcbzO
    subst ho0; rw [rawHeapBuf_zero, AtomSep.emp_sepConj]; sym_steps to 0x034
    refine reaches_exit_cliRunSub cliRunSub2aa8Atom 0x2aa8 0x034 0x2adc#64 rfl (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo (spF + 0x150#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
    refine reaches_forget_u64 (spF + 0x190#64) m190 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo (spF + 0x1a8#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
    refine reaches_forget_u64 (spF + 0x110#64) 0#64 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u32 (spF + 0x11c#64) m11c (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64_2 (spF + 0x120#64) oPtr kPtr (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x118#64) 4 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x110#64) 8 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x110#64) 16 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rbA
    exact reaches_bind_framed (by sep_frame; exact Entails.rfl)
      (run_init_err_2adc_at m rb0 rbA spF sretPtr storesPtr kPtr sPtr rPtr lPtr bPtr pPtr
        kCap sCap rCap lCap bCap pCap m188 w0 w1 w2 w3 w4 w5 st pa sa remCap
        hpl_d hctx_d hrt hm hsp_al hsp_bnd hsret hstack hk63 hs63 hr63 hl63 hb63 hp63
        rfl rfl rfl rfl rfl rfl ⟨rfl, htr11c, hm1b0, hx27, hm190, hm188, hx23, hx24, hx28, rfl, rfl⟩ hsimd)
      (by sym_open_inv as ⟨rb1, h1, h2⟩; sym_pack_post [rb1])
  · have ho_ne : oCap ≠ 0 := fun h0 => by subst h0; simp at hcbzO
    refine reaches_raw_ne_zero m.Block oPtr ho_ne (by sep_frame; exact Entails.rfl) fun _ => ?_
    sym_steps to 0x010
    sym_call (liftRunSymOk cliRunSub2aa8Atom 0x2aa8 (dealloc_no_refund_in_runtime_ctx m oPtr oCap pa sa hpl_d hrt hm))
    have hcs := ‹CalleeSavedPreserved _ _›; sym_steps to 0x034
    refine reaches_exit_cliRunSub cliRunSub2aa8Atom 0x2aa8 0x034 0x2adc#64 rfl (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo (spF + 0x150#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
    refine reaches_forget_u64 (spF + 0x190#64) m190 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo (spF + 0x1a8#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
    refine reaches_forget_u64 (spF + 0x110#64) (BitVec.ofNat 64 oCap) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u32 (spF + 0x11c#64) m11c (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64_2 (spF + 0x120#64) oPtr kPtr (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x118#64) 4 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x110#64) 8 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x110#64) 16 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rbA
    exact reaches_bind_framed (by sep_frame; exact Entails.rfl)
      (run_init_err_2adc_at m rb0 rbA spF sretPtr storesPtr kPtr sPtr rPtr lPtr bPtr pPtr
        kCap sCap rCap lCap bCap pCap m188 w0 w1 w2 w3 w4 w5 st pa sa remCap
        hpl_d hctx_d hrt hm hsp_al hsp_bnd hsret hstack hk63 hs63 hr63 hl63 hb63 hp63
        rfl rfl rfl rfl rfl rfl ⟨rfl, htr11c, hm1b0, hx27, hm190, hm188, hx23, hx24, hx28, rfl, rfl⟩
        (runSimdSaved_step hcs hsimd))
      (by sym_open_inv as ⟨rb1, h1, h2⟩; sym_pack_post [rb1])

end LibsignalBinary.Proofs.Cli.MainRunInit2
