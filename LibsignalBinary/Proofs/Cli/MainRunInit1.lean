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
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.IoBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDrop1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunDefs
public import LibsignalBinary.Proofs.Cli.MainRunReloc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunReloc2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunEpilogue1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.StoresDropSpe
import LibsignalBinary.Proofs.Cli.SpqrSendPlacement
import LibsignalBinary.Proofs.Cli.MainRunBundleLeaves

/-!
# `libsignal_cli::run` `Call::Init` Base Helpers & Error-Unwind Chain (`Cli.MainRunInit1`)

Proves the `Call::Init` `me = none` early-exit arm (`+0x0654..+0x2c84`), `.rodata` extractors,
SROA `SignalProtocolError` bitvector reassembly, and the 5-stage `read_bundle` error-unwind
chain (`+0x2aa8 → +0x2adc → +0x2b28 → +0x2b78 → +0x2bf0 → +0x2c84`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainRunInit1

open Arm64
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent CalleeSavedPreserved Dfrac Entails Reaches ReachesAt
  MachineRegs regsOwn StackBelow emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  ptsTo_nil ptsTo_append ptsToUninit_zero ptsToUninit_add fdCredit fsEntries
  pers_dup sepExists_intro sepExists_elim sepConj_assoc sepConj_mono_left
  pure_sepConj_elim_left pure_sepConj_intro_left
)
open AtomSep.ObjLink (AtomId CodeAtom LinkPlacement CodeAtomLoaded RODataAtomLoaded ObjDataAtom)
open VerifiedLibraries.MuslRust (memcpyAtom)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (PublicKey SignalProtocolError)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord resultOkNeg2Word speTagBaseWord
  SignalProtocolErrorAnyOwn RustVecU8Own
)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.IoBase (IoLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  CliMainCoreLoadedCtx CliMainCodeCtx CliMainDataCtx CliMainDataCtxPart1 CliMainDataCtxPart2
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  CliAddressOwn StoresState StoresOwn CliCallOwn CliRunResultOwn CliHwStorageInv
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (CurvePubKeyResultOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.HrmSpecs (
  CliAllPlacement CliAllLoadedCtx cliAllLoadedCtx_to_mainCore cliAllLoadedCtx_to_storesDrop
  CliHrmModelOps cliRunAtom
)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (
  CliStoresDropPlacement CliStoresDropLoadedCtx cliDropGlueSpeAtom
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_in_runtime_ctx reaches_bind_framed
  reaches_forget_ptsTo reaches_merge_uninit ofNat64_eq_zero_iff
)
open LibsignalBinary.Proofs.Cli.StoresDropSpe (
  dropGlueSpeAnySpec_frameX16 dropGlueSpeAnySpec_frameX30 cli_drop_glue_spe_any_atom_ok
)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (roDataAtomLoaded_ptsTo_bounds)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (
  shiftAtomPl shiftAtomPl_atomAddr_self shiftAtomPl_atomAddr_ne shiftAtomPl_no_veneers
  checkSubCodeAtom codeAtomLoaded_subAtom
)
open LibsignalBinary.Proofs.Cli.MainRunDefs (
  resolveOwnAddress? cliRunEval cliRunPhys cliRunSlots
  rustVecU8Own_open_slice pack_spe_invalid_state pack_spe_copy_any
)
open LibsignalBinary.Proofs.Cli.MainRunReloc (
  SpeDetached SpeDetached6 speAnyOwn_reattach6
)
open LibsignalBinary.Proofs.Cli.MainRunReloc2 (
  leBytes128_append64 CliAddrDetached cliAddr_detach_qpair cliAddr_reattach_qpair reaches_open_cliAddr_raw
)
open LibsignalBinary.Proofs.Cli.MainRunBundleLeaves (
  pers_pair reaches_drop_ro aligned_off_props ptsToU64_pair_eq readSlice_leBytes64_pair
)
open LibsignalBinary.Proofs.Cli.MainRunEpilogue1 (
  RunSimdSaved runSimdSaved_step RunSpecPost RunPassthroughFrame
  pack_runSpecPost_err reaches_pack_err_sret
  RawHeapBuf rawHeapBuf_zero reaches_raw_ne_zero reaches_vecTail_to_raw
  run_err_cleanup_2c54_at
)
open LibsignalBinary.Generated.Cli (
  cst16_offa0Atom cst4_offcAtom
  lanon_003f00a79e91920624d59726495b7b90_13Atom lanon_003f00a79e91920624d59726495b7b90_34Atom
  lanon_003f00a79e91920624d59726495b7b90_35Atom lanon_003f00a79e91920624d59726495b7b90_50Atom
  lanon_003f00a79e91920624d59726495b7b90_54Atom lanon_003f00a79e91920624d59726495b7b90_61Atom
  lanon_003f00a79e91920624d59726495b7b90_62Atom lanon_003f00a79e91920624d59726495b7b90_65Atom
  lanon_003f00a79e91920624d59726495b7b90_67Atom
)
attribute [local irreducible] CliHwStorageInv

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dropGlueSpeAnySpec_frameX16 dropGlueSpeAnySpec_frameX30 readSlice_leBytes64_pair

/-! ## 1. Stack-Offset, `CliAllLoadedCtx` `.rodata`, & Uninit-Reclamation Helpers -/

theorem sp_off_props {base : BitVec 64} (off sz : Nat)
    (hnz : base ≠ 0#64) (hal : base.toNat % 16 = 0) (hbnd : base.toNat + 10736 ≤ 2 ^ 64)
    (hoff : off % 8 = 0) (hsz : 0 < sz) (hle : off + sz ≤ 10736) :
    (base + BitVec.ofNat 64 off) ≠ 0#64 ∧ (base + BitVec.ofNat 64 off).toNat % 8 = 0 ∧
      (base + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 :=
  aligned_off_props (by omega) hoff hsz (by omega) (Or.inl hnz)

theorem hrm_to_cli_run {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliAllLoadedCtx pl) :
    ctx ⊢ CodeAtomLoaded cliRunAtom pl :=
  Entails.trans (cliAllLoadedCtx_to_mainCore h) (by unfold CliMainCoreLoadedCtx CliMainCodeCtx; sep_cancel)

theorem hrm_to_memcpy {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliAllLoadedCtx pl) :
    ctx ⊢ CodeAtomLoaded memcpyAtom pl :=
  Entails.trans (cliAllLoadedCtx_to_mainCore h) (by unfold CliMainCoreLoadedCtx; sep_cancel)

theorem hrm_to_io {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliAllLoadedCtx pl) :
    ctx ⊢ IoLoadedCtx pl :=
  Entails.trans (cliAllLoadedCtx_to_mainCore h) (by unfold CliMainCoreLoadedCtx; sep_cancel)

theorem hrm_to_main_data1 {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliAllLoadedCtx pl) :
    ctx ⊢ CliMainDataCtxPart1 pl :=
  Entails.trans (cliAllLoadedCtx_to_mainCore h) (by unfold CliMainCoreLoadedCtx CliMainDataCtx; sep_cancel)

theorem hrm_to_main_data2 {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliAllLoadedCtx pl) :
    ctx ⊢ CliMainDataCtxPart2 pl :=
  Entails.trans (cliAllLoadedCtx_to_mainCore h) (by unfold CliMainCoreLoadedCtx CliMainDataCtx; sep_cancel)

theorem extract_ro_pts_bnd {atom : ObjDataAtom} {pl : LinkPlacement} {ctx : SepProp}
    (hro : ctx ⊢ RODataAtomLoaded atom pl)
    (hnorel : atom.relocs = [] := by rfl) (hlen : atom.bytes.length = atom.size := by decide) :
    ctx ⊢ ⌜(pl.atomAddr atom.id).toNat + atom.bytes.length ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr atom.id) .discarded atom.bytes := by
  refine Entails.trans hro (Entails.trans (roDataAtomLoaded_ptsTo_bounds hnorel hlen) ?_)
  apply pure_sepConj_elim_left; intro ⟨_, hbnd⟩; rw [hlen]
  exact pure_sepConj_intro_left (by omega) Entails.rfl

theorem hrm_ro_54 {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliAllLoadedCtx pl) :
    ctx ⊢ RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_54Atom pl :=
  Entails.trans (hrm_to_main_data1 h) (by unfold CliMainDataCtxPart1; sep_cancel)
theorem hrm_ro_50 {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliAllLoadedCtx pl) :
    ctx ⊢ RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_50Atom pl :=
  Entails.trans (hrm_to_main_data1 h) (by unfold CliMainDataCtxPart1; sep_cancel)
theorem hrm_ro_13 {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliAllLoadedCtx pl) :
    ctx ⊢ RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_13Atom pl :=
  Entails.trans (hrm_to_main_data1 h) (by unfold CliMainDataCtxPart1; sep_cancel)
theorem hrm_ro_34 {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliAllLoadedCtx pl) :
    ctx ⊢ RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_34Atom pl :=
  Entails.trans (hrm_to_main_data1 h) (by unfold CliMainDataCtxPart1; sep_cancel)
theorem hrm_ro_35 {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliAllLoadedCtx pl) :
    ctx ⊢ RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_35Atom pl :=
  Entails.trans (hrm_to_main_data1 h) (by unfold CliMainDataCtxPart1; sep_cancel)
theorem hrm_ro_61 {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliAllLoadedCtx pl) :
    ctx ⊢ RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_61Atom pl :=
  Entails.trans (hrm_to_main_data1 h) (by unfold CliMainDataCtxPart1; sep_cancel)
theorem hrm_ro_62 {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliAllLoadedCtx pl) :
    ctx ⊢ RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_62Atom pl :=
  Entails.trans (hrm_to_main_data2 h) (by unfold CliMainDataCtxPart2; sep_cancel)
theorem hrm_ro_a0 {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliAllLoadedCtx pl) :
    ctx ⊢ RODataAtomLoaded cst16_offa0Atom pl :=
  Entails.trans (hrm_to_main_data1 h) (by unfold CliMainDataCtxPart1; sep_cancel)
theorem hrm_ro_0c {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliAllLoadedCtx pl) :
    ctx ⊢ RODataAtomLoaded cst4_offcAtom pl :=
  Entails.trans (hrm_to_main_data1 h) (by unfold CliMainDataCtxPart1; sep_cancel)
theorem hrm_ro_65 {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliAllLoadedCtx pl) :
    ctx ⊢ RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_65Atom pl :=
  Entails.trans (hrm_to_main_data2 h) (by unfold CliMainDataCtxPart2; sep_cancel)
theorem hrm_ro_67 {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliAllLoadedCtx pl) :
    ctx ⊢ RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_67Atom pl :=
  Entails.trans (hrm_to_main_data2 h) (by unfold CliMainDataCtxPart2; sep_cancel)

theorem cliAddr_reattach_stp (block : BitVec 64 → Nat → SepProp)
    {dst : BitVec 64} {name : List (BitVec 8)} {dev : BitVec 8} {q0 q1 : BitVec 128}
    (hdst : dst.toNat + 32 ≤ 2 ^ 64) :
    (ptsTo dst .full (leBytes128 q0 ++ leBytes128 q1) ∗
      CliAddrDetached block name dev q0 q1) ⊢
      CliAddressOwn block dst .full name dev := by
  rw [ptsTo_append (by simp [leBytes128])]
  simp only [AtomSep.length_leBytes128, sepConj_assoc]
  exact cliAddr_reattach_qpair block hdst

theorem reaches_forget_u64_2 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (p w0 w1 : BitVec 64)
    (hperm : P ⊢ (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 16 ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; dsimp only [ptsToU64]
  refine reaches_forget_ptsTo p 8 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo (p + 8#64) 8 (by sep_frame; exact Entails.rfl) rfl ?_
  exact reaches_merge_uninit p 8 8 (by decide) (by sep_perm) hk

theorem reaches_forget_u64_3 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (p w0 w1 w2 : BitVec 64)
    (hperm : P ⊢ (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 24 ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; dsimp only [ptsToU64]
  refine reaches_forget_ptsTo p 8 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo (p + 8#64) 8 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_merge_uninit p 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (p + 16#64) 8 (by sep_frame; exact Entails.rfl) rfl ?_
  exact reaches_merge_uninit p 16 8 (by decide) (by sep_perm) hk

theorem reaches_reclaim_init_call56 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (callPtr : BitVec 64) (q0 q1 : BitVec 128) (w4 w5 w6 : BitVec 64)
    (hperm : P ⊢ (ptsToU128 callPtr .full q0 ∗ ptsToU128 (callPtr + 16#64) .full q1 ∗
      ptsToU64 (callPtr + 32#64) .full w4 ∗ ptsToU64 (callPtr + 40#64) .full w5 ∗
      ptsToU64 (callPtr + 48#64) .full w6) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit callPtr 56 ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; dsimp only [ptsToU128, ptsToU64]
  refine reaches_forget_ptsTo callPtr 16 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo (callPtr + 16#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_merge_uninit callPtr 16 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (callPtr + 32#64) 8 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_merge_uninit callPtr 32 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (callPtr + 40#64) 8 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_merge_uninit callPtr 40 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (callPtr + 48#64) 8 (by sep_frame; exact Entails.rfl) rfl ?_
  exact reaches_merge_uninit callPtr 48 8 (by decide) (by sep_perm) hk

/-! ## 2. `Call::Init` `me = none` Early-Exit Arm (`+0x0654..+0x2c84`) -/

/-- `Call::Init` when `resolveOwnAddress? entries st.identityOwn = none` (`rb.x21 = -1#64`). -/
theorem run_init_none_0654_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (ops : CliProtocolModelOps) (hops : CliHrmModelOps) (rb0 rb : MachineRegs)
    (spF sretPtr callPtr storesPtr inputPtr nextPtr : BitVec 64)
    (dqIn dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (rName bundleDir : List (BitVec 8)) (rDev : BitVec 8)
    (st : StoresState) (input tape : List (BitVec 8))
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
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x0654#64) (pl.atomAddr cliRunAtom.id + 0x2c84#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToUninit spF 10736 ∗ ptsToUninit sretPtr 344 ∗
        CliCallOwn m.Block callPtr .full (.init rName rDev bundleDir) ∗
        StoresOwn pl m.Block storesPtr .full st ∗ ptsTo inputPtr dqIn input ∗
        CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap paCur saCur)
      (∃ₛ rb1 : MachineRegs, ⌜rb1.sp = spF ∧ RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗ ptsToUninit spF 10736 ∗
        RunSpecPost m sretPtr callPtr storesPtr inputPtr dqIn dqFs dqTape entries input
          (physAvail - cliRunPhys ops hops input.length)
          (slotsAvail - cliRunSlots ops hops input.length)
          (cliRunEval hops entries (.init rName rDev bundleDir) st input tape)) := by
  unfold ReachesAt
  have h2a0_bnd : (spF + 0x2a0#64).toNat + 32 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (0x2a0#64 : BitVec 64).toNat = 0x2a0 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
  have hrb : rb = { rb with sp := spF, x19 := storesPtr, x20 := sretPtr,
                            x21 := vecNoneNicheWord, x25 := callPtr } := by
    cases rb; dsimp only at hsp hx19 hx20 hx21 hx25; rw [hsp, hx19, hx20, hx21, hx25]
  rw [hrb]; dsimp only [CliCallOwn]
  sym_open_inv as ⟨_hcall56⟩
  sep_rw [cliAddr_detach_qpair m.Block callPtr rName rDev]
  sym_open_inv as ⟨q0, q1, _, _⟩
  sep_rw [rustVecU8Own_open_slice m.Block (callPtr + 32#64) .full bundleDir]
  sym_open_inv as ⟨bCap, bPtr, _, hb_le, hb63, hb_ne, hb_bnd, _⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [ptsToUninit_add (addr := spF) (m := 0x2a0) (n := 10736 - 0x2a0) (by decide),
      ptsToUninit_add (addr := spF + 0x2a0#64) (m := 32) (n := 10736 - 0x2c0) (by decide),
      ptsToUninit_add (addr := sretPtr) (m := 8) (n := 336) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps to 0x0664
  refine reaches_reclaim_init_call56 callPtr q0 q1
    (BitVec.ofNat 64 bCap) bPtr (BitVec.ofNat 64 bundleDir.length)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_vecTail_to_raw m.Block bCap bPtr bundleDir hb_le hb_ne hb_bnd
    (by sep_frame; exact Entails.rfl) ?_
  sep_rw [cliAddr_reattach_stp m.Block (dst := spF + 0x2a0#64) (name := rName) (dev := rDev)
    (q0 := q0) (q1 := q1) h2a0_bnd]
  refine reaches_open_cliAddr_raw m.Block (spF + 0x2a0#64) rName rDev
    (by sep_frame; exact Entails.rfl) fun pCap pPtr hp63 _ => ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps to 0x0868
  refine reaches_pack_err_sret pl m.Block sretPtr hsret (by sep_frame; exact Entails.rfl) ?_
  sym_step; sym_bind_regs rbE
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (run_err_cleanup_2c54_at m rb0 rbE spF storesPtr bPtr pPtr bCap pCap st paCur saCur remCap
      hpl.storesDrop (cliAllLoadedCtx_to_storesDrop hctx) hrt hm
      hsp_al hsp_bnd hstack hb63 hp63 rfl rfl rfl rfl hsimd) ?_
  sym_open_inv as ⟨rb1, hsp1, hsimd1⟩
  refine reaches_drop_ro ctx (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64_2 (spF + 0x2a0#64) (BitVec.ofNat 64 pCap) pPtr
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x2a0#64) 16 16 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x2a0#64) 32 (10736 - 0x2c0) (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x2a0 (10736 - 0x2a0) (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  rw [show cliRunEval hops entries (.init rName rDev bundleDir) st input tape = .err by
        simp [cliRunEval, hme]]
  have hpack := pack_runSpecPost_err m (sretPtr := sretPtr) (callPtr := callPtr)
    (storesPtr := storesPtr) (inputPtr := inputPtr) (np' := nextPtr)
    (dqIn := dqIn) (dqFs := dqFs) (dqTape := dqTape) (entries := entries)
    (input := input) (tp' := tape) hpa hsa
  dsimp only [RunPassthroughFrame] at hpack
  refine Reaches.mono_pre (by sep_rw [hpack]; exact Entails.rfl) ?_
  sym_pack_post [rb1]

/-! ## 3. SROA `SignalProtocolError` Bitvector Reassembly & Error Packing Helpers -/

/-- Register-split representation of 6-word `SpeDetached6` entering `+0x2bf0`. -/
@[expose] def SroaSpe2bf0 (rb : MachineRegs) (w0 w1 w2 w3 w4 w5 : BitVec 64) : Prop :=
  rb.x12 = w0 ∧
  rb.x9.truncate 32 = w1.truncate 32 ∧
  rb.x23.truncate 32 = (w1 >>> 32).truncate 32 ∧
  rb.x27 &&& 0x00ffffffffffffff#64 = w2 &&& 0x00ffffffffffffff#64 ∧
  rb.x16.truncate 8 = (w2 >>> 56).truncate 8 ∧
  rb.x22.truncate 8 = w3.truncate 8 ∧
  rb.x15.truncate 24 = (w3 >>> 8).truncate 24 ∧
  rb.x14.truncate 24 = (w3 >>> 32).truncate 24 ∧
  rb.x28.truncate 8 = (w3 >>> 56).truncate 8 ∧
  rb.x11 = w4 ∧
  rb.x13 = w5

/-- Register-split representation of `SpeDetached6` entering `+0x2b78` / `+0x2b28`
(`w1.truncate 32` in `x10`, `w3.truncate 8` in `x2`). -/
@[expose] def SroaSpe2b78 (rb : MachineRegs) (w0 w1 w2 w3 w4 w5 : BitVec 64) : Prop :=
  rb.x12 = w0 ∧
  rb.x10.truncate 32 = w1.truncate 32 ∧
  rb.x23.truncate 32 = (w1 >>> 32).truncate 32 ∧
  rb.x27 &&& 0x00ffffffffffffff#64 = w2 &&& 0x00ffffffffffffff#64 ∧
  rb.x16.truncate 8 = (w2 >>> 56).truncate 8 ∧
  rb.x2.truncate 8 = w3.truncate 8 ∧
  rb.x15.truncate 24 = (w3 >>> 8).truncate 24 ∧
  rb.x14.truncate 24 = (w3 >>> 32).truncate 24 ∧
  rb.x28.truncate 8 = (w3 >>> 56).truncate 8 ∧
  rb.x11 = w4 ∧
  rb.x13 = w5

/-- Register-split representation entering `+0x2adc` (`w3.truncate 8` stored in `m188` at `spF+0x188`). -/
@[expose] def SroaSpe2adc (rb : MachineRegs) (m188 w0 w1 w2 w3 w4 w5 : BitVec 64) : Prop :=
  rb.x12 = w0 ∧ rb.x10.truncate 32 = w1.truncate 32 ∧ rb.x23.truncate 32 = (w1 >>> 32).truncate 32 ∧
  rb.x27 &&& 0x00ffffffffffffff#64 = w2 &&& 0x00ffffffffffffff#64 ∧
  rb.x16.truncate 8 = (w2 >>> 56).truncate 8 ∧ m188.truncate 8 = w3.truncate 8 ∧
  rb.x15.truncate 24 = (w3 >>> 8).truncate 24 ∧ rb.x14.truncate 24 = (w3 >>> 32).truncate 24 ∧
  rb.x28.truncate 8 = (w3 >>> 56).truncate 8 ∧ rb.x11 = w4 ∧ rb.x13 = w5

/-- Register/stack-split representation entering `+0x2aa8`. -/
@[expose] def SroaSpe2aa8 (rb : MachineRegs) (m11c : BitVec 32)
    (m188 m190 m1b0 w1 w2 w3 w4 : BitVec 64) : Prop :=
  m11c = w1.truncate 32 ∧ m1b0.truncate 32 = (w1 >>> 32).truncate 32 ∧
  rb.x27 &&& 0x00ffffffffffffff#64 = w2 &&& 0x00ffffffffffffff#64 ∧
  m190.truncate 8 = (w2 >>> 56).truncate 8 ∧ m188.truncate 8 = w3.truncate 8 ∧
  rb.x23.truncate 24 = (w3 >>> 8).truncate 24 ∧ rb.x24.truncate 24 = (w3 >>> 32).truncate 24 ∧
  rb.x28.truncate 8 = (w3 >>> 56).truncate 8 ∧ rb.x22 = w4

theorem reaches_forget_u64 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (p w : BitVec 64)
    (hperm : P ⊢ ptsToU64 p .full w ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 8 ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; dsimp only [ptsToU64]
  exact reaches_forget_ptsTo p 8 (by sep_frame) rfl hk

theorem reaches_forget_u32 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (p : BitVec 64) (w : BitVec 32)
    (hperm : P ⊢ ptsToU32 p .full w ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 4 ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; dsimp only [ptsToU32]
  exact reaches_forget_ptsTo p 4 (by sep_frame) rfl hk

/-- Packs non-empty freshly allocated string `msgBs` (`cap = len = msgBs.length`) into `SpeDetached6`. -/
theorem pack_spe_string_detached6 {block : BitVec 64 → Nat → SepProp}
    {bufPtr w4 w5 : BitVec 64} {msgBs : List (BitVec 8)}
    (hpos : msgBs.length ≠ 0) (hlen63 : msgBs.length < 2 ^ 63) (hne : bufPtr ≠ 0#64)
    (hbnd : bufPtr.toNat + msgBs.length ≤ 2 ^ 64) :
    (ptsTo bufPtr .full msgBs ∗ block bufPtr msgBs.length) ⊢
      SpeDetached6 block (speTagBaseWord + 1#64)
        (BitVec.ofNat 64 msgBs.length) bufPtr (BitVec.ofNat 64 msgBs.length) w4 w5 := by
  dsimp only [SpeDetached6]; unfold SpeDetached
  refine Entails.trans ?_
    (sepExists_intro _ (.withString 1 msgBs (leBytes64 w4 ++ leBytes64 w5)))
  dsimp only
  refine Entails.trans ?_ (sepExists_intro _ msgBs.length)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  have htail : (leBytes64 w4 ++ leBytes64 w5).length = 16 := rfl
  refine pure_sepConj_intro_left ⟨by decide, htail, Nat.le_refl _, hlen63, hne, hbnd, rfl,
    by simp [List.append_assoc]⟩ ?_
  unfold MainRunDefs.VecU8Tail
  simp only [hpos, ↓reduceIte, Nat.sub_self, ptsToUninit_zero]; sep_cancel

/-- Packs a copy-only `SignalProtocolError` (`isSpeCopyTag tag = true`) into `SpeDetached6`. -/
theorem pack_spe_copy_detached6 (block : BitVec 64 → Nat → SepProp)
    {tag : Nat} (hcopy : Protocol.DefsLayout.isSpeCopyTag tag = true)
    (w1 w2 w3 w4 w5 : BitVec 64) :
    emp ⊢ SpeDetached6 block (speTagBaseWord + BitVec.ofNat 64 tag) w1 w2 w3 w4 w5 := by
  dsimp only [SpeDetached6]; unfold SpeDetached
  refine Entails.trans ?_
    (sepExists_intro _ (.copy tag (leBytes64 w1 ++ leBytes64 w2 ++ leBytes64 w3 ++ leBytes64 w4 ++ leBytes64 w5)))
  dsimp only
  exact pure_sepConj_intro_left ⟨hcopy, rfl, rfl, rfl⟩ Entails.rfl

/-! ## 4. `cliRunAtom` Sub-Atom Window Combinators & 5-Stage `read_bundle` Unwind Chain -/

theorem liftRunSymOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (subAtom : CodeAtom) (startOff : Nat) {sym : String} {spec : AbiSpec}
    (h : AbiCallOk onExit (pl.symAddr sym) ctx spec) :
    AbiCallOk onExit ((shiftAtomPl pl cliRunAtom.id subAtom.id startOff).symAddr sym) ctx spec := h

theorem liftRunAtomOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (subAtom : CodeAtom) (startOff : Nat) {calleeId : AtomId} {spec : AbiSpec}
    (h : AbiCallOk onExit (pl.atomAddr calleeId) ctx spec)
    (hne : calleeId ≠ subAtom.id := by decide) :
    AbiCallOk onExit ((shiftAtomPl pl cliRunAtom.id subAtom.id startOff).atomAddr calleeId) ctx spec := by
  rwa [shiftAtomPl_atomAddr_ne pl cliRunAtom.id subAtom.id calleeId startOff hne]

theorem reaches_enter_cliRunSub {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {P rest : SepProp} {post : BitVec 64 → SepProp}
    (subAtom : CodeAtom) (startOff localOff : Nat) {offBv : BitVec 64}
    (hok : checkSubCodeAtom cliRunAtom subAtom startOff = true)
    (hoff : offBv = BitVec.ofNat 64 (startOff + localOff) := by decide)
    (hperm : P ⊢ CodeAtomLoaded cliRunAtom pl ∗ rest)
    (hk : Reaches onExit
      ((shiftAtomPl pl cliRunAtom.id subAtom.id startOff).atomAddr subAtom.id + BitVec.ofNat 64 localOff)
      (CodeAtomLoaded subAtom (shiftAtomPl pl cliRunAtom.id subAtom.id startOff) ∗
        CodeAtomLoaded cliRunAtom pl ∗ rest) post) :
    Reaches onExit (pl.atomAddr cliRunAtom.id + offBv) P post := by
  subst hoff
  let plSub := shiftAtomPl pl cliRunAtom.id subAtom.id startOff
  have hdup : CodeAtomLoaded cliRunAtom pl ⊢
      (CodeAtomLoaded subAtom plSub ∗ CodeAtomLoaded cliRunAtom pl) :=
    Entails.trans (Entails.of_eq (pers_dup (CodeAtomLoaded cliRunAtom pl)))
      (sepConj_mono_left _ (codeAtomLoaded_subAtom hok))
  have hpc : pl.atomAddr cliRunAtom.id + BitVec.ofNat 64 (startOff + localOff) =
      plSub.atomAddr subAtom.id + BitVec.ofNat 64 localOff := by
    dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [hpc]
  exact Reaches.mono_pre (Entails.trans hperm (Entails.trans (sepConj_mono_left rest hdup)
    (by rw [sepConj_assoc]; exact Entails.rfl))) hk

theorem reaches_exit_cliRunSub {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {P rest : SepProp} {post : BitVec 64 → SepProp}
    (subAtom : CodeAtom) (startOff localEnd : Nat) (targetOff : BitVec 64)
    (htgt : BitVec.ofNat 64 (startOff + localEnd) = targetOff := by decide)
    (hperm : P ⊢ CodeAtomLoaded subAtom (shiftAtomPl pl cliRunAtom.id subAtom.id startOff) ∗ rest)
    (hk : Reaches onExit (pl.atomAddr cliRunAtom.id + targetOff) rest post) :
    Reaches onExit
      ((shiftAtomPl pl cliRunAtom.id subAtom.id startOff).atomAddr subAtom.id + BitVec.ofNat 64 localEnd)
      P post := by
  have hpc : (shiftAtomPl pl cliRunAtom.id subAtom.id startOff).atomAddr subAtom.id + BitVec.ofNat 64 localEnd =
      pl.atomAddr cliRunAtom.id + targetOff := by
    rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc, ← BitVec.ofNat_add, htgt]
  rw [hpc]; exact Reaches.mono_pre (Entails.trans hperm (AtomSep.sepConj_elim_right _ _)) hk

@[expose] def cliRunSub2aa8Atom : CodeAtom :=
  { id := { unit := "__cli_run_sub", idx := 0x2aa8 }, align := 4,
    bytes := [
      0xe1#8, 0x8b#8, 0x40#8, 0xf9#8, 0x81#8, 0x00#8, 0x00#8, 0xb4#8, 0xe0#8, 0x93#8, 0x40#8, 0xf9#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe1#8, 0x33#8, 0x55#8, 0xa9#8, 0xef#8, 0x03#8, 0x17#8, 0xaa#8, 0xed#8, 0xdf#8, 0x5a#8, 0xa9#8, 0xeb#8, 0x03#8, 0x16#8, 0xaa#8,
      0xea#8, 0x1f#8, 0x41#8, 0xb9#8, 0xfa#8, 0x97#8, 0x40#8, 0xf9#8, 0xee#8, 0x03#8, 0x18#8, 0xaa#8, 0xf0#8, 0xcb#8, 0x40#8, 0xf9#8, 0x41#8, 0x02#8, 0x00#8, 0xb4#8, 0xe0#8, 0x03#8, 0x1a#8, 0xaa#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0xeb#8, 0xcb#8, 0x00#8, 0xf9#8, 0xf9#8, 0x03#8, 0x0c#8, 0xaa#8,
      0xed#8, 0xdf#8, 0x1a#8, 0xa9#8, 0xf7#8, 0x03#8, 0x0e#8, 0xaa#8, 0xfa#8, 0x03#8, 0x0f#8, 0xaa#8, 0xf6#8, 0x03#8, 0x10#8, 0xaa#8, 0xf8#8, 0x03#8, 0x0a#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xee#8, 0x03#8, 0x17#8, 0xaa#8, 0xed#8, 0xdf#8, 0x5a#8, 0xa9#8, 0xeb#8, 0xcb#8, 0x40#8, 0xf9#8,
      0xea#8, 0x03#8, 0x18#8, 0xaa#8, 0xf0#8, 0x03#8, 0x16#8, 0xaa#8, 0xef#8, 0x03#8, 0x1a#8, 0xaa#8, 0xec#8, 0x03#8, 0x19#8, 0xaa#8, 0xe2#8, 0xc7#8, 0x40#8, 0xf9#8, 0xe0#8, 0x87#8, 0x56#8, 0xa9#8, 0x61#8, 0x02#8, 0x00#8, 0xb4#8, 0xe2#8, 0xaf#8, 0x18#8, 0xa9#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8,
      0xf9#8, 0x03#8, 0x0c#8, 0xaa#8, 0xf8#8, 0x03#8, 0x0d#8, 0xaa#8, 0xfc#8, 0xdf#8, 0x1a#8, 0xa9#8, 0xf7#8, 0x03#8, 0x0e#8, 0xaa#8, 0xfc#8, 0x03#8, 0x0f#8, 0xaa#8, 0xfa#8, 0x03#8, 0x10#8, 0xaa#8, 0xf6#8, 0x03#8, 0x0a#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe2#8, 0xaf#8, 0x58#8, 0xa9#8,
      0xef#8, 0x03#8, 0x1c#8, 0xaa#8, 0xee#8, 0x03#8, 0x17#8, 0xaa#8, 0xfc#8, 0xdf#8, 0x5a#8, 0xa9#8, 0xea#8, 0x03#8, 0x16#8, 0xaa#8, 0xf0#8, 0x03#8, 0x1a#8, 0xaa#8, 0xed#8, 0x03#8, 0x18#8, 0xaa#8, 0xec#8, 0x03#8, 0x19#8, 0xaa#8, 0xe1#8, 0xcf#8, 0x40#8, 0xf9#8, 0x61#8, 0x03#8, 0x00#8, 0xb4#8,
      0xe0#8, 0xd3#8, 0x40#8, 0xf9#8, 0xe2#8, 0xc7#8, 0x00#8, 0xf9#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0xf6#8, 0x03#8, 0x0b#8, 0xaa#8, 0xf9#8, 0x03#8, 0x0c#8, 0xaa#8, 0xf8#8, 0x03#8, 0x0d#8, 0xaa#8, 0xf5#8, 0xdf#8, 0x1a#8, 0xa9#8, 0xf7#8, 0x03#8, 0x0e#8, 0xaa#8, 0xfa#8, 0x03#8, 0x1c#8, 0xaa#8,
      0xfc#8, 0x03#8, 0x0f#8, 0xaa#8, 0xf5#8, 0x03#8, 0x1b#8, 0xaa#8, 0xfb#8, 0x03#8, 0x10#8, 0xaa#8, 0xea#8, 0xbf#8, 0x00#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xf0#8, 0x03#8, 0x1b#8, 0xaa#8, 0xfb#8, 0x03#8, 0x15#8, 0xaa#8, 0xee#8, 0x03#8, 0x17#8, 0xaa#8, 0xf5#8, 0xdf#8, 0x5a#8, 0xa9#8,
      0xef#8, 0x03#8, 0x1c#8, 0xaa#8, 0xfc#8, 0x03#8, 0x1a#8, 0xaa#8, 0xed#8, 0x03#8, 0x18#8, 0xaa#8, 0xec#8, 0x03#8, 0x19#8, 0xaa#8, 0xeb#8, 0x03#8, 0x16#8, 0xaa#8, 0xe9#8, 0xbf#8, 0x40#8, 0xf9#8, 0xf6#8, 0xc7#8, 0x40#8, 0xf9#8, 0x03#8, 0x00#8, 0x00#8, 0x14#8, 0xe9#8, 0x03#8, 0x0a#8, 0x2a#8,
      0xf6#8, 0x03#8, 0x02#8, 0x2a#8, 0xc8#8, 0x5d#8, 0x00#8, 0x12#8, 0xea#8, 0x5d#8, 0x18#8, 0x53#8, 0xe9#8, 0x03#8, 0x09#8, 0x2a#8, 0x08#8, 0x7d#8, 0x60#8, 0xd3#8, 0x1b#8, 0x1e#8, 0x48#8, 0xb3#8, 0x29#8, 0x81#8, 0x17#8, 0xaa#8, 0xca#8, 0x1e#8, 0x40#8, 0xb3#8, 0xe0#8, 0x43#8, 0x13#8, 0x91#8,
      0xec#8, 0x6b#8, 0x02#8, 0xf9#8, 0x08#8, 0xe1#8, 0x1c#8, 0xaa#8, 0xe9#8, 0x6f#8, 0x02#8, 0xf9#8, 0xfb#8, 0x73#8, 0x02#8, 0xf9#8, 0x08#8, 0x01#8, 0x0a#8, 0xaa#8, 0xeb#8, 0x7b#8, 0x02#8, 0xf9#8, 0xe8#8, 0x77#8, 0x02#8, 0xf9#8, 0xed#8, 0x7f#8, 0x02#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
      0xf8#8, 0x5b#8, 0x5c#8, 0xa9#8, 0x08#8, 0x00#8, 0x80#8, 0x92#8, 0x88#8, 0x02#8, 0x00#8, 0xf9#8, 0xb5#8, 0x00#8, 0x00#8, 0xb4#8, 0xe0#8, 0xdf#8, 0x40#8, 0xf9#8, 0xe1#8, 0x03#8, 0x15#8, 0xaa#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8
    ],
    relocs := [
      { offset := 0x010, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x05c, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x0ac, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x10c, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x188, kind := .call26, target := .atom cliDropGlueSpeAtom.id 0, addend := 0 },
      { offset := 0x1a8, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }
    ] }

set_option maxRecDepth 100000 in
theorem cliRunSub2aa8Atom_ok :
    checkSubCodeAtom cliRunAtom cliRunSub2aa8Atom 0x2aa8 = true := by decide

private theorem sroa_2bf0_w1 {x9 x23 w1 : BitVec 64}
    (hx9 : x9.truncate 32 = w1.truncate 32) (hx23 : x23.truncate 32 = (w1 >>> 32).truncate 32) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
      BitVec.zeroExtend 64 (BitVec.truncate 32 x9))) ||| x23 <<< 32 = w1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h9 := congrArg (fun v => v.getLsbD i) hx9
  have h23 := congrArg (fun v => v.getLsbD (i - 32)) hx23
  by_cases h32 : i < 32
  · simp [hi, h32] at h9 ⊢; exact h9
  · have hge : 32 ≤ i := by omega
    have hsub : i - 32 < 32 := by omega
    have hadd : 32 + (i - 32) = i := by omega
    simp [hi, h32, hge, hsub, hadd] at h23 ⊢; exact h23

private theorem mask56_bit : ∀ j : Fin 64, (72057594037927935#64)[j.1] = decide (j.1 < 56) := by decide
private theorem mask8_bit : ∀ j : Fin 64, (255#64)[j.1] = decide (j.1 < 8) := by decide
private theorem mask8c_bit : ∀ j : Fin 64, (0xffffffffffffff00#64)[j.1] = !decide (j.1 < 8) := by decide
private theorem mask24_bit : ∀ j : Fin 64, (16777215#64)[j.1] = decide (j.1 < 24) := by decide

private theorem sroa_2bf0_w2 {x27 x16 w2 : BitVec 64}
    (hx27 : x27 &&& 0x00ffffffffffffff#64 = w2 &&& 0x00ffffffffffffff#64)
    (hx16 : x16.truncate 8 = (w2 >>> 56).truncate 8) :
    (if (BitfieldOp.BFM == BitfieldOp.UBFM) = true then x16 <<< 56
     else x27 &&& ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 8 - 1) <<< 56) |||
       (x16 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 8 - 1)) <<< 56) = w2 := by
  change (x27 &&& ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 8 - 1) <<< 56) |||
    (x16 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 8 - 1)) <<< 56) = w2
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h27 := congrArg (fun v => v.getLsbD i) hx27
  have h16 := congrArg (fun v => v.getLsbD (i - 56)) hx16
  have m56 := mask56_bit ⟨i, hi⟩
  by_cases h56 : i < 56
  · simp [hi, h56, m56] at h27 ⊢; exact h27
  · have hs8 : i - 56 < 8 := by omega
    have hs64 : i - 56 < 64 := by omega
    have hadd : 56 + (i - 56) = i := by omega
    have m8 := mask8_bit ⟨i - 56, hs64⟩
    simp [hi, h56, hs8, hs64, hadd, m56, m8] at h16 ⊢; exact h16

private theorem sroa_2bf0_w3 {x22 x15 x14 x28 w3 : BitVec 64}
    (hx22 : x22.truncate 8 = w3.truncate 8) (hx15 : x15.truncate 24 = (w3 >>> 8).truncate 24)
    (hx14 : x14.truncate 24 = (w3 >>> 32).truncate 24) (hx28 : x28.truncate 8 = (w3 >>> 56).truncate 8) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 x14) &&&
      72057589759737855#64)) <<< 32 ||| x28 <<< 56 |||
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 x15) <<< 8)) &&&
        ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 8 - 1) |||
        x22 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 8 - 1)) = w3 := by
  have htr_and : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 x14) &&& 72057589759737855#64) =
      BitVec.truncate 32 x14 &&& 16777215#32 := by
    change BitVec.truncate 32 _ = BitVec.truncate 32 x14 &&& BitVec.truncate 32 72057589759737855#64
    apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [hj, show j < 64 by omega]
  rw [htr_and]; apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h22 := congrArg (fun v => v.getLsbD i) hx22
  have h15 := congrArg (fun v => v.getLsbD (i - 8)) hx15
  have h14 := congrArg (fun v => v.getLsbD (i - 32)) hx14
  have h28 := congrArg (fun v => v.getLsbD (i - 56)) hx28
  have m8 := mask8_bit ⟨i, hi⟩
  have m8c := mask8c_bit ⟨i, hi⟩
  by_cases h8 : i < 8
  · have h32 : i < 32 := by omega
    have h56 : i < 56 := by omega
    simp [hi, h8, h32, h56, m8, m8c] at h22 ⊢; exact h22
  · by_cases h32 : i < 32
    · have h56 : i < 56 := by omega
      have s24 : i - 8 < 24 := by omega
      have a8 : 8 + (i - 8) = i := by omega
      simp [hi, h8, h32, h56, s24, a8, m8, m8c] at h15 ⊢; exact h15
    · by_cases h56 : i < 56
      · have g32 : 32 ≤ i := by omega
        have s24 : i - 32 < 24 := by omega
        have s32 : i - 32 < 32 := by omega
        have s64 : i - 32 < 64 := by omega
        have a32 : 32 + (i - 32) = i := by omega
        have m24 := mask24_bit ⟨i - 32, s64⟩
        simp [hi, h8, h32, h56, g32, s24, s32, a32, m8, m8c, m24] at h14 ⊢; exact h14
      · have g32 : 32 ≤ i := by omega
        have ns24 : ¬(i - 32 < 24) := by omega
        have s32 : i - 32 < 32 := by omega
        have s64 : i - 32 < 64 := by omega
        have s8 : i - 56 < 8 := by omega
        have a56 : 56 + (i - 56) = i := by omega
        have m24 := mask24_bit ⟨i - 32, s64⟩
        simp [hi, h8, h32, h56, g32, ns24, s32, s8, a56, m8, m8c, m24] at h28 ⊢; exact h28

/-- `+0x2bf0..+0x2c84`: reassembles `SpeDetached6` at `spF + 0x4d0`, drops `SPE`, writes `-1` to `sretPtr`,
frees `me.name`, and calls `run_err_cleanup_2c54_at`. -/
theorem run_init_err_2bf0_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (rb0 rb : MachineRegs) (spF sretPtr storesPtr lPtr bPtr pPtr : BitVec 64)
    (lCap bCap pCap : Nat) (w0 w1 w2 w3 w4 w5 : BitVec 64) (st : StoresState) (pa sa remCap : Nat)
    (hpl_d : CliStoresDropPlacement pl) (hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64)
    (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64) (hstack : 96 + m.freeStackNeed ≤ remCap)
    (hl63 : lCap < 2 ^ 63) (hb63 : bCap < 2 ^ 63) (hp63 : pCap < 2 ^ 63)
    (hsp : rb.sp = spF) (hx19 : rb.x19 = storesPtr) (hx20 : rb.x20 = sretPtr)
    (hx21 : rb.x21 = BitVec.ofNat 64 lCap) (hsroa : SroaSpe2bf0 rb w0 w1 w2 w3 w4 w5)
    (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x2bf0#64) (pl.atomAddr cliRunAtom.id + 0x2c84#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x4d0#64) 48 ∗ ptsToU64 (spF + 0x1b8#64) .full lPtr ∗
        ptsToU64 (spF + 0x1c0#64) .full (BitVec.ofNat 64 bCap) ∗ ptsToU64 (spF + 0x1c8#64) .full bPtr ∗
        ptsToU64 (spF + 0x2a0#64) .full (BitVec.ofNat 64 pCap) ∗ ptsToU64 (spF + 0x2a8#64) .full pPtr ∗
        SpeDetached6 m.Block w0 w1 w2 w3 w4 w5 ∗ RawHeapBuf m.Block lCap lPtr ∗
        RawHeapBuf m.Block bCap bPtr ∗ RawHeapBuf m.Block pCap pPtr ∗
        ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗ m.Heap pa sa)
      (∃ₛ rb1 : MachineRegs, ⌜rb1.sp = spF ∧ RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x4d0#64) 48 ∗ ptsToUninit (spF + 0x1b8#64) 24 ∗ ptsToUninit (spF + 0x2a0#64) 16 ∗
        CliRunResultOwn pl m.Block sretPtr none ∗ ptsToUninit storesPtr 320 ∗ m.Heap pa sa) := by
  unfold ReachesAt
  have v188 := shiftAtomPl_no_veneers (parentId := cliRunAtom.id)
    (subId := cliRunSub2aa8Atom.id) (startOff := 0x2aa8) hpl_d.no_veneers cliRunSub2aa8Atom.id 0x188
  have v1a8 := shiftAtomPl_no_veneers (parentId := cliRunAtom.id)
    (subId := cliRunSub2aa8Atom.id) (startOff := 0x2aa8) hpl_d.no_veneers cliRunSub2aa8Atom.id 0x1a8
  have h4d0_bnd : (spF + 0x4d0#64).toNat + 48 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (0x4d0#64 : BitVec 64).toNat = 0x4d0 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  rcases hsroa with ⟨hx12, hx9, hx23, hx27, hx16, hx22, hx15, hx14, hx28, hx11, hx13⟩
  have hrb : rb = { rb with sp := spF, x19 := storesPtr, x20 := sretPtr,
                            x21 := BitVec.ofNat 64 lCap, x12 := w0, x11 := w4, x13 := w5 } := by
    cases rb; dsimp only at hsp hx19 hx20 hx21 hx12 hx11 hx13; rw [hsp, hx19, hx20, hx21, hx12, hx11, hx13]
  rw [hrb, ptsToUninit_add (addr := spF + 0x4d0#64) (m := 8) (n := 40) (by decide),
      ptsToUninit_add (addr := (spF + 0x4d0#64) + 8#64) (m := 8) (n := 32) (by decide),
      ptsToUninit_add (addr := ((spF + 0x4d0#64) + 8#64) + 8#64) (m := 8) (n := 24) (by decide),
      ptsToUninit_add (addr := (((spF + 0x4d0#64) + 8#64) + 8#64) + 8#64) (m := 8) (n := 16) (by decide),
      ptsToUninit_add (addr := ((((spF + 0x4d0#64) + 8#64) + 8#64) + 8#64) + 8#64) (m := 8) (n := 8) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_enter_cliRunSub cliRunSub2aa8Atom 0x2aa8 0x148 cliRunSub2aa8Atom_ok rfl
    (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x188
  have hre := speAnyOwn_reattach6 m.Block (dst := spF + 0x4d0#64) (w0 := w0) (w1 := w1)
    (w2 := w2) (w3 := w3) (w4 := w4) (w5 := w5) h4d0_bnd
  dsimp only [ptsToU64] at hre; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hre
  rw [sroa_2bf0_w1 hx9 hx23, sroa_2bf0_w2 hx27 hx16, sroa_2bf0_w3 hx22 hx15 hx14 hx28]; sep_rw [hre]
  rw [ptsToUninit_add (addr := sretPtr) (m := 8) (n := 336) (by decide)]
  sym_call (liftRunAtomOk cliRunSub2aa8Atom 0x2aa8
    (cli_drop_glue_spe_any_atom_ok m (spF + 0x4d0#64) pa sa hpl_d hctx_d hrt hm))
  have hcs_spe := ‹CalleeSavedPreserved _ _›
  sym_steps to 0x198
  refine reaches_pack_err_sret pl m.Block sretPtr hsret (by sep_frame; exact Entails.rfl) ?_
  sym_branch hcbzL
  · have hl0 : lCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcbzL
    subst hl0; rw [rawHeapBuf_zero, AtomSep.emp_sepConj]
    refine reaches_exit_cliRunSub cliRunSub2aa8Atom 0x2aa8 0x1ac 0x2c54#64 rfl (by sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rbA
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
      (run_err_cleanup_2c54_at m rb0 rbA spF storesPtr bPtr pPtr bCap pCap st pa sa remCap
        hpl_d hctx_d hrt hm hsp_al hsp_bnd hstack hb63 hp63 rfl rfl rfl rfl (runSimdSaved_step hcs_spe hsimd)) ?_
    sym_open_inv as ⟨rb1, hsp1, hsimd1⟩
    refine reaches_forget_u64_3 (spF + 0x1b8#64) lPtr (BitVec.ofNat 64 bCap) bPtr
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64_2 (spF + 0x2a0#64) (BitVec.ofNat 64 pCap) pPtr
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    sym_pack_post [rb1]
  · have hl_ne : lCap ≠ 0 := fun h0 => by subst h0; simp at hcbzL
    refine reaches_raw_ne_zero m.Block lPtr hl_ne (by sep_frame; exact Entails.rfl) fun hl_ptr_ne => ?_
    sym_steps to 0x1a8
    sym_call (liftRunSymOk cliRunSub2aa8Atom 0x2aa8 (dealloc_no_refund_in_runtime_ctx m lPtr lCap pa sa hpl_d hrt hm))
    have hcs_free := ‹CalleeSavedPreserved _ _›
    refine reaches_exit_cliRunSub cliRunSub2aa8Atom 0x2aa8 0x1ac 0x2c54#64 rfl (by sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rbA
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
      (run_err_cleanup_2c54_at m rb0 rbA spF storesPtr bPtr pPtr bCap pCap st pa sa remCap
        hpl_d hctx_d hrt hm hsp_al hsp_bnd hstack hb63 hp63 rfl rfl rfl rfl
        (runSimdSaved_step hcs_free (runSimdSaved_step hcs_spe hsimd))) ?_
    sym_open_inv as ⟨rb1, hsp1, hsimd1⟩
    refine reaches_forget_u64_3 (spF + 0x1b8#64) lPtr (BitVec.ofNat 64 bCap) bPtr
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64_2 (spF + 0x2a0#64) (BitVec.ofNat 64 pCap) pPtr
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    sym_pack_post [rb1]

/-- `+0x2b78..+0x2c84`: frees `regBs` (`rCap`, `rPtr`) and continues to `run_init_err_2bf0_at`. -/
theorem run_init_err_2b78_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (rb0 rb : MachineRegs) (spF sretPtr storesPtr rPtr lPtr bPtr pPtr : BitVec 64)
    (rCap lCap bCap pCap : Nat) (w0 w1 w2 w3 w4 w5 : BitVec 64) (st : StoresState) (pa sa remCap : Nat)
    (hpl_d : CliStoresDropPlacement pl) (hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64)
    (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64) (hstack : 96 + m.freeStackNeed ≤ remCap)
    (hr63 : rCap < 2 ^ 63) (hl63 : lCap < 2 ^ 63) (hb63 : bCap < 2 ^ 63) (hp63 : pCap < 2 ^ 63)
    (hsp : rb.sp = spF) (hx19 : rb.x19 = storesPtr) (hx20 : rb.x20 = sretPtr)
    (hx21 : rb.x21 = BitVec.ofNat 64 lCap) (hsroa : SroaSpe2b78 rb w0 w1 w2 w3 w4 w5)
    (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x2b78#64) (pl.atomAddr cliRunAtom.id + 0x2c84#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x4d0#64) 48 ∗ ptsToUninit (spF + 0x178#64) 8 ∗ ptsToUninit (spF + 0x188#64) 8 ∗
        ptsToU64 (spF + 0x198#64) .full (BitVec.ofNat 64 rCap) ∗ ptsToU64 (spF + 0x1a0#64) .full rPtr ∗
        ptsToUninit (spF + 0x1a8#64) 16 ∗ ptsToU64 (spF + 0x1b8#64) .full lPtr ∗
        ptsToU64 (spF + 0x1c0#64) .full (BitVec.ofNat 64 bCap) ∗ ptsToU64 (spF + 0x1c8#64) .full bPtr ∗
        ptsToU64 (spF + 0x2a0#64) .full (BitVec.ofNat 64 pCap) ∗ ptsToU64 (spF + 0x2a8#64) .full pPtr ∗
        SpeDetached6 m.Block w0 w1 w2 w3 w4 w5 ∗ RawHeapBuf m.Block rCap rPtr ∗
        RawHeapBuf m.Block lCap lPtr ∗ RawHeapBuf m.Block bCap bPtr ∗ RawHeapBuf m.Block pCap pPtr ∗
        ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗ m.Heap pa sa)
      (∃ₛ rb1 : MachineRegs, ⌜rb1.sp = spF ∧ RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x4d0#64) 48 ∗ ptsToUninit (spF + 0x178#64) 8 ∗ ptsToUninit (spF + 0x188#64) 8 ∗
        ptsToUninit (spF + 0x198#64) 56 ∗ ptsToUninit (spF + 0x2a0#64) 16 ∗
        CliRunResultOwn pl m.Block sretPtr none ∗ ptsToUninit storesPtr 320 ∗ m.Heap pa sa) := by
  unfold ReachesAt
  have v10c := shiftAtomPl_no_veneers (parentId := cliRunAtom.id)
    (subId := cliRunSub2aa8Atom.id) (startOff := 0x2aa8) hpl_d.no_veneers cliRunSub2aa8Atom.id 0x10c
  rcases hsroa with ⟨hx12, hx10, hx23, hx27, hx16, hx2, hx15, hx14, hx28, hx11, hx13⟩
  have hrb : rb = { rb with sp := spF, x19 := storesPtr, x20 := sretPtr, x21 := BitVec.ofNat 64 lCap } := by
    cases rb; dsimp only at hsp hx19 hx20 hx21; rw [hsp, hx19, hx20, hx21]
  rw [hrb]
  refine reaches_enter_cliRunSub cliRunSub2aa8Atom 0x2aa8 0x0d0 cliRunSub2aa8Atom_ok rfl
    (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x0d4; sym_branch hcbzR
  · have hr0 : rCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcbzR
    subst hr0; rw [rawHeapBuf_zero, AtomSep.emp_sepConj]
    sym_steps to 0x148
    refine reaches_exit_cliRunSub cliRunSub2aa8Atom 0x2aa8 0x148 0x2bf0#64 rfl (by sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rbA
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
      (run_init_err_2bf0_at m rb0 rbA spF sretPtr storesPtr lPtr bPtr pPtr lCap bCap pCap
        w0 w1 w2 w3 w4 w5 st pa sa remCap hpl_d hctx_d hrt hm hsp_al hsp_bnd hsret hstack hl63 hb63 hp63
        rfl rfl rfl rfl ⟨hx12,
          by dsimp [rbA]; apply BitVec.eq_of_getLsbD_eq; intro i hi
             have h := congrArg (fun v => v.getLsbD i) hx10; simp [hi, show i < 64 by omega] at h ⊢; exact h,
          hx23, hx27, hx16,
          by dsimp [rbA]; apply BitVec.eq_of_getLsbD_eq; intro i hi
             have h := congrArg (fun v => v.getLsbD i) hx2
             simp [hi, show i < 64 by omega] at h ⊢; exact h,
          hx15, hx14, hx28, hx11, hx13⟩ hsimd) ?_
    sym_open_inv as ⟨rb1, hsp1, hsimd1⟩
    refine reaches_forget_u64_2 (spF + 0x198#64) (BitVec.ofNat 64 0) rPtr
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x198#64) 16 16 (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x198#64) 32 24 (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    sym_pack_post [rb1]
  · have hr_ne : rCap ≠ 0 := fun h0 => by subst h0; simp at hcbzR
    refine reaches_raw_ne_zero m.Block rPtr hr_ne (by sep_frame; exact Entails.rfl) fun hr_ptr_ne => ?_
    sym_steps to 0x10c
    sym_call (liftRunSymOk cliRunSub2aa8Atom 0x2aa8 (dealloc_no_refund_in_runtime_ctx m rPtr rCap pa sa hpl_d hrt hm))
    have hcs := ‹CalleeSavedPreserved _ _›
    sym_steps to 0x148
    refine reaches_exit_cliRunSub cliRunSub2aa8Atom 0x2aa8 0x148 0x2bf0#64 rfl (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x178#64) rb.x10 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x188#64) rb.x2 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo (spF + 0x1a8#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
    sym_bind_regs rbA
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
      (run_init_err_2bf0_at m rb0 rbA spF sretPtr storesPtr lPtr bPtr pPtr lCap bCap pCap
        w0 w1 w2 w3 w4 w5 st pa sa remCap hpl_d hctx_d hrt hm hsp_al hsp_bnd hsret hstack hl63 hb63 hp63
        rfl rfl rfl rfl ⟨hx12, hx10, hx23, hx27, hx16, hx2, hx15, hx14, hx28, hx11, hx13⟩
        (runSimdSaved_step hcs hsimd)) ?_
    sym_open_inv as ⟨rb1, hsp1, hsimd1⟩
    refine reaches_forget_u64_2 (spF + 0x198#64) (BitVec.ofNat 64 rCap) rPtr
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x198#64) 16 16 (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x198#64) 32 24 (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    sym_pack_post [rb1]

end LibsignalBinary.Proofs.Cli.MainRunInit1

