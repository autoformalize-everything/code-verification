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
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.HrmSpecs
public import LibsignalBinary.Proofs.Cli.MainRunDefs
public import LibsignalBinary.Proofs.Cli.MainRunEpilogue1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunInit1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunInit2 -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Cli.IoDefs
import LibsignalBinary.Proofs.Cli.ParseDefs
import LibsignalBinary.Proofs.Cli.StoresDefs
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.MainRunReloc
import LibsignalBinary.Proofs.Cli.MainRunReloc2
import LibsignalBinary.Proofs.Cli.MainRunBundleLeaves

/-!
# `libsignal_cli::run` `Call::Init` `read_bundle` Stages 1 & 2a (`+0x0654..+0x0c6c`, `Cli.MainRunInit3`)

Proves `run_init_to_074c_at` (`identity-key` read & `IdentityKey::decode`) and
`run_init_074c_to_0c6c_at` (`registration-id` file read) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainRunInit3

open Arm64
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (SepProp SepPersistent CalleeSavedPreserved Dfrac Entails Reaches ReachesAt MachineRegs regsOwn StackBelow emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit ptsToUninit_add fdCredit fsEntries sepExists_intro sepConj_mono_left pure_sepConj_intro_left)
open AtomSep.ObjLink (LinkPlacement CodeAtom CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30 rdlAllocSpec_frameX16 rdlAllocSpec_frameX30)
open CryptoGames.LibsignalSession (IdentityKey ShaCompress SignalProtocolError)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (resultOkNeg2Word speTagBaseWord RustVecU8Own IdentityKeyAt PublicKeyAt ResultNeg2Own)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.IoDefs (IO_CALL_PHYS IO_CALL_SLOTS)
open LibsignalBinary.Proofs.Cli.ParseDefs (pathBytes)
open LibsignalBinary.Proofs.Cli.StoresDefs (regIdFileBytes PATH_PHYS PATH_SLOTS)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 dealloc_no_refund_in_runtime_ctx reaches_forget_ptsTo reaches_merge_uninit ofNat64_eq_zero_iff)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CliAddressOwn StoresState StoresOwn CliCallOwn CliHwStorageInv)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (decodeIdentityKey)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (identityKeyDecodeSpec_frameX16 identityKeyDecodeSpec_frameX30)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.HrmSpecs (CliAllPlacement CliAllLoadedCtx cliAllLoadedCtx_to_storesDrop cliRunAtom)
open LibsignalBinary.Proofs.Cli.MainRunDefs (idKeyFileBytes BundleAllValidRead bundleReadFileOpt readBundleData? storesPathSpec_frameX16 storesPathSpec_frameX30 CliMainRunLeafDeps VecU8Tail rustVecU8Own_open_slice speOwn_to_any)
open LibsignalBinary.Proofs.Cli.MainRunReloc (SpeDetached6 speAnyOwn_detach6)
open LibsignalBinary.Proofs.Cli.MainRunReloc2 (word64OfBytesLE_leBytes64_append cliAddr_detach_qpair)
open LibsignalBinary.Proofs.Cli.MainRunBundleLeaves (pers_pair reaches_drop_ro ptsToU64_pair_eq readSlice_leBytes64_pair reaches_prep_overlap22 extract_unreadable_slices readFileBundleSpec_frameX16 readFileBundleSpec_frameX30 read_file_bundle_sym_ok)
open LibsignalBinary.Proofs.Cli.MainRunEpilogue1 (RunSimdSaved runSimdSaved_step RawHeapBuf rawHeapBuf_zero reaches_raw_ne_zero reaches_vecTail_to_raw)
open LibsignalBinary.Proofs.Cli.MainRunInit1 (sp_off_props hrm_to_io extract_ro_pts_bnd hrm_ro_50 hrm_ro_13 hrm_ro_65 cliAddr_reattach_stp reaches_forget_u64 reaches_forget_u32 reaches_forget_u64_2 reaches_forget_u64_3 reaches_reclaim_init_call56 liftRunSymOk reaches_enter_cliRunSub reaches_exit_cliRunSub)
open LibsignalBinary.Proofs.Cli.MainRunInit2 (mov_lsr56_tr8 lsr_w8_tr24 mov_lsr_w8_tr24 ptsTo_32_to_4u64 le128_w128_le128 le32_tr32_ze64 reachesAt_mono_post InitFrame2Gap carve_init_frame2 InitBundlePass InitErrPost pack_overlap_spe6 reaches_forget_u64_6 reaches_finish_2bf0)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (shiftAtomPl_no_veneers checkSubCodeAtom)
open LibsignalBinary.Generated.Cli (cst4_offcAtom lanon_003f00a79e91920624d59726495b7b90_13Atom lanon_003f00a79e91920624d59726495b7b90_50Atom lanon_003f00a79e91920624d59726495b7b90_65Atom)
attribute [local irreducible] CliHwStorageInv

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30 rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 storesPathSpec_frameX16 storesPathSpec_frameX30
  readFileBundleSpec_frameX16 readFileBundleSpec_frameX30 identityKeyDecodeSpec_frameX16 identityKeyDecodeSpec_frameX30
  readSlice_leBytes64_pair le128_w128_le128 le32_tr32_ze64

@[expose] def INIT_READ5_PHYS : Nat := 5 * (PATH_PHYS + IO_CALL_PHYS) + 5 * mallocPhysCost 22 + 5 * mallocPhysCost 14
@[expose] def INIT_READ5_SLOTS : Nat := 5 * (PATH_SLOTS + IO_CALL_SLOTS) + 5 * mallocSlotsCost 22 + 5 * mallocSlotsCost 14
theorem w64_pair_0 (a b : BitVec 64) : word64OfBytesLE (leBytes64 a ++ leBytes64 b) 0 = a := word64OfBytesLE_leBytes64_append a (leBytes64 b)
theorem w64_pair_8 (a b : BitVec 64) : word64OfBytesLE (leBytes64 a ++ leBytes64 b) 8 = b := AtomSep.Pure.word64OfBytesLE_leBytes64 b
attribute [local simp] w64_pair_0 w64_pair_8

theorem reaches_pack_spe22 {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp} {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) (bufPtr w4 w5 : BitVec 64) {a b : List (BitVec 8)} (hne : bufPtr ≠ 0#64) (hbnd : bufPtr.toNat + 22 ≤ 2 ^ 64)
    (hperm : P ⊢ (ptsTo bufPtr .full a ∗ ptsTo (bufPtr + 14#64) .full b ∗ block bufPtr 22) ∗ R) (ha : a.length = 14) (hb : b.length = 8)
    (hk : Reaches onExit pc (SpeDetached6 block (speTagBaseWord + 1#64) 22#64 bufPtr 22#64 w4 w5 ∗ R) post) : Reaches onExit pc P post :=
  Reaches.mono_pre (Entails.trans hperm (sepConj_mono_left R (pack_overlap_spe6 (n := 22) ha hb (by decide) (by decide) hne hbnd))) hk

@[expose] def cliRunSub090cAtom : CodeAtom :=
  { id := { unit := "__cli_run_sub", idx := 0x090c }, align := 4,
    bytes := [
      0xca#8, 0x7e#8, 0x08#8, 0x53#8, 0xe0#8, 0x03#8, 0x1b#8, 0xaa#8, 0xe1#8, 0x03#8, 0x19#8, 0xaa#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0xf9#8, 0x03#8, 0x0b#8, 0xaa#8, 0xfb#8, 0x03#8, 0x0c#8, 0xaa#8, 0xea#8, 0xdb#8, 0x19#8, 0xa9#8, 0xf6#8, 0x03#8,
      0x13#8, 0xaa#8, 0xf3#8, 0x03#8, 0x14#8, 0xaa#8, 0xf4#8, 0x03#8, 0x15#8, 0xaa#8, 0xf5#8, 0x03#8, 0x09#8, 0xaa#8, 0xe8#8, 0xdf#8, 0x1a#8, 0xa9#8, 0xf7#8, 0x03#8, 0x1c#8, 0xaa#8, 0xfc#8, 0x03#8, 0x0d#8, 0xaa#8, 0xf8#8, 0x03#8, 0x0e#8, 0xaa#8,
      0xfa#8, 0x03#8, 0x10#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xed#8, 0x03#8, 0x1c#8, 0xaa#8, 0xfc#8, 0x03#8, 0x17#8, 0xaa#8, 0xe9#8, 0x03#8, 0x15#8, 0xaa#8, 0xf5#8, 0x03#8, 0x14#8, 0xaa#8, 0xf4#8, 0x03#8, 0x13#8, 0xaa#8, 0xf3#8, 0x03#8,
      0x16#8, 0xaa#8, 0xef#8, 0xdb#8, 0x59#8, 0xa9#8, 0xec#8, 0x03#8, 0x1b#8, 0xaa#8, 0xfb#8, 0xdf#8, 0x5a#8, 0xa9#8, 0xf0#8, 0x03#8, 0x1a#8, 0xaa#8, 0xee#8, 0x03#8, 0x18#8, 0xaa#8, 0xeb#8, 0x03#8, 0x19#8, 0xaa#8, 0x9c#8, 0x08#8, 0x00#8, 0x14#8
    ],
    relocs := [{ offset := 0x040, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }] }

set_option maxRecDepth 100000 in
private theorem cliRunSub090cAtom_ok : checkSubCodeAtom cliRunAtom cliRunSub090cAtom 0x090c = true := by decide

/-! ## 1. Stage 1 (`+0x0654..+0x074c`): Unpack `Call::Init`, Read & Decode `identity-key` -/

set_option maxHeartbeats 400000 in
private theorem run_init_0710_dec_err_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortEnv Q : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (pan : Bool) (rb0 rbD : MachineRegs) (spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr bPtr idPtr : BitVec 64)
    (lCap bCap idCap : Nat) (qTail : BitVec 128) (dqIn dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (rName bundleDir lName _idBs input tape : List (BitVec 8)) (rDev : BitVec 8) (err : SignalProtocolError) (st : StoresState)
    (pa1 sa1 physFloor slotsFloor remCap : Nat)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hl_le : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63) (hl_ne : lPtr ≠ 0#64) (hl_bnd : lPtr.toNat + lCap ≤ 2 ^ 64)
    (hb_le : bundleDir.length ≤ bCap) (hb63 : bCap < 2 ^ 63) (hb_ne : bPtr ≠ 0#64) (hb_bnd : bPtr.toNat + bCap ≤ 2 ^ 64)
    (hid63 : idCap < 2 ^ 63) (hstack : 8500 + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed ≤ remCap)
    (hpan0 : pan = false) (hpa1 : physFloor ≤ pa1) (hsa1 : slotsFloor ≤ sa1)
    (hspD : rbD.sp = spF) (hx19D : rbD.x19 = storesPtr) (hx20D : rbD.x20 = sretPtr) (hx21D : rbD.x21 = BitVec.ofNat 64 lCap)
    (hx25D : rbD.x25 = BitVec.ofNat 64 idCap) (hx27D : rbD.x27 = idPtr) (hx28D : rbD.x28 = BitVec.ofNat 64 bundleDir.length)
    (hsimdD : RunSimdSaved rb0 rbD)
    (herr : InitErrPost m rb0 spF sretPtr callPtr storesPtr inputPtr dqIn dqFs dqTape entries input physFloor slotsFloor remCap ⊢ Q) :
    Reaches onExit (pl.atomAddr cliRunAtom.id + 0x0710#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rbD ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x130#64) 0x80 ∗ ptsToU32 (spF + 0x1b0#64) .full (rDev.zeroExtend 32) ∗
        ptsToUninit (spF + 0x1b4#64) 4 ∗ ptsToU64 (spF + 0x1b8#64) .full lPtr ∗
        ptsToU64 (spF + 0x1c0#64) .full (BitVec.ofNat 64 bCap) ∗ ptsToU64 (spF + 0x1c8#64) .full bPtr ∗
        CliAddressOwn m.Block (spF + 0x2a0#64) .full rName rDev ∗
        ResultNeg2Own m.Block 32 IdentityKeyAt (spF + 0x4d0#64) .full (.error err) ∗
        ptsToUninit (spF + 0x1750#64) 48 ∗ ptsToUninit (spF + 0x23b0#64) 48 ∗
        RawHeapBuf m.Block idCap idPtr ∗ ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
        ptsTo bPtr .full bundleDir ∗ VecU8Tail m.Block bCap bPtr .full bundleDir ∗
        ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa1 sa1 ∗
        InitBundlePass pl (abortEnv := abortEnv) pan callPtr inputPtr nextPtr dqIn dqTape input tape spF qTail)
      (fun pc' => ⌜pc' = pl.atomAddr cliRunAtom.id + 0x2c84#64⌝ ∗ Q) := by
  have v094c := hpl.hrm.no_veneers cliRunAtom.id 0x094c
  have hpl_d := hpl.storesDrop; have hctx_d := cliAllLoadedCtx_to_storesDrop hctx
  have hstk_free : 96 + m.freeStackNeed ≤ remCap := by clear * - hstack; omega
  have hrbD : rbD = { rbD with sp := spF, x19 := storesPtr, x20 := sretPtr, x21 := BitVec.ofNat 64 lCap,
                               x25 := BitVec.ofNat 64 idCap, x27 := idPtr, x28 := BitVec.ofNat 64 bundleDir.length } := by
    cases rbD; dsimp only at *; rw [hspD, hx19D, hx20D, hx21D, hx25D, hx27D, hx28D]
  rw [hrbD]; dsimp only [ResultNeg2Own]; sep_rw [speOwn_to_any m.Block (spF + 0x4d0#64) .full err]
  sep_rw [speAnyOwn_detach6 m.Block (spF + 0x4d0#64)]
  sym_open_inv as ⟨w0, w1, w2, w3, w4, w5, _, hw0_ne, _⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hw0_add2 : w0 + 2#64 ≠ 0#64 := by dsimp [resultOkNeg2Word] at hw0_ne; clear * - hw0_ne; bv_omega
  sym_steps to 0x0728; sym_branch hdec_ok
  · sym_steps to 0x0908
    refine reaches_forget_u64_6 (spF + 0x4d0#64) w0 w1 w2 w3 w4 w5 (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_vecTail_to_raw m.Block bCap bPtr bundleDir hb_le hb_ne hb_bnd (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u32 (spF + 0x1b0#64) (rDev.zeroExtend 32) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x1b0#64) 4 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    sym_branch hid_cbz
    · have hid0 : idCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hid_cbz
      subst hid0; rw [rawHeapBuf_zero, AtomSep.emp_sepConj]
      refine reaches_merge_uninit (spF + 0x130#64) 0x80 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      sym_steps to 0x0ce8; sym_step; sym_bind_regs rbE
      exact Reaches.mono_pre (by dsimp only [Nat.reduceAdd, ptsToU64, ptsToU32]; sep_perm)
        (reachesAt_mono_post herr (reaches_finish_2bf0 (abortEnv := abortEnv) m pan rb0 rbE spF sretPtr callPtr storesPtr inputPtr nextPtr
          lPtr bPtr lCap bCap qTail w0 w1 w2 w3 w4 w5 dqIn dqFs dqTape entries rName lName input tape rDev st
          physFloor slotsFloor pa1 sa1 remCap hpl_d hctx_d hrt hm hsp_al hsp_bnd hsret hstk_free
          hl_le hl63 hl_ne hl_bnd hb63 hpan0 hpa1 hsa1 rfl rfl rfl rfl
          ⟨rfl, rfl, rfl, rfl, mov_lsr56_tr8 w2, rfl, mov_lsr_w8_tr24 w3, rfl, rfl, rfl, rfl⟩ hsimdD))
    · have hid_ne0 : idCap ≠ 0 := fun h0 => by subst h0; simp at hid_cbz
      have v040 := shiftAtomPl_no_veneers (parentId := cliRunAtom.id) (subId := cliRunSub090cAtom.id)
        (startOff := 0x090c) hpl.hrm.no_veneers cliRunSub090cAtom.id 0x040
      refine reaches_raw_ne_zero m.Block idPtr hid_ne0 (by sep_frame; exact Entails.rfl) fun _ => ?_
      rw [ptsToUninit_add (addr := spF + 0x130#64) (m := 0x68) (n := 0x18) (by decide), ptsToUninit_add (addr := (spF + 0x130#64) + 0x68#64) (m := 16) (n := 8) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine reaches_merge_uninit (spF + 0x1a8#64) 8 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_enter_cliRunSub cliRunSub090cAtom 0x090c 0x000 cliRunSub090cAtom_ok rfl (by sep_frame; exact Entails.rfl) ?_
      sym_steps to 0x040
      sym_call (liftRunSymOk cliRunSub090cAtom 0x090c (dealloc_no_refund_in_runtime_ctx m idPtr idCap pa1 sa1 hpl_d hrt hm))
      have hcsF := ‹CalleeSavedPreserved _ _›; sym_steps to 0x074; sym_step
      refine reaches_exit_cliRunSub cliRunSub090cAtom 0x090c 0x22e4 0x2bf0#64 rfl (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_ptsTo (spF + 0x198#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_; refine reaches_forget_ptsTo (spF + 0x1a8#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
      refine reaches_merge_uninit (spF + 0x130#64) 0x68 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x130#64) 0x78 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      sym_bind_regs rbE
      exact Reaches.mono_pre (by dsimp only [Nat.reduceAdd, ptsToU64, ptsToU32]; sep_perm)
        (reachesAt_mono_post herr (reaches_finish_2bf0 (abortEnv := abortEnv) m pan rb0 rbE spF sretPtr callPtr storesPtr inputPtr nextPtr
          lPtr bPtr lCap bCap qTail w0 w1 w2 w3 w4 w5 dqIn dqFs dqTape entries rName lName input tape rDev st
          physFloor slotsFloor pa1 sa1 remCap hpl_d hctx_d hrt hm hsp_al hsp_bnd hsret hstk_free
          hl_le hl63 hl_ne hl_bnd hb63 hpan0 hpa1 hsa1 rfl rfl rfl rfl
          ⟨rfl, rfl, by simp [rbE], by simp [rbE], mov_lsr56_tr8 w2, by simp [rbE],
           by apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [rbE, hi, show i < 64 by omega, show 8 + i < 32 by omega, show 8 + i < 64 by omega],
           rfl, rfl, rfl, rfl⟩ (runSimdSaved_step hcsF hsimdD)))
  · exfalso; exact hw0_add2 (bne_eq_false_iff_eq.mp hdec_ok)

set_option maxHeartbeats 400000 in
private theorem run_init_06f4_to_074c_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortEnv abortPre Q : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (F : ShaCompress) (K : MlKem) (ops : CliProtocolModelOps)
    (ext : CliExtProtocol onExit pl ctx m F K ops abortPre) (pan : Bool) (rb0 rbP : MachineRegs)
    (spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr bPtr idPtr : BitVec 64)
    (lCap bCap idCap : Nat) (qTail : BitVec 128) (dqIn dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (rName bundleDir lName idBs input tape : List (BitVec 8)) (rDev : BitVec 8) (st : StoresState)
    (paCur saCur pa1 sa1 physFloor slotsFloor remCap : Nat)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_nz : spF ≠ 0#64) (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hl_le : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63) (hl_ne : lPtr ≠ 0#64) (hl_bnd : lPtr.toNat + lCap ≤ 2 ^ 64)
    (hb_le : bundleDir.length ≤ bCap) (hb63 : bCap < 2 ^ 63) (hb_ne : bPtr ≠ 0#64) (hb_bnd : bPtr.toNat + bCap ≤ 2 ^ 64)
    (hid_le : idBs.length ≤ idCap) (hid63 : idCap < 2 ^ 63) (hid_ne : idPtr ≠ 0#64) (hid_bnd : idPtr.toNat + idCap ≤ 2 ^ 64)
    (hstack : 8500 + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed ≤ remCap)
    (hb_panic : readBundleData? entries bundleDir rDev = none → pan = false)
    (hidRead : bundleReadFileOpt entries bundleDir idKeyFileBytes = some idBs)
    (hpa_fl : physFloor ≤ paCur - (PATH_PHYS + IO_CALL_PHYS + mallocPhysCost 22))
    (hsa_fl : slotsFloor ≤ saCur - (PATH_SLOTS + IO_CALL_SLOTS + mallocSlotsCost 22))
    (hpa1 : paCur - PATH_PHYS - IO_CALL_PHYS ≤ pa1) (hsa1 : saCur - PATH_SLOTS - IO_CALL_SLOTS ≤ sa1)
    (hspP : rbP.sp = spF) (hx19P : rbP.x19 = storesPtr) (hx20P : rbP.x20 = sretPtr) (hx21P : rbP.x21 = BitVec.ofNat 64 lCap)
    (hx22P : rbP.x22 = BitVec.ofNat 64 idBs.length) (hx23P : rbP.x23 = BitVec.ofNat 64 idCap)
    (hx24P : rbP.x24 = BitVec.ofNat 64 bCap) (hx25P : rbP.x25 = BitVec.ofNat 64 idCap)
    (hx27P : rbP.x27 = idPtr) (hx28P : rbP.x28 = BitVec.ofNat 64 bundleDir.length) (hsimdP : RunSimdSaved rb0 rbP)
    (herr : pan = false → InitErrPost m rb0 spF sretPtr callPtr storesPtr inputPtr dqIn dqFs dqTape entries input physFloor slotsFloor remCap ⊢ Q)
    (hok : ∀ (bCap : Nat) (bPtr : BitVec 64) (idBs : List (BitVec 8)) (ik : IdentityKey) (pa1 sa1 : Nat) (rb1 : MachineRegs),
      bundleReadFileOpt entries bundleDir idKeyFileBytes = some idBs → decodeIdentityKey idBs = .ok ik →
      bundleDir.length ≤ bCap → bCap < 2 ^ 63 → bPtr ≠ 0#64 → bPtr.toNat + bCap ≤ 2 ^ 64 →
      paCur - (PATH_PHYS + IO_CALL_PHYS + mallocPhysCost 22) ≤ pa1 →
      saCur - (PATH_SLOTS + IO_CALL_SLOTS + mallocSlotsCost 22) ≤ sa1 →
      rb1.sp = spF → rb1.x19 = storesPtr → rb1.x20 = sretPtr → rb1.x21 = BitVec.ofNat 64 lCap →
      rb1.x22 = word64OfBytesLE ik.publicKey.bytes.toList 16 → rb1.x28 = BitVec.ofNat 64 bundleDir.length →
      RunSimdSaved rb0 rb1 →
      ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x074c#64) (pl.atomAddr cliRunAtom.id + 0x2c84#64)
        (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
          ptsToUninit (spF + 0x130#64) 0x50 ∗ ptsToU64 (spF + 0x180#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗
          ptsToUninit (spF + 0x188#64) 8 ∗ ptsToU64 (spF + 0x190#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗
          ptsToUninit (spF + 0x198#64) 16 ∗ ptsToU64 (spF + 0x1a8#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
          ptsToU32 (spF + 0x1b0#64) .full (rDev.zeroExtend 32) ∗ ptsToUninit (spF + 0x1b4#64) 4 ∗ ptsToU64 (spF + 0x1b8#64) .full lPtr ∗
          ptsToU64 (spF + 0x1c0#64) .full (BitVec.ofNat 64 bCap) ∗ ptsToU64 (spF + 0x1c8#64) .full bPtr ∗
          CliAddressOwn m.Block (spF + 0x2a0#64) .full rName rDev ∗ ptsToUninit (spF + 0x4d0#64) 48 ∗ ptsToUninit (spF + 0x1750#64) 48 ∗
          ptsToUninit (spF + 0x23b0#64) 48 ∗ ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
          ptsTo bPtr .full bundleDir ∗ VecU8Tail m.Block bCap bPtr .full bundleDir ∗ ptsToUninit sretPtr 344 ∗
          StoresOwn pl m.Block storesPtr .full st ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa1 sa1 ∗
          InitBundlePass pl (abortEnv := abortEnv) pan callPtr inputPtr nextPtr dqIn dqTape input tape spF qTail) Q) :
    Reaches onExit (pl.atomAddr cliRunAtom.id + 0x06f4#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rbP ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x130#64) 0x80 ∗ ptsToU32 (spF + 0x1b0#64) .full (rDev.zeroExtend 32) ∗
        ptsToUninit (spF + 0x1b4#64) 4 ∗ ptsToU64 (spF + 0x1b8#64) .full lPtr ∗ ptsToUninit (spF + 0x1c0#64) 8 ∗
        ptsToU64 (spF + 0x1c8#64) .full bPtr ∗ CliAddressOwn m.Block (spF + 0x2a0#64) .full rName rDev ∗
        ptsToUninit (spF + 0x4d0#64) 48 ∗ ptsToUninit (spF + 0x1750#64) 48 ∗ ptsToUninit (spF + 0x23b0#64) 48 ∗
        ptsTo idPtr .full idBs ∗ VecU8Tail m.Block idCap idPtr .full idBs ∗ ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
        ptsTo bPtr .full bundleDir ∗ VecU8Tail m.Block bCap bPtr .full bundleDir ∗ ptsToUninit sretPtr 344 ∗
        StoresOwn pl m.Block storesPtr .full st ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa1 sa1 ∗
        InitBundlePass pl (abortEnv := abortEnv) pan callPtr inputPtr nextPtr dqIn dqTape input tape spF qTail)
      (fun pc' => ⌜pc' = pl.atomAddr cliRunAtom.id + 0x2c84#64⌝ ∗ Q) := by
  rcases sp_off_props 0x4d0 48 hsp_nz hsp_al hsp_bnd (by decide) (by decide) (by decide) with ⟨_, _, h4d0_bnd⟩
  have v070c := hpl.hrm.no_veneers cliRunAtom.id 0x070c; have v0748 := hpl.hrm.no_veneers cliRunAtom.id 0x0748
  have v094c := hpl.hrm.no_veneers cliRunAtom.id 0x094c
  have hpl_d := hpl.storesDrop; have hctx_d := cliAllLoadedCtx_to_storesDrop hctx
  have hstk_free : 96 + m.freeStackNeed ≤ remCap := by clear * - hstack; omega
  have hrbP : rbP = { rbP with sp := spF, x19 := storesPtr, x20 := sretPtr, x21 := BitVec.ofNat 64 lCap,
                               x22 := BitVec.ofNat 64 idBs.length, x23 := BitVec.ofNat 64 idCap,
                               x24 := BitVec.ofNat 64 bCap, x25 := BitVec.ofNat 64 idCap,
                               x27 := idPtr, x28 := BitVec.ofNat 64 bundleDir.length } := by
    cases rbP; dsimp only at *; rw [hspP, hx19P, hx20P, hx21P, hx22P, hx23P, hx24P, hx25P, hx27P, hx28P]
  have hid_ne_neg1 : BitVec.ofNat 64 idCap + 1#64 ≠ 0#64 := by clear * - hid63; bv_omega
  rw [hrbP]; sym_steps to 0x06fc; sym_branch hcmn2
  · exfalso; exact hid_ne_neg1 (beq_iff_eq.mp hcmn2)
  · sym_steps to 0x070c
    sym_call (ext.identity_key_decode_ok (spF + 0x4d0#64) idPtr .full idBs)
    have hcsD := ‹CalleeSavedPreserved _ _›; have hsimdD := runSimdSaved_step hcsD hsimdP
    refine reaches_vecTail_to_raw m.Block idCap idPtr idBs hid_le hid_ne hid_bnd (by sep_frame; exact Entails.rfl) ?_
    cases hidDec : decodeIdentityKey idBs with
    | error err =>
      have hpan0 : pan = false := hb_panic (by simp [readBundleData?, hidRead, hidDec, Except.toOption])
      sym_bind_regs rbD
      refine Reaches.mono_pre ?_
        (run_init_0710_dec_err_at (abortEnv := abortEnv) m pan rb0 rbD spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr bPtr idPtr
          lCap bCap idCap qTail dqIn dqFs dqTape entries rName bundleDir lName idBs input tape rDev err st
          pa1 sa1 physFloor slotsFloor remCap hpl hctx hrt hm hsp_al hsp_bnd hsret
          hl_le hl63 hl_ne hl_bnd hb_le hb63 hb_ne hb_bnd hid63 hstack hpan0 (by omega) (by omega)
          rfl rfl rfl rfl rfl rfl rfl hsimdD (herr hpan0))
      dsimp only [ptsToU64, ptsToU32]; sep_perm
    | ok ik =>
      dsimp only [ResultNeg2Own, IdentityKeyAt, PublicKeyAt]; sym_open_inv as ⟨padIk8, _, _, hpadIk8⟩
      sep_rw [Entails.of_eq (ptsTo_32_to_4u64 (spF + 0x4d8#64) ik.publicKey.bytes.toList_length)]
      rw [ptsToUninit_add (addr := spF + 0x130#64) (m := 0x50) (n := 0x30) (by decide), ptsToUninit_add (addr := (spF + 0x130#64) + 0x50#64) (m := 8) (n := 0x28) (by decide),
          ptsToUninit_add (addr := ((spF + 0x130#64) + 0x50#64) + 8#64) (m := 8) (n := 0x20) (by decide), ptsToUninit_add (addr := (((spF + 0x130#64) + 0x50#64) + 8#64) + 8#64) (m := 8) (n := 0x18) (by decide),
          ptsToUninit_add (addr := ((((spF + 0x130#64) + 0x50#64) + 8#64) + 8#64) + 8#64) (m := 16) (n := 8) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x0728; sym_branch _hdec_err; sym_steps to 0x0738
      refine reaches_forget_u64_3 (spF + 0x4d0#64) resultOkNeg2Word (word64OfBytesLE ik.publicKey.bytes.toList 0) (word64OfBytesLE ik.publicKey.bytes.toList 8) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64_2 (spF + 0x4e8#64) (word64OfBytesLE ik.publicKey.bytes.toList 16) (word64OfBytesLE ik.publicKey.bytes.toList 24) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_ptsTo (spF + 0x4f8#64) 8 (by sep_frame; exact Entails.rfl) hpadIk8 ?_
      refine reaches_merge_uninit (spF + 0x4e8#64) 16 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x4d0#64) 24 24 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      sym_branch hid_cbz
      · have hid0 : idCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hid_cbz
        subst hid0; rw [rawHeapBuf_zero, AtomSep.emp_sepConj]; sym_bind_regs rb1
        exact Reaches.mono_pre (by dsimp only [ptsToU32]; sep_perm) (hok bCap bPtr idBs ik pa1 sa1 rb1 hidRead hidDec hb_le hb63 hb_ne hb_bnd (by omega) (by omega) rfl rfl rfl rfl rfl rfl hsimdD)
      · have hid_ne0 : idCap ≠ 0 := fun h0 => by subst h0; simp at hid_cbz
        refine reaches_raw_ne_zero m.Block idPtr hid_ne0 (by sep_frame; exact Entails.rfl) fun _ => ?_
        sym_steps to 0x0748; sym_call (dealloc_no_refund_in_runtime_ctx m idPtr idCap pa1 sa1 hpl_d hrt hm)
        have hcsF := ‹CalleeSavedPreserved _ _›; sym_bind_regs rb1
        exact Reaches.mono_pre (by dsimp only [ptsToU32]; sep_perm) (hok bCap bPtr idBs ik pa1 sa1 rb1 hidRead hidDec hb_le hb63 hb_ne hb_bnd (by omega) (by omega) rfl rfl rfl rfl rfl rfl (runSimdSaved_step hcsF hsimdD))

set_option maxHeartbeats 400000 in
private theorem run_init_06bc_id_err_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortEnv Q : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (pan : Bool) (rb0 rbR : MachineRegs) (spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr bPtr pPtr : BitVec 64)
    (lCap bCap pCap : Nat) (qTail : BitVec 128) (dqIn dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (rName bundleDir lName input tape : List (BitVec 8)) (rDev : BitVec 8) (st : StoresState)
    (paR saR physFloor slotsFloor remCap : Nat)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hl_le : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63) (hl_ne : lPtr ≠ 0#64) (hl_bnd : lPtr.toNat + lCap ≤ 2 ^ 64)
    (hb_le : bundleDir.length ≤ bCap) (hb63 : bCap < 2 ^ 63) (hb_ne : bPtr ≠ 0#64) (hb_bnd : bPtr.toNat + bCap ≤ 2 ^ 64)
    (hp63 : pCap < 2 ^ 63) (hstack : 8500 + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed ≤ remCap)
    (hpan0 : pan = false) (hpa_in : mallocPhysCost 22 ≤ paR) (hsa_in : mallocSlotsCost 22 ≤ saR)
    (hpa_fl : physFloor ≤ paR - mallocPhysCost 22) (hsa_fl : slotsFloor ≤ saR - mallocSlotsCost 22)
    (hspR : rbR.sp = spF) (hx19R : rbR.x19 = storesPtr) (hx20R : rbR.x20 = sretPtr)
    (hx21R : rbR.x21 = BitVec.ofNat 64 lCap) (hx24R : rbR.x24 = BitVec.ofNat 64 bCap) (hx26R : rbR.x26 = pPtr)
    (hsimdR : RunSimdSaved rb0 rbR)
    (herr : InitErrPost m rb0 spF sretPtr callPtr storesPtr inputPtr dqIn dqFs dqTape entries input physFloor slotsFloor remCap ⊢ Q) :
    Reaches onExit (pl.atomAddr cliRunAtom.id + 0x06bc#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rbR ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x130#64) 0x80 ∗ ptsToU32 (spF + 0x1b0#64) .full (rDev.zeroExtend 32) ∗
        ptsToUninit (spF + 0x1b4#64) 4 ∗ ptsToU64 (spF + 0x1b8#64) .full lPtr ∗
        ptsToUninit (spF + 0x1c0#64) 8 ∗ ptsToU64 (spF + 0x1c8#64) .full bPtr ∗
        CliAddressOwn m.Block (spF + 0x2a0#64) .full rName rDev ∗ ptsToUninit (spF + 0x4d0#64) 48 ∗
        ptsToU64 (spF + 0x1750#64) .full (BitVec.ofNat 64 pCap) ∗ ptsToU64 (spF + 0x1758#64) .full pPtr ∗
        ptsToU64 (spF + 0x1760#64) .full (BitVec.ofNat 64 (pathBytes bundleDir idKeyFileBytes).length) ∗
        ptsToUninit (spF + 0x1768#64) 24 ∗ ptsToU64 (spF + 0x23b0#64) .full (-1#64) ∗
        ptsToUninit (spF + 0x23b8#64) 16 ∗ ptsToUninit (spF + 0x23c8#64) 24 ∗
        RawHeapBuf m.Block pCap pPtr ∗ ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
        ptsTo bPtr .full bundleDir ∗ VecU8Tail m.Block bCap bPtr .full bundleDir ∗
        ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap paR saR ∗
        InitBundlePass pl (abortEnv := abortEnv) pan callPtr inputPtr nextPtr dqIn dqTape input tape spF qTail)
      (fun pc' => ⌜pc' = pl.atomAddr cliRunAtom.id + 0x2c84#64⌝ ∗ Q) := by
  have v06ec := hpl.hrm.no_veneers cliRunAtom.id 0x06ec; have v0878 := hpl.hrm.no_veneers cliRunAtom.id 0x0878
  have v0884 := hpl.hrm.no_veneers cliRunAtom.id 0x0884
  have hpl_d := hpl.storesDrop; have hctx_d := cliAllLoadedCtx_to_storesDrop hctx
  have hstk_free : 96 + m.freeStackNeed ≤ remCap := by clear * - hstack; omega
  have hrbR : rbR = { rbR with sp := spF, x19 := storesPtr, x20 := sretPtr, x21 := BitVec.ofNat 64 lCap, x24 := BitVec.ofNat 64 bCap, x26 := pPtr } := by
    cases rbR; dsimp only at *; rw [hspR, hx19R, hx20R, hx21R, hx24R, hx26R]
  rw [hrbR]; sym_steps to 0x06c4; sym_branch _hcmn; sym_call (rust_no_alloc_shim_in_runtime_ctx hpl.hrm.runtime hrt)
  have hcs3 := ‹CalleeSavedPreserved _ _›; sym_steps to 0x0884
  have hpure_a22 : 1 ≤ (22#64 : BitVec 64).toNat ∧ (22#64 : BitVec 64).toNat ≤ MAX_MALLOC_REQ ∧
      (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ (22#64 : BitVec 64).toNat ∧
      mallocPhysCost (22#64 : BitVec 64).toNat ≤ paR ∧ mallocSlotsCost (22#64 : BitVec 64).toNat ≤ saR :=
    ⟨by decide, by decide, by decide, by decide, hpa_in, hsa_in⟩
  sym_call (rust_alloc_in_runtime_ctx m paR saR hpl.hrm.runtime hrt hm)
  have hcs4 := ‹CalleeSavedPreserved _ _›; have hsimd4 := runSimdSaved_step hcs4 (runSimdSaved_step hcs3 hsimdR)
  sym_open_inv as ⟨hbuf_ne, _, _, hbuf_bnd⟩
  rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 22#64)).toNat = 22 from rfl] at hbuf_bnd ⊢
  sym_bind_regs rbAlloc; have hbuf_eq : rb_ret.x0 = rbAlloc.x0 := rfl; rw [hbuf_eq] at hbuf_ne hbuf_bnd ⊢
  sym_branch hoom
  · exfalso; exact hbuf_ne (beq_iff_eq.mp hoom)
  · have hro65 := Entails.trans (hrm_ro_65 hctx) (extract_unreadable_slices pl)
    refine Reaches.mono_pre (Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ctx ∗ _) (sepConj_mono_left _ (pers_pair Entails.rfl hro65))) ?_
    rw [ptsToUninit_add (addr := rbAlloc.x0) (m := 16) (n := 6) (by decide)]; sym_steps to 0x08b0
    refine reaches_prep_overlap22 rbAlloc.x0 hbuf_bnd (by sep_frame; exact Entails.rfl) rfl ?_; sym_steps to 0x08b8
    refine reaches_drop_ro (ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_65Atom.id) .discarded _ ∗
      ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_65Atom.id + 14#64) .discarded _) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_pack_spe22 m.Block rbAlloc.x0 (pl.atomAddr cst4_offcAtom.id) 4#64 hbuf_ne hbuf_bnd (by sep_frame; exact Entails.rfl) (by simp) rfl ?_
    refine reaches_vecTail_to_raw m.Block bCap bPtr bundleDir hb_le hb_ne hb_bnd (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u32 (spF + 0x1b0#64) (rDev.zeroExtend 32) (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x1b0#64) 4 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x130#64) 0x80 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x23b0#64) (-1#64) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x23b0#64) 8 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x23b0#64) 24 24 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    have h_at_06f4 : ∀ (rbQ : MachineRegs),
        rbQ.sp = spF → rbQ.x12 = speTagBaseWord + 1#64 → rbQ.x19 = storesPtr → rbQ.x20 = sretPtr →
        rbQ.x21 = BitVec.ofNat 64 lCap → rbQ.x22 = 22#64 → rbQ.x23 = -1#64 →
        rbQ.x24 = BitVec.ofNat 64 bCap → rbQ.x25 = 22#64 → rbQ.x27 = rbAlloc.x0 → RunSimdSaved rb0 rbQ →
        Reaches onExit (pl.atomAddr cliRunAtom.id + 0x06f4#64)
          (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rbQ ∗ StackBelow spF remCap ∗
            ptsToUninit (spF + 0x130#64) 0x88 ∗ ptsToU64 (spF + 0x1b8#64) .full lPtr ∗
            ptsToUninit (spF + 0x1c0#64) 8 ∗ ptsToU64 (spF + 0x1c8#64) .full bPtr ∗
            CliAddressOwn m.Block (spF + 0x2a0#64) .full rName rDev ∗ ptsToUninit (spF + 0x4d0#64) 48 ∗
            ptsToUninit (spF + 0x1750#64) 48 ∗ ptsToUninit (spF + 0x23b0#64) 48 ∗
            SpeDetached6 m.Block (speTagBaseWord + 1#64) 22#64 rbAlloc.x0 22#64 (pl.atomAddr cst4_offcAtom.id) 4#64 ∗
            ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗ RawHeapBuf m.Block bCap bPtr ∗
            ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗ openatCap ∗ fsEntries dqFs entries ∗
            m.Heap (paR - mallocPhysCost 22) (saR - mallocSlotsCost 22) ∗
            InitBundlePass pl (abortEnv := abortEnv) pan callPtr inputPtr nextPtr dqIn dqTape input tape spF qTail)
          (fun pc' => ⌜pc' = pl.atomAddr cliRunAtom.id + 0x2c84#64⌝ ∗ Q) := by
      intro rbQ hspQ hx12Q hx19Q hx20Q hx21Q hx22Q hx23Q hx24Q hx25Q hx27Q hsimdQ
      have hrbQ : rbQ = { rbQ with sp := spF, x12 := speTagBaseWord + 1#64, x19 := storesPtr, x20 := sretPtr,
                                   x21 := BitVec.ofNat 64 lCap, x22 := 22#64, x23 := -1#64,
                                   x24 := BitVec.ofNat 64 bCap, x25 := 22#64, x27 := rbAlloc.x0 } := by
        cases rbQ; dsimp only at *; rw [hspQ, hx12Q, hx19Q, hx20Q, hx21Q, hx22Q, hx23Q, hx24Q, hx25Q, hx27Q]
      rw [hrbQ]; sym_steps to 0x06fc; sym_branch _hcmn2; sym_steps to 0x08ec; sym_step; sym_bind_regs rbE
      exact Reaches.mono_pre (by dsimp only [Nat.reduceAdd, ptsToU64, ptsToU32]; sep_perm)
        (reachesAt_mono_post herr (reaches_finish_2bf0 (abortEnv := abortEnv) m pan rb0 rbE spF sretPtr callPtr storesPtr inputPtr nextPtr
          lPtr bPtr lCap bCap qTail (speTagBaseWord + 1#64) 22#64 rbAlloc.x0 22#64 (pl.atomAddr cst4_offcAtom.id) 4#64
          dqIn dqFs dqTape entries rName lName input tape rDev st physFloor slotsFloor (paR - mallocPhysCost 22) (saR - mallocSlotsCost 22) remCap
          hpl_d hctx_d hrt hm hsp_al hsp_bnd hsret hstk_free hl_le hl63 hl_ne hl_bnd hb63 hpan0 hpa_fl hsa_fl rfl rfl rfl rfl
          ⟨rfl, rfl, rfl, rfl, mov_lsr56_tr8 rbAlloc.x0, rfl, rfl, rfl, rfl, rfl, rfl⟩ hsimdQ))
    sym_branch hp_nz
    · have hp_ne0 : pCap ≠ 0 := fun h0 => by subst h0; simp at hp_nz
      refine reaches_raw_ne_zero m.Block pPtr hp_ne0 (by sep_frame; exact Entails.rfl) fun _ => ?_
      sym_steps to 0x06ec; sym_call (dealloc_no_refund_in_runtime_ctx m pPtr pCap (paR - mallocPhysCost 22) (saR - mallocSlotsCost 22) hpl_d hrt hm)
      have hcs5 := ‹CalleeSavedPreserved _ _›; sym_step
      refine reaches_forget_u64_3 (spF + 0x1750#64) (BitVec.ofNat 64 pCap) pPtr (BitVec.ofNat 64 (pathBytes bundleDir idKeyFileBytes).length) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x1750#64) 24 24 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      sym_bind_regs rbQ
      exact Reaches.mono_pre (by dsimp only [Nat.reduceAdd]; sep_perm) (h_at_06f4 rbQ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (runSimdSaved_step hcs5 hsimd4))
    · have hp0 : pCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp (by simpa using hp_nz)
      subst hp0; rw [rawHeapBuf_zero, AtomSep.emp_sepConj]; sym_step
      refine reaches_forget_u64_3 (spF + 0x1750#64) 0#64 pPtr (BitVec.ofNat 64 (pathBytes bundleDir idKeyFileBytes).length) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x1750#64) 24 24 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      sym_bind_regs rbQ
      exact Reaches.mono_pre (by dsimp only [Nat.reduceAdd]; sep_perm) (h_at_06f4 rbQ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hsimd4)

set_option maxHeartbeats 400000 in
theorem run_init_to_074c_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortEnv abortPre Q : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (F : ShaCompress) (K : MlKem) (ops : CliProtocolModelOps)
    (ext : CliExtProtocol onExit pl ctx m F K ops abortPre) (deps : CliMainRunLeafDeps onExit pl ctx m)
    (pan : Bool) (rb0 rb : MachineRegs) (spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr : BitVec 64)
    (lCap : Nat) (qTail : BitVec 128) (dqIn dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (rName bundleDir lName input tape : List (BitVec 8)) (rDev : BitVec 8) (st : StoresState)
    (paCur saCur physFloor slotsFloor remCap : Nat)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_nz : spF ≠ 0#64) (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hl_le : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63) (hl_ne : lPtr ≠ 0#64) (hl_bnd : lPtr.toNat + lCap ≤ 2 ^ 64)
    (hstack : 8500 + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed ≤ remCap)
    (hbv : BundleAllValidRead entries bundleDir) (hb_panic : readBundleData? entries bundleDir rDev = none → pan = false)
    (hpa_in : PATH_PHYS + IO_CALL_PHYS + mallocPhysCost 22 ≤ paCur) (hsa_in : PATH_SLOTS + IO_CALL_SLOTS + mallocSlotsCost 22 ≤ saCur)
    (hpa_fl : physFloor ≤ paCur - (PATH_PHYS + IO_CALL_PHYS + mallocPhysCost 22)) (hsa_fl : slotsFloor ≤ saCur - (PATH_SLOTS + IO_CALL_SLOTS + mallocSlotsCost 22))
    (hsp : rb.sp = spF) (hx19 : rb.x19 = storesPtr) (hx20 : rb.x20 = sretPtr)
    (hx21 : rb.x21 = BitVec.ofNat 64 lCap) (hx25 : rb.x25 = callPtr) (hx28 : rb.x28 = lPtr) (hsimd : RunSimdSaved rb0 rb)
    (herr : pan = false → InitErrPost m rb0 spF sretPtr callPtr storesPtr inputPtr dqIn dqFs dqTape entries input physFloor slotsFloor remCap ⊢ Q)
    (hok : ∀ (bCap : Nat) (bPtr : BitVec 64) (idBs : List (BitVec 8)) (ik : IdentityKey) (pa1 sa1 : Nat) (rb1 : MachineRegs),
      bundleReadFileOpt entries bundleDir idKeyFileBytes = some idBs → decodeIdentityKey idBs = .ok ik →
      bundleDir.length ≤ bCap → bCap < 2 ^ 63 → bPtr ≠ 0#64 → bPtr.toNat + bCap ≤ 2 ^ 64 →
      paCur - (PATH_PHYS + IO_CALL_PHYS + mallocPhysCost 22) ≤ pa1 → saCur - (PATH_SLOTS + IO_CALL_SLOTS + mallocSlotsCost 22) ≤ sa1 →
      rb1.sp = spF → rb1.x19 = storesPtr → rb1.x20 = sretPtr → rb1.x21 = BitVec.ofNat 64 lCap →
      rb1.x22 = word64OfBytesLE ik.publicKey.bytes.toList 16 → rb1.x28 = BitVec.ofNat 64 bundleDir.length → RunSimdSaved rb0 rb1 →
      ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x074c#64) (pl.atomAddr cliRunAtom.id + 0x2c84#64)
        (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
          ptsToUninit (spF + 0x130#64) 0x50 ∗ ptsToU64 (spF + 0x180#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗
          ptsToUninit (spF + 0x188#64) 8 ∗ ptsToU64 (spF + 0x190#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗
          ptsToUninit (spF + 0x198#64) 16 ∗ ptsToU64 (spF + 0x1a8#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
          ptsToU32 (spF + 0x1b0#64) .full (rDev.zeroExtend 32) ∗ ptsToUninit (spF + 0x1b4#64) 4 ∗
          ptsToU64 (spF + 0x1b8#64) .full lPtr ∗ ptsToU64 (spF + 0x1c0#64) .full (BitVec.ofNat 64 bCap) ∗ ptsToU64 (spF + 0x1c8#64) .full bPtr ∗
          CliAddressOwn m.Block (spF + 0x2a0#64) .full rName rDev ∗
          ptsToUninit (spF + 0x4d0#64) 48 ∗ ptsToUninit (spF + 0x1750#64) 48 ∗ ptsToUninit (spF + 0x23b0#64) 48 ∗
          ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
          ptsTo bPtr .full bundleDir ∗ VecU8Tail m.Block bCap bPtr .full bundleDir ∗
          ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗
          openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa1 sa1 ∗
          InitBundlePass pl (abortEnv := abortEnv) pan callPtr inputPtr nextPtr dqIn dqTape input tape spF qTail) Q) :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x0654#64) (pl.atomAddr cliRunAtom.id + 0x2c84#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToUninit spF 0x1d0 ∗ ptsToU128 (spF + 0x1d0#64) .full qTail ∗
        ptsToUninit (spF + 0x1e0#64) (10736 - 0x1e0) ∗
        ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗ ptsToUninit sretPtr 344 ∗
        CliCallOwn m.Block callPtr .full (.init rName rDev bundleDir) ∗ StoresOwn pl m.Block storesPtr .full st ∗
        ptsTo inputPtr dqIn input ∗ CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap paCur saCur ∗ (if pan then abortEnv else emp)) Q := by
  rcases sp_off_props 0x2a0 32 hsp_nz hsp_al hsp_bnd (by decide) (by decide) (by decide) with ⟨_, _, h2a0_bnd⟩
  rcases sp_off_props 0x4d0 48 hsp_nz hsp_al hsp_bnd (by decide) (by decide) (by decide) with ⟨_, _, h4d0_bnd⟩
  rcases sp_off_props 0x1750 48 hsp_nz hsp_al hsp_bnd (by decide) (by decide) (by decide) with ⟨_, _, h1750_bnd⟩
  rcases sp_off_props 0x23b0 48 hsp_nz hsp_al hsp_bnd (by decide) (by decide) (by decide) with ⟨h23b0_nz, h23b0_al, h23b0_bnd⟩
  have v06a0 := hpl.hrm.no_veneers cliRunAtom.id 0x06a0; have v06b8 := hpl.hrm.no_veneers cliRunAtom.id 0x06b8
  have v06ec := hpl.hrm.no_veneers cliRunAtom.id 0x06ec; have v070c := hpl.hrm.no_veneers cliRunAtom.id 0x070c
  have v0748 := hpl.hrm.no_veneers cliRunAtom.id 0x0748; have v0878 := hpl.hrm.no_veneers cliRunAtom.id 0x0878
  have v0884 := hpl.hrm.no_veneers cliRunAtom.id 0x0884; have v094c := hpl.hrm.no_veneers cliRunAtom.id 0x094c
  have hpl_d := hpl.storesDrop; have hctx_d := cliAllLoadedCtx_to_storesDrop hctx
  have hstk_free : 96 + m.freeStackNeed ≤ remCap := by clear * - hstack; omega
  rcases hbv with ⟨hbv_id, _, _, _, _⟩; have _ := hbv_id.1; unfold ReachesAt
  have hrb : rb = { rb with sp := spF, x19 := storesPtr, x20 := sretPtr,
                            x21 := BitVec.ofNat 64 lCap, x25 := callPtr, x28 := lPtr } := by
    cases rb; dsimp only at hsp hx19 hx20 hx21 hx25 hx28; rw [hsp, hx19, hx20, hx21, hx25, hx28]
  rw [hrb]; dsimp only [CliCallOwn]; sym_open_inv as ⟨_⟩
  sep_rw [cliAddr_detach_qpair m.Block callPtr rName rDev]; sym_open_inv as ⟨q0, q1, _, _⟩
  sep_rw [rustVecU8Own_open_slice m.Block (callPtr + 32#64) .full bundleDir]
  sym_open_inv as ⟨bCap, bPtr, _, hb_le, hb63, hb_ne, hb_bnd, hb_len_bnd⟩
  sep_rw [carve_init_frame2 spF]
  rw [ptsToUninit_add (addr := spF + 0x1b0#64) (m := 4) (n := 4) (by decide),
      ptsToUninit_add (addr := spF + 0x1750#64) (m := 24) (n := 24) (by decide),
      ptsToUninit_add (addr := spF + 0x23b0#64) (m := 24) (n := 24) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hl_ne_neg1 : BitVec.ofNat 64 lCap + 1#64 ≠ 0#64 := by clear * - hl63; bv_omega
  sym_steps to 0x0664; sym_branch hme_eq
  · exfalso; exact hl_ne_neg1 (beq_iff_eq.mp hme_eq)
  · sym_steps to 0x0670
    refine reaches_reclaim_init_call56 callPtr q0 q1 (BitVec.ofNat 64 bCap) bPtr
      (BitVec.ofNat 64 bundleDir.length) (by sep_frame; exact Entails.rfl) ?_
    sep_rw [cliAddr_reattach_stp m.Block (dst := spF + 0x2a0#64) (name := rName) (dev := rDev) (q0 := q0) (q1 := q1) h2a0_bnd]
    dsimp only [CliAddressOwn]; sym_open_inv as ⟨padR7, hp2a0, hpadR7⟩
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x0678
    refine reaches_forget_ptsTo (spF + 0x1d0#64) 16 (by dsimp only [ptsToU128]; sep_frame; exact Entails.rfl) rfl ?_
    have hcloseR : (RustVecU8Own m.Block (spF + 0x2a0#64) .full rName ∗
        ptsToU8 (spF + 0x2b8#64) .full rDev ∗ ptsTo (spF + 0x2b9#64) .full padR7) ⊢
        CliAddressOwn m.Block (spF + 0x2a0#64) .full rName rDev := by
      dsimp only [CliAddressOwn]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine Entails.trans ?_ (sepExists_intro _ padR7)
      exact pure_sepConj_intro_left ⟨hp2a0, hpadR7⟩ Entails.rfl
    sep_rw [hcloseR]
    have hro50 := extract_ro_pts_bnd (hrm_ro_50 hctx)
    change ctx ⊢ ⌜(pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_50Atom.id).toNat + idKeyFileBytes.length ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_50Atom.id) .discarded idKeyFileBytes at hro50
    refine Reaches.mono_pre (Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ctx ∗ _) (sepConj_mono_left _ (pers_pair Entails.rfl hro50))) ?_
    sym_open_inv as ⟨hro50_bnd⟩; sym_steps to 0x06a0
    have hfold_pass : (ptsToUninit (spF + 0x1d0#64) 16 ∗ ptsToU128 (spF + 0x260#64) .full qTail ∗
        InitFrame2Gap spF ∗ ptsToUninit callPtr 56 ∗ ptsTo inputPtr dqIn input ∗
        CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ (if pan then abortEnv else emp)) ⊢
        InitBundlePass pl (abortEnv := abortEnv) pan callPtr inputPtr nextPtr dqIn dqTape input tape spF qTail := Entails.rfl
    sep_rw [hfold_pass]
    sym_call (deps.path_ok (spF + 0x1750#64) bPtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_50Atom.id)
      .full .discarded bundleDir idKeyFileBytes paCur saCur)
    have hcs1 := ‹CalleeSavedPreserved _ _›
    refine reaches_drop_ro (ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_50Atom.id) .discarded idKeyFileBytes) (by sep_frame; exact Entails.rfl) ?_
    sep_rw [rustVecU8Own_open_slice m.Block (spF + 0x1750#64) .full (pathBytes bundleDir idKeyFileBytes)]
    sym_open_inv as ⟨pCap, pPtr, _, hp_le, hp63, hp_ne, hp_bnd, hp_len_bnd⟩
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x06b8
    sym_call (read_file_bundle_sym_ok m (spF + 0x23b0#64) pPtr dqFs .full entries bundleDir idKeyFileBytes
      (paCur - PATH_PHYS) (saCur - PATH_SLOTS) hpl.io (hrm_to_io hctx) hm)
    have hcs2 := ‹CalleeSavedPreserved _ _›
    have hsimd2 := runSimdSaved_step hcs2 (runSimdSaved_step hcs1 hsimd)
    refine reaches_vecTail_to_raw m.Block pCap pPtr (pathBytes bundleDir idKeyFileBytes) hp_le hp_ne hp_bnd (by sep_frame; exact Entails.rfl) ?_
    cases hidRead : bundleReadFileOpt entries bundleDir idKeyFileBytes with
    | none =>
      have hpan0 : pan = false := hb_panic (by simp [readBundleData?, hidRead])
      dsimp only; sym_open_inv as ⟨paR, saR, hpaR, hsaR⟩; sym_bind_regs rbR
      refine Reaches.mono_pre ?_
        (run_init_06bc_id_err_at (abortEnv := abortEnv) m pan rb0 rbR spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr bPtr pPtr
          lCap bCap pCap qTail dqIn dqFs dqTape entries rName bundleDir lName input tape rDev st
          paR saR physFloor slotsFloor remCap hpl hctx hrt hm hsp_al hsp_bnd hsret
          hl_le hl63 hl_ne hl_bnd hb_le hb63 hb_ne hb_bnd hp63 hstack hpan0 (by omega) (by omega) (by omega) (by omega)
          rfl rfl rfl rfl rfl rfl hsimd2 (herr hpan0))
      dsimp only [ptsToU64, ptsToU32]; simp only [BitVec.reduceNeg]; sep_perm
    | some idBs =>
      dsimp only; sym_open_inv as ⟨idCap, idPtr, pa1, sa1, _, _, hpa1, hsa1, hid_le, hid63, hid_ne, hid_bnd⟩
      have hid_ne_neg1 : BitVec.ofNat 64 idCap + 1#64 ≠ 0#64 := by clear * - hid63; bv_omega
      sym_steps to 0x06c4; sym_branch hcmn
      · exfalso; exact hid_ne_neg1 (beq_iff_eq.mp hcmn)
      · sym_steps to 0x06dc
        refine reaches_forget_u64_3 (spF + 0x1750#64) (BitVec.ofNat 64 pCap) pPtr (BitVec.ofNat 64 (pathBytes bundleDir idKeyFileBytes).length) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x1750#64) 24 24 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_u64_3 (spF + 0x23b0#64) (BitVec.ofNat 64 idCap) idPtr (BitVec.ofNat 64 idBs.length) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x23b0#64) 24 24 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        sym_branch hp_cbz
        · have hp0 : pCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hp_cbz
          subst hp0; rw [rawHeapBuf_zero, AtomSep.emp_sepConj]; sym_bind_regs rbP
          exact Reaches.mono_pre (by dsimp only [ptsToU32]; sep_perm) (run_init_06f4_to_074c_at m F K ops ext pan rb0 rbP spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr bPtr idPtr lCap bCap idCap qTail dqIn dqFs dqTape entries rName bundleDir lName idBs input tape rDev st paCur saCur pa1 sa1 physFloor slotsFloor remCap hpl hctx hrt hm hsp_nz hsp_al hsp_bnd hsret hl_le hl63 hl_ne hl_bnd hb_le hb63 hb_ne hb_bnd hid_le hid63 hid_ne hid_bnd hstack hb_panic hidRead hpa_fl hsa_fl (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hsimd2 herr hok)
        · have hp_ne0 : pCap ≠ 0 := fun h0 => by subst h0; simp at hp_cbz
          refine reaches_raw_ne_zero m.Block pPtr hp_ne0 (by sep_frame; exact Entails.rfl) fun _ => ?_
          sym_steps to 0x06ec; sym_call (dealloc_no_refund_in_runtime_ctx m pPtr pCap pa1 sa1 hpl_d hrt hm)
          have hcsP := ‹CalleeSavedPreserved _ _›; sym_step; sym_bind_regs rbP
          exact Reaches.mono_pre (by dsimp only [ptsToU32]; sep_perm) (run_init_06f4_to_074c_at m F K ops ext pan rb0 rbP spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr bPtr idPtr lCap bCap idCap qTail dqIn dqFs dqTape entries rName bundleDir lName idBs input tape rDev st paCur saCur pa1 sa1 physFloor slotsFloor remCap hpl hctx hrt hm hsp_nz hsp_al hsp_bnd hsret hl_le hl63 hl_ne hl_bnd hb_le hb63 hb_ne hb_bnd hid_le hid63 hid_ne hid_bnd hstack hb_panic hidRead hpa_fl hsa_fl (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (runSimdSaved_step hcsP hsimd2) herr hok)

/-! ## 2. Stage 2a (`+0x074c..+0x0c6c`): Read `registration-id` -/

set_option maxHeartbeats 400000 in
private theorem run_init_0c6c_reg_err_tail_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortEnv Q : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (pan : Bool) (rb0 rbQ : MachineRegs)
    (spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr bPtr bufPtr : BitVec 64) (lCap bCap : Nat) (qTail : BitVec 128)
    (dqIn dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry) (rName lName input tape : List (BitVec 8))
    (rDev : BitVec 8) (st : StoresState) (pa1 sa1 physFloor slotsFloor remCap : Nat)
    (hpl_d : StoresDrop1.CliStoresDropPlacement pl) (hctx_d : ctx ⊢ StoresDrop1.CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64)
    (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64) (hstk_free : 96 + m.freeStackNeed ≤ remCap)
    (hl_le : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63) (hl_ne : lPtr ≠ 0#64) (hl_bnd : lPtr.toNat + lCap ≤ 2 ^ 64)
    (hb63 : bCap < 2 ^ 63) (hpan0 : pan = false) (hpa_fl : physFloor ≤ pa1) (hsa_fl : slotsFloor ≤ sa1)
    (hspQ : rbQ.sp = spF) (hx12Q : rbQ.x12 = speTagBaseWord + 1#64) (hx19Q : rbQ.x19 = storesPtr) (hx20Q : rbQ.x20 = sretPtr)
    (hx21Q : rbQ.x21 = BitVec.ofNat 64 lCap) (hx23Q : rbQ.x23 = -1#64) (hx25Q : rbQ.x25 = 22#64) (hsimdQ : RunSimdSaved rb0 rbQ)
    (herr : InitErrPost m rb0 spF sretPtr callPtr storesPtr inputPtr dqIn dqFs dqTape entries input physFloor slotsFloor remCap ⊢ Q) :
    Reaches onExit (pl.atomAddr cliRunAtom.id + 0x0c6c#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rbQ ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x130#64) 0x50 ∗ ptsToUninit (spF + 0x180#64) 8 ∗ ptsToUninit (spF + 0x188#64) 8 ∗
        ptsToUninit (spF + 0x190#64) 8 ∗ ptsTo (spF + 0x198#64) .full (leBytes64 22#64 ++ leBytes64 bufPtr) ∗
        ptsToUninit (spF + 0x1a8#64) 8 ∗ ptsToUninit (spF + 0x1b0#64) 4 ∗ ptsToUninit (spF + 0x1b4#64) 4 ∗
        ptsToU64 (spF + 0x1b8#64) .full lPtr ∗ ptsToU64 (spF + 0x1c0#64) .full (BitVec.ofNat 64 bCap) ∗
        ptsToU64 (spF + 0x1c8#64) .full bPtr ∗ CliAddressOwn m.Block (spF + 0x2a0#64) .full rName rDev ∗
        ptsToUninit (spF + 0x4d0#64) 48 ∗ ptsToUninit (spF + 0x1750#64) 48 ∗ ptsToUninit (spF + 0x23b0#64) 48 ∗
        SpeDetached6 m.Block (speTagBaseWord + 1#64) 22#64 bufPtr 22#64 (pl.atomAddr cst4_offcAtom.id) 4#64 ∗
        ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗ RawHeapBuf m.Block bCap bPtr ∗
        ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗ openatCap ∗ fsEntries dqFs entries ∗
        m.Heap pa1 sa1 ∗ InitBundlePass pl (abortEnv := abortEnv) pan callPtr inputPtr nextPtr dqIn dqTape input tape spF qTail)
      (fun pc' => ⌜pc' = pl.atomAddr cliRunAtom.id + 0x2c84#64⌝ ∗ Q) := by
  have hrbQ : rbQ = { rbQ with sp := spF, x12 := speTagBaseWord + 1#64, x19 := storesPtr, x20 := sretPtr,
                               x21 := BitVec.ofNat 64 lCap, x23 := -1#64, x25 := 22#64 } := by
    cases rbQ; dsimp only at *; rw [hspQ, hx12Q, hx19Q, hx20Q, hx21Q, hx23Q, hx25Q]
  rw [hrbQ]; sym_steps to 0x0c70; sym_branch _hcmn2; sym_steps to 0x0d20; sym_step
  refine reaches_forget_ptsTo (spF + 0x198#64) 16 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_merge_uninit (spF + 0x1b0#64) 4 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x1a8#64) 8 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x198#64) 16 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x190#64) 8 32 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x188#64) 8 40 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x180#64) 8 48 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x130#64) 0x50 56 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rbE
  exact Reaches.mono_pre (by dsimp only [Nat.reduceAdd, ptsToU64, ptsToU32]; sep_perm)
    (reachesAt_mono_post herr (reaches_finish_2bf0 (abortEnv := abortEnv) m pan rb0 rbE spF sretPtr callPtr storesPtr inputPtr nextPtr
      lPtr bPtr lCap bCap qTail (speTagBaseWord + 1#64) 22#64 bufPtr 22#64 (pl.atomAddr cst4_offcAtom.id) 4#64
      dqIn dqFs dqTape entries rName lName input tape rDev st physFloor slotsFloor pa1 sa1 remCap
      hpl_d hctx_d hrt hm hsp_al hsp_bnd hsret hstk_free hl_le hl63 hl_ne hl_bnd hb63 hpan0 hpa_fl hsa_fl rfl rfl rfl rfl
      ⟨rfl, by simp [rbE], by simp [rbE], by simp [rbE], mov_lsr56_tr8 bufPtr,
       rfl, rfl, rfl, rfl, rfl, rfl⟩ hsimdQ))

set_option maxHeartbeats 400000 in
private theorem run_init_0784_reg_err_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortEnv Q : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (pan : Bool) (rb0 rbR : MachineRegs) (spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr bPtr pPtr : BitVec 64)
    (lCap bCap pCap : Nat) (qTail : BitVec 128) (dqIn dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (rName bundleDir lName input tape : List (BitVec 8)) (rDev : BitVec 8) (ik : IdentityKey) (st : StoresState)
    (paR saR physFloor slotsFloor remCap : Nat)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hl_le : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63) (hl_ne : lPtr ≠ 0#64) (hl_bnd : lPtr.toNat + lCap ≤ 2 ^ 64)
    (hb_le : bundleDir.length ≤ bCap) (hb63 : bCap < 2 ^ 63) (hb_ne : bPtr ≠ 0#64) (hb_bnd : bPtr.toNat + bCap ≤ 2 ^ 64)
    (hp63 : pCap < 2 ^ 63) (hstack : 8500 + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed ≤ remCap)
    (hpan0 : pan = false) (hpa_in : mallocPhysCost 22 ≤ paR) (hsa_in : mallocSlotsCost 22 ≤ saR)
    (hpa_fl : physFloor ≤ paR - mallocPhysCost 22) (hsa_fl : slotsFloor ≤ saR - mallocSlotsCost 22)
    (hspR : rbR.sp = spF) (hx19R : rbR.x19 = storesPtr) (hx20R : rbR.x20 = sretPtr)
    (hx21R : rbR.x21 = BitVec.ofNat 64 lCap) (hx26R : rbR.x26 = bPtr) (hx27R : rbR.x27 = pPtr) (hsimdR : RunSimdSaved rb0 rbR)
    (herr : InitErrPost m rb0 spF sretPtr callPtr storesPtr inputPtr dqIn dqFs dqTape entries input physFloor slotsFloor remCap ⊢ Q) :
    Reaches onExit (pl.atomAddr cliRunAtom.id + 0x0784#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rbR ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x130#64) 0x50 ∗ ptsToU64 (spF + 0x180#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗
        ptsToUninit (spF + 0x188#64) 8 ∗ ptsToU64 (spF + 0x190#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗
        ptsToUninit (spF + 0x198#64) 16 ∗ ptsToU64 (spF + 0x1a8#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
        ptsToU32 (spF + 0x1b0#64) .full (rDev.zeroExtend 32) ∗ ptsToUninit (spF + 0x1b4#64) 4 ∗
        ptsToU64 (spF + 0x1b8#64) .full lPtr ∗ ptsToU64 (spF + 0x1c0#64) .full (BitVec.ofNat 64 bCap) ∗
        ptsToU64 (spF + 0x1c8#64) .full bPtr ∗ CliAddressOwn m.Block (spF + 0x2a0#64) .full rName rDev ∗
        ptsToU64 (spF + 0x4d0#64) .full (BitVec.ofNat 64 pCap) ∗ ptsToU64 (spF + 0x4d8#64) .full pPtr ∗
        ptsToU64 (spF + 0x4e0#64) .full (BitVec.ofNat 64 (pathBytes bundleDir regIdFileBytes).length) ∗
        ptsToUninit (spF + 0x4e8#64) 24 ∗ ptsToU64 (spF + 0x1750#64) .full (-1#64) ∗
        ptsToUninit (spF + 0x1758#64) 16 ∗ ptsToUninit (spF + 0x1768#64) 24 ∗ ptsToUninit (spF + 0x23b0#64) 48 ∗
        RawHeapBuf m.Block pCap pPtr ∗ ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
        ptsTo bPtr .full bundleDir ∗ VecU8Tail m.Block bCap bPtr .full bundleDir ∗
        ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap paR saR ∗
        InitBundlePass pl (abortEnv := abortEnv) pan callPtr inputPtr nextPtr dqIn dqTape input tape spF qTail)
      (fun pc' => ⌜pc' = pl.atomAddr cliRunAtom.id + 0x2c84#64⌝ ∗ Q) := by
  have v0c14 := hpl.hrm.no_veneers cliRunAtom.id 0x0c14; have v0c20 := hpl.hrm.no_veneers cliRunAtom.id 0x0c20
  have v0c64 := hpl.hrm.no_veneers cliRunAtom.id 0x0c64
  have hpl_d := hpl.storesDrop; have hctx_d := cliAllLoadedCtx_to_storesDrop hctx
  have hstk_free : 96 + m.freeStackNeed ≤ remCap := by clear * - hstack; omega
  have hrbR : rbR = { rbR with sp := spF, x19 := storesPtr, x20 := sretPtr, x21 := BitVec.ofNat 64 lCap, x26 := bPtr, x27 := pPtr } := by
    cases rbR; dsimp only at *; rw [hspR, hx19R, hx20R, hx21R, hx26R, hx27R]
  rw [hrbR]; sym_steps to 0x078c; sym_branch _hcmn
  sym_call (rust_no_alloc_shim_in_runtime_ctx hpl.hrm.runtime hrt)
  have hcs3 := ‹CalleeSavedPreserved _ _›; sym_steps to 0x0c20
  have hpure_a22 : 1 ≤ (22#64 : BitVec 64).toNat ∧ (22#64 : BitVec 64).toNat ≤ MAX_MALLOC_REQ ∧
      (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ (22#64 : BitVec 64).toNat ∧
      mallocPhysCost (22#64 : BitVec 64).toNat ≤ paR ∧ mallocSlotsCost (22#64 : BitVec 64).toNat ≤ saR :=
    ⟨by decide, by decide, by decide, by decide, hpa_in, hsa_in⟩
  sym_call (rust_alloc_in_runtime_ctx m paR saR hpl.hrm.runtime hrt hm)
  have hcs4 := ‹CalleeSavedPreserved _ _›; have hsimd4 := runSimdSaved_step hcs4 (runSimdSaved_step hcs3 hsimdR)
  sym_open_inv as ⟨hbuf_ne, _, _, hbuf_bnd⟩
  rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 22#64)).toNat = 22 from rfl] at hbuf_bnd ⊢
  sym_bind_regs rbAlloc; have hbuf_eq : rb_ret.x0 = rbAlloc.x0 := rfl; rw [hbuf_eq] at hbuf_ne hbuf_bnd ⊢
  sym_branch hoom
  · exfalso; exact hbuf_ne (beq_iff_eq.mp hoom)
  · have hro65 := Entails.trans (hrm_ro_65 hctx) (extract_unreadable_slices pl)
    refine Reaches.mono_pre (Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ctx ∗ _) (sepConj_mono_left _ (pers_pair Entails.rfl hro65))) ?_
    rw [ptsToUninit_add (addr := rbAlloc.x0) (m := 16) (n := 6) (by decide)]; sym_steps to 0x0c44
    refine reaches_prep_overlap22 rbAlloc.x0 hbuf_bnd (by sep_frame; exact Entails.rfl) rfl ?_; sym_steps to 0x0c54
    rw [show leBytes64 (BitVec.zeroExtend 64 (BitVec.truncate 32 22#64)) ++ leBytes64 rb_ret.x0 = leBytes64 22#64 ++ leBytes64 rbAlloc.x0 from rfl]
    refine reaches_pack_spe22 m.Block rbAlloc.x0 (pl.atomAddr cst4_offcAtom.id) 4#64 hbuf_ne hbuf_bnd (by sep_frame; exact Entails.rfl) (by simp) rfl ?_
    refine reaches_vecTail_to_raw m.Block bCap bPtr bundleDir hb_le hb_ne hb_bnd (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x180#64) (word64OfBytesLE ik.publicKey.bytes.toList 0) (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0x190#64) (word64OfBytesLE ik.publicKey.bytes.toList 24) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x1a8#64) (word64OfBytesLE ik.publicKey.bytes.toList 8) (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u32 (spF + 0x1b0#64) (rDev.zeroExtend 32) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x1750#64) (-1#64) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x1750#64) 8 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x1750#64) 24 24 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64_3 (spF + 0x4d0#64) (BitVec.ofNat 64 pCap) pPtr (BitVec.ofNat 64 (pathBytes bundleDir regIdFileBytes).length) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x4d0#64) 24 24 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    sym_branch hp_cbz
    · have hp0 : pCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hp_cbz
      subst hp0; rw [rawHeapBuf_zero, AtomSep.emp_sepConj]; sym_bind_regs rbQ
      exact Reaches.mono_pre (by dsimp only [Nat.reduceAdd]; sep_cancel)
        (run_init_0c6c_reg_err_tail_at m pan rb0 rbQ spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr bPtr rbAlloc.x0
          lCap bCap qTail dqIn dqFs dqTape entries rName lName input tape rDev st (paR - mallocPhysCost 22) (saR - mallocSlotsCost 22)
          physFloor slotsFloor remCap hpl_d hctx_d hrt hm hsp_al hsp_bnd hsret hstk_free hl_le hl63 hl_ne hl_bnd hb63 hpan0 hpa_fl hsa_fl
          rfl rfl rfl rfl rfl rfl rfl hsimd4 herr)
    · have hp_ne0 : pCap ≠ 0 := fun h0 => by subst h0; simp at hp_cbz
      refine reaches_raw_ne_zero m.Block pPtr hp_ne0 (by sep_frame; exact Entails.rfl) fun _ => ?_
      sym_steps to 0x0c64; sym_call (dealloc_no_refund_in_runtime_ctx m pPtr pCap (paR - mallocPhysCost 22) (saR - mallocSlotsCost 22) hpl_d hrt hm)
      have hcs5 := ‹CalleeSavedPreserved _ _›; sym_step; sym_bind_regs rbQ
      exact Reaches.mono_pre (by dsimp only [Nat.reduceAdd]; sep_cancel)
        (run_init_0c6c_reg_err_tail_at m pan rb0 rbQ spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr bPtr rbAlloc.x0
          lCap bCap qTail dqIn dqFs dqTape entries rName lName input tape rDev st (paR - mallocPhysCost 22) (saR - mallocSlotsCost 22)
          physFloor slotsFloor remCap hpl_d hctx_d hrt hm hsp_al hsp_bnd hsret hstk_free hl_le hl63 hl_ne hl_bnd hb63 hpan0 hpa_fl hsa_fl
          rfl rfl rfl rfl rfl rfl rfl (runSimdSaved_step hcs5 hsimd4) herr)

set_option maxHeartbeats 400000 in
theorem run_init_074c_to_0c6c_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortEnv Q : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (deps : CliMainRunLeafDeps onExit pl ctx m) (pan : Bool) (rb0 rb1 : MachineRegs)
    (spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr bPtr : BitVec 64) (lCap bCap : Nat) (qTail : BitVec 128)
    (dqIn dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (rName bundleDir lName idBs input tape : List (BitVec 8)) (rDev : BitVec 8) (ik : IdentityKey) (st : StoresState)
    (pa1 sa1 physFloor slotsFloor remCap : Nat)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_nz : spF ≠ 0#64) (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hl_le : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63) (hl_ne : lPtr ≠ 0#64) (hl_bnd : lPtr.toNat + lCap ≤ 2 ^ 64)
    (hb_le : bundleDir.length ≤ bCap) (hb63 : bCap < 2 ^ 63) (hb_ne : bPtr ≠ 0#64) (hb_bnd : bPtr.toNat + bCap ≤ 2 ^ 64)
    (hstack : 8500 + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed ≤ remCap)
    (hbv : BundleAllValidRead entries bundleDir) (hb_panic : readBundleData? entries bundleDir rDev = none → pan = false)
    (hidRead : bundleReadFileOpt entries bundleDir idKeyFileBytes = some idBs) (_hidDec : decodeIdentityKey idBs = .ok ik)
    (hpa_in : PATH_PHYS + IO_CALL_PHYS + mallocPhysCost 22 ≤ pa1) (hsa_in : PATH_SLOTS + IO_CALL_SLOTS + mallocSlotsCost 22 ≤ sa1)
    (hpa_fl : physFloor ≤ pa1 - (PATH_PHYS + IO_CALL_PHYS + mallocPhysCost 22)) (hsa_fl : slotsFloor ≤ sa1 - (PATH_SLOTS + IO_CALL_SLOTS + mallocSlotsCost 22))
    (hsp : rb1.sp = spF) (hx19 : rb1.x19 = storesPtr) (hx20 : rb1.x20 = sretPtr)
    (hx21 : rb1.x21 = BitVec.ofNat 64 lCap) (hx22 : rb1.x22 = word64OfBytesLE ik.publicKey.bytes.toList 16)
    (hx28 : rb1.x28 = BitVec.ofNat 64 bundleDir.length) (hsimd : RunSimdSaved rb0 rb1)
    (herr : pan = false → InitErrPost m rb0 spF sretPtr callPtr storesPtr inputPtr dqIn dqFs dqTape entries input physFloor slotsFloor remCap ⊢ Q)
    (hok : ∀ (rCap : Nat) (rPtr : BitVec 64) (regBs : List (BitVec 8)) (pa2 sa2 : Nat) (rb2 : MachineRegs),
      bundleReadFileOpt entries bundleDir regIdFileBytes = some regBs →
      regBs.length ≤ rCap → rCap < 2 ^ 63 → rPtr ≠ 0#64 → rPtr.toNat + rCap ≤ 2 ^ 64 →
      pa1 - (PATH_PHYS + IO_CALL_PHYS + mallocPhysCost 22) ≤ pa2 → sa1 - (PATH_SLOTS + IO_CALL_SLOTS + mallocSlotsCost 22) ≤ sa2 →
      rb2.sp = spF → rb2.x19 = storesPtr → rb2.x20 = sretPtr → rb2.x21 = BitVec.ofNat 64 lCap →
      rb2.x22 = word64OfBytesLE ik.publicKey.bytes.toList 16 → rb2.x23 = BitVec.ofNat 64 rCap →
      rb2.x25 = BitVec.ofNat 64 regBs.length → rb2.x26 = bPtr → rb2.x28 = BitVec.ofNat 64 bundleDir.length → RunSimdSaved rb0 rb2 →
      ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x0c6c#64) (pl.atomAddr cliRunAtom.id + 0x2c84#64)
        (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb2 ∗ StackBelow spF remCap ∗
          ptsToUninit (spF + 0x130#64) 0x50 ∗ ptsToU64 (spF + 0x180#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗
          ptsToUninit (spF + 0x188#64) 8 ∗ ptsToU64 (spF + 0x190#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗
          ptsToU64 (spF + 0x198#64) .full (BitVec.ofNat 64 rCap) ∗ ptsToU64 (spF + 0x1a0#64) .full rPtr ∗
          ptsToU64 (spF + 0x1a8#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
          ptsToU32 (spF + 0x1b0#64) .full (rDev.zeroExtend 32) ∗ ptsToUninit (spF + 0x1b4#64) 4 ∗
          ptsToU64 (spF + 0x1b8#64) .full lPtr ∗ ptsToU64 (spF + 0x1c0#64) .full (BitVec.ofNat 64 bCap) ∗ ptsToU64 (spF + 0x1c8#64) .full bPtr ∗
          CliAddressOwn m.Block (spF + 0x2a0#64) .full rName rDev ∗
          ptsToUninit (spF + 0x4d0#64) 48 ∗ ptsToUninit (spF + 0x1750#64) 48 ∗ ptsToUninit (spF + 0x23b0#64) 48 ∗
          ptsTo rPtr .full regBs ∗ VecU8Tail m.Block rCap rPtr .full regBs ∗
          ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
          ptsTo bPtr .full bundleDir ∗ VecU8Tail m.Block bCap bPtr .full bundleDir ∗
          ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗
          openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa2 sa2 ∗
          InitBundlePass pl (abortEnv := abortEnv) pan callPtr inputPtr nextPtr dqIn dqTape input tape spF qTail) Q) :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x074c#64) (pl.atomAddr cliRunAtom.id + 0x2c84#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x130#64) 0x50 ∗ ptsToU64 (spF + 0x180#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗
        ptsToUninit (spF + 0x188#64) 8 ∗ ptsToU64 (spF + 0x190#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗
        ptsToUninit (spF + 0x198#64) 16 ∗ ptsToU64 (spF + 0x1a8#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
        ptsToU32 (spF + 0x1b0#64) .full (rDev.zeroExtend 32) ∗ ptsToUninit (spF + 0x1b4#64) 4 ∗
        ptsToU64 (spF + 0x1b8#64) .full lPtr ∗ ptsToU64 (spF + 0x1c0#64) .full (BitVec.ofNat 64 bCap) ∗ ptsToU64 (spF + 0x1c8#64) .full bPtr ∗
        CliAddressOwn m.Block (spF + 0x2a0#64) .full rName rDev ∗
        ptsToUninit (spF + 0x4d0#64) 48 ∗ ptsToUninit (spF + 0x1750#64) 48 ∗ ptsToUninit (spF + 0x23b0#64) 48 ∗
        ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
        ptsTo bPtr .full bundleDir ∗ VecU8Tail m.Block bCap bPtr .full bundleDir ∗
        ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa1 sa1 ∗
        InitBundlePass pl (abortEnv := abortEnv) pan callPtr inputPtr nextPtr dqIn dqTape input tape spF qTail) Q := by
  rcases sp_off_props 0x4d0 48 hsp_nz hsp_al hsp_bnd (by decide) (by decide) (by decide) with ⟨_, _, h4d0_bnd⟩
  rcases sp_off_props 0x1750 48 hsp_nz hsp_al hsp_bnd (by decide) (by decide) (by decide) with ⟨h1750_nz, h1750_al, h1750_bnd⟩
  have v0768 := hpl.hrm.no_veneers cliRunAtom.id 0x0768; have v0780 := hpl.hrm.no_veneers cliRunAtom.id 0x0780
  have v0c14 := hpl.hrm.no_veneers cliRunAtom.id 0x0c14; have v0c20 := hpl.hrm.no_veneers cliRunAtom.id 0x0c20
  have v0c64 := hpl.hrm.no_veneers cliRunAtom.id 0x0c64
  have hpl_d := hpl.storesDrop; have hctx_d := cliAllLoadedCtx_to_storesDrop hctx
  have hstk_free : 96 + m.freeStackNeed ≤ remCap := by clear * - hstack; omega
  have hb_len_bnd : bPtr.toNat + bundleDir.length ≤ 2 ^ 64 := by omega
  rcases hbv with ⟨_, hbv_reg, _, _, _⟩; have _ := hbv_reg.1; unfold ReachesAt
  have hrb1 : rb1 = { rb1 with sp := spF, x19 := storesPtr, x20 := sretPtr, x21 := BitVec.ofNat 64 lCap,
                               x22 := word64OfBytesLE ik.publicKey.bytes.toList 16, x28 := BitVec.ofNat 64 bundleDir.length } := by
    cases rb1; dsimp only at *; rw [hsp, hx19, hx20, hx21, hx22, hx28]
  rw [hrb1, ptsToUninit_add (addr := spF + 0x4d0#64) (m := 24) (n := 24) (by decide), ptsToUninit_add (addr := spF + 0x1750#64) (m := 24) (n := 24) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hro13 := extract_ro_pts_bnd (hrm_ro_13 hctx)
  change ctx ⊢ ⌜(pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_13Atom.id).toNat + regIdFileBytes.length ≤ 2 ^ 64⌝ ∗ ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_13Atom.id) .discarded regIdFileBytes at hro13
  refine Reaches.mono_pre (Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ctx ∗ _) (sepConj_mono_left _ (pers_pair Entails.rfl hro13))) ?_
  sym_open_inv as ⟨hro13_bnd⟩; sym_steps to 0x0768
  sym_call (deps.path_ok (spF + 0x4d0#64) bPtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_13Atom.id) .full .discarded bundleDir regIdFileBytes pa1 sa1)
  have hcs1 := ‹CalleeSavedPreserved _ _›
  refine reaches_drop_ro (ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_13Atom.id) .discarded regIdFileBytes) (by sep_frame; exact Entails.rfl) ?_
  sep_rw [rustVecU8Own_open_slice m.Block (spF + 0x4d0#64) .full (pathBytes bundleDir regIdFileBytes)]
  sym_open_inv as ⟨pCap, pPtr, _, hp_le, hp63, hp_ne, hp_bnd, hp_len_bnd⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x0780
  sym_call (read_file_bundle_sym_ok m (spF + 0x1750#64) pPtr dqFs .full entries bundleDir regIdFileBytes (pa1 - PATH_PHYS) (sa1 - PATH_SLOTS) hpl.io (hrm_to_io hctx) hm)
  have hcs2 := ‹CalleeSavedPreserved _ _›; have hsimd2 := runSimdSaved_step hcs2 (runSimdSaved_step hcs1 hsimd)
  refine reaches_vecTail_to_raw m.Block pCap pPtr (pathBytes bundleDir regIdFileBytes) hp_le hp_ne hp_bnd (by sep_frame; exact Entails.rfl) ?_
  cases hregRead : bundleReadFileOpt entries bundleDir regIdFileBytes with
  | none =>
    have hpan0 : pan = false := hb_panic (by simp [readBundleData?, hidRead, hregRead, Except.toOption])
    dsimp only; sym_open_inv as ⟨paR, saR, hpaR, hsaR⟩; sym_bind_regs rbR
    refine Reaches.mono_pre ?_ (run_init_0784_reg_err_at (abortEnv := abortEnv) m pan rb0 rbR spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr bPtr pPtr lCap bCap pCap qTail dqIn dqFs dqTape entries rName bundleDir lName input tape rDev ik st paR saR physFloor slotsFloor remCap hpl hctx hrt hm hsp_al hsp_bnd hsret hl_le hl63 hl_ne hl_bnd hb_le hb63 hb_ne hb_bnd hp63 hstack hpan0 (by omega) (by omega) (by omega) (by omega) rfl rfl rfl rfl rfl rfl hsimd2 (herr hpan0))
    dsimp only [ptsToU64, ptsToU32]; simp only [BitVec.reduceNeg]; sep_perm
  | some regBs =>
    dsimp only; sym_open_inv as ⟨rCap, rPtr, pa2, sa2, _, _, hpa2, hsa2, hr_le, hr63, hr_ne, hr_bnd⟩
    have hr_ne_neg1 : BitVec.ofNat 64 rCap + 1#64 ≠ 0#64 := by clear * - hr63; bv_omega
    sym_steps to 0x078c; sym_branch hcmn
    · exfalso; exact hr_ne_neg1 (beq_iff_eq.mp hcmn)
    · sym_steps to 0x0c54
      have hp198 := (ptsToU64_pair_eq (spF + 0x198#64) (BitVec.ofNat 64 rCap) rPtr).symm; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp198; sep_rw [Entails.of_eq hp198]
      refine reaches_forget_u64_3 (spF + 0x4d0#64) (BitVec.ofNat 64 pCap) pPtr (BitVec.ofNat 64 (pathBytes bundleDir regIdFileBytes).length) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x4d0#64) 24 24 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64_3 (spF + 0x1750#64) (BitVec.ofNat 64 rCap) rPtr (BitVec.ofNat 64 regBs.length) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x1750#64) 24 24 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      sym_branch hp_cbz
      · have hp0 : pCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hp_cbz
        subst hp0; rw [rawHeapBuf_zero, AtomSep.emp_sepConj]; sym_bind_regs rb2
        exact Reaches.mono_pre (by sep_perm) (hok rCap rPtr regBs pa2 sa2 rb2 hregRead hr_le hr63 hr_ne hr_bnd (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl rfl rfl hsimd2)
      · have hp_ne0 : pCap ≠ 0 := fun h0 => by subst h0; simp at hp_cbz
        refine reaches_raw_ne_zero m.Block pPtr hp_ne0 (by sep_frame; exact Entails.rfl) fun _ => ?_
        sym_steps to 0x0c64; sym_call (dealloc_no_refund_in_runtime_ctx m pPtr pCap pa2 sa2 hpl_d hrt hm)
        have hcsP := ‹CalleeSavedPreserved _ _›; sym_step; sym_bind_regs rb2
        exact Reaches.mono_pre (by sep_perm) (hok rCap rPtr regBs pa2 sa2 rb2 hregRead hr_le hr63 hr_ne hr_bnd (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl rfl rfl (runSimdSaved_step hcsP hsimd2))

end LibsignalBinary.Proofs.Cli.MainRunInit3
