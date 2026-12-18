/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.HrmSpecs
public import LibsignalBinary.Proofs.Cli.MainRunDefs
public import LibsignalBinary.Proofs.Cli.MainRunReloc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunEpilogue1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunInit3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunInit5 -- proof-setup: allow-public-import
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import LibsignalBinary.Specifications.LibsignalTripleRatchetRepr
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.StoresDropSpe
import LibsignalBinary.Proofs.Cli.StoresDrop
import LibsignalBinary.Proofs.Cli.MainRunReloc2
import LibsignalBinary.Proofs.Cli.MainRunBundleLeaves
import LibsignalBinary.Proofs.Cli.MainRunInit1
import LibsignalBinary.Proofs.Cli.MainRunInit2
import LibsignalBinary.Proofs.Cli.MainExecMain2a
import LibsignalBinary.Proofs.Cli.MainRunInit
import LibsignalBinary.Proofs.Cli.MainRun1a
import LibsignalBinary.Proofs.Cli.MainRun1b
import LibsignalBinary.Proofs.Cli.MainRunSend
import LibsignalBinary.Proofs.Cli.MainRunRecv1

/-!
# `libsignal_cli::run` Entry Sub-Atoms, Early-Error Cleanup, & `Call::Init` Arm (`Cli.MainRun1`)

Assembles `run_init_some_0654_at`, entry sub-atom windows (`+0x0000`, `+0x04b0`, `+0x064c`),
early-error cleanup (`+0x0104`), and `me = none` dispatch (`+0x01f8`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainRun1

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent CalleeSavedPreserved Dfrac Entails Reaches ReachesAt
  MachineRegs regsOwn StackBelow emp ptsTo ptsToU8 ptsToU64 ptsToU128 ptsToUninit
  ptsToUninit_add stackBelow_free_uninit fdCredit fsEntries emp_sepConj
  sepConj_mono sepConj_mono_left sepExists_intro pure_sepConj_intro_left
)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.RustStd (rustNoAllocShimSym rustAllocSym rustDeallocSym)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.LibsignalTripleRatchetRepr (pniPrefix pniPrefix_word tryParseHyphenated serviceIdParse uuidTryParse)
open LibsignalBinary.Proofs.Runtime.Defs (fromUtf8Sym openatCap)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord speTagBaseWord RustVecU8Own)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (
  cliDropGlueSpeAtom cliDropGlueStoresAtom freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_in_runtime_ctx reaches_bind_framed reaches_forget_ptsTo reaches_merge_uninit ofNat64_eq_zero_iff
)
open LibsignalBinary.Proofs.Cli.StoresDropSpe (dropGlueSpeAnySpec_frameX16 dropGlueSpeAnySpec_frameX30 cli_drop_glue_spe_any_atom_ok)
open LibsignalBinary.Proofs.Cli.StoresDrop (dropGlueStoresSpec_frameX16 dropGlueStoresSpec_frameX30 cli_drop_glue_stores_atom_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (checkSubCodeAtom shiftAtomPl shiftAtomPl_no_veneers)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  parseCliAddress CliAddressOwn DirEntrySliceOwn DirOwn StoresState StoresOwn CliCallVal CliCallOwn CliRunResultOwn CliHwStorageInv
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.HrmSpecs (HrmEval CliAllPlacement CliAllLoadedCtx cliAllLoadedCtx_to_storesDrop CliHrmModelOps CliHrmContracts cliRunAtom)
open LibsignalBinary.Proofs.Cli.MainRunDefs (
  resolveOwnAddress? readBundleData? cliRunDom cliRunEval cliRunPhys cliRunSlots
  cliAddressAllocLen CliMainRunLeafDeps VecU8Tail rustVecU8Own_open_slice rustVecU8Own_close_slice
)
open LibsignalBinary.Proofs.Cli.MainRunReloc (SpeDetached6 speAnyOwn_reattach6)
open LibsignalBinary.Proofs.Cli.MainRunReloc2 (reaches_open_cliAddr_raw)
open LibsignalBinary.Proofs.Cli.MainRunBundleLeaves (reaches_drop_ro readSlice_leBytes64_pair)
open LibsignalBinary.Proofs.Cli.MainRunEpilogue1 (
  RunSimdSaved runSimdSaved_step RunSavedRegs AbiRetPost RunSpecPost RunPassthroughFrame
  pack_runSpecPost_err reaches_pack_err_sret RawHeapBuf rawHeapBuf_zero reaches_raw_ne_zero
  reaches_vecTail_to_raw run_ret_2c84 run_tail_dealloc_0180
)
open LibsignalBinary.Proofs.Cli.MainRunInit1 (
  reaches_forget_u64 reaches_forget_u64_2 reaches_forget_u64_3
  liftRunSymOk liftRunAtomOk reaches_enter_cliRunSub run_init_none_0654_at
)
open LibsignalBinary.Proofs.Cli.MainRunInit2 (pack_overlap_spe6)
open LibsignalBinary.Proofs.Cli.MainRunInit3 (INIT_READ5_PHYS INIT_READ5_SLOTS)
open LibsignalBinary.Proofs.Cli.MainRunInit5 (INIT_TAIL_PHYS INIT_TAIL_SLOTS reaches_exit_cliRunSub_bv StageCPre)
open LibsignalBinary.Proofs.Cli.MainExecMain2a (msb_ofNat_false_of_lt)
open LibsignalBinary.Proofs.Cli.MainRunInit (run_init_to_2744_at)
open LibsignalBinary.Proofs.Cli.MainRun1a (run_init_2744_to_1b0_at)
open LibsignalBinary.Proofs.Cli.MainRun1b (run_init_1b0_to_2c84_at)
open LibsignalBinary.Proofs.Cli.MainRunSend (run_send_none_04b8_at)
open LibsignalBinary.Proofs.Cli.MainRunRecv1 (run_recv_none_07a4_at)
open LibsignalBinary.Generated.Cli (
  lanon_003f00a79e91920624d59726495b7b90_54Atom lanon_003f00a79e91920624d59726495b7b90_67Atom
  rNvCs1I412x8Eqqt_13libsignal_cli7addressAtom rNvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB4_3Dir3getAtom
)
attribute [local irreducible] CliHwStorageInv

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dropGlueSpeAnySpec_frameX16 dropGlueSpeAnySpec_frameX30
  dropGlueStoresSpec_frameX16 dropGlueStoresSpec_frameX30
  readSlice_leBytes64_pair

set_option maxHeartbeats 400000 in
/-- Live `me = some (lName, lDev)` `Call::Init` arm (`+0x0654..+0x2c84`, `0-sorry`). -/
theorem run_init_some_0654_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortEnv abortPre : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {F : ShaCompress} {K : MlKem} (ops : CliProtocolModelOps) (hops : CliHrmModelOps)
    (ext : CliExtProtocol onExit pl ctx m F K ops abortPre) (deps : CliMainRunLeafDeps onExit pl ctx m)
    (hrm : CliHrmContracts onExit pl ctx m hops abortEnv)
    (rb0 rb : MachineRegs) (spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr : BitVec 64)
    (lCap : Nat) (qTail : BitVec 128) (padMe7 : List (BitVec 8))
    (dqIn dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (rName bundleDir : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (st : StoresState) (input tape : List (BitVec 8))
    (paCur saCur physAvail slotsAvail remCap : Nat)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_nz : spF ≠ 0#64) (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64)
    (_hsret_nz : sretPtr ≠ 0#64) (_hsret_al : sretPtr.toNat % 8 = 0) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hstores_nz : storesPtr ≠ 0#64) (hstores_al : storesPtr.toNat % 8 = 0) (hstores : storesPtr.toNat + 320 ≤ 2 ^ 64)
    (hpadMe7 : padMe7.length = 7) (hl_le : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63)
    (hl_ne : lPtr ≠ 0#64) (hl_bnd : lPtr.toNat + lCap ≤ 2 ^ 64)
    (hqTail : leBytes128 qTail = leBytes64 (BitVec.ofNat 64 lName.length) ++ (lDev :: padMe7))
    (hstack : 8600 + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed + hops.hrmStack ≤ remCap)
    (hme : resolveOwnAddress? entries st.identityOwn = some (lName, lDev))
    (hdom : cliRunDom hops entries (.init rName rDev bundleDir) st input tape)
    (hpa_in : INIT_READ5_PHYS + INIT_TAIL_PHYS hops ≤ paCur)
    (hsa_in : INIT_READ5_SLOTS + INIT_TAIL_SLOTS hops ≤ saCur)
    (hpa_fl : physAvail - cliRunPhys ops hops input.length ≤ paCur - INIT_READ5_PHYS - INIT_TAIL_PHYS hops)
    (hsa_fl : slotsAvail - cliRunSlots ops hops input.length ≤ saCur - INIT_READ5_SLOTS - INIT_TAIL_SLOTS hops)
    (hsp : rb.sp = spF) (hx19 : rb.x19 = storesPtr) (hx20 : rb.x20 = sretPtr)
    (hx21 : rb.x21 = BitVec.ofNat 64 lCap) (hx25 : rb.x25 = callPtr) (hx28 : rb.x28 = lPtr)
    (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x0654#64) (pl.atomAddr cliRunAtom.id + 0x2c84#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToUninit spF 0x1d0 ∗ ptsToU128 (spF + 0x1d0#64) .full qTail ∗
        ptsToUninit (spF + 0x1e0#64) (10736 - 0x1e0) ∗
        ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
        ptsToUninit sretPtr 344 ∗ CliCallOwn m.Block callPtr .full (.init rName rDev bundleDir) ∗
        StoresOwn pl m.Block storesPtr .full st ∗ ptsTo inputPtr dqIn input ∗
        CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ openatCap ∗
        fsEntries dqFs entries ∗ m.Heap paCur saCur ∗
        (if (cliRunEval hops entries (.init rName rDev bundleDir) st input tape).isPanic then abortEnv else emp))
      (∃ₛ rb1 : MachineRegs, ⌜rb1.sp = spF ∧ RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗ ptsToUninit spF 10736 ∗
        RunSpecPost m sretPtr callPtr storesPtr inputPtr dqIn dqFs dqTape entries input
          (physAvail - cliRunPhys ops hops input.length)
          (slotsAvail - cliRunSlots ops hops input.length)
          (cliRunEval hops entries (.init rName rDev bundleDir) st input tape)) := by
  rcases hdom with ⟨_, hdom_init⟩; simp only [hme] at hdom_init; rcases hdom_init with ⟨hbv, hidom_all⟩
  unfold INIT_TAIL_PHYS at hpa_in hpa_fl; unfold INIT_TAIL_SLOTS at hsa_in hsa_fl
  cases hb_opt : readBundleData? entries bundleDir rDev with
  | none =>
    have hev0 : cliRunEval hops entries (.init rName rDev bundleDir) st input tape = .err := by
      simp [cliRunEval, hme, hb_opt]
    rw [hev0, show (HrmEval.err (α := StoresState × List (BitVec 8))).isPanic = false from rfl]
    refine run_init_to_2744_at (abortEnv := abortEnv) m F K ops ext deps false rb0 rb
      spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr lCap qTail dqIn dqFs dqTape
      entries rName bundleDir lName input tape rDev st paCur saCur
      (physAvail - cliRunPhys ops hops input.length) (slotsAvail - cliRunSlots ops hops input.length) remCap
      hpl hctx hrt hm hsp_nz hsp_al hsp_bnd hsret hl_le hl63 hl_ne hl_bnd
      (by omega) hbv (fun _ => rfl) (by omega) (by omega) (by omega) (by omega)
      hsp hx19 hx20 hx21 hx25 hx28 hsimd (fun _ => Entails.rfl) ?_
    intro _ _ _ _ _ _ _ _ _ _ _ b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb_eq
    rw [hb_opt] at hb_eq; cases hb_eq
  | some _ =>
    let pan := (cliRunEval hops entries (.init rName rDev bundleDir) st input tape).isPanic
    refine run_init_to_2744_at (abortEnv := if pan then abortEnv else emp) m F K ops ext deps true rb0 rb
      spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr lCap qTail dqIn dqFs dqTape
      entries rName bundleDir lName input tape rDev st paCur saCur
      (physAvail - cliRunPhys ops hops input.length) (slotsAvail - cliRunSlots ops hops input.length) remCap
      hpl hctx hrt hm hsp_nz hsp_al hsp_bnd hsret hl_le hl63 hl_ne hl_bnd
      (by omega) hbv (fun hnone => by rw [hb_opt] at hnone; cases hnone)
      (by omega) (by omega) (by omega) (by omega)
      hsp hx19 hx20 hx21 hx25 hx28 hsimd (fun htf => by cases htf) ?_
    intro bCap rCap sCap kCap bPtr rPtr sPtr kPtr spkSigPtr kpkSigPtr kpkBoxPtr
      b kpkKeyRaw opkIdWord e0 e4 pw9 ph13 pq15 pq23
      pb0 pb1 pb2 pb3 pb4 pb5 pb6 pb7 pb8 pb31 pa7 sa7 rb7
      hb_eq hdev_eq hspk64 hkpk64 hkraw hb63 hr63 hs_pos hs63 hk_pos hk63
      hspk_ne hspk_bnd hkpk_ne hkpk_bnd hkbox_ne hkbox_bnd
      he0 he4 hid_eq hpk_eq hpa7 hsa7
      hsp7 hx19_7 hx20_7 hx21_7 hx22_7 hx23_7 hx24_7 hx25_7 hx26_7 hx27_7 hx28_7 hsimd7
    have hpan_eq : pan = (hops.initEval entries rName rDev lName lDev st.identityOwn st.identityPeers st.sessions b tape).isPanic := by
      dsimp only [pan, cliRunEval]; simp only [hme, hb_eq]
      rcases hops.initEval entries rName rDev lName lDev st.identityOwn st.identityPeers st.sessions b tape with _ | _ | ⟨_, _, _⟩ <;> rfl
    change Reaches onExit _
      (StageCPre ctx abortEnv m pan rb7 spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr bPtr rPtr sPtr kPtr spkSigPtr kpkSigPtr kpkBoxPtr lCap bCap rCap sCap kCap qTail dqIn dqFs dqTape entries rName lName b.signedPreKeySig kpkKeyRaw b.kyberPreKeySig b.kyberPreKeyPublicRaw input tape rDev b.identityKey b.signedPreKeyPublic b.registrationId b.signedPreKeyId opkIdWord e0 e4 pw9 ph13 pq15 pq23 pb0 pb1 pb2 pb3 pb4 pb5 pb6 pb31 st pa7 sa7 remCap) _
    rw [hpan_eq]
    refine run_init_2744_to_1b0_at m _ rb0 rb7
      spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr bPtr rPtr sPtr kPtr spkSigPtr kpkSigPtr kpkBoxPtr
      lCap bCap rCap sCap kCap qTail padMe7 dqIn dqFs dqTape entries rName lName kpkKeyRaw input tape rDev lDev
      b opkIdWord e0 e4 pw9 ph13 pq15 pq23 pb0 pb1 pb2 pb3 pb4 pb5 pb6 pb7 pb8 pb31 st pa7 sa7 remCap
      hpl hrt hm hsp_nz hsp_al hsp_bnd hpadMe7 hl_le hl63 hl_ne hl_bnd hqTail
      hr63 hs_pos hs63 hk_pos hk63 hdev_eq hspk64 hkpk64 hkraw
      hspk_ne hspk_bnd hkpk_ne hkpk_bnd hkbox_ne hkbox_bnd he0 he4 hid_eq hpk_eq
      (by omega) hsp7 hx19_7 hx20_7 hx21_7 hx22_7 hx23_7 hx24_7 hx25_7 hx26_7 hx27_7 hx28_7 hsimd7 ?_
    intro opkPkBytes padSpk4 padKpk4 padEnd2 rbI
      hspI hx8I hx0I hx1I hx2I hx3I hx4I hx5I hx6I hx7I hx19I hx20I hx21I hsimdI
    exact run_init_1b0_to_2c84_at m ops hops hrm rb0 rbI
      spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr bPtr spkSigPtr kpkSigPtr kpkBoxPtr
      lCap bCap qTail padMe7 opkPkBytes padSpk4 padKpk4 padEnd2 opkIdWord
      dqIn dqFs dqTape entries rName bundleDir lName input tape rDev lDev b st
      pa7 sa7 physAvail slotsAvail remCap
      hpl hctx hrt hm hsp_nz hsp_al hsp_bnd hsret hstores_nz hstores_al hstores
      hl63 hb63 hkraw (by omega) hme hb_eq (hidom_all b hb_eq)
      (by omega) (by omega) (by omega) (by omega)
      hspI hx8I hx0I hx1I hx2I hx3I hx4I hx5I hx6I hx7I hx19I hx20I hx21I hsimdI


/-! ## 1. Entry & Dispatch Sub-Atom Windows (`+0x0000`, `+0x04b0`, `+0x064c`) & Pure Bounds -/

@[expose] def cliRunSub0000Atom : CodeAtom := {
  id := { unit := "__cli_run_sub", idx := 0x0000 }, align := 4, bytes := [
    0xfd#8, 0x7b#8, 0xba#8, 0xa9#8, 0xfc#8, 0x6f#8, 0x01#8, 0xa9#8, 0xfa#8, 0x67#8, 0x02#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x03#8, 0xa9#8, 0xf6#8, 0x57#8, 0x04#8, 0xa9#8, 0xf4#8, 0x4f#8, 0x05#8, 0xa9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0xff#8, 0x07#8, 0x40#8, 0xd1#8, 0xff#8, 0x03#8, 0x00#8, 0xf9#8, 0xff#8, 0x07#8, 0x40#8, 0xd1#8, 0xff#8, 0x03#8, 0x00#8, 0xf9#8,
    0xff#8, 0xc3#8, 0x27#8, 0xd1#8, 0xf3#8, 0x03#8, 0x02#8, 0xaa#8, 0xf7#8, 0x03#8, 0x03#8, 0xaa#8, 0xf9#8, 0x03#8, 0x01#8, 0xaa#8, 0xf4#8, 0x03#8, 0x00#8, 0xaa#8, 0x02#8, 0x00#8, 0x00#8, 0x90#8, 0x42#8, 0x00#8, 0x00#8, 0x91#8, 0xe0#8, 0x43#8, 0x13#8, 0x91#8, 0xe1#8, 0x03#8, 0x13#8, 0xaa#8, 0xe3#8, 0x00#8, 0x80#8, 0x52#8, 0xff#8, 0x03#8, 0x00#8, 0xf9#8,
    0xf8#8, 0x03#8, 0x04#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0x6b#8, 0x42#8, 0xf9#8, 0xfb#8, 0x6f#8, 0x42#8, 0xf9#8, 0xfa#8, 0x73#8, 0x42#8, 0xf9#8, 0xf5#8, 0x77#8, 0x42#8, 0xf9#8, 0x1f#8, 0x09#8, 0x00#8, 0xb1#8, 0x41#8, 0x04#8, 0x00#8, 0x54#8, 0xe8#8, 0x43#8, 0x13#8, 0x91#8, 0xe0#8, 0x03#8, 0x1a#8, 0xaa#8, 0xe1#8, 0x03#8, 0x15#8, 0xaa#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0xd3#8, 0x44#8, 0xb9#8, 0x68#8, 0x09#8, 0x00#8, 0x36#8, 0x7f#8, 0x07#8, 0x00#8, 0xb1#8, 0xa0#8, 0x08#8, 0x00#8, 0x54#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xc0#8, 0x01#8, 0x80#8, 0x52#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x64#8, 0x01#8, 0xb4#8, 0x08#8, 0x00#8, 0x00#8, 0x90#8,
    0x08#8, 0x01#8, 0x00#8, 0x91#8, 0xf6#8, 0x03#8, 0x00#8, 0xaa#8, 0x09#8, 0x01#8, 0x40#8, 0xf9#8, 0x08#8, 0x61#8, 0x40#8, 0xf8#8, 0x09#8, 0x00#8, 0x00#8, 0xf9#8, 0x08#8, 0x60#8, 0x00#8, 0xf8#8, 0xbb#8, 0x00#8, 0x00#8, 0xb4#8, 0xe0#8, 0x03#8, 0x1a#8, 0xaa#8, 0xe1#8, 0x03#8, 0x1b#8, 0xaa#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe8#8, 0x07#8, 0x41#8, 0xb2#8, 0x09#8, 0x00#8, 0x00#8, 0x90#8, 0x29#8, 0x01#8, 0x00#8, 0x91#8, 0xd5#8, 0x01#8, 0x80#8, 0x52#8, 0xea#8, 0x00#8, 0x80#8, 0x52#8, 0xfa#8, 0x03#8, 0x16#8, 0xaa#8, 0xdb#8, 0x01#8, 0x80#8, 0x52#8, 0x03#8, 0x00#8, 0x00#8, 0x14#8, 0xe9#8, 0x7b#8, 0x42#8, 0xf9#8, 0xea#8, 0x7f#8, 0x42#8, 0xf9#8, 0xe0#8, 0x43#8, 0x13#8, 0x91#8,
    0xe8#8, 0x6b#8, 0x02#8, 0xf9#8, 0xfb#8, 0x6f#8, 0x02#8, 0xf9#8, 0xfa#8, 0x73#8, 0x02#8, 0xf9#8, 0xf5#8, 0x77#8, 0x02#8, 0xf9#8, 0xe9#8, 0x7b#8, 0x02#8, 0xf9#8, 0xea#8, 0x7f#8, 0x02#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x08#8, 0x00#8, 0x80#8, 0x92#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x88#8, 0x02#8, 0x00#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0x21#8, 0x03#8, 0x40#8, 0xf9#8, 0x28#8, 0x00#8, 0x41#8, 0xd2#8, 0x3f#8, 0x00#8, 0x00#8, 0xf1#8, 0x08#8, 0x45#8, 0x9f#8, 0x9a#8, 0x1f#8, 0x05#8, 0x00#8, 0xf1#8, 0x4c#8, 0x01#8, 0x00#8, 0x54#8, 0x48#8, 0x01#8, 0x00#8, 0xb4#8, 0x81#8, 0x00#8, 0x00#8, 0xb4#8, 0x20#8, 0x07#8, 0x40#8, 0xf9#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0x21#8, 0x13#8, 0x40#8, 0xf9#8, 0x01#8, 0x59#8, 0x01#8, 0xb4#8, 0x20#8, 0x17#8, 0x40#8, 0xf9#8, 0x05#8, 0x00#8, 0x00#8, 0x14#8, 0x1f#8, 0x09#8, 0x00#8, 0xf1#8, 0x21#8, 0x07#8, 0x40#8, 0xf9#8, 0x61#8, 0x58#8, 0x01#8, 0xb4#8, 0x20#8, 0x0b#8, 0x40#8, 0xf9#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0xff#8, 0x0b#8, 0x40#8, 0x91#8, 0xff#8, 0xc3#8, 0x27#8, 0x91#8,
    0xf4#8, 0x4f#8, 0x45#8, 0xa9#8, 0xf6#8, 0x57#8, 0x44#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x43#8, 0xa9#8, 0xfa#8, 0x67#8, 0x42#8, 0xa9#8, 0xfc#8, 0x6f#8, 0x41#8, 0xa9#8, 0xfd#8, 0x7b#8, 0xc6#8, 0xa8#8, 0x00#8, 0x00#8, 0x00#8, 0x14#8, 0xe8#8, 0x6f#8, 0x42#8, 0xf9#8, 0xfb#8, 0x03#8, 0x1a#8, 0xaa#8, 0xfa#8, 0x03#8, 0x15#8, 0xaa#8, 0xf5#8, 0x03#8, 0x08#8, 0xaa#8,
    0xe0#8, 0x07#8, 0x40#8, 0x91#8, 0xe1#8, 0x03#8, 0x1a#8, 0xaa#8, 0xe2#8, 0x03#8, 0x15#8, 0xaa#8, 0x00#8, 0x40#8, 0x1d#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xf5#8, 0xab#8, 0x4b#8, 0xf9#8, 0xbf#8, 0x06#8, 0x00#8, 0xb1#8, 0xc0#8, 0x23#8, 0x00#8, 0x54#8, 0xe0#8, 0xdb#8, 0xc5#8, 0x3d#8, 0xfc#8, 0xaf#8, 0x4b#8, 0xf9#8, 0xe0#8, 0x77#8, 0x80#8, 0x3d#8,
    0xbb#8, 0x00#8, 0x00#8, 0xb4#8, 0xe0#8, 0x03#8, 0x1a#8, 0xaa#8, 0xe1#8, 0x03#8, 0x1b#8, 0xaa#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x28#8, 0x03#8, 0x40#8, 0xf9#8, 0xfb#8, 0x07#8, 0x40#8, 0x91#8, 0xfa#8, 0x43#8, 0x13#8, 0x91#8, 0x7b#8, 0x43#8, 0x1d#8, 0x91#8, 0x09#8, 0x01#8, 0x41#8, 0xd2#8, 0x1f#8, 0x01#8, 0x00#8, 0xf1#8,
    0x28#8, 0x45#8, 0x9f#8, 0x9a#8, 0x1f#8, 0x05#8, 0x00#8, 0xf1#8, 0xcc#8, 0x14#8, 0x00#8, 0x54#8, 0xc8#8, 0x21#8, 0x00#8, 0xb5#8],
  relocs := [
    { offset := 0x040, kind := .adrpHi21, target := .atom lanon_003f00a79e91920624d59726495b7b90_54Atom.id 0, addend := 0 },
    { offset := 0x044, kind := .addLo12, target := .atom lanon_003f00a79e91920624d59726495b7b90_54Atom.id 0, addend := 0 },
    { offset := 0x05c, kind := .call26, target := .atom rNvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB4_3Dir3getAtom.id 0, addend := 0 },
    { offset := 0x084, kind := .call26, target := .sym fromUtf8Sym false, addend := 0 },
    { offset := 0x098, kind := .call26, target := .sym rustNoAllocShimSym false, addend := 0 },
    { offset := 0x0a4, kind := .call26, target := .sym rustAllocSym false, addend := 0 },
    { offset := 0x0ac, kind := .adrpHi21, target := .atom lanon_003f00a79e91920624d59726495b7b90_67Atom.id 0, addend := 0 },
    { offset := 0x0b0, kind := .addLo12, target := .atom lanon_003f00a79e91920624d59726495b7b90_67Atom.id 0, addend := 0 },
    { offset := 0x0d8, kind := .call26, target := .sym rustDeallocSym false, addend := 0 },
    { offset := 0x0e0, kind := .adrpHi21, target := .atom lanon_003f00a79e91920624d59726495b7b90_54Atom.id 0, addend := 0 },
    { offset := 0x0e4, kind := .addLo12, target := .atom lanon_003f00a79e91920624d59726495b7b90_54Atom.id 0, addend := 0 },
    { offset := 0x120, kind := .call26, target := .atom cliDropGlueSpeAtom.id 0, addend := 0 },
    { offset := 0x130, kind := .call26, target := .atom cliDropGlueStoresAtom.id 0, addend := 0 },
    { offset := 0x15c, kind := .call26, target := .sym rustDeallocSym false, addend := 0 },
    { offset := 0x1a4, kind := .jump26, target := .sym rustDeallocSym false, addend := 0 },
    { offset := 0x1c8, kind := .call26, target := .atom rNvCs1I412x8Eqqt_13libsignal_cli7addressAtom.id 0, addend := 0 },
    { offset := 0x1f4, kind := .call26, target := .sym rustDeallocSym false, addend := 0 }] }
#derive_code_word_tree cliRunSub0000Atom

set_option maxRecDepth 100000 in
theorem cliRunSub0000Atom_ok : checkSubCodeAtom cliRunAtom cliRunSub0000Atom 0x0000 = true := by decide

@[expose] def cliRunSub04b0Atom : CodeAtom := {
  id := { unit := "__cli_run_sub", idx := 0x04b0 }, align := 4, relocs := [],
  bytes := [0x1f#8, 0x09#8, 0x00#8, 0xf1#8, 0x81#8, 0x17#8, 0x00#8, 0x54#8] }

set_option maxRecDepth 100000 in
theorem cliRunSub04b0Atom_ok : checkSubCodeAtom cliRunAtom cliRunSub04b0Atom 0x04b0 = true := by decide

@[expose] def cliRunSub064cAtom : CodeAtom := {
  id := { unit := "__cli_run_sub", idx := 0x064c }, align := 4, relocs := [],
  bytes := [0xfb#8, 0xdc#8, 0xff#8, 0xb5#8, 0xea#8, 0xfe#8, 0xff#8, 0x17#8] }

set_option maxRecDepth 100000 in
theorem cliRunSub064cAtom_ok : checkSubCodeAtom cliRunAtom cliRunSub064cAtom 0x064c = true := by decide

private theorem serviceIdParse_len_le_40 {s : List (BitVec 8)} {sid : Bool × List.Vector (BitVec 8) 16}
    (h : serviceIdParse uuidTryParse s = some sid) : s.length ≤ 40 := by
  unfold serviceIdParse tryParseHyphenated at h
  have hpni : pniPrefix.length = 4 := by rw [pniPrefix_word]; rfl
  by_cases hp : pniPrefix.isPrefixOf s = true
  · simp only [hp, ↓reduceIte, Option.map_eq_some_iff] at h
    rcases h with ⟨_, htry, _⟩; split at htry <;> try cases htry
    have hpre : 4 ≤ s.length := hpni ▸ List.IsPrefix.length_le (List.isPrefixOf_iff_prefix.mp hp)
    dsimp only [CryptoVerification.LibsignalTripleRatchetRepr.hyphenatedLength] at *
    simp only [List.length_drop, hpni] at *; omega
  · simp only [hp, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
    rcases h with ⟨_, htry, _⟩; split at htry <;> try cases htry
    dsimp only [CryptoVerification.LibsignalTripleRatchetRepr.hyphenatedLength] at *; omega

theorem cliAddressAllocLen_le_40 (bs : List (BitVec 8)) : cliAddressAllocLen bs ≤ 40 := by
  unfold cliAddressAllocLen
  cases h : parseCliAddress uuidTryParse bs with
  | none => dsimp only; omega
  | some p =>
    rcases p with ⟨nameBs, devId⟩; dsimp only
    unfold parseCliAddress at h
    split at h <;> try cases h
    rename_i idx _
    cases hsid : serviceIdParse uuidTryParse (bs.take idx) with
    | none => simp [hsid] at h
    | some sid =>
      rw [hsid] at h; dsimp only at h
      split at h
      · cases h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, _⟩
        exact serviceIdParse_len_le_40 hsid

theorem cap_msb_false {cap : Nat} (h63 : cap < 2 ^ 63) :
    (BitVec.ofNat 64 cap).msb = false := by
  have h := msb_ofNat_false_of_lt h63; rwa [BitVec.sub_zero] at h

theorem cliRunEval_of_me_none (hops : CliHrmModelOps)
    (entries : FsPath → Option FsEntry) (call : CliCallVal) (st : StoresState)
    (input tape : List (BitVec 8)) (hme : resolveOwnAddress? entries st.identityOwn = none) :
    cliRunEval hops entries call st input tape = .err := by
  cases call <;> simp [cliRunEval, hme]

theorem reaches_pack_spe14 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) (bufPtr w4 w5 : BitVec 64) {a b : List (BitVec 8)}
    (hne : bufPtr ≠ 0#64) (hbnd : bufPtr.toNat + 14 ≤ 2 ^ 64)
    (hperm : P ⊢ (ptsTo bufPtr .full a ∗ ptsTo (bufPtr + 6#64) .full b ∗ block bufPtr 14) ∗ R)
    (ha : a.length = 6) (hb : b.length = 8)
    (hk : Reaches onExit pc (SpeDetached6 block (speTagBaseWord + 1#64) 14#64 bufPtr 14#64 w4 w5 ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre (Entails.trans hperm
    (sepConj_mono_left R (pack_overlap_spe6 (n := 14) ha hb (by decide) (by decide) hne hbnd))) hk

theorem run_finish_2c84 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {startPc : BitVec 64} {P Q : SepProp}
    (rb0 : MachineRegs) (remCap : Nat)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp96 : 96 ≤ rb0.sp.toNat)
    (hsp10736 : 10736 ≤ (rb0.sp - 96#64).toNat)
    (hr : ReachesAt onExit startPc (pl.atomAddr cliRunAtom.id + 0x2c84#64) P
      (∃ₛ rb1 : MachineRegs, ⌜rb1.sp = (rb0.sp - 96#64) - 10736#64 ∧ RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗
        StackBelow ((rb0.sp - 96#64) - 10736#64) remCap ∗
        ptsToUninit ((rb0.sp - 96#64) - 10736#64) 10736 ∗ Q)) :
    Reaches onExit startPc (P ∗ RunSavedRegs (rb0.sp - 96#64) rb0)
      (AbiRetPost rb0 ((remCap + 10736) + 96) Q) := by
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hr ?_
  sym_open_inv as ⟨rb1, hsp1, hsimd1⟩
  have hfree := stackBelow_free_uninit (sp := rb0.sp - 96#64) (rem := remCap) (frame := 10736) hsp10736
  refine Reaches.mono_pre ?_ (run_ret_2c84 rb0 rb1 remCap Q hsp0 hsp96 hsp1 hsimd1)
  refine Entails.trans (by sep_perm : _ ⊢
    (StackBelow ((rb0.sp - 96#64) - 10736#64) remCap ∗
      ptsToUninit ((rb0.sp - 96#64) - 10736#64) 10736) ∗
    (CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ RunSavedRegs (rb0.sp - 96#64) rb0 ∗ Q)) ?_
  rw [hfree]; sep_perm

private theorem abiRetPost_mono {rb0 : MachineRegs} {stk : Nat} {Q1 Q2 : SepProp}
    (h : Q1 ⊢ Q2) (pc' : BitVec 64) :
    AbiRetPost rb0 stk Q1 pc' ⊢ AbiRetPost rb0 stk Q2 pc' := by
  dsimp only [AbiRetPost]; sep_cancel
  apply AtomSep.sepExists_elim; intro rb'
  refine Entails.trans ?_ (sepExists_intro _ rb')
  sep_cancel; exact h

theorem repack_call_init (block : BitVec 64 → Nat → SepProp)
    {callPtr rPtr : BitVec 64} {rCap : Nat} {rName bundleDir pad7 : List (BitVec 8)} {rDev : BitVec 8}
    (hbnd56 : callPtr.toNat + 56 ≤ 2 ^ 64) (hpad7 : pad7.length = 7)
    (hr_le : rName.length ≤ rCap) (hr63 : rCap < 2 ^ 63) (hr_ne : rPtr ≠ 0#64)
    (hr_bnd : rPtr.toNat + rCap ≤ 2 ^ 64) :
    (ptsToU64 callPtr .full (BitVec.ofNat 64 rCap) ∗
      ptsToU64 (callPtr + 8#64) .full rPtr ∗
      ptsToU64 (callPtr + 16#64) .full (BitVec.ofNat 64 rName.length) ∗
      ptsTo rPtr .full rName ∗ VecU8Tail block rCap rPtr .full rName ∗
      ptsToU8 (callPtr + 24#64) .full rDev ∗ ptsTo (callPtr + 25#64) .full pad7 ∗
      RustVecU8Own block (callPtr + 32#64) .full bundleDir) ⊢
      CliCallOwn block callPtr .full (.init rName rDev bundleDir) := by
  have hvec := rustVecU8Own_close_slice block (hdrPtr := callPtr) (bufPtr := rPtr)
    (cap := rCap) (dq := .full) (bs := rName) (by omega) hr_le hr63 hr_ne hr_bnd
  sep_rw [hvec]; dsimp only [CliCallOwn]
  refine pure_sepConj_intro_left hbnd56 ?_; sep_cancel
  dsimp only [CliAddressOwn]
  refine Entails.trans ?_ (sepExists_intro _ pad7)
  exact pure_sepConj_intro_left ⟨by omega, hpad7⟩ (by sep_cancel)

theorem repack_call_send (block : BitVec 64 → Nat → SepProp)
    {callPtr : BitVec 64} {rName tail16 : List (BitVec 8)} {rDev : BitVec 8}
    (hbnd : callPtr.toNat + 56 ≤ 2 ^ 64) (htail : tail16.length = 16) :
    (ptsToU64 callPtr .full (speTagBaseWord + 2#64) ∗
      CliAddressOwn block (callPtr + 8#64) .full rName rDev ∗
      ptsTo (callPtr + 40#64) .full tail16) ⊢
      CliCallOwn block callPtr .full (.send rName rDev) := by
  dsimp only [CliCallOwn]
  refine Entails.trans ?_ (sepExists_intro _ tail16)
  exact pure_sepConj_intro_left ⟨hbnd, htail⟩ (by sep_cancel)

theorem repack_call_recv (block : BitVec 64 → Nat → SepProp)
    {callPtr : BitVec 64} {rName tail16 : List (BitVec 8)} {rDev : BitVec 8}
    (hbnd : callPtr.toNat + 56 ≤ 2 ^ 64) (htail : tail16.length = 16) :
    (ptsToU64 callPtr .full (speTagBaseWord + 3#64) ∗
      CliAddressOwn block (callPtr + 8#64) .full rName rDev ∗
      ptsTo (callPtr + 40#64) .full tail16) ⊢
      CliCallOwn block callPtr .full (.recv rName rDev) := by
  dsimp only [CliCallOwn]
  refine Entails.trans ?_ (sepExists_intro _ tail16)
  exact pure_sepConj_intro_left ⟨hbnd, htail⟩ (by sep_cancel)

/-! ## 2. Shared Early-Error Cleanup (`+0x0104..+0x01a4` / `+0x2c84`) -/

private theorem dirEntrySliceOwn_to_drop (block : BitVec 64 → Nat → SepProp)
    (basePtr : BitVec 64) (dq : Dfrac) :
    ∀ entries, DirEntrySliceOwn block basePtr dq entries =
      LibsignalBinary.Proofs.Cli.StoresDrop1.DirEntrySliceOwn block basePtr dq entries
  | [] => rfl
  | (_, _) :: rest => by
    dsimp only [DirEntrySliceOwn, LibsignalBinary.Proofs.Cli.StoresDrop1.DirEntrySliceOwn]
    rw [dirEntrySliceOwn_to_drop block (basePtr + 48#64) dq rest]

private theorem dirOwn_to_drop (block : BitVec 64 → Nat → SepProp)
    (ptr pathPtr : BitVec 64) (pathLen : Nat) (dq : Dfrac)
    (changed : List (List (BitVec 8) × List (BitVec 8))) :
    DirOwn block ptr pathPtr pathLen dq changed =
      LibsignalBinary.Proofs.Cli.StoresDrop1.DirOwn block ptr pathPtr pathLen dq changed := by
  unfold DirOwn LibsignalBinary.Proofs.Cli.StoresDrop1.DirOwn
  congr 1; ext cap; congr 1; ext bufPtr
  by_cases hc : cap = 0
  · simp [hc]
  · simp [hc, dirEntrySliceOwn_to_drop]

private def toDropStoresState (st : StoresState) :
    LibsignalBinary.Proofs.Cli.StoresDrop1.StoresState :=
  { identityOwn := st.identityOwn, identityPeers := st.identityPeers, signed := st.signed,
    kyberOneTime := st.kyberOneTime, kyberLastResort := st.kyberLastResort,
    oneTime := st.oneTime, sessions := st.sessions, pubDir := st.pubDir }

private theorem storesOwn_to_drop (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (st : StoresState) :
    StoresOwn pl block ptr dq st =
      LibsignalBinary.Proofs.Cli.StoresDrop1.StoresOwn pl block ptr dq (toDropStoresState st) := by
  unfold StoresOwn LibsignalBinary.Proofs.Cli.StoresDrop1.StoresOwn toDropStoresState
  simp only [dirOwn_to_drop]

set_option maxHeartbeats 400000 in
theorem run_early_err_0104 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (ops : CliProtocolModelOps) (hops : CliHrmModelOps) (rb0 rb : MachineRegs)
    (sretPtr callPtr storesPtr inputPtr nextPtr w0 w1 w2 w3 w4 w5 : BitVec 64)
    (dqIn dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (call : CliCallVal) (st : StoresState) (input tape : List (BitVec 8))
    (paCur saCur physAvail slotsAvail remCap : Nat)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp96 : 96 ≤ rb0.sp.toNat)
    (hsp10736 : 10736 ≤ (rb0.sp - 96#64).toNat)
    (hspF_al : ((rb0.sp - 96#64) - 10736#64).toNat % 16 = 0)
    (hspF_bnd : ((rb0.sp - 96#64) - 10736#64).toNat + 10736 ≤ 2 ^ 64)
    (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hstack : 96 + m.freeStackNeed ≤ remCap)
    (hnot_kg : ∀ a b c, call ≠ .keygen a b c)
    (hme : resolveOwnAddress? entries st.identityOwn = none)
    (hpa : physAvail - cliRunPhys ops hops input.length ≤ paCur)
    (hsa : slotsAvail - cliRunSlots ops hops input.length ≤ saCur)
    (hsp : rb.sp = (rb0.sp - 96#64) - 10736#64)
    (hx19 : rb.x19 = storesPtr) (hx20 : rb.x20 = sretPtr) (hx25 : rb.x25 = callPtr)
    (hx8 : rb.x8 = w0) (hx27 : rb.x27 = w1) (hx26 : rb.x26 = w2)
    (hx21 : rb.x21 = w3) (hx9 : rb.x9 = w4) (hx10 : rb.x10 = w5)
    (hsimd : RunSimdSaved rb0 rb) :
    let spF := (rb0.sp - 96#64) - 10736#64
    Reaches onExit ((shiftAtomPl pl cliRunAtom.id cliRunSub0000Atom.id 0x0000).atomAddr cliRunSub0000Atom.id + 0x0104#64)
      (ctx ∗ CodeAtomLoaded cliRunSub0000Atom (shiftAtomPl pl cliRunAtom.id cliRunSub0000Atom.id 0x0000) ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        RunSavedRegs (rb0.sp - 96#64) rb0 ∗
        ptsToUninit spF 0x4d0 ∗ ptsToUninit (spF + 0x4d0#64) 48 ∗ ptsToUninit (spF + 0x500#64) (10736 - 0x500) ∗
        SpeDetached6 m.Block w0 w1 w2 w3 w4 w5 ∗
        ptsToUninit sretPtr 344 ∗ CliCallOwn m.Block callPtr .full call ∗
        StoresOwn pl m.Block storesPtr .full st ∗ ptsTo inputPtr dqIn input ∗
        CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap paCur saCur)
      (AbiRetPost rb0 ((remCap + 10736) + 96)
        (RunSpecPost m sretPtr callPtr storesPtr inputPtr dqIn dqFs dqTape entries input
          (physAvail - cliRunPhys ops hops input.length)
          (slotsAvail - cliRunSlots ops hops input.length)
          (cliRunEval hops entries call st input tape))) := by
  intro spF
  have _ := hspF_al
  have h4d0_bnd : (spF + 0x4d0#64).toNat + 48 ≤ 2 ^ 64 := by
    dsimp only [spF]; rw [BitVec.toNat_add, show (0x4d0#64 : BitVec 64).toNat = 0x4d0 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have vSub := shiftAtomPl_no_veneers (parentId := cliRunAtom.id) (subId := cliRunSub0000Atom.id) (startOff := 0x0000) hpl.hrm.no_veneers
  have v120 := vSub cliRunSub0000Atom.id 0x0120
  have v130 := vSub cliRunSub0000Atom.id 0x0130
  have v15c := vSub cliRunSub0000Atom.id 0x015c
  have hpl_d := hpl.storesDrop
  have hctx_d := cliAllLoadedCtx_to_storesDrop hctx
  rw [cliRunEval_of_me_none hops entries call st input tape hme]
  have hrb : rb = { rb with sp := spF, x19 := storesPtr, x20 := sretPtr, x25 := callPtr,
                            x8 := w0, x27 := w1, x26 := w2, x21 := w3, x9 := w4, x10 := w5 } := by
    cases rb; dsimp only at *; rw [hsp, hx19, hx20, hx25, hx8, hx27, hx26, hx21, hx9, hx10]
  rw [hrb]
  rw [ptsToUninit_add (addr := spF + 0x4d0#64) (m := 24) (n := 24) (by decide),
      ptsToUninit_add (addr := spF + 0x4d0#64) (m := 8) (n := 16) (by decide),
      ptsToUninit_add (addr := (spF + 0x4d0#64) + 8#64) (m := 8) (n := 8) (by decide),
      ptsToUninit_add (addr := (spF + 0x4d0#64) + 24#64) (m := 8) (n := 16) (by decide),
      ptsToUninit_add (addr := ((spF + 0x4d0#64) + 24#64) + 8#64) (m := 8) (n := 8) (by decide),
      ptsToUninit_add (addr := sretPtr) (m := 8) (n := 336) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps to 0x0120
  have hreatt := speAnyOwn_reattach6 m.Block (dst := spF + 0x4d0#64)
    (w0 := w0) (w1 := w1) (w2 := w2) (w3 := w3) (w4 := w4) (w5 := w5) h4d0_bnd
  dsimp only [ptsToU64] at hreatt; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hreatt
  sep_rw [hreatt]
  sym_call (liftRunAtomOk cliRunSub0000Atom 0x0000
    (cli_drop_glue_spe_any_atom_ok m (spF + 0x4d0#64) paCur saCur hpl_d hctx_d hrt hm))
  have hcs1 := ‹CalleeSavedPreserved _ _›; have hsimd1 := runSimdSaved_step hcs1 hsimd
  refine reaches_merge_uninit (spF + 0x4d0#64) 48 (10736 - 0x500) (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x4d0 (10736 - 0x4d0) (by decide) (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x0130
  refine reaches_pack_err_sret pl m.Block sretPtr hsret (by sep_frame; exact Entails.rfl) ?_
  rw [storesOwn_to_drop]
  sym_call (liftRunAtomOk cliRunSub0000Atom 0x0000
    (cli_drop_glue_stores_atom_ok m storesPtr (toDropStoresState st) paCur saCur hpl_d hctx_d hrt hm))
  have hcs2 := ‹CalleeSavedPreserved _ _›; have hsimd2 := runSimdSaved_step hcs2 hsimd1
  have hfree_stk := stackBelow_free_uninit (sp := rb0.sp - 96#64) (rem := remCap) (frame := 10736) hsp10736
  have hpackRaw := pack_runSpecPost_err m (sretPtr := sretPtr) (callPtr := callPtr)
    (storesPtr := storesPtr) (inputPtr := inputPtr) (np' := nextPtr)
    (dqIn := dqIn) (dqFs := dqFs) (dqTape := dqTape) (entries := entries)
    (input := input) (tp' := tape) hpa hsa
  have hpack := hpackRaw
  dsimp only [RunPassthroughFrame] at hpack
  cases call with
  | keygen a b c => exfalso; exact hnot_kg a b c rfl
  | init rName rDev bundleDir =>
    dsimp only [CliCallOwn]; sym_open_inv as ⟨_⟩
    refine reaches_open_cliAddr_raw m.Block callPtr rName rDev (by sep_frame; exact Entails.rfl) fun rCap rPtr hr63 _ => ?_
    sep_rw [rustVecU8Own_open_slice m.Block (callPtr + 32#64) .full bundleDir]
    sym_open_inv as ⟨bCap, bPtr, _, hb_le, hb63, hb_ne, hb_bnd, _⟩
    refine reaches_vecTail_to_raw m.Block bCap bPtr bundleDir hb_le hb_ne hb_bnd (by sep_frame; exact Entails.rfl) ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sym_steps to 0x0144; simp only [cap_msb_false hr63, Bool.false_eq_true, ↓reduceIte]
    sym_steps to 0x0148; sym_branch _hgt; sym_branch _hz
    have hjoin_0160 : ∀ (rbJ : MachineRegs),
        rbJ.sp = spF → rbJ.x25 = callPtr → RunSimdSaved rb0 rbJ →
        Reaches onExit ((shiftAtomPl pl cliRunAtom.id cliRunSub0000Atom.id 0x0000).atomAddr cliRunSub0000Atom.id + 0x0160#64)
          (ctx ∗ CodeAtomLoaded cliRunSub0000Atom (shiftAtomPl pl cliRunAtom.id cliRunSub0000Atom.id 0x0000) ∗
            CodeAtomLoaded cliRunAtom pl ∗ regsOwn rbJ ∗ StackBelow spF remCap ∗
            RunSavedRegs (rb0.sp - 96#64) rb0 ∗ ptsToUninit spF 10736 ∗
            ptsToU64 callPtr .full (BitVec.ofNat 64 rCap) ∗ ptsToU64 (callPtr + 8#64) .full rPtr ∗
            ptsToUninit (callPtr + 16#64) 16 ∗
            ptsToU64 (callPtr + 32#64) .full (BitVec.ofNat 64 bCap) ∗ ptsToU64 (callPtr + 40#64) .full bPtr ∗
            ptsToU64 (callPtr + 48#64) .full (BitVec.ofNat 64 bundleDir.length) ∗
            RawHeapBuf m.Block bCap bPtr ∗ CliRunResultOwn pl m.Block sretPtr none ∗
            ptsToUninit storesPtr 320 ∗ ptsTo inputPtr dqIn input ∗
            CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗
            openatCap ∗ fsEntries dqFs entries ∗ m.Heap paCur saCur)
          (AbiRetPost rb0 ((remCap + 10736) + 96)
            (RunSpecPost m sretPtr callPtr storesPtr inputPtr dqIn dqFs dqTape entries input
              (physAvail - cliRunPhys ops hops input.length)
              (slotsAvail - cliRunSlots ops hops input.length) .err)) := by
      intro rbJ hspJ hx25J hsimdJ
      have hrbJ : rbJ = { rbJ with sp := spF, x25 := callPtr } := by
        cases rbJ; dsimp only at *; rw [hspJ, hx25J]
      rw [hrbJ]; sym_steps to 0x0164; sym_branch hcbzB
      · have hb0 : bCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcbzB
        subst hb0; rw [rawHeapBuf_zero, emp_sepConj]
        refine reaches_exit_cliRunSub_bv cliRunSub0000Atom 0x0000 0x2c84#64 0x2c84#64 rfl (by sep_frame; exact Entails.rfl) ?_
        refine reaches_drop_ro ctx (by sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_u64_2 callPtr (BitVec.ofNat 64 rCap) rPtr (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit callPtr 16 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_u64_3 (callPtr + 32#64) (BitVec.ofNat 64 0) bPtr (BitVec.ofNat 64 bundleDir.length)
          (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit callPtr 32 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
        sep_rw [hpack]; sym_bind_regs rbFin
        refine Reaches.mono_pre ?_ (run_ret_2c84 rb0 rbFin remCap _ hsp0 hsp96 rfl hsimdJ)
        dsimp only [spF, Nat.reduceAdd, Nat.reduceSub]; sep_rw [Entails.of_eq hfree_stk]; sep_cancel
      · have hb_nz : bCap ≠ 0 := fun h0 => by subst h0; simp at hcbzB
        refine reaches_raw_ne_zero m.Block bPtr hb_nz (by sep_frame; exact Entails.rfl) fun hb_ptr_ne => ?_
        sym_steps to 0x016c; sym_step
        refine reaches_exit_cliRunSub_bv cliRunSub0000Atom 0x0000 0x0180#64 0x0180#64 rfl (by sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_u64_2 callPtr (BitVec.ofNat 64 rCap) rPtr (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit callPtr 16 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_u64_3 (callPtr + 32#64) (BitVec.ofNat 64 bCap) bPtr (BitVec.ofNat 64 bundleDir.length)
          (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit callPtr 32 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
        sym_bind_regs rbTail
        refine Reaches.mono_post ?_
          (Reaches.mono_pre ?_
            (run_tail_dealloc_0180 m rb0 rbTail bPtr bCap paCur saCur remCap
              (CliRunResultOwn pl m.Block sretPtr none ∗ ptsToUninit storesPtr 320 ∗
                RunPassthroughFrame pl callPtr inputPtr nextPtr dqIn dqFs dqTape entries input tape)
              hpl_d hrt hm hsp0 hsp96 (by omega) rfl rfl hb_ptr_ne hsimdJ))
        · exact abiRetPost_mono (Entails.trans (by sep_cancel) hpackRaw)
        · dsimp only [spF, Nat.reduceAdd, Nat.reduceSub, RunPassthroughFrame]; sep_rw [Entails.of_eq hfree_stk]; sep_cancel
    sym_branch hcbzR
    · have hr0 : rCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcbzR
      subst hr0; rw [rawHeapBuf_zero, emp_sepConj]; sym_bind_regs rbJ
      exact Reaches.mono_pre (by sep_cancel) (hjoin_0160 rbJ rfl rfl hsimd2)
    · have hr_nz : rCap ≠ 0 := fun h0 => by subst h0; simp at hcbzR
      refine reaches_raw_ne_zero m.Block rPtr hr_nz (by sep_frame; exact Entails.rfl) fun _ => ?_
      sym_steps to 0x015c
      sym_call (liftRunSymOk cliRunSub0000Atom 0x0000 (dealloc_no_refund_in_runtime_ctx m rPtr rCap paCur saCur hpl_d hrt hm))
      have hcsR := ‹CalleeSavedPreserved _ _›; sym_bind_regs rbJ
      exact Reaches.mono_pre (by sep_cancel) (hjoin_0160 rbJ rfl rfl (runSimdSaved_step hcsR hsimd2))
  | send rName rDev =>
    dsimp only [CliCallOwn]; sym_open_inv as ⟨tail16, _, htail16⟩
    refine reaches_open_cliAddr_raw m.Block (callPtr + 8#64) rName rDev (by sep_frame; exact Entails.rfl) fun rCap rPtr hr63 _ => ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd, show speTagBaseWord + 2#64 = 0x8000000000000002#64 from rfl]
    sym_steps to 0x0148; sym_branch _hgt; sym_steps to 0x0178; sym_branch hcbzR
    · have hr0 : rCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcbzR
      subst hr0; rw [rawHeapBuf_zero, emp_sepConj]
      refine reaches_exit_cliRunSub_bv cliRunSub0000Atom 0x0000 0x2c84#64 0x2c84#64 rfl (by sep_frame; exact Entails.rfl) ?_
      refine reaches_drop_ro ctx (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 callPtr 0x8000000000000002#64 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64_2 (callPtr + 8#64) (BitVec.ofNat 64 0) rPtr
        (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_ptsTo (callPtr + 40#64) 16 (by sep_frame; exact Entails.rfl) htail16 ?_
      refine reaches_merge_uninit callPtr 8 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit callPtr 24 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit callPtr 40 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
      sep_rw [hpack]; sym_bind_regs rbFin
      refine Reaches.mono_pre ?_ (run_ret_2c84 rb0 rbFin remCap _ hsp0 hsp96 rfl hsimd2)
      dsimp only [spF, Nat.reduceAdd, Nat.reduceSub]; sep_rw [Entails.of_eq hfree_stk]; sep_cancel
    · have hr_nz : rCap ≠ 0 := fun h0 => by subst h0; simp at hcbzR
      refine reaches_raw_ne_zero m.Block rPtr hr_nz (by sep_frame; exact Entails.rfl) fun hr_ptr_ne => ?_
      sym_step
      refine reaches_exit_cliRunSub_bv cliRunSub0000Atom 0x0000 0x0180#64 0x0180#64 rfl (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 callPtr 0x8000000000000002#64 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64_2 (callPtr + 8#64) (BitVec.ofNat 64 rCap) rPtr
        (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_ptsTo (callPtr + 40#64) 16 (by sep_frame; exact Entails.rfl) htail16 ?_
      refine reaches_merge_uninit callPtr 8 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit callPtr 24 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit callPtr 40 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
      sym_bind_regs rbTail
      refine Reaches.mono_post ?_
        (Reaches.mono_pre ?_
          (run_tail_dealloc_0180 m rb0 rbTail rPtr rCap paCur saCur remCap
            (CliRunResultOwn pl m.Block sretPtr none ∗ ptsToUninit storesPtr 320 ∗
              RunPassthroughFrame pl callPtr inputPtr nextPtr dqIn dqFs dqTape entries input tape)
            hpl_d hrt hm hsp0 hsp96 (by omega) rfl rfl hr_ptr_ne hsimd2))
      · exact abiRetPost_mono (Entails.trans (by sep_cancel) hpackRaw)
      · dsimp only [spF, Nat.reduceAdd, Nat.reduceSub, RunPassthroughFrame]; sep_rw [Entails.of_eq hfree_stk]; sep_cancel
  | recv rName rDev =>
    dsimp only [CliCallOwn]; sym_open_inv as ⟨tail16, _, htail16⟩
    refine reaches_open_cliAddr_raw m.Block (callPtr + 8#64) rName rDev (by sep_frame; exact Entails.rfl) fun rCap rPtr hr63 _ => ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd, show speTagBaseWord + 3#64 = 0x8000000000000003#64 from rfl]
    sym_steps to 0x0148; sym_branch _hgt; sym_steps to 0x0178; sym_branch hcbzR
    · have hr0 : rCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcbzR
      subst hr0; rw [rawHeapBuf_zero, emp_sepConj]
      refine reaches_exit_cliRunSub_bv cliRunSub0000Atom 0x0000 0x2c84#64 0x2c84#64 rfl (by sep_frame; exact Entails.rfl) ?_
      refine reaches_drop_ro ctx (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 callPtr 0x8000000000000003#64 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64_2 (callPtr + 8#64) (BitVec.ofNat 64 0) rPtr
        (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_ptsTo (callPtr + 40#64) 16 (by sep_frame; exact Entails.rfl) htail16 ?_
      refine reaches_merge_uninit callPtr 8 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit callPtr 24 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit callPtr 40 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
      sep_rw [hpack]; sym_bind_regs rbFin
      refine Reaches.mono_pre ?_ (run_ret_2c84 rb0 rbFin remCap _ hsp0 hsp96 rfl hsimd2)
      dsimp only [spF, Nat.reduceAdd, Nat.reduceSub]; sep_rw [Entails.of_eq hfree_stk]; sep_cancel
    · have hr_nz : rCap ≠ 0 := fun h0 => by subst h0; simp at hcbzR
      refine reaches_raw_ne_zero m.Block rPtr hr_nz (by sep_frame; exact Entails.rfl) fun hr_ptr_ne => ?_
      sym_step
      refine reaches_exit_cliRunSub_bv cliRunSub0000Atom 0x0000 0x0180#64 0x0180#64 rfl (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 callPtr 0x8000000000000003#64 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64_2 (callPtr + 8#64) (BitVec.ofNat 64 rCap) rPtr
        (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_ptsTo (callPtr + 40#64) 16 (by sep_frame; exact Entails.rfl) htail16 ?_
      refine reaches_merge_uninit callPtr 8 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit callPtr 24 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit callPtr 40 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
      sym_bind_regs rbTail
      refine Reaches.mono_post ?_
        (Reaches.mono_pre ?_
          (run_tail_dealloc_0180 m rb0 rbTail rPtr rCap paCur saCur remCap
            (CliRunResultOwn pl m.Block sretPtr none ∗ ptsToUninit storesPtr 320 ∗
              RunPassthroughFrame pl callPtr inputPtr nextPtr dqIn dqFs dqTape entries input tape)
            hpl_d hrt hm hsp0 hsp96 (by omega) rfl rfl hr_ptr_ne hsimd2))
      · exact abiRetPost_mono (Entails.trans (by sep_cancel) hpackRaw)
      · dsimp only [spF, Nat.reduceAdd, Nat.reduceSub, RunPassthroughFrame]; sep_rw [Entails.of_eq hfree_stk]; sep_cancel

/-! ## 3. Variant Dispatch at `+0x01f8` (`me = none` & `me = some`) -/

set_option maxHeartbeats 400000 in
theorem run_dispatch_01f8_none {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (ops : CliProtocolModelOps) (hops : CliHrmModelOps) (rb0 rb : MachineRegs)
    (sretPtr callPtr storesPtr inputPtr nextPtr : BitVec 64)
    (dqIn dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (call : CliCallVal) (st : StoresState) (input tape : List (BitVec 8))
    (paCur saCur physAvail slotsAvail remCap : Nat)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp96 : 96 ≤ rb0.sp.toNat)
    (hsp10736 : 10736 ≤ (rb0.sp - 96#64).toNat)
    (hspF_al : ((rb0.sp - 96#64) - 10736#64).toNat % 16 = 0)
    (hspF_bnd : ((rb0.sp - 96#64) - 10736#64).toNat + 10736 ≤ 2 ^ 64)
    (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hstack : 96 + m.freeStackNeed ≤ remCap)
    (hnot_kg : ∀ a b c, call ≠ .keygen a b c)
    (hme : resolveOwnAddress? entries st.identityOwn = none)
    (hpa : physAvail - cliRunPhys ops hops input.length ≤ paCur)
    (hsa : slotsAvail - cliRunSlots ops hops input.length ≤ saCur)
    (hsp : rb.sp = (rb0.sp - 96#64) - 10736#64)
    (hx19 : rb.x19 = storesPtr) (hx20 : rb.x20 = sretPtr)
    (hx21 : rb.x21 = vecNoneNicheWord) (hx25 : rb.x25 = callPtr)
    (hsimd : RunSimdSaved rb0 rb) :
    let spF := (rb0.sp - 96#64) - 10736#64
    Reaches onExit ((shiftAtomPl pl cliRunAtom.id cliRunSub0000Atom.id 0x0000).atomAddr cliRunSub0000Atom.id + 0x01f8#64)
      (ctx ∗ CodeAtomLoaded cliRunSub0000Atom (shiftAtomPl pl cliRunAtom.id cliRunSub0000Atom.id 0x0000) ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        RunSavedRegs (rb0.sp - 96#64) rb0 ∗ ptsToUninit spF 10736 ∗
        ptsToUninit sretPtr 344 ∗ CliCallOwn m.Block callPtr .full call ∗
        StoresOwn pl m.Block storesPtr .full st ∗ ptsTo inputPtr dqIn input ∗
        CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap paCur saCur)
      (AbiRetPost rb0 ((remCap + 10736) + 96)
        (RunSpecPost m sretPtr callPtr storesPtr inputPtr dqIn dqFs dqTape entries input
          (physAvail - cliRunPhys ops hops input.length)
          (slotsAvail - cliRunSlots ops hops input.length)
          (cliRunEval hops entries call st input tape))) := by
  intro spF
  have hrb : rb = { rb with sp := spF, x19 := storesPtr, x20 := sretPtr, x21 := vecNoneNicheWord, x25 := callPtr } := by
    cases rb; dsimp only at *; rw [hsp, hx19, hx20, hx21, hx25]
  rw [hrb]
  cases call with
  | keygen a b c => exfalso; exact hnot_kg a b c rfl
  | init rName rDev bundleDir =>
    dsimp only [CliCallOwn, CliAddressOwn]; sym_open_inv as ⟨pad7, hcall56, _, hpad7⟩
    sep_rw [rustVecU8Own_open_slice m.Block callPtr .full rName]
    sym_open_inv as ⟨rCap, rPtr, _, hr_le, hr63, hr_ne, hr_bnd, _⟩
    sym_steps to 0x0214; simp only [cap_msb_false hr63, Bool.false_eq_true, ↓reduceIte]
    sym_steps to 0x0218; sym_branch _hgt; sym_branch _hcbnz
    refine reaches_exit_cliRunSub_bv cliRunSub0000Atom 0x0000 0x0654#64 0x0654#64 rfl (by sep_frame; exact Entails.rfl) ?_
    sep_rw [repack_call_init m.Block hcall56 hpad7 hr_le hr63 hr_ne hr_bnd]; sym_bind_regs rbD
    refine Reaches.mono_pre (by sep_perm)
      (run_finish_2c84 rb0 remCap hsp0 hsp96 hsp10736
        (run_init_none_0654_at m ops hops rb0 rbD spF sretPtr callPtr storesPtr inputPtr nextPtr
          dqIn dqFs dqTape entries rName bundleDir rDev st input tape paCur saCur physAvail slotsAvail remCap
          hpl hctx hrt hm hspF_al hspF_bnd hsret hstack hme hpa hsa rfl rfl rfl rfl rfl hsimd))
  | send rName rDev =>
    dsimp only [CliCallOwn]; sym_open_inv as ⟨tail16, hcall56, htail16⟩
    simp only [show speTagBaseWord + 2#64 = 0x8000000000000002#64 from rfl]
    sym_steps to 0x0218; sym_branch _hgt
    refine reaches_exit_cliRunSub_bv cliRunSub0000Atom 0x0000 0x04b0#64 0x04b0#64 rfl (by sep_frame; exact Entails.rfl) ?_
    refine reaches_enter_cliRunSub cliRunSub04b0Atom 0x04b0 0x000 cliRunSub04b0Atom_ok (by decide) (by sep_frame; exact Entails.rfl) ?_
    sym_steps to 0x004; sym_branch _hne
    refine reaches_exit_cliRunSub_bv cliRunSub04b0Atom 0x04b0 0x008#64 0x04b8#64 rfl (by sep_frame; exact Entails.rfl) ?_
    rw [show (0x8000000000000002#64 : BitVec 64) = speTagBaseWord + 2#64 from rfl]
    sep_rw [repack_call_send m.Block hcall56 htail16]; sym_bind_regs rbD
    refine Reaches.mono_pre (by sep_perm)
      (run_finish_2c84 rb0 remCap hsp0 hsp96 hsp10736
        (run_send_none_04b8_at m ops hops rb0 rbD spF sretPtr callPtr storesPtr inputPtr nextPtr
          dqIn dqFs dqTape entries rName rDev st input tape paCur saCur physAvail slotsAvail remCap
          hpl hctx hrt hm hspF_al hspF_bnd hsret hstack hme hpa hsa rfl rfl rfl rfl rfl hsimd))
  | recv rName rDev =>
    dsimp only [CliCallOwn]; sym_open_inv as ⟨tail16, hcall56, htail16⟩
    simp only [show speTagBaseWord + 3#64 = 0x8000000000000003#64 from rfl]
    sym_steps to 0x0218; sym_branch _hgt
    refine reaches_exit_cliRunSub_bv cliRunSub0000Atom 0x0000 0x04b0#64 0x04b0#64 rfl (by sep_frame; exact Entails.rfl) ?_
    refine reaches_enter_cliRunSub cliRunSub04b0Atom 0x04b0 0x000 cliRunSub04b0Atom_ok (by decide) (by sep_frame; exact Entails.rfl) ?_
    sym_steps to 0x004; sym_branch _hne
    refine reaches_exit_cliRunSub_bv cliRunSub04b0Atom 0x04b0 0x2f4#64 0x07a4#64 rfl (by sep_frame; exact Entails.rfl) ?_
    rw [show (0x8000000000000003#64 : BitVec 64) = speTagBaseWord + 3#64 from rfl]
    sep_rw [repack_call_recv m.Block hcall56 htail16]; sym_bind_regs rbD
    refine Reaches.mono_pre (by sep_perm)
      (run_finish_2c84 rb0 remCap hsp0 hsp96 hsp10736
        (run_recv_none_07a4_at m ops hops rb0 rbD spF sretPtr callPtr storesPtr inputPtr nextPtr
          dqIn dqFs dqTape entries rName rDev st input tape paCur saCur physAvail slotsAvail remCap
          hpl hctx hrt hm hspF_al hspF_bnd hsret hstack hme hpa hsa rfl rfl rfl rfl rfl hsimd))

end LibsignalBinary.Proofs.Cli.MainRun1
