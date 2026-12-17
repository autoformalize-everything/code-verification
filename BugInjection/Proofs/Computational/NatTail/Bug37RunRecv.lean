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
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecMain4 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.NatTail.Bug37Decrypt -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import LibsignalBinary.Specifications.LibsignalTripleRatchetRepr
import LibsignalBinary.Proofs.Runtime.Defs
import LibsignalBinary.Proofs.Runtime.Utf8Step
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.Coins
import LibsignalBinary.Proofs.Cli.ParseConcat2
import LibsignalBinary.Proofs.Cli.StoresDefs
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
import LibsignalBinary.Proofs.Cli.MainRunBundleLeaves
import LibsignalBinary.Proofs.Cli.MainRunReloc2
import LibsignalBinary.Proofs.Cli.MainRunReloc3
import LibsignalBinary.Proofs.Cli.MainRunEpilogue1
import LibsignalBinary.Proofs.Cli.MainRunInit1
import LibsignalBinary.Proofs.Cli.MainRunInit2
import LibsignalBinary.Proofs.Cli.MainRunInit5
import LibsignalBinary.Proofs.Cli.MainRun1
import LibsignalBinary.Proofs.Cli.MainRunRecv1
import GeneratedLean.CliAtoms

/-!
# Panic-Only `libsignal_cli::run` `Call::Recv` Whisper Proof (`NatTail.Bug37RunRecv`)

Proves `bug37_cli_run_ok` along `Natural/Bug37`'s whisper-`recv` panic path:
`Dir::get("address")` → `from_utf8` → `address` → `.recv` dispatch →
`wireWhisper` (`2#8 :: body`) → `SignalMessage::try_from` → `Bug37Decrypt` → `SIGABRT`,
producing `cliRunSpec` directly for stock `MainExec.cli_exec_main_ok` with zero
`CliExtProtocol` and zero `CliExtStoresSpqr`.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.NatTail.Bug37RunRecv

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk SepProp SepPersistent CalleeSavedPreserved Dfrac Entails Reaches ReachesAt
  MachineRegs regsOwn StackBelow emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  ptsTo_nil ptsTo_append ptsToUninit_add fdCredit fsEntries emp_sepConj sepConj_assoc
  sepConj_mono_left pure_sepConj_intro_left
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (SignalMessage)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open LibsignalBinary.Proofs.Runtime.Defs (
  utf8Validate FromUtf8ResultOwn fromUtf8Spec_frameX16 fromUtf8Spec_frameX30
  openatCap
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.Utf8Step (from_utf8_sym_ok)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  resultOkNeg2Word speTagBaseWord ResultNeg2AnyErrOwn SignalMessageOwn
)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.ParseConcat2 (optAllocPhysCost optAllocSlotsCost)
open LibsignalBinary.Proofs.Cli.StoresDefs (
  DIR_GET_PHYS DIR_GET_SLOTS DirValidRead dirGetOpt dirGetSpec
  dirGetSpec_frameX16 dirGetSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_in_runtime_ctx reaches_bind_framed reaches_forget_ptsTo
  reaches_merge_uninit ofNat64_eq_zero_iff
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  sessionStoreVtAtom identityStoreVtAtom
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  parseCliAddress CliAddressOwn CliOptAddressOwn DirEntrySliceOwn DirOwn
  StoresState StoresOwn CliCallVal CliCallOwn CliHwStorageInv
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (signalMessageTryFromSym)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (
  signalMessageTryFromSpec signalMessageTryFromSpec_frameX16 signalMessageTryFromSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (ratchetDecryptSignalSym)
open LibsignalBinary.Proofs.Cli.HrmSpecs (
  HrmEval CliAllPlacement CliAllLoadedCtx cliRunSpec cliRunAtom
)
open LibsignalBinary.Proofs.Cli.MainRunDefs (
  addressFileBytes optAllocSlotsCost_le_32 optAllocPhysCost_le_bound
  cliAddressAllocLen cliAddressSpec cliAddressSpec_frameX16 cliAddressSpec_frameX30
  VecU8Tail rustVecU8Own_open_slice
)
open LibsignalBinary.Proofs.Cli.MainRunBundleLeaves (
  pers_pair reaches_drop_ro aligned_off_props readSlice_leBytes64_pair
)
open LibsignalBinary.Proofs.Cli.MainRunReloc2 (
  cliAddr_detach_qpair cliAddr_borrow_half storesOwn_split3
)
open LibsignalBinary.Proofs.Cli.MainRunReloc3 (
  leBytes64_readSlice0 ptsTo_join_slice64 ptsTo_join_slice128 smOwn_detach smOwn_reattach
)
open LibsignalBinary.Proofs.Cli.MainRunEpilogue1 (
  RunSimdSaved runSimdSaved_refl runSimdSaved_step RunSavedRegs
  RawHeapBuf rawHeapBuf_zero reaches_raw_ne_zero reaches_vecTail_to_raw
)
open LibsignalBinary.Proofs.Cli.MainRunInit1 (
  sp_off_props hrm_to_cli_run extract_ro_pts_bnd hrm_ro_54
  reaches_forget_u64 reaches_forget_u32 reaches_forget_u64_2 reaches_forget_u64_3
  liftRunSymOk liftRunAtomOk reaches_enter_cliRunSub
)
open LibsignalBinary.Proofs.Cli.MainRunInit2 (ptsToU64_eq_u32_pair le128_w128_le128)
open LibsignalBinary.Proofs.Cli.MainRunInit5 (reaches_exit_cliRunSub_bv)
open LibsignalBinary.Proofs.Cli.MainRun1 (
  cliRunSub0000Atom cliRunSub0000Atom_ok cliRunSub04b0Atom cliRunSub04b0Atom_ok
  cliAddressAllocLen_le_40 repack_call_recv
)
open LibsignalBinary.Proofs.Cli.MainRunRecv1 (
  cliAddr_reattach_stp reaches_reclaim_call56
)
open LibsignalBinary.Proofs.Cli.MainExecMain4 (BoundedRunDom)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (
  shiftAtomPl shiftAtomPl_atomAddr_ne shiftAtomPl_no_veneers
)
open LibsignalBinary.Generated.Cli (
  cst8Atom
  lanon_003f00a79e91920624d59726495b7b90_46Atom lanon_003f00a79e91920624d59726495b7b90_47Atom
  lanon_003f00a79e91920624d59726495b7b90_48Atom lanon_003f00a79e91920624d59726495b7b90_49Atom
  lanon_003f00a79e91920624d59726495b7b90_51Atom lanon_003f00a79e91920624d59726495b7b90_53Atom
  lanon_003f00a79e91920624d59726495b7b90_54Atom
  rNvCs1I412x8Eqqt_13libsignal_cli7addressAtom
  rNvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB4_3Dir3getAtom
)
open BugInjection.Proofs.Computational.NatTail.Bug37Decrypt (
  Bug37DecryptDom bug37DecPhys bug37DecSlots bug37DecStack
  bug37DecryptSignalSpec bug37DecryptSignalSpec_frameX16 bug37DecryptSignalSpec_frameX30
)

attribute [local irreducible] CliHwStorageInv

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dirGetSpec_frameX16 dirGetSpec_frameX30
  fromUtf8Spec_frameX16 fromUtf8Spec_frameX30
  cliAddressSpec_frameX16 cliAddressSpec_frameX30
  signalMessageTryFromSpec_frameX16 signalMessageTryFromSpec_frameX30
  bug37DecryptSignalSpec_frameX16 bug37DecryptSignalSpec_frameX30
  readSlice_leBytes64_pair le128_w128_le128

/-! ## 1. Domain, Constant-`.panic` Evaluation, Budgets, & Minimal Leaf Deps -/

/-- Minimal 4-contract dependency bundle for `Bug37`'s whisper-`recv` panic path through
`libsignal_cli::run` (zero `CliExtProtocol`, zero `CliExtStoresSpqr`, zero `CliHrmContracts`). -/
structure Bug37RunDeps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (m : MallocngIface onExit pl)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (abortEnv : SepProp) : Prop where
  dir_get_ok :
    ∀ sretPtr dirPtr pathPtr namePtr dqDir dqPath dqName dqFs entries dirBytes changed nameBytes pa sa,
      AbiCallOk onExit
        (pl.atomAddr rNvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB4_3Dir3getAtom.id) ctx
        (dirGetSpec m sretPtr dirPtr pathPtr namePtr dqDir dqPath dqName dqFs
          entries dirBytes changed nameBytes pa sa)
  cli_address_ok :
    ∀ sretPtr strPtr dqStr bs pa sa,
      AbiCallOk onExit
        (pl.atomAddr rNvCs1I412x8Eqqt_13libsignal_cli7addressAtom.id) ctx
        (cliAddressSpec m sretPtr strPtr dqStr bs pa sa)
  signal_msg_try_from_ok :
    ∀ sretPtr slicePtr dqSlice bs pa sa,
      AbiCallOk onExit (pl.symAddr signalMessageTryFromSym) ctx
        (signalMessageTryFromSpec m.Heap m.Block sretPtr slicePtr dqSlice bs pa sa
          pops.tryFromPhys pops.tryFromSlots pops.callStack)
  decrypt_signal_ok :
    ∀ sretPtr smPtr remotePtr localPtr sessPtr idPtr dqSm dqR dqL entries sm smAddrs
      rName rDev lName lDev chSess pa sa,
      AbiCallOk onExit (pl.symAddr ratchetDecryptSignalSym) ctx
        (bug37DecryptSignalSpec m pops sops abortEnv sretPtr smPtr remotePtr localPtr
          sessPtr idPtr dqSm dqR dqL entries sm smAddrs rName rDev lName lDev chSess pa sa)

/-- Narrow whisper-`recv` domain selecting `Natural/Bug37`'s checked-underflow panic path. -/
@[expose] def Bug37RunDom (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (entries : FsPath → Option FsEntry) (call : CliCallVal) (st : StoresState)
    (input _tape : List (BitVec 8)) : Prop :=
  DirValidRead entries [] st.identityOwn addressFileBytes ∧
  ∃ rName rDev lName lDev addrBs body sm,
    call = .recv rName rDev ∧
    input = 2#8 :: body ∧
    body.length ≤ 2097152 ∧
    dirGetOpt entries [] st.identityOwn addressFileBytes = some addrBs ∧
    utf8Validate addrBs = none ∧
    parseCliAddress uuidTryParse addrBs = some (lName, lDev) ∧
    SignalMessage.tryFrom protoSignalCodec body = .ok sm ∧
    Bug37DecryptDom pops sops entries sm rName rDev lName st.sessions

/-- Constant `.panic` evaluation paired with `Bug37RunDom`. -/
@[expose] def bug37RunEval :
    (FsPath → Option FsEntry) → CliCallVal → StoresState →
      List (BitVec 8) → List (BitVec 8) → HrmEval (StoresState × List (BitVec 8)) :=
  fun _ _ _ _ _ => .panic

@[expose] def bug37RunPhys (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (_n : Nat) : Nat :=
  DIR_GET_PHYS + 1200040 + pops.tryFromPhys + bug37DecPhys pops sops

@[expose] def bug37RunSlots (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (_n : Nat) : Nat :=
  DIR_GET_SLOTS + 32 + pops.tryFromSlots + bug37DecSlots pops sops

@[expose] def bug37RunStack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) : Nat :=
  10832 + (16384 + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed +
    pops.callStack + bug37DecStack m.mallocStackNeed m.freeStackNeed pops sops)

/-! ## 2. Frame-Split, Address-Setup, & `SignalMessage` Relocation Helpers -/

private theorem dirEntrySliceOwn_to_drop (block : BitVec 64 → Nat → SepProp) (basePtr : BitVec 64) (dq : Dfrac) :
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
  unfold DirOwn LibsignalBinary.Proofs.Cli.StoresDrop1.DirOwn; congr 1; ext cap; congr 1; ext bufPtr
  by_cases hc : cap = 0 <;> simp [hc, dirEntrySliceOwn_to_drop]

private theorem readSlice0_8_word64 {bs : List (BitVec 8)} (h8 : 8 ≤ bs.length) :
    word64OfBytesLE (AtomSep.Pure.readSlice bs 0 8) 0 = word64OfBytesLE bs 0 := by
  have h1 := leBytes64_readSlice0 (bs := bs) (off := 0) (by omega)
  have h2 := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 0) (by omega)
  simpa only [AtomSep.Pure.word64OfBytesLE_leBytes64] using
    congrArg (fun xs => word64OfBytesLE xs 0) (h1.trans h2.symm)

private theorem join_copied_120 {dst : BitVec 64} {bs : List (BitVec 8)}
    (hdst : dst.toNat + 120 ≤ 2 ^ 64) (hlen : bs.length = 120) :
    (ptsToU64 dst .full (word64OfBytesLE (AtomSep.Pure.readSlice bs 0 8) 0) ∗
      ptsToU128 (dst + 0x08#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 8 16) 0) ∗
      ptsToU128 (dst + 0x18#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 24 16) 0) ∗
      ptsToU128 (dst + 0x28#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 40 16) 0) ∗
      ptsToU128 (dst + 0x38#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 56 16) 0) ∗
      ptsToU128 (dst + 0x48#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 72 16) 0) ∗
      ptsToU128 (dst + 0x58#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 88 16) 0) ∗
      ptsToU128 (dst + 0x68#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 104 16) 0)) =
      ptsTo dst .full bs := by
  have h0 : ptsToU64 dst .full (word64OfBytesLE (AtomSep.Pure.readSlice bs 0 8) 0) =
      ptsTo dst .full (bs.take 8) := by
    simpa [ptsTo_nil, AtomSep.emp_sepConj] using
      ptsTo_join_slice64 (dst := dst) (bs := bs) (off := 0) (by omega) (by omega)
  rw [h0]
  iterate 6
    rw [← sepConj_assoc, ptsTo_join_slice128 (dst := dst) (bs := bs) (by omega) (by omega)]
    dsimp only [Nat.reduceAdd]
  rw [ptsTo_join_slice128 (dst := dst) (bs := bs) (off := 104) (by omega) (by omega),
      List.take_of_length_le (by omega)]

private abbrev SmScratch460 (spF : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  ptsTo (spF + 0x460#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 56 16) 0)) ∗
  ptsTo (spF + 0x470#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 72 16) 0)) ∗
  ptsTo (spF + 0x480#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 88 16) 0)) ∗
  ptsTo (spF + 0x490#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 104 16) 0)) ∗
  ptsTo (spF + 0x4a0#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 8 16) 0)) ∗
  ptsTo (spF + 0x4b0#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 24 16) 0)) ∗
  ptsTo (spF + 0x4c0#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 40 16) 0))

private theorem carve_recv_whisper_frame (spF : BitVec 64) :
    ptsToUninit (spF + 0x1e0#64) (10736 - 0x1e0) ⊢
      ptsToUninit (spF + 0x220#64) 32 ∗ ptsToUninit (spF + 0x260#64) 8 ∗
      ptsToUninit (spF + 0x268#64) 8 ∗ ptsToUninit (spF + 0x270#64) 16 ∗
      ptsToUninit (spF + 0x320#64) 48 ∗ ptsToUninit (spF + 0x460#64) 112 ∗
      ptsToUninit (spF + 0x4d0#64) 120 ∗ ptsToUninit (spF + 0x23b0#64) 48 ∗
      (ptsToUninit (spF + 0x1e0#64) 0x40 ∗ ptsToUninit (spF + 0x240#64) 0x20 ∗
       ptsToUninit (spF + 0x280#64) 0xa0 ∗ ptsToUninit (spF + 0x350#64) 0x110 ∗
       ptsToUninit (spF + 0x548#64) 0x1e68 ∗ ptsToUninit (spF + 0x23e0#64) 1552) := by
  rw [ptsToUninit_add (addr := spF + 0x1e0#64) (m := 0x40) (n := 10736 - 0x220) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [ptsToUninit_add (addr := spF + 0x220#64) (m := 32) (n := 10736 - 0x240) (by decide),
      ptsToUninit_add (m := 0x20) (n := 10736 - 0x260) (by decide),
      ptsToUninit_add (m := 32) (n := 10736 - 0x280) (by decide),
      ptsToUninit_add (m := 0xa0) (n := 10736 - 0x320) (by decide),
      ptsToUninit_add (m := 48) (n := 10736 - 0x350) (by decide),
      ptsToUninit_add (m := 0x110) (n := 10736 - 0x460) (by decide),
      ptsToUninit_add (m := 112) (n := 10736 - 0x4d0) (by decide),
      ptsToUninit_add (m := 120) (n := 10736 - 0x548) (by decide),
      ptsToUninit_add (m := 0x1e68) (n := 10736 - 0x23b0) (by decide),
      ptsToUninit_add (m := 48) (n := 1552) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [ptsToUninit_add (addr := spF + 0x260#64) (m := 16) (n := 16) (by decide),
      ptsToUninit_add (addr := spF + 0x260#64) (m := 8) (n := 8) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

set_option maxHeartbeats 400000 in
private theorem run_recv_whisper_setup_07a4_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (block : BitVec 64 → Nat → SepProp) (rb : MachineRegs)
    (spF sretPtr callPtr storesPtr inputPtr lPtr : BitVec 64)
    (lCap inLen remCap : Nat) (qTail : BitVec 128) (rName : List (BitVec 8)) (rDev : BitVec 8)
    (hsp_al : spF.toNat % 16 = 0) (h220_bnd : (spF + 0x220#64).toNat + 32 ≤ 2 ^ 64)
    (hl63 : lCap < 2 ^ 63)
    (hsp : rb.sp = spF) (hx19 : rb.x19 = storesPtr) (hx20 : rb.x20 = sretPtr)
    (hx21 : rb.x21 = BitVec.ofNat 64 lCap) (hx23 : rb.x23 = inputPtr)
    (hx24 : rb.x24 = BitVec.ofNat 64 inLen) (hx25 : rb.x25 = callPtr)
    (hx26 : rb.x26 = spF + 0x4d0#64) (hx27 : rb.x27 = spF + 0x1750#64) (hx28 : rb.x28 = lPtr) :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x07a4#64) (pl.atomAddr cliRunAtom.id + 0x07c8#64)
      (CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToU128 (spF + 0x1d0#64) .full qTail ∗ ptsToUninit (spF + 0x220#64) 32 ∗
        ptsToUninit (spF + 0x260#64) 8 ∗ ptsToUninit (spF + 0x268#64) 8 ∗
        ptsToUninit (spF + 0x270#64) 16 ∗ CliCallOwn block callPtr .full (.recv rName rDev))
      (∃ₛ rbS : MachineRegs,
        ⌜rbS.sp = spF ∧ rbS.x19 = storesPtr ∧ rbS.x20 = sretPtr ∧
          rbS.x21 = BitVec.ofNat 64 lCap ∧ rbS.x23 = inputPtr ∧
          rbS.x24 = BitVec.ofNat 64 inLen ∧ rbS.x26 = spF + 0x4d0#64 ∧
          rbS.x27 = spF + 0x1750#64 ∧ rbS.x28 = lPtr⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rbS ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x1d0#64) 16 ∗ CliAddressOwn block (spF + 0x220#64) .full rName rDev ∗
        ptsToU64 (spF + 0x260#64) .full (BitVec.ofNat 64 lCap) ∗
        ptsToU64 (spF + 0x268#64) .full lPtr ∗
        ptsToU128 (spF + 0x270#64) .full qTail ∗ ptsToUninit callPtr 56) := by
  unfold ReachesAt
  have hrb : rb = { rb with sp := spF, x19 := storesPtr, x20 := sretPtr, x21 := BitVec.ofNat 64 lCap,
                            x23 := inputPtr, x24 := BitVec.ofNat 64 inLen, x25 := callPtr,
                            x26 := spF + 0x4d0#64, x27 := spF + 0x1750#64, x28 := lPtr } := by
    cases rb; dsimp only at hsp hx19 hx20 hx21 hx23 hx24 hx25 hx26 hx27 hx28
    rw [hsp, hx19, hx20, hx21, hx23, hx24, hx25, hx26, hx27, hx28]
  rw [hrb]; dsimp only [CliCallOwn]; sym_open_inv as ⟨tail16, _, htail16⟩
  sep_rw [cliAddr_detach_qpair block (callPtr + 8#64) rName rDev]; sym_open_inv as ⟨q0, q1, _, _⟩
  have hl_ne_neg1 : BitVec.ofNat 64 lCap + 1#64 ≠ 0#64 := by bv_omega
  sym_steps to 0x07b4; sym_branch hme_eq
  · exfalso; exact hl_ne_neg1 (beq_iff_eq.mp hme_eq)
  · refine reaches_reclaim_call56 callPtr (speTagBaseWord + 3#64) q0 q1 htail16
      (by sep_frame; exact Entails.rfl) ?_
    sep_rw [cliAddr_reattach_stp block (dst := spF + 0x220#64) (name := rName) (dev := rDev)
      (q0 := q0) (q1 := q1) h220_bnd]
    sym_steps to 0x07c8
    refine reaches_forget_ptsTo (spF + 0x1d0#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
    dsimp only [ptsToU64, ptsToU128]; sym_bind_regs rbS; sym_pack_post [rbS]

set_option maxHeartbeats 400000 in
private theorem run_reloc_sm_a_07f0_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) (spF storesPtr sretPtr lPtr : BitVec 64)
    (lCap pqCap remCap : Nat) (bs120 : List (BitVec 8))
    (hsp_al : spF.toNat % 16 = 0) (hbs120 : bs120.length = 120) (hpq63 : pqCap < 2 ^ 63)
    (hw0_pq : word64OfBytesLE bs120 0 = BitVec.ofNat 64 pqCap)
    (hsp : rb.sp = spF) (hx19 : rb.x19 = storesPtr) (hx20 : rb.x20 = sretPtr)
    (hx21 : rb.x21 = BitVec.ofNat 64 lCap) (hx26 : rb.x26 = spF + 0x4d0#64) (hx28 : rb.x28 = lPtr) :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x07f0#64) (pl.atomAddr cliRunAtom.id + 0x0d24#64)
      (CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x460#64) 112 ∗ ptsTo (spF + 0x4d0#64) .full bs120 ∗
        ptsToUninit (spF + 0x23b0#64) 48)
      (∃ₛ rbA : MachineRegs,
        ⌜rbA.x8 = word64OfBytesLE (AtomSep.Pure.readSlice bs120 0 8) 0 ∧
          rbA.sp = spF ∧ rbA.x19 = storesPtr ∧ rbA.x20 = sretPtr ∧
          rbA.x21 = BitVec.ofNat 64 lCap ∧ rbA.x26 = spF + 0x4d0#64 ∧ rbA.x28 = lPtr⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rbA ∗ StackBelow spF remCap ∗
        SmScratch460 spF bs120 ∗ ptsToUninit (spF + 0x4d0#64) 120 ∗
        ptsTo (spF + 0x23b0#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs120 8 16) 0)) ∗
        ptsTo (spF + 0x23c0#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs120 24 16) 0)) ∗
        ptsTo (spF + 0x23d0#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs120 40 16) 0))) := by
  unfold ReachesAt
  have hrb : rb = { rb with sp := spF, x19 := storesPtr, x20 := sretPtr,
                            x21 := BitVec.ofNat 64 lCap, x26 := spF + 0x4d0#64, x28 := lPtr } := by
    cases rb; dsimp only at hsp hx19 hx20 hx21 hx26 hx28; rw [hsp, hx19, hx20, hx21, hx26, hx28]
  rw [hrb]
  have hw0 := (readSlice0_8_word64 (bs := bs120) (by clear * - hbs120; omega)).trans hw0_pq
  have hpq_ne_neg1 : BitVec.ofNat 64 pqCap + 1#64 ≠ 0#64 := by bv_omega
  rw [ptsToUninit_add (addr := spF + 0x23b0#64) (m := 16) (n := 32) (by decide),
      ptsToUninit_add (m := 16) (n := 16) (by decide),
      ptsToUninit_add (addr := spF + 0x460#64) (m := 16) (n := 96) (by decide),
      ptsToUninit_add (m := 16) (n := 80) (by decide), ptsToUninit_add (m := 16) (n := 64) (by decide),
      ptsToUninit_add (m := 16) (n := 48) (by decide), ptsToUninit_add (m := 16) (n := 32) (by decide),
      ptsToUninit_add (m := 16) (n := 16) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps to 0x0810; sym_branch hb_err
  · exfalso; rw [hw0] at hb_err; exact hpq_ne_neg1 (beq_iff_eq.mp hb_err)
  · sym_steps to 0x0d24
    refine reaches_forget_ptsTo (spF + 0x4d0#64) 120 (by sep_frame; exact Entails.rfl) hbs120 ?_
    sym_bind_regs rbA; dsimp only [SmScratch460]; sym_pack_post [rbA]

set_option maxHeartbeats 400000 in
private theorem run_reloc_sm_b_0d24_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rbA : MachineRegs) (spF storesPtr sretPtr lPtr : BitVec 64)
    (lCap remCap : Nat) (bs120 : List (BitVec 8))
    (hsp_al : spF.toNat % 16 = 0) (h4d0_120 : (spF + 0x4d0#64).toNat + 120 ≤ 2 ^ 64)
    (hbs120 : bs120.length = 120)
    (hx8 : rbA.x8 = word64OfBytesLE (AtomSep.Pure.readSlice bs120 0 8) 0)
    (hsp : rbA.sp = spF) (hx19 : rbA.x19 = storesPtr) (hx20 : rbA.x20 = sretPtr)
    (hx21 : rbA.x21 = BitVec.ofNat 64 lCap) (hx26 : rbA.x26 = spF + 0x4d0#64) (hx28 : rbA.x28 = lPtr) :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x0d24#64) (pl.atomAddr cliRunAtom.id + 0x0d88#64)
      (CodeAtomLoaded cliRunAtom pl ∗ regsOwn rbA ∗ StackBelow spF remCap ∗
        SmScratch460 spF bs120 ∗ ptsToUninit (spF + 0x4d0#64) 120)
      (∃ₛ rbC : MachineRegs,
        ⌜rbC.x8 = spF + 0x320#64 ∧ rbC.x0 = spF + 0x4d0#64 ∧ rbC.x1 = spF + 0x220#64 ∧
          rbC.x2 = spF + 0x260#64 ∧ rbC.x3 = storesPtr + 240#64 ∧
          rbC.x4 = pl.atomAddr sessionStoreVtAtom.id ∧ rbC.x5 = storesPtr ∧
          rbC.x6 = pl.atomAddr identityStoreVtAtom.id ∧ rbC.sp = spF⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rbC ∗ StackBelow spF remCap ∗
        SmScratch460 spF bs120 ∗ ptsTo (spF + 0x4d0#64) .full bs120) := by
  unfold ReachesAt; dsimp only [SmScratch460]
  have hrbA : rbA = { rbA with x8 := word64OfBytesLE (AtomSep.Pure.readSlice bs120 0 8) 0,
                               sp := spF, x19 := storesPtr, x20 := sretPtr,
                               x21 := BitVec.ofNat 64 lCap, x26 := spF + 0x4d0#64, x28 := lPtr } := by
    cases rbA; dsimp only at hx8 hsp hx19 hx20 hx21 hx26 hx28
    rw [hx8, hsp, hx19, hx20, hx21, hx26, hx28]
  rw [hrbA, ptsToUninit_add (addr := spF + 0x4d0#64) (m := 8) (n := 112) (by decide),
      ptsToUninit_add (m := 16) (n := 96) (by decide), ptsToUninit_add (m := 16) (n := 80) (by decide),
      ptsToUninit_add (m := 16) (n := 64) (by decide), ptsToUninit_add (m := 16) (n := 48) (by decide),
      ptsToUninit_add (m := 16) (n := 32) (by decide), ptsToUninit_add (m := 16) (n := 16) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x0d88
  have hjoin := join_copied_120 h4d0_120 hbs120
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hjoin
  refine Reaches.mono_pre (P' := ptsTo (spF + 0x4d0#64) .full bs120 ∗ _)
    (by rw [← hjoin]; dsimp (config := { failIfUnchanged := false }) only [ptsToU64, ptsToU128];
        sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rbC; sym_pack_post [rbC]

/-! ## 3. Straight-Line Whisper-`recv` Dispatch (`+0x01f8 → +0x0d88 → SIGABRT`) -/

set_option maxHeartbeats 500000 in
private theorem bug37_run_dispatch_01f8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortEnv : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (deps : Bug37RunDeps onExit pl ctx m pops sops abortEnv)
    (rb : MachineRegs) (spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr : BitVec 64)
    (lCap : Nat) (qTail : BitVec 128) (padMe7 : List (BitVec 8))
    (dqIn dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (st : StoresState) (body tape : List (BitVec 8)) (sm : SignalMessage)
    (paCur saCur remCap : Nat)
    (hpl : CliAllPlacement pl)
    (hspF_nz : spF ≠ 0#64) (hspF_al : spF.toNat % 16 = 0) (hspF_bnd : spF.toNat + 10736 ≤ 2 ^ 64)
    (_hstores_nz : storesPtr ≠ 0#64) (_hstores_al : storesPtr.toNat % 8 = 0)
    (_hstores : storesPtr.toNat + 320 ≤ 2 ^ 64)
    (hin_bnd : inputPtr.toNat + (2#8 :: body).length ≤ 2 ^ 64)
    (hin_lt : (2#8 :: body).length < 2 ^ 30) (hbody_cap : body.length ≤ 2097152)
    (hpadMe7 : padMe7.length = 7) (hl_le : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63)
    (hl_ne : lPtr ≠ 0#64) (hl_bnd : lPtr.toNat + lCap ≤ 2 ^ 64)
    (hqTail : leBytes128 qTail = leBytes64 (BitVec.ofNat 64 lName.length) ++ (lDev :: padMe7))
    (hstack : pops.callStack + bug37DecStack m.mallocStackNeed m.freeStackNeed pops sops ≤ remCap)
    (htry : SignalMessage.tryFrom protoSignalCodec body = .ok sm)
    (hdec_dom : Bug37DecryptDom pops sops entries sm rName rDev lName st.sessions)
    (hpa_in : pops.tryFromPhys + bug37DecPhys pops sops ≤ paCur)
    (hsa_in : pops.tryFromSlots + bug37DecSlots pops sops ≤ saCur)
    (hsp : rb.sp = spF) (hx19 : rb.x19 = storesPtr) (hx20 : rb.x20 = sretPtr)
    (hx21 : rb.x21 = BitVec.ofNat 64 lCap) (hx23 : rb.x23 = inputPtr)
    (hx24 : rb.x24 = BitVec.ofNat 64 (2#8 :: body).length) (hx25 : rb.x25 = callPtr)
    (hx28 : rb.x28 = lPtr) :
    Reaches onExit ((shiftAtomPl pl cliRunAtom.id cliRunSub0000Atom.id 0x0000).atomAddr cliRunSub0000Atom.id + 0x01f8#64)
      (ctx ∗ CodeAtomLoaded cliRunSub0000Atom (shiftAtomPl pl cliRunAtom.id cliRunSub0000Atom.id 0x0000) ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToU128 (spF + 0x1d0#64) .full qTail ∗
        ptsToUninit (spF + 0x1e0#64) (10736 - 0x1e0) ∗
        ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
        CliCallOwn m.Block callPtr .full (.recv rName rDev) ∗
        StoresOwn pl m.Block storesPtr .full st ∗ ptsTo inputPtr dqIn (2#8 :: body) ∗
        CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗
        openatCap ∗ fsEntries .full entries ∗ m.Heap paCur saCur ∗ abortEnv)
      post := by
  have hrb : rb = { rb with sp := spF, x19 := storesPtr, x20 := sretPtr, x21 := BitVec.ofNat 64 lCap,
                            x23 := inputPtr, x24 := BitVec.ofNat 64 (2#8 :: body).length,
                            x25 := callPtr, x28 := lPtr } := by
    cases rb; dsimp only at *; rw [hsp, hx19, hx20, hx21, hx23, hx24, hx25, hx28]
  rw [hrb]
  rcases sp_off_props 0x220 32 hspF_nz hspF_al hspF_bnd (by decide) (by decide) (by decide) with ⟨h220_nz, h220_al, h220_bnd⟩
  rcases sp_off_props 0x260 32 hspF_nz hspF_al hspF_bnd (by decide) (by decide) (by decide) with ⟨h260_nz, h260_al, h260_bnd⟩
  rcases sp_off_props 0x320 48 hspF_nz hspF_al hspF_bnd (by decide) (by decide) (by decide) with ⟨_, h320_al, h320_bnd⟩
  rcases sp_off_props 0x4d0 120 hspF_nz hspF_al hspF_bnd (by decide) (by decide) (by decide) with ⟨h4d0_nz, h4d0_al, h4d0_120⟩
  have hbody_lt32 : body.length < 2 ^ 32 := by clear * - hin_lt; simp only [List.length_cons] at hin_lt; omega
  have hbody_bnd : (inputPtr + 1#64).toNat + body.length ≤ 2 ^ 64 := by
    clear * - hin_bnd; simp only [List.length_cons] at hin_bnd; bv_omega
  have hlen_ne : BitVec.ofNat 64 (2#8 :: body).length ≠ 0#64 := by
    simp only [List.length_cons] at hin_lt ⊢; clear * - hin_lt; bv_omega
  have hsub1 : BitVec.ofNat 64 (body.length + 1) - 1#64 = BitVec.ofNat 64 body.length := by
    clear * - hbody_lt32; bv_omega
  have hpa_tf : pops.tryFromPhys ≤ paCur := by clear * - hpa_in; omega
  have hsa_tf : pops.tryFromSlots ≤ saCur := by clear * - hsa_in; omega
  have hstk_tf : pops.callStack ≤ remCap := by clear * - hstack; omega
  have hstk_dec : bug37DecStack m.mallocStackNeed m.freeStackNeed pops sops ≤ remCap := by
    clear * - hstack; omega
  have v07ec := hpl.hrm.no_veneers cliRunAtom.id 0x07ec
  have v0d88 := hpl.hrm.no_veneers cliRunAtom.id 0x0d88
  dsimp only [CliCallOwn]; sym_open_inv as ⟨tail16, hcall56, htail16⟩
  simp only [show speTagBaseWord + 3#64 = 0x8000000000000003#64 from rfl]
  sym_steps to 0x0218; sym_branch _hgt
  refine reaches_exit_cliRunSub_bv cliRunSub0000Atom 0x0000 0x04b0#64 0x04b0#64 rfl
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_enter_cliRunSub cliRunSub04b0Atom 0x04b0 0x000 cliRunSub04b0Atom_ok (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x004; sym_branch _hne
  refine reaches_exit_cliRunSub_bv cliRunSub04b0Atom 0x04b0 0x2f4#64 0x07a4#64 rfl
    (by sep_frame; exact Entails.rfl) ?_
  rw [show (0x8000000000000003#64 : BitVec 64) = speTagBaseWord + 3#64 from rfl]
  sep_rw [repack_call_recv m.Block hcall56 htail16]
  sep_rw [carve_recv_whisper_frame spF]
  sym_bind_regs rbD
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (run_recv_whisper_setup_07a4_at m.Block rbD spF sretPtr callPtr storesPtr inputPtr lPtr
      lCap (2#8 :: body).length remCap qTail rName rDev hspF_al h220_bnd hl63
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) ?_
  sym_open_inv as ⟨rbS, hspS, hx19S, hx20S, hx21S, hx23S, hx24S, hx26S, hx27S, hx28S⟩
  have hrbS : rbS = { rbS with sp := spF, x19 := storesPtr, x20 := sretPtr, x21 := BitVec.ofNat 64 lCap,
                               x23 := inputPtr, x24 := BitVec.ofNat 64 (2#8 :: body).length,
                               x26 := spF + 0x4d0#64, x27 := spF + 0x1750#64, x28 := lPtr } := by
    cases rbS; dsimp only at *; rw [hspS, hx19S, hx20S, hx21S, hx23S, hx24S, hx26S, hx27S, hx28S]
  rw [hrbS]
  have hin_split : ptsTo inputPtr dqIn (2#8 :: body) =
      (ptsTo inputPtr dqIn [2#8] ∗ ptsTo (inputPtr + 1#64) dqIn body) := by
    simpa using ptsTo_append (addr := inputPtr) (dq := dqIn) (bs1 := [2#8]) (bs2 := body)
      (by clear * - hbody_lt32; simp; omega)
  sym_branch hcbz
  · exfalso; exact hlen_ne (beq_iff_eq.mp hcbz)
  · rw [hin_split]; simp only [List.length_cons]
    sym_steps to 0x07ec; rw [hsub1]
    sym_call (deps.signal_msg_try_from_ok (spF + 0x4d0#64) (inputPtr + 1#64) dqIn body paCur saCur)
    sym_bind_regs rbT; sym_open_inv as ⟨paT, saT, hpaT, hsaT⟩
    rw [htry]; dsimp only
    sep_rw [smOwn_detach m.Block (spF + 0x4d0#64) sm sm.addresses]
    sym_open_inv as ⟨pqCap, bs120, _, hbs120, hpq63, hw0_pq⟩
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
      (run_reloc_sm_a_07f0_at rbT spF storesPtr sretPtr lPtr lCap pqCap remCap bs120
        hspF_al hbs120 hpq63 hw0_pq rfl rfl rfl rfl rfl rfl) ?_
    sym_open_inv as ⟨rbA, hx8A, hspA, hx19A, hx20A, hx21A, hx26A, hx28A⟩
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
      (run_reloc_sm_b_0d24_at rbA spF storesPtr sretPtr lPtr lCap remCap bs120
        hspF_al h4d0_120 hbs120 hx8A hspA hx19A hx20A hx21A hx26A hx28A) ?_
    sym_open_inv as ⟨rbC, hx8C, hx0C, hx1C, hx2C, hx3C, hx4C, hx5C, hx6C, hspC⟩
    sep_rw [smOwn_reattach m.Block (dst := spF + 0x4d0#64) (sm := sm) (addrs := sm.addresses)
      (bs120 := bs120) h4d0_120]
    have hrbC : rbC = { rbC with
        x8 := spF + 0x320#64, x0 := spF + 0x4d0#64, x1 := spF + 0x220#64,
        x2 := spF + 0x260#64, x3 := storesPtr + 240#64,
        x4 := pl.atomAddr sessionStoreVtAtom.id, x5 := storesPtr,
        x6 := pl.atomAddr identityStoreVtAtom.id, sp := spF } := by
      cases rbC; dsimp only at hx8C hx0C hx1C hx2C hx3C hx4C hx5C hx6C hspC
      rw [hx8C, hx0C, hx1C, hx2C, hx3C, hx4C, hx5C, hx6C, hspC]
    rw [hrbC]
    have hbor_me := cliAddr_borrow_half m.Block (ptr := spF + 0x260#64) (lPtr := lPtr)
      (lCap := lCap) (qTail := qTail) (lName := lName) (lDev := lDev) (pad7 := padMe7)
      h260_bnd hpadMe7 hl_le hl63 hl_ne hl_bnd hqTail
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hbor_me; sep_rw [hbor_me]
    sep_rw [storesOwn_split3 pl m.Block storesPtr st]
    have hpa_dec : bug37DecPhys pops sops ≤ paT := by clear * - hpa_in hpaT; omega
    have hsa_dec : bug37DecSlots pops sops ≤ saT := by clear * - hsa_in hsaT; omega
    sym_call (deps.decrypt_signal_ok (spF + 0x320#64) (spF + 0x4d0#64) (spF + 0x220#64)
      (spF + 0x260#64) (storesPtr + 240#64) storesPtr .full .full (.own AtomSep.Qp.half)
      entries sm sm.addresses rName rDev lName lDev st.sessions paT saT)
    exact Reaches.assert_pure (φ := False) (by sep_cancel) False.elim

/-! ## 4. Top-Level `libsignal_cli::run` Contract (`bug37_cli_run_ok`) -/

set_option maxHeartbeats 500000 in
/-- Headline `AbiCallOk` contract for `libsignal_cli::run` (`cliRunAtom`) on `Bug37RunDom`,
ready to plug directly into stock `MainExec.cli_exec_main_ok`. -/
theorem bug37_cli_run_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortEnv : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (deps : Bug37RunDeps onExit pl ctx m pops sops abortEnv)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (sretPtr callPtr storesPtr inputPtr nextPtr : BitVec 64)
    (dqIn dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (call : CliCallVal) (st : StoresState) (input tape : List (BitVec 8))
    (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr cliRunAtom.id) ctx
      (cliRunSpec m (BoundedRunDom (Bug37RunDom pops sops)) bug37RunEval
        (bug37RunPhys pops sops) (bug37RunSlots pops sops) (bug37RunStack m pops sops) abortEnv
        sretPtr callPtr storesPtr inputPtr nextPtr dqIn dqFs dqTape
        entries call st input tape physAvail slotsAvail) := by
  have hcode := hrm_to_cli_run hctx
  have vSub := shiftAtomPl_no_veneers (parentId := cliRunAtom.id) (subId := cliRunSub0000Atom.id)
    (startOff := 0x0000) hpl.hrm.no_veneers
  have v05c := vSub cliRunSub0000Atom.id 0x005c; have v084 := vSub cliRunSub0000Atom.id 0x0084
  have v1c8 := vSub cliRunSub0000Atom.id 0x01c8; have v1f4 := vSub cliRunSub0000Atom.id 0x01f4
  have h54_eq : (shiftAtomPl pl cliRunAtom.id cliRunSub0000Atom.id 0x0000).atomAddr
      lanon_003f00a79e91920624d59726495b7b90_54Atom.id =
      pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id :=
    shiftAtomPl_atomAddr_ne pl cliRunAtom.id cliRunSub0000Atom.id
      lanon_003f00a79e91920624d59726495b7b90_54Atom.id 0x0000
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [cliRunSpec, bug37RunEval, HrmEval.isPanic]
  simp only [↓reduceIte]
  sym_open_inv as ⟨hx0, hx1, hx2, hx3, hx4, _, _, _, _, _, _, hstores_nz, hstores_al, hstores,
    hin_bnd, hin_lt, hdqFs, hdom_b, hphys_req, hslots_req⟩
  have hdq_full : dqFs = .full := hdqFs trivial
  subst hdq_full
  rcases hdom_b with ⟨_, hvr_id, rName, rDev, lName, lDev, addrBs, body, sm,
    rfl, rfl, hbody_cap, hdg, hutf, haddr, htry, hdec_dom⟩
  set remCap := bug37RunStack m pops sops - 10832
  have hrem_lb : 16384 + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed +
      pops.callStack + bug37DecStack m.mallocStackNeed m.freeStackNeed pops sops ≤ remCap := by
    dsimp only [remCap, bug37RunStack]; omega
  have hstk_free : 32 + m.freeStackNeed ≤ remCap := by clear * - hrem_lb; omega
  have hstk_ca : 1200 + m.mallocStackNeed ≤ remCap := by clear * - hrem_lb; omega
  have hstk_eq : bug37RunStack m pops sops = (remCap + 10736) + 96 := by
    dsimp only [remCap, bug37RunStack]; omega
  rw [hstk_eq, show pl.atomAddr cliRunAtom.id = pl.atomAddr cliRunAtom.id + 0#64 from (BitVec.add_zero _).symm]
  refine Reaches.mono_pre (Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ctx ∗ _)
    (sepConj_mono_left _ (pers_pair Entails.rfl hcode))) ?_
  refine reaches_enter_cliRunSub cliRunSub0000Atom 0x0000 0x000 cliRunSub0000Atom_ok (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  have hrb0 : rb0 = { rb0 with x0 := sretPtr, x1 := callPtr, x2 := storesPtr, x3 := inputPtr,
                               x4 := BitVec.ofNat 64 (2#8 :: body).length } := by
    cases rb0; dsimp only at *; rw [hx0, hx1, hx2, hx3, hx4]
  sep_rw [Entails.of_eq (congrArg regsOwn hrb0)]
  have hstk_split : (remCap + 10736) + 96 = 96 + (4096 + (4096 + (2544 + remCap))) := by
    generalize (remCap : Nat) = rc; clear * -; omega
  sep_rw [Entails.of_eq (congrArg (StackBelow rb0.sp) hstk_split)]
  sym_stack_alloc 96; have hsp96 : 96 ≤ rb0.sp.toNat := by omega
  sym_steps to 0x001c
  sep_rw [show (ptsTo (rb0.sp - 96#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
    ptsTo ((rb0.sp - 96#64) + 16#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
    ptsTo ((rb0.sp - 96#64) + 32#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
    ptsTo ((rb0.sp - 96#64) + 48#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
    ptsTo ((rb0.sp - 96#64) + 64#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
    ptsTo ((rb0.sp - 96#64) + 80#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)) ⊢
    RunSavedRegs (rb0.sp - 96#64) rb0 from Entails.rfl]
  sym_stack_alloc 4096; have ha1 : 4096 ≤ (rb0.sp - 96#64).toNat := by omega
  sym_steps to 0x0024
  refine reaches_forget_ptsTo ((rb0.sp - 96#64) - 4096#64) 8 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_merge_uninit ((rb0.sp - 96#64) - 4096#64) 8 4088 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  sym_stack_alloc 4096; have ha2 : 4096 ≤ ((rb0.sp - 96#64) - 4096#64).toNat := by omega
  sym_steps to 0x002c
  refine reaches_forget_ptsTo (((rb0.sp - 96#64) - 4096#64) - 4096#64) 8
    (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_merge_uninit (((rb0.sp - 96#64) - 4096#64) - 4096#64) 8 4088 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (((rb0.sp - 96#64) - 4096#64) - 4096#64) 4096 4096 (by decide)
    (by rw [show (((rb0.sp - 96#64) - 4096#64) - 4096#64) + 4096#64 = (rb0.sp - 96#64) - 4096#64 by bv_omega];
        sep_frame; exact Entails.rfl) ?_
  sym_stack_alloc 2544; have ha3 : 2544 ≤ (((rb0.sp - 96#64) - 4096#64) - 4096#64).toNat := by omega
  sym_step
  set spF := (rb0.sp - 96#64) - 10736#64
  have hspF_eq : (((rb0.sp - 96#64) - 4096#64) - 4096#64) - 2544#64 = spF := by dsimp only [spF]; bv_omega
  have hstk_cap : 96 + (4096 + (4096 + (2544 + remCap))) - 96 - 4096 - 4096 - 2544 = remCap := by
    generalize (remCap : Nat) = rc; clear * -; omega
  rw [hspF_eq, hstk_cap]
  refine reaches_merge_uninit spF 2544 8192 (by decide)
    (by rw [show spF + 2544#64 = ((rb0.sp - 96#64) - 4096#64) - 4096#64 by dsimp only [spF]; bv_omega];
        sep_frame; exact Entails.rfl) ?_
  dsimp only [Nat.reduceAdd]
  apply Reaches.assert_pure (φ := remCap ≤ spF.toNat) (by dsimp only [StackBelow]; sep_frame)
  intro hspF_rem
  have hsp10736 : 10736 ≤ (rb0.sp - 96#64).toNat := by clear * - ha1 ha2 ha3; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; clear * - hsp0 hsp96 hsp10736; bv_omega
  have hspF_bnd : spF.toNat + 10736 ≤ 2 ^ 64 := by dsimp only [spF]; clear * - hsp10736; bv_omega
  have hspF_nz : spF ≠ 0#64 := fun h0 => by
    rw [h0] at hspF_rem; clear * - hspF_rem hrem_lb; simp at hspF_rem; omega
  rcases sp_off_props 0x4d0 48 hspF_nz hspF_al hspF_bnd (by decide) (by decide) (by decide) with ⟨h4d0_nz, h4d0_al, h4d0_bnd⟩
  rcases sp_off_props 0x1750 32 hspF_nz hspF_al hspF_bnd (by decide) (by decide) (by decide) with ⟨_, _, h1750_bnd⟩
  have hro54 := extract_ro_pts_bnd (hrm_ro_54 hctx)
  refine Reaches.mono_pre (Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ctx ∗ _)
    (sepConj_mono_left _ (pers_pair Entails.rfl hro54))) ?_
  sym_open_inv as ⟨h54_bnd⟩
  rw [show lanon_003f00a79e91920624d59726495b7b90_54Atom.bytes = addressFileBytes from rfl] at h54_bnd ⊢
  rw [ptsToUninit_add (addr := spF) (m := 0x4d0) (n := 10736 - 0x4d0) (by decide),
      ptsToUninit_add (addr := spF + 0x4d0#64) (m := 48) (n := 10736 - 0x500) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x005c
  refine reaches_forget_ptsTo spF 8 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_merge_uninit spF 8 (0x4d0 - 8) (by decide) (by sep_frame; exact Entails.rfl) ?_
  dsimp only [Nat.reduceAdd, StoresOwn]; sym_open_inv as ⟨_⟩
  rw [dirOwn_to_drop m.Block storesPtr 1#64 0 .full st.identityOwn,
      ← emp_sepConj (LibsignalBinary.Proofs.Cli.StoresDrop1.DirOwn m.Block storesPtr 1#64 0 .full st.identityOwn),
      ← ptsTo_nil 1#64 .discarded]
  have hpure_path : (1#64 : BitVec 64).toNat + ([] : List (BitVec 8)).length ≤ 2 ^ 64 := by decide
  have hpure_dg : DIR_GET_PHYS ≤ physAvail ∧ DIR_GET_SLOTS ≤ slotsAvail := by
    dsimp only [bug37RunPhys, bug37RunSlots] at hphys_req hslots_req; omega
  have hstk_dg : (dirGetSpec m (spF + 0x4d0#64) storesPtr 1#64
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id) .full .discarded .discarded
      .full entries [] st.identityOwn addressFileBytes physAvail slotsAvail).stackNeed ≤ remCap := by
    dsimp only [dirGetSpec]; clear * - hrem_lb
    generalize (remCap : Nat) = rc at hrem_lb ⊢; simp only [Nat.max_def]; split_ifs <;> omega
  simp only [h54_eq]
  sym_call (liftRunAtomOk cliRunSub0000Atom 0x0000
    (deps.dir_get_ok (spF + 0x4d0#64) storesPtr 1#64
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id)
      .full .discarded .discarded .full entries [] st.identityOwn addressFileBytes physAvail slotsAvail))
  rw [ptsTo_nil 1#64 .discarded, ← dirOwn_to_drop m.Block storesPtr 1#64 0 .full st.identityOwn]
  refine reaches_drop_ro
    (ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id) .discarded addressFileBytes)
    (by sep_frame; exact Entails.rfl) ?_
  have hfold_st : (DirOwn m.Block storesPtr 1#64 0 .full st.identityOwn ∗
      DirOwn m.Block (storesPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full st.identityPeers ∗
      DirOwn m.Block (storesPtr + 80#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 .full st.signed ∗
      DirOwn m.Block (storesPtr + 120#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full st.kyberOneTime ∗
      DirOwn m.Block (storesPtr + 160#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full st.kyberLastResort ∗
      DirOwn m.Block (storesPtr + 200#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full st.oneTime ∗
      DirOwn m.Block (storesPtr + 240#64) (pl.atomAddr cst8Atom.id) 8 .full st.sessions ∗
      DirOwn m.Block (storesPtr + 280#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6 .full st.pubDir) ⊢
      StoresOwn pl m.Block storesPtr .full st := pure_sepConj_intro_left hstores (by sep_cancel)
  sep_rw [hfold_st]
  set pa1 := physAvail - DIR_GET_PHYS; set sa1 := slotsAvail - DIR_GET_SLOTS
  rw [hdg]; dsimp only [ResultNeg2AnyErrOwn]; sym_open_inv as ⟨tail16, _, _, htail16⟩
  sep_rw [rustVecU8Own_open_slice m.Block ((spF + 0x4d0#64) + 8#64) .full addrBs]
  sym_open_inv as ⟨aCap, aPtr, _, ha_le, ha63, ha_ne, ha_bnd, ha_sl_bnd⟩
  have ha64 : aCap < 2 ^ 64 := Nat.lt_trans ha63 (by decide)
  simp only [BitVec.add_assoc, BitVec.reduceAdd, show resultOkNeg2Word = 0xfffffffffffffffe#64 from rfl]
  sym_steps to 0x0074; sym_branch _hbr_ok; sym_steps to 0x0084
  refine reaches_forget_u64 (spF + 0x4d0#64) 0xfffffffffffffffe#64 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64_3 (spF + 0x4d8#64) (BitVec.ofNat 64 aCap) aPtr (BitVec.ofNat 64 addrBs.length)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (spF + 0x4f0#64) 16 (by sep_frame; exact Entails.rfl) htail16 ?_
  refine reaches_merge_uninit (spF + 0x4d0#64) 8 24 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  rw [ptsToUninit_add (addr := spF + 0x4d0#64) (m := 24) (n := 8) (by decide)]
  refine reaches_merge_uninit ((spF + 0x4d0#64) + 24#64) 8 16 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_call (liftRunSymOk cliRunSub0000Atom 0x0000
    (from_utf8_sym_ok aPtr (spF + 0x4d0#64) .full addrBs hpl.hrm.runtime hrt))
  rw [hutf]; dsimp only [FromUtf8ResultOwn]
  rw [ptsToU64_eq_u32_pair (spF + 0x4d0#64) .full 0#64]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, show (0#64 : BitVec 64).truncate 32 = 0#32 from rfl]
  sym_steps to 0x008c; sym_branch _htbz
  refine reaches_forget_u32 (spF + 0x4d0#64) 0#32 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u32 (spF + 0x4d4#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64_2 (spF + 0x4d8#64) aPtr (BitVec.ofNat 64 addrBs.length)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x4d0#64) 4 4 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x4d0#64) 8 16 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x4d0#64) 24 24 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x4d0#64) 48 (10736 - 0x500) (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x4d0 (10736 - 0x4d0) (by decide) (by sep_frame; exact Entails.rfl) ?_
  rw [ptsToUninit_add (addr := spF) (m := 0x1750) (n := 10736 - 0x1750) (by decide),
      ptsToUninit_add (addr := spF + 0x1750#64) (m := 32) (n := 10736 - 0x1770) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x01c8; try dsimp only [Nat.reduceAdd]
  have hal_p := optAllocPhysCost_le_bound (cliAddressAllocLen_le_40 addrBs)
  have hal_s := optAllocSlotsCost_le_32 (cliAddressAllocLen addrBs)
  have hpa_ca : optAllocPhysCost (cliAddressAllocLen addrBs) ≤ pa1 := by
    dsimp only [pa1, bug37RunPhys] at hphys_req ⊢; omega
  have hsa_ca : optAllocSlotsCost (cliAddressAllocLen addrBs) ≤ sa1 := by
    dsimp only [sa1, bug37RunSlots] at hslots_req ⊢; omega
  have hpure_ca : addrBs.length < 2 ^ 63 ∧ (spF + 0x1750#64).toNat + 32 ≤ 2 ^ 64 ∧
      aPtr.toNat + addrBs.length ≤ 2 ^ 64 ∧
      optAllocPhysCost (cliAddressAllocLen addrBs) ≤ pa1 ∧
      optAllocSlotsCost (cliAddressAllocLen addrBs) ≤ sa1 :=
    ⟨Nat.lt_of_le_of_lt ha_le ha63, h1750_bnd, ha_sl_bnd, hpa_ca, hsa_ca⟩
  sym_call (liftRunAtomOk cliRunSub0000Atom 0x0000
    (deps.cli_address_ok (spF + 0x1750#64) aPtr .full addrBs pa1 sa1))
  set pa2 := pa1 - optAllocPhysCost (cliAddressAllocLen addrBs)
  set sa2 := sa1 - optAllocSlotsCost (cliAddressAllocLen addrBs)
  have hpa2 : pops.tryFromPhys + bug37DecPhys pops sops ≤ pa2 := by
    dsimp only [pa2, pa1, bug37RunPhys] at hphys_req ⊢; omega
  have hsa2 : pops.tryFromSlots + bug37DecSlots pops sops ≤ sa2 := by
    dsimp only [sa2, sa1, bug37RunSlots] at hslots_req ⊢; omega
  refine reaches_vecTail_to_raw m.Block aCap aPtr addrBs ha_le ha_ne ha_bnd
    (by sep_frame; exact Entails.rfl) ?_
  rw [haddr]; dsimp only [CliOptAddressOwn, CliAddressOwn]; sym_open_inv as ⟨padMe7, _, hpadMe7⟩
  sep_rw [rustVecU8Own_open_slice m.Block (spF + 0x1750#64) .full lName]
  sym_open_inv as ⟨lCap, lPtr, _, hl_le, hl63, hl_ne, hl_bnd, _⟩
  have hl16 : (leBytes64 (BitVec.ofNat 64 lName.length) ++ (lDev :: padMe7)).length = 16 := by
    simp [hpadMe7]
  have hqTail : leBytes128 (word128OfBytesLE
      (leBytes64 (BitVec.ofNat 64 lName.length) ++ (lDev :: padMe7)) 0) =
      leBytes64 (BitVec.ofNat 64 lName.length) ++ (lDev :: padMe7) := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by rw [Nat.zero_add, hl16]),
        List.drop_zero, List.take_of_length_le (Nat.le_of_eq hl16)]
  generalize word128OfBytesLE (leBytes64 (BitVec.ofNat 64 lName.length) ++ (lDev :: padMe7)) 0 = qTail at hqTail
  have h1760_eq : ptsToU64 ((spF + 0x1750#64) + 16#64) .full (BitVec.ofNat 64 lName.length) ∗
      ptsToU8 ((spF + 0x1750#64) + 24#64) .full lDev ∗ ptsTo ((spF + 0x1750#64) + 25#64) .full padMe7 =
      ptsTo (spF + 0x1760#64) .full (leBytes128 qTail) := by
    rw [hqTail]; dsimp only [ptsToU64, ptsToU8]
    have hcat : [lDev] ++ padMe7 = lDev :: padMe7 := rfl; symm
    rw [← hcat, ptsTo_append (addr := spF + 0x1760#64) (by simp [hpadMe7]),
        ptsTo_append (addr := (spF + 0x1760#64) + BitVec.ofNat 64 (leBytes64 (BitVec.ofNat 64 lName.length)).length)
          (by simp [hpadMe7])]
    simp only [AtomSep.length_leBytes64, List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [Entails.of_eq h1760_eq]
  rw [ptsToUninit_add (addr := spF) (m := 0x1d0) (n := 0x1750 - 0x1d0) (by decide),
      ptsToUninit_add (addr := spF + 0x1d0#64) (m := 16) (n := 0x1750 - 0x1e0) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps to 0x01d4; sym_branch hcmn_l
  · exfalso; have : BitVec.ofNat 64 lCap + 1#64 ≠ 0#64 := by bv_omega
    exact this (beq_iff_eq.mp hcmn_l)
  · sym_steps to 0x01e4
    refine reaches_forget_u64_2 (spF + 0x1750#64) (BitVec.ofNat 64 lCap) lPtr
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo (spF + 0x1760#64) 16 (by sep_frame; exact Entails.rfl)
      (AtomSep.length_leBytes128 qTail) ?_
    refine reaches_merge_uninit (spF + 0x1750#64) 16 16 (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x1750#64) 32 (10736 - 0x1770) (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x1e0#64) (0x1750 - 0x1e0) (10736 - 0x1750) (by decide)
      (by simp only [BitVec.add_assoc]; sep_frame; exact Entails.rfl) ?_
    sym_branch hcbzA
    · have ha0 : aCap = 0 := (ofNat64_eq_zero_iff ha64).mp hcbzA
      subst ha0; rw [rawHeapBuf_zero, emp_sepConj]; sym_bind_regs rbDisp
      exact Reaches.mono_pre (by dsimp only [ptsToU128]; sep_cancel)
        (bug37_run_dispatch_01f8 m pops sops deps rbDisp spF sretPtr callPtr storesPtr inputPtr
          nextPtr lPtr lCap qTail padMe7 dqIn dqTape entries rName rDev lName lDev st body tape sm
          pa2 sa2 remCap hpl hspF_nz hspF_al hspF_bnd hstores_nz hstores_al hstores
          hin_bnd hin_lt hbody_cap hpadMe7 hl_le hl63 hl_ne hl_bnd hqTail
          (by clear * - hrem_lb; omega) htry hdec_dom hpa2 hsa2
          rfl rfl rfl rfl rfl rfl rfl rfl)
    · have ha_nz : aCap ≠ 0 := fun h0 => by subst h0; simp at hcbzA
      refine reaches_raw_ne_zero m.Block aPtr ha_nz (by sep_frame; exact Entails.rfl) fun _ => ?_
      sym_steps to 0x01f4
      sym_call (liftRunSymOk cliRunSub0000Atom 0x0000
        (dealloc_no_refund_in_runtime_ctx m aPtr aCap pa2 sa2 hpl.storesDrop hrt hm))
      sym_bind_regs rbDisp
      exact Reaches.mono_pre (by dsimp only [ptsToU128]; sep_cancel)
        (bug37_run_dispatch_01f8 m pops sops deps rbDisp spF sretPtr callPtr storesPtr inputPtr
          nextPtr lPtr lCap qTail padMe7 dqIn dqTape entries rName rDev lName lDev st body tape sm
          pa2 sa2 remCap hpl hspF_nz hspF_al hspF_bnd hstores_nz hstores_al hstores
          hin_bnd hin_lt hbody_cap hpadMe7 hl_le hl63 hl_ne hl_bnd hqTail
          (by clear * - hrem_lb; omega) htry hdec_dom hpa2 hsa2
          rfl rfl rfl rfl rfl rfl rfl rfl)

end BugInjection.Proofs.Computational.NatTail.Bug37RunRecv
