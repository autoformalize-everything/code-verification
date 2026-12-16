/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Cli.HrmSpecs
public import LibsignalBinary.Proofs.Cli.MainRunDefs
public import LibsignalBinary.Proofs.Cli.MainExecMain4 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.Bug16.DecryptPrekey3
public import LibsignalBinary.Proofs.Runtime.Defs
import LibsignalBinary.Proofs.Runtime.Utf8Step
import LibsignalBinary.Proofs.Cli.ParseConcat2
import LibsignalBinary.Proofs.Cli.StoresDropRec
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.MainRunReloc2
import LibsignalBinary.Proofs.Cli.MainRunReloc3
import LibsignalBinary.Proofs.Cli.MainRunBundleLeaves
import LibsignalBinary.Proofs.Cli.MainRunEpilogue1
import LibsignalBinary.Proofs.Cli.MainRunInit1
import LibsignalBinary.Proofs.Cli.MainRunInit2
import LibsignalBinary.Proofs.Cli.MainRunInit5
import LibsignalBinary.Proofs.Cli.MainRun1
import LibsignalBinary.Proofs.Cli.MainRunRecv1
import LibsignalBinary.Proofs.Cli.MainExecParse2
import LibsignalBinary.Proofs.Cli.MainExecParse3
import LibsignalBinary.Proofs.Cli.MainExecParse
import LibsignalBinary.Proofs.Cli.MainExecCommit
import LibsignalBinary.Proofs.Cli.MainExecMain2

/-!
# `Bug16` `libsignal_cli::run` & `main` `Call::Recv` Dirty-Session Error Path

Verifies the end-to-end `Call::Recv(alice)` `3#8 :: body` execution through clean
`libsignal_cli::run` (`cliRunAtom`) and clean `main` (`mainAtom`) calling the mutated
`bug16DecryptPrekeyAtom`: `store_session` eagerly writes `sessions/<alice>` to disk
(`fsEntries .full dirtyEntries`), `decrypt_prekey` returns `Err` (`PollReadyVecResultOwn none`),
`libsignal_cli::run` drops the in-memory `Stores` and returns `Err`, and `main` exits with
code `1`, empty `stdout`, and `fsEntries .full dirtyEntries` still committed on disk.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.Bug16.MainRecv

open Arm64 ProofLib
open Arm64.Process (ProcessOutcome bytesOfString)
open AtomSep (SepProp SepPersistent CalleeSavedPreserved Dfrac Qp Entails AbiSpec AbiCallOk
  Reaches ReachesAt MachineRegs regsOwn StackBelow emp ptsTo ptsToU8 ptsToU64 ptsToU128
  ptsToUninit ptsTo_nil ptsTo_append ptsToUninit_add fdCredit fsEntries stdinStream stdoutStream
  cStringOfBytes emp_sepConj sepConj_emp sepConj_assoc sepConj_mono_left sepConj_mono_right
  sepConj_elim_left sepConj_elim_right pure_sepConj_elim_left pure_sepConj_intro_left sepExists_intro)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open CryptoVerification.SignalSession (PrintableAsciiArg ArgvFitsInitialStack)
open CryptoVerification.SignalSession.Cli.RunProofs.Pksm (pksmParse)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap stdioOpenTok utf8Validate FromUtf8ResultOwn fromUtf8Spec_frameX16 fromUtf8Spec_frameX30)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.Utf8Step (from_utf8_sym_ok)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord resultOkNeg2Word speTagBaseWord ProtoSessionData ProtoChainData)
open LibsignalBinary.Proofs.Cli.Coins (CoinsGlobalsOwn CoinsState)
open LibsignalBinary.Proofs.Cli.IoDefs (STDIN_CAP FILE_CAP IO_STEP_PHYS IO_STEP_SLOTS IO_CALL_PHYS IO_CALL_SLOTS RustVecU8Buf reaches_bupd_focus)
open LibsignalBinary.Proofs.Cli.ParseConcat2 (optAllocPhysCost optAllocSlotsCost)
open LibsignalBinary.Proofs.Cli.ParseAlloc (reaches_pure_4th)
open LibsignalBinary.Proofs.Cli.StoresDefs (DIR_GET_PHYS DIR_GET_SLOTS DirValidRead dirGetOpt dirGetSpec_frameX16 dirGetSpec_frameX30 sessionsDirBytes)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_in_runtime_ctx reaches_bind_framed ofNat64_eq_zero_iff)
open LibsignalBinary.Proofs.Cli.StoresDropRec (
  dropGluePreKeySignalMessageSpec_frameX16 dropGluePreKeySignalMessageSpec_frameX30
  cli_drop_glue_pre_key_signal_message_atom_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (shiftAtomPl shiftAtomPl_atomAddr_ne shiftAtomPl_no_veneers)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  addressTextBytes parseCliAddress CliAddressOwn CliOptAddressOwn DirOwn StoresOwn
  CliCallOwn CliRunResultOwn PreKeySignalMessageOwn PreKeySignalMessageOptOwn CliHwStorageInv)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (handshakeDecryptPrekeySym)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  sessionStoreVtAtom identityStoreVtAtom preKeyStoreVtAtom signedPreKeyStoreVtAtom kyberPreKeyStoreVtAtom)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (pksmTryFromSym)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (pksmTryFromSpec pksmTryFromSpec_frameX16 pksmTryFromSpec_frameX30)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.HrmSpecs (CliAllPlacement CliAllLoadedCtx cliAllLoadedCtx_to_storesDrop cliRunAtom)
open LibsignalBinary.Proofs.Cli.MainRunDefs (
  addressFileBytes optAllocSlotsCost_le_32 optAllocPhysCost_le_bound cliAddressSpec_frameX16
  cliAddressSpec_frameX30 CliMainRunLeafDeps VecU8Tail rustVecU8Own_open_slice)
open LibsignalBinary.Proofs.Cli.MainRunReloc2 (
  cliAddr_detach_qpair cliAddr_borrow_half reaches_cliAddr_unborrow_raw reaches_open_cliAddr_raw
  storesOwn_split7 storesOwn_unsplit7)
open LibsignalBinary.Proofs.Cli.MainRunReloc3 (leBytes64_readSlice0 ptsTo_join_slice64 ptsTo_join_slice128 pksmOwn_detach pksmOwn_reattach)
open LibsignalBinary.Proofs.Cli.MainRunBundleLeaves (aligned_off_props pers_pair reaches_drop_ro readSlice_leBytes64_pair)
open LibsignalBinary.Proofs.Cli.MainRunEpilogue1 (
  RunSimdSaved runSimdSaved_refl runSimdSaved_step RunSavedRegs AbiRetPost
  rawHeapBuf_zero reaches_raw_ne_zero reaches_vecTail_to_raw)
open LibsignalBinary.Proofs.Cli.MainRunInit1 (sp_off_props hrm_to_cli_run extract_ro_pts_bnd hrm_ro_54 liftRunSymOk liftRunAtomOk reaches_enter_cliRunSub)
open LibsignalBinary.Proofs.Cli.MainRunInit2 (ptsToU64_eq_u32_pair le128_w128_le128)
open LibsignalBinary.Proofs.Cli.MainRunInit5 (reaches_exit_cliRunSub_bv)
open LibsignalBinary.Proofs.Cli.MainRun1 (
  cliRunSub0000Atom cliRunSub0000Atom_ok cliRunSub04b0Atom cliRunSub04b0Atom_ok
  cliAddressAllocLen_le_40 run_finish_2c84 repack_call_recv)
open LibsignalBinary.Proofs.Cli.MainRunRecv1 (cliAddr_reattach_stp reaches_reclaim_call56 run_recv_post_decrypt_0d94_at)
open LibsignalBinary.Proofs.Cli.MainExecDefs (coinsPathBytes mainStackNeed MainCalleeDeps MainSimdPreserved)
open LibsignalBinary.Proofs.Cli.MainExecParse1 (CliArgvCstrsOwn)
open LibsignalBinary.Proofs.Cli.MainExecParse2 (mainSimdPreserved_step)
open LibsignalBinary.Proofs.Cli.MainExecParse3 (mainStackRem spF_props)
open LibsignalBinary.Proofs.Cli.MainExecParse7 (ValidCliArgv)
open LibsignalBinary.Proofs.Cli.MainExecParse (main_parse_valid_ok)
open LibsignalBinary.Proofs.Cli.MainExecCommit (reaches_inspect_any reaches_ent1)
open LibsignalBinary.Proofs.Cli.MainExecMain2a (reaches_perm main_run_err_at_b28)
open LibsignalBinary.Proofs.Cli.MainExecMain2 (spF_off_props)
open LibsignalBinary.Proofs.Cli.MainExecMain3 (validEffInput validWithinStdinCap validIsSend main_post_parse_to_7ac)
open LibsignalBinary.Proofs.Cli.MainExecMain4 (cliMainSym mainCalleeDeps_mono_ctx)
open LibsignalBinary.Generated.Cli (mainAtom cst8Atom lanon_003f00a79e91920624d59726495b7b90_54Atom)
open BugInjection.Proofs.Computational.Bug16.StoreSession (bug16WriteEntries)
open BugInjection.Proofs.Computational.Bug16.DecryptPrekey0 (bug16DecryptPrekeyAtom Bug16MdpDeps)
open BugInjection.Proofs.Computational.Bug16.DecryptPrekey3 (
  Bug16MdpWitnessHyps bug16MdpClosurePhys bug16MdpClosureSlots bug16MdpClosureStack
  bug16DecryptPrekeySpec bug16DecryptPrekeySpec_frameX16 bug16DecryptPrekeySpec_frameX30
  bug16_decrypt_prekey_ok)
open BugInjection.Proofs.Computational.Bug16.Kit (B16Wit ptsToUninit_split_segs b16_ext_dirOwn_eq bupd_u64 bupd_u32 bupd_u128 bupd_pts bupd_raw)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1 (regs_eq_of_fields)

attribute [local irreducible] CliHwStorageInv

attribute [local simp]
  dirGetSpec_frameX16 dirGetSpec_frameX30
  fromUtf8Spec_frameX16 fromUtf8Spec_frameX30
  cliAddressSpec_frameX16 cliAddressSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  pksmTryFromSpec_frameX16 pksmTryFromSpec_frameX30
  dropGluePreKeySignalMessageSpec_frameX16 dropGluePreKeySignalMessageSpec_frameX30
  bug16DecryptPrekeySpec_frameX16 bug16DecryptPrekeySpec_frameX30
  readSlice_leBytes64_pair le128_w128_le128

/-! ## 1. Slice, Frame-Merge, & `PreKeySignalMessage` Relocation Helpers -/

private theorem readSlice0_8_word64 {bs : List (BitVec 8)} (h8 : 8 ≤ bs.length) :
    word64OfBytesLE (AtomSep.Pure.readSlice bs 0 8) 0 = word64OfBytesLE bs 0 := by
  have h1 := leBytes64_readSlice0 (bs := bs) (off := 0) (by omega)
  have h2 := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 0) (by omega)
  simpa only [AtomSep.Pure.word64OfBytesLE_leBytes64] using
    congrArg (fun xs => word64OfBytesLE xs 0) (h1.trans h2.symm)

private theorem readSlice_drop (bs : List (BitVec 8)) (d k m : Nat) :
    AtomSep.Pure.readSlice (bs.drop d) k m = AtomSep.Pure.readSlice bs (d + k) m := by
  unfold AtomSep.Pure.readSlice; rw [List.drop_drop]

@[local simp] private theorem word128_readSlice_pair0 (a b : BitVec 128) :
    word128OfBytesLE (AtomSep.Pure.readSlice (leBytes128 a ++ leBytes128 b) 0 16) 0 = a := by
  have h : AtomSep.Pure.readSlice (leBytes128 a ++ leBytes128 b) 0 16 = leBytes128 a := by
    unfold AtomSep.Pure.readSlice; dsimp only [List.drop]
    exact List.take_left' (AtomSep.length_leBytes128 a)
  rw [h, AtomSep.Pure.word128OfBytesLE_leBytes128]

@[local simp] private theorem word128_readSlice_pair16 (a b : BitVec 128) :
    word128OfBytesLE (AtomSep.Pure.readSlice (leBytes128 a ++ leBytes128 b) 16 16) 0 = b := by
  have h : AtomSep.Pure.readSlice (leBytes128 a ++ leBytes128 b) 16 16 = leBytes128 b := by
    unfold AtomSep.Pure.readSlice
    rw [List.drop_left' (AtomSep.length_leBytes128 a),
      List.take_of_length_le (Nat.le_of_eq (AtomSep.length_leBytes128 b))]
  rw [h, AtomSep.Pure.word128OfBytesLE_leBytes128]

private def ReadSlice128s (dst : BitVec 64) (bs : List (BitVec 8)) (off : Nat) : Nat → SepProp
  | 0 => emp
  | n + 1 =>
    ptsToU128 (dst + BitVec.ofNat 64 off) .full
      (word128OfBytesLE (AtomSep.Pure.readSlice bs off 16) 0) ∗
    ReadSlice128s dst bs (off + 16) n

private theorem join_readSlice128s {dst : BitVec 64} {bs : List (BitVec 8)} :
    ∀ (n off : Nat), dst.toNat + (off + 16 * n) ≤ 2 ^ 64 → off + 16 * n ≤ bs.length →
      (ptsTo dst .full (bs.take off) ∗ ReadSlice128s dst bs off n) =
        ptsTo dst .full (bs.take (off + 16 * n))
  | 0, off, _, _ => by simp [ReadSlice128s, sepConj_emp]
  | n + 1, off, hdst, hlen => by
    dsimp only [ReadSlice128s]
    rw [← sepConj_assoc,
      ptsTo_join_slice128 (dst := dst) (bs := bs) (off := off) (by omega) (by omega),
      join_readSlice128s n (off + 16) (by omega) (by omega),
      show off + 16 + 16 * n = off + 16 * (n + 1) by omega]

private theorem ptsToU64_eq_take8 {dst : BitVec 64} {bs : List (BitVec 8)}
    (hdst : dst.toNat + 8 ≤ 2 ^ 64) (hlen : 8 ≤ bs.length) :
    ptsToU64 dst .full (word64OfBytesLE (AtomSep.Pure.readSlice bs 0 8) 0) =
      ptsTo dst .full (bs.take 8) := by
  simpa [ptsTo_nil, emp_sepConj] using
    ptsTo_join_slice64 (dst := dst) (bs := bs) (off := 0) hdst hlen

private theorem join_stackArgs_40 (spF a b c d e : BitVec 64) :
    (ptsTo spF .full (leBytes64 a) ∗ ptsTo (spF + 8#64) .full (leBytes64 b ++ leBytes64 c) ∗
      ptsTo (spF + 0x18#64) .full (leBytes64 d ++ leBytes64 e)) =
      ptsTo spF .full (leBytes64 a ++ leBytes64 b ++ leBytes64 c ++ leBytes64 d ++ leBytes64 e) := by
  symm
  rw [show leBytes64 a ++ leBytes64 b ++ leBytes64 c ++ leBytes64 d ++ leBytes64 e =
        leBytes64 a ++ ((leBytes64 b ++ leBytes64 c) ++ (leBytes64 d ++ leBytes64 e)) by simp [List.append_assoc],
    ptsTo_append (by simp), ptsTo_append (by simp)]
  simp only [AtomSep.length_leBytes64, List.length_append, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]

private abbrev rs128 (p : BitVec 64) (bs : List (BitVec 8)) (off : Nat) : SepProp :=
  ptsTo p .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs off 16) 0))

private abbrev ScratchSlots3e0 (spF : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  let tl := bs.drop 48
  rs128 (spF + 0x3e0#64) tl 80 ∗
  ptsTo (spF + 0x3f0#64) .full
    (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice tl 96 16) 0) ++
      leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice tl 112 16) 0)) ∗
  rs128 (spF + 0x410#64) tl 128 ∗ rs128 (spF + 0x420#64) tl 144 ∗
  rs128 (spF + 0x430#64) tl 160 ∗ rs128 (spF + 0x440#64) tl 176 ∗
  ptsTo (spF + 0x450#64) .full (leBytes64 (word64OfBytesLE (AtomSep.Pure.readSlice tl 192 8) 0)) ∗
  ptsToUninit (spF + 0x458#64) 8 ∗
  rs128 (spF + 0x460#64) tl 16 ∗ rs128 (spF + 0x470#64) tl 32 ∗
  rs128 (spF + 0x480#64) tl 48 ∗ rs128 (spF + 0x490#64) tl 64 ∗
  rs128 (spF + 0x4a0#64) bs 16 ∗ rs128 (spF + 0x4b0#64) bs 32 ∗
  rs128 (spF + 0x4c0#64) tl 0

private def RecvFrameGap (spF : BitVec 64) : SepProp :=
  ptsToUninit (spF + 40#64) (0x1d0 - 40) ∗ ptsToUninit (spF + 0x1e0#64) 0x28 ∗
  ptsToUninit (spF + 0x240#64) 0x20 ∗ ptsToUninit (spF + 0x280#64) 0x20 ∗
  ptsToUninit (spF + 0x2c8#64) 0x58 ∗ ptsToUninit (spF + 0x350#64) 0x30 ∗
  ptsToUninit (spF + 0x390#64) 0x50 ∗ ptsToUninit (spF + 0x628#64) 0x1128 ∗
  ptsToUninit (spF + 0x1838#64) 0xb78 ∗ ptsToUninit (spF + 0x23e0#64) 1552

private theorem carve_recv_frame (spF : BitVec 64) :
    (ptsToUninit spF 0x1d0 ∗ ptsToUninit (spF + 0x1e0#64) (10736 - 0x1e0)) ⊢
      ptsToUninit spF 40 ∗ ptsToUninit (spF + 0x208#64) 24 ∗ ptsToUninit (spF + 0x220#64) 32 ∗
      ptsToUninit (spF + 0x260#64) 8 ∗ ptsToUninit (spF + 0x268#64) 8 ∗
      ptsToUninit (spF + 0x270#64) 16 ∗ ptsToUninit (spF + 0x2a0#64) 40 ∗
      ptsToUninit (spF + 0x320#64) 48 ∗ ptsToUninit (spF + 0x380#64) 16 ∗
      ptsToUninit (spF + 0x3e0#64) 240 ∗ ptsToUninit (spF + 0x4d0#64) 344 ∗
      ptsToUninit (spF + 0x1750#64) 232 ∗ ptsToUninit (spF + 0x23b0#64) 48 ∗
      RecvFrameGap spF := by
  unfold RecvFrameGap
  have h1 := ptsToUninit_split_segs spF 0x1d0 [40, 0x1d0 - 40]
  have h2 := ptsToUninit_split_segs (spF + 0x1e0#64) (10736 - 0x1e0)
    [0x28, 24, 32, 0x20, 8, 8, 16, 0x20, 40, 0x58, 48, 0x30, 16, 0x50, 240, 344,
      0x1128, 232, 0xb78, 48, 1552]
  simp only [LibsignalBinary.Proofs.Common.AtomSepHoareBase.UninitSegments,
    BitVec.add_assoc, BitVec.reduceAdd] at h1 h2
  rw [h1, h2]; sep_perm

private theorem reaches_merge_recv_frame {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (spF : BitVec 64)
    (hperm : P ⊢ (ptsToUninit spF 40 ∗ ptsToUninit (spF + 0x1d0#64) 16 ∗
      ptsToUninit (spF + 0x208#64) 24 ∗ ptsToUninit (spF + 0x220#64) 32 ∗
      ptsToUninit (spF + 0x260#64) 32 ∗ ptsToUninit (spF + 0x2a0#64) 40 ∗
      ptsToUninit (spF + 0x320#64) 48 ∗ ptsToUninit (spF + 0x380#64) 16 ∗
      ptsToUninit (spF + 0x3e0#64) 240 ∗ ptsToUninit (spF + 0x4d0#64) 344 ∗
      ptsToUninit (spF + 0x1750#64) 232 ∗ ptsToUninit (spF + 0x23b0#64) 48 ∗
      RecvFrameGap spF) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit spF 10736 ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; dsimp only [RecvFrameGap]
  b16_merge_uninit spF, 10736, [40, 0x1d0 - 40, 16, 0x28, 24, 32, 0x20, 32, 0x20, 40, 0x58,
    48, 0x30, 16, 0x50, 240, 344, 0x1128, 232, 0xb78, 48, 1552]
  exact Reaches.mono_pre (by sep_perm) hk

/-- Callee-saved register invariant threaded across `cliRunAtom`'s `Call::Recv` blocks. -/
private abbrev RecvCoreRegs (rb0 rb : MachineRegs) (spF storesPtr sretPtr lPtr : BitVec 64)
    (lCap : Nat) : Prop :=
  rb.sp = spF ∧ rb.x19 = storesPtr ∧ rb.x20 = sretPtr ∧
  rb.x21 = BitVec.ofNat 64 lCap ∧ rb.x26 = spF + 0x4d0#64 ∧ rb.x28 = lPtr ∧
  RunSimdSaved rb0 rb

/-- Predicate asserting the five unchanged `B16Wit` directories start empty. -/
abbrev B16EmptyCh (w : B16Wit) : Prop :=
  w.chIdOwn = [] ∧ w.chIdPeers = [] ∧ w.chSpk = [] ∧ w.chOt = [] ∧ w.chLr = []

/-! ## 2. `cliRunAtom` `PreKeySignalMessage` Relocation (`+0x0994..+0x0b74`) -/

section CliRunReloc

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}

private theorem b16_reloc_pksm_ab_0994_at (rb0 rb : MachineRegs)
    (spF storesPtr sretPtr lPtr : BitVec 64) (lCap pqCap remCap : Nat) (bs248 : List (BitVec 8))
    (hsp_al : spF.toNat % 16 = 0) (h1770_bnd : (spF + 0x1770#64).toNat + 200 ≤ 2 ^ 64)
    (hbs248 : bs248.length = 248) (hpq63 : pqCap < 2 ^ 63)
    (hw0_pq : word64OfBytesLE bs248 0 = BitVec.ofNat 64 pqCap)
    (hcore : RecvCoreRegs rb0 rb spF storesPtr sretPtr lPtr lCap)
    (hx27 : rb.x27 = spF + 0x1750#64) :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x0994#64) (pl.atomAddr cliRunAtom.id + 0x0aa0#64)
      (CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x2a0#64) 40 ∗ ptsToUninit (spF + 0x3e0#64) 240 ∗
        ptsTo (spF + 0x4d0#64) .full bs248 ∗ ptsToUninit (spF + 0x1750#64) 232)
      (∃ₛ r2 : MachineRegs,
        ⌜r2.x8 = word64OfBytesLE (AtomSep.Pure.readSlice bs248 8 8) 0 ∧
          r2.x9 = word64OfBytesLE (AtomSep.Pure.readSlice bs248 0 8) 0 ∧
          RecvCoreRegs rb0 r2 spF storesPtr sretPtr lPtr lCap⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn r2 ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x2a0#64) 40 ∗ ScratchSlots3e0 spF bs248 ∗
        ptsToUninit (spF + 0x4d0#64) 248 ∗ ptsToUninit (spF + 0x1750#64) 232) := by
  unfold ReachesAt
  rcases hcore with ⟨hsp, hx19, hx20, hx21, hx26, hx28, hsimd⟩
  rw [regs_eq_of_fields rb
    { rb with
      sp := spF, x19 := storesPtr, x20 := sretPtr, x21 := BitVec.ofNat 64 lCap,
      x26 := spF + 0x4d0#64, x27 := spF + 0x1750#64, x28 := lPtr }
    (hsp := hsp) (h19 := hx19) (h20 := hx20) (h21 := hx21)
    (h26 := hx26) (h27 := hx27) (h28 := hx28)]
  have hw0 := (readSlice0_8_word64 (bs := bs248) (by clear * - hbs248; omega)).trans hw0_pq
  have hpq_ne_neg1 : BitVec.ofNat 64 pqCap + 1#64 ≠ 0#64 := by bv_omega
  b16_split_uninit (spF + 0x1750#64), 232, [16, 16, 8, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]
  b16_split_uninit (spF + 0x2a0#64), 40, [32, 8]
  b16_split_uninit (spF + 0x3e0#64), 240, [16, 32, 16, 16, 16, 16, 8, 8, 16, 16, 16, 16, 16, 16, 16]
  sym_steps to 0x09b4; sym_branch hb_err
  · exfalso; rw [hw0] at hb_err; exact hpq_ne_neg1 (beq_iff_eq.mp hb_err)
  · sym_steps to 0x0a24
    b16_forget [bupd_pts (spF + 0x4d0#64) hbs248, bupd_raw (spF + 0x2a0#64), bupd_raw (spF + 0x2c0#64)]
    b16_merge_uninit (spF + 0x2a0#64), 40, [32, 8]
    have htl : (bs248.drop 48).length = 200 := by simp [hbs248]
    have hjoin :
        (ptsToU64 (spF + 0x1770#64) .full (word64OfBytesLE (AtomSep.Pure.readSlice (bs248.drop 48) 0 8) 0) ∗
          ReadSlice128s (spF + 0x1770#64) (bs248.drop 48) 8 12) =
        ptsTo (spF + 0x1770#64) .full (bs248.drop 48) := by
      rw [ptsToU64_eq_take8 (by omega) (by omega), join_readSlice128s 12 8 (by omega) (by omega),
        List.take_of_length_le (by omega)]
    simp only [ReadSlice128s, readSlice_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd,
      sepConj_emp] at hjoin
    refine Reaches.mono_pre (P' := ptsTo (spF + 0x1770#64) .full (bs248.drop 48) ∗ _)
      (by rw [← hjoin]; dsimp (config := { failIfUnchanged := false }) only [ptsToU64, ptsToU128]
          sep_frame; exact Entails.rfl) ?_
    sym_steps to 0x0a9c; sym_branch
    b16_forget [bupd_raw (spF + 0x1750#64), bupd_raw (spF + 0x1760#64), bupd_pts (spF + 0x1770#64) htl]
    b16_merge_uninit (spF + 0x1750#64), 232, [16, 16, 200]
    sym_bind_regs r2; dsimp only [ScratchSlots3e0, rs128, RecvCoreRegs]; sym_pack_post [r2]

private theorem b16_reloc_pksm_c_0aa0_at (rb0 r2 : MachineRegs)
    (spF storesPtr sretPtr lPtr : BitVec 64) (lCap remCap : Nat) (bs248 : List (BitVec 8))
    (hsp_al : spF.toNat % 16 = 0) (h4d0_248 : (spF + 0x4d0#64).toNat + 248 ≤ 2 ^ 64)
    (hbs248 : bs248.length = 248)
    (hx8 : r2.x8 = word64OfBytesLE (AtomSep.Pure.readSlice bs248 8 8) 0)
    (hx9 : r2.x9 = word64OfBytesLE (AtomSep.Pure.readSlice bs248 0 8) 0)
    (hcore : RecvCoreRegs rb0 r2 spF storesPtr sretPtr lPtr lCap) :
    let stackArgs := leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++ leBytes64 (storesPtr + 80#64) ++
      leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 (storesPtr + 120#64) ++
      leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id)
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x0aa0#64) (pl.atomAddr cliRunAtom.id + 0x0b74#64)
      (CodeAtomLoaded cliRunAtom pl ∗ regsOwn r2 ∗ StackBelow spF remCap ∗ ptsToUninit spF 40 ∗
        ScratchSlots3e0 spF bs248 ∗ ptsToUninit (spF + 0x4d0#64) 248)
      (∃ₛ r3 : MachineRegs,
        ⌜r3.x8 = spF + 0x320#64 ∧ r3.x0 = spF + 0x4d0#64 ∧ r3.x1 = spF + 0x220#64 ∧
          r3.x2 = spF + 0x260#64 ∧ r3.x3 = storesPtr + 240#64 ∧
          r3.x4 = pl.atomAddr sessionStoreVtAtom.id ∧ r3.x5 = storesPtr ∧
          r3.x6 = pl.atomAddr identityStoreVtAtom.id ∧ r3.x7 = storesPtr + 200#64 ∧
          RecvCoreRegs rb0 r3 spF storesPtr sretPtr lPtr lCap⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn r3 ∗ StackBelow spF remCap ∗
        ptsTo spF .full stackArgs ∗ ptsToUninit (spF + 0x3e0#64) 240 ∗
        ptsTo (spF + 0x4d0#64) .full bs248) := by
  intro stackArgs; unfold ReachesAt; dsimp only [ScratchSlots3e0, rs128]
  rcases hcore with ⟨hsp, hx19, hx20, hx21, hx26, hx28, hsimd⟩
  rw [regs_eq_of_fields r2
    { r2 with
      x8 := word64OfBytesLE (AtomSep.Pure.readSlice bs248 8 8) 0,
      x9 := word64OfBytesLE (AtomSep.Pure.readSlice bs248 0 8) 0,
      sp := spF, x19 := storesPtr, x20 := sretPtr, x21 := BitVec.ofNat 64 lCap,
      x26 := spF + 0x4d0#64, x28 := lPtr }
    (h8 := hx8) (h9 := hx9) (hsp := hsp) (h19 := hx19) (h20 := hx20) (h21 := hx21)
    (h26 := hx26) (h28 := hx28)]
  b16_split_uninit spF, 40, [8, 16, 16]
  b16_split_uninit (spF + 0x4d0#64), 248,
    [8, 8, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 8]
  sym_steps to 0x0b74
  simp only [readSlice_drop, Nat.reduceAdd]
  have hsa := join_stackArgs_40 spF (pl.atomAddr preKeyStoreVtAtom.id) (storesPtr + 80#64)
    (pl.atomAddr signedPreKeyStoreVtAtom.id) (storesPtr + 120#64)
    (pl.atomAddr kyberPreKeyStoreVtAtom.id)
  have hjoin :
      ((ptsToU64 (spF + 0x4d0#64) .full (word64OfBytesLE (AtomSep.Pure.readSlice bs248 0 8) 0) ∗
        ptsToU64 ((spF + 0x4d0#64) + 8#64) .full (word64OfBytesLE (AtomSep.Pure.readSlice bs248 8 8) 0)) ∗
        ReadSlice128s (spF + 0x4d0#64) bs248 16 14 ∗
        ptsToU64 ((spF + 0x4d0#64) + 240#64) .full (word64OfBytesLE (AtomSep.Pure.readSlice bs248 240 8) 0)) =
      ptsTo (spF + 0x4d0#64) .full bs248 := by
    rw [ptsToU64_eq_take8 (by omega) (by omega),
      ptsTo_join_slice64 (dst := spF + 0x4d0#64) (bs := bs248) (off := 8) (by omega) (by omega),
      ← sepConj_assoc, join_readSlice128s 14 16 (by omega) (by omega),
      ptsTo_join_slice64 (dst := spF + 0x4d0#64) (bs := bs248) (off := 240) (by omega) (by omega),
      List.take_of_length_le (by omega)]
  simp only [ReadSlice128s, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd, sepConj_emp] at hjoin
  refine Reaches.mono_pre (P' := ptsTo spF .full stackArgs ∗ ptsTo (spF + 0x4d0#64) .full bs248 ∗ _)
    (by dsimp only [stackArgs]; rw [← hsa, ← hjoin]
        dsimp (config := { failIfUnchanged := false }) only [ptsToU64, ptsToU128]
        sep_frame; exact Entails.rfl) ?_
  b16_forget [bupd_raw (spF + 0x3e0#64), bupd_raw (spF + 0x3f0#64),
    bupd_raw (spF + 0x410#64), bupd_raw (spF + 0x420#64), bupd_raw (spF + 0x430#64),
    bupd_raw (spF + 0x440#64), bupd_raw (spF + 0x450#64), bupd_raw (spF + 0x460#64),
    bupd_raw (spF + 0x470#64), bupd_raw (spF + 0x480#64), bupd_raw (spF + 0x490#64),
    bupd_raw (spF + 0x4a0#64), bupd_raw (spF + 0x4b0#64), bupd_raw (spF + 0x4c0#64)]
  b16_merge_uninit (spF + 0x3e0#64), 240, [16, 32, 16, 16, 16, 16, 8, 8, 16, 16, 16, 16, 16, 16, 16]
  sym_bind_regs r3; dsimp only [RecvCoreRegs]; sym_pack_post [r3]

end CliRunReloc

/-! ## 3. `libsignal_cli::run` `Call::Recv` Dirty-Session Error Contract -/

/-- Physical heap budget for `bug16CliRunRecvSpec`. -/
@[expose] def bug16CliRunPhys (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (bobSd1 : ProtoSessionData) (sc : ProtoChainData) : Nat :=
  DIR_GET_PHYS + 1200040 + pops.tryFromPhys + bug16MdpClosurePhys pops sops bobSd1 sc

/-- VA-slot budget for `bug16CliRunRecvSpec`. -/
@[expose] def bug16CliRunSlots (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (bobSd1 : ProtoSessionData) (sc : ProtoChainData) : Nat :=
  DIR_GET_SLOTS + 32 + pops.tryFromSlots + bug16MdpClosureSlots pops sops bobSd1 sc

/-- Hardware stack budget for `bug16CliRunRecvSpec`. -/
@[expose] def bug16CliRunStack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) : Nat :=
  10832 + 16384 + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed +
    pops.callStack + (2160 + bug16MdpClosureStack m pops sops)

/-- `AbiSpec` for clean `cliRunAtom` on the `Bug16` `Call::Recv(alice)` `3#8 :: body` path:
returns `Err` (`CliRunResultOwn ... none`) while leaving `fsEntries .full dirtyEntries` on disk. -/
@[expose] def bug16CliRunRecvSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (sretPtr callPtr storesPtr inputPtr nextPtr : BitVec 64)
    (dqIn dqTape : Dfrac) (body tape : List (BitVec 8)) (w : B16Wit)
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := bug16CliRunStack m pops sops
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = callPtr ∧ rb.x2 = storesPtr ∧
      rb.x3 = inputPtr ∧ rb.x4 = BitVec.ofNat 64 (3#8 :: body).length ∧
      sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 344 ≤ 2 ^ 64 ∧
      callPtr ≠ 0#64 ∧ callPtr.toNat % 8 = 0 ∧ callPtr.toNat + 56 ≤ 2 ^ 64 ∧
      storesPtr ≠ 0#64 ∧ storesPtr.toNat % 8 = 0 ∧ storesPtr.toNat + 320 ≤ 2 ^ 64 ∧
      inputPtr.toNat + (3#8 :: body).length ≤ 2 ^ 64 ∧
      (3#8 :: body).length < 2 ^ 30 ∧ body.length ≤ 2097152 ∧
      bug16CliRunPhys pops sops w.bobSd1 w.sc ≤ physAvail ∧
      bug16CliRunSlots pops sops w.bobSd1 w.sc ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 344 ∗
    CliCallOwn m.Block callPtr .full (.recv w.rName w.rDev) ∗
    StoresOwn pl m.Block storesPtr .full {} ∗
    ptsTo inputPtr dqIn (3#8 :: body) ∗
    CoinsState pl dqTape nextPtr tape ∗
    CliHwStorageInv pl ∗ openatCap ∗ fsEntries .full w.entries ∗ m.Heap physAvail slotsAvail
  post := fun _ _ =>
    let addrTxt := addressTextBytes w.rName w.rDev
    let dirtyEntries := bug16WriteEntries w.entries sessionsDirBytes addrTxt w.serBytes
    ∃ₛ (pa sa : Nat),
      ⌜physAvail - bug16CliRunPhys pops sops w.bobSd1 w.sc ≤ pa ∧
        slotsAvail - bug16CliRunSlots pops sops w.bobSd1 w.sc ≤ sa⌝ ∗
      CliRunResultOwn pl m.Block sretPtr none ∗ ptsToUninit callPtr 56 ∗
      ptsToUninit storesPtr 320 ∗ ptsTo inputPtr dqIn (3#8 :: body) ∗
      CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗
      openatCap ∗ fsEntries .full dirtyEntries ∗ m.Heap pa sa

#derive_abi_frames bug16CliRunRecvSpec

attribute [local simp] bug16CliRunRecvSpec_frameX16 bug16CliRunRecvSpec_frameX30

section CliRun

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
variable {ctx abortPre : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
variable {F : ShaCompress} {K : MlKem} (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)

private theorem b16_recv_07a4_to_2c84_at
    (d : Bug16MdpDeps pl ctx m F K pops sops abortPre)
    (hpksm : ∀ sretPtr slicePtr dq bs pa sa,
      AbiCallOk onExit (pl.symAddr pksmTryFromSym) ctx
        (pksmTryFromSpec m.Heap m.Block sretPtr slicePtr dq bs pa sa
          pops.tryFromPhys pops.tryFromSlots pops.callStack))
    (hsym_dec : pl.symAddr handshakeDecryptPrekeySym = pl.atomAddr bug16DecryptPrekeyAtom.id)
    (hcst8_ro : ctx ⊢ ptsTo (pl.atomAddr cst8Atom.id) .discarded sessionsDirBytes)
    (hcst8_bnd : (pl.atomAddr cst8Atom.id).toNat + sessionsDirBytes.length ≤ 2 ^ 64)
    (rb0 rb : MachineRegs) (spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr : BitVec 64)
    (lCap : Nat) (qTail : BitVec 128) (padMe7 : List (BitVec 8))
    (dqIn dqTape : Dfrac) (body tape : List (BitVec 8)) (w : B16Wit)
    (paCur saCur physFloor slotsFloor remCap : Nat)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_nz : spF ≠ 0#64) (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64)
    (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hstores_nz : storesPtr ≠ 0#64) (hstores_al : storesPtr.toNat % 8 = 0)
    (hstores : storesPtr.toNat + 320 ≤ 2 ^ 64)
    (hin_bnd : inputPtr.toNat + (3#8 :: body).length ≤ 2 ^ 64)
    (hin_lt : (3#8 :: body).length < 2 ^ 30) (hbody_cap : body.length ≤ 2097152)
    (hpadMe7 : padMe7.length = 7) (hl_le : w.lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63)
    (hl_ne : lPtr ≠ 0#64) (hl_bnd : lPtr.toNat + lCap ≤ 2 ^ 64)
    (hqTail : leBytes128 qTail = leBytes64 (BitVec.ofNat 64 w.lName.length) ++ (w.lDev :: padMe7))
    (hstack : 96 + m.freeStackNeed + pops.callStack + (2160 + bug16MdpClosureStack m pops sops) ≤ remCap)
    (hparse : pksmParse body = some w.pm) (hch : B16EmptyCh w)
    (hw : Bug16MdpWitnessHyps pops sops w)
    (hpa_in : pops.tryFromPhys + bug16MdpClosurePhys pops sops w.bobSd1 w.sc ≤ paCur)
    (hsa_in : pops.tryFromSlots + bug16MdpClosureSlots pops sops w.bobSd1 w.sc ≤ saCur)
    (hpa_fl : physFloor ≤ paCur - pops.tryFromPhys - bug16MdpClosurePhys pops sops w.bobSd1 w.sc)
    (hsa_fl : slotsFloor ≤ saCur - pops.tryFromSlots - bug16MdpClosureSlots pops sops w.bobSd1 w.sc)
    (hcore : RecvCoreRegs rb0 rb spF storesPtr sretPtr lPtr lCap)
    (hx23 : rb.x23 = inputPtr) (hx24 : rb.x24 = BitVec.ofNat 64 (3#8 :: body).length)
    (hx25 : rb.x25 = callPtr) (hx27 : rb.x27 = spF + 0x1750#64) :
    let addrTxt := addressTextBytes w.rName w.rDev
    let dirtyEntries := bug16WriteEntries w.entries sessionsDirBytes addrTxt w.serBytes
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x07a4#64) (pl.atomAddr cliRunAtom.id + 0x2c84#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToUninit spF 0x1d0 ∗ ptsToU128 (spF + 0x1d0#64) .full qTail ∗
        ptsToUninit (spF + 0x1e0#64) (10736 - 0x1e0) ∗
        ptsTo lPtr .full w.lName ∗ VecU8Tail m.Block lCap lPtr .full w.lName ∗
        ptsToUninit sretPtr 344 ∗ CliCallOwn m.Block callPtr .full (.recv w.rName w.rDev) ∗
        StoresOwn pl m.Block storesPtr .full {} ∗ ptsTo inputPtr dqIn (3#8 :: body) ∗
        CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ openatCap ∗
        fsEntries .full w.entries ∗ m.Heap paCur saCur)
      (∃ₛ rb1 : MachineRegs, ⌜rb1.sp = spF ∧ RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        ptsToUninit spF 10736 ∗
        ∃ₛ paF saF : Nat, ⌜physFloor ≤ paF ∧ slotsFloor ≤ saF⌝ ∗
          CliRunResultOwn pl m.Block sretPtr none ∗ ptsToUninit callPtr 56 ∗
          ptsToUninit storesPtr 320 ∗ ptsTo inputPtr dqIn (3#8 :: body) ∗
          CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ openatCap ∗
          fsEntries .full dirtyEntries ∗ m.Heap paF saF) := by
  intro addrTxt dirtyEntries; unfold ReachesAt
  obtain ⟨h320_nz, h320_al, h320_bnd⟩ := sp_off_props 0x320 48 hsp_nz hsp_al hsp_bnd (by decide) (by decide) (by decide)
  obtain ⟨h4d0_nz, h4d0_al, h4d0_248⟩ := sp_off_props 0x4d0 248 hsp_nz hsp_al hsp_bnd (by decide) (by decide) (by decide)
  obtain ⟨h220_nz, h220_al, h220_bnd⟩ := sp_off_props 0x220 32 hsp_nz hsp_al hsp_bnd (by decide) (by decide) (by decide)
  obtain ⟨h260_nz, h260_al, h260_bnd⟩ := sp_off_props 0x260 32 hsp_nz hsp_al hsp_bnd (by decide) (by decide) (by decide)
  obtain ⟨_, _, h1770_bnd⟩ := sp_off_props 0x1770 200 hsp_nz hsp_al hsp_bnd (by decide) (by decide) (by decide)
  have hstProp (off sz : Nat) (h1 : off % 8 = 0) (hsz : 0 < sz) (h2 : off + sz ≤ 320) :=
    aligned_off_props (base := storesPtr) (off := off) (sz := sz) hstores_al h1 hsz (by clear * - hstores h2; omega) (Or.inl hstores_nz)
  obtain ⟨hspk_nz, hspk_al, _⟩ := hstProp 80 40 (by decide) (by decide) (by decide)
  obtain ⟨hkpk_nz, hkpk_al, hkpk80⟩ := hstProp 120 80 (by decide) (by decide) (by decide)
  obtain ⟨hopk_nz, hopk_al, _⟩ := hstProp 200 40 (by decide) (by decide) (by decide)
  obtain ⟨hsess_nz, hsess_al, _⟩ := hstProp 240 40 (by decide) (by decide) (by decide)
  have hstores80 : storesPtr.toNat + 80 ≤ 2 ^ 64 := by clear * - hstores; omega
  have hbody_lt32 : body.length < 2 ^ 32 := by
    clear * - hin_lt; simp only [List.length_cons] at hin_lt; omega
  have hbody_bnd : (inputPtr + 1#64).toNat + body.length ≤ 2 ^ 64 := by
    clear * - hin_bnd; simp only [List.length_cons] at hin_bnd; bv_omega
  have hsub1 : BitVec.ofNat 64 (body.length + 1) - 1#64 = BitVec.ofNat 64 body.length := by
    clear * - hbody_lt32; bv_omega
  have hlen_ne : BitVec.ofNat 64 (3#8 :: body).length ≠ 0#64 := by
    simp only [List.length_cons] at hin_lt ⊢; clear * - hin_lt; bv_omega
  have _ := hpl.hrm.no_veneers cliRunAtom.id 0x0990
  have _ := hpl.hrm.no_veneers cliRunAtom.id 0x0b74
  have _ := hpl.storesDrop.no_veneers cliRunAtom.id 0x0b7c
  sep_rw [carve_recv_frame spF]
  rcases hcore with ⟨hsp, hx19, hx20, hx21, hx26, hx28, hsimd⟩
  rw [regs_eq_of_fields rb
    { rb with
      sp := spF, x19 := storesPtr, x20 := sretPtr, x21 := BitVec.ofNat 64 lCap,
      x23 := inputPtr, x24 := BitVec.ofNat 64 (3#8 :: body).length, x25 := callPtr,
      x26 := spF + 0x4d0#64, x27 := spF + 0x1750#64, x28 := lPtr }
    (hsp := hsp) (h19 := hx19) (h20 := hx20) (h21 := hx21) (h23 := hx23) (h24 := hx24)
    (h25 := hx25) (h26 := hx26) (h27 := hx27) (h28 := hx28)]
  dsimp only [CliCallOwn]; sym_open_inv as ⟨tail16, _, htail16⟩
  sep_rw [cliAddr_detach_qpair m.Block (callPtr + 8#64) w.rName w.rDev]; sym_open_inv as ⟨q0, q1, _, _⟩
  have hl_ne_neg1 : BitVec.ofNat 64 lCap + 1#64 ≠ 0#64 := by bv_omega
  sym_steps to 0x07b4; sym_branch hme_eq
  · exfalso; exact hl_ne_neg1 (beq_iff_eq.mp hme_eq)
  · refine reaches_reclaim_call56 callPtr (speTagBaseWord + 3#64) q0 q1 htail16
      (by sep_frame; exact Entails.rfl) ?_
    sep_rw [cliAddr_reattach_stp m.Block (dst := spF + 0x220#64) (name := w.rName) (dev := w.rDev)
      (q0 := q0) (q1 := q1) h220_bnd]
    sym_steps to 0x07c8; sep_rw [bupd_u128 (spF + 0x1d0#64)]
    have hin_split : ptsTo inputPtr dqIn (3#8 :: body) =
        (ptsTo inputPtr dqIn [3#8] ∗ ptsTo (inputPtr + 1#64) dqIn body) := by
      simpa using ptsTo_append (addr := inputPtr) (dq := dqIn) (bs1 := [3#8]) (bs2 := body)
        (by clear * - hbody_lt32; simp; omega)
    sym_branch hcbz
    · exfalso; exact hlen_ne (beq_iff_eq.mp hcbz)
    · sep_rw [Entails.of_eq hin_split]
      rw [ptsToUninit_add (addr := spF + 0x4d0#64) (m := 248) (n := 96) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd, List.length_cons]
      sym_steps to 0x07d4; sym_branch _hb3
      sym_steps to 0x0990; rw [hsub1]
      have hpa_tf : pops.tryFromPhys ≤ paCur := by clear * - hpa_in; omega
      have hsa_tf : pops.tryFromSlots ≤ saCur := by clear * - hsa_in; omega
      have hstk_tf : pops.callStack ≤ remCap := by clear * - hstack; omega
      sym_call (hpksm (spF + 0x4d0#64) (inputPtr + 1#64) dqIn body paCur saCur)
      have hcs_tf := ‹CalleeSavedPreserved _ _›; sym_bind_regs rbT
      have hsimd_tf : RunSimdSaved rb0 rbT := runSimdSaved_step hcs_tf hsimd
      sym_open_inv as ⟨paT, saT, hpaT, hsaT⟩
      sep_rw [Entails.of_eq hin_split.symm]
      rw [hparse]; dsimp only [PreKeySignalMessageOptOwn]
      sep_rw [pksmOwn_detach m.Block (spF + 0x4d0#64) w.pm w.pm.message.addresses]
      sym_open_inv as ⟨pqCap, bs248, _, hbs248, hpq63, hw0_pq⟩
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
        (b16_reloc_pksm_ab_0994_at rb0 rbT spF storesPtr sretPtr lPtr lCap pqCap remCap bs248
          hsp_al h1770_bnd hbs248 hpq63 hw0_pq ⟨rfl, rfl, rfl, rfl, rfl, rfl, hsimd_tf⟩ rfl) ?_
      sym_open_inv as ⟨r2, hx8_2, hx9_2, hcore2⟩
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
        (b16_reloc_pksm_c_0aa0_at rb0 r2 spF storesPtr sretPtr lPtr lCap remCap bs248
          hsp_al h4d0_248 hbs248 hx8_2 hx9_2 hcore2) ?_
      sym_open_inv as ⟨r3, hx8_3, hx0_3, hx1_3, hx2_3, hx3_3, hx4_3, hx5_3, hx6_3, hx7_3, hcore3⟩
      rcases hcore3 with ⟨hsp_3, hx19_3, hx20_3, hx21_3, hx26_3, hx28_3, hsimd_3⟩
      sep_rw [pksmOwn_reattach m.Block (dst := spF + 0x4d0#64) (pm := w.pm)
        (innerAddrs := w.pm.message.addresses) (bs248 := bs248) h4d0_248]
      rw [regs_eq_of_fields r3 { r3 with
          x8 := spF + 0x320#64, x0 := spF + 0x4d0#64, x1 := spF + 0x220#64, x2 := spF + 0x260#64,
          x3 := storesPtr + 240#64, x4 := pl.atomAddr sessionStoreVtAtom.id, x5 := storesPtr,
          x6 := pl.atomAddr identityStoreVtAtom.id, x7 := storesPtr + 200#64,
          sp := spF, x19 := storesPtr, x20 := sretPtr, x21 := BitVec.ofNat 64 lCap,
          x26 := spF + 0x4d0#64, x28 := lPtr }
        (h8 := hx8_3) (h0 := hx0_3) (h1 := hx1_3) (h2 := hx2_3) (h3 := hx3_3) (h4 := hx4_3)
        (h5 := hx5_3) (h6 := hx6_3) (h7 := hx7_3) (hsp := hsp_3) (h19 := hx19_3) (h20 := hx20_3)
        (h21 := hx21_3) (h26 := hx26_3) (h28 := hx28_3)]
      have hbor_me := cliAddr_borrow_half m.Block (ptr := spF + 0x260#64) (lPtr := lPtr)
        (lCap := lCap) (qTail := qTail) (lName := w.lName) (lDev := w.lDev) (pad7 := padMe7)
        h260_bnd hpadMe7 hl_le hl63 hl_ne hl_bnd hqTail
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hbor_me; sep_rw [hbor_me]
      sep_rw [storesOwn_split7 pl m.Block storesPtr {}]
      have hstk_dec : 2160 + bug16MdpClosureStack m pops sops ≤ remCap := by clear * - hstack; omega
      have hpa_dec : bug16MdpClosurePhys pops sops w.bobSd1 w.sc ≤ paT := by clear * - hpa_in hpaT; omega
      have hsa_dec : bug16MdpClosureSlots pops sops w.bobSd1 w.sc ≤ saT := by clear * - hsa_in hsaT; omega
      have hcall_dec :
          AbiCallOk onExit (pl.symAddr handshakeDecryptPrekeySym) ctx
            (bug16DecryptPrekeySpec m pops sops
              (spF + 0x320#64) (spF + 0x4d0#64) (spF + 0x220#64) (spF + 0x260#64)
              (storesPtr + 240#64) storesPtr (storesPtr + 200#64) (storesPtr + 80#64) (storesPtr + 120#64)
              .full .full (.own Qp.half) .full .full .full .full .full
              w.pm.message.addresses w paT saT) := by
        rw [hsym_dec]
        exact bug16_decrypt_prekey_ok m d (spF + 0x320#64) (spF + 0x4d0#64) (spF + 0x220#64)
          (spF + 0x260#64) (storesPtr + 240#64) storesPtr (storesPtr + 200#64)
          (storesPtr + 80#64) (storesPtr + 120#64) hcst8_ro hcst8_bnd hw
      rcases hch with ⟨hc1, hc2, hc3, hc4, hc5⟩
      unfold handshakeDecryptPrekeySym at hcall_dec
      dsimp only [bug16DecryptPrekeySpec, BugInjection.Proofs.Computational.Bug16.DecryptPrekey3.B16StoresAt,
        BugInjection.Proofs.Computational.Bug16.Kit.B16StoresOwn] at hcall_dec
      rw [hc1, hc2, hc3, hc4, hc5] at hcall_dec
      sym_call hcall_dec
      have hcs_dec := ‹CalleeSavedPreserved _ _›; sym_bind_regs rbD
      have hsimd_dec : RunSimdSaved rb0 rbD := runSimdSaved_step hcs_dec hsimd_3
      sym_open_inv as ⟨paF, saF, hpaF, hsaF⟩
      b16_forget [bupd_raw spF]
      sep_rw [storesOwn_unsplit7 pl m.Block storesPtr {} [] [] [] [] [] [(addrTxt, w.serBytes)]]
      refine reaches_cliAddr_unborrow_raw m.Block (spF + 0x260#64) lCap lPtr w.lName w.lDev padMe7
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_open_cliAddr_raw m.Block (spF + 0x220#64) w.rName w.rDev
        (by sep_frame; exact Entails.rfl) fun pCap pPtr hp63 _ => ?_
      rw [show PreKeySignalMessageOwn m.Block (spF + 0x4d0#64) .full w.pm w.pm.message.addresses =
        LibsignalBinary.Proofs.Cli.StoresDrop1.PreKeySignalMessageOwn m.Block (spF + 0x4d0#64) .full
          w.pm w.pm.message.addresses from rfl]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x0b7c
      have hstk_drop : 32 + m.freeStackNeed ≤ remCap := by clear * - hstack; omega
      sym_call (cli_drop_glue_pre_key_signal_message_atom_ok m (spF + 0x4d0#64) w.pm
        w.pm.message.addresses paF saF hpl.storesDrop (cliAllLoadedCtx_to_storesDrop hctx) hrt hm)
      have hcs_dr := ‹CalleeSavedPreserved _ _›; sym_step; sym_bind_regs rbDr
      b16_merge_uninit (spF + 0x4d0#64), 344, [248, 96]
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
        (run_recv_post_decrypt_0d94_at (ctx := ctx) m rb0 rbDr spF sretPtr storesPtr lPtr pPtr
          lCap pCap { sessions := [(addrTxt, w.serBytes)] } none paF saF remCap
          hpl hctx hrt hm hsp_al hsp_bnd hsret hstores (by clear * - hstack; omega) hl63 hp63
          rfl rfl rfl rfl rfl rfl (runSimdSaved_step hcs_dr hsimd_dec)) ?_
      sym_open_inv as ⟨rb1, hsp1, hsimd1⟩
      sep_rw [bupd_u64 (spF + 0x220#64), bupd_u64 (spF + 0x228#64)]
      b16_merge_uninit (spF + 0x220#64), 32, [8, 8, 16]
      refine reaches_merge_recv_frame spF (by sep_frame; exact Entails.rfl) ?_
      dsimp only [Option.map]
      have hpack :
          (CliRunResultOwn pl m.Block sretPtr none ∗ ptsToUninit callPtr 56 ∗
            ptsToUninit storesPtr 320 ∗ ptsTo inputPtr dqIn (3#8 :: body) ∗
            CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ openatCap ∗
            fsEntries .full dirtyEntries ∗ m.Heap paF saF) ⊢
          ∃ₛ pa sa : Nat, ⌜physFloor ≤ pa ∧ slotsFloor ≤ sa⌝ ∗
            CliRunResultOwn pl m.Block sretPtr none ∗ ptsToUninit callPtr 56 ∗
            ptsToUninit storesPtr 320 ∗ ptsTo inputPtr dqIn (3#8 :: body) ∗
            CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ openatCap ∗
            fsEntries .full dirtyEntries ∗ m.Heap pa sa := by
        refine Entails.trans ?_ (sepExists_intro _ paF)
        refine Entails.trans ?_ (sepExists_intro _ saF)
        exact pure_sepConj_intro_left ⟨by clear * - hpa_fl hpaT hpaF; omega,
          by clear * - hsa_fl hsaT hsaF; omega⟩ Entails.rfl
      refine Reaches.mono_pre
        (Entails.trans (by dsimp only [dirtyEntries]; sep_frame; exact Entails.rfl)
          (sepConj_mono_left _ hpack)) ?_
      sym_pack_post [rb1]

/-- Verifies clean `cliRunAtom` on the `Bug16` `Call::Recv(alice)` `3#8 :: body` witness path:
returns `Err` (`CliRunResultOwn ... none`) with `fsEntries .full dirtyEntries` committed on disk. -/
theorem bug16_cli_run_recv_prekey_err_ok
    (d : Bug16MdpDeps pl ctx m F K pops sops abortPre)
    (deps : CliMainRunLeafDeps onExit pl ctx m)
    (hpksm : ∀ sretPtr slicePtr dq bs pa sa,
      AbiCallOk onExit (pl.symAddr pksmTryFromSym) ctx
        (pksmTryFromSpec m.Heap m.Block sretPtr slicePtr dq bs pa sa
          pops.tryFromPhys pops.tryFromSlots pops.callStack))
    (hsym_dec : pl.symAddr handshakeDecryptPrekeySym = pl.atomAddr bug16DecryptPrekeyAtom.id)
    (hcst8_ro : ctx ⊢ ptsTo (pl.atomAddr cst8Atom.id) .discarded sessionsDirBytes)
    (hcst8_bnd : (pl.atomAddr cst8Atom.id).toNat + sessionsDirBytes.length ≤ 2 ^ 64)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (sretPtr callPtr storesPtr inputPtr nextPtr : BitVec 64)
    (dqIn dqTape : Dfrac) (addrBs body tape : List (BitVec 8)) (w : B16Wit)
    (physAvail slotsAvail : Nat)
    (hvalid_id : DirValidRead w.entries [] [] addressFileBytes)
    (hdg : dirGetOpt w.entries [] [] addressFileBytes = some addrBs)
    (hutf : utf8Validate addrBs = none)
    (haddr : parseCliAddress uuidTryParse addrBs = some (w.lName, w.lDev))
    (hparse : pksmParse body = some w.pm) (hch : B16EmptyCh w)
    (hw : Bug16MdpWitnessHyps pops sops w) :
    AbiCallOk onExit (pl.atomAddr cliRunAtom.id) ctx
      (bug16CliRunRecvSpec m pops sops sretPtr callPtr storesPtr inputPtr nextPtr dqIn dqTape
        body tape w physAvail slotsAvail) := by
  have hcode := hrm_to_cli_run hctx
  have vSub := shiftAtomPl_no_veneers (parentId := cliRunAtom.id)
    (subId := cliRunSub0000Atom.id) (startOff := 0x0000) hpl.hrm.no_veneers
  have _ := vSub cliRunSub0000Atom.id 0x005c; have _ := vSub cliRunSub0000Atom.id 0x0084
  have _ := vSub cliRunSub0000Atom.id 0x01c8; have _ := vSub cliRunSub0000Atom.id 0x01f4
  have h54_eq :
      (shiftAtomPl pl cliRunAtom.id cliRunSub0000Atom.id 0x0000).atomAddr
          lanon_003f00a79e91920624d59726495b7b90_54Atom.id =
        pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id :=
    shiftAtomPl_atomAddr_ne pl cliRunAtom.id cliRunSub0000Atom.id
      lanon_003f00a79e91920624d59726495b7b90_54Atom.id 0x0000
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [bug16CliRunRecvSpec]
  sym_open_inv as ⟨hx0, hx1, hx2, hx3, hx4, hsret_nz, hsret_al, hsret, hcall_nz, hcall_al, hcall56,
    hstores_nz, hstores_al, hstores, hin_bnd, hin_lt, hbody_cap, hphys_req, hslots_req⟩
  set remCap := bug16CliRunStack m pops sops - 10832
  have hrem_lb : 16384 + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed +
      pops.callStack + (2160 + bug16MdpClosureStack m pops sops) ≤ remCap := by
    dsimp only [remCap, bug16CliRunStack]; omega
  have hstk_free : 96 + m.freeStackNeed ≤ remCap := by clear * - hrem_lb; omega
  have hstk_ca : 1200 + m.mallocStackNeed ≤ remCap := by clear * - hrem_lb; omega
  have hstk_eq : bug16CliRunStack m pops sops = (remCap + 10736) + 96 := by
    dsimp only [remCap, bug16CliRunStack]; omega
  rw [hstk_eq, show pl.atomAddr cliRunAtom.id = pl.atomAddr cliRunAtom.id + 0#64 from
    (BitVec.add_zero _).symm]
  refine Reaches.mono_pre
    (Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ctx ∗ _)
      (sepConj_mono_left _ (pers_pair Entails.rfl hcode))) ?_
  refine reaches_enter_cliRunSub cliRunSub0000Atom 0x0000 0x000 cliRunSub0000Atom_ok (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  rw [regs_eq_of_fields rb0 { rb0 with
      x0 := sretPtr, x1 := callPtr, x2 := storesPtr, x3 := inputPtr,
      x4 := BitVec.ofNat 64 (3#8 :: body).length }
    (h0 := hx0) (h1 := hx1) (h2 := hx2) (h3 := hx3) (h4 := hx4)]
  have hstk_split : (remCap + 10736) + 96 = 96 + (4096 + (4096 + (2544 + remCap))) := by
    generalize (remCap : Nat) = rc; clear * -; omega
  sep_rw [Entails.of_eq (congrArg (StackBelow rb0.sp) hstk_split)]
  sym_stack_alloc 96; have hsp96 : 96 ≤ rb0.sp.toNat := by omega
  sym_steps to 0x001c
  have hsaved : (ptsTo (rb0.sp - 96#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
      ptsTo ((rb0.sp - 96#64) + 16#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
      ptsTo ((rb0.sp - 96#64) + 32#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
      ptsTo ((rb0.sp - 96#64) + 48#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
      ptsTo ((rb0.sp - 96#64) + 64#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
      ptsTo ((rb0.sp - 96#64) + 80#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)) ⊢
      RunSavedRegs (rb0.sp - 96#64) rb0 := Entails.rfl
  sep_rw [hsaved]
  sym_stack_alloc 4096; have ha1 : 4096 ≤ (rb0.sp - 96#64).toNat := by omega
  sym_steps to 0x0024; b16_forget [bupd_raw ((rb0.sp - 96#64) - 4096#64)]
  b16_merge_uninit ((rb0.sp - 96#64) - 4096#64), 4096, [8, 4088]
  sym_stack_alloc 4096; have ha2 : 4096 ≤ ((rb0.sp - 96#64) - 4096#64).toNat := by omega
  sym_steps to 0x002c; b16_forget [bupd_raw (((rb0.sp - 96#64) - 4096#64) - 4096#64)]
  b16_merge_uninit (((rb0.sp - 96#64) - 4096#64) - 4096#64), 4096, [8, 4088]
  sym_stack_alloc 2544; have ha3 : 2544 ≤ (((rb0.sp - 96#64) - 4096#64) - 4096#64).toNat := by omega
  sym_step; set spF := (rb0.sp - 96#64) - 10736#64
  rw [show (((rb0.sp - 96#64) - 4096#64) - 4096#64) - 2544#64 = spF by dsimp only [spF]; bv_omega,
    show ((rb0.sp - 96#64) - 4096#64) - 4096#64 = spF + 2544#64 by dsimp only [spF]; bv_omega,
    show (rb0.sp - 96#64) - 4096#64 = spF + 6640#64 by dsimp only [spF]; bv_omega,
    show 96 + (4096 + (4096 + (2544 + remCap))) - 96 - 4096 - 4096 - 2544 = remCap by
      generalize (remCap : Nat) = rc; clear * -; omega]
  b16_merge_uninit spF, 10736, [2544, 4096, 4096]
  apply Reaches.assert_pure (φ := remCap ≤ spF.toNat) (by dsimp only [StackBelow]; sep_frame)
  intro hspF_rem
  have hsp10736 : 10736 ≤ (rb0.sp - 96#64).toNat := by clear * - ha1 ha2 ha3; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; clear * - hsp0 hsp96 hsp10736; bv_omega
  have hspF_bnd : spF.toNat + 10736 ≤ 2 ^ 64 := by dsimp only [spF]; clear * - hsp10736; bv_omega
  have hspF_nz : spF ≠ 0#64 := fun h0 => by
    rw [h0] at hspF_rem; clear * - hspF_rem hrem_lb; simp at hspF_rem; omega
  rcases sp_off_props 0x4d0 48 hspF_nz hspF_al hspF_bnd (by decide) (by decide) (by decide) with
    ⟨h4d0_nz, h4d0_al, h4d0_bnd⟩
  rcases sp_off_props 0x1750 32 hspF_nz hspF_al hspF_bnd (by decide) (by decide) (by decide) with
    ⟨_, _, h1750_bnd⟩
  have hro54 := extract_ro_pts_bnd (hrm_ro_54 hctx)
  refine Reaches.mono_pre
    (Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ctx ∗ _)
      (sepConj_mono_left _ (pers_pair Entails.rfl hro54))) ?_
  sym_open_inv as ⟨h54_bnd⟩
  rw [show lanon_003f00a79e91920624d59726495b7b90_54Atom.bytes = addressFileBytes from rfl] at h54_bnd ⊢
  b16_split_uninit spF, 10736, [0x4d0, 48, 10736 - 0x500]
  sym_steps to 0x005c
  b16_forget [bupd_raw spF]; b16_merge_uninit spF, 0x4d0, [8, 0x4d0 - 8]
  dsimp only [Nat.reduceAdd, StoresOwn]; sym_open_inv as ⟨_⟩
  rw [b16_ext_dirOwn_eq,
      ← emp_sepConj (LibsignalBinary.Proofs.Cli.StoresDrop1.DirOwn m.Block storesPtr 1#64 0 .full []),
      ← ptsTo_nil 1#64 .discarded]
  have hpure_path : (1#64 : BitVec 64).toNat + ([] : List (BitVec 8)).length ≤ 2 ^ 64 := by decide
  have hpure_dg : DIR_GET_PHYS ≤ physAvail ∧ DIR_GET_SLOTS ≤ slotsAvail := by
    dsimp only [bug16CliRunPhys, bug16CliRunSlots] at hphys_req hslots_req; omega
  have hstk_dg :
      (LibsignalBinary.Proofs.Cli.StoresDefs.dirGetSpec m (spF + 0x4d0#64) storesPtr 1#64
        (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id)
        .full .discarded .discarded .full w.entries [] [] addressFileBytes
        physAvail slotsAvail).stackNeed ≤ remCap := by
    dsimp only [LibsignalBinary.Proofs.Cli.StoresDefs.dirGetSpec]; clear * - hrem_lb
    generalize (remCap : Nat) = rc at hrem_lb ⊢; simp only [Nat.max_def]; split_ifs <;> omega
  simp only [h54_eq]
  sym_call (liftRunAtomOk cliRunSub0000Atom 0x0000
    (deps.dir_get_ok (spF + 0x4d0#64) storesPtr 1#64
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id)
      .full .discarded .discarded .full w.entries [] [] addressFileBytes physAvail slotsAvail))
  have hcs_dg := ‹CalleeSavedPreserved _ _›
  have hsimd_dg := runSimdSaved_step hcs_dg (runSimdSaved_refl rb0)
  rw [ptsTo_nil 1#64 .discarded, ← b16_ext_dirOwn_eq]
  refine reaches_drop_ro
    (ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id) .discarded addressFileBytes)
    (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre (P' := StoresOwn pl m.Block storesPtr .full {} ∗ _)
    (by unfold StoresOwn; rw [LibsignalBinary.Proofs.Cli.HandshakeClone0.pure_eq_emp hstores, emp_sepConj]
        sep_frame; exact Entails.rfl) ?_
  set pa1 := physAvail - DIR_GET_PHYS; set sa1 := slotsAvail - DIR_GET_SLOTS
  rw [hdg]; dsimp only [LibsignalBinary.Proofs.Protocol.DefsLayout.ResultNeg2AnyErrOwn]
  sym_open_inv as ⟨tail16, _, _, htail16⟩
  sep_rw [rustVecU8Own_open_slice m.Block ((spF + 0x4d0#64) + 8#64) .full addrBs]
  sym_open_inv as ⟨aCap, aPtr, _, ha_le, ha63, ha_ne, ha_bnd, ha_sl_bnd⟩
  have ha64 : aCap < 2 ^ 64 := Nat.lt_trans ha63 (by decide)
  simp only [BitVec.add_assoc, BitVec.reduceAdd,
    show resultOkNeg2Word = 0xfffffffffffffffe#64 from rfl]
  sym_steps to 0x0074; sym_branch _hbr_ok; sym_steps to 0x0084
  sep_rw [bupd_u64 (spF + 0x4d0#64), bupd_u64 (spF + 0x4d8#64), bupd_u64 (spF + 0x4e0#64),
    bupd_u64 (spF + 0x4e8#64), bupd_pts (spF + 0x4f0#64) htail16]
  b16_merge_uninit (spF + 0x4d0#64), 24, [8, 8, 8]
  b16_merge_uninit (spF + 0x4e8#64), 24, [8, 16]
  sym_call (liftRunSymOk cliRunSub0000Atom 0x0000
    (from_utf8_sym_ok aPtr (spF + 0x4d0#64) .full addrBs hpl.hrm.runtime hrt))
  have hcs_u8 := ‹CalleeSavedPreserved _ _›; have hsimd_u8 := runSimdSaved_step hcs_u8 hsimd_dg
  rw [hutf]; dsimp only [FromUtf8ResultOwn]
  rw [ptsToU64_eq_u32_pair (spF + 0x4d0#64) .full 0#64]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, show (0#64 : BitVec 64).truncate 32 = 0#32 from rfl]
  sym_steps to 0x008c; sym_branch _htbz
  sep_rw [bupd_u32 (spF + 0x4d0#64), bupd_u32 (spF + 0x4d4#64),
    bupd_u64 (spF + 0x4d8#64), bupd_u64 (spF + 0x4e0#64)]
  b16_merge_uninit spF, 10736, [0x4d0, 4, 4, 8, 8, 24, 10736 - 0x500]
  b16_split_uninit spF, 10736, [0x1750, 32, 10736 - 0x1770]
  sym_steps to 0x01c8; try dsimp only [Nat.reduceAdd]
  have hal_p := optAllocPhysCost_le_bound (cliAddressAllocLen_le_40 addrBs)
  have hal_s := optAllocSlotsCost_le_32 (LibsignalBinary.Proofs.Cli.MainRunDefs.cliAddressAllocLen addrBs)
  have hpure_ca : addrBs.length < 2 ^ 63 ∧ (spF + 0x1750#64).toNat + 32 ≤ 2 ^ 64 ∧
      aPtr.toNat + addrBs.length ≤ 2 ^ 64 ∧
      optAllocPhysCost (LibsignalBinary.Proofs.Cli.MainRunDefs.cliAddressAllocLen addrBs) ≤ pa1 ∧
      optAllocSlotsCost (LibsignalBinary.Proofs.Cli.MainRunDefs.cliAddressAllocLen addrBs) ≤ sa1 :=
    ⟨Nat.lt_of_le_of_lt ha_le ha63, h1750_bnd, ha_sl_bnd,
      by dsimp only [pa1, bug16CliRunPhys] at hphys_req ⊢; omega,
      by dsimp only [sa1, bug16CliRunSlots] at hslots_req ⊢; omega⟩
  sym_call (liftRunAtomOk cliRunSub0000Atom 0x0000
    (deps.cli_address_ok (spF + 0x1750#64) aPtr .full addrBs pa1 sa1))
  have hcs_ca := ‹CalleeSavedPreserved _ _›; have hsimd_ca := runSimdSaved_step hcs_ca hsimd_u8
  set pa2 := pa1 - optAllocPhysCost (LibsignalBinary.Proofs.Cli.MainRunDefs.cliAddressAllocLen addrBs)
  set sa2 := sa1 - optAllocSlotsCost (LibsignalBinary.Proofs.Cli.MainRunDefs.cliAddressAllocLen addrBs)
  refine reaches_vecTail_to_raw m.Block aCap aPtr addrBs ha_le ha_ne ha_bnd
    (by sep_frame; exact Entails.rfl) ?_
  rw [haddr]; dsimp only [CliOptAddressOwn, CliAddressOwn]; sym_open_inv as ⟨padMe7, _, hpadMe7⟩
  sep_rw [rustVecU8Own_open_slice m.Block (spF + 0x1750#64) .full w.lName]
  sym_open_inv as ⟨lCap, lPtr, _, hl_le, hl63, hl_ne, hl_bnd, _⟩
  have hl16 : (leBytes64 (BitVec.ofNat 64 w.lName.length) ++ (w.lDev :: padMe7)).length = 16 := by
    simp [hpadMe7]
  have hqTail :
      leBytes128 (word128OfBytesLE (leBytes64 (BitVec.ofNat 64 w.lName.length) ++ (w.lDev :: padMe7)) 0) =
        leBytes64 (BitVec.ofNat 64 w.lName.length) ++ (w.lDev :: padMe7) := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by rw [Nat.zero_add, hl16]),
      List.drop_zero, List.take_of_length_le (Nat.le_of_eq hl16)]
  generalize word128OfBytesLE (leBytes64 (BitVec.ofNat 64 w.lName.length) ++ (w.lDev :: padMe7)) 0 =
    qTail at hqTail
  have h1760_eq :
      ptsToU64 ((spF + 0x1750#64) + 16#64) .full (BitVec.ofNat 64 w.lName.length) ∗
        ptsToU8 ((spF + 0x1750#64) + 24#64) .full w.lDev ∗
        ptsTo ((spF + 0x1750#64) + 25#64) .full padMe7 =
      ptsTo (spF + 0x1760#64) .full (leBytes128 qTail) := by
    rw [hqTail]; dsimp only [ptsToU64, ptsToU8]; symm
    rw [show w.lDev :: padMe7 = [w.lDev] ++ padMe7 from rfl,
      ptsTo_append (addr := spF + 0x1760#64) (by simp [hpadMe7]),
      ptsTo_append (by simp [hpadMe7])]
    simp only [AtomSep.length_leBytes64, List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [Entails.of_eq h1760_eq]
  b16_split_uninit spF, 0x1750, [0x1d0, 16, 0x1750 - 0x1e0]
  sym_steps to 0x01d4; sym_branch hcmn_l
  · exfalso; have : BitVec.ofNat 64 lCap + 1#64 ≠ 0#64 := by bv_omega
    exact this (beq_iff_eq.mp hcmn_l)
  · sym_steps to 0x01e4
    sep_rw [bupd_u64 (spF + 0x1750#64), bupd_u64 (spF + 0x1758#64),
      bupd_pts (spF + 0x1760#64) (AtomSep.length_leBytes128 qTail)]
    b16_merge_uninit (spF + 0x1e0#64), (10736 - 0x1e0), [0x1750 - 0x1e0, 8, 8, 16, 10736 - 0x1770]
    sym_bind_regs rbPreA
    have hdealloc_a : ReachesAt onExit
        ((shiftAtomPl pl cliRunAtom.id cliRunSub0000Atom.id 0x0000).atomAddr cliRunSub0000Atom.id + 0x01e4#64)
        ((shiftAtomPl pl cliRunAtom.id cliRunSub0000Atom.id 0x0000).atomAddr cliRunSub0000Atom.id + 0x01f8#64)
        (ctx ∗ CodeAtomLoaded cliRunSub0000Atom (shiftAtomPl pl cliRunAtom.id cliRunSub0000Atom.id 0x0000) ∗
          regsOwn rbPreA ∗ StackBelow spF remCap ∗
          LibsignalBinary.Proofs.Cli.MainRunEpilogue1.RawHeapBuf m.Block aCap aPtr ∗ m.Heap pa2 sa2)
        (∃ₛ rbDisp : MachineRegs,
          ⌜rbDisp.sp = spF ∧ rbDisp.x19 = storesPtr ∧ rbDisp.x20 = sretPtr ∧
            rbDisp.x21 = BitVec.ofNat 64 lCap ∧ rbDisp.x23 = inputPtr ∧
            rbDisp.x24 = BitVec.ofNat 64 (3#8 :: body).length ∧ rbDisp.x25 = callPtr ∧
            rbDisp.x28 = lPtr ∧ RunSimdSaved rb0 rbDisp⌝ ∗
          CodeAtomLoaded cliRunSub0000Atom (shiftAtomPl pl cliRunAtom.id cliRunSub0000Atom.id 0x0000) ∗
          regsOwn rbDisp ∗ StackBelow spF remCap ∗ m.Heap pa2 sa2) := by
      unfold ReachesAt
      sym_branch hcbzA
      · have ha0 : aCap = 0 := (ofNat64_eq_zero_iff ha64).mp hcbzA
        subst ha0; rw [rawHeapBuf_zero, emp_sepConj]; sym_bind_regs rbDisp; sym_pack_post [rbDisp]
      · have ha_nz : aCap ≠ 0 := fun h0 => by subst h0; simp at hcbzA
        refine reaches_raw_ne_zero m.Block aPtr ha_nz (by sep_frame; exact Entails.rfl) fun _ => ?_
        sym_steps to 0x01f4
        sym_call (liftRunSymOk cliRunSub0000Atom 0x0000
          (dealloc_no_refund_in_runtime_ctx m aPtr aCap pa2 sa2 hpl.storesDrop hrt hm))
        have hcs_da := ‹CalleeSavedPreserved _ _›
        have hsimd_da := runSimdSaved_step hcs_da hsimd_ca
        sym_bind_regs rbDisp; sym_pack_post [rbDisp]
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hdealloc_a ?_
    sym_open_inv as ⟨rbDisp, hspD, hx19D, hx20D, hx21D, hx23D, hx24D, hx25D, hx28D, hsimdD⟩
    rw [regs_eq_of_fields rbDisp { rbDisp with
        sp := spF, x19 := storesPtr, x20 := sretPtr, x21 := BitVec.ofNat 64 lCap,
        x23 := inputPtr, x24 := BitVec.ofNat 64 (3#8 :: body).length,
        x25 := callPtr, x28 := lPtr }
      (hsp := hspD) (h19 := hx19D) (h20 := hx20D) (h21 := hx21D) (h23 := hx23D)
      (h24 := hx24D) (h25 := hx25D) (h28 := hx28D)]
    dsimp only [CliCallOwn]; sym_open_inv as ⟨tailC, _, htailC⟩
    simp only [show speTagBaseWord + 3#64 = 0x8000000000000003#64 from rfl]
    sym_steps to 0x0218; sym_branch _hgt
    refine reaches_exit_cliRunSub_bv cliRunSub0000Atom 0x0000 0x04b0#64 0x04b0#64 rfl
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_enter_cliRunSub cliRunSub04b0Atom 0x04b0 0x000 cliRunSub04b0Atom_ok
      (by decide) (by sep_frame; exact Entails.rfl) ?_
    sym_steps to 0x004; sym_branch _hne
    refine reaches_exit_cliRunSub_bv cliRunSub04b0Atom 0x04b0 0x2f4#64 0x07a4#64 rfl
      (by sep_frame; exact Entails.rfl) ?_
    rw [show (0x8000000000000003#64 : BitVec 64) = speTagBaseWord + 3#64 from rfl]
    sep_rw [repack_call_recv m.Block hcall56 htailC]; sym_bind_regs rbRec
    refine Reaches.mono_pre (by dsimp only [ptsToU128]; sep_perm)
      (run_finish_2c84 rb0 remCap hsp0 hsp96 hsp10736
        (b16_recv_07a4_to_2c84_at m pops sops d hpksm hsym_dec hcst8_ro hcst8_bnd
          rb0 rbRec spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr lCap qTail padMe7
          dqIn dqTape body tape w pa2 sa2
          (physAvail - bug16CliRunPhys pops sops w.bobSd1 w.sc)
          (slotsAvail - bug16CliRunSlots pops sops w.bobSd1 w.sc) remCap
          hpl hctx hrt hm hspF_nz hspF_al hspF_bnd hsret hstores_nz hstores_al hstores
          hin_bnd hin_lt hbody_cap hpadMe7 hl_le hl63 hl_ne hl_bnd hqTail
          (by clear * - hrem_lb; omega) hparse hch hw
          (by dsimp only [pa2, pa1, bug16CliRunPhys] at hphys_req hal_p ⊢; omega)
          (by dsimp only [sa2, sa1, bug16CliRunSlots] at hslots_req hal_s ⊢; omega)
          (by dsimp only [pa2, pa1, bug16CliRunPhys] at hphys_req hal_p ⊢; omega)
          (by dsimp only [sa2, sa1, bug16CliRunSlots] at hslots_req hal_s ⊢; omega)
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, hsimdD⟩ rfl rfl rfl rfl))

end CliRun

/-! ## 4. Clean `main` Wrapper (`+0x000 → +0x7ac → bug16_cli_run → +0xb28 → exit 1`) -/

private def RustVecU8BufTail (block : BitVec 64 → Nat → SepProp) (cap : Nat) (ptr : BitVec 64)
    (bs : List (BitVec 8)) : SepProp :=
  if cap = 0 then ⌜bs = [] ∧ ptr ≠ 0#64⌝
  else ⌜bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
      ptr.toNat + cap ≤ USER_VA_LIMIT ∧ ptr.toNat + cap ≤ 2 ^ 64⌝ ∗
    ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block ptr cap

private theorem rustVecU8Buf_open_ptsTo (block : BitVec 64 → Nat → SepProp) (cap : Nat)
    (ptr : BitVec 64) (bs : List (BitVec 8)) :
    RustVecU8Buf block cap ptr bs ⊢
      ⌜ptr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length ≤ cap⌝ ∗
      ptsTo ptr .full bs ∗ RustVecU8BufTail block cap ptr bs := by
  unfold RustVecU8Buf RustVecU8BufTail; by_cases hc : cap = 0
  · subst hc; simp only [↓reduceIte]; refine AtomSep.pure_elim fun ⟨hbs, hnz⟩ => ?_; subst hbs
    exact pure_sepConj_intro_left ⟨by have := ptr.isLt; simp; omega, Nat.zero_le _⟩
      (by rw [ptsTo_nil, emp_sepConj]; exact AtomSep.pure_intro ⟨rfl, hnz⟩)
  · simp only [hc, ↓reduceIte]; apply pure_sepConj_elim_left; intro ⟨hle, hc63, hnz, hal, hva, hbnd⟩
    exact pure_sepConj_intro_left ⟨by omega, hle⟩
      (Entails.trans (by sep_cancel)
        (sepConj_mono_right _ (pure_sepConj_intro_left ⟨hle, hc63, hnz, hal, hva, hbnd⟩ Entails.rfl)))

private theorem rustVecU8Buf_close_ptsTo (block : BitVec 64 → Nat → SepProp) (cap : Nat)
    (ptr : BitVec 64) (bs : List (BitVec 8)) :
    (ptsTo ptr .full bs ∗ RustVecU8BufTail block cap ptr bs) ⊢ RustVecU8Buf block cap ptr bs := by
  unfold RustVecU8Buf RustVecU8BufTail; by_cases hc : cap = 0
  · subst hc; simp only [↓reduceIte]; rw [AtomSep.sepConj_comm]
    apply pure_sepConj_elim_left; intro ⟨hbs, hnz⟩; subst hbs; rw [ptsTo_nil]
    exact AtomSep.pure_intro ⟨rfl, hnz⟩
  · simp only [hc, ↓reduceIte]; rw [AtomSep.sepConj_comm, sepConj_assoc]
    exact pure_sepConj_elim_left fun hp => pure_sepConj_intro_left hp (by sep_perm)

private theorem forget_err_frame (spF w40 w48 w58 : BitVec 64) {tail336 : List (BitVec 8)}
    (htail : tail336.length = 336) :
    (ptsTo (spF + 0x40#64) .full (leBytes64 w40) ∗ ptsTo (spF + 0x48#64) .full (leBytes64 w48) ∗
      ptsTo (spF + 0x58#64) .full (leBytes64 w58) ∗ ptsToUninit (spF + 0x60#64) 24 ∗
      ptsToUninit (spF + 0x78#64) 56 ∗ ptsToUninit (spF + 0xb0#64) 264 ∗
      ptsToU64 (spF + 0x1b8#64) .full vecNoneNicheWord ∗
      ptsTo ((spF + 0x1b8#64) + 8#64) .full tail336 ∗
      ptsToUninit (spF + 0x310#64) 320 ∗ ptsToUninit (spF + 0x450#64) 48) ⊢
      |==> (ptsToUninit (spF + 0x40#64) 16 ∗ ptsToUninit (spF + 0x58#64) 1064) := by
  have u1c0 := bupd_pts ((spF + 0x1b8#64) + 8#64) htail
  have h1 := ptsToUninit_split_segs (spF + 0x40#64) 16 [8, 8]
  have h2 := ptsToUninit_split_segs (spF + 0x58#64) 1064 [8, 24, 56, 264, 8, 336, 320, 48]
  simp only [LibsignalBinary.Proofs.Common.AtomSepHoareBase.UninitSegments,
    BitVec.add_assoc, BitVec.reduceAdd] at h1 h2 u1c0 ⊢
  rw [h1, h2]; unfold ptsToU64
  have := bupd_u64 (spF + 0x40#64) (v := w40); have := bupd_u64 (spF + 0x48#64) (v := w48)
  have := bupd_u64 (spF + 0x58#64) (v := w58); have := bupd_u64 (spF + 0x1b8#64) (v := vecNoneNicheWord)
  unfold ptsToU64 at *; sep_frame

private theorem msp_inspect {rb0 a b : MachineRegs} (h : MainSimdPreserved rb0 a)
    (hs : b.simd = a.simd) : MainSimdPreserved rb0 b := by
  unfold MainSimdPreserved at h ⊢; rwa [hs]

/-- Physical heap budget for `bug16MainRecvSpec`. -/
@[expose] def bug16MainPhys (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (bobSd1 : ProtoSessionData) (sc : ProtoChainData) : Nat :=
  4 * IO_STEP_PHYS + 2 * IO_CALL_PHYS + bug16CliRunPhys pops sops bobSd1 sc

/-- VA-slot budget for `bug16MainRecvSpec`. -/
@[expose] def bug16MainSlots (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (bobSd1 : ProtoSessionData) (sc : ProtoChainData) : Nat :=
  4 * IO_STEP_SLOTS + 2 * IO_CALL_SLOTS + bug16CliRunSlots pops sops bobSd1 sc

/-- `AbiSpec` for `main` (`pl.symAddr cliMainSym`) on the `Bug16` `recv <alice>` witness:
returns exit code `1#64`, empty `stdout` (`prevOut`), and `fsEntries .full dirtyEntries`! -/
@[expose] def bug16MainRecvSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (argv0Ptr : BitVec 64) (peerAddrText : String)
    (pairs : List (BitVec 64 × List (BitVec 8)))
    (coinsBs body prevOut : List (BitVec 8)) (w : B16Wit)
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := mainStackNeed m (bug16CliRunStack m pops sops)
  pre := fun rb =>
    let v : ValidCliArgv := .recv peerAddrText
    ⌜rb.x0 = BitVec.ofNat 64 (pairs.length + 1) ∧ rb.x1 = argv0Ptr ∧
      pairs.length = v.rawArgs.length ∧
      (∀ k (hk : k < pairs.length) (hk' : k < v.rawArgs.length),
        pairs[k].2 = bytesOfString v.rawArgs[k]) ∧
      (∀ a ∈ v.rawArgs, PrintableAsciiArg a) ∧ ArgvFitsInitialStack v.rawArgs ∧
      (argv0Ptr + 8#64).toNat + 8 * pairs.length ≤ 2 ^ 64 ∧
      w.entries (normalizePath (cStringOfBytes coinsPathBytes)) = some (.file coinsBs) ∧
      parseCliAddress uuidTryParse v.addrBytes = some (w.rName, w.rDev) ∧
      coinsBs.length ≤ FILE_CAP ∧ (3#8 :: body).length ≤ STDIN_CAP ∧
      bug16MainPhys pops sops w.bobSd1 w.sc ≤ physAvail ∧
      bug16MainSlots pops sops w.bobSd1 w.sc ≤ slotsAvail⌝ ∗
    CliArgvCstrsOwn (argv0Ptr + 8#64) pairs ∗ CoinsGlobalsOwn pl 1#64 0 ∗
    stdinStream (3#8 :: body) ∗ CliHwStorageInv pl ∗ fdCredit 1 ∗
    fsEntries .full w.entries ∗ stdoutStream prevOut ∗ m.Heap physAvail slotsAvail
  post := fun _ rbOut =>
    let addrTxt := addressTextBytes w.rName w.rDev
    let dirtyEntries := bug16WriteEntries w.entries sessionsDirBytes addrTxt w.serBytes
    ∃ₛ (pa' sa' : Nat) (cPtr : BitVec 64) (stdinRem : SepProp),
      ⌜physAvail - bug16MainPhys pops sops w.bobSd1 w.sc ≤ pa' ∧
        slotsAvail - bug16MainSlots pops sops w.bobSd1 w.sc ≤ sa' ∧
        rbOut.x0 = 1#64⌝ ∗
      m.Heap pa' sa' ∗ CoinsState pl .discarded cPtr coinsBs ∗ stdinRem ∗
      CliHwStorageInv pl ∗ fdCredit 1 ∗ fsEntries .full dirtyEntries ∗ stdoutStream prevOut

#derive_abi_frames bug16MainRecvSpec

/-- Verifies `main` (`pl.symAddr cliMainSym`) on the `Bug16` `recv <alice>` witness: exits with
`x0 = 1#64`, unchanged `stdout`, and `fsEntries .full dirtyEntries` committed on disk! -/
theorem bug16_cli_exec_main_recv_err_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortPre : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {F : ShaCompress} {K : MlKem} (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    {rd re rp rs abortRunEnv}
    (mainDeps : MainCalleeDeps onExit pl ctx m rd re rp rs (bug16CliRunStack m pops sops) abortRunEnv)
    (d : Bug16MdpDeps pl ctx m F K pops sops abortPre)
    (leafDeps : CliMainRunLeafDeps onExit pl ctx m)
    (hpksm : ∀ sretPtr slicePtr dq bs pa sa,
      AbiCallOk onExit (pl.symAddr pksmTryFromSym) ctx
        (pksmTryFromSpec m.Heap m.Block sretPtr slicePtr dq bs pa sa
          pops.tryFromPhys pops.tryFromSlots pops.callStack))
    (hsym_dec : pl.symAddr handshakeDecryptPrekeySym = pl.atomAddr bug16DecryptPrekeyAtom.id)
    (hcst8_ro : ctx ⊢ ptsTo (pl.atomAddr cst8Atom.id) .discarded sessionsDirBytes)
    (hcst8_bnd : (pl.atomAddr cst8Atom.id).toNat + sessionsDirBytes.length ≤ 2 ^ 64)
    (argv0Ptr : BitVec 64) (peerAddrText : String)
    (pairs : List (BitVec 64 × List (BitVec 8)))
    (coinsBs body prevOut addrBs : List (BitVec 8)) (w : B16Wit)
    (physAvail slotsAvail : Nat)
    (hvalid_id : DirValidRead w.entries [] [] addressFileBytes)
    (hdg : dirGetOpt w.entries [] [] addressFileBytes = some addrBs)
    (hutf : utf8Validate addrBs = none)
    (haddr : parseCliAddress uuidTryParse addrBs = some (w.lName, w.lDev))
    (hparse : pksmParse body = some w.pm) (hch : B16EmptyCh w)
    (hw : Bug16MdpWitnessHyps pops sops w) :
    AbiCallOk onExit (pl.symAddr cliMainSym) ctx
      (bug16MainRecvSpec m pops sops argv0Ptr peerAddrText pairs coinsBs body prevOut w
        physAvail slotsAvail) := by
  unfold cliMainSym; rw [mainDeps.placement.cli.sym_main]
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0_al; dsimp only [bug16MainRecvSpec]
  apply Reaches.assert_pure
    (φ := mainStackNeed m (bug16CliRunStack m pops sops) ≤ rb0.sp.toNat)
    (by dsimp only [StackBelow]; sep_frame); intro hsp0_bnd
  refine reaches_pure_4th fun ⟨hx0, hx1, hpairs_len, hpairs_bs, hascii, hfit, hargv_bnd,
      hcoins_ent, hparse_addr, hcoins_cap, hstdin_cap, hphys_all, hslots_all⟩ => ?_
  let v : ValidCliArgv := .recv peerAddrText
  let ctx' : SepProp := ctx ∗ CliArgvCstrsOwn (argv0Ptr + 8#64) pairs
  have deps' : MainCalleeDeps onExit pl ctx' m rd re rp rs (bug16CliRunStack m pops sops) abortRunEnv :=
    mainCalleeDeps_mono_ctx (sepConj_elim_left ctx (CliArgvCstrsOwn (argv0Ptr + 8#64) pairs)) mainDeps
  have hctx_argv : ctx' ⊢ CliArgvCstrsOwn (argv0Ptr + 8#64) pairs := sepConj_elim_right _ _
  have hne : 1 ≤ pairs.length := by simp [ValidCliArgv.rawArgs] at hpairs_len; omega
  have hn_le : pairs.length ≤ 2048 := by simp [ValidCliArgv.rawArgs] at hpairs_len; omega
  unfold bug16MainPhys at hphys_all; unfold bug16MainSlots at hslots_all
  let dirtyEntries := bug16WriteEntries w.entries sessionsDirBytes (addressTextBytes w.rName w.rDev) w.serBytes
  let postRes : MachineRegs → SepProp := fun rbOut =>
    ∃ₛ (pa' sa' : Nat) (cPtr : BitVec 64) (stdinRem : SepProp),
      ⌜physAvail - bug16MainPhys pops sops w.bobSd1 w.sc ≤ pa' ∧
        slotsAvail - bug16MainSlots pops sops w.bobSd1 w.sc ≤ sa' ∧
        rbOut.x0 = 1#64⌝ ∗
      m.Heap pa' sa' ∗ CoinsState pl .discarded cPtr coinsBs ∗ stdinRem ∗
      CliHwStorageInv pl ∗ fdCredit 1 ∗ fsEntries .full dirtyEntries ∗ stdoutStream prevOut
  refine reaches_perm (main_parse_valid_ok deps' v (rb0 := rb0) (argv0Ptr := argv0Ptr)
    (pairs := pairs) (physAvail := physAvail) (slotsAvail := slotsAvail)
    (rest := CoinsGlobalsOwn pl 1#64 0 ∗ stdinStream (3#8 :: body) ∗ CliHwStorageInv pl ∗
      fdCredit 1 ∗ fsEntries .full w.entries ∗ stdoutStream prevOut)
    (postRes := postRes)
    hsp0_al hsp0_bnd hx0 hx1 hpairs_len (fun k hk => hpairs_bs k hk (hpairs_len ▸ hk))
    hascii hfit hargv_bnd hctx_argv (by omega) (by omega)
    (fun hnone => by rw [hparse_addr] at hnone; cases hnone)
    (fun peerName peerDev hsome cstrBufPtr strBufPtr strCap pa1 sa1 rb550 hpa1 hsa1
        hs5 h29_5 h19_5 h20_5 h23_5 h24_5 hsm5 => ?_)) (by dsimp only [ctx']; sep_perm)
  have ⟨hpn, hpd⟩ : peerName = w.rName ∧ peerDev = w.rDev := by
    rw [hsome] at hparse_addr; simpa using hparse_addr
  subst peerName; subst peerDev
  refine reaches_perm (main_post_parse_to_7ac deps' v (rb0 := rb0) (rb550 := rb550)
    (cstrBufPtr := cstrBufPtr) (strBufPtr := strBufPtr) (strCap := strCap)
    (pa0 := pa1) (sa0 := sa1) (peerName := w.rName) (origStdin := 3#8 :: body) (peerDev := w.rDev)
    (entries := w.entries) (rawCoins? := some coinsBs) (pairs := pairs)
    (rest := CliHwStorageInv pl ∗ stdoutStream prevOut) (postRes := postRes)
    hsp0_al hsp0_bnd hne hn_le (by omega) (by omega) hcoins_ent
    hs5 h29_5 h19_5 h20_5 h23_5 h24_5 hsm5
    (fun hbad => by
      exfalso; rcases hbad with hnc | hnw
      · exact hnc hcoins_cap
      · simp [v, validWithinStdinCap] at hnw; simp only [List.length_cons] at hstdin_cap; omega)
    (fun _ _ hvs => by simp [v, validIsSend] at hvs)
    (fun _ _ _ inCap pa2 sa2 inPtr cPtr w40 w48 w58 rb7ac hic hpa2 hsa2
        hs7 a0 a1 a2 a3 a4 a19 a20 a22 a23 a24 a29 hsm7 => ?_)) (by sep_perm)
  have hmain_code : ctx' ⊢ CodeAtomLoaded mainAtom pl := deps'.mainCode
  have _ := deps'.placement.hrm.no_veneers mainAtom.id 0x7ac
  obtain ⟨_, hspF_al, hspF_ge, _, hspF_bnd⟩ := spF_props m (bug16CliRunStack m pops sops) hsp0_al hsp0_bnd
  set spF := rb0.sp - 1248#64
  obtain ⟨hsret_nz, hsret_al, hsret_bnd⟩ := spF_off_props 0x1b8 344 hspF_al hspF_ge hspF_bnd
  obtain ⟨hcall_nz, hcall_al, hcall_bnd⟩ := spF_off_props 0x78 56 hspF_al hspF_ge hspF_bnd
  obtain ⟨hst_nz, hst_al, hst_bnd⟩ := spF_off_props 0x310 320 hspF_al hspF_ge hspF_bnd
  have hrun_stk : bug16CliRunStack m pops sops ≤ mainStackRem m (bug16CliRunStack m pops sops) := by
    dsimp [mainStackRem]; omega
  have hcin_lt : inCap < 2 ^ 63 := by unfold STDIN_CAP at hic; omega
  have hbody_cap : body.length ≤ 2097152 := by
    unfold STDIN_CAP at hstdin_cap; simp only [List.length_cons] at hstdin_cap; omega
  have hin30 : (3#8 :: body).length < 2 ^ 30 := by unfold STDIN_CAP at hstdin_cap; omega
  dsimp only [v, validEffInput, ValidCliArgv.toCallVal, Option.getD] at a4 ⊢
  refine reaches_ent1 (rustVecU8Buf_open_ptsTo m.Block inCap inPtr (3#8 :: body))
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨hin_bnd, _⟩
  rw [regs_eq_of_fields rb7ac { rb7ac with
      sp := spF, x0 := spF + 0x1b8#64, x1 := spF + 0x78#64, x2 := spF + 0x310#64,
      x3 := inPtr, x4 := BitVec.ofNat 64 (3#8 :: body).length, x19 := cstrBufPtr,
      x20 := spF + 0x310#64, x22 := spF + 0x310#64, x23 := spF + 0x78#64,
      x24 := BitVec.ofNat 64 pairs.length, x29 := rb0.sp - 96#64 }
    (hsp := hs7) (h0 := a0) (h1 := a1) (h2 := a2) (h3 := a3) (h4 := a4) (h19 := a19)
    (h20 := a20) (h22 := a22) (h23 := a23) (h24 := a24) (h29 := a29)]
  have hpa_run : bug16CliRunPhys pops sops w.bobSd1 w.sc ≤ pa2 := by omega
  have hsa_run : bug16CliRunSlots pops sops w.bobSd1 w.sc ≤ sa2 := by omega
  sym_call (AbiCallOk.mono_ctx
    (sepConj_elim_left ctx (CliArgvCstrsOwn (argv0Ptr + 8#64) pairs))
    (bug16_cli_run_recv_prekey_err_ok m pops sops d leafDeps hpksm hsym_dec hcst8_ro hcst8_bnd
      mainDeps.placement mainDeps.loadedCtx mainDeps.runtimeCtx mainDeps.mallocCtx
      (spF + 0x1b8#64) (spF + 0x78#64) (spF + 0x310#64) inPtr cPtr .full .discarded
      addrBs body coinsBs w pa2 sa2 hvalid_id hdg hutf haddr hparse hch hw))
  have hsm7b0 := mainSimdPreserved_step hsm7 hcs; clear hcs
  dsimp only [CliRunResultOwn]
  sym_open_inv as ⟨pa3, sa3, tail336, hpa3, hsa3, _, htail336⟩
  refine reaches_ent1 (rustVecU8Buf_close_ptsTo m.Block inCap inPtr (3#8 :: body))
    (by sep_frame; exact Entails.rfl) ?_
  unfold ptsToU64; sym_steps 2; sym_branch hbr_err
  refine reaches_bupd_focus (forget_err_frame spF w40 w48 w58 htail336)
    (by unfold ptsToU64; sep_frame; exact Entails.rfl) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rbB28 hrbB28 => ?_
  exact reaches_perm (main_run_err_at_b28 (rb := rbB28) (cstrBufPtr := cstrBufPtr)
    (stdinPtr := inPtr) (stdinCap := inCap) (pa := pa3) (sa := sa3) (stdinBs := 3#8 :: body)
    (pairs := pairs)
    (rest := CoinsState pl .discarded cPtr coinsBs ∗ CliHwStorageInv pl ∗
      openatCap ∗ fsEntries .full dirtyEntries ∗ stdoutStream prevOut)
    (postRes := postRes)
    deps' hsp0_al hsp0_bnd hne hn_le hcin_lt
    (by rw [hrbB28]) (by rw [hrbB28]) (by rw [hrbB28]) (msp_inspect hsm7b0 (by rw [hrbB28]))
    (fun pa' rb' hle hr0 => by
      dsimp only [postRes, bug16MainPhys, bug16MainSlots]
      refine Entails.trans ?_ (sepExists_intro _ pa')
      refine Entails.trans ?_ (sepExists_intro _ sa3)
      refine Entails.trans ?_ (sepExists_intro _ cPtr)
      refine Entails.trans ?_ (sepExists_intro _ stdioOpenTok)
      exact pure_sepConj_intro_left ⟨by omega, by omega, hr0⟩ (by unfold openatCap; sep_perm))) (by sep_perm)

end BugInjection.Proofs.Computational.Bug16.MainRecv
