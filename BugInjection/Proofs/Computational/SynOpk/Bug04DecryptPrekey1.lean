/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Computational.PrekeyReject.MdpKit -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.SynOpk.Bug04Witness -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.SynOpk.Bug04Atoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.AllocShims
public import LibsignalBinary.Proofs.Runtime.Defs
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol2
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
import LibsignalBinary.Proofs.Cli.LinkBudgets
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import LibsignalBinary.Proofs.Cli.HandshakeClone0
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1
import ProofLib.ABI.FrameAuto

/-!
# `Synthetic/Bug04` Layouts, 536-Byte Outer Wrapper, & Stage 1 (`SynOpk.Bug04DecryptPrekey1`)

First part of the VDec proof for `Synthetic/Bug04` (`synthetic-keep-opk`), built on
`Common.MdpKit` with zero dependence on monolithic `CliHrmLoadedCtx` or `CliHrmPlacement`:
1. Bug04 future/arg layouts (`B04MdpFutureInitOwn`, `B04MdpArgsValid`, `B04PpiEnv`,
   `b04MdpClosureSpecFor`), twin transfers, and `.rodata` byte-equality lemmas.
2. `b04_outer_decrypt_prekey_536_ok`: 536-byte outer `decrypt_prekey` wrapper (`sub sp, #0x820`,
   `futPtr = sp + 8`, state byte `[sp, #0x2b4]`).
3. `b04_stage1_load_trust_promote_ok`: entry (`+0x0000`) -> `load_session = none` ->
   empty `SessionRecord` -> `is_trusted_identity = true` -> `promote_matching_session = false` ->
   `dealloc(33)` -> `pm.messageVersion ≠ 3` -> `+0x0d9c`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace BugInjection.Proofs.Computational.SynOpk.Bug04DecryptPrekey1

open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved AbiSpec AbiCallOk
  CodeAtomLoaded RODataAtomLoaded StackBelow stackBelow_free_uninit Reaches
  emp regsOwn ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToU128 ptsToUninit fdCredit fsEntries
  emp_sepConj sepConj_emp sepConj_comm sepConj_assoc sepConj_mono_left sepConj_mono_right
  sepConj_elim_right sepExists_intro sepExists_elim sepExists_mono sepExists_sepConj_right
  pure_sepConj_intro_left pure_sepConj_elim_left sepImp_intro sepImp_mp ptsTo_append
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (
  memcpyAtom memcpyUninitSpec memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage)
open CryptoVerification.SignalSession (realCrypto realPqxdhPrims)
open LibsignalBinary.Generated.Cli (
  cst8Atom lanon_003f00a79e91920624d59726495b7b90_51Atom
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord resultOkNeg2Word RustVecU8Own SessionRecordRawOwn SpeRuntimeVal
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (handshakeDecryptPrekeySym)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  addressTextBytes PreKeySignalMessageOwn CliAddressOwn DirOwn PollReadyVecResultOwn
  CliHwStorageInv
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (
  PromoteMatchingResultOwn BoxSliceRegsOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (
  publicKeySerializeSpec publicKeySerializeSpec_frameX16 publicKeySerializeSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol2 (
  sessionRecordPromoteMatchingSpec sessionRecordPromoteMatchingSpec_frameX16
  sessionRecordPromoteMatchingSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  StoresTraitVtablesLoaded sessionStoreVtAtom identityStoreVtAtom preKeyStoreVtAtom
  signedPreKeyStoreVtAtom kyberPreKeyStoreVtAtom
  loadSessionFutVtAtom isTrustedIdentityFutVtAtom
  noopRetSpec_frameX16 noopRetSpec_frameX30
  DirValidRead dirGetOpt sessionsDirBytes identitiesDirBytes
  evalLoadSession evalPeerIdentity LoadSessionPollResultOwn PollReadyBoolResultOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (
  loadSessionSpec isTrustedIdentitySpec loadSessionPollSpec isTrustedIdentityPollSpec
  boxed24AddrTraitSpec boxed24AddrTraitSpec_frameX16 boxed24AddrTraitSpec_frameX30
  isTrustedIdentitySpec_frameX16 isTrustedIdentitySpec_frameX30
  loadSessionPollSpec_frameX16 loadSessionPollSpec_frameX30
  isTrustedIdentityPollSpec_frameX16 isTrustedIdentityPollSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps CliExtStoresSpqr)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges CliHrmModelOps handshakeDecryptPrekeySpec)
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (shiftAtomAddr shiftAtomPl)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (
  pure_eq_emp ptsToU64_pair_eq reloc_vecU8 reloc_pair
)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 dealloc_no_refund_in_rt_ctx
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (
  RelocHead reloc_ptsTo_len relocHead_speAny split_ptsTo_word128
  reaches_ptsTo_lt_pow64 reaches_blr_call
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0
  word128OfBytesLE_leBytes128_pair_16 ptsToU128_pair_eq reaches_apply_sub
)
open LibsignalBinary.Proofs.Cli.StoresDropSpe (dropGlueSpeValSpec)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  dropGlueProcessPrekeyImplNoopSpec reaches_contradict_false reaches_pure_4th
)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (reaches_mat_uninit)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (
  MdpSavedRegs SimdV10To15Eq simdV10To15Eq_refl simdV10To15Eq_step
  BoxedFutRawOwn boxedFut24Addr_to_raw boxedFut32Trust_to_raw
  handshakeDecPrekeyPhys handshakeDecPrekeySlots handshakeDecPrekeyStack
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 (
  MdpArgs simdV10To15Eq_upd split_tail40_for_exit
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (
  MdpArgsBlock reaches_forget_at
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyOuter (
  MdpWakerCtxOwn MdpEnvOwn messageDecryptPrekeyClosureStack
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1 (
  regs_eq_of_fields reaches_pers_extract reaches_bupd_sub reaches_with_fut_vt neg3_add3_ne_zero
  split_tail40_words5 split_u64_1_4_2_1 ptsToU32_pair_u64
)
open BugInjection.Proofs.Computational.SynOpk.Ops (synOpkProtocolOps)
open BugInjection.Proofs.Computational.SynOpk.MdpCommon (
  memcpy_uninit_of_code reaches_with_sub liftSubSymOk liftSubAtomOk
)
open BugInjection.Proofs.Computational.PrekeyReject.MdpKit (
  mdp_vt_load_session mdp_vt_is_trusted mdp_drop_spe_val_ok bv8_le2_cases mdp_with_rodata
  mdp_simd_after_call cliAddressOwn_split_ref cliAddressOwn_of_ref publicKey_serialize_len
  split_bs360 fold_mdpArgsBlock_q leBytes128_append leBytes128_quad64_hi ptsTo32_pair16_split
  word64_cons_trunc8 repack_pksm_own join_bool_tail40 mdp_args70_pairs
  pack_empty_sessionRecordRaw
)
open BugInjection.Proofs.Computational.SynOpk.Bug04Atoms (
  bug04OuterAtom bug04MdpAtom bug04WakerVtId bug04DropSpeAtom bug04DropSpeJtAtom
  bug04DropPpiAtom bug04Cst16Off20Atom bug04Cst16Off30Atom bug04Lanon89Atom
  bug04DropSpeRemap bug04DropSpeAtom_twin_ok bug04DropSpeJtAtom_twin_ok
  b04OuterWin0000Atom b04OuterWin0000Atom_ok b04OuterWin0144Atom b04OuterWin0144Atom_ok
  b04Win0000Atom b04Win0000Atom_ok b04Win0164Atom b04Win0164Atom_ok
  b04Win0398Atom b04Win0398Atom_ok b04Win04b0Atom b04Win04b0Atom_ok
  b04Win0730Atom b04Win0730Atom_ok b04Win08c0Atom b04Win08c0Atom_ok
)

attribute [local irreducible] CliHwStorageInv mallocPhysCost mallocSlotsCost RuntimeLoadedCtx

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  noopRetSpec_frameX16 noopRetSpec_frameX30
  boxed24AddrTraitSpec_frameX16 boxed24AddrTraitSpec_frameX30
  isTrustedIdentitySpec_frameX16 isTrustedIdentitySpec_frameX30
  loadSessionPollSpec_frameX16 loadSessionPollSpec_frameX30
  isTrustedIdentityPollSpec_frameX16 isTrustedIdentityPollSpec_frameX30
  publicKeySerializeSpec_frameX16 publicKeySerializeSpec_frameX30
  sessionRecordPromoteMatchingSpec_frameX16 sessionRecordPromoteMatchingSpec_frameX30
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0
  word128OfBytesLE_leBytes128_pair_16

/-! ## 1. Bug04 Layouts, Twin Transfers, & `.rodata` Lemmas -/

/-- Bug04 future layout (`0x7c0` bytes, state byte at `+0x2ac`, trailing uninit `0x513` B). -/
@[expose] def B04MdpFutureInitOwn (pl : LinkPlacement)
    (futPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr csprngPtr : BitVec 64) :
    SepProp :=
  ptsToU64 futPtr .full ctPtr ∗
  ptsToU64 (futPtr + 0x08#64) .full remotePtr ∗
  ptsToU64 (futPtr + 0x10#64) .full localPtr ∗
  ptsToU64 (futPtr + 0x18#64) .full sessPtr ∗
  ptsToU64 (futPtr + 0x20#64) .full (pl.atomAddr sessionStoreVtAtom.id) ∗
  ptsToU64 (futPtr + 0x28#64) .full idPtr ∗
  ptsToU64 (futPtr + 0x30#64) .full (pl.atomAddr identityStoreVtAtom.id) ∗
  ptsToU64 (futPtr + 0x38#64) .full opkPtr ∗
  ptsToU64 (futPtr + 0x40#64) .full (pl.atomAddr preKeyStoreVtAtom.id) ∗
  ptsToU64 (futPtr + 0x48#64) .full spkPtr ∗
  ptsToU64 (futPtr + 0x50#64) .full (pl.atomAddr signedPreKeyStoreVtAtom.id) ∗
  ptsToU64 (futPtr + 0x58#64) .full kpkPtr ∗
  ptsToU64 (futPtr + 0x60#64) .full (pl.atomAddr kyberPreKeyStoreVtAtom.id) ∗
  ptsToU64 (futPtr + 0x68#64) .full csprngPtr ∗
  ptsToUninit (futPtr + 0x70#64) 0x23c ∗
  ptsToU8 (futPtr + 0x2ac#64) .full 0#8 ∗
  ptsToUninit (futPtr + 0x2ad#64) 0x513

/-- Bug04 `MdpArgsValid` with 8-byte aligned `futPtr` and `futPtr + 0x7c0 ≤ 2^64`. -/
@[expose] def B04MdpArgsValid (a : MdpArgs) : Prop :=
  a.pollSretPtr ≠ 0#64 ∧ a.pollSretPtr.toNat % 8 = 0 ∧ a.pollSretPtr.toNat + 48 ≤ 2 ^ 64 ∧
  a.futPtr ≠ 0#64 ∧ a.futPtr.toNat % 8 = 0 ∧ a.futPtr.toNat + 0x7c0 ≤ 2 ^ 64 ∧
  a.cxPtr ≠ 0#64 ∧ a.cxPtr.toNat % 8 = 0 ∧ a.cxPtr.toNat + 24 ≤ 2 ^ 64 ∧
  a.ctPtr ≠ 0#64 ∧ a.ctPtr.toNat % 8 = 0 ∧ a.ctPtr.toNat + 248 ≤ 2 ^ 64 ∧
  a.remoteAddrPtr ≠ 0#64 ∧ a.remoteAddrPtr.toNat % 8 = 0 ∧
  a.localAddrPtr ≠ 0#64 ∧ a.localAddrPtr.toNat % 8 = 0 ∧
  a.sessionStorePtr ≠ 0#64 ∧ a.sessionStorePtr.toNat % 8 = 0 ∧
  a.identityStorePtr ≠ 0#64 ∧ a.identityStorePtr.toNat % 8 = 0 ∧
  a.identityStorePtr.toNat + 80 ≤ 2 ^ 64 ∧
  a.preKeyStorePtr ≠ 0#64 ∧ a.preKeyStorePtr.toNat % 8 = 0 ∧
  a.signedPreKeyStorePtr ≠ 0#64 ∧ a.signedPreKeyStorePtr.toNat % 8 = 0 ∧
  a.kyberPreKeyStorePtr ≠ 0#64 ∧ a.kyberPreKeyStorePtr.toNat % 8 = 0 ∧
  a.kyberPreKeyStorePtr.toNat + 80 ≤ 2 ^ 64 ∧
  a.csprngPtr ≠ 0#64

/-- Bug04 `process_prekey_impl` live environment slots (`+0x2b0..+0x380`, `+0x3e0..+0x470`). -/
@[expose] def B04PpiEnv (pl : LinkPlacement) (a : MdpArgs) : SepProp :=
  ptsToUninit (a.futPtr + 0x2b0#64) 0x68 ∗
  ptsToU64 (a.futPtr + 0x318#64) .full a.remoteAddrPtr ∗
  ptsToUninit (a.futPtr + 0x320#64) 0x50 ∗
  ptsToU64 (a.futPtr + 0x370#64) .full (a.ctPtr + 0xc8#64) ∗
  ptsToUninit (a.futPtr + 0x378#64) 8 ∗
  ptsToU64 (a.futPtr + 0x3e0#64) .full a.kyberPreKeyStorePtr ∗
  ptsToU64 (a.futPtr + 0x3e8#64) .full (pl.atomAddr kyberPreKeyStoreVtAtom.id) ∗
  ptsToU64 (a.futPtr + 0x3f0#64) .full a.preKeyStorePtr ∗
  ptsToU64 (a.futPtr + 0x3f8#64) .full (pl.atomAddr preKeyStoreVtAtom.id) ∗
  ptsToU64 (a.futPtr + 0x400#64) .full a.identityStorePtr ∗
  ptsToU64 (a.futPtr + 0x408#64) .full (pl.atomAddr identityStoreVtAtom.id) ∗
  ptsToUninit (a.futPtr + 0x410#64) 0x40 ∗
  ptsToU64 (a.futPtr + 0x450#64) .full a.ctPtr ∗
  ptsToU64 (a.futPtr + 0x458#64) .full a.remoteAddrPtr ∗
  ptsToU64 (a.futPtr + 0x460#64) .full a.localAddrPtr ∗
  ptsToU64 (a.futPtr + 0x468#64) .full (a.futPtr + 0xe0#64)

/-- Bug04 closure `AbiSpec` (with `0x7c0`-byte future and state byte at `+0x2ac`). -/
@[expose] def b04MdpClosureSpecFor {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (hops : CliHrmModelOps) (abortEnv : SepProp)
    (pollSretPtr futPtr cxPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr
      csprngPtr wakerVt nextPtr : BitVec 64)
    (dqCt dqR dqL dqSpk dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (pm : PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := messageDecryptPrekeyClosureStack m pops sops
  pre := fun rb =>
    let res := hops.decPrekeyEval entries pm rName rDev lName lDev
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape
    ⌜rb.x0 = pollSretPtr ∧ rb.x1 = futPtr ∧ rb.x2 = cxPtr ∧
      B04MdpArgsValid
        { pollSretPtr, futPtr, cxPtr, ctPtr, remoteAddrPtr := remotePtr,
          localAddrPtr := localPtr, sessionStorePtr := sessPtr, identityStorePtr := idPtr,
          preKeyStorePtr := opkPtr, signedPreKeyStorePtr := spkPtr, kyberPreKeyStorePtr := kpkPtr,
          csprngPtr, wakerVt } ∧
      innerAddrs = pm.message.addresses ∧ (res.isPanic = true → dqFs = .full) ∧
      hops.decPrekeyDom entries pm rName rDev lName lDev
        chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape ∧
      handshakeDecPrekeyPhys pops sops pm.serialized.length ≤ physAvail ∧
      handshakeDecPrekeySlots pops sops pm.serialized.length ≤ slotsAvail⌝ ∗
    ptsToUninit pollSretPtr 48 ∗
    B04MdpFutureInitOwn pl futPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr
      csprngPtr ∗
    MdpWakerCtxOwn cxPtr wakerVt ∗
    MdpEnvOwn m ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr
      dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs rName rDev lName lDev
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail ∗
    (if res.isPanic then abortEnv else emp)
  post := fun _ _ =>
    match hops.decPrekeyEval entries pm rName rDev lName lDev
        chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape with
    | .panic => ⌜False⌝
    | .err =>
      ∃ₛ (pa sa : Nat) (c1 c2 c4 c5 c6 c7 : DirChanges) (np' : BitVec 64) (tp' : List (BitVec 8)),
        ⌜physAvail - handshakeDecPrekeyPhys pops sops pm.serialized.length ≤ pa ∧
          slotsAvail - handshakeDecPrekeySlots pops sops pm.serialized.length ≤ sa⌝ ∗
        PollReadyVecResultOwn m.Block pollSretPtr none ∗
        ptsToUninit futPtr 0x2ac ∗ ptsToU8 (futPtr + 0x2ac#64) .full 1#8 ∗
        ptsToUninit (futPtr + 0x2ad#64) 0x513 ∗
        MdpWakerCtxOwn cxPtr wakerVt ∗
        MdpEnvOwn m ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr np'
          dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs rName rDev lName lDev
          c1 c2 chSpk c4 c5 c6 c7 tp' pa sa
    | .ok (pt, c1, c2, c4, c5, c6, c7) =>
      ∃ₛ (pa sa : Nat) (np' : BitVec 64) (tp' : List (BitVec 8)),
        ⌜physAvail - handshakeDecPrekeyPhys pops sops pm.serialized.length ≤ pa ∧
          slotsAvail - handshakeDecPrekeySlots pops sops pm.serialized.length ≤ sa⌝ ∗
        PollReadyVecResultOwn m.Block pollSretPtr (some pt) ∗
        ptsToUninit futPtr 0x2ac ∗ ptsToU8 (futPtr + 0x2ac#64) .full 1#8 ∗
        ptsToUninit (futPtr + 0x2ad#64) 0x513 ∗
        MdpWakerCtxOwn cxPtr wakerVt ∗
        MdpEnvOwn m ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr np'
          dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs rName rDev lName lDev
          c1 c2 chSpk c4 c5 c6 c7 tp' pa sa

#derive_abi_frames b04MdpClosureSpecFor

theorem b04_drop_ppi_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (futPtr : BitVec 64) (dq : Dfrac) (state : BitVec 8)
    (hcode : ctx ⊢ CodeAtomLoaded bug04DropPpiAtom pl) :
    AbiCallOk onExit (pl.atomAddr bug04DropPpiAtom.id) ctx
      (dropGlueProcessPrekeyImplNoopSpec futPtr dq state) := by
  have _ := hcode
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [dropGlueProcessPrekeyImplNoopSpec]; sym_open_inv as ⟨hx0, hst⟩; subst hx0
  rcases bv8_le2_cases hst with rfl | rfl | rfl <;>
    (sym_stack_alloc 48; sym_steps; sym_stack_free; sym_ret)

theorem b04_drop_spe_val_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (selfPtr : BitVec 64) (rv : SpeRuntimeVal) (pa sa : Nat)
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hcode : ctx ⊢ CodeAtomLoaded bug04DropSpeAtom pl)
    (hjt : ctx ⊢ RODataAtomLoaded bug04DropSpeJtAtom pl) :
    AbiCallOk onExit (pl.atomAddr bug04DropSpeAtom.id) ctx
      (dropGlueSpeValSpec m.Heap m.Block selfPtr rv pa sa m.freeStackNeed) :=
  mdp_drop_spe_val_ok m bug04DropSpeAtom bug04DropSpeJtAtom bug04DropSpeRemap
    (by decide) rfl (by decide) bug04DropSpeAtom_twin_ok bug04DropSpeJtAtom_twin_ok
    selfPtr rv pa sa hplR hno_ven hrt hm hcode hjt

theorem b04_cst16_off20_bytes_eq :
    bug04Cst16Off20Atom.bytes = leBytes64 0#64 ++ leBytes64 vecNoneNicheWord := by decide

theorem b04_cst16_off30_bytes_eq :
    bug04Cst16Off30Atom.bytes = leBytes64 0x8000000000000018#64 ++ leBytes64 21#64 := by decide

theorem b04_lanon89_bytes_len : bug04Lanon89Atom.bytes.length = 21 := by decide

/-! ## 2. 536-Byte Outer `decrypt_prekey` Wrapper (`b04_outer_decrypt_prekey_536_ok`) -/

private theorem b04_reloc_pollReadyVec (block : BitVec 64 → Nat → SepProp)
    (opt : Option (List (BitVec 8))) :
    RelocHead (fun p => PollReadyVecResultOwn block p opt) 40
      (fun w => w ≠ (-3#64 : BitVec 64)) := by
  cases opt with
  | none =>
    intro src dst hdst; dsimp only [PollReadyVecResultOwn]
    refine Entails.trans (relocHead_speAny block src dst hdst)
      (sepExists_mono fun w0 => sepExists_mono fun t40 =>
        pure_sepConj_elim_left fun ⟨hw, hl40⟩ => pure_sepConj_intro_left ⟨hw.2, hl40⟩ Entails.rfl)
  | some pt =>
    intro src dst hdst; dsimp only [PollReadyVecResultOwn]
    refine sepExists_elim fun pad16 => pure_sepConj_elim_left fun ⟨_, hl16⟩ => ?_
    have hr : (RustVecU8Own block (src + 8#64) .full pt ∗ ptsTo (src + 32#64) .full pad16) ⊢
        ∃ₛ t40 : List (BitVec 8), ⌜t40.length = 40⌝ ∗ ptsTo (src + 8#64) .full t40 ∗
          (ptsTo (dst + 8#64) .full t40 -∗
            (RustVecU8Own block (dst + 8#64) .full pt ∗ ptsTo (dst + 32#64) .full pad16)) := by
      simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
        reloc_pair (reloc_vecU8 block .full pt) (reloc_ptsTo_len .full pad16 16 hl16)
          (src + 8#64) (dst + 8#64) (by bv_omega)
    refine Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono_right (ptsToU64 src .full resultOkNeg2Word) hr) ?_)
    rw [sepExists_sepConj_right]; refine sepExists_elim fun t40 => ?_
    refine Entails.trans (by sep_perm : _ ⊢ ⌜t40.length = 40⌝ ∗
        (ptsToU64 src .full resultOkNeg2Word ∗ ptsTo (src + 8#64) .full t40 ∗
          (ptsTo (dst + 8#64) .full t40 -∗
            (RustVecU8Own block (dst + 8#64) .full pt ∗ ptsTo (dst + 32#64) .full pad16))))
      (pure_sepConj_elim_left fun hl40 => ?_)
    refine Entails.trans ?_ (sepExists_intro _ resultOkNeg2Word)
    refine Entails.trans ?_ (sepExists_intro _ t40)
    refine pure_sepConj_intro_left ⟨by decide, hl40⟩
      (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
    refine Entails.trans ?_ (sepExists_intro _ pad16)
    refine pure_sepConj_intro_left ⟨hdst, hl16⟩
      (Entails.trans (by sep_perm)
        (sepConj_mono_right _ (sepImp_mp (ptsTo (dst + 8#64) .full t40) _)))

@[local simp] private theorem b04_readSlice_zero_leBytes64_pair (a b : BitVec 64) :
    AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := rfl
@[local simp] private theorem b04_word64OfBytesLE_leBytes64_pair_0 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 0 = a := by simp
@[local simp] private theorem b04_word64OfBytesLE_leBytes64_pair_8 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 8 = b := by simp

private theorem b04_ptsTo_u64_tail40_eq_u128x3 (p w0 : BitVec 64) {bs40 : List (BitVec 8)}
    (hl40 : bs40.length = 40) :
    (ptsToU64 p .full w0 ∗ ptsTo (p + 8#64) .full bs40) =
      (ptsToU128 p .full (word128OfBytesLE (leBytes64 w0 ++ bs40) 0) ∗
        ptsToU128 (p + 16#64) .full (word128OfBytesLE ((leBytes64 w0 ++ bs40).drop 16) 0) ∗
        ptsToU128 (p + 32#64) .full (word128OfBytesLE ((leBytes64 w0 ++ bs40).drop 32) 0)) := by
  have hl48 : (leBytes64 w0 ++ bs40).length = 48 := by simp [hl40]
  have happ := (ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 w0) (bs2 := bs40) (by simp [hl40])).symm
  dsimp only [ptsToU64]
  rw [show (leBytes64 w0).length = 8 from rfl, show p + BitVec.ofNat 64 8 = p + 8#64 from rfl] at happ
  rw [happ, split_ptsTo_word128 p (n := 32) hl48, split_ptsTo_word128 (p + 16#64) (n := 16) (by simp [hl48]),
      split_ptsTo_word128 ((p + 16#64) + 16#64) (n := 0) (by simp [hl48]),
      show List.drop 16 (List.drop 16 (List.drop 16 (leBytes64 w0 ++ bs40))) = [] by simp [hl48],
      AtomSep.ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]

private theorem b04_outer_epilogue_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {rb0 rAfterCl : MachineRegs} {rem : Nat} {sretPtr : BitVec 64}
    {optPt : Option (List (BitVec 8))} {Frame Out : SepProp}
    (houter : ctx ⊢ CodeAtomLoaded bug04OuterAtom pl)
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 2128 ≤ rb0.sp.toNat)
    (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hsp : rAfterCl.sp = rb0.sp - 0x850#64) (hx19 : rAfterCl.x19 = sretPtr)
    (hx29 : rAfterCl.x29 = (rb0.sp - 0x850#64) + 0x820#64)
    (hcs_mid : rAfterCl.x22 = rb0.x22 ∧ rAfterCl.x23 = rb0.x23 ∧ rAfterCl.x24 = rb0.x24 ∧
      rAfterCl.x25 = rb0.x25 ∧ rAfterCl.x26 = rb0.x26 ∧ rAfterCl.x27 = rb0.x27)
    (hsimd : rAfterCl.simd.v8.truncate 64 = rb0.simd.v8.truncate 64 ∧
      rAfterCl.simd.v9.truncate 64 = rb0.simd.v9.truncate 64 ∧
      rAfterCl.simd.v10.truncate 64 = rb0.simd.v10.truncate 64 ∧
      rAfterCl.simd.v11.truncate 64 = rb0.simd.v11.truncate 64 ∧
      rAfterCl.simd.v12.truncate 64 = rb0.simd.v12.truncate 64 ∧
      rAfterCl.simd.v13.truncate 64 = rb0.simd.v13.truncate 64 ∧
      rAfterCl.simd.v14.truncate 64 = rb0.simd.v14.truncate 64 ∧
      rAfterCl.simd.v15.truncate 64 = rb0.simd.v15.truncate 64)
    (hwand : PollReadyVecResultOwn m.Block sretPtr optPt ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 0x850#64
    Reaches onExit ((shiftAtomPl pl bug04OuterAtom.id b04OuterWin0000Atom.id 0).atomAddr b04OuterWin0000Atom.id + 0x68#64)
      (CodeAtomLoaded b04OuterWin0000Atom (shiftAtomPl pl bug04OuterAtom.id b04OuterWin0000Atom.id 0) ∗
        ctx ∗ regsOwn rAfterCl ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗
        PollReadyVecResultOwn m.Block (spF + 0x7e8#64) optPt ∗
        ptsToU64 spF .full 0#64 ∗
        ptsToUninit (spF + 0x08#64) 0x2ac ∗ ptsToU8 (spF + 0x2b4#64) .full 1#8 ∗
        ptsToUninit (spF + 0x2b5#64) 0x513 ∗
        MdpWakerCtxOwn (spF + 0x7c8#64) (pl.atomAddr bug04WakerVtId) ∗
        ptsToUninit (spF + 0x7e0#64) 8 ∗ ptsToUninit (spF + 0x818#64) 8 ∗
        ptsTo (spF + 0x820#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (spF + 0x830#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x21) ∗
        ptsTo (spF + 0x840#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
        Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 2128) ∗ Out) := by
  intro spF
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; clear * - hsp0 hf_le; bv_omega
  refine reaches_apply_sub (b04_reloc_pollReadyVec m.Block optPt (spF + 0x7e8#64) sretPtr hsret_48)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨w0, t40, hw0_ne3, hl40⟩
  rw [regs_eq_of_fields rAfterCl
    { rAfterCl with sp := spF, x19 := sretPtr, x29 := spF + 0x820#64 }
    (hsp := hsp) (h19 := hx19) (h29 := hx29)]
  sym_steps 2; sym_branch hne3; swap
  · exact False.elim (neg3_add3_ne_zero hw0_ne3 (by simpa using hne3))
  sym_bind_regs r158
  mdp_exit_to bug04OuterAtom.id ctx 0x0158#64
  have hpack_src := b04_ptsTo_u64_tail40_eq_u128x3 (spF + 0x7e8#64) w0 hl40
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_src
  sep_rw [Entails.of_eq hpack_src]
  mdp_split_uninit sretPtr [32, 16]
  refine reaches_with_sub bug04OuterAtom b04OuterWin0144Atom 0x0144 0x14 houter hno_ven
    b04OuterWin0144Atom_ok rfl (by sep_frame; exact Entails.rfl) fun hsub144 _ => ?_
  have _ := hsub144
  sym_steps 16
  dsimp only [MdpWakerCtxOwn]
  mdp_forget_u64s (spF + 0x7c8#64) [_, _, _]
  mdp_forget [(spF, 8), (spF + 0x2b4#64, 1), (spF + 0x7e8#64, 16), (spF + 0x7f8#64, 16),
    (spF + 0x808#64, 16), (spF + 0x820#64, 16), (spF + 0x830#64, 16), (spF + 0x840#64, 16)]
  mdp_merge_uninit spF [8, 0x2ac, 1, 0x513, 24, 8, 16, 16, 16, 8, 16, 16, 16]
  refine reaches_apply_sub
    (Entails.of_eq (stackBelow_free_uninit (sp := rb0.sp) (rem := rem) (frame := 2128) hf_le))
    (by sep_frame; exact Entails.rfl) ?_
  have hsret_unp := (ptsToU128_pair_eq sretPtr
    (word128OfBytesLE (leBytes64 w0 ++ t40) 0)
    (word128OfBytesLE ((leBytes64 w0 ++ t40).drop 16) 0)).symm
  have hsret_reasm := (b04_ptsTo_u64_tail40_eq_u128x3 sretPtr w0 hl40).symm
  dsimp only [ptsToU128] at hsret_unp hsret_reasm
  sep_rw [Entails.of_eq hsret_unp, Entails.of_eq hsret_reasm]
  have hout : (((ptsToU64 sretPtr .full w0 ∗ ptsTo (sretPtr + 8#64) .full t40) ∗
      ((ptsToU64 sretPtr .full w0 ∗ ptsTo (sretPtr + 8#64) .full t40) -∗
        PollReadyVecResultOwn m.Block sretPtr optPt)) ∗ Frame) ⊢ Out :=
    Entails.trans (sepConj_mono_left Frame (Entails.trans (Entails.of_eq (sepConj_comm _ _)) (sepImp_mp _ _))) hwand
  refine reaches_apply_sub hout (by sep_frame; exact Entails.rfl) ?_
  sym_steps 1; sym_bind_regs rRet
  rcases hcs_mid with ⟨e22, e23, e24, e25, e26, e27⟩
  rcases hsimd with ⟨ed8, ed9, ed10, ed11, ed12, ed13, ed14, ed15⟩
  have hcs : CalleeSavedPreserved rb0 rRet :=
    { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := e22, x23_eq := e23, x24_eq := e24,
      x25_eq := e25, x26_eq := e26, x27_eq := e27, x28_eq := rfl, x29_eq := rfl,
      sp_eq := by dsimp only [rRet, r158, spF]; clear * - hf_le; bv_omega,
      d8_eq := ed8, d9_eq := ed9, d10_eq := ed10, d11_eq := ed11,
      d12_eq := ed12, d13_eq := ed13, d14_eq := ed14, d15_eq := ed15 }
  refine Reaches.mono_post (fun _ => sepConj_mono_right _ ?_) (Reaches.refl onExit rb0.x30 _)
  refine Entails.trans (by sep_frame : _ ⊢ regsOwn rRet ∗ StackBelow rb0.sp (rem + 2128) ∗ Out) ?_
  exact Entails.trans (pure_sepConj_intro_left hcs Entails.rfl)
    (sepExists_intro (fun r => ⌜CalleeSavedPreserved rb0 r⌝ ∗ regsOwn r ∗ StackBelow rb0.sp (rem + 2128) ∗ Out) rRet)

theorem b04_outer_decrypt_prekey_536_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (hops : CliHrmModelOps) (abortEnv : SepProp)
    (sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr : BitVec 64)
    (dqCt dqR dqL dqSpk dqFs dqTape dqSp : Dfrac) (entries : FsPath → Option FsEntry)
    (pm : PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hsym : pl.symAddr handshakeDecryptPrekeySym = pl.atomAddr bug04OuterAtom.id)
    (houter : ctx ⊢ CodeAtomLoaded bug04OuterAtom pl)
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hclosure : ∀ pollSretPtr futPtr cxPtr csprngPtr,
      AbiCallOk onExit (pl.atomAddr bug04MdpAtom.id) ctx
        (b04MdpClosureSpecFor m pops sops hops abortEnv
          pollSretPtr futPtr cxPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr
          csprngPtr (pl.atomAddr bug04WakerVtId) nextPtr
          dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs rName rDev lName lDev
          chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail))
    (hphys : handshakeDecPrekeyPhys pops sops pm.serialized.length ≤ hops.hrmPhys pm.serialized.length := by omega)
    (hslots : handshakeDecPrekeySlots pops sops pm.serialized.length ≤ hops.hrmSlots pm.serialized.length := by omega)
    (hstack : handshakeDecPrekeyStack m pops sops ≤ hops.hrmStack := by omega) :
    AbiCallOk onExit (pl.symAddr handshakeDecryptPrekeySym) ctx
      (handshakeDecryptPrekeySpec m hops abortEnv
        sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr
        dqCt dqR dqL dqSpk dqFs dqTape dqSp entries pm innerAddrs rName rDev lName lDev
        chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail) := by
  rw [hsym]; apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [handshakeDecryptPrekeySpec]
  refine reaches_pure_4th fun ⟨hr8, hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr7,
    hsret_ne, hsret_al, hsret_48, hct_ne, hct_al, hrem_ne, hrem_al, hloc_ne, hloc_al,
    hsess_ne, hsess_al, hid_ne, hid_al, hid_80, hopk_ne, hopk_al, hspk_ne, hspk_al,
    hkpk_ne, hkpk_al, hkpk_80, hia, hpan_dq, hdom, hphys_le, hslots_le⟩ => ?_
  have hct_248_ex : PreKeySignalMessageOwn m.Block ctPtr dqCt pm innerAddrs ⊢
      ⌜ctPtr.toNat + 248 ≤ 2 ^ 64⌝ ∗ PreKeySignalMessageOwn m.Block ctPtr dqCt pm innerAddrs := by
    unfold PreKeySignalMessageOwn; refine sepExists_elim fun pad7 => pure_sepConj_elim_left fun hp => ?_
    refine pure_sepConj_intro_left hp.1 (Entails.trans ?_ (sepExists_intro _ pad7))
    rw [pure_eq_emp hp, emp_sepConj]; exact Entails.rfl
  refine reaches_apply_sub hct_248_ex (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨hct_248⟩
  let stackArgs := leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++ leBytes64 spkPtr ++
    leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 kpkPtr ++
    leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id)
  refine reaches_ptsTo_lt_pow64 (ptr := rb0.sp) (dq := dqSp) (bs := stackArgs)
    (by sep_frame; exact Entails.rfl) fun hsp0_hi => ?_
  apply Reaches.assert_pure (φ := hops.hrmStack ≤ rb0.sp.toNat) (by dsimp only [StackBelow]; sep_frame)
  intro hsp_ge_hrm
  have hst_ge : 2128 + messageDecryptPrekeyClosureStack m pops sops ≤ hops.hrmStack := by
    dsimp only [handshakeDecPrekeyStack, messageDecryptPrekeyClosureStack] at hstack ⊢
    clear * - hstack; omega
  have hf_le : 2128 ≤ rb0.sp.toNat := by clear * - hsp_ge_hrm hst_ge; omega
  have hstack_sp : StackBelow rb0.sp hops.hrmStack ⊢
      StackBelow (rb0.sp - 0x850#64) (hops.hrmStack - 2128) ∗ ptsToUninit (rb0.sp - 0x850#64) 2128 := by
    conv_lhs =>
      rw [show hops.hrmStack = (hops.hrmStack - 2128) + 2128 by clear * - hst_ge; omega,
        ← stackBelow_free_uninit (sp := rb0.sp) (rem := hops.hrmStack - 2128) (frame := 2128) hf_le]
    exact Entails.rfl
  refine reaches_apply_sub hstack_sp (by sep_frame; exact Entails.rfl) ?_
  let spF := rb0.sp - 0x850#64
  let futPtr := spF + 0x08#64
  let cxPtr := spF + 0x7c8#64
  let pollSretPtr := spF + 0x7e8#64
  let csprngPtr := spF + 0x81f#64
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; clear * - hsp0 hf_le; bv_omega
  have hspF_bnd : spF.toNat + 0x850 ≤ 2 ^ 64 := by dsimp only [spF]; clear * - hf_le; bv_omega
  have hargs_in : ptsTo rb0.sp dqSp stackArgs =
      (ptsTo rb0.sp dqSp
        ((leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++ leBytes64 spkPtr) ++
          (leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 kpkPtr)) ∗
        ptsToU64 (rb0.sp + 0x20#64) dqSp (pl.atomAddr kyberPreKeyStoreVtAtom.id)) := by
    have ha := ptsTo_append (addr := rb0.sp) (dq := dqSp)
      (bs1 := (leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++ leBytes64 spkPtr) ++
        (leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 kpkPtr))
      (bs2 := leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id)) (by simp)
    dsimp only [stackArgs, ptsToU64]
    simp only [List.append_assoc, List.length_append, show ∀ x, (leBytes64 x).length = 8 by simp,
      Nat.reduceAdd] at ha ⊢
    exact ha
  sep_rw [Entails.of_eq hargs_in]
  mdp_split_uninit spF [8, 16, 16, 16, 16, 16, 16, 16, 0x23c, 1, 0x513, 16, 8, 8, 48, 8, 16, 16, 16]
  rw [show spF + 0x820#64 = rb0.sp - 48#64 by dsimp only [spF]; clear * - hf_le; bv_omega,
      show spF + 0x830#64 = (rb0.sp - 48#64) + 16#64 by dsimp only [spF]; clear * - hf_le; bv_omega,
      show spF + 0x840#64 = (rb0.sp - 48#64) + 32#64 by dsimp only [spF]; clear * - hf_le; bv_omega,
      show spF + 0x7c8#64 = (rb0.sp - 48#64) - 88#64 by dsimp only [spF]; clear * - hf_le; bv_omega,
      show spF + 0x7d8#64 = (rb0.sp - 48#64) - 72#64 by dsimp only [spF]; clear * - hf_le; bv_omega]
  rw [← BitVec.add_zero (pl.atomAddr bug04OuterAtom.id)]
  refine reaches_with_sub bug04OuterAtom b04OuterWin0000Atom 0x0000 0 houter hno_ven
    b04OuterWin0000Atom_ok rfl (by sep_frame; exact Entails.rfl) fun hsub0 hven0 => ?_
  have _ := hsub0; have _ := hven0 b04OuterWin0000Atom.id 0x64
  rw [regs_eq_of_fields rb0
    { rb0 with x0 := ctPtr, x1 := remotePtr, x2 := localPtr, x3 := sessPtr,
               x4 := pl.atomAddr sessionStoreVtAtom.id, x5 := idPtr,
               x6 := pl.atomAddr identityStoreVtAtom.id, x7 := opkPtr, x8 := sretPtr }
    (h0 := hr0) (h1 := hr1) (h2 := hr2) (h3 := hr3) (h4 := hr4)
    (h5 := hr5) (h6 := hr6) (h7 := hr7) (h8 := hr8)]
  sym_steps to 0x14
  rw [show (rb0.sp - 48#64) - 0x820#64 = spF by dsimp only [spF]; clear * - hf_le; bv_omega]
  sym_steps to 0x64
  rw [show rb0.sp - 48#64 - 88#64 = spF + 0x7c8#64 by dsimp only [spF]; clear * - hf_le; bv_omega,
      show rb0.sp - 48#64 - 72#64 = spF + 0x7d8#64 by dsimp only [spF]; clear * - hf_le; bv_omega,
      show (rb0.sp - 48#64) + 16#64 = spF + 0x830#64 by dsimp only [spF]; clear * - hf_le; bv_omega,
      show (rb0.sp - 48#64) + 32#64 = spF + 0x840#64 by dsimp only [spF]; clear * - hf_le; bv_omega]
  have hfut_fold :
      (ptsTo (spF + 0x08#64) .full (leBytes64 ctPtr ++ leBytes64 remotePtr) ∗
        ptsTo (spF + 0x18#64) .full (leBytes64 localPtr ++ leBytes64 sessPtr) ∗
        ptsTo (spF + 0x28#64) .full (leBytes64 (pl.atomAddr sessionStoreVtAtom.id) ++ leBytes64 idPtr) ∗
        ptsTo (spF + 0x38#64) .full (leBytes64 (pl.atomAddr identityStoreVtAtom.id) ++ leBytes64 opkPtr) ∗
        ptsTo (spF + 0x48#64) .full (leBytes128 (spkPtr ++ pl.atomAddr preKeyStoreVtAtom.id)) ∗
        ptsTo (spF + 0x58#64) .full (leBytes128 (word128OfBytesLE
          (leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++
            (leBytes64 spkPtr ++ (leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 kpkPtr))) 16)) ∗
        ptsTo (spF + 0x68#64) .full (leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id) ++ leBytes64 csprngPtr) ∗
        ptsToUninit (spF + 0x78#64) 0x23c ∗
        ptsTo (spF + 0x2b4#64) .full [BitVec.truncate 8 0#64] ∗
        ptsToUninit (spF + 0x2b5#64) 0x513) =
      B04MdpFutureInitOwn pl futPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr
        csprngPtr := by
    dsimp only [B04MdpFutureInitOwn, futPtr]
    rw [leBytes128_append, leBytes128_quad64_hi, show BitVec.truncate 8 0#64 = 0#8 from rfl,
      ← ptsToU64_pair_eq (spF + 0x08#64), ← ptsToU64_pair_eq (spF + 0x18#64),
      ← ptsToU64_pair_eq (spF + 0x28#64), ← ptsToU64_pair_eq (spF + 0x38#64),
      ← ptsToU64_pair_eq (spF + 0x48#64), ← ptsToU64_pair_eq (spF + 0x58#64),
      ← ptsToU64_pair_eq (spF + 0x68#64)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc, ptsToU8]
  have hcx_fold :
      (ptsTo (spF + 0x7c8#64) .full
          (leBytes64 (pl.atomAddr bug04WakerVtId) ++ leBytes64 (pl.atomAddr bug04WakerVtId)) ∗
        ptsToU64 (spF + 0x7d8#64) .full 0#64) =
      MdpWakerCtxOwn cxPtr (pl.atomAddr bug04WakerVtId) := by
    dsimp only [MdpWakerCtxOwn, cxPtr]
    rw [← ptsToU64_pair_eq (spF + 0x7c8#64)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  have h_waker_eq : (shiftAtomPl pl bug04OuterAtom.id b04OuterWin0000Atom.id 0).atomAddr bug04WakerVtId =
      pl.atomAddr bug04WakerVtId := by
    simp only [shiftAtomPl, shiftAtomAddr,
      show (bug04WakerVtId == b04OuterWin0000Atom.id) = false by decide,
      Bool.false_eq_true, ↓reduceIte]
  rw [h_waker_eq,
      show rb0.sp - 48#64 - 1#64 = csprngPtr by dsimp only [csprngPtr, spF]; clear * - hf_le; bv_omega,
      show rb0.sp - 48#64 - 56#64 = pollSretPtr by dsimp only [pollSretPtr, spF]; clear * - hf_le; bv_omega]
  have h_saved0 : rb0.sp - 48#64 = spF + 0x820#64 := by dsimp only [spF]; clear * - hf_le; bv_omega
  sep_rw [show ptsTo (rb0.sp - 48#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) =
      ptsTo (spF + 0x820#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) by rw [h_saved0]]
  dsimp only [ptsToU64, ptsToU8] at hfut_fold hcx_fold
  sep_rw [Entails.of_eq hfut_fold, Entails.of_eq hcx_fold]
  have hvalid : B04MdpArgsValid
      { pollSretPtr, futPtr, cxPtr, ctPtr, remoteAddrPtr := remotePtr,
        localAddrPtr := localPtr, sessionStorePtr := sessPtr, identityStorePtr := idPtr,
        preKeyStorePtr := opkPtr, signedPreKeyStorePtr := spkPtr, kyberPreKeyStorePtr := kpkPtr,
        csprngPtr, wakerVt := pl.atomAddr bug04WakerVtId } :=
    ⟨by dsimp only [pollSretPtr]; clear * - hspF_bnd; bv_omega,
     by dsimp only [pollSretPtr]; clear * - hspF_al hspF_bnd; bv_omega,
     by dsimp only [pollSretPtr]; clear * - hspF_bnd; bv_omega,
     by dsimp only [futPtr]; clear * - hspF_bnd; bv_omega,
     by dsimp only [futPtr]; clear * - hspF_al hspF_bnd; bv_omega,
     by dsimp only [futPtr]; clear * - hspF_bnd; bv_omega,
     by dsimp only [cxPtr]; clear * - hspF_bnd; bv_omega,
     by dsimp only [cxPtr]; clear * - hspF_al hspF_bnd; bv_omega,
     by dsimp only [cxPtr]; clear * - hspF_bnd; bv_omega,
     hct_ne, hct_al, hct_248, hrem_ne, hrem_al, hloc_ne, hloc_al, hsess_ne, hsess_al,
     hid_ne, hid_al, hid_80, hopk_ne, hopk_al, hspk_ne, hspk_al, hkpk_ne, hkpk_al, hkpk_80,
     by dsimp only [csprngPtr]; clear * - hspF_bnd; bv_omega⟩
  have hpa_cl : handshakeDecPrekeyPhys pops sops pm.serialized.length ≤ physAvail := Nat.le_trans hphys hphys_le
  have hsa_cl : handshakeDecPrekeySlots pops sops pm.serialized.length ≤ slotsAvail := Nat.le_trans hslots hslots_le
  have hcl := liftSubAtomOk bug04OuterAtom.id b04OuterWin0000Atom 0
    (hclosure pollSretPtr futPtr cxPtr csprngPtr)
  dsimp only [b04MdpClosureSpecFor, MdpEnvOwn] at hcl
  sym_call hcl
  have hcsCl := ‹CalleeSavedPreserved _ _›
  sym_bind_regs rAfterCl
  sep_rw [Entails.of_eq hargs_in.symm]
  have hstack_eq : hops.hrmStack - 2128 + 2128 = hops.hrmStack := by clear * - hst_ge; omega
  have hrA_29 : rAfterCl.x29 = spF + 0x820#64 := by dsimp only [rAfterCl, spF]; clear * - hf_le; bv_omega
  have hsimd_cl := (⟨hcsCl.d8_eq, hcsCl.d9_eq, hcsCl.d10_eq, hcsCl.d11_eq,
     hcsCl.d12_eq, hcsCl.d13_eq, hcsCl.d14_eq, hcsCl.d15_eq⟩ :
      rAfterCl.simd.v8.truncate 64 = rb0.simd.v8.truncate 64 ∧
      rAfterCl.simd.v9.truncate 64 = rb0.simd.v9.truncate 64 ∧
      rAfterCl.simd.v10.truncate 64 = rb0.simd.v10.truncate 64 ∧
      rAfterCl.simd.v11.truncate 64 = rb0.simd.v11.truncate 64 ∧
      rAfterCl.simd.v12.truncate 64 = rb0.simd.v12.truncate 64 ∧
      rAfterCl.simd.v13.truncate 64 = rb0.simd.v13.truncate 64 ∧
      rAfterCl.simd.v14.truncate 64 = rb0.simd.v14.truncate 64 ∧
      rAfterCl.simd.v15.truncate 64 = rb0.simd.v15.truncate 64)
  cases hev : hops.decPrekeyEval entries pm rName rDev lName lDev
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape with
  | panic =>
    dsimp only; exact reaches_contradict_false (by sep_cancel)
  | err =>
    dsimp only [MdpEnvOwn]
    sym_open_inv as ⟨pa', sa', c1, c2, c4, c5, c6, c7, np', tp', hpa', hsa'⟩
    rw [← hstack_eq]
    refine Reaches.mono_pre
      (by dsimp only [futPtr, cxPtr, pollSretPtr]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
          sep_frame; exact Entails.rfl)
      (b04_outer_epilogue_ok (rb0 := rb0) (rAfterCl := rAfterCl) (optPt := none) m houter hno_ven
        hsp0 hf_le hsret_48 rfl rfl hrA_29 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hsimd_cl ?_)
    refine Entails.trans ?_ (sepExists_intro _ pa'); refine Entails.trans ?_ (sepExists_intro _ sa')
    refine Entails.trans ?_ (sepExists_intro _ c1); refine Entails.trans ?_ (sepExists_intro _ c2)
    refine Entails.trans ?_ (sepExists_intro _ c4); refine Entails.trans ?_ (sepExists_intro _ c5)
    refine Entails.trans ?_ (sepExists_intro _ c6); refine Entails.trans ?_ (sepExists_intro _ c7)
    refine Entails.trans ?_ (sepExists_intro _ np'); refine Entails.trans ?_ (sepExists_intro _ tp')
    rw [pure_eq_emp ⟨by clear * - hphys hpa'; omega, by clear * - hslots hsa'; omega⟩, emp_sepConj]
    sep_perm
  | ok val =>
    rcases val with ⟨pt, c1, c2, c4, c5, c6, c7⟩
    dsimp only [MdpEnvOwn]
    sym_open_inv as ⟨pa', sa', np', tp', hpa', hsa'⟩
    rw [← hstack_eq]
    refine Reaches.mono_pre
      (by dsimp only [futPtr, cxPtr, pollSretPtr]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
          sep_frame; exact Entails.rfl)
      (b04_outer_epilogue_ok (rb0 := rb0) (rAfterCl := rAfterCl) (optPt := some pt) m houter hno_ven
        hsp0 hf_le hsret_48 rfl rfl hrA_29 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hsimd_cl ?_)
    refine Entails.trans ?_ (sepExists_intro _ pa'); refine Entails.trans ?_ (sepExists_intro _ sa')
    refine Entails.trans ?_ (sepExists_intro _ np'); refine Entails.trans ?_ (sepExists_intro _ tp')
    rw [pure_eq_emp ⟨by clear * - hphys hpa'; omega, by clear * - hslots hsa'; omega⟩, emp_sepConj]
    sep_perm

/-! ## 3. Stage 1 (`+0x0000 -> +0x0d9c`): `load_session`, `is_trusted`, `promote_matching`, v3 -/

private theorem b04_stage1a_load_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (a : MdpArgs) {abortEnv Frame : SepProp}
    (sdeps : CliExtStoresSpqr onExit pl ctx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps cliStoresSpqrOps abortEnv)
    {rb0 : MachineRegs} {rem pa0 sa0 : Nat}
    {dqR dqFs : Dfrac} {entries : FsPath → Option FsEntry}
    {rName : List (BitVec 8)} {rDev : BitVec 8} {chSess : DirChanges}
    {post : BitVec 64 → SepProp}
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hmc_sym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hmc_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hmdp : ctx ⊢ CodeAtomLoaded bug04MdpAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl)
    (ha : B04MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0)
    (hrx0 : rb0.x0 = a.pollSretPtr) (hrx1 : rb0.x1 = a.futPtr) (hrx2 : rb0.x2 = a.cxPtr)
    (hrem : 3280 + 48 + m.mallocStackNeed + m.freeStackNeed + cliStoresSpqrOps.pollStack ≤ rem)
    (hrn : rName.length ≤ 8180)
    (hdvr_s : DirValidRead entries sessionsDirBytes chSess (addressTextBytes rName rDev))
    (hdeser_b : ∀ bs, dirGetOpt entries sessionsDirBytes chSess (addressTextBytes rName rDev) = some bs →
      bs ≠ [] → cliStoresSpqrOps.sessDeserBounded bs)
    (hload : evalLoadSession cliStoresSpqrOps.sessDec entries chSess rName rDev = some none)
    (hpa0 : mallocPhysCost 24 + cliStoresSpqrOps.sessPollPhys ≤ pa0)
    (hsa0 : mallocSlotsCost 24 + cliStoresSpqrOps.sessPollSlots ≤ sa0)
    (hcont : 3280 ≤ rb0.sp.toNat → ∀ (r4b0 : MachineRegs) (pa1 sa1 : Nat),
      r4b0.sp = rb0.sp - 0xcd0#64 → r4b0.x19 = a.futPtr → r4b0.x21 = a.futPtr + 0xe0#64 →
      r4b0.x25 = a.pollSretPtr → r4b0.x28 = a.cxPtr → r4b0.x29 = rb0.sp - 0x60#64 →
      SimdV10To15Eq rb0 r4b0 →
      pa0 - (mallocPhysCost 24 + cliStoresSpqrOps.sessPollPhys) ≤ pa1 →
      sa0 - (mallocSlotsCost 24 + cliStoresSpqrOps.sessPollSlots) ≤ sa1 →
      let spF := rb0.sp - 0xcd0#64
      Reaches onExit (pl.atomAddr bug04MdpAtom.id + 0x04b0#64)
        (ctx ∗ regsOwn r4b0 ∗ StackBelow spF (rem - 3280) ∗
          ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
          ptsToUninit (a.futPtr + 0xe0#64) 0x170 ∗ ptsToUninit (a.futPtr + 0x250#64) 0x5c ∗
          ptsToU8 (a.futPtr + 0x2ac#64) .full 0#8 ∗ ptsToUninit (a.futPtr + 0x2ad#64) 0x513 ∗
          ptsToU64 spF .full 0#64 ∗ ptsToUninit (spF + 8#64) 0xc58 ∗
          MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
          CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
          DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
          openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa1 sa1 ∗ Frame) post) :
    Reaches onExit (pl.atomAddr bug04MdpAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp rem ∗
        B04MdpFutureInitOwn pl a.futPtr a.ctPtr a.remoteAddrPtr a.localAddrPtr
          a.sessionStorePtr a.identityStorePtr a.preKeyStorePtr a.signedPreKeyStorePtr
          a.kyberPreKeyStorePtr a.csprngPtr ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
        DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa0 sa0 ∗ Frame) post := by
  have hmem_ok : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq bs) :=
    fun dq bs => memcpy_uninit_of_code dq bs hmc_sym hmc_code
  have hdealloc_ok := fun ptr req pa' sa' =>
    dealloc_no_refund_in_rt_ctx m ptr req pa' sa' hplR hrt hm
  apply Reaches.assert_pure (φ := rem ≤ rb0.sp.toNat) (by dsimp only [StackBelow]; sep_frame)
  intro hrem_le_sp
  have hf_le : 3280 ≤ rb0.sp.toNat := by clear * - hrem hrem_le_sp; omega
  have hstack_sp : StackBelow rb0.sp rem ⊢
      StackBelow (rb0.sp - 0xcd0#64) (rem - 3280) ∗ ptsToUninit (rb0.sp - 0xcd0#64) 3280 := by
    conv_lhs =>
      rw [show rem = (rem - 3280) + 3280 by clear * - hrem; omega,
        ← stackBelow_free_uninit (sp := rb0.sp) (rem := rem - 3280) (frame := 3280) hf_le]
    exact Entails.rfl
  refine reaches_apply_sub hstack_sp (by sep_frame; exact Entails.rfl) ?_
  let spF := rb0.sp - 0xcd0#64
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; clear * - hsp0 hf_le; bv_omega
  have hspF_bnd : spF.toNat + 0xc60 ≤ 2 ^ 64 := by dsimp only [spF]; clear * - hf_le; bv_omega
  have h3d0_al : (spF + 0x3d0#64).toNat % 8 = 0 := by clear * - hspF_al hspF_bnd; bv_omega
  have h3d0_368 : (spF + 0x3d0#64).toNat + 368 ≤ 2 ^ 64 := by clear * - hspF_bnd; bv_omega
  have hfut_bnd : a.futPtr.toNat + 0x7c0 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  dsimp only [B04MdpFutureInitOwn]
  have hinit_q := (fold_mdpArgsBlock_q pl a.futPtr a).symm
  dsimp only [MdpArgsBlock] at hinit_q
  sep_rw [Entails.of_eq hinit_q]
  mdp_split_uninit (a.futPtr + 0x70#64) [32, 32, 32, 16, 0x170, 0x5c]
  mdp_split_uninit (a.futPtr + 0x2ad#64) [3, 8, 8, 0x500]
  mdp_split_uninit spF [8, 0x3c8, 368, 0x720, 112]
  rw [show spF + 0xc60#64 = rb0.sp - 0x70#64 by dsimp only [spF]; clear * - hf_le; bv_omega]
  mdp_split_uninit (rb0.sp - 0x70#64) [16, 16, 16, 16, 16, 16, 16]
  refine reaches_pers_extract (mdp_vt_load_session hvt) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_fut_vt sdeps.vt_load_session (by sep_frame; exact Entails.rfl) ?_; dsimp only
  rw [show pl.atomAddr bug04MdpAtom.id = pl.atomAddr bug04MdpAtom.id + 0#64 by bv_omega]
  refine reaches_with_sub bug04MdpAtom b04Win0000Atom 0x0000 0 hmdp hno_ven b04Win0000Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hcode0 _ => ?_
  have _ := hcode0
  rw [regs_eq_of_fields rb0 { rb0 with x0 := a.pollSretPtr, x1 := a.futPtr, x2 := a.cxPtr }
    (h0 := hrx0) (h1 := hrx1) (h2 := hrx2)]
  sym_steps to 0x24
  rw [show (rb0.sp - 112#64) - 0xc60#64 = spF by dsimp only [spF]; clear * - hf_le; bv_omega]
  sym_steps to 0xd8
  rw [show BitVec.truncate 64 (a.identityStorePtr ++ pl.atomAddr sessionStoreVtAtom.id) =
      pl.atomAddr sessionStoreVtAtom.id from BitVec.setWidth_append_eq_right]
  sym_steps to 0xe0; sym_step; sym_bind_regs rL0
  have hsimd0 : SimdV10To15Eq rb0 rL0 := simdV10To15Eq_upd (simdV10To15Eq_refl rb0)
  refine reaches_blr_call (rb := rL0) (cap := rem - 3280)
    (nextPc := (shiftAtomPl pl bug04MdpAtom.id b04Win0000Atom.id 0x0000).atomAddr b04Win0000Atom.id + 0xe4#64)
    (liftSubSymOk bug04MdpAtom.id b04Win0000Atom 0x0000
      (sdeps.load_session_ok a.sessionStorePtr a.remoteAddrPtr pa0 sa0))
    hspF_al rfl (by dsimp [loadSessionSpec, boxed24AddrTraitSpec]; clear * - hrem; omega)
    (by dsimp only [rL0, loadSessionSpec, boxed24AddrTraitSpec]
        rw [pure_eq_emp ⟨rfl, rfl, by clear * - hpa0; omega, by clear * - hsa0; omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rL1 hcsL1 => ?_
  dsimp only [loadSessionSpec, boxed24AddrTraitSpec]; sym_open_inv as ⟨hlVt⟩
  have hsimd1 : SimdV10To15Eq rb0 rL1 := simdV10To15Eq_step hsimd0 hcsL1
  rw [regs_eq_of_fields rL1
    { rL1 with sp := spF, x1 := pl.atomAddr loadSessionFutVtAtom.id, x19 := a.futPtr,
               x24 := spF + 0x360#64, x25 := a.pollSretPtr, x26 := spF + 0x230#64,
               x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsL1.sp_eq) (h1 := hlVt) (h19 := hcsL1.x19_eq) (h24 := hcsL1.x24_eq)
    (h25 := hcsL1.x25_eq) (h26 := hcsL1.x26_eq) (h28 := hcsL1.x28_eq)
    (h29 := by rw [hcsL1.x29_eq]; dsimp only [rL0]; clear * - hf_le; bv_omega)]
  sym_steps to 0xfc; sym_step; sym_bind_regs rP0
  sep_rw [cliAddressOwn_split_ref m.Block a.remoteAddrPtr dqR rName rDev]
  sym_open_inv as ⟨pad7R, hpad7R⟩
  refine reaches_blr_call (rb := rP0) (cap := rem - 3280)
    (nextPc := (shiftAtomPl pl bug04MdpAtom.id b04Win0000Atom.id 0x0000).atomAddr b04Win0000Atom.id + 0x100#64)
    (liftSubAtomOk bug04MdpAtom.id b04Win0000Atom 0x0000
      (sdeps.poll_load_session_ok (spF + 0x3d0#64) rL1.x0 a.sessionStorePtr a.remoteAddrPtr
        .full dqR dqFs entries chSess rName rDev
        (pa0 - mallocPhysCost 24) (sa0 - mallocSlotsCost 24)))
    hspF_al rfl (by dsimp [loadSessionPollSpec]; clear * - hrem; omega)
    (by dsimp only [rP0, loadSessionPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h3d0_al, h3d0_368, hrn, hdvr_s, hdeser_b,
          by clear * - hpa0; omega, by clear * - hsa0; omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rP1 hcsP1 => ?_
  dsimp only [loadSessionPollSpec]; sym_open_inv as ⟨pa1, sa1, hpa1, hsa1⟩
  have hsimd2 : SimdV10To15Eq rb0 rP1 := simdV10To15Eq_step (simdV10To15Eq_upd hsimd1) hcsP1
  sep_rw [cliAddressOwn_of_ref m.Block a.remoteAddrPtr dqR rName rDev hpad7R]
  rw [hload]; dsimp only [LoadSessionPollResultOwn]; sym_open_inv as ⟨tail360, _, htl360⟩
  sep_rw [Entails.of_eq (split_bs360 ((spF + 0x3d0#64) + 8#64) htl360)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have htl40 : ((tail360.drop 8).take 40).length = 40 := by simp [htl360]
  have htl312 : (tail360.drop 48).length = 312 := by simp [htl360]
  sep_rw [Entails.of_eq (split_tail40_for_exit (spF + 0x3e0#64) htl40)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [regs_eq_of_fields rP1
    { rP1 with sp := spF, x19 := a.futPtr, x21 := spF + 0x3d0#64, x24 := spF + 0x360#64,
               x25 := a.pollSretPtr, x26 := spF + 0x230#64, x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsP1.sp_eq) (h19 := hcsP1.x19_eq) (h21 := hcsP1.x21_eq) (h24 := hcsP1.x24_eq)
    (h25 := hcsP1.x25_eq) (h26 := hcsP1.x26_eq) (h28 := hcsP1.x28_eq) (h29 := hcsP1.x29_eq)]
  dsimp only [vecNoneNicheWord]; sym_steps 3; sym_bind_regs r164
  have hsimd3 : SimdV10To15Eq rb0 r164 := simdV10To15Eq_upd hsimd2
  mdp_exit_to bug04MdpAtom.id ctx 0x0164#64
  mdp_split_uninit (spF + 8#64) [0xf0, 312, 32, 4, 0x17c]
  refine reaches_with_fut_vt sdeps.vt_load_session (by sep_frame; exact Entails.rfl) ?_; dsimp only
  refine reaches_bupd_sub (boxedFut24Addr_to_raw m.Block rL1.x0 a.sessionStorePtr a.remoteAddrPtr 1#8)
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [BoxedFutRawOwn]; sym_open_inv as ⟨hfp_nz, hfp_al, hfp_24⟩
  refine reaches_with_sub bug04MdpAtom b04Win0164Atom 0x0164 0 hmdp hno_ven b04Win0164Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hcode164 hven164 => ?_
  have _ := hcode164; have _ := hven164 b04Win0164Atom.id 0x28; have _ := hven164 b04Win0164Atom.id 0x54
  sym_steps to 0x28
  have hmc_len : (tail360.drop 48).length = (BitVec.zeroExtend 64 (BitVec.truncate 32 312#64)).toNat := htl312
  have hmc_dst : (spF + 0xf8#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 312#64)).toNat ≤ 2 ^ 64 := by
    clear * - hspF_bnd; bv_omega
  have hmc_src : ((spF + 0x3d0#64) + 0x38#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 312#64)).toNat ≤ 2 ^ 64 := by
    clear * - hspF_bnd; bv_omega
  sym_call (liftSubSymOk bug04MdpAtom.id b04Win0164Atom 0x0164 (hmem_ok .full (tail360.drop 48)))
  have hcsMc := ‹CalleeSavedPreserved _ _›
  sym_steps 3; sym_bind_regs rPreD
  have hsimdPreD : SimdV10To15Eq rb0 rPreD := mdp_simd_after_call hsimd3 hcsMc
  mdp_drop_noop pl bug04MdpAtom.id ctx b04Win0164Atom 0x0164 rPreD spF (rem - 3280) 0x44#64
    hspF_al sdeps.fut_drop_noop_ok rD hcsD
  have hsimdD : SimdV10To15Eq rb0 rD := simdV10To15Eq_step hsimdPreD hcsD
  rw [regs_eq_of_fields rD
    { rD with sp := spF, x19 := a.futPtr, x20 := (-1#64 : BitVec 64), x21 := rL1.x0,
              x24 := pl.atomAddr loadSessionFutVtAtom.id, x25 := a.pollSretPtr,
              x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsD.sp_eq) (h19 := hcsD.x19_eq) (h20 := hcsD.x20_eq) (h21 := hcsD.x21_eq)
    (h24 := hcsD.x24_eq) (h25 := hcsD.x25_eq) (h28 := hcsD.x28_eq) (h29 := hcsD.x29_eq)]
  have hfree_rem : m.freeStackNeed ≤ rem - 3280 := by clear * - hrem; omega
  sym_steps 4
  sym_call (liftSubSymOk bug04MdpAtom.id b04Win0164Atom 0x0164 (hdealloc_ok rL1.x0 24 pa1 sa1))
  have hcsDe := ‹CalleeSavedPreserved _ _›
  sym_steps 2; sym_bind_regs r3f8
  have hsimd4 : SimdV10To15Eq rb0 r3f8 := mdp_simd_after_call hsimdD hcsDe
  mdp_exit_to bug04MdpAtom.id ctx 0x03f8#64
  refine reaches_with_sub bug04MdpAtom b04Win0398Atom 0x0398 0x60 hmdp hno_ven b04Win0398Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hcode398 _ => ?_
  have _ := hcode398
  sym_steps 3; sym_bind_regs r4b0
  have hsimd5 : SimdV10To15Eq rb0 r4b0 := simdV10To15Eq_upd hsimd4
  mdp_exit_to bug04MdpAtom.id ctx 0x04b0#64
  have hfold_70 := fold_mdpArgsBlock_q pl (a.futPtr + 0x70#64) a
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hfold_70
  simp only [leBytes128_append, leBytes128_quad64_hi, ptsTo32_pair16_split,
    BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [Entails.of_eq hfold_70]
  mdp_forget_u64s (a.futPtr + 0x2b0#64) [_, _]
  mdp_forget [(a.futPtr, 16), (a.futPtr + 0x10#64, 16), (a.futPtr + 0x20#64, 16),
    (a.futPtr + 0x30#64, 16), (a.futPtr + 0x40#64, 16), (a.futPtr + 0x50#64, 16),
    (a.futPtr + 0x60#64, 16), (spF + 0x230#64, 32), (spF + 0x250#64, 4),
    (spF + 0x3d0#64, 8), (spF + 0x3d8#64, 8), (spF + 0x3e0#64, 4),
    (spF + 0x3e4#64, 16), (spF + 0x3f4#64, 16), (spF + 0x404#64, 4)]
  refine reaches_forget_at (spF + 0xf8#64) 312 ?_ (hlen := htl312)
  refine reaches_forget_at (spF + 0x408#64) 312 ?_ (hlen := htl312)
  mdp_merge_uninit a.futPtr [16, 16, 16, 16, 16, 16, 16]
  mdp_merge_uninit (a.futPtr + 0x2ad#64) [3, 16, 0x500]
  mdp_merge_uninit (spF + 8#64) [0xf0, 312, 32, 4, 0x17c, 8, 8, 4, 16, 16, 4, 312, 0x720]
  exact Reaches.mono_pre (by dsimp only [MdpSavedRegs]; sep_cancel)
    (hcont hf_le r4b0 pa1 sa1 rfl rfl rfl rfl rfl rfl hsimd5
      (by clear * - hpa1; omega) (by clear * - hsa1; omega))

/-- Stage 1 (`+0x0000 -> +0x0d9c`): `load_session = none` -> empty `SessionRecord` ->
`is_trusted_identity = true` -> `promote_matching_session = false` -> `dealloc(33)` ->
`pm.messageVersion ≠ 3`. -/
theorem b04_stage1_load_trust_promote_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (a : MdpArgs) {abortEnv Frame : SepProp}
    (pext : CliExtProtocol onExit pl ctx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps abortEnv)
    (sdeps : CliExtStoresSpqr onExit pl ctx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps cliStoresSpqrOps abortEnv)
    {rb0 : MachineRegs} {rem pa0 sa0 : Nat}
    {dqCt dqR dqFs : Dfrac} {entries : FsPath → Option FsEntry}
    {pm : PreKeySignalMessage} {innerAddrs : Option (List (BitVec 8))}
    {rName : List (BitVec 8)} {rDev : BitVec 8} {chIdPeers chSess : DirChanges}
    {post : BitVec 64 → SepProp}
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hmc_sym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hmc_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hmdp : ctx ⊢ CodeAtomLoaded bug04MdpAtom pl)
    (hcst20 : ctx ⊢ RODataAtomLoaded bug04Cst16Off20Atom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl)
    (ha : B04MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0)
    (hrx0 : rb0.x0 = a.pollSretPtr) (hrx1 : rb0.x1 = a.futPtr) (hrx2 : rb0.x2 = a.cxPtr)
    (hrem : 3280 + 48 + m.mallocStackNeed + m.freeStackNeed + cliStoresSpqrOps.pollStack +
      synOpkProtocolOps.callStack ≤ rem)
    (hrn : rName.length ≤ 8180)
    (hdvr_s : DirValidRead entries sessionsDirBytes chSess (addressTextBytes rName rDev))
    (hdvr_p : DirValidRead entries identitiesDirBytes chIdPeers rName)
    (hdeser_b : ∀ bs, dirGetOpt entries sessionsDirBytes chSess (addressTextBytes rName rDev) = some bs →
      bs ≠ [] → cliStoresSpqrOps.sessDeserBounded bs)
    (hload : evalLoadSession cliStoresSpqrOps.sessDec entries chSess rName rDev = some none)
    (hpeer : evalPeerIdentity entries chIdPeers rName = some none)
    (hver_ne3 : pm.messageVersion ≠ 3#8)
    (hprom_bnd : synOpkProtocolOps.promoteMatchingBounded [] none)
    (hprom_false : synOpkProtocolOps.promoteMatch [] none pm.messageVersion.toNat pm.baseKey.serialize =
      some (false, [], none))
    (hpa0 : mallocPhysCost 24 + cliStoresSpqrOps.sessPollPhys + mallocPhysCost 32 +
      cliStoresSpqrOps.pollPhys + mallocPhysCost 33 + synOpkProtocolOps.callPhys ≤ pa0)
    (hsa0 : mallocSlotsCost 24 + cliStoresSpqrOps.sessPollSlots + mallocSlotsCost 32 +
      cliStoresSpqrOps.pollSlots + mallocSlotsCost 33 + synOpkProtocolOps.callSlots ≤ sa0)
    (hcont : 3280 ≤ rb0.sp.toNat → ∀ (rD9c : MachineRegs) (pa2 sa2 : Nat),
      rD9c.sp = rb0.sp - 0xcd0#64 → rD9c.x8 = a.ctPtr → rD9c.x19 = a.futPtr →
      rD9c.x20 = pl.atomAddr signedPreKeyStoreVtAtom.id →
      rD9c.x22 = a.signedPreKeyStorePtr →
      rD9c.x27 = (rb0.sp - 0xcd0#64) + 0x920#64 →
      rD9c.x29 = rb0.sp - 0x60#64 →
      SimdV10To15Eq rb0 rD9c →
      pa0 - (mallocPhysCost 24 + cliStoresSpqrOps.sessPollPhys + mallocPhysCost 32 +
        cliStoresSpqrOps.pollPhys + mallocPhysCost 33 + synOpkProtocolOps.callPhys) ≤ pa2 →
      sa0 - (mallocSlotsCost 24 + cliStoresSpqrOps.sessPollSlots + mallocSlotsCost 32 +
        cliStoresSpqrOps.pollSlots + mallocSlotsCost 33 + synOpkProtocolOps.callSlots) ≤ sa2 →
      let spF := rb0.sp - 0xcd0#64
      Reaches onExit (pl.atomAddr bug04MdpAtom.id + 0x0d9c#64)
        (ctx ∗ regsOwn rD9c ∗ StackBelow spF (rem - 3280) ∗
          ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
          SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] none ∗
          ptsToUninit (a.futPtr + 0x250#64) 0x5c ∗
          ptsToU8 (a.futPtr + 0x2ac#64) .full 0#8 ∗ ptsToUninit (a.futPtr + 0x2ad#64) 3 ∗
          B04PpiEnv pl a ∗
          ptsToUninit (a.futPtr + 0x380#64) 0x60 ∗ ptsToUninit (a.futPtr + 0x470#64) 0x69 ∗
          ptsToU8 (a.futPtr + 0x4d9#64) .full 0#8 ∗ ptsToU8 (a.futPtr + 0x4da#64) .full 0#8 ∗
          ptsToUninit (a.futPtr + 0x4db#64) 0x2e5 ∗
          ptsToU64 spF .full 0#64 ∗ ptsToUninit (spF + 8#64) 0x98 ∗
          ptsToU64 (spF + 0xa0#64) .full (a.futPtr + 0x4da#64) ∗
          ptsToUninit (spF + 0xa8#64) 0x10 ∗
          ptsToU64 (spF + 0xb8#64) .full (a.futPtr + 0x378#64) ∗
          ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗
          ptsToU64 (spF + 0xc8#64) .full (a.futPtr + 0x380#64) ∗
          ptsToU64 (spF + 0xd0#64) .full a.pollSretPtr ∗
          ptsToUninit (spF + 0xd8#64) 0xb88 ∗ MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
          DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
          DirOwn m.Block (a.identityStorePtr + 40#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
          openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa2 sa2 ∗ Frame) post) :
    Reaches onExit (pl.atomAddr bug04MdpAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp rem ∗
        B04MdpFutureInitOwn pl a.futPtr a.ctPtr a.remoteAddrPtr a.localAddrPtr
          a.sessionStorePtr a.identityStorePtr a.preKeyStorePtr a.signedPreKeyStorePtr
          a.kyberPreKeyStorePtr a.csprngPtr ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
        DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        DirOwn m.Block (a.identityStorePtr + 40#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa0 sa0 ∗ Frame) post := by
  have hdealloc_ok := fun ptr req pa' sa' =>
    dealloc_no_refund_in_rt_ctx m ptr req pa' sa' hplR hrt hm
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (b04_stage1a_load_ok m a sdeps hplR hno_ven hmc_sym hmc_code hmdp hrt hm hvt ha hsp0
      hrx0 hrx1 hrx2 (by clear * - hrem; omega) hrn hdvr_s hdeser_b hload
      (by clear * - hpa0; omega) (by clear * - hsa0; omega)
      fun hf_le r4b0 pa1 sa1 hr_sp hr_19 hr_21 hr_25 hr_28 hr_29 hsimd1 hpa1 hsa1 => ?_)
  dsimp only
  let spF := rb0.sp - 0xcd0#64
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; clear * - hsp0 hf_le; bv_omega
  have hspF_bnd : spF.toNat + 0xc60 ≤ 2 ^ 64 := by dsimp only [spF]; clear * - hf_le; bv_omega
  have hfut_al : a.futPtr.toNat % 8 = 0 := ha.2.2.2.2.1
  have hfut_bnd : a.futPtr.toNat + 0x7c0 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hid80 : a.identityStorePtr.toNat + 80 ≤ 2 ^ 64 := ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h3d0_al : (spF + 0x3d0#64).toNat % 8 = 0 := by clear * - hspF_al hspF_bnd; bv_omega
  have h3d0_48 : (spF + 0x3d0#64).toNat + 48 ≤ 2 ^ 64 := by clear * - hspF_bnd; bv_omega
  have hct_248 : a.ctPtr.toNat + 248 ≤ 2 ^ 64 := ha.2.2.2.2.2.2.2.2.2.2.2.1
  mdp_split_uninit (a.futPtr + 0xe0#64) [16, 16, 336]
  mdp_split_uninit (a.futPtr + 0x2ad#64)
    [3, 16, 8, 8, 32, 32, 8, 8, 16, 8, 8, 32, 16, 8, 1, 7, 8, 8, 0x50,
     32, 16, 8, 8, 16, 16, 16, 8, 8, 8, 8, 8, 8, 8, 8, 8, 0x41, 1, 1, 0x2e5]
  mdp_split_uninit (spF + 8#64) [0x98, 8, 16, 16, 8, 16, 8, 0x2e8, 48, 0x860]
  have hargs70_q := mdp_args70_pairs pl (a.futPtr + 0x70#64) a
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hargs70_q
  sep_rw [Entails.of_eq hargs70_q]
  refine reaches_mat_uninit (a.futPtr + 0x100#64) 336 (by sep_frame; exact Entails.rfl) fun tail336 htl336 => ?_
  refine mdp_with_rodata bug04MdpAtom.id b04Win04b0Atom 0x04b0 bug04Cst16Off20Atom (by decide) hcst20
    (by sep_frame; exact Entails.rfl) ?_
  rw [b04_cst16_off20_bytes_eq]
  refine reaches_pers_extract (mdp_vt_is_trusted hvt) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_fut_vt sdeps.vt_is_trusted_id (by sep_frame; exact Entails.rfl) ?_; dsimp only
  refine reaches_with_sub bug04MdpAtom b04Win04b0Atom 0x04b0 0 hmdp hno_ven b04Win04b0Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hcode4b0 hven4b0 => ?_
  have _ := hcode4b0; have _ := hven4b0 b04Win04b0Atom.id 0x124
  rw [regs_eq_of_fields r4b0
    { r4b0 with sp := spF, x19 := a.futPtr, x21 := a.futPtr + 0xe0#64,
                x25 := a.pollSretPtr, x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hr_sp) (h19 := hr_19) (h21 := hr_21) (h25 := hr_25) (h28 := hr_28) (h29 := hr_29)]
  sym_steps to 0x4c
  have hp2c0 := ptsToU64_pair_eq (a.futPtr + 0x2c0#64) a.localAddrPtr (a.futPtr + 0xe0#64)
  have hp2d0 := (ptsToU128_pair_eq (a.futPtr + 0x2d0#64)
    (pl.atomAddr identityStoreVtAtom.id ++ a.identityStorePtr)
    (pl.atomAddr preKeyStoreVtAtom.id ++ a.preKeyStorePtr)).symm
  have hp2f0 := (ptsToU128_pair_eq (a.futPtr + 0x2f0#64)
    (pl.atomAddr signedPreKeyStoreVtAtom.id ++ a.signedPreKeyStorePtr)
    (pl.atomAddr kyberPreKeyStoreVtAtom.id ++ a.kyberPreKeyStorePtr)).symm
  dsimp only [ptsToU128] at hp2d0 hp2f0
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp2c0 hp2d0 hp2f0
  sep_rw [hp2c0, hp2d0, hp2f0]
  simp only [leBytes128_append]
  sym_steps to 0x94; sym_step; sym_bind_regs rT0
  have hsimdT0 : SimdV10To15Eq rb0 rT0 := simdV10To15Eq_upd hsimd1
  refine reaches_blr_call (rb := rT0) (cap := rem - 3280)
    (nextPc := (shiftAtomPl pl bug04MdpAtom.id b04Win04b0Atom.id 0x04b0).atomAddr b04Win04b0Atom.id + 0x98#64)
    (liftSubSymOk bug04MdpAtom.id b04Win04b0Atom 0x04b0
      (sdeps.is_trusted_id_ok a.identityStorePtr a.remoteAddrPtr (a.ctPtr + 0xc8#64) 1#8 pa1 sa1))
    hspF_al rfl (by dsimp [isTrustedIdentitySpec]; clear * - hrem; omega)
    (by dsimp only [rT0, isTrustedIdentitySpec]
        rw [pure_eq_emp ⟨rfl, rfl, rfl, rfl, by clear * - hpa0 hpa1; omega, by clear * - hsa0 hsa1; omega⟩,
          emp_sepConj]
        sep_frame; exact Entails.rfl) fun rT1 hcsT1 => ?_
  dsimp only [isTrustedIdentitySpec]; sym_open_inv as ⟨htVt⟩
  have hsimdT1 : SimdV10To15Eq rb0 rT1 := simdV10To15Eq_step hsimdT0 hcsT1
  rw [regs_eq_of_fields rT1
    { rT1 with sp := spF, x1 := pl.atomAddr isTrustedIdentityFutVtAtom.id, x19 := a.futPtr,
               x25 := a.pollSretPtr, x26 := a.futPtr + 0x378#64, x28 := a.cxPtr,
               x29 := rb0.sp - 0x60#64 }
    (hsp := hcsT1.sp_eq) (h1 := htVt) (h19 := hcsT1.x19_eq) (h25 := hcsT1.x25_eq)
    (h26 := hcsT1.x26_eq) (h28 := hcsT1.x28_eq) (h29 := hcsT1.x29_eq)]
  sym_steps to 0xac; sym_step; sym_bind_regs rPT0
  sep_rw [cliAddressOwn_split_ref m.Block a.remoteAddrPtr dqR rName rDev]
  sym_open_inv as ⟨pad7R2, hpad7R2⟩
  dsimp only [PreKeySignalMessageOwn]; sym_open_inv as ⟨pad7Pm, _, hpad7Pm⟩
  refine reaches_blr_call (rb := rPT0) (cap := rem - 3280)
    (nextPc := (shiftAtomPl pl bug04MdpAtom.id b04Win04b0Atom.id 0x04b0).atomAddr b04Win04b0Atom.id + 0xb0#64)
    (liftSubAtomOk bug04MdpAtom.id b04Win04b0Atom 0x04b0
      (sdeps.poll_is_trusted_id_ok (spF + 0x3d0#64) rT1.x0 a.identityStorePtr a.remoteAddrPtr
        (a.ctPtr + 0xc8#64) 1#8 .full dqR dqCt dqFs entries chIdPeers rName rDev pm.identityKey
        (pa1 - mallocPhysCost 32) (sa1 - mallocSlotsCost 32)))
    hspF_al rfl (by dsimp [isTrustedIdentityPollSpec]; clear * - hrem; omega)
    (by dsimp only [rPT0, isTrustedIdentityPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h3d0_al, h3d0_48, hid80, hrn, hdvr_p,
          by clear * - hpa0 hpa1; omega, by clear * - hsa0 hsa1; omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rT2 hcsT2 => ?_
  dsimp only [isTrustedIdentityPollSpec]; sym_open_inv as ⟨paT, saT, hpaT, hsaT⟩
  have hsimdT2 : SimdV10To15Eq rb0 rT2 := simdV10To15Eq_step (simdV10To15Eq_upd hsimdT1) hcsT2
  sep_rw [cliAddressOwn_of_ref m.Block a.remoteAddrPtr dqR rName rDev hpad7R2]
  rw [hpeer]; dsimp only [Option.map, PollReadyBoolResultOwn]
  simp only [↓reduceIte, resultOkNeg2Word, BitVec.add_assoc, BitVec.reduceAdd]
  sym_open_inv as ⟨tail39, _, hl39⟩
  let bs40T : List (BitVec 8) := 1#8 :: tail39
  have hbs40T : bs40T.length = 40 := by simp [bs40T, hl39]
  have hjoinT := join_bool_tail40 (spF + 0x3d8#64) 1#8 hl39
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hjoinT
  sep_rw [Entails.of_eq hjoinT]
  have hsp40T := split_tail40_words5 (spF + 0x3d8#64) hbs40T
  rw [split_u64_1_4_2_1 (spF + 0x3d8#64) (word64OfBytesLE bs40T 0),
      ← ptsToU32_pair_u64 ((spF + 0x3d8#64) + 16#64) (word64OfBytesLE (bs40T.drop 16) 0)] at hsp40T
  have htrunc1 : (word64OfBytesLE bs40T 0).truncate 8 = 1#8 := word64_cons_trunc8 1#8 (by omega)
  simp only [BitVec.add_assoc, BitVec.reduceAdd, htrunc1] at hsp40T
  sep_rw [Entails.of_eq hsp40T]
  refine reaches_bupd_sub
    (boxedFut32Trust_to_raw m.Block rT1.x0 a.identityStorePtr a.remoteAddrPtr (a.ctPtr + 0xc8#64) 1#8 1#8)
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [BoxedFutRawOwn]; sym_open_inv as ⟨hfpT_nz, hfpT_al, hfpT_32⟩
  rw [regs_eq_of_fields rT2
    { rT2 with sp := spF, x19 := a.futPtr, x25 := a.pollSretPtr, x26 := a.futPtr + 0x378#64,
               x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsT2.sp_eq) (h19 := hcsT2.x19_eq) (h25 := hcsT2.x25_eq)
    (h26 := hcsT2.x26_eq) (h28 := hcsT2.x28_eq) (h29 := hcsT2.x29_eq)]
  sym_steps to 0x108; sym_bind_regs rPreT
  have hsimdPreT : SimdV10To15Eq rb0 rPreT := simdV10To15Eq_upd hsimdT2
  mdp_drop_noop pl bug04MdpAtom.id ctx b04Win04b0Atom 0x04b0 rPreT spF (rem - 3280) 0x114#64
    hspF_al sdeps.fut_drop_noop_ok rDT hcsDT
  have hsimdDT : SimdV10To15Eq rb0 rDT := simdV10To15Eq_step hsimdPreT hcsDT
  rw [regs_eq_of_fields rDT
    { rDT with sp := spF, x19 := a.futPtr, x20 := (-2#64 : BitVec 64), x21 := rT1.x0,
               x26 := pl.atomAddr isTrustedIdentityFutVtAtom.id, x28 := 1#64,
               x29 := rb0.sp - 0x60#64 }
    (hsp := hcsDT.sp_eq) (h19 := hcsDT.x19_eq) (h20 := hcsDT.x20_eq) (h21 := hcsDT.x21_eq)
    (h26 := hcsDT.x26_eq) (h28 := by rw [hcsDT.x28_eq]; dsimp only [rPreT]; bv_omega)
    (h29 := hcsDT.x29_eq)]
  have hfree_rem : m.freeStackNeed ≤ rem - 3280 := by clear * - hrem; omega
  sym_steps 4
  sym_call (liftSubSymOk bug04MdpAtom.id b04Win04b0Atom 0x04b0 (hdealloc_ok rT1.x0 32 paT saT))
  have hcsDeT := ‹CalleeSavedPreserved _ _›
  simp only [leBytes128_append, leBytes128_quad64_hi, show BitVec.truncate 8 0#64 = 0#8 from rfl]
  have hp330 := ptsToU64_pair_eq (a.futPtr + 0x330#64) a.identityStorePtr (pl.atomAddr identityStoreVtAtom.id)
  have hp340 := ptsTo_append (addr := a.futPtr + 0x340#64) (dq := .full)
    (bs1 := leBytes64 a.preKeyStorePtr ++ leBytes64 (pl.atomAddr preKeyStoreVtAtom.id))
    (bs2 := leBytes64 a.signedPreKeyStorePtr ++ leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id)) (by simp)
  have hp350 := (ptsToU64_pair_eq (a.futPtr + 0x350#64) a.signedPreKeyStorePtr (pl.atomAddr signedPreKeyStoreVtAtom.id)).symm
  have hp320 := (ptsToU64_pair_eq (a.futPtr + 0x320#64) a.localAddrPtr (a.futPtr + 0xe0#64)).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd, List.length_append,
    show ∀ x, (leBytes64 x).length = 8 by simp, Nat.reduceAdd] at hp330 hp340 hp350 hp320
  dsimp only [ptsToU64] at hp330 hp350 hp320
  sep_rw [hp330, hp340, hp350, hp320]
  sym_steps 27; sym_bind_regs r730
  have hsimd730 : SimdV10To15Eq rb0 r730 := mdp_simd_after_call hsimdDT hcsDeT
  mdp_exit_to bug04MdpAtom.id ctx 0x0730#64
  have hpack_sr := pack_empty_sessionRecordRaw m.Block (a.futPtr + 0xe0#64)
    (by clear * - hfut_bnd; bv_omega) htl336
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_sr
  refine reaches_apply_sub hpack_sr (by sep_frame; exact Entails.rfl) ?_
  have hsp_b8 := (ptsToU64_pair_eq (spF + 0xb8#64) (a.futPtr + 0x378#64) a.cxPtr).symm
  have hsp_d0 := (ptsToU64_pair_eq (spF + 0xd0#64) a.pollSretPtr (word64OfBytesLE (bs40T.drop 8) 0)).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsp_b8 hsp_d0
  sep_rw [hsp_b8, hsp_d0]
  mdp_forget_u64s (spF + 0xd8#64) [_, _]
  mdp_forget_u64s (a.futPtr + 0x320#64) [_, _]
  mdp_forget_u64s (a.futPtr + 0x350#64) [_, _]
  mdp_forget_u64s (a.futPtr + 0x380#64) [_, _]
  mdp_forget_u64s (a.futPtr + 0x410#64) [_, _]
  mdp_forget_u64s (a.futPtr + 0x478#64) [_, _, _, _]
  mdp_forget [(spF + 0x3d0#64, 8), (spF + 0x3d8#64, 1), (spF + 0x3d9#64, 4), (spF + 0x3dd#64, 2),
    (spF + 0x3df#64, 1), (spF + 0x3e0#64, 8), (spF + 0x3e8#64, 4), (spF + 0x3ec#64, 4),
    (spF + 0x3f0#64, 8), (spF + 0x3f8#64, 8), (a.futPtr + 0x2b0#64, 16), (a.futPtr + 0x2c0#64, 16),
    (a.futPtr + 0x2d0#64, 16), (a.futPtr + 0x2e0#64, 16), (a.futPtr + 0x2f0#64, 16),
    (a.futPtr + 0x300#64, 16), (a.futPtr + 0x310#64, 8), (a.futPtr + 0x330#64, 16),
    (a.futPtr + 0x340#64, 16), (a.futPtr + 0x360#64, 16), (a.futPtr + 0x378#64, 1),
    (a.futPtr + 0x420#64, 16), (a.futPtr + 0x430#64, 16), (a.futPtr + 0x440#64, 16)]
  mdp_merge_uninit (spF + 0xd8#64) [16, 0x2e8]
  mdp_merge_uninit (spF + 0x3d0#64) [8, 1, 4, 2, 1]
  mdp_merge_uninit (spF + 0x3e0#64) [8, 4, 4, 8, 8, 0x860]
  mdp_merge_uninit (a.futPtr + 0x2b0#64) [16, 16, 16, 16, 16, 16, 8]
  mdp_merge_uninit (a.futPtr + 0x320#64) [16, 16, 16, 16, 16]
  mdp_merge_uninit (a.futPtr + 0x378#64) [1, 7]
  mdp_merge_uninit (a.futPtr + 0x380#64) [16, 0x50]
  mdp_merge_uninit (a.futPtr + 0x410#64) [16, 16, 16, 16]
  mdp_merge_uninit (a.futPtr + 0x470#64) [8, 32, 0x41]
  refine reaches_with_sub bug04MdpAtom b04Win0730Atom 0x0730 0 hmdp hno_ven b04Win0730Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hcode730 hven730 => ?_
  have _ := hcode730
  have _ := hven730 b04Win0730Atom.id 0x24; have _ := hven730 b04Win0730Atom.id 0x44
  sym_steps to 0x24
  have hser_st : (48 + m.mallocStackNeed : Nat) ≤ rem - 3280 := by clear * - hrem; omega
  have hser_p : mallocPhysCost 33 ≤ paT := by clear * - hpa0 hpa1 hpaT; omega
  have hser_s : mallocSlotsCost 33 ≤ saT := by clear * - hsa0 hsa1 hsaT; omega
  sym_call (liftSubSymOk bug04MdpAtom.id b04Win0730Atom 0x0730
    (pext.public_key_serialize_ok (a.ctPtr + 0xa8#64) dqCt pm.baseKey paT saT))
  have hcsSer := ‹CalleeSavedPreserved _ _›
  sym_bind_regs rSer
  dsimp only [BoxSliceRegsOwn]; sym_open_inv as ⟨_, hser_ne, hser_bnd, hser_len⟩
  have hbk_len : pm.baseKey.serialize.length = 33 := publicKey_serialize_len pm.baseKey
  simp only [hbk_len, Nat.reduceEqDiff, ↓reduceIte]
  sym_steps 7
  have hpm_ver : pm.messageVersion.toNat < 2 ^ 63 := by have := pm.messageVersion.isLt; omega
  have hpm_bk : pm.baseKey.serialize.length < 2 ^ 63 := by omega
  have hrec_ne : a.futPtr + 0xe0#64 ≠ 0#64 := by clear * - hfut_bnd; bv_omega
  have hrec_al : (a.futPtr + 0xe0#64).toNat % 8 = 0 := by clear * - hfut_al hfut_bnd; bv_omega
  have h3d0_16 : (spF + 0x3d0#64).toNat + 16 ≤ 2 ^ 64 := by clear * - hspF_bnd; bv_omega
  have hcall_p : synOpkProtocolOps.callPhys = 5500000 := rfl
  have hcall_s : synOpkProtocolOps.callSlots = 896 := rfl
  have hcall_stk : synOpkProtocolOps.callStack = 262144 := rfl
  have hprom_st : synOpkProtocolOps.callStack ≤ rem - 3280 := by clear * - hrem; omega
  have hprom_p : synOpkProtocolOps.callPhys ≤ paT - mallocPhysCost 33 := by clear * - hpa0 hpa1 hpaT; omega
  have hprom_s : synOpkProtocolOps.callSlots ≤ saT - mallocSlotsCost 33 := by clear * - hsa0 hsa1 hsaT; omega
  sym_call (liftSubSymOk bug04MdpAtom.id b04Win0730Atom 0x0730
    (pext.session_record_promote_matching_ok (spF + 0x3d0#64) (a.futPtr + 0xe0#64) rSer.x0 .full
      [] none pm.messageVersion.toNat pm.baseKey.serialize
      (paT - mallocPhysCost 33) (saT - mallocSlotsCost 33)))
  have hcsProm := ‹CalleeSavedPreserved _ _›
  sym_open_inv as ⟨pa2, sa2, hpa2, hsa2⟩
  have hprom_f : LibsignalBinary.Proofs.Protocol.SessionRecord1.promoteMatch [] none
      pm.messageVersion.toNat pm.baseKey.serialize = some (false, [], none) := hprom_false
  rw [hprom_f]; dsimp only [PromoteMatchingResultOwn, Bool.false_eq_true, ↓reduceIte]
  sym_open_inv as ⟨pad7P, _, hpad7P⟩
  sym_steps 4; sym_bind_regs r8c0
  have hsimd8c0 : SimdV10To15Eq rb0 r8c0 := mdp_simd_after_call (mdp_simd_after_call hsimd730 hcsSer) hcsProm
  mdp_exit_to bug04MdpAtom.id ctx 0x08c0#64
  simp only [leBytes128_append, leBytes128_quad64_hi, ptsTo32_pair16_split,
    BitVec.add_assoc, BitVec.reduceAdd]
  have hp3e0_2 := (ptsToU64_pair_eq (a.futPtr + 0x3e0#64) a.kyberPreKeyStorePtr (pl.atomAddr kyberPreKeyStoreVtAtom.id)).symm
  have hp3f0_2 := (ptsToU64_pair_eq (a.futPtr + 0x3f0#64) a.preKeyStorePtr (pl.atomAddr preKeyStoreVtAtom.id)).symm
  have hp400_2 := (ptsToU64_pair_eq (a.futPtr + 0x400#64) a.identityStorePtr (pl.atomAddr identityStoreVtAtom.id)).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp3e0_2 hp3f0_2 hp400_2
  sep_rw [hp3e0_2, hp3f0_2, hp400_2]
  refine reaches_with_sub bug04MdpAtom b04Win08c0Atom 0x08c0 0 hmdp hno_ven b04Win08c0Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hcode8c0 hven8c0 => ?_
  have _ := hcode8c0; have _ := hven8c0 b04Win08c0Atom.id 0x10
  dsimp only [r8c0]; rw [hser_len, hbk_len]
  refine reaches_forget_at rSer.x0 33 ?_ (hlen := hbk_len)
  sym_steps 4
  sym_call (liftSubSymOk bug04MdpAtom.id b04Win08c0Atom 0x08c0 (hdealloc_ok rSer.x0 33 pa2 sa2))
  have hcsDe33 := ‹CalleeSavedPreserved _ _›
  sym_steps 3; sym_branch hne3; swap
  · exact False.elim (hver_ne3 (by
      have := congrArg (BitVec.truncate 8) (by simpa using hne3 : pm.messageVersion.zeroExtend 32 = 3#32)
      simpa using this))
  sym_bind_regs rD9c
  have hsimdD9c : SimdV10To15Eq rb0 rD9c := mdp_simd_after_call hsimd8c0 hcsDe33
  mdp_exit_to bug04MdpAtom.id ctx 0x0d9c#64
  mdp_forget [(spF + 0x3d0#64, 8), (spF + 0x3d8#64, 1)]
  refine reaches_forget_at (spF + 0x3d9#64) 7 ?_ (hlen := hpad7P)
  mdp_merge_uninit (spF + 0xd8#64) [0x2f8, 8, 1, 7, 0x880]
  sep_rw [Entails.of_eq hargs70_q.symm]
  refine reaches_apply_sub (repack_pksm_own hct_248 hpad7Pm)
    (by dsimp only [ptsToU8]; sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre
    (by dsimp only [B04PpiEnv, ptsToU64, ptsToU8]
        rw [show BitVec.truncate 8 0#64 = 0#8 from rfl]; sep_perm)
    (hcont hf_le rD9c pa2 sa2 rfl rfl rfl rfl rfl rfl rfl hsimdD9c
      (by clear * - hpa1 hpaT hpa2 hcall_p; omega) (by clear * - hsa1 hsaT hsa2 hcall_s; omega))

end BugInjection.Proofs.Computational.SynOpk.Bug04DecryptPrekey1
