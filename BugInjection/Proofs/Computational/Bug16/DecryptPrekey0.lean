/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DropGlue -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDrop1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDropSpe -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeClone0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SmallClonePool1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDrops3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.Bug16.StoreSession -- proof-setup: allow-public-import
public import GeneratedLean.BugInjectionMutantAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Common.RflKernel

/-!
# `Synthetic/Bug16` `message_decrypt_prekey::{closure#0}` Sub-Atoms & Dependencies

Defines the sub-atom windows (`b16Win*Atom`), future layout (`Bug16MdpFutureInitOwn`),
sub-atom lifting helpers (`reaches_with_b16Sub`, `exit_b16_to`), and dependency record
(`Bug16MdpDeps`) for `Bug16`'s mutated `message_decrypt_prekey::{closure#0}` (`14460` B).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048

public section

namespace BugInjection.Proofs.Computational.Bug16.DecryptPrekey0

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk CodeAtomLoaded RODataAtomLoaded
  Reaches emp ptsTo ptsToU8 ptsToU64 ptsToUninit
  sepConj_mono_left sepConj_mono_right sepConj_elim_left sepConj_elim_right pers_dup
)
open AtomSep.ObjLink (AtomId CodeAtom LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec rdlAllocSpec rustDeallocSym)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoChainData ProtoChainOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Cli.StoresDropSpe (dropGlueSpeAnySpec)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  sessionStoreVtAtom identityStoreVtAtom preKeyStoreVtAtom
  signedPreKeyStoreVtAtom kyberPreKeyStoreVtAtom
  loadSessionFutVtAtom storeSessionFutVtAtom isTrustedIdentityFutVtAtom
  getSignedPreKeyFutVtAtom getKyberPreKeyFutVtAtom
  getIdentityKeyPairFutVtAtom getLocalRegistrationIdFutVtAtom
  loadSessionPollAtom isTrustedIdentityPollAtom getSignedPreKeyPollAtom
  getKyberPreKeyPollAtom getIdentityKeyPairPollAtom getLocalRegistrationIdPollAtom
  cliDropGlueGetIdentityClosureAtom
  loadSessionSym storeSessionSym isTrustedIdentitySym getSignedPreKeySym
  getKyberPreKeySym getIdentityKeyPairSym getLocalRegistrationIdSym
  DynFutureVtableLoaded noopRetSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (
  loadSessionSpec loadSessionPollSpec isTrustedIdentitySpec isTrustedIdentityPollSpec
  getSignedPreKeySpec getSignedPreKeyPollSpec getKyberPreKeySpec getKyberPreKeyPollSpec
  getIdentityKeyPairSpec getIdentityKeyPairPollSpec
  getLocalRegistrationIdSpec getLocalRegistrationIdPollSpec storeSessionSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (
  shiftAtomPl shiftAtomPl_atomAddr_self shiftAtomPl_atomAddr_ne
  shiftAtomPl_symAddr_apply shiftAtomPl_no_veneers shiftAtomAddr
  carveSubAtom checkSubCodeAtom codeAtomLoaded_subAtom
)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  dropGlueProcessPrekeyImplNoopSpec tryDecryptFromRecordClosureSpec
)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (ProtoChainCloneBounded)
open LibsignalBinary.Proofs.Cli.RatchetDefs (
  amortizedProtoChainClonePhys amortizedProtoChainCloneSlots
)
open LibsignalBinary.Proofs.Cli.SmallClonePool1 (
  SMALL_POOL_ENTRY_PHYS SMALL_POOL_ENTRY_SLOTS
)
open LibsignalBinary.Proofs.Protocol.DropGlue (dropGlueSessionStructureSpec)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1 (
  MdpFrontArgs HasCtx StripMdpSub
)
open BugInjection.Proofs.Computational.Bug16.StoreSession (
  bug16StoreSessionPollAtom bug16StoreSessionPollSpec
)
open CryptoVerification.BugInjection.MutantAtoms (
  rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management22message_decrypt_prekeyNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1oAtom
  rNvCsluRIhIFoUaA_23libsignal_cli_handshake14decrypt_prekeyAtom
  lanon_f338034f43cf1bed19add95adef97012_1AtomId
  lanon_f338034f43cf1bed19add95adef97012_17AtomId
  lanon_f338034f43cf1bed19add95adef97012_20AtomId
  lanon_f338034f43cf1bed19add95adef97012_20Atom
  lanon_f338034f43cf1bed19add95adef97012_89AtomId
  lanon_f338034f43cf1bed19add95adef97012_89Atom
  libsignal_cli_handshake_858b7acd910a81fd_libsignal_cli_handshake_fa6610a61f9b0302_cgu_0_rcgu_cst16_off20AtomId
  libsignal_cli_handshake_858b7acd910a81fd_libsignal_cli_handshake_fa6610a61f9b0302_cgu_0_rcgu_cst16_off20Atom
  libsignal_cli_handshake_858b7acd910a81fd_libsignal_cli_handshake_fa6610a61f9b0302_cgu_0_rcgu_cst16_off30AtomId
  libsignal_cli_handshake_858b7acd910a81fd_libsignal_cli_handshake_fa6610a61f9b0302_cgu_0_rcgu_cst16_off30Atom
  libsignal_cli_handshake_858b7acd910a81fd_libsignal_cli_handshake_fa6610a61f9b0302_cgu_0_rcgu_cst16_off40AtomId
  libsignal_cli_handshake_858b7acd910a81fd_libsignal_cli_handshake_fa6610a61f9b0302_cgu_0_rcgu_cst16_off40Atom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNCNvNtCsaH01afIOROt_18libsignal_protocol7session19process_prekey_impl0ECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId
  rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1pAtomId
  rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtomId
)

abbrev bug16MdpClosureAtom :=
  rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management22message_decrypt_prekeyNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1oAtom

abbrev bug16DecryptPrekeyAtom :=
  rNvCsluRIhIFoUaA_23libsignal_cli_handshake14decrypt_prekeyAtom

abbrev b16Cst16Off20Atom :=
  libsignal_cli_handshake_858b7acd910a81fd_libsignal_cli_handshake_fa6610a61f9b0302_cgu_0_rcgu_cst16_off20Atom
abbrev b16Cst16Off30Atom :=
  libsignal_cli_handshake_858b7acd910a81fd_libsignal_cli_handshake_fa6610a61f9b0302_cgu_0_rcgu_cst16_off30Atom
abbrev b16Cst16Off40Atom :=
  libsignal_cli_handshake_858b7acd910a81fd_libsignal_cli_handshake_fa6610a61f9b0302_cgu_0_rcgu_cst16_off40Atom
abbrev b16Lanon89Atom := lanon_f338034f43cf1bed19add95adef97012_89Atom
abbrev b16Lanon20Atom := lanon_f338034f43cf1bed19add95adef97012_20Atom

abbrev b16DropPpiAtomId :=
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNCNvNtCsaH01afIOROt_18libsignal_protocol7session19process_prekey_impl0ECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId
abbrev b16DropSpeAtomId :=
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId
abbrev b16DropSsAtomId :=
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId
abbrev b16TryDecClosureAtomId :=
  rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1pAtomId
abbrev b16ChainCloneAtomId :=
  rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtomId

/-! ## 1. Future Layout, Validity, & Sub-Atom Lifting Helpers -/

/-- Pointer validity for `Bug16`'s `0x7e8`-byte `message_decrypt_prekey` future. -/
@[expose] def Bug16MdpArgsValid (a : MdpFrontArgs) : Prop :=
  a.pollSretPtr ≠ 0#64 ∧ a.pollSretPtr.toNat % 8 = 0 ∧ a.pollSretPtr.toNat + 48 ≤ 2 ^ 64 ∧
  a.futPtr ≠ 0#64 ∧ a.futPtr.toNat % 16 = 0 ∧ a.futPtr.toNat + 0x7e8 ≤ 2 ^ 64 ∧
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
  a.kyberPreKeyStorePtr.toNat + 80 ≤ 2 ^ 64 ∧ a.csprngPtr ≠ 0#64

/-- Initial `0x7e8`-byte state-`0` stack layout of `Bug16`'s `message_decrypt_prekey::{closure#0}`
(state byte at `+0x2d0`). -/
@[expose] def Bug16MdpFutureInitOwn (pl : LinkPlacement)
    (futPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr csprngPtr : BitVec 64) :
    SepProp :=
  ptsToU64 futPtr .full ctPtr ∗ ptsToU64 (futPtr + 0x08#64) .full remotePtr ∗
  ptsToU64 (futPtr + 0x10#64) .full localPtr ∗ ptsToU64 (futPtr + 0x18#64) .full sessPtr ∗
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
  ptsToUninit (futPtr + 0x70#64) 0x260 ∗
  ptsToU8 (futPtr + 0x2d0#64) .full 0#8 ∗
  ptsToUninit (futPtr + 0x2d1#64) 0x517

/-- `process_prekey_impl` closure environment slots in `Bug16`'s future (`+0x2d8..+0x498`). -/
@[expose] def Bug16PpiEnv (pl : LinkPlacement) (a : MdpFrontArgs) : SepProp :=
  ptsToUninit (a.futPtr + 0x2d8#64) 0x68 ∗
  ptsToU64 (a.futPtr + 0x340#64) .full a.remoteAddrPtr ∗
  ptsToUninit (a.futPtr + 0x348#64) 0x50 ∗
  ptsToU64 (a.futPtr + 0x398#64) .full (a.ctPtr + 200#64) ∗
  ptsToU8 (a.futPtr + 0x3a0#64) .full 0#8 ∗
  ptsToUninit (a.futPtr + 0x3a1#64) 7 ∗
  ptsToU64 (a.futPtr + 0x408#64) .full a.kyberPreKeyStorePtr ∗
  ptsToU64 (a.futPtr + 0x410#64) .full (pl.atomAddr kyberPreKeyStoreVtAtom.id) ∗
  ptsToU64 (a.futPtr + 0x418#64) .full a.preKeyStorePtr ∗
  ptsToU64 (a.futPtr + 0x420#64) .full (pl.atomAddr preKeyStoreVtAtom.id) ∗
  ptsToU64 (a.futPtr + 0x428#64) .full a.identityStorePtr ∗
  ptsToU64 (a.futPtr + 0x430#64) .full (pl.atomAddr identityStoreVtAtom.id) ∗
  ptsToUninit (a.futPtr + 0x438#64) 0x40 ∗
  ptsToU64 (a.futPtr + 0x478#64) .full a.ctPtr ∗
  ptsToU64 (a.futPtr + 0x480#64) .full a.remoteAddrPtr ∗
  ptsToU64 (a.futPtr + 0x488#64) .full a.localAddrPtr ∗
  ptsToU64 (a.futPtr + 0x490#64) .full (a.futPtr + 0xe0#64)

theorem liftB16SymOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (subAtom : CodeAtom) (startOff : Nat) {sym : String} {spec : AbiSpec}
    (h : AbiCallOk onExit (pl.symAddr sym) ctx spec) :
    AbiCallOk onExit
      ((shiftAtomPl pl bug16MdpClosureAtom.id subAtom.id startOff).symAddr sym)
      (CodeAtomLoaded subAtom (shiftAtomPl pl bug16MdpClosureAtom.id subAtom.id startOff) ∗ ctx)
      spec := by
  rw [shiftAtomPl_symAddr_apply]; exact AbiCallOk.mono_ctx (sepConj_elim_right _ _) h

theorem liftB16AtomOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (subAtom : CodeAtom) (startOff : Nat) {calleeId : AtomId} {spec : AbiSpec}
    (h : AbiCallOk onExit (pl.atomAddr calleeId) ctx spec)
    (hne : calleeId ≠ subAtom.id := by decide) :
    AbiCallOk onExit
      ((shiftAtomPl pl bug16MdpClosureAtom.id subAtom.id startOff).atomAddr calleeId)
      (CodeAtomLoaded subAtom (shiftAtomPl pl bug16MdpClosureAtom.id subAtom.id startOff) ∗ ctx)
      spec := by
  rw [shiftAtomPl_atomAddr_ne pl bug16MdpClosureAtom.id subAtom.id calleeId startOff hne]
  exact AbiCallOk.mono_ctx (sepConj_elim_right _ _) h

theorem reaches_with_b16Sub {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P rest : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (subAtom : CodeAtom) (startOff localOff : Nat) {offBv : BitVec 64}
    (hcode : ctx ⊢ CodeAtomLoaded bug16MdpClosureAtom pl)
    (hven : ∀ id off, pl.veneerAt id off = none)
    (hok : checkSubCodeAtom bug16MdpClosureAtom subAtom startOff = true)
    (hoff : offBv = BitVec.ofNat 64 (startOff + localOff) := by decide)
    (hperm : P ⊢ ctx ∗ rest := by sep_frame; exact Entails.rfl)
    (hk :
      let plSub := shiftAtomPl pl bug16MdpClosureAtom.id subAtom.id startOff
      let ctxSub := CodeAtomLoaded subAtom plSub ∗ ctx
      ∀ [SepPersistent ctxSub], (ctxSub ⊢ CodeAtomLoaded subAtom plSub) →
        (∀ id off, plSub.veneerAt id off = none) →
        Reaches onExit (plSub.atomAddr subAtom.id + BitVec.ofNat 64 localOff)
          (ctxSub ∗ rest) post) :
    Reaches onExit (pl.atomAddr bug16MdpClosureAtom.id + offBv) P post := by
  subst hoff; refine Reaches.mono_pre hperm ?_
  let plSub := shiftAtomPl pl bug16MdpClosureAtom.id subAtom.id startOff
  have hsub : ctx ⊢ CodeAtomLoaded subAtom plSub :=
    Entails.trans hcode (codeAtomLoaded_subAtom hok)
  have hdup : ctx ⊢ (CodeAtomLoaded subAtom plSub ∗ ctx) :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_left ctx hsub)
  have hpc : pl.atomAddr bug16MdpClosureAtom.id + BitVec.ofNat 64 (startOff + localOff) =
      plSub.atomAddr subAtom.id + BitVec.ofNat 64 localOff := by
    dsimp only [plSub]
    rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hvenSub : ∀ id off, plSub.veneerAt id off = none :=
    shiftAtomPl_no_veneers (parentId := bug16MdpClosureAtom.id) (subId := subAtom.id)
      (startOff := startOff) hven
  rw [hpc]
  exact Reaches.mono_pre (sepConj_mono_left rest hdup) (@hk inferInstance (sepConj_elim_left _ _) hvenSub)

theorem exit_b16Sub {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) {P Q : SepProp} {post : BitVec 64 → SepProp} {pcSub : BitVec 64}
    (targetOff : BitVec 64) (hpc : pcSub = pl.atomAddr bug16MdpClosureAtom.id + targetOff)
    [hd : HasCtx ctx P] [hs : StripMdpSub ctx P Q]
    (hk : Reaches onExit (pl.atomAddr bug16MdpClosureAtom.id + targetOff) (ctx ∗ Q) post) :
    Reaches onExit pcSub P post := by
  rw [hpc]; exact Reaches.mono_pre (Entails.trans hd.dup (sepConj_mono_right ctx hs.entails)) hk

macro "exit_b16_to " c:term:max targetOff:term : tactic =>
  `(tactic| (apply exit_b16Sub $c $targetOff; on_goal 1 => (dsimp only [shiftAtomPl, shiftAtomAddr]; simp only [BEq.rfl, ↓reduceIte, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceAdd]; try rfl)))

/-! ## 2. Self-Contained Dependency Bundle for `Bug16`'s `message_decrypt_prekey` -/

/-- Heap budget for cloning one `ProtoChainData` via `SmallClonePool` entry/exit. -/
@[expose] def bug16ChainClonePhys (ch : ProtoChainData) : Nat :=
  SMALL_POOL_ENTRY_PHYS + amortizedProtoChainClonePhys ch

/-- Slot budget for cloning one `ProtoChainData` via `SmallClonePool` entry/exit. -/
@[expose] def bug16ChainCloneSlots (ch : ProtoChainData) : Nat :=
  SMALL_POOL_ENTRY_SLOTS + amortizedProtoChainCloneSlots ch

/-- `AbiSpec` for `b16ChainCloneAtom` backed by `SmallClonePool` entry/exit on `m.Heap`. -/
@[expose] def bug16ChainCloneSpec (heap : Nat → Nat → SepProp)
    (dstBlock srcBlock : BitVec 64 → Nat → SepProp) (sretPtr srcPtr : BitVec 64)
    (dq : Dfrac) (ch : ProtoChainData) (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 208 + allocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = srcPtr ∧ sretPtr.toNat + 104 ≤ 2 ^ 64 ∧
      ProtoChainCloneBounded ch ∧ bug16ChainClonePhys ch ≤ physAvail ∧
      bug16ChainCloneSlots ch ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 104 ∗ ProtoChainOwn srcBlock srcPtr dq ch ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    ProtoChainOwn dstBlock sretPtr .full ch ∗ ProtoChainOwn srcBlock srcPtr dq ch ∗
    heap (physAvail - bug16ChainClonePhys ch) (slotsAvail - bug16ChainCloneSlots ch)

#derive_abi_frames bug16ChainCloneSpec

/-- Exact callee, vtable, and `.rodata` dependencies required along `Bug16`'s single witness path
through `message_decrypt_prekey::{closure#0}` and `decrypt_prekey` (zero dependency on
`CliHrmLoadedCtx` or `CliStoresLoadedCtx`). -/
structure Bug16MdpDeps {onExit : ProcessOutcome → Prop} (pl : LinkPlacement) (ctx : SepProp)
    [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (abortPre : SepProp) where
  no_veneers : ∀ id off, pl.veneerAt id off = none
  mdp_code : ctx ⊢ CodeAtomLoaded bug16MdpClosureAtom pl
  dec_code : ctx ⊢ CodeAtomLoaded bug16DecryptPrekeyAtom pl
  max_log_off : ctx ⊢ MaxLogOffCtx pl
  -- ROData atoms used on the witness path
  cst16_20_ro : ctx ⊢ RODataAtomLoaded b16Cst16Off20Atom pl
  cst16_30_ro : ctx ⊢ RODataAtomLoaded b16Cst16Off30Atom pl
  lanon_89_ro : ctx ⊢ RODataAtomLoaded b16Lanon89Atom pl
  cst16_40_ro : ctx ⊢ RODataAtomLoaded b16Cst16Off40Atom pl
  lanon_20_ro : ctx ⊢ RODataAtomLoaded b16Lanon20Atom pl
  -- Trait vtable slots (7 slots used on our path)
  vt_sess_load : ctx ⊢
    ptsToU64 (pl.atomAddr sessionStoreVtAtom.id + 0x18#64) .discarded (pl.symAddr loadSessionSym)
  vt_sess_store : ctx ⊢
    ptsToU64 (pl.atomAddr sessionStoreVtAtom.id + 0x20#64) .discarded (pl.symAddr storeSessionSym)
  vt_id_kp : ctx ⊢
    ptsToU64 (pl.atomAddr identityStoreVtAtom.id + 0x18#64) .discarded (pl.symAddr getIdentityKeyPairSym)
  vt_id_reg : ctx ⊢
    ptsToU64 (pl.atomAddr identityStoreVtAtom.id + 0x20#64) .discarded (pl.symAddr getLocalRegistrationIdSym)
  vt_id_trusted : ctx ⊢
    ptsToU64 (pl.atomAddr identityStoreVtAtom.id + 0x30#64) .discarded (pl.symAddr isTrustedIdentitySym)
  vt_spk_get : ctx ⊢
    ptsToU64 (pl.atomAddr signedPreKeyStoreVtAtom.id + 0x18#64) .discarded (pl.symAddr getSignedPreKeySym)
  vt_kpk_get : ctx ⊢
    ptsToU64 (pl.atomAddr kyberPreKeyStoreVtAtom.id + 0x18#64) .discarded (pl.symAddr getKyberPreKeySym)
  -- Boxed future vtables (7 futures used on our path)
  vt_load_session : ctx ⊢ DynFutureVtableLoaded pl loadSessionFutVtAtom loadSessionPollAtom 24
  vt_is_trusted_id : ctx ⊢ DynFutureVtableLoaded pl isTrustedIdentityFutVtAtom isTrustedIdentityPollAtom 32
  vt_get_spk : ctx ⊢ DynFutureVtableLoaded pl getSignedPreKeyFutVtAtom getSignedPreKeyPollAtom 16
  vt_get_kpk : ctx ⊢ DynFutureVtableLoaded pl getKyberPreKeyFutVtAtom getKyberPreKeyPollAtom 16
  vt_get_id_kp : ctx ⊢ DynFutureVtableLoaded pl getIdentityKeyPairFutVtAtom getIdentityKeyPairPollAtom 16
  vt_get_local_reg : ctx ⊢ DynFutureVtableLoaded pl getLocalRegistrationIdFutVtAtom getLocalRegistrationIdPollAtom 16
  vt_store_session : ctx ⊢ DynFutureVtableLoaded pl storeSessionFutVtAtom bug16StoreSessionPollAtom 32
  -- Store methods & polls
  noop_drop_ok :
    AbiCallOk onExit (pl.atomAddr cliDropGlueGetIdentityClosureAtom.id) ctx noopRetSpec
  load_session_ok : ∀ s a pa sa,
    AbiCallOk onExit (pl.symAddr loadSessionSym) ctx (loadSessionSpec m s a pa sa)
  poll_load_session_ok : ∀ sr fp sp ap d1 d2 d3 e ch nm dv pa sa,
    AbiCallOk onExit (pl.atomAddr loadSessionPollAtom.id) ctx
      (loadSessionPollSpec m sops.sessDec sops.sessDeserBounded sr fp sp ap d1 d2 d3 e ch nm dv
        pa sa sops.sessPollPhys sops.sessPollSlots sops.pollStack)
  is_trusted_id_ok : ∀ s a k d pa sa,
    AbiCallOk onExit (pl.symAddr isTrustedIdentitySym) ctx (isTrustedIdentitySpec m s a k d pa sa)
  poll_is_trusted_id_ok : ∀ sr fp sp ap kp dr d1 d2 d3 d4 e ch nm dv ik pa sa,
    AbiCallOk onExit (pl.atomAddr isTrustedIdentityPollAtom.id) ctx
      (isTrustedIdentityPollSpec m sr fp sp ap kp dr d1 d2 d3 d4 e ch nm dv ik
        pa sa sops.pollPhys sops.pollSlots sops.pollStack)
  get_spk_ok : ∀ s id pa sa,
    AbiCallOk onExit (pl.symAddr getSignedPreKeySym) ctx (getSignedPreKeySpec m s id pa sa)
  poll_get_spk_ok : ∀ sr fp sp id d1 d2 e ch pa sa,
    AbiCallOk onExit (pl.atomAddr getSignedPreKeyPollAtom.id) ctx
      (getSignedPreKeyPollSpec m sr fp sp id d1 d2 e ch
        pa sa sops.spkPollPhys sops.spkPollSlots sops.pollStack)
  get_kpk_ok : ∀ s id pa sa,
    AbiCallOk onExit (pl.symAddr getKyberPreKeySym) ctx (getKyberPreKeySpec m s id pa sa)
  poll_get_kpk_ok : ∀ sr fp sp id d1 d2 d3 e c1 c2 pa sa,
    AbiCallOk onExit (pl.atomAddr getKyberPreKeyPollAtom.id) ctx
      (getKyberPreKeyPollSpec m sr fp sp id d1 d2 d3 e c1 c2
        pa sa sops.kpkPollPhys sops.kpkPollSlots sops.pollStack)
  get_id_kp_ok : ∀ s pa sa,
    AbiCallOk onExit (pl.symAddr getIdentityKeyPairSym) ctx (getIdentityKeyPairSpec m s pa sa)
  poll_get_id_kp_ok : ∀ sr fp sp d1 d2 e ch pa sa,
    AbiCallOk onExit (pl.atomAddr getIdentityKeyPairPollAtom.id) ctx
      (getIdentityKeyPairPollSpec m sr fp sp d1 d2 e ch
        pa sa sops.keyPollPhys sops.keyPollSlots sops.pollStack)
  get_local_reg_ok : ∀ s pa sa,
    AbiCallOk onExit (pl.symAddr getLocalRegistrationIdSym) ctx (getLocalRegistrationIdSpec m s pa sa)
  poll_get_local_reg_ok : ∀ sr fp sp d1 d2 e ch pa sa,
    AbiCallOk onExit (pl.atomAddr getLocalRegistrationIdPollAtom.id) ctx
      (getLocalRegistrationIdPollSpec m sr fp sp d1 d2 e ch
        pa sa sops.pollPhys sops.pollSlots sops.pollStack)
  store_session_ok : ∀ s a r pa sa,
    AbiCallOk onExit (pl.symAddr storeSessionSym) ctx (storeSessionSpec m s a r pa sa)
  bug16_poll_store_session_ok : ∀ sr fp sp pp ap rp dqD dqA dqR e dBs nm dv pr cu ser pa sa,
    AbiCallOk onExit (pl.atomAddr bug16StoreSessionPollAtom.id) ctx
      (bug16StoreSessionPollSpec m sops.sessEnc sops.sessSerBounded sr fp sp pp ap rp
        dqD dqA dqR e dBs nm dv pr cu ser pa sa sops.sessPollPhys sops.sessPollSlots)
  -- Runtime & local handshake helpers
  memcpy_uninit_ok : ∀ dq bs,
    AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq bs)
  no_alloc_shim_ok :
    AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      ctx rustNoAllocShimSpec
  alloc_ok : ∀ pa sa,
    AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc") ctx
      (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed)
  dealloc_ok : ∀ ptr req pa sa,
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed)
  drop_ppi_noop_ok : ∀ selfPtr dq st,
    AbiCallOk onExit (pl.atomAddr b16DropPpiAtomId) ctx
      (dropGlueProcessPrekeyImplNoopSpec selfPtr dq st)
  try_dec_closure_ok :
    AbiCallOk onExit (pl.atomAddr b16TryDecClosureAtomId) ctx tryDecryptFromRecordClosureSpec
  chain_clone_ok : ∀ sr src dq ch pa sa,
    AbiCallOk onExit (pl.atomAddr b16ChainCloneAtomId) ctx
      (bug16ChainCloneSpec m.Heap m.Block m.Block sr src dq ch pa sa m.mallocStackNeed)
  drop_ss_ok : ∀ p sd pa sa,
    AbiCallOk onExit (pl.atomAddr b16DropSsAtomId) ctx
      (dropGlueSessionStructureSpec m.Heap m.Block p sd pa sa m.freeStackNeed)
  drop_spe_ok : ∀ p pa sa,
    AbiCallOk onExit (pl.atomAddr b16DropSpeAtomId) ctx
      (dropGlueSpeAnySpec m.Heap m.Block p pa sa m.freeStackNeed)
  -- Clean protocol contracts
  hp : CliExtProtocol onExit pl ctx m F K pops abortPre

/-! ## 3. Sub-Atom Windows of `bug16MdpClosureAtom` (`34` Straight-Line Windows) -/

@[expose] def b16Win0000Atom : CodeAtom :=
  carveSubAtom bug16MdpClosureAtom "__b16_mdp" 0x0 0x58
theorem b16Win0000Atom_ok :
    checkSubCodeAtom bug16MdpClosureAtom b16Win0000Atom 0x0 = true := by rfl_kernel

@[expose] def b16Win018cAtom : CodeAtom :=
  carveSubAtom bug16MdpClosureAtom "__b16_mdp" 0x18c 0xcc
theorem b16Win018cAtom_ok :
    checkSubCodeAtom bug16MdpClosureAtom b16Win018cAtom 0x18c = true := by rfl_kernel

@[expose] def b16Win04c4Atom : CodeAtom :=
  carveSubAtom bug16MdpClosureAtom "__b16_mdp" 0x4c4 0xc
theorem b16Win04c4Atom_ok :
    checkSubCodeAtom bug16MdpClosureAtom b16Win04c4Atom 0x4c4 = true := by rfl_kernel

@[expose] def b16Win057cAtom : CodeAtom :=
  carveSubAtom bug16MdpClosureAtom "__b16_mdp" 0x57c 0x1bc
theorem b16Win057cAtom_ok :
    checkSubCodeAtom bug16MdpClosureAtom b16Win057cAtom 0x57c = true := by rfl_kernel

@[expose] def b16Win0838Atom : CodeAtom :=
  carveSubAtom bug16MdpClosureAtom "__b16_mdp" 0x838 0x64
theorem b16Win0838Atom_ok :
    checkSubCodeAtom bug16MdpClosureAtom b16Win0838Atom 0x838 = true := by rfl_kernel

@[expose] def b16Win08f8Atom : CodeAtom :=
  carveSubAtom bug16MdpClosureAtom "__b16_mdp" 0x8f8 0x8
theorem b16Win08f8Atom_ok :
    checkSubCodeAtom bug16MdpClosureAtom b16Win08f8Atom 0x8f8 = true := by rfl_kernel

@[expose] def b16Win09f0Atom : CodeAtom :=
  carveSubAtom bug16MdpClosureAtom "__b16_mdp" 0x9f0 0x24
theorem b16Win09f0Atom_ok :
    checkSubCodeAtom bug16MdpClosureAtom b16Win09f0Atom 0x9f0 = true := by rfl_kernel

@[expose] def b16Win0ee0Atom : CodeAtom :=
  carveSubAtom bug16MdpClosureAtom "__b16_mdp" 0xee0 0xdc
theorem b16Win0ee0Atom_ok :
    checkSubCodeAtom bug16MdpClosureAtom b16Win0ee0Atom 0xee0 = true := by rfl_kernel

@[expose] def b16Win1364Atom : CodeAtom :=
  carveSubAtom bug16MdpClosureAtom "__b16_mdp" 0x1364 0xd8
theorem b16Win1364Atom_ok :
    checkSubCodeAtom bug16MdpClosureAtom b16Win1364Atom 0x1364 = true := by rfl_kernel

@[expose] def b16Win0970Atom : CodeAtom :=
  carveSubAtom bug16MdpClosureAtom "__b16_mdp" 0x970 0x1c
theorem b16Win0970Atom_ok :
    checkSubCodeAtom bug16MdpClosureAtom b16Win0970Atom 0x970 = true := by rfl_kernel

@[expose] def b16Win0be4Atom : CodeAtom :=
  carveSubAtom bug16MdpClosureAtom "__b16_mdp" 0xbe4 0x178
theorem b16Win0be4Atom_ok :
    checkSubCodeAtom bug16MdpClosureAtom b16Win0be4Atom 0xbe4 = true := by rfl_kernel

@[expose] def b16Win36e8Atom : CodeAtom :=
  carveSubAtom bug16MdpClosureAtom "__b16_mdp" 0x36e8 0x8
theorem b16Win36e8Atom_ok :
    checkSubCodeAtom bug16MdpClosureAtom b16Win36e8Atom 0x36e8 = true := by rfl_kernel

@[expose] def b16Win3744Atom : CodeAtom :=
  carveSubAtom bug16MdpClosureAtom "__b16_mdp" 0x3744 0x28
theorem b16Win3744Atom_ok :
    checkSubCodeAtom bug16MdpClosureAtom b16Win3744Atom 0x3744 = true := by rfl_kernel

@[expose] def b16Win0778Atom : CodeAtom :=
  carveSubAtom bug16MdpClosureAtom "__b16_mdp" 0x778 0x1c
theorem b16Win0778Atom_ok :
    checkSubCodeAtom bug16MdpClosureAtom b16Win0778Atom 0x778 = true := by rfl_kernel

@[expose] def b16Win0a58Atom : CodeAtom :=
  carveSubAtom bug16MdpClosureAtom "__b16_mdp" 0xa58 0x78
theorem b16Win0a58Atom_ok :
    checkSubCodeAtom bug16MdpClosureAtom b16Win0a58Atom 0xa58 = true := by rfl_kernel

@[expose] def b16Win10bcAtom : CodeAtom :=
  carveSubAtom bug16MdpClosureAtom "__b16_mdp" 0x10bc 0xfc
theorem b16Win10bcAtom_ok :
    checkSubCodeAtom bug16MdpClosureAtom b16Win10bcAtom 0x10bc = true := by rfl_kernel

@[expose] def b16Win11b8Atom : CodeAtom :=
  carveSubAtom bug16MdpClosureAtom "__b16_mdp" 0x11b8 0x124
theorem b16Win11b8Atom_ok :
    checkSubCodeAtom bug16MdpClosureAtom b16Win11b8Atom 0x11b8 = true := by rfl_kernel

@[expose] def b16Win09c8Atom : CodeAtom :=
  carveSubAtom bug16MdpClosureAtom "__b16_mdp" 0x9c8 0x20
theorem b16Win09c8Atom_ok :
    checkSubCodeAtom bug16MdpClosureAtom b16Win09c8Atom 0x9c8 = true := by rfl_kernel

@[expose] def b16Win0af0Atom : CodeAtom :=
  carveSubAtom bug16MdpClosureAtom "__b16_mdp" 0xaf0 0xf4
theorem b16Win0af0Atom_ok :
    checkSubCodeAtom bug16MdpClosureAtom b16Win0af0Atom 0xaf0 = true := by rfl_kernel

@[expose] def b16Win161cAtom : CodeAtom :=
  carveSubAtom bug16MdpClosureAtom "__b16_mdp" 0x161c 0x168
theorem b16Win161cAtom_ok :
    checkSubCodeAtom bug16MdpClosureAtom b16Win161cAtom 0x161c = true := by rfl_kernel

@[expose] def b16Win1784Atom : CodeAtom :=
  carveSubAtom bug16MdpClosureAtom "__b16_mdp" 0x1784 0x9c
theorem b16Win1784Atom_ok :
    checkSubCodeAtom bug16MdpClosureAtom b16Win1784Atom 0x1784 = true := by rfl_kernel

@[expose] def b16Win195cAtom : CodeAtom :=
  carveSubAtom bug16MdpClosureAtom "__b16_mdp" 0x195c 0xe4
theorem b16Win195cAtom_ok :
    checkSubCodeAtom bug16MdpClosureAtom b16Win195cAtom 0x195c = true := by rfl_kernel

@[expose] def b16Win1ad8Atom : CodeAtom :=
  carveSubAtom bug16MdpClosureAtom "__b16_mdp" 0x1ad8 0x10
theorem b16Win1ad8Atom_ok :
    checkSubCodeAtom bug16MdpClosureAtom b16Win1ad8Atom 0x1ad8 = true := by rfl_kernel

@[expose] def b16Win1b30Atom : CodeAtom :=
  carveSubAtom bug16MdpClosureAtom "__b16_mdp" 0x1b30 0x8
theorem b16Win1b30Atom_ok :
    checkSubCodeAtom bug16MdpClosureAtom b16Win1b30Atom 0x1b30 = true := by rfl_kernel

@[expose] def b16Win1b48Atom : CodeAtom :=
  carveSubAtom bug16MdpClosureAtom "__b16_mdp" 0x1b48 0x10
theorem b16Win1b48Atom_ok :
    checkSubCodeAtom bug16MdpClosureAtom b16Win1b48Atom 0x1b48 = true := by rfl_kernel

@[expose] def b16Win1b94Atom : CodeAtom :=
  carveSubAtom bug16MdpClosureAtom "__b16_mdp" 0x1b94 0x8
theorem b16Win1b94Atom_ok :
    checkSubCodeAtom bug16MdpClosureAtom b16Win1b94Atom 0x1b94 = true := by rfl_kernel

@[expose] def b16Win1ba4Atom : CodeAtom :=
  carveSubAtom bug16MdpClosureAtom "__b16_mdp" 0x1ba4 0x18c
theorem b16Win1ba4Atom_ok :
    checkSubCodeAtom bug16MdpClosureAtom b16Win1ba4Atom 0x1ba4 = true := by rfl_kernel

@[expose] def b16Win1e80Atom : CodeAtom :=
  carveSubAtom bug16MdpClosureAtom "__b16_mdp" 0x1e80 0x84
theorem b16Win1e80Atom_ok :
    checkSubCodeAtom bug16MdpClosureAtom b16Win1e80Atom 0x1e80 = true := by rfl_kernel

@[expose] def b16Win2da8Atom : CodeAtom :=
  carveSubAtom bug16MdpClosureAtom "__b16_mdp" 0x2da8 0x18
theorem b16Win2da8Atom_ok :
    checkSubCodeAtom bug16MdpClosureAtom b16Win2da8Atom 0x2da8 = true := by rfl_kernel

@[expose] def b16Win3128Atom : CodeAtom :=
  carveSubAtom bug16MdpClosureAtom "__b16_mdp" 0x3128 0x1c
theorem b16Win3128Atom_ok :
    checkSubCodeAtom bug16MdpClosureAtom b16Win3128Atom 0x3128 = true := by rfl_kernel

@[expose] def b16Win3364Atom : CodeAtom :=
  carveSubAtom bug16MdpClosureAtom "__b16_mdp" 0x3364 0x8
theorem b16Win3364Atom_ok :
    checkSubCodeAtom bug16MdpClosureAtom b16Win3364Atom 0x3364 = true := by rfl_kernel

@[expose] def b16Win3450Atom : CodeAtom :=
  carveSubAtom bug16MdpClosureAtom "__b16_mdp" 0x3450 0x80
theorem b16Win3450Atom_ok :
    checkSubCodeAtom bug16MdpClosureAtom b16Win3450Atom 0x3450 = true := by rfl_kernel

@[expose] def b16Win3584Atom : CodeAtom :=
  carveSubAtom bug16MdpClosureAtom "__b16_mdp" 0x3584 0x38
theorem b16Win3584Atom_ok :
    checkSubCodeAtom bug16MdpClosureAtom b16Win3584Atom 0x3584 = true := by rfl_kernel

@[expose] def b16Win35f4Atom : CodeAtom :=
  carveSubAtom bug16MdpClosureAtom "__b16_mdp" 0x35f4 0xc4
theorem b16Win35f4Atom_ok :
    checkSubCodeAtom bug16MdpClosureAtom b16Win35f4Atom 0x35f4 = true := by rfl_kernel

end BugInjection.Proofs.Computational.Bug16.DecryptPrekey0
