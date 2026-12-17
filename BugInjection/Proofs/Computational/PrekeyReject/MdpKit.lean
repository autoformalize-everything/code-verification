/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import VerifiedLibraries.MuslRust -- proof-setup: allow-public-import
public import VerifiedLibraries.RustStd -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DropGlue -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.AutoCliTransfer -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2b -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyOuter -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.SynOpk.Ops -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.SynOpk.MdpCommon -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.SynOpk.OuterDecryptPrekey -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.AllocShims
public import LibsignalBinary.Proofs.Runtime.Defs
import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
import LibsignalBinary.Proofs.Cli.LinkBudgets
import LibsignalBinary.Proofs.Cli.MainBridge8
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import LibsignalBinary.Proofs.Cli.SmallClonePool1
import LibsignalBinary.Proofs.Cli.StoresDropSpe
import LibsignalBinary.Proofs.Cli.HandshakeClone0
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a2
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2a

/-!
# Shared Mutant `message_decrypt_prekey` Proof Kit (`Common.MdpKit`)

Reusable image-free separation-logic helpers, stage-boundary layouts, sub-atom combinators,
and closure-to-outer composition theorems for mutant `message_decrypt_prekey::{closure#0}`
proofs (`PrekeyReject/Bug{08,14}`, `SynOpk/Bug{04,06,07}`, `Bug16`).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048

public section

namespace BugInjection.Proofs.Computational.PrekeyReject.MdpKit

open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved AbiSpec AbiCallOk
  CodeAtomLoaded RODataAtomLoaded StackBelow stackBelow_free_uninit Reaches
  emp regsOwn ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToU128 ptsToUninit fdCredit fsEntries
  emp_sepConj sepConj_emp sepConj_comm sepConj_assoc sepConj_mono sepConj_mono_left
  sepConj_mono_right sepConj_elim_left sepConj_elim_right sepExists_intro sepExists_elim
  sepExists_mono sepExists_sepConj_left sepExists_sepConj_right pure_sepConj_intro_left
  pure_sepConj_elim_left sepImp_intro sepImp_mp pers_dup ptsTo_append
  bupd_mono bupd_sepConj
)
open AtomSep.ObjLink (AtomId CodeAtom ObjDataAtom LinkPlacement roDataAtomLoaded_noRelocs)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyAtom memcpyUninitSpec)
open VerifiedLibraries.RustStd (rustDeallocSym)
open CryptoGames.LibsignalSession (PublicKey IdentityKey KeyPair)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage KyberPayload)
open CryptoVerification.SignalSession (realCrypto realPqxdhPrims)
open LibsignalBinary.Generated.Cli (
  cst8Atom lanon_003f00a79e91920624d59726495b7b90_46Atom
  lanon_003f00a79e91920624d59726495b7b90_47Atom lanon_003f00a79e91920624d59726495b7b90_48Atom
  lanon_003f00a79e91920624d59726495b7b90_49Atom lanon_003f00a79e91920624d59726495b7b90_51Atom
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.Placement (maxLogLevelFilterSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord resultOkNeg2Word RustVecU8Own RustVecVecU8Own RustBoxSliceOwn
  PublicKeyAt IdentityKeyAt KeyPairAt KemKeyPairOwn
  ProtoSessionData ProtoChainData ProtoChainOwn OptProtoChainOwn VecProtoChainOwn
  OptPendingPreKeyOwn OptPendingKyberOwn SessionStructureOwn OptSessionStructureOwn
  SessionRecordRawOwn ProtocolAddressOwn SignalMessageOwn SpeRuntimeVal
  SignalProtocolErrorAnyOwn SignalProtocolErrorValOwn speTagBaseWord
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.DropGlue (dropGlueSessionStructureSpec)
open LibsignalBinary.Proofs.Cli.AutoCliTransfer (
  PlRemap checkTwinCodeAtom checkTwinDataAtom
  ctx_codeAtomLoaded_of_checkTwin ctx_roDataAtomLoaded_of_checkTwin abiCallOk_of_twin_entry
)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (handshakeDecryptPrekeySym)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  addressTextBytes PreKeySignalMessageOwn OptPreKeyIdAt OptKyberPayloadOwn
  OptKeyPairAt CliAddressOwn CliAddressRef
  PollReadyVecResultOwn DirOwn CliHwStorageInv
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (CurveKeyPairSerdeResultOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (
  kemKeyPairOpt kemKeyPairHeapAfter protocolAddressOwn_to_cliAddressOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  StoresTraitVtablesLoaded sessionStoreVtAtom identityStoreVtAtom preKeyStoreVtAtom
  signedPreKeyStoreVtAtom kyberPreKeyStoreVtAtom loadSessionSym storeSessionSym
  isTrustedIdentitySym saveIdentitySym getIdentityKeyPairSym getLocalRegistrationIdSym
  getPreKeySym getSignedPreKeySym getKyberPreKeySym markKyberPreKeyUsedSym
  getKyberPreKeyFutVtAtom getIdentityKeyPairFutVtAtom getLocalRegistrationIdFutVtAtom
  markKyberPreKeyUsedFutVtAtom noopRetSpec evalLoadSession dirUpsert
  BoxedFuture16SelfOwn BoxedFuture16IdOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps CliExtStoresSpqr)
open LibsignalBinary.Proofs.Cli.HrmSpecs (
  DirChanges CliHrmModelOps handshakeDecryptPrekeySpec
)
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (shiftAtomAddr shiftAtomPl)
open LibsignalBinary.Proofs.Cli.RatchetDefs (
  vecU8ClonePhysCost vecU8CloneSlotsCost amortizedProtoChainClonePhys
  amortizedProtoChainCloneSlots amortizedOptChainClonePhys amortizedOptChainCloneSlots
  amortizedVecChainClonePhys amortizedVecChainCloneSlots
  amortizedChainSliceClonePhys amortizedChainSliceCloneSlots
  optPendingPreKeyClonePhysCost optPendingPreKeyCloneSlotsCost
  optPendingKyberClonePhysCost optPendingKyberCloneSlotsCost
  mallocPhysCost_le_linear mallocSlotsCost_le_const
  amortizedSessionClonePhysCost amortizedSessionCloneSlotsCost
)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (pure_eq_emp ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (freeBlockNoRefundSpec dealloc_no_refund_in_rt_ctx)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (
  split_ptsTo_word64 split_ptsTo_word128 reaches_blr_call
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0
  word128OfBytesLE_leBytes128_pair_16 reaches_apply_sub
)
open LibsignalBinary.Proofs.Cli.SmallClonePool1 (SMALL_POOL_ENTRY_PHYS SMALL_POOL_ENTRY_SLOTS)
open LibsignalBinary.Proofs.Cli.StoresDropSpe (
  dropGlueSpeValSpec dropGlueSpeAnySpec handshake_drop_glue_spe_val_raw_ok
)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  handshakeDecryptPrekeyAtom messageDecryptPrekeyClosureAtom
  handshakeDropGlueSpeAtom handshakeDropGlueSpeJtAtom dropGlueProcessPrekeyImplNoopSpec
  reaches_pure_4th pack_rustVecU8Own_full_exact
)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (
  ClonedVecParts clonedVecParts_nonempty ofNat64_toNat ofNat64_eq_zero_iff
  reaches_strip_alloc_pure alloc_u8_pure memcpy_u8_pure
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 (tryDecryptStackNeed)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (
  MdpSavedRegs SimdV10To15Eq simdV10To15Eq_step handshakeDecPrekeyPhys handshakeDecPrekeySlots
  handshakeDecPrekeyStack tryDecryptPhysCost_le_linear tryDecryptSlotsCost_le_const
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 (
  MdpArgs MdpArgsValid simdV10To15Eq_upd split_tail40_for_exit sepImp_mp_swap
  forget_ptsTo_len split_ptsTo_word32
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (
  MdpArgsBlock Words96At uninit_merge reaches_forget_at ptsTo_eq_words96
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a1 (repack_tail36_3558)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyOuter (
  MdpFutureInitOwn MdpWakerCtxOwn MdpEnvOwn MdpClosureReadyPost
  messageDecryptPrekeyClosureStack
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 (
  tryDecryptPhysCost tryDecryptSlotsCost
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1 (
  leBytes32_word32_exact reaches_bupd_sub evalBitfield_bfi_8_56
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2a (
  MdpPko20Match pair32_word64_bytes pko20_words reaches_bind_framed word32_append_left
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2b (
  OptBlockOwn cap64_zero_iff rustBoxSlice_ptr_lens
)
open BugInjection.Proofs.Computational.SynOpk.Ops (synOpkProtocolOps)
open BugInjection.Proofs.Computational.SynOpk.MdpCommon (
  liftSubSymOk liftSubAtomOk exit_sub
)
open BugInjection.Proofs.Computational.SynOpk.OuterDecryptPrekey (
  mdpClosureSpecFor outer_decrypt_prekey_564_ok
)

attribute [local simp]
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0
  word128OfBytesLE_leBytes128_pair_16

/-! ## 1. Shared Layouts, Predicates, & Vtable Projections -/

/-- `MdpArgsValid` plus the 80-byte store-struct bounds for `identityStore`/`kyberPreKeyStore`. -/
@[expose] def MdpArgsValid80 (a : MdpArgs) : Prop :=
  MdpArgsValid a ∧
  a.identityStorePtr.toNat + 80 ≤ 2 ^ 64 ∧
  a.kyberPreKeyStorePtr.toNat + 80 ≤ 2 ^ 64

/-- `process_prekey_impl` live environment slots in `a.futPtr + 0x2c8 .. +0x488`. -/
@[expose] def MdpPpiEnv (pl : LinkPlacement) (a : MdpArgs) : SepProp :=
  ptsToUninit (a.futPtr + 0x2c8#64) 0x68 ∗
  ptsToU64 (a.futPtr + 0x330#64) .full a.remoteAddrPtr ∗
  ptsToUninit (a.futPtr + 0x338#64) 0x50 ∗
  ptsToU64 (a.futPtr + 0x388#64) .full (a.ctPtr + 0xc8#64) ∗
  ptsToU8 (a.futPtr + 0x390#64) .full 0#8 ∗
  ptsToUninit (a.futPtr + 0x391#64) 7 ∗
  ptsToU64 (a.futPtr + 0x3f8#64) .full a.kyberPreKeyStorePtr ∗
  ptsToU64 (a.futPtr + 0x400#64) .full (pl.atomAddr kyberPreKeyStoreVtAtom.id) ∗
  ptsToU64 (a.futPtr + 0x408#64) .full a.preKeyStorePtr ∗
  ptsToU64 (a.futPtr + 0x410#64) .full (pl.atomAddr preKeyStoreVtAtom.id) ∗
  ptsToU64 (a.futPtr + 0x418#64) .full a.identityStorePtr ∗
  ptsToU64 (a.futPtr + 0x420#64) .full (pl.atomAddr identityStoreVtAtom.id) ∗
  ptsToUninit (a.futPtr + 0x428#64) 0x40 ∗
  ptsToU64 (a.futPtr + 0x468#64) .full a.ctPtr ∗
  ptsToU64 (a.futPtr + 0x470#64) .full a.remoteAddrPtr ∗
  ptsToU64 (a.futPtr + 0x478#64) .full a.localAddrPtr ∗
  ptsToU64 (a.futPtr + 0x480#64) .full (a.futPtr + 0xe0#64)

/-- Compact `a.futPtr` state at `stage1 -> stage2a` (`+0x0ec0`/`+0x09c0`). -/
@[expose] def MdpFutAtSpk (pl : LinkPlacement) (a : MdpArgs) : SepProp :=
  MdpPpiEnv pl a ∗
  ptsToUninit (a.futPtr + 0x398#64) 0x60 ∗
  ptsToUninit (a.futPtr + 0x488#64) 0x69 ∗
  ptsToU8 (a.futPtr + 0x4f1#64) .full 0#8 ∗
  ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗
  ptsToUninit (a.futPtr + 0x4f3#64) 0x2e5

/-- Compact `a.futPtr` state at `stage2a -> stage2b` (`get_kyber_pre_key` launched). -/
@[expose] def MdpFutAtKpk (pl : LinkPlacement) (a : MdpArgs)
    (ourSpkKp : KeyPair) (kpkFut : BitVec 64) : SepProp :=
  MdpPpiEnv pl a ∗
  KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗
  ptsToUninit (a.futPtr + 0x3d8#64) 0x20 ∗
  ptsToUninit (a.futPtr + 0x488#64) 0x69 ∗
  ptsToU8 (a.futPtr + 0x4f1#64) .full 0#8 ∗
  ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗
  ptsToUninit (a.futPtr + 0x4f3#64) 5 ∗
  ptsToU64 (a.futPtr + 0x4f8#64) .full kpkFut ∗
  ptsToU64 (a.futPtr + 0x500#64) .full (pl.atomAddr getKyberPreKeyFutVtAtom.id) ∗
  ptsToUninit (a.futPtr + 0x508#64) 0x2d0

/-- Compact `a.futPtr` state at `stage2b -> stage2c` (`get_identity_key_pair` launched). -/
@[expose] def MdpFutAtIdBob (block : BitVec 64 → Nat → SepProp) (pl : LinkPlacement)
    (a : MdpArgs) (ourSpkKp : KeyPair) (kpkPub kpkSec : List (BitVec 8))
    (idKpFut : BitVec 64) : SepProp :=
  MdpPpiEnv pl a ∗
  KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗
  KemKeyPairOwn block (a.futPtr + 0x3d8#64) .full kpkPub kpkSec ∗
  ptsToU64 (a.futPtr + 0x488#64) .full (a.ctPtr + 0x90#64) ∗
  ptsToUninit (a.futPtr + 0x490#64) 0x20 ∗
  OptKeyPairAt (a.futPtr + 0x4b0#64) .full none ∗
  ptsToU8 (a.futPtr + 0x4f1#64) .full 1#8 ∗
  ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗
  ptsToUninit (a.futPtr + 0x4f3#64) 5 ∗
  ptsToU64 (a.futPtr + 0x4f8#64) .full idKpFut ∗
  ptsToU64 (a.futPtr + 0x500#64) .full (pl.atomAddr getIdentityKeyPairFutVtAtom.id) ∗
  ptsToUninit (a.futPtr + 0x508#64) 0x2d0

/-- Compact `a.futPtr` state at `stage2d -> stage3a` (`FreshBobCloneShape` entry). -/
@[expose] def MdpFutAtClone (block : BitVec 64 → Nat → SepProp) (pl : LinkPlacement)
    (a : MdpArgs) (bobSd : ProtoSessionData) (pko20 : List (BitVec 8)) : SepProp :=
  ptsToUninit a.futPtr 0x70 ∗
  MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
  SessionRecordRawOwn block (a.futPtr + 0xe0#64) .full [] (some bobSd) ∗
  ptsToUninit (a.futPtr + 0x250#64) 8 ∗
  ptsTo (a.futPtr + 0x258#64) .full pko20 ∗
  ptsToUninit (a.futPtr + 0x26c#64) 20 ∗
  ptsToUninit (a.futPtr + 0x280#64) 24 ∗
  ptsToUninit (a.futPtr + 0x298#64) 20 ∗
  ptsToUninit (a.futPtr + 0x2ac#64) 20 ∗
  ptsToU8 (a.futPtr + 0x2c0#64) .full 0#8 ∗
  ptsToUninit (a.futPtr + 0x2c1#64) 0x517

/-- Compact `a.futPtr` tail at `stage4a -> stage4b` (`mark_kpk` future live). -/
@[expose] def MdpFutTailAtStore (pl : LinkPlacement) (a : MdpArgs)
    (vecBs24 : List (BitVec 8)) (futK : BitVec 64) : SepProp :=
  ptsToUninit (a.futPtr + 0x250#64) 0x30 ∗
  ptsToU32 (a.futPtr + 0x280#64) .full (word32OfBytesLE vecBs24 0) ∗
  ptsToU128 (a.futPtr + 0x284#64) .full (word128OfBytesLE (vecBs24.drop 4) 0) ∗
  ptsToU32 (a.futPtr + 0x294#64) .full (word32OfBytesLE (vecBs24.drop 20) 0) ∗
  ptsToUninit (a.futPtr + 0x298#64) 0x14 ∗
  ptsToU32 (a.futPtr + 0x2ac#64) .full 0#32 ∗
  ptsToUninit (a.futPtr + 0x2b0#64) 16 ∗
  ptsToU8 (a.futPtr + 0x2c0#64) .full 0#8 ∗
  ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗
  ptsToU64 (a.futPtr + 0x2c8#64) .full futK ∗
  ptsToU64 (a.futPtr + 0x2d0#64) .full (pl.atomAddr markKyberPreKeyUsedFutVtAtom.id) ∗
  ptsToUninit (a.futPtr + 0x2d8#64) 0x500

/-- Compact `a.futPtr` state at `stage2c -> stage2d` (`get_local_registration_id` launched). -/
@[expose] def MdpFutAtLocalReg (block : BitVec 64 → Nat → SepProp) (pl : LinkPlacement)
    (a : MdpArgs) (ourSpkKp : KeyPair) (kpkPub kpkSec : List (BitVec 8))
    (bobSd0 : ProtoSessionData) (localRegFut : BitVec 64) : SepProp :=
  MdpPpiEnv pl a ∗
  KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗
  ptsToUninit (a.futPtr + 0x3d8#64) 0x20 ∗
  ptsToUninit (a.futPtr + 0x488#64) 0x69 ∗
  ptsToU8 (a.futPtr + 0x4f1#64) .full 0#8 ∗
  ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗
  ptsToUninit (a.futPtr + 0x4f3#64) 5 ∗
  SessionStructureOwn block (a.futPtr + 0x4f8#64) .full bobSd0 ∗
  ptsToU64 (a.futPtr + 0x650#64) .full (a.futPtr + 0x4f8#64) ∗
  ptsToUninit (a.futPtr + 0x658#64) 0xc0 ∗
  KemKeyPairOwn block (a.futPtr + 0x718#64) .full kpkPub kpkSec ∗
  ptsToUninit (a.futPtr + 0x738#64) 0x50 ∗
  ptsToU64 (a.futPtr + 0x788#64) .full localRegFut ∗
  ptsToU64 (a.futPtr + 0x790#64) .full (pl.atomAddr getLocalRegistrationIdFutVtAtom.id) ∗
  ptsToUninit (a.futPtr + 0x798#64) 0x40

/-- Compact `spF` state during Stage 2a/2b/2c (`0xc80` local area, `0x90..0xd8` live). -/
@[expose] def MdpSpfAtPpi (a : MdpArgs) (spF wB0 wD0 : BitVec 64) : SepProp :=
  ptsToUninit spF 0x90 ∗
  ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗
  ptsToUninit (spF + 0x98#64) 0x10 ∗
  ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗
  ptsToU64 (spF + 0xb0#64) .full wB0 ∗
  ptsToU64 (spF + 0xb8#64) .full (a.futPtr + 0x390#64) ∗
  ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗
  ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗
  ptsToU64 (spF + 0xd0#64) .full wD0 ∗
  ptsToUninit (spF + 0xd8#64) 0xba8

/-- Compact `spF` state at `stage2c -> stage2d` (`0xb0` and `0xd0` cleared). -/
@[expose] def MdpSpfAtLocalReg (a : MdpArgs) (spF : BitVec 64) : SepProp :=
  ptsToUninit spF 0x90 ∗
  ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗
  ptsToUninit (spF + 0x98#64) 0x10 ∗
  ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗
  ptsToUninit (spF + 0xb0#64) 8 ∗
  ptsToU64 (spF + 0xb8#64) .full (a.futPtr + 0x390#64) ∗
  ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗
  ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗
  ptsToUninit (spF + 0xd0#64) 8 ∗
  ptsToUninit (spF + 0xd8#64) 0xba8

/-- Compact `spF` state at `stage2d -> stage3a` (`0xb0` live). -/
@[expose] def MdpSpfAtClone (a : MdpArgs) (spF : BitVec 64) : SepProp :=
  ptsToUninit spF 0xb0 ∗
  ptsToU64 (spF + 0xb0#64) .full (a.ctPtr + 0xc8#64) ∗
  ptsToUninit (spF + 0xb8#64) 0xbc8

/-- Completed `a.futPtr` state (`state = 1#8`) returned by the closure. -/
@[expose] def MdpFutDone (a : MdpArgs) : SepProp :=
  ptsToUninit a.futPtr 0x2c0 ∗
  ptsToU8 (a.futPtr + 0x2c0#64) .full 1#8 ∗
  ptsToUninit (a.futPtr + 0x2c1#64) 0x517

theorem mdp_small_malloc_phys :
    mallocPhysCost 16 ≤ 132608 ∧ mallocPhysCost 21 ≤ 132608 ∧
    mallocPhysCost 24 ≤ 132608 ∧ mallocPhysCost 32 ≤ 132608 ∧
    mallocPhysCost 33 ≤ 200000 := by
  decide

private theorem vt_proj {pl : LinkPlacement} {ctx P : SepProp}
    (h : ctx ⊢ StoresTraitVtablesLoaded pl) (hsub : StoresTraitVtablesLoaded pl ⊢ P) :
    ctx ⊢ P := Entails.trans h hsub

theorem mdp_vt_load_session {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ StoresTraitVtablesLoaded pl) :
    ctx ⊢ ptsToU64 (pl.atomAddr sessionStoreVtAtom.id + 24#64) .discarded
      (pl.symAddr loadSessionSym) :=
  vt_proj h (by unfold StoresTraitVtablesLoaded; dsimp only; exact pure_sepConj_elim_left fun _ => by sep_cancel)

theorem mdp_vt_store_session {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ StoresTraitVtablesLoaded pl) :
    ctx ⊢ ptsToU64 (pl.atomAddr sessionStoreVtAtom.id + 32#64) .discarded
      (pl.symAddr storeSessionSym) :=
  vt_proj h (by unfold StoresTraitVtablesLoaded; dsimp only; exact pure_sepConj_elim_left fun _ => by sep_cancel)

theorem mdp_vt_is_trusted {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ StoresTraitVtablesLoaded pl) :
    ctx ⊢ ptsToU64 (pl.atomAddr identityStoreVtAtom.id + 48#64) .discarded
      (pl.symAddr isTrustedIdentitySym) :=
  vt_proj h (by unfold StoresTraitVtablesLoaded; dsimp only; exact pure_sepConj_elim_left fun _ => by sep_cancel)

theorem mdp_vt_save_id {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ StoresTraitVtablesLoaded pl) :
    ctx ⊢ ptsToU64 (pl.atomAddr identityStoreVtAtom.id + 40#64) .discarded
      (pl.symAddr saveIdentitySym) :=
  vt_proj h (by unfold StoresTraitVtablesLoaded; dsimp only; exact pure_sepConj_elim_left fun _ => by sep_cancel)

theorem mdp_vt_get_id_kp {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ StoresTraitVtablesLoaded pl) :
    ctx ⊢ ptsToU64 (pl.atomAddr identityStoreVtAtom.id + 0x18#64) .discarded
      (pl.symAddr getIdentityKeyPairSym) :=
  vt_proj h (by unfold StoresTraitVtablesLoaded; dsimp only; exact pure_sepConj_elim_left fun _ => by sep_cancel)

theorem mdp_vt_get_local_reg {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ StoresTraitVtablesLoaded pl) :
    ctx ⊢ ptsToU64 (pl.atomAddr identityStoreVtAtom.id + 0x20#64) .discarded
      (pl.symAddr getLocalRegistrationIdSym) :=
  vt_proj h (by unfold StoresTraitVtablesLoaded; dsimp only; exact pure_sepConj_elim_left fun _ => by sep_cancel)

theorem mdp_vt_get_opk {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ StoresTraitVtablesLoaded pl) :
    ctx ⊢ ptsToU64 (pl.atomAddr preKeyStoreVtAtom.id + 0x18#64) .discarded
      (pl.symAddr getPreKeySym) :=
  vt_proj h (by unfold StoresTraitVtablesLoaded; dsimp only; exact pure_sepConj_elim_left fun _ => by sep_cancel)

theorem mdp_vt_get_spk {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ StoresTraitVtablesLoaded pl) :
    ctx ⊢ ptsToU64 (pl.atomAddr signedPreKeyStoreVtAtom.id + 0x18#64) .discarded
      (pl.symAddr getSignedPreKeySym) :=
  vt_proj h (by unfold StoresTraitVtablesLoaded; dsimp only; exact pure_sepConj_elim_left fun _ => by sep_cancel)

theorem mdp_vt_get_kpk {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ StoresTraitVtablesLoaded pl) :
    ctx ⊢ ptsToU64 (pl.atomAddr kyberPreKeyStoreVtAtom.id + 0x18#64) .discarded
      (pl.symAddr getKyberPreKeySym) :=
  vt_proj h (by unfold StoresTraitVtablesLoaded; dsimp only; exact pure_sepConj_elim_left fun _ => by sep_cancel)

theorem mdp_vt_mark_kpk {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ StoresTraitVtablesLoaded pl) :
    ctx ⊢ ptsToU64 (pl.atomAddr kyberPreKeyStoreVtAtom.id + 40#64) .discarded
      (pl.symAddr markKyberPreKeyUsedSym) :=
  vt_proj h (by unfold StoresTraitVtablesLoaded; dsimp only; exact pure_sepConj_elim_left fun _ => by sep_cancel)

/-! ## 2. Twin `drop_glue<SignalProtocolError>`, Stack Free, & `rodata` Helpers -/

theorem mdp_drop_spe_val_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (dropSpeAtom : CodeAtom) (dropSpeJtAtom : ObjDataAtom) (rm : PlRemap)
    (hpres : rm.preservesMallocngSyms = true := by decide)
    (hdealloc_sym : (rm.apply pl).symAddr rustDeallocSym = pl.symAddr rustDeallocSym := by rfl)
    (hmap : rm.idMapsTo handshakeDropGlueSpeAtom.id dropSpeAtom.id = true := by decide)
    (htwin : checkTwinCodeAtom rm dropSpeAtom handshakeDropGlueSpeAtom = true)
    (hjt_twin : checkTwinDataAtom rm dropSpeJtAtom handshakeDropGlueSpeJtAtom = true)
    (selfPtr : BitVec 64) (rv : SpeRuntimeVal) (pa sa : Nat)
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hcode : ctx ⊢ CodeAtomLoaded dropSpeAtom pl)
    (hjt : ctx ⊢ RODataAtomLoaded dropSpeJtAtom pl) :
    AbiCallOk onExit (pl.atomAddr dropSpeAtom.id) ctx
      (dropGlueSpeValSpec m.Heap m.Block selfPtr rv pa sa m.freeStackNeed) := by
  have hdealloc : ∀ ptr req,
      AbiCallOk onExit ((rm.apply pl).symAddr rustDeallocSym) ctx
        (freeBlockNoRefundSpec (rm.liftMallocng m hpres).Heap (rm.liftMallocng m hpres).Block
          ptr req pa sa (rm.liftMallocng m hpres).freeStackNeed) := fun ptr req => by
    rw [hdealloc_sym]; exact dealloc_no_refund_in_rt_ctx m ptr req pa sa hplR hrt hm
  exact abiCallOk_of_twin_entry (m := rm) (aSrc := dropSpeAtom)
    (aDst := handshakeDropGlueSpeAtom) hmap
    (handshake_drop_glue_spe_val_raw_ok (pl := rm.apply pl) (rm.liftMallocng m hpres) selfPtr rv pa sa
      (rm.apply_no_veneers hno_ven)
      (ctx_codeAtomLoaded_of_checkTwin hcode htwin)
      (ctx_roDataAtomLoaded_of_checkTwin hjt hjt_twin) hdealloc)

theorem mdp_drop_spe_any_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (dropSpeAtom : CodeAtom) (dropSpeJtAtom : ObjDataAtom) (rm : PlRemap)
    (hpres : rm.preservesMallocngSyms = true := by decide)
    (hdealloc_sym : (rm.apply pl).symAddr rustDeallocSym = pl.symAddr rustDeallocSym := by rfl)
    (hmap : rm.idMapsTo handshakeDropGlueSpeAtom.id dropSpeAtom.id = true := by decide)
    (htwin : checkTwinCodeAtom rm dropSpeAtom handshakeDropGlueSpeAtom = true)
    (hjt_twin : checkTwinDataAtom rm dropSpeJtAtom handshakeDropGlueSpeJtAtom = true)
    (selfPtr : BitVec 64) (pa sa : Nat)
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hcode : ctx ⊢ CodeAtomLoaded dropSpeAtom pl)
    (hjt : ctx ⊢ RODataAtomLoaded dropSpeJtAtom pl) :
    AbiCallOk onExit (pl.atomAddr dropSpeAtom.id) ctx
      (dropGlueSpeAnySpec m.Heap m.Block selfPtr pa sa m.freeStackNeed) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [dropGlueSpeAnySpec, SignalProtocolErrorAnyOwn]
  sym_open_inv as ⟨rv, hpre⟩
  have hval := mdp_drop_spe_val_ok m dropSpeAtom dropSpeJtAtom rm hpres hdealloc_sym hmap htwin
    hjt_twin selfPtr rv pa sa hplR hno_ven hrt hm hcode hjt
  exact Reaches.mono_pre (by dsimp only [dropGlueSpeValSpec]; rw [pure_eq_emp hpre, emp_sepConj]; sep_perm)
    (hval rb (dropGlueSpeAnySpec m.Heap m.Block selfPtr pa sa m.freeStackNeed).stackNeed hsp (le_refl _))

/-- Case-splits a `BitVec 8` with `toNat ≤ 2` into `0#8 | 1#8 | 2#8`. -/
theorem bv8_le2_cases {s : BitVec 8} (h : s.toNat ≤ 2) : s = 0#8 ∨ s = 1#8 ∨ s = 2#8 := by
  have : s.toNat = 0 ∨ s.toNat = 1 ∨ s.toNat = 2 := by omega
  rcases this with h0 | h1 | h2
  · left; exact BitVec.eq_of_toNat_eq h0
  · right; left; exact BitVec.eq_of_toNat_eq h1
  · right; right; exact BitVec.eq_of_toNat_eq h2

theorem mdp_with_maxLog {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P R : SepProp} [SepPersistent ctx] {pc : BitVec 64} {post : BitVec 64 → SepProp}
    (parentId : AtomId) (subAtom : CodeAtom) (baseOff : Nat) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hperm : P ⊢ ctx ∗ R)
    (hk : Reaches onExit pc
      (ctx ∗ ptsToU64 ((shiftAtomPl pl parentId subAtom.id baseOff).symAddr maxLogLevelFilterSym)
        .discarded 0#64 ∗ R) post) :
    Reaches onExit pc P post := by
  have hdup : ctx ⊢ ctx ∗ ptsToU64
      ((shiftAtomPl pl parentId subAtom.id baseOff).symAddr maxLogLevelFilterSym)
      .discarded 0#64 :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right ctx hlog)
  exact Reaches.mono_pre (Entails.trans hperm
    (Entails.trans (sepConj_mono_left R hdup) (by rw [sepConj_assoc]; exact Entails.rfl))) hk

theorem mdp_with_rodata {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P R : SepProp} [SepPersistent ctx] {pc : BitVec 64} {post : BitVec 64 → SepProp}
    (parentId : AtomId) (subAtom : CodeAtom) (baseOff : Nat) (d : ObjDataAtom)
    (hd_ne : d.id ≠ subAtom.id)
    (hro : ctx ⊢ RODataAtomLoaded d pl) (hperm : P ⊢ ctx ∗ R)
    (hk : Reaches onExit pc
      (ctx ∗ ptsTo ((shiftAtomPl pl parentId subAtom.id baseOff).atomAddr d.id)
        .discarded d.bytes ∗ R) post)
    (hnorel : d.relocs = [] := by decide) (hlen : d.bytes.length = d.size := by decide) :
    Reaches onExit pc P post := by
  have haddr : (shiftAtomPl pl parentId subAtom.id baseOff).atomAddr d.id = pl.atomAddr d.id := by
    simp [shiftAtomPl, shiftAtomAddr, hd_ne]
  have hpts : RODataAtomLoaded d pl ⊢ ptsTo (pl.atomAddr d.id) .discarded d.bytes :=
    roDataAtomLoaded_noRelocs (hnorel := hnorel) (hlen := hlen)
  have hdup : ctx ⊢ ctx ∗ ptsTo (pl.atomAddr d.id) .discarded d.bytes :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right ctx (Entails.trans hro hpts))
  rw [haddr] at hk
  exact Reaches.mono_pre (Entails.trans hperm
    (Entails.trans (sepConj_mono_left R hdup) (by rw [sepConj_assoc]; exact Entails.rfl))) hk

theorem mdp_free_stack {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp}
    {rb0 : MachineRegs} {rem : Nat} {post : BitVec 64 → SepProp}
    (frameSize locSize : Nat) (hsum : locSize + 112 = frameSize := by decide)
    (hframe_bnd : frameSize ≤ 2 ^ 64 := by decide)
    (hf_le : frameSize ≤ rb0.sp.toNat)
    (hperm : P ⊢ StackBelow (rb0.sp - BitVec.ofNat 64 frameSize) rem ∗
      ptsToUninit (rb0.sp - BitVec.ofNat 64 frameSize) locSize ∗
      MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ R)
    (hk : Reaches onExit pc (StackBelow rb0.sp (rem + frameSize) ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  dsimp only [MdpSavedRegs]
  let sb := rb0.sp - 0x70#64
  refine reaches_forget_at sb 16 (hlen := rfl) ?_
  refine reaches_forget_at (sb + 0x10#64) 16 (hlen := rfl) ?_
  refine reaches_forget_at (sb + 0x20#64) 16 (hlen := rfl) ?_
  refine reaches_forget_at (sb + 0x30#64) 16 (hlen := rfl) ?_
  refine reaches_forget_at (sb + 0x40#64) 16 (hlen := rfl) ?_
  refine reaches_forget_at (sb + 0x50#64) 16 (hlen := rfl) ?_
  refine reaches_forget_at (sb + 0x60#64) 16 (hlen := rfl) ?_
  sep_rw [uninit_merge sb 16 16 32, uninit_merge sb 32 16 48, uninit_merge sb 48 16 64,
    uninit_merge sb 64 16 80, uninit_merge sb 80 16 96, uninit_merge sb 96 16 112]
  have hsb : (rb0.sp - BitVec.ofNat 64 frameSize) + BitVec.ofNat 64 locSize = sb := by
    dsimp only [sb]
    have h112 : (0x70#64 : BitVec 64) = BitVec.ofNat 64 112 := rfl
    rw [h112, ← hsum, BitVec.ofNat_add]; bv_omega
  rw [← hsb]
  sep_rw [uninit_merge (rb0.sp - BitVec.ofNat 64 frameSize) locSize 112 frameSize hsum hframe_bnd]
  have hfree := stackBelow_free_uninit (sp := rb0.sp) (rem := rem) (frame := frameSize) hf_le
  refine Reaches.mono_pre (Entails.trans (by sep_perm : _ ⊢
    (StackBelow (rb0.sp - BitVec.ofNat 64 frameSize) rem ∗
      ptsToUninit (rb0.sp - BitVec.ofNat 64 frameSize) frameSize) ∗ R) ?_) hk
  rw [hfree]; exact Entails.rfl

theorem mdp_simd_after_call {r0 r1 r2 r3 r4 : MachineRegs}
    (h : SimdV10To15Eq r0 r1) (hcs : CalleeSavedPreserved r2 r3)
    (a10 : r2.simd.v10 = r1.simd.v10 := by rfl) (a11 : r2.simd.v11 = r1.simd.v11 := by rfl)
    (a12 : r2.simd.v12 = r1.simd.v12 := by rfl) (a13 : r2.simd.v13 = r1.simd.v13 := by rfl)
    (a14 : r2.simd.v14 = r1.simd.v14 := by rfl) (a15 : r2.simd.v15 = r1.simd.v15 := by rfl)
    (b10 : r4.simd.v10 = r3.simd.v10 := by rfl) (b11 : r4.simd.v11 = r3.simd.v11 := by rfl)
    (b12 : r4.simd.v12 = r3.simd.v12 := by rfl) (b13 : r4.simd.v13 = r3.simd.v13 := by rfl)
    (b14 : r4.simd.v14 = r3.simd.v14 := by rfl) (b15 : r4.simd.v15 = r3.simd.v15 := by rfl) :
    SimdV10To15Eq r0 r4 :=
  simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd h a10 a11 a12 a13 a14 a15) hcs)
    b10 b11 b12 b13 b14 b15

/-! ## 3. Shared Byte, Lens, Ownership, & Uninit-Segment Lemmas -/

theorem cliAddressOwn_split_ref (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (dq : Dfrac) (nm : List (BitVec 8)) (dv : BitVec 8) :
    CliAddressOwn block p dq nm dv ⊢
      ∃ₛ pad7 : List (BitVec 8), ⌜pad7.length = 7⌝ ∗
        CliAddressRef block p dq nm dv ∗ ptsTo (p + 25#64) dq pad7 := by
  unfold CliAddressOwn CliAddressRef
  refine sepExists_elim fun pad7 => pure_sepConj_elim_left fun ⟨h32, h7⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro _ pad7)
  rw [pure_eq_emp h7, emp_sepConj, pure_eq_emp h32, emp_sepConj]; sep_perm

theorem cliAddressOwn_of_ref (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (dq : Dfrac) (nm : List (BitVec 8)) (dv : BitVec 8)
    {pad7 : List (BitVec 8)} (h7 : pad7.length = 7) :
    CliAddressRef block p dq nm dv ∗ ptsTo (p + 25#64) dq pad7 ⊢
      CliAddressOwn block p dq nm dv := by
  unfold CliAddressRef CliAddressOwn
  refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ⌜p.toNat + 32 ≤ 2 ^ 64⌝ ∗ _)
    (pure_sepConj_elim_left fun h32 => ?_)
  refine Entails.trans ?_ (sepExists_intro _ pad7)
  rw [pure_eq_emp ⟨h32, h7⟩, emp_sepConj]; sep_perm

theorem publicKey_serialize_len (pk : PublicKey) : pk.serialize.length = 33 := by
  unfold PublicKey.serialize; simp [pk.bytes.toList_length]

theorem split_bs360 (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 360) :
    ptsTo p .full bs =
      (ptsToU64 p .full (word64OfBytesLE bs 0) ∗
        ptsTo (p + 8#64) .full ((bs.drop 8).take 40) ∗
        ptsTo (p + 48#64) .full (bs.drop 48)) := by
  rw [split_ptsTo_word64 p (n := 352) h]
  have hdrop : bs.drop 8 = (bs.drop 8).take 40 ++ bs.drop 48 := by
    have := (List.take_append_drop 40 (bs.drop 8)).symm
    simpa [List.drop_drop] using this
  have ht40 : ((bs.drop 8).take 40).length = 40 := by simp [h]
  have hd312 : (bs.drop 48).length = 312 := by simp [h]
  conv_lhs => rw [hdrop]
  rw [ptsTo_append (addr := p + 8#64) (by rw [ht40, hd312]; decide), ht40,
    show (p + 8#64) + BitVec.ofNat 64 40 = p + 48#64 by bv_omega]

theorem fold_mdpArgsBlock_q (pl : LinkPlacement) (p : BitVec 64) (a : MdpArgs) :
    (ptsTo p .full (leBytes64 a.ctPtr ++ leBytes64 a.remoteAddrPtr) ∗
      ptsTo (p + 0x10#64) .full (leBytes64 a.localAddrPtr ++ leBytes64 a.sessionStorePtr) ∗
      ptsTo (p + 0x20#64) .full
        (leBytes64 (pl.atomAddr sessionStoreVtAtom.id) ++ leBytes64 a.identityStorePtr) ∗
      ptsTo (p + 0x30#64) .full
        (leBytes64 (pl.atomAddr identityStoreVtAtom.id) ++ leBytes64 a.preKeyStorePtr) ∗
      ptsTo (p + 0x40#64) .full
        (leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++ leBytes64 a.signedPreKeyStorePtr) ∗
      ptsTo (p + 0x50#64) .full
        (leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 a.kyberPreKeyStorePtr) ∗
      ptsTo (p + 0x60#64) .full
        (leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id) ++ leBytes64 a.csprngPtr)) =
      MdpArgsBlock pl p a := by
  dsimp only [MdpArgsBlock]
  rw [← ptsToU64_pair_eq p, ← ptsToU64_pair_eq (p + 0x10#64), ← ptsToU64_pair_eq (p + 0x20#64),
    ← ptsToU64_pair_eq (p + 0x30#64), ← ptsToU64_pair_eq (p + 0x40#64),
    ← ptsToU64_pair_eq (p + 0x50#64), ← ptsToU64_pair_eq (p + 0x60#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

theorem leBytes128_append (b a : BitVec 64) :
    leBytes128 (b ++ a) = leBytes64 a ++ leBytes64 b := by
  have h : word128OfBytesLE (leBytes64 a ++ leBytes64 b) 0 = b ++ a := by simp
  rw [← h, AtomSep.Pure.leBytes128_word128OfBytesLE (by simp), List.drop_zero,
    List.take_of_length_le (by simp)]

theorem leBytes128_quad64_hi (a b c d : BitVec 64) :
    leBytes128 (word128OfBytesLE
      (leBytes64 a ++ (leBytes64 b ++ (leBytes64 c ++ leBytes64 d))) 16) =
      leBytes64 c ++ leBytes64 d := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp),
    ← List.append_assoc (leBytes64 a), List.drop_append_of_le_length (by simp)]
  change (List.drop 0 (leBytes64 c ++ leBytes64 d)).take 16 = leBytes64 c ++ leBytes64 d
  rw [List.drop_zero, List.take_of_length_le (by simp)]

theorem word128_quad64_0 (a b c d : BitVec 64) :
    word128OfBytesLE (leBytes64 a ++ leBytes64 b ++ (leBytes64 c ++ leBytes64 d)) 0 = b ++ a := by
  have h : leBytes128 (word128OfBytesLE
      (leBytes64 a ++ leBytes64 b ++ (leBytes64 c ++ leBytes64 d)) 0) =
      leBytes64 a ++ leBytes64 b := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp), List.drop_zero,
      List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  have h2 := congrArg (fun bs => word128OfBytesLE bs 0) h
  rw [AtomSep.Pure.word128OfBytesLE_leBytes128] at h2
  exact h2.trans (by simp)

theorem readSlice32_quad64 (a b c d : BitVec 64) :
    AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b ++ (leBytes64 c ++ leBytes64 d)) 0 32 =
      leBytes64 a ++ leBytes64 b ++ (leBytes64 c ++ leBytes64 d) := by
  unfold AtomSep.Pure.readSlice leBytes64; rfl

theorem ptsTo32_pair16_split (p : BitVec 64) (a b c d : BitVec 64) :
    ptsTo p .full (leBytes64 a ++ leBytes64 b ++ (leBytes64 c ++ leBytes64 d)) =
      (ptsTo p .full (leBytes64 a ++ leBytes64 b) ∗
        ptsTo (p + 0x10#64) .full (leBytes64 c ++ leBytes64 d)) := by
  have h := ptsTo_append (addr := p) (dq := .full)
    (bs1 := leBytes64 a ++ leBytes64 b) (bs2 := leBytes64 c ++ leBytes64 d) (by simp)
  rw [show (leBytes64 a ++ leBytes64 b).length = 16 from rfl,
    show p + BitVec.ofNat 64 16 = p + 0x10#64 from rfl] at h
  exact h

theorem word64_cons_trunc8 (b : BitVec 8) {rest : List (BitVec 8)}
    (h : 7 ≤ rest.length) : (word64OfBytesLE (b :: rest) 0).truncate 8 = b := by
  have hb : leBytes64 (word64OfBytesLE (b :: rest) 0) = b :: rest.take 7 := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by simp; omega), List.drop_zero]; rfl
  unfold leBytes64 at hb
  have h0 := List.head_eq_of_cons_eq hb
  have h1 : BitVec.extractLsb' 0 8 (word64OfBytesLE (b :: rest) 0) =
      (word64OfBytesLE (b :: rest) 0).truncate 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, Nat.zero_add, hi,
      decide_true, Bool.true_and]
  exact h1.symm.trans h0

theorem readSlice8_u32_pair (d0 d1 : BitVec 32) :
    AtomSep.Pure.readSlice (leBytes32 d0 ++ leBytes32 d1) 0 8 = leBytes32 d0 ++ leBytes32 d1 := rfl

theorem word32_u32_pair_0 (d0 d1 : BitVec 32) :
    word32OfBytesLE (leBytes32 d0 ++ leBytes32 d1) 0 = d0 := word32_append_left d0 (leBytes32 d1)

theorem word32_u32_pair_4 (d0 d1 : BitVec 32) :
    word32OfBytesLE (leBytes32 d0 ++ leBytes32 d1) 4 = d1 := by
  have hd : (leBytes32 d0 ++ leBytes32 d1).drop 4 = leBytes32 d1 :=
    @List.drop_left _ (leBytes32 d0) (leBytes32 d1)
  have h : leBytes32 (word32OfBytesLE (leBytes32 d0 ++ leBytes32 d1) 4) = leBytes32 d1 := by
    rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by simp), hd, List.take_of_length_le (by simp)]
  simpa only [AtomSep.Pure.word32OfBytesLE_leBytes32] using
    congrArg (fun bs => word32OfBytesLE bs 0) h

theorem zero_or_zext64_trunc32 (x : BitVec 32) :
    BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 x) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

theorem kemKeyPairHeapAfter_eq_some {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl) {pubBs privBs ek dk : List (BitVec 8)}
    (pa sa : Nat) (hsome : kemKeyPairOpt pubBs privBs = some (ek, dk)) :
    kemKeyPairHeapAfter m pubBs privBs pa sa =
      m.Heap (pa - mallocPhysCost 1568 - mallocPhysCost 3168)
        (sa - mallocSlotsCost 1568 - mallocSlotsCost 3168) := by
  unfold kemKeyPairOpt at hsome; split at hsome
  · rename_i hc; simp only [Bool.and_eq_true] at hc
    unfold kemKeyPairHeapAfter; simp [hc.1.1.1, hc.1.1.2, hc.1.2, hc.2]
  · cases hsome

theorem sessionStructure_regIds_lens (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (sd : ProtoSessionData) (remReg locReg : BitVec 32) :
    SessionStructureOwn block ptr .full sd ⊢
      ptsToU32 (ptr + 0x150#64) .full sd.remoteRegistrationId ∗
      ptsToU32 (ptr + 0x154#64) .full sd.localRegistrationId ∗
      ((ptsToU32 (ptr + 0x150#64) .full remReg ∗ ptsToU32 (ptr + 0x154#64) .full locReg) -∗
        SessionStructureOwn block ptr .full
          { sd with remoteRegistrationId := remReg, localRegistrationId := locReg }) := by
  unfold SessionStructureOwn; refine pure_sepConj_elim_left fun hbnd => ?_
  let Rest :=
    RustVecU8Own block ptr .full sd.localIdentityPublic ∗
    RustVecU8Own block (ptr + 0x18#64) .full sd.remoteIdentityPublic ∗
    RustVecU8Own block (ptr + 0x30#64) .full sd.rootKey ∗
    VecProtoChainOwn block (ptr + 0x48#64) .full sd.receiverChains ∗
    RustVecU8Own block (ptr + 0x60#64) .full sd.aliceBaseKey ∗
    RustVecU8Own block (ptr + 0x78#64) .full sd.pqRatchetState ∗
    OptProtoChainOwn block (ptr + 0x90#64) .full sd.senderChain ∗
    OptPendingPreKeyOwn block (ptr + 0xf8#64) .full sd.pendingPreKey ∗
    OptPendingKyberOwn block (ptr + 0x128#64) .full sd.pendingKyberPreKey ∗
    ptsToU32 (ptr + 0x148#64) .full sd.sessionVersion ∗
    ptsToU32 (ptr + 0x14c#64) .full sd.previousCounter
  refine Entails.trans (by dsimp only [Rest]; sep_perm :
      _ ⊢ ptsToU32 (ptr + 0x150#64) .full sd.remoteRegistrationId ∗
        ptsToU32 (ptr + 0x154#64) .full sd.localRegistrationId ∗ Rest)
    (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
  dsimp only [Rest]; rw [pure_eq_emp hbnd, emp_sepConj]; sep_perm

theorem split_tail36 (p : BitVec 64) {tail36 : List (BitVec 8)} (hlen : tail36.length = 36) :
    ptsTo p .full tail36 =
      (ptsToU32 p .full (word32OfBytesLE tail36 0) ∗
        ptsToU64 (p + 4#64) .full (word64OfBytesLE (tail36.drop 4) 0) ∗
        ptsToU64 (p + 12#64) .full (word64OfBytesLE (tail36.drop 12) 0) ∗
        ptsToU64 (p + 20#64) .full (word64OfBytesLE (tail36.drop 20) 0) ∗
        ptsToU64 (p + 28#64) .full (word64OfBytesLE (tail36.drop 28) 0)) := by
  rw [split_ptsTo_word32 p (n := 32) (by omega),
      split_ptsTo_word64 (p + 4#64) (n := 24) (by simp [hlen]),
      split_ptsTo_word64 ((p + 4#64) + 8#64) (n := 16) (by simp [hlen]),
      split_ptsTo_word64 (((p + 4#64) + 8#64) + 8#64) (n := 8) (by simp [hlen]),
      split_ptsTo_word64 ((((p + 4#64) + 8#64) + 8#64) + 8#64) (n := 0) (by simp [hlen])]
  have hnil : List.drop 8 (List.drop 8 (List.drop 8 (List.drop 8 (List.drop 4 tail36)))) = [] := by
    simp [hlen]
  rw [hnil, AtomSep.ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]

theorem pksm_pko_none_lens (block : BitVec 64 → Nat → SepProp) (ctPtr : BitVec 64)
    (dqCt : Dfrac) (pm : PreKeySignalMessage) (kp : KyberPayload)
    (innerAddrs : Option (List (BitVec 8)))
    (hkp : pm.kyberPayload = some kp) (hopk : pm.preKeyId = none) :
    PreKeySignalMessageOwn block ctPtr dqCt pm innerAddrs ⊢
      ∃ₛ (d1 : BitVec 32) (kpCtPtr : BitVec 64), ⌜kpCtPtr ≠ 0#64⌝ ∗
        ptsTo (ctPtr + 0x78#64) dqCt (leBytes32 0#32 ++ leBytes32 d1) ∗
        ptsToU64 (ctPtr + 0x90#64) dqCt kpCtPtr ∗
        ptsToU32 (ctPtr + 0xa0#64) dqCt kp.preKeyId ∗
        ptsToU32 (ctPtr + 0xe8#64) dqCt pm.registrationId ∗
        ptsToU32 (ctPtr + 0xec#64) dqCt pm.signedPreKeyId ∗
        ((ptsTo (ctPtr + 0x78#64) dqCt (leBytes32 0#32 ++ leBytes32 d1) ∗
          ptsToU64 (ctPtr + 0x90#64) dqCt kpCtPtr ∗
          ptsToU32 (ctPtr + 0xa0#64) dqCt kp.preKeyId ∗
          ptsToU32 (ctPtr + 0xe8#64) dqCt pm.registrationId ∗
          ptsToU32 (ctPtr + 0xec#64) dqCt pm.signedPreKeyId) -∗
          PreKeySignalMessageOwn block ctPtr dqCt pm innerAddrs) := by
  unfold PreKeySignalMessageOwn; rw [hkp, hopk]
  dsimp only [OptPreKeyIdAt, OptKyberPayloadOwn]
  refine sepExists_elim fun pad7 => pure_sepConj_elim_left fun ⟨h248, hl7⟩ => ?_
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine sepExists_elim fun pad4 => sepExists_elim fun tail4 => ?_
  refine Entails.trans (by sep_perm : _ ⊢
      ⌜(ctPtr + 0x78#64).toNat + 8 ≤ 2 ^ 64 ∧ tail4.length = 4⌝ ∗
      (⌜(ctPtr + 0x90#64).toNat + 24 ≤ 2 ^ 64 ∧ pad4.length = 4⌝ ∗
      (RustBoxSliceOwn block (ctPtr + 0x90#64) dqCt kp.ciphertext ∗ _))) ?_
  refine pure_sepConj_elim_left fun ⟨h78, htl4⟩ => pure_sepConj_elim_left fun ⟨h24, hl4⟩ => ?_
  refine Entails.trans (sepConj_mono_left _ (rustBoxSlice_ptr_lens block (ctPtr + 0x90#64) dqCt
    kp.ciphertext)) ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun kpCtPtr => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hne => ?_
  let d1 := word32OfBytesLE tail4 0
  have hd1 : leBytes32 d1 = tail4 := leBytes32_word32_exact htl4
  have hm78 := (ptsTo_append (addr := ctPtr + 0x78#64) (dq := dqCt)
    (bs1 := leBytes32 0#32) (bs2 := leBytes32 d1) (by simp)).symm
  have h78_eq : (ptsToU32 (ctPtr + 0x78#64) dqCt 0#32 ∗ ptsTo ((ctPtr + 0x78#64) + 4#64) dqCt tail4) =
      ptsTo (ctPtr + 0x78#64) dqCt (leBytes32 0#32 ++ leBytes32 d1) := by
    dsimp only [ptsToU32]; rw [← hd1]
    simpa only [show (leBytes32 0#32).length = 4 from rfl] using hm78
  refine Entails.trans ?_ (sepExists_intro _ d1)
  refine Entails.trans ?_ (sepExists_intro _ kpCtPtr)
  rw [pure_eq_emp hne, emp_sepConj, show (ctPtr + 0x90#64) + 16#64 = ctPtr + 0xa0#64 by bv_omega]
  let Rest := SignalMessageOwn block ctPtr dqCt pm.message innerAddrs ∗
    RustBoxSliceOwn block (ctPtr + 0x80#64) dqCt pm.serialized ∗
    (ptsToU64 (ctPtr + 0x90#64) dqCt kpCtPtr -∗
      RustBoxSliceOwn block (ctPtr + 0x90#64) dqCt kp.ciphertext) ∗
    ptsTo ((ctPtr + 0x90#64) + 20#64) dqCt pad4 ∗
    PublicKeyAt (ctPtr + 0xa8#64) dqCt pm.baseKey ∗
    IdentityKeyAt (ctPtr + 0xc8#64) dqCt pm.identityKey ∗
    ptsToU8 (ctPtr + 0xf0#64) dqCt pm.messageVersion ∗
    ptsTo (ctPtr + 0xf1#64) dqCt pad7
  refine Entails.trans (by dsimp only [Rest]; rw [← h78_eq]; sep_perm :
      _ ⊢ ptsTo (ctPtr + 0x78#64) dqCt (leBytes32 0#32 ++ leBytes32 d1) ∗
        ptsToU64 (ctPtr + 0x90#64) dqCt kpCtPtr ∗
        ptsToU32 (ctPtr + 0xa0#64) dqCt kp.preKeyId ∗
        ptsToU32 (ctPtr + 0xe8#64) dqCt pm.registrationId ∗
        ptsToU32 (ctPtr + 0xec#64) dqCt pm.signedPreKeyId ∗ Rest)
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))))))
  dsimp only [Rest]; rw [← h78_eq]
  sep_rw [sepImp_mp_swap (ptsToU64 (ctPtr + 0x90#64) dqCt kpCtPtr)
    (RustBoxSliceOwn block (ctPtr + 0x90#64) dqCt kp.ciphertext)]
  refine Entails.trans ?_ (sepExists_intro _ pad7)
  refine Entails.trans ?_ (sepExists_intro _ pad4)
  refine Entails.trans ?_ (sepExists_intro _ tail4)
  rw [pure_eq_emp ⟨h248, hl7⟩, emp_sepConj, pure_eq_emp ⟨h78, htl4⟩, emp_sepConj,
      pure_eq_emp ⟨h24, hl4⟩, emp_sepConj]; sep_perm

theorem repack_pksm_own {block : BitVec 64 → Nat → SepProp}
    {ctPtr : BitVec 64} {dqCt : Dfrac} {pm : PreKeySignalMessage}
    {innerAddrs : Option (List (BitVec 8))} {pad7Pm : List (BitVec 8)}
    (hct248 : ctPtr.toNat + 248 ≤ 2 ^ 64) (hpad7 : pad7Pm.length = 7) :
    (SignalMessageOwn block ctPtr dqCt pm.message innerAddrs ∗
      OptPreKeyIdAt (ctPtr + 0x78#64) dqCt pm.preKeyId ∗
      RustBoxSliceOwn block (ctPtr + 0x80#64) dqCt pm.serialized ∗
      OptKyberPayloadOwn block (ctPtr + 0x90#64) dqCt pm.kyberPayload ∗
      PublicKeyAt (ctPtr + 0xa8#64) dqCt pm.baseKey ∗
      IdentityKeyAt (ctPtr + 0xc8#64) dqCt pm.identityKey ∗
      ptsToU32 (ctPtr + 0xe8#64) dqCt pm.registrationId ∗
      ptsToU32 (ctPtr + 0xec#64) dqCt pm.signedPreKeyId ∗
      ptsToU8 (ctPtr + 0xf0#64) dqCt pm.messageVersion ∗
      ptsTo (ctPtr + 0xf1#64) dqCt pad7Pm) ⊢
    PreKeySignalMessageOwn block ctPtr dqCt pm innerAddrs := by
  dsimp only [PreKeySignalMessageOwn]
  refine Entails.trans ?_ (sepExists_intro _ pad7Pm)
  exact pure_sepConj_intro_left ⟨hct248, hpad7⟩ (by sep_perm)

theorem repack_pksm_addrs {block : BitVec 64 → Nat → SepProp}
    {ctPtr remotePtr localPtr : BitVec 64} {dqCt dqR dqL : Dfrac}
    {pm : PreKeySignalMessage} {innerAddrs : Option (List (BitVec 8))}
    {rName lName pad7Pm : List (BitVec 8)} {rDev lDev : BitVec 8}
    {rDev32 lDev32 : BitVec 32}
    (hct248 : ctPtr.toNat + 248 ≤ 2 ^ 64) (hpad7 : pad7Pm.length = 7)
    (hr32 : rDev32.truncate 8 = rDev) (hl32 : lDev32.truncate 8 = lDev) :
    (SignalMessageOwn block ctPtr dqCt pm.message innerAddrs ∗
      OptPreKeyIdAt (ctPtr + 0x78#64) dqCt pm.preKeyId ∗
      RustBoxSliceOwn block (ctPtr + 0x80#64) dqCt pm.serialized ∗
      OptKyberPayloadOwn block (ctPtr + 0x90#64) dqCt pm.kyberPayload ∗
      PublicKeyAt (ctPtr + 0xa8#64) dqCt pm.baseKey ∗
      IdentityKeyAt (ctPtr + 0xc8#64) dqCt pm.identityKey ∗
      ptsToU32 (ctPtr + 0xe8#64) dqCt pm.registrationId ∗
      ptsToU32 (ctPtr + 0xec#64) dqCt pm.signedPreKeyId ∗
      ptsToU8 (ctPtr + 0xf0#64) dqCt pm.messageVersion ∗
      ptsTo (ctPtr + 0xf1#64) dqCt pad7Pm ∗
      ProtocolAddressOwn block remotePtr dqR rName rDev32 ∗
      ProtocolAddressOwn block localPtr dqL lName lDev32) ⊢
    (PreKeySignalMessageOwn block ctPtr dqCt pm innerAddrs ∗
      CliAddressOwn block remotePtr dqR rName rDev ∗
      CliAddressOwn block localPtr dqL lName lDev) := by
  have hrA := hr32 ▸ protocolAddressOwn_to_cliAddressOwn block remotePtr dqR rName rDev32
  have hlA := hl32 ▸ protocolAddressOwn_to_cliAddressOwn block localPtr dqL lName lDev32
  exact Entails.trans (by sep_perm)
    (Entails.trans (sepConj_mono_left _ (repack_pksm_own hct248 hpad7))
      (sepConj_mono_right _ (sepConj_mono hrA hlA)))

theorem split_pko20_16_4 (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 20) :
    ptsTo p .full bs =
      (ptsToU128 p .full (word128OfBytesLE bs 0) ∗
        ptsToU32 (p + 16#64) .full (word32OfBytesLE (bs.drop 16) 0)) := by
  rw [split_ptsTo_word128 p (n := 4) h, split_ptsTo_word32 (p + 16#64) (n := 0) (by simp [h]),
      show List.drop 4 (List.drop 16 bs) = [] by simp [h], AtomSep.ptsTo_nil, sepConj_emp]

theorem split_pko20_words5 (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 20) :
    ptsTo p .full bs =
      (ptsToU32 p .full (word32OfBytesLE bs 0) ∗
        ptsToU32 (p + 4#64) .full (word32OfBytesLE (bs.drop 4) 0) ∗
        ptsToU32 (p + 8#64) .full (word32OfBytesLE (bs.drop 8) 0) ∗
        ptsToU32 (p + 12#64) .full (word32OfBytesLE (bs.drop 12) 0) ∗
        ptsToU32 (p + 16#64) .full (word32OfBytesLE (bs.drop 16) 0)) := by
  rw [split_ptsTo_word32 p (n := 16) h,
      split_ptsTo_word32 (p + 4#64) (n := 12) (by simp [h]),
      split_ptsTo_word32 ((p + 4#64) + 4#64) (n := 8) (by simp [h]),
      split_ptsTo_word32 (((p + 4#64) + 4#64) + 4#64) (n := 4) (by simp [h]),
      split_ptsTo_word32 ((((p + 4#64) + 4#64) + 4#64) + 4#64) (n := 0) (by simp [h])]
  have hnil : ((((bs.drop 4).drop 4).drop 4).drop 4).drop 4 = [] := by simp [h]
  rw [hnil, AtomSep.ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]

theorem split_pko16_words4 (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 20) :
    ptsToU128 p .full (word128OfBytesLE bs 0) =
      (ptsToU32 p .full (word32OfBytesLE bs 0) ∗
        ptsToU32 (p + 4#64) .full (word32OfBytesLE (bs.drop 4) 0) ∗
        ptsToU32 (p + 8#64) .full (word32OfBytesLE (bs.drop 8) 0) ∗
        ptsToU32 (p + 12#64) .full (word32OfBytesLE (bs.drop 12) 0)) := by
  have h16 : (bs.take 16).length = 16 := by simp [h]
  have heq : ptsToU128 p .full (word128OfBytesLE bs 0) = ptsTo p .full (bs.take 16) := by
    dsimp only [ptsToU128]
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero]
  rw [heq,
      split_ptsTo_word32 p (n := 12) h16,
      split_ptsTo_word32 (p + 4#64) (n := 8) (by simp [h16]),
      split_ptsTo_word32 ((p + 4#64) + 4#64) (n := 4) (by simp [h16]),
      split_ptsTo_word32 (((p + 4#64) + 4#64) + 4#64) (n := 0) (by simp [h16]),
      show ((((bs.take 16).drop 4).drop 4).drop 4).drop 4 = [] by simp,
      AtomSep.ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
  have hw : ∀ k, k ≤ 12 → word32OfBytesLE ((bs.take 16).drop k) 0 = word32OfBytesLE (bs.drop k) 0 := by
    intro k hk
    have e1 : leBytes32 (word32OfBytesLE ((bs.take 16).drop k) 0) = ((bs.take 16).drop k).take 4 := by
      rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by simp [h]; omega), List.drop_zero]
    have e2 : leBytes32 (word32OfBytesLE (bs.drop k) 0) = (bs.drop k).take 4 := by
      rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by simp [h]; omega), List.drop_zero]
    have et : ((bs.take 16).drop k).take 4 = (bs.drop k).take 4 := by
      rw [List.drop_take, List.take_take, show min 4 (16 - k) = 4 by omega]
    simpa [AtomSep.Pure.word32OfBytesLE_leBytes32] using
      congrArg (fun l => word32OfBytesLE l 0) (e1.trans (et.trans e2.symm))
  have hw0 := hw 0 (by omega); simp only [List.drop_zero] at hw0
  rw [hw0, hw 4 (by omega), hw 8 (by omega), hw 12 (by omega)]

theorem join_bool_tail40 (p : BitVec 64) (b : BitVec 8) {tail39 : List (BitVec 8)}
    (hl39 : tail39.length = 39) :
    (ptsToU8 p .full b ∗ ptsTo (p + 1#64) .full tail39) = ptsTo p .full (b :: tail39) := by
  dsimp only [ptsToU8]
  have h := ptsTo_append (addr := p) (dq := .full) (bs1 := [b]) (bs2 := tail39) (by simp [hl39])
  rw [List.singleton_append, show BitVec.ofNat 64 ([b] : List (BitVec 8)).length = 1#64 from rfl] at h
  exact h.symm

theorem tail40_words {vecBs24 tail16 : List (BitVec 8)}
    (hv : vecBs24.length = 24) (ht : tail16.length = 16) :
    word32OfBytesLE vecBs24 0 = word32OfBytesLE (vecBs24 ++ tail16) 0 ∧
    word128OfBytesLE (vecBs24.drop 4) 0 = word128OfBytesLE ((vecBs24 ++ tail16).drop 4) 0 ∧
    word32OfBytesLE (vecBs24.drop 20) 0 = word32OfBytesLE ((vecBs24 ++ tail16).drop 20) 0 := by
  have ht40 : (vecBs24 ++ tail16).length = 40 := by simp [hv, ht]
  refine ⟨?_, ?_, ?_⟩
  · have e1 : leBytes32 (word32OfBytesLE vecBs24 0) = vecBs24.take 4 := by
      rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by omega), List.drop_zero]
    have e2 : leBytes32 (word32OfBytesLE (vecBs24 ++ tail16) 0) = (vecBs24 ++ tail16).take 4 := by
      rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by omega), List.drop_zero]
    simpa [AtomSep.Pure.word32OfBytesLE_leBytes32] using
      congrArg (fun l => word32OfBytesLE l 0)
        (e1.trans ((List.take_append_of_le_length (by omega)).symm.trans e2.symm))
  · have e1 : leBytes128 (word128OfBytesLE (vecBs24.drop 4) 0) = (vecBs24.drop 4).take 16 := by
      rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [hv]), List.drop_zero]
    have e2 : leBytes128 (word128OfBytesLE ((vecBs24 ++ tail16).drop 4) 0) =
        ((vecBs24 ++ tail16).drop 4).take 16 := by
      rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [ht40]), List.drop_zero]
    have et : (vecBs24.drop 4).take 16 = ((vecBs24 ++ tail16).drop 4).take 16 := by
      rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp [hv])]
    simpa [AtomSep.Pure.word128OfBytesLE_leBytes128] using
      congrArg (fun l => word128OfBytesLE l 0) (e1.trans (et.trans e2.symm))
  · have e1 : leBytes32 (word32OfBytesLE (vecBs24.drop 20) 0) = (vecBs24.drop 20).take 4 := by
      rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by simp [hv]), List.drop_zero]
    have e2 : leBytes32 (word32OfBytesLE ((vecBs24 ++ tail16).drop 20) 0) =
        ((vecBs24 ++ tail16).drop 20).take 4 := by
      rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by simp [ht40]), List.drop_zero]
    have et : (vecBs24.drop 20).take 4 = ((vecBs24 ++ tail16).drop 20).take 4 := by
      rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp [hv])]
    simpa [AtomSep.Pure.word32OfBytesLE_leBytes32] using
      congrArg (fun l => word32OfBytesLE l 0) (e1.trans (et.trans e2.symm))

theorem unpack_rustVecU8_cap_nonempty (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (bs : List (BitVec 8)) (hne0 : bs.length ≠ 0) :
    RustVecU8Own block p .full bs ⊢
      ∃ₛ (cap : Nat) (buf : BitVec 64),
        ⌜cap < 2 ^ 63 ∧ buf.toNat + bs.length ≤ 2 ^ 64⌝ ∗
        ptsToU64 p .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (p + 8#64) .full buf ∗
        ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        ptsTo buf .full bs ∗
        ((ptsToU64 p .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (p + 8#64) .full buf ∗
          ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
          ptsTo buf .full bs) -∗
          RustVecU8Own block p .full bs) := by
  conv_lhs => unfold RustVecU8Own
  refine sepExists_elim fun cap => sepExists_elim fun buf =>
    pure_sepConj_elim_left fun ⟨hp24, hle, hc63, hne, hbnd⟩ => ?_
  have hcap_ne : cap ≠ 0 := by omega
  simp only [hcap_ne, ↓reduceIte]
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ buf)
  rw [pure_eq_emp ⟨hc63, show buf.toNat + bs.length ≤ 2 ^ 64 by omega⟩, emp_sepConj]
  refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
    ptsToU64 p .full (BitVec.ofNat 64 cap) ∗
    ptsToU64 (p + 8#64) .full buf ∗
    ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
    ptsTo buf .full bs ∗ _) ?_
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepImp_intro (by
      unfold RustVecU8Own
      refine Entails.trans ?_ (sepExists_intro _ cap)
      refine Entails.trans ?_ (sepExists_intro _ buf)
      rw [pure_eq_emp ⟨hp24, hle, hc63, hne, hbnd⟩, emp_sepConj]
      simp only [hcap_ne, ↓reduceIte]; sep_perm)))))

theorem repack_vec_cap_nonempty (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (cap : Nat) (buf outBuf : BitVec 64) {bs : List (BitVec 8)}
    (hne0 : bs.length ≠ 0) (h63 : bs.length < 2 ^ 63)
    (ho_ne : outBuf ≠ 0#64) (ho_bnd : outBuf.toNat + bs.length ≤ 2 ^ 64) :
    ((ptsToU64 p .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (p + 8#64) .full buf ∗
      ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      ptsTo buf .full bs) ∗
      ((ptsToU64 p .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (p + 8#64) .full buf ∗
        ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        ptsTo buf .full bs) -∗
        RustVecU8Own block p .full bs) ∗
      ptsTo outBuf .full bs ∗ block outBuf bs.length) ⊢
    RustVecU8Own block p .full bs ∗ ClonedVecParts block outBuf bs :=
  Entails.trans (by sep_perm)
    (sepConj_mono
      (sepImp_mp_swap (ptsToU64 p .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (p + 8#64) .full buf ∗
        ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        ptsTo buf .full bs) _)
      (clonedVecParts_nonempty hne0 h63 ho_ne ho_bnd))

theorem reloc_sc_split_104 (p : BitVec 64) {scBs : List (BitVec 8)} (h : scBs.length = 104) :
    ptsTo p .full scBs =
      (ptsToU64 p .full (word64OfBytesLE scBs 0) ∗ Words96At (p + 8#64) (scBs.drop 8)) := by
  rw [split_ptsTo_word64 p (n := 96) h, ptsTo_eq_words96 (p + 8#64) (by simp [h])]

theorem repack_empty_rc_vec (block : BitVec 64 → Nat → SepProp) (p rcBuf : BitVec 64)
    (rcCap : Nat) (hp24 : p.toNat + 24 ≤ 2 ^ 64) (hcap63 : rcCap < 2 ^ 63)
    (hmul : 104 * rcCap < 2 ^ 63) (hne : rcBuf ≠ 0#64) (hal : rcBuf.toNat % 8 = 0)
    (hbnd : rcBuf.toNat + 104 * rcCap ≤ 2 ^ 64) :
    (ptsToU64 p .full (BitVec.ofNat 64 rcCap) ∗
      ptsToU64 (p + 8#64) .full rcBuf ∗
      ptsToU64 (p + 16#64) .full 0#64 ∗
      if rcCap = 0 then emp else
        LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoChainSliceOwn block rcBuf .full [] ∗
        if True then ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * 0)) (104 * (rcCap - 0)) ∗
          block rcBuf (104 * rcCap) else emp) ⊢
    VecProtoChainOwn block p .full [] := by
  dsimp only [VecProtoChainOwn, List.length_nil]
  refine Entails.trans ?_ (sepExists_intro _ rcCap)
  refine Entails.trans ?_ (sepExists_intro _ rcBuf)
  rw [pure_eq_emp ⟨hp24, Nat.zero_le _, hcap63, hmul, hne, hal, hbnd⟩, emp_sepConj]
  simp only [↓reduceIte]; sep_perm

theorem mul24_shift_eq {cap : Nat} (hcap : 24 * cap < 2 ^ 64) :
    ((BitVec.ofNat 64 cap + (BitVec.ofNat 64 cap <<< 1)) <<< 3) = BitVec.ofNat 64 (24 * cap) := by
  have hc1 : (BitVec.ofNat 64 cap).toNat = cap := ofNat64_toNat (by omega)
  have hc24 : (BitVec.ofNat 64 (24 * cap)).toNat = 24 * cap := ofNat64_toNat hcap
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, hc1, hc24, Nat.shiftLeft_eq, Nat.reducePow]
  omega

theorem restore_ss_cap_wand (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (cap0 : Nat) (sd : ProtoSessionData) (Rest : SepProp) :
    (ptsToU64 p .full (BitVec.ofNat 64 cap0) ∗ Rest ∗
      ((ptsToU64 p .full (BitVec.ofNat 64 cap0) ∗ Rest) -∗
        SessionStructureOwn block p .full sd)) ⊢
    SessionStructureOwn block p .full sd := by
  rw [← sepConj_assoc]; exact sepImp_mp_swap _ _

theorem split_ptsTo32_u64s (p : BitVec 64) {bs : List (BitVec 8)} (hlen : bs.length = 32) :
    ptsTo p .full bs =
      (ptsToU64 p .full (word64OfBytesLE bs 0) ∗
        ptsToU64 (p + 8#64) .full (word64OfBytesLE (bs.drop 8) 0) ∗
        ptsToU64 (p + 16#64) .full (word64OfBytesLE (bs.drop 16) 0) ∗
        ptsToU64 (p + 24#64) .full (word64OfBytesLE (bs.drop 24) 0)) := by
  rw [split_ptsTo_word64 p (n := 24) hlen,
      split_ptsTo_word64 (p + 8#64) (n := 16) (by simp [hlen]),
      split_ptsTo_word64 ((p + 8#64) + 8#64) (n := 8) (by simp [hlen]),
      split_ptsTo_word64 (((p + 8#64) + 8#64) + 8#64) (n := 0) (by simp [hlen]),
      show List.drop 8 (List.drop 8 (List.drop 8 (List.drop 8 bs))) = [] by simp [hlen],
      AtomSep.ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]

theorem split_ptsTo336_head48 (p : BitVec 64) {bs : List (BitVec 8)} (hlen : bs.length = 336) :
    ptsTo p .full bs =
      (ptsToU64 p .full (word64OfBytesLE bs 0) ∗
        ptsToU64 (p + 8#64) .full (word64OfBytesLE (bs.drop 8) 0) ∗
        ptsToU64 (p + 16#64) .full (word64OfBytesLE (bs.drop 16) 0) ∗
        ptsToU64 (p + 24#64) .full (word64OfBytesLE (bs.drop 24) 0) ∗
        ptsToU64 (p + 32#64) .full (word64OfBytesLE (bs.drop 32) 0) ∗
        ptsToU64 (p + 40#64) .full (word64OfBytesLE (bs.drop 40) 0) ∗
        ptsTo (p + 48#64) .full (bs.drop 48)) := by
  rw [split_ptsTo_word64 p (n := 328) hlen,
      split_ptsTo_word64 (p + 8#64) (n := 320) (by simp [hlen]),
      split_ptsTo_word64 ((p + 8#64) + 8#64) (n := 312) (by simp [hlen]),
      split_ptsTo_word64 (((p + 8#64) + 8#64) + 8#64) (n := 304) (by simp [hlen]),
      split_ptsTo_word64 ((((p + 8#64) + 8#64) + 8#64) + 8#64) (n := 296) (by simp [hlen]),
      split_ptsTo_word64 (((((p + 8#64) + 8#64) + 8#64) + 8#64) + 8#64) (n := 288) (by simp [hlen])]
  simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]

theorem pack_curveKeyPairSerde_ok (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (kp : KeyPair) {pad7 : List (BitVec 8)} (hbnd : p.toNat + 72 ≤ 2 ^ 64) (h7 : pad7.length = 7) :
    (ptsToU8 p .full 0#8 ∗ KeyPairAt (p + 1#64) .full kp ∗ ptsTo (p + 65#64) .full pad7) ⊢
      CurveKeyPairSerdeResultOwn block p .full (.ok kp) := by
  unfold CurveKeyPairSerdeResultOwn; refine Entails.trans ?_ (sepExists_intro _ pad7)
  rw [pure_eq_emp ⟨hbnd, h7⟩, emp_sepConj]; exact Entails.rfl

theorem pack_optKyberPayload_some (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (dq : Dfrac) (kp : KyberPayload) {pad4 : List (BitVec 8)}
    (hbnd : p.toNat + 24 ≤ 2 ^ 64) (h4 : pad4.length = 4) :
    (RustBoxSliceOwn block p dq kp.ciphertext ∗ ptsToU32 (p + 16#64) dq kp.preKeyId ∗
      ptsTo (p + 20#64) dq pad4) ⊢ OptKyberPayloadOwn block p dq (some kp) := by
  unfold OptKyberPayloadOwn; refine Entails.trans ?_ (sepExists_intro _ pad4)
  rw [pure_eq_emp ⟨hbnd, h4⟩, emp_sepConj]; exact Entails.rfl

theorem pack_optKeyPair_none (p : BitVec 64) {tail64 : List (BitVec 8)}
    (hbnd : p.toNat + 65 ≤ 2 ^ 64) (h64 : tail64.length = 64) :
    (ptsTo p .full [0#8] ∗ ptsTo (p + 1#64) .full tail64) ⊢ OptKeyPairAt p .full none := by
  unfold OptKeyPairAt; refine Entails.trans ?_ (sepExists_intro _ tail64)
  rw [pure_eq_emp ⟨hbnd, h64⟩, emp_sepConj]; dsimp only [ptsToU8]; exact Entails.rfl

theorem pack_optPreKeyId_none (p : BitVec 64) (dq : Dfrac) {tail4 : List (BitVec 8)}
    (hbnd : p.toNat + 8 ≤ 2 ^ 64) (h4 : tail4.length = 4) :
    (ptsToU32 p dq 0#32 ∗ ptsTo (p + 4#64) dq tail4) ⊢ OptPreKeyIdAt p dq none := by
  unfold OptPreKeyIdAt; refine Entails.trans ?_ (sepExists_intro _ tail4)
  rw [pure_eq_emp ⟨hbnd, h4⟩, emp_sepConj]; exact Entails.rfl

theorem pack_optPendingPreKey_none (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    {t40 : List (BitVec 8)} (hbnd : p.toNat + 48 ≤ 2 ^ 64) (h40 : t40.length = 40) :
    (ptsToU64 p .full vecNoneNicheWord ∗ ptsTo (p + 8#64) .full t40) ⊢
      OptPendingPreKeyOwn block p .full none := by
  unfold OptPendingPreKeyOwn; refine Entails.trans ?_ (sepExists_intro _ t40)
  rw [pure_eq_emp ⟨hbnd, h40⟩, emp_sepConj]; exact Entails.rfl

theorem pack_optPendingKyber_none (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    {t24 : List (BitVec 8)} (hbnd : p.toNat + 32 ≤ 2 ^ 64) (h24 : t24.length = 24) :
    (ptsToU64 p .full vecNoneNicheWord ∗ ptsTo (p + 8#64) .full t24) ⊢
      OptPendingKyberOwn block p .full none := by
  unfold OptPendingKyberOwn; refine Entails.trans ?_ (sepExists_intro _ t24)
  rw [pure_eq_emp ⟨hbnd, h24⟩, emp_sepConj]; exact Entails.rfl

theorem empty_rc_vec_wand (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (hp24 : p.toNat + 24 ≤ 2 ^ 64) :
    emp ⊢ ((ptsToU64 p .full 0#64 ∗ ptsToU64 (p + 8#64) .full 8#64 ∗
      ptsToU64 (p + 16#64) .full 0#64) -∗ VecProtoChainOwn block p .full []) := by
  refine sepImp_intro ?_; rw [emp_sepConj]; dsimp only [VecProtoChainOwn, List.length_nil]
  refine Entails.trans ?_ (sepExists_intro _ 0); refine Entails.trans ?_ (sepExists_intro _ 8#64)
  rw [pure_eq_emp ⟨hp24, Nat.le_refl _, by decide, by decide, by decide, by decide, by decide⟩,
    emp_sepConj]
  simp only [↓reduceIte, sepConj_emp]; sep_perm

theorem repack_freshBob_sessionRecordRaw (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (sd : ProtoSessionData) (sc : ProtoChainData)
    (hp368 : p.toNat + 368 ≤ 2 ^ 64) (hp344 : (p + 0x18#64).toNat + 344 ≤ 2 ^ 64)
    (hsc : sd.senderChain = some sc) (hrc : sd.receiverChains = [])
    (hppk : sd.pendingPreKey = none) (hpkp : sd.pendingKyberPreKey = none) :
    (RustVecVecU8Own block p .full [] ∗
      RustVecU8Own block (p + 0x18#64) .full sd.localIdentityPublic ∗
      RustVecU8Own block (p + 0x30#64) .full sd.remoteIdentityPublic ∗
      RustVecU8Own block (p + 0x48#64) .full sd.rootKey ∗
      VecProtoChainOwn block (p + 0x60#64) .full [] ∗
      RustVecU8Own block (p + 0x78#64) .full sd.aliceBaseKey ∗
      RustVecU8Own block (p + 0x90#64) .full sd.pqRatchetState ∗
      ProtoChainOwn block (p + 0xa8#64) .full sc ∗
      OptPendingPreKeyOwn block (p + 0x110#64) .full none ∗
      OptPendingKyberOwn block (p + 0x140#64) .full none ∗
      ptsToU32 (p + 0x160#64) .full sd.sessionVersion ∗
      ptsToU32 (p + 0x164#64) .full sd.previousCounter ∗
      ptsToU32 (p + 0x168#64) .full sd.remoteRegistrationId ∗
      ptsToU32 (p + 0x16c#64) .full sd.localRegistrationId) ⊢
    SessionRecordRawOwn block p .full [] (some sd) := by
  dsimp only [SessionRecordRawOwn, OptSessionStructureOwn, SessionStructureOwn]
  rw [hsc, hrc, hppk, hpkp, pure_eq_emp hp368, pure_eq_emp hp344, emp_sepConj, emp_sepConj]
  dsimp only [OptProtoChainOwn]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

theorem freshBob_clone_costs {sd : ProtoSessionData} {sc : ProtoChainData}
    (h10 : sd.localIdentityPublic.length ≠ 0) (h20 : sd.remoteIdentityPublic.length ≠ 0)
    (h30 : sd.rootKey.length ≠ 0) (h50 : sd.aliceBaseKey.length ≠ 0)
    (h60 : sd.pqRatchetState.length ≠ 0) (hsc : sd.senderChain = some sc)
    (hrc : sd.receiverChains = []) (hppk : sd.pendingPreKey = none)
    (hpkp : sd.pendingKyberPreKey = none) :
    (mallocPhysCost sd.localIdentityPublic.length + mallocPhysCost sd.remoteIdentityPublic.length +
      mallocPhysCost sd.rootKey.length + amortizedProtoChainClonePhys sc +
      mallocPhysCost sd.aliceBaseKey.length + mallocPhysCost sd.pqRatchetState.length =
      amortizedSessionClonePhysCost sd) ∧
    (mallocSlotsCost sd.localIdentityPublic.length + mallocSlotsCost sd.remoteIdentityPublic.length +
      mallocSlotsCost sd.rootKey.length + amortizedProtoChainCloneSlots sc +
      mallocSlotsCost sd.aliceBaseKey.length + mallocSlotsCost sd.pqRatchetState.length =
      amortizedSessionCloneSlotsCost sd) := by
  constructor
  · unfold amortizedSessionClonePhysCost amortizedOptChainClonePhys amortizedVecChainClonePhys
      amortizedChainSliceClonePhys optPendingPreKeyClonePhysCost optPendingKyberClonePhysCost
      vecU8ClonePhysCost
    rw [hsc, hrc, hppk, hpkp]; simp only [h10, h20, h30, h50, h60, ↓reduceIte, List.length_nil]; omega
  · unfold amortizedSessionCloneSlotsCost amortizedOptChainCloneSlots amortizedVecChainCloneSlots
      amortizedChainSliceCloneSlots optPendingPreKeyCloneSlotsCost optPendingKyberCloneSlotsCost
      vecU8CloneSlotsCost
    rw [hsc, hrc, hppk, hpkp]; simp only [h10, h20, h30, h50, h60, ↓reduceIte, List.length_nil]; omega

theorem mat_u64_eq (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 8) :
    ptsTo p .full bs = ptsToU64 p .full (word64OfBytesLE bs 0) := by
  dsimp only [ptsToU64]; rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega),
    List.drop_zero, List.take_of_length_le (by omega)]

theorem mat_u32_eq (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 4) :
    ptsTo p .full bs = ptsToU32 p .full (word32OfBytesLE bs 0) := by
  dsimp only [ptsToU32]; rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by omega),
    List.drop_zero, List.take_of_length_le (by omega)]

theorem mat_u32_pair_eq (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 8) :
    ptsTo p .full bs =
      ptsTo p .full (leBytes32 (word32OfBytesLE bs 0) ++ leBytes32 (word32OfBytesLE (bs.drop 4) 0)) := by
  rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by omega),
      AtomSep.Pure.leBytes32_word32OfBytesLE (by simp [h]),
      List.drop_zero, List.drop_zero, List.take_of_length_le (l := bs.drop 4) (by simp [h]),
      List.take_append_drop]

theorem pack_pko20_join (p : BitVec 64) (d1 kpPreKeyId spkId : BitVec 32)
    (w23 : BitVec 64) (hw23 : w23 = (0#32).zeroExtend 64 ||| (d1.zeroExtend 64 <<< 32)) :
    let pko20 : List (BitVec 8) :=
      leBytes32 0#32 ++ (leBytes32 d1 ++ (leBytes32 1#32 ++
        (leBytes32 kpPreKeyId ++ leBytes32 spkId)))
    MdpPko20Match (some (kpPreKeyId, spkId)) none pko20 ∧
    (ptsTo p .full (leBytes64 w23) ∗
      ptsTo (p + 8#64) .full (leBytes64 ((1#32).zeroExtend 64 ||| (kpPreKeyId.zeroExtend 64 <<< 32))) ∗
      ptsTo (p + 16#64) .full (leBytes32 spkId)) = ptsTo p .full pko20 := by
  intro pko20
  have ⟨hl, hw0, _, hw2, hw3, hw4⟩ := pko20_words 0#32 d1 1#32 kpPreKeyId spkId
  have hp0 := pair32_word64_bytes 0#32 d1
  have hp1 := pair32_word64_bytes 1#32 kpPreKeyId
  refine ⟨⟨hl, hw0, hw2, hw3, hw4⟩, ?_⟩
  rw [hw23, hp0.2.2, hp1.2.2]
  have h12 := ptsTo_append (addr := p + 8#64) (dq := .full)
    (bs1 := leBytes32 1#32 ++ leBytes32 kpPreKeyId) (bs2 := leBytes32 spkId) (by simp)
  rw [show (leBytes32 1#32 ++ leBytes32 kpPreKeyId).length = 8 by simp,
      show (p + 8#64) + BitVec.ofNat 64 8 = p + 16#64 by bv_omega] at h12
  have h01 := ptsTo_append (addr := p) (dq := .full)
    (bs1 := leBytes32 0#32 ++ leBytes32 d1)
    (bs2 := (leBytes32 1#32 ++ leBytes32 kpPreKeyId) ++ leBytes32 spkId) (by simp)
  rw [show (leBytes32 0#32 ++ leBytes32 d1).length = 8 by simp,
      show p + BitVec.ofNat 64 8 = p + 8#64 by bv_omega] at h01
  rw [← h12, ← h01]; simp only [pko20, List.append_assoc]

theorem bfi_pko20_lo8 {x23 src : BitVec 64} {d1 : BitVec 32} (hr23 : x23.truncate 32 = 0#32)
    (hsrc : src.truncate 56 = ((d1.zeroExtend 64 <<< 32) >>> 8).truncate 56 := by rfl) :
    (x23 &&& 0x00000000000000ff#64) ||| ((src &&& 0x00ffffffffffffff#64) <<< 8) =
      (0#32).zeroExtend 64 ||| (d1.zeroExtend 64 <<< 32) := by
  have hp0 := pair32_word64_bytes 0#32 d1
  have hlo8 : x23.truncate 8 =
      ((0#32).zeroExtend 64 ||| (d1.zeroExtend 64 <<< 32)).truncate 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi8
    have h1 := congrArg (fun v : BitVec 32 => v.getLsbD i) (hr23.trans hp0.1.symm)
    simpa only [BitVec.getLsbD_setWidth, hi8, show i < 32 by omega, decide_true, Bool.true_and] using h1
  have h0or : (0#32 : BitVec 32).zeroExtend 64 ||| (d1.zeroExtend 64 <<< 32) =
      d1.zeroExtend 64 <<< 32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  exact evalBitfield_bfi_8_56 hlo8 (by rw [h0or]; exact hsrc)

theorem mdp_dup_sub (c : SepProp) [SepPersistent c] : c ⊢ c ∗ c := Entails.of_eq (pers_dup c)

@[expose] def UninitSegments (base : BitVec 64) : List Nat → SepProp
  | [] => emp
  | n :: rest => ptsToUninit base n ∗ UninitSegments (base + BitVec.ofNat 64 n) rest

@[expose] def listNatSum : List Nat → Nat
  | [] => 0
  | n :: rest => n + listNatSum rest

theorem ptsToUninit_eq_segments (base : BitVec 64) (ns : List Nat)
    (hbnd : listNatSum ns ≤ 2 ^ 64 := by decide) :
    ptsToUninit base (listNatSum ns) = UninitSegments base ns := by
  induction ns generalizing base with
  | nil => simp [UninitSegments, listNatSum]
  | cons a rest ih =>
    simp only [UninitSegments, listNatSum] at hbnd ⊢
    rw [AtomSep.ptsToUninit_add (addr := base) (m := a) (n := listNatSum rest) hbnd,
        ih (base + BitVec.ofNat 64 a) (by omega)]

/-- Splits a single `ptsToUninit base (sum ns)` into contiguous `ptsToUninit` segments. -/
macro "mdp_split_uninit " base:term:arg ns:term:arg : tactic =>
  `(tactic| (
    have h_su := ptsToUninit_eq_segments $base $ns
    dsimp only [UninitSegments, listNatSum] at h_su
    simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd, sepConj_emp] at h_su
    sep_rw [Entails.of_eq h_su]
    clear h_su))

/-- Merges contiguous `ptsToUninit` segments back into a single `ptsToUninit base (sum ns)`. -/
macro "mdp_merge_uninit " base:term:arg ns:term:arg : tactic =>
  `(tactic| (
    have h_mu := (ptsToUninit_eq_segments $base $ns).symm
    dsimp only [UninitSegments, listNatSum] at h_mu
    simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd, sepConj_emp] at h_mu
    sep_rw [Entails.of_eq h_mu]
    clear h_mu))

theorem forget_u8_ent (p : BitVec 64) (v : BitVec 8) :
    ptsToU8 p .full v ⊢ |==> ptsToUninit p 1 := forget_ptsTo_len p [v] 1 rfl

theorem forget_u32_ent (p : BitVec 64) (v : BitVec 32) :
    ptsToU32 p .full v ⊢ |==> ptsToUninit p 4 := forget_ptsTo_len p (leBytes32 v) 4 rfl

theorem forget_u64_ent (p : BitVec 64) (v : BitVec 64) :
    ptsToU64 p .full v ⊢ |==> ptsToUninit p 8 := forget_ptsTo_len p (leBytes64 v) 8 rfl

theorem forget_u128_ent (p : BitVec 64) (v : BitVec 128) :
    ptsToU128 p .full v ⊢ |==> ptsToUninit p 16 := forget_ptsTo_len p (leBytes128 v) 16 rfl

theorem forget_pair64_ent (p a b : BitVec 64) :
    ptsTo p .full (leBytes64 a ++ leBytes64 b) ⊢ |==> ptsToUninit p 16 :=
  forget_ptsTo_len p (leBytes64 a ++ leBytes64 b) 16 rfl

theorem forget_pair128_ent (p : BitVec 64) (a b : BitVec 128) :
    ptsTo p .full (leBytes128 a ++ leBytes128 b) ⊢ |==> ptsToUninit p 32 :=
  forget_ptsTo_len p (leBytes128 a ++ leBytes128 b) 32 rfl

theorem forget_poll48_split (p : BitVec 64) (w0 : BitVec 64) (w1 w4 : BitVec 32)
    (w2 w3 : BitVec 128) :
    (ptsToU64 p .full w0 ∗ ptsToU32 (p + 8#64) .full w1 ∗
      ptsToU128 (p + 12#64) .full w2 ∗ ptsToU128 (p + 28#64) .full w3 ∗
      ptsToU32 (p + 44#64) .full w4) ⊢ |==> ptsToUninit p 48 := by
  have hm := (ptsToUninit_eq_segments p [8, 4, 16, 16, 4]).symm
  dsimp only [UninitSegments, listNatSum] at hm
  simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd, sepConj_emp] at hm
  have h1 := sepConj_mono (forget_u128_ent (p + 28#64) w3) (forget_u32_ent (p + 44#64) w4)
  have h2 := Entails.trans (sepConj_mono (forget_u128_ent (p + 12#64) w2)
    (Entails.trans h1 (bupd_sepConj _ _))) (bupd_sepConj _ _)
  have h3 := Entails.trans (sepConj_mono (forget_u32_ent (p + 8#64) w1) h2) (bupd_sepConj _ _)
  have h4 := Entails.trans (sepConj_mono (forget_u64_ent p w0) h3) (bupd_sepConj _ _)
  exact Entails.trans h4 (bupd_mono (Entails.of_eq hm))

theorem forget_vec24_split (p : BitVec 64) (w0 w2 : BitVec 32) (w1 : BitVec 128) :
    (ptsToU32 p .full w0 ∗ ptsToU128 (p + 4#64) .full w1 ∗
      ptsToU32 (p + 20#64) .full w2) ⊢ |==> ptsToUninit p 24 := by
  have hm := (ptsToUninit_eq_segments p [4, 16, 4]).symm
  dsimp only [UninitSegments, listNatSum] at hm
  simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd, sepConj_emp] at hm
  have h1 := Entails.trans (sepConj_mono (forget_u128_ent (p + 4#64) w1)
    (forget_u32_ent (p + 20#64) w2)) (bupd_sepConj _ _)
  have h2 := Entails.trans (sepConj_mono (forget_u32_ent p w0) h1) (bupd_sepConj _ _)
  exact Entails.trans h2 (bupd_mono (Entails.of_eq hm))

theorem forget_pair128_u32 (p : BitVec 64) (w0 w1 : BitVec 128) (w2 : BitVec 32) :
    (ptsTo p .full (leBytes128 w0 ++ leBytes128 w1) ∗ ptsToU32 (p + 32#64) .full w2) ⊢
      |==> ptsToUninit p 36 := by
  have hm := (ptsToUninit_eq_segments p [32, 4]).symm
  dsimp only [UninitSegments, listNatSum] at hm
  simp only [Nat.reduceAdd, sepConj_emp] at hm
  have h1 := Entails.trans (sepConj_mono
    (forget_ptsTo_len p (leBytes128 w0 ++ leBytes128 w1) 32 (by simp))
    (forget_u32_ent (p + 32#64) w2)) (bupd_sepConj _ _)
  exact Entails.trans h1 (bupd_mono (Entails.of_eq hm))

theorem forget_u16_ent (p : BitVec 64) (v : BitVec 16) :
    ptsToU16 p .full v ⊢ |==> ptsToUninit p 2 := forget_ptsTo_len p (leBytes16 v) 2 rfl

@[expose] def U64Run (p : BitVec 64) : List (BitVec 64) → SepProp
  | [] => emp
  | w :: rest => ptsToU64 p .full w ∗ U64Run (p + 8#64) rest

theorem forget_u64Run (p : BitVec 64) (ws : List (BitVec 64))
    (hbnd : 8 * ws.length ≤ 2 ^ 64 := by simp) :
    U64Run p ws ⊢ |==> ptsToUninit p (8 * ws.length) := by
  induction ws generalizing p with
  | nil => simp [U64Run]; exact AtomSep.bupd_intro _
  | cons w rest ih =>
    simp only [U64Run, List.length_cons, Nat.mul_succ, Nat.add_comm _ 8] at hbnd ⊢
    have h1 := Entails.trans (sepConj_mono (forget_u64_ent p w) (ih (p + 8#64) (by omega)))
      (bupd_sepConj _ _)
    exact Entails.trans h1 (bupd_mono (Entails.of_eq
      (AtomSep.ptsToUninit_add (addr := p) (m := 8) (n := 8 * rest.length) hbnd).symm))

/-- Forgets a contiguous run of `ptsToU64` slots (`ws` can be `_` placeholders) into `ptsToUninit`. -/
theorem reaches_forget_u64Run {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (p : BitVec 64) (ws : List (BitVec 64))
    (hbnd : 8 * ws.length ≤ 2 ^ 64 := by simp)
    (hperm : P ⊢ U64Run p ws ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p (8 * ws.length) ∗ R) post) :
    Reaches onExit pc P post :=
  reaches_bupd_sub (forget_u64Run p ws hbnd) hperm hk

macro "mdp_forget_u64s " base:term:arg ws:term:arg : tactic =>
  `(tactic| (
    refine reaches_forget_u64Run $base $ws (by simp)
      (by dsimp only [U64Run, ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_emp]
          sep_frame; exact Entails.rfl) ?_
    dsimp only [List.length]; simp only [Nat.reduceAdd, Nat.reduceMul]))

syntax "mdp_forget " "[" term,* "]" : tactic
macro_rules
  | `(tactic| mdp_forget []) => `(tactic| skip)
  | `(tactic| mdp_forget [ ($p, $n) ]) =>
    `(tactic| refine reaches_forget_at $p $n ?_ (hlen := by simp))
  | `(tactic| mdp_forget [ ($p, $n), $rest,* ]) =>
    `(tactic| (refine reaches_forget_at $p $n ?_ (hlen := by simp); mdp_forget [ $rest,* ]))

theorem reaches_forget_poll48_split {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (p : BitVec 64)
    {w0 : BitVec 64} {w1 w4 : BitVec 32} {w2 w3 : BitVec 128}
    (hperm : P ⊢ (ptsToU64 p .full w0 ∗ ptsToU32 (p + 8#64) .full w1 ∗
      ptsToU128 (p + 12#64) .full w2 ∗ ptsToU128 (p + 28#64) .full w3 ∗
      ptsToU32 (p + 44#64) .full w4) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 48 ∗ R) post) : Reaches onExit pc P post :=
  reaches_bupd_sub (forget_poll48_split p w0 w1 w4 w2 w3) hperm hk

theorem reaches_forget_vec24_split {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (p : BitVec 64)
    {w0 w2 : BitVec 32} {w1 : BitVec 128}
    (hperm : P ⊢ (ptsToU32 p .full w0 ∗ ptsToU128 (p + 4#64) .full w1 ∗
      ptsToU32 (p + 20#64) .full w2) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 24 ∗ R) post) : Reaches onExit pc P post :=
  reaches_bupd_sub (forget_vec24_split p w0 w2 w1) hperm hk

theorem reaches_forget_pair128_u32 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (p : BitVec 64)
    {w0 w1 : BitVec 128} {w2 : BitVec 32}
    (hperm : P ⊢ (ptsTo p .full (leBytes128 w0 ++ leBytes128 w1) ∗
      ptsToU32 (p + 32#64) .full w2) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 36 ∗ R) post) : Reaches onExit pc P post :=
  reaches_bupd_sub (forget_pair128_u32 p w0 w1 w2) hperm hk

theorem forget_poll48_words5 (p : BitVec 64) (w0 w5 w8 w9 : BitVec 64)
    (w1 w4 : BitVec 8) (w2 w6 w7 : BitVec 32) (w3 : BitVec 16) :
    (ptsToU64 p .full w0 ∗ ptsToU8 (p + 8#64) .full w1 ∗ ptsToU32 (p + 9#64) .full w2 ∗
      ptsToU16 (p + 13#64) .full w3 ∗ ptsToU8 (p + 15#64) .full w4 ∗
      ptsToU64 (p + 16#64) .full w5 ∗ ptsToU32 (p + 24#64) .full w6 ∗
      ptsToU32 (p + 28#64) .full w7 ∗ ptsToU64 (p + 32#64) .full w8 ∗
      ptsToU64 (p + 40#64) .full w9) ⊢ |==> ptsToUninit p 48 := by
  have hm := (ptsToUninit_eq_segments p [8, 1, 4, 2, 1, 8, 4, 4, 8, 8]).symm
  dsimp only [UninitSegments, listNatSum] at hm
  simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd, sepConj_emp] at hm
  have f9 := forget_u64_ent (p + 40#64) w9
  have f8 := Entails.trans (sepConj_mono (forget_u64_ent (p + 32#64) w8) f9) (bupd_sepConj _ _)
  have f7 := Entails.trans (sepConj_mono (forget_u32_ent (p + 28#64) w7) f8) (bupd_sepConj _ _)
  have f6 := Entails.trans (sepConj_mono (forget_u32_ent (p + 24#64) w6) f7) (bupd_sepConj _ _)
  have f5 := Entails.trans (sepConj_mono (forget_u64_ent (p + 16#64) w5) f6) (bupd_sepConj _ _)
  have f4 := Entails.trans (sepConj_mono (forget_u8_ent (p + 15#64) w4) f5) (bupd_sepConj _ _)
  have f3 := Entails.trans (sepConj_mono (forget_u16_ent (p + 13#64) w3) f4) (bupd_sepConj _ _)
  have f2 := Entails.trans (sepConj_mono (forget_u32_ent (p + 9#64) w2) f3) (bupd_sepConj _ _)
  have f1 := Entails.trans (sepConj_mono (forget_u8_ent (p + 8#64) w1) f2) (bupd_sepConj _ _)
  have f0 := Entails.trans (sepConj_mono (forget_u64_ent p w0) f1) (bupd_sepConj _ _)
  exact Entails.trans f0 (bupd_mono (Entails.of_eq hm))

theorem reaches_forget_poll48_words5 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (p : BitVec 64)
    {w0 w5 w8 w9 : BitVec 64} {w1 w4 : BitVec 8} {w2 w6 w7 : BitVec 32} {w3 : BitVec 16}
    (hperm : P ⊢ (ptsToU64 p .full w0 ∗ ptsToU8 (p + 8#64) .full w1 ∗ ptsToU32 (p + 9#64) .full w2 ∗
      ptsToU16 (p + 13#64) .full w3 ∗ ptsToU8 (p + 15#64) .full w4 ∗
      ptsToU64 (p + 16#64) .full w5 ∗ ptsToU32 (p + 24#64) .full w6 ∗
      ptsToU32 (p + 28#64) .full w7 ∗ ptsToU64 (p + 32#64) .full w8 ∗
      ptsToU64 (p + 40#64) .full w9) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 48 ∗ R) post) : Reaches onExit pc P post :=
  reaches_bupd_sub (forget_poll48_words5 p w0 w5 w8 w9 w1 w4 w2 w6 w7 w3) hperm hk

theorem mdp_args70_pairs (pl : LinkPlacement) (p : BitVec 64) (a : MdpArgs) :
    MdpArgsBlock pl p a =
      (ptsTo p .full (leBytes64 a.ctPtr ++ leBytes64 a.remoteAddrPtr) ∗
        ptsToU64 (p + 0x10#64) .full a.localAddrPtr ∗
        ptsToU64 (p + 0x18#64) .full a.sessionStorePtr ∗
        ptsToU64 (p + 0x20#64) .full (pl.atomAddr sessionStoreVtAtom.id) ∗
        ptsTo (p + 0x28#64) .full
          (leBytes64 a.identityStorePtr ++ leBytes64 (pl.atomAddr identityStoreVtAtom.id)) ∗
        ptsTo (p + 0x38#64) .full
          (leBytes64 a.preKeyStorePtr ++ leBytes64 (pl.atomAddr preKeyStoreVtAtom.id)) ∗
        ptsTo (p + 0x48#64) .full
          (leBytes64 a.signedPreKeyStorePtr ++ leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id)) ∗
        ptsTo (p + 0x58#64) .full
          (leBytes64 a.kyberPreKeyStorePtr ++ leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id)) ∗
        ptsToU64 (p + 0x68#64) .full a.csprngPtr) := by
  symm; dsimp only [MdpArgsBlock]
  rw [← ptsToU64_pair_eq p, ← ptsToU64_pair_eq (p + 0x28#64), ← ptsToU64_pair_eq (p + 0x38#64),
    ← ptsToU64_pair_eq (p + 0x48#64), ← ptsToU64_pair_eq (p + 0x58#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

theorem pack_empty_sessionRecordRaw (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    {tail336 : List (BitVec 8)} (hp368 : p.toNat + 368 ≤ 2 ^ 64) (htl : tail336.length = 336) :
    (ptsTo p .full (leBytes64 0#64 ++ leBytes64 8#64) ∗
      ptsTo (p + 0x10#64) .full (leBytes64 0#64 ++ leBytes64 vecNoneNicheWord) ∗
      ptsTo (p + 0x20#64) .full tail336) ⊢
    SessionRecordRawOwn block p .full [] none := by
  have hp1 := (ptsToU64_pair_eq p 0#64 8#64).symm
  have hp2 := (ptsToU64_pair_eq (p + 0x10#64) 0#64 vecNoneNicheWord).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp1 hp2
  rw [hp1, hp2]
  have hvv : (ptsToU64 p .full 0#64 ∗ ptsToU64 (p + 8#64) .full 8#64 ∗
      ptsToU64 (p + 16#64) .full 0#64) ⊢ RustVecVecU8Own block p .full [] := by
    unfold RustVecVecU8Own
    refine Entails.trans ?_ (sepExists_intro _ 0); refine Entails.trans ?_ (sepExists_intro _ 8#64)
    rw [pure_eq_emp ⟨by bv_omega, by decide, by decide, by decide, by decide, by decide, by decide⟩,
      emp_sepConj]
    simp only [↓reduceIte, sepConj_emp, List.length_nil]; sep_perm
  have hopt : (ptsToU64 (p + 0x18#64) .full vecNoneNicheWord ∗
      ptsTo (p + 0x20#64) .full tail336) ⊢ OptSessionStructureOwn block (p + 0x18#64) .full none := by
    dsimp only [OptSessionStructureOwn]
    refine Entails.trans ?_ (sepExists_intro _ tail336)
    rw [pure_eq_emp ⟨by bv_omega, htl⟩, emp_sepConj,
      show (p + 0x18#64) + 8#64 = p + 0x20#64 by bv_omega]; exact Entails.rfl
  dsimp only [SessionRecordRawOwn]; rw [pure_eq_emp hp368, emp_sepConj]
  exact Entails.trans (by sep_perm) (sepConj_mono hvv hopt)

theorem mdp_rodata_sub_ent {pl : LinkPlacement} {ctx : SepProp}
    (parentId : AtomId) (subAtom : CodeAtom) (startOff : Nat) (d : ObjDataAtom)
    (hro : ctx ⊢ RODataAtomLoaded d pl)
    (hne : (d.id == subAtom.id) = false := by decide)
    (hnorel : d.relocs = [] := by decide) (hlen : d.bytes.length = d.size := by decide) :
    CodeAtomLoaded subAtom (shiftAtomPl pl parentId subAtom.id startOff) ∗ ctx ⊢
      ptsTo ((shiftAtomPl pl parentId subAtom.id startOff).atomAddr d.id) .discarded d.bytes := by
  have hpts : RODataAtomLoaded d pl ⊢ ptsTo (pl.atomAddr d.id) .discarded d.bytes :=
    roDataAtomLoaded_noRelocs (hnorel := hnorel) (hlen := hlen)
  rw [show (shiftAtomPl pl parentId subAtom.id startOff).atomAddr d.id = pl.atomAddr d.id by
    simp only [shiftAtomPl, shiftAtomAddr, hne, Bool.false_eq_true, ↓reduceIte]]
  exact Entails.trans (sepConj_elim_right _ _) (Entails.trans hro hpts)

theorem pack_dummy_spe_21 (block : BitVec 64 → Nat → SepProp)
    (p buf : BitVec 64) {str21 pad15 : List (BitVec 8)}
    (hp48 : p.toNat + 48 ≤ 2 ^ 64) (hstr21 : str21.length = 21) (hl15 : pad15.length = 15)
    (hbuf_nz : buf ≠ 0#64) (hbuf_bnd : buf.toNat + 21 ≤ 2 ^ 64) :
    (ptsTo p .full (leBytes64 (speTagBaseWord + 24#64) ++ leBytes64 21#64) ∗
      ptsTo (p + 0x10#64) .full (leBytes64 buf) ∗
      ptsTo (p + 0x18#64) .full (leBytes64 (BitVec.zeroExtend 64 21#32)) ∗
      ptsTo (p + 0x20#64) .full [BitVec.truncate 8 3#64] ∗
      ptsTo (p + 0x21#64) .full pad15 ∗
      ptsTo buf .full str21 ∗ block buf 21) ⊢
    SignalProtocolErrorValOwn block p .full (.withString 24 str21 (3#8 :: pad15)) := by
  rw [← ptsToU64_pair_eq p (speTagBaseWord + 24#64) 21#64]
  have ht16 : (ptsTo (p + 0x20#64) .full [3#8] ∗ ptsTo (p + 0x21#64) .full pad15) =
      ptsTo (p + 32#64) .full (3#8 :: pad15) := by
    have hp := (ptsTo_append (addr := p + 0x20#64) (dq := .full)
      (bs1 := [3#8]) (bs2 := pad15) (by simp [hl15])).symm
    simpa only [List.singleton_append, List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd] using hp
  have hvec := pack_rustVecU8Own_full_exact (block := block) (hdrPtr := p + 8#64)
    (bufPtr := buf) (bs := str21)
    ⟨by bv_omega, Nat.le_refl _, by rw [hstr21]; decide, hbuf_nz, by rw [hstr21]; exact hbuf_bnd⟩
    (by rw [hstr21]; decide)
  rw [hstr21] at hvec; dsimp only [SignalProtocolErrorValOwn]
  rw [pure_eq_emp ⟨hp48, by decide, by simp [hl15]⟩, emp_sepConj]
  dsimp only [ptsToU64] at hvec ⊢
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at ht16 hvec ⊢
  exact Entails.trans (by sep_rw [Entails.of_eq ht16]; sep_perm)
    (sepConj_mono_right _ (sepConj_mono_left _ hvec))

/-! ## 4. Generic Sub-Atom Stepping, Conditional Drop/Dealloc, & Clone Combinators -/

theorem reaches_framed_sub {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (parentId : AtomId) (ctx : SepProp) [SepPersistent ctx] (subAtom : CodeAtom) (startOff : Nat)
    (r : MachineRegs) (spF : BitVec 64) (rem : Nat)
    {pcStart pcEnd : BitVec 64} {ExtraIn ExtraOut Pre Frame : SepProp}
    {post : BitVec 64 → SepProp}
    (hframe : Pre ⊢ ((CodeAtomLoaded subAtom
        (shiftAtomPl pl parentId subAtom.id startOff) ∗ ctx) ∗
      regsOwn r ∗ StackBelow spF rem ∗ ExtraIn) ∗ Frame)
    (hstep : ∀ [SepPersistent (CodeAtomLoaded subAtom
        (shiftAtomPl pl parentId subAtom.id startOff) ∗ ctx)],
      Reaches onExit pcStart
        ((CodeAtomLoaded subAtom (shiftAtomPl pl parentId subAtom.id startOff) ∗ ctx) ∗
          regsOwn r ∗ StackBelow spF rem ∗ ExtraIn)
        (fun pc' => ⌜pc' = pcEnd⌝ ∗ ∃ₛ r', ⌜CalleeSavedPreserved r r'⌝ ∗
          regsOwn r' ∗ StackBelow spF rem ∗ ExtraOut))
    (hcont : ∀ r', CalleeSavedPreserved r r' →
      Reaches onExit pcEnd ((CodeAtomLoaded subAtom
          (shiftAtomPl pl parentId subAtom.id startOff) ∗ ctx) ∗
        regsOwn r' ∗ StackBelow spF rem ∗ ExtraOut ∗ Frame) post) :
    Reaches onExit pcStart Pre post := by
  let c := CodeAtomLoaded subAtom (shiftAtomPl pl parentId subAtom.id startOff) ∗ ctx
  have hframe' : Pre ⊢ (c ∗ regsOwn r ∗ StackBelow spF rem ∗ ExtraIn) ∗ (c ∗ Frame) :=
    Entails.trans hframe (by
      dsimp only [c]; (conv_lhs => rw [pers_dup (CodeAtomLoaded _ _ ∗ ctx)]); sep_perm)
  refine reaches_bind_framed hframe' (@hstep inferInstance) fun pc' => ?_
  sym_open_inv as ⟨r', hpc', hcs'⟩; rw [hpc']
  exact Reaches.mono_pre (by dsimp only [c]; sep_perm) (hcont r' hcs')

theorem reaches_step_sub {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (parentId : AtomId) (ctx : SepProp) [SepPersistent ctx] (subAtom : CodeAtom) (startOff : Nat)
    (r : MachineRegs) (spF : BitVec 64) (rem : Nat)
    {pcStart pcEnd : BitVec 64} {Pre Frame : SepProp} {post : BitVec 64 → SepProp}
    (hframe : Pre ⊢ ((CodeAtomLoaded subAtom
        (shiftAtomPl pl parentId subAtom.id startOff) ∗ ctx) ∗
      regsOwn r ∗ StackBelow spF rem) ∗ Frame)
    (hstep : ∀ [SepPersistent (CodeAtomLoaded subAtom
        (shiftAtomPl pl parentId subAtom.id startOff) ∗ ctx)],
      Reaches onExit pcStart
        ((CodeAtomLoaded subAtom (shiftAtomPl pl parentId subAtom.id startOff) ∗ ctx) ∗
          regsOwn r ∗ StackBelow spF rem)
        (fun pc' => ⌜pc' = pcEnd⌝ ∗ ∃ₛ r', ⌜CalleeSavedPreserved r r'⌝ ∗
          regsOwn r' ∗ StackBelow spF rem))
    (hcont : ∀ r', CalleeSavedPreserved r r' →
      Reaches onExit pcEnd ((CodeAtomLoaded subAtom
          (shiftAtomPl pl parentId subAtom.id startOff) ∗ ctx) ∗
        regsOwn r' ∗ StackBelow spF rem ∗ Frame) post) :
    Reaches onExit pcStart Pre post :=
  reaches_framed_sub parentId ctx subAtom startOff r spF rem (ExtraIn := emp) (ExtraOut := emp)
    (by simpa only [sepConj_emp] using hframe)
    (fun [_] => by simpa only [sepConj_emp] using @hstep inferInstance)
    (fun r' hcs => by simpa only [emp_sepConj] using hcont r' hcs)

theorem reaches_cond_dealloc_sub {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (parentId : AtomId) (ctx : SepProp) [SepPersistent ctx] (subAtom : CodeAtom) (startOff : Nat)
    (m : MallocngIface onExit pl) (r : MachineRegs) (spF bufPtr : BitVec 64)
    (cap pa sa rem : Nat) {pcStart pcEnd : BitVec 64} {Pre Frame : SepProp}
    {post : BitVec 64 → SepProp}
    (hframe : Pre ⊢ ((CodeAtomLoaded subAtom
        (shiftAtomPl pl parentId subAtom.id startOff) ∗ ctx) ∗
      regsOwn r ∗ StackBelow spF rem ∗ OptBlockOwn m.Block bufPtr cap ∗ m.Heap pa sa) ∗ Frame)
    (hstep : ∀ [SepPersistent (CodeAtomLoaded subAtom
        (shiftAtomPl pl parentId subAtom.id startOff) ∗ ctx)],
      Reaches onExit pcStart
        ((CodeAtomLoaded subAtom (shiftAtomPl pl parentId subAtom.id startOff) ∗ ctx) ∗
          regsOwn r ∗ StackBelow spF rem ∗ OptBlockOwn m.Block bufPtr cap ∗ m.Heap pa sa)
        (fun pc' => ⌜pc' = pcEnd⌝ ∗ ∃ₛ r', ⌜CalleeSavedPreserved r r'⌝ ∗
          regsOwn r' ∗ StackBelow spF rem ∗ m.Heap pa sa))
    (hcont : ∀ r', CalleeSavedPreserved r r' →
      Reaches onExit pcEnd ((CodeAtomLoaded subAtom
          (shiftAtomPl pl parentId subAtom.id startOff) ∗ ctx) ∗
        regsOwn r' ∗ StackBelow spF rem ∗ m.Heap pa sa ∗ Frame) post) :
    Reaches onExit pcStart Pre post :=
  reaches_framed_sub parentId ctx subAtom startOff r spF rem
    (ExtraIn := OptBlockOwn m.Block bufPtr cap ∗ m.Heap pa sa) (ExtraOut := m.Heap pa sa)
    hframe hstep hcont

theorem reaches_cond_dealloc_slot {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (parentId : AtomId) (ctx : SepProp) [SepPersistent ctx] (subAtom : CodeAtom) (startOff : Nat)
    (m : MallocngIface onExit pl) (r : MachineRegs) (spF slotPtr bufPtr : BitVec 64)
    (cap pa sa rem : Nat) {pcStart pcEnd : BitVec 64} {Pre Frame : SepProp}
    {post : BitVec 64 → SepProp}
    (hframe : Pre ⊢ ((CodeAtomLoaded subAtom
        (shiftAtomPl pl parentId subAtom.id startOff) ∗ ctx) ∗
      regsOwn r ∗ StackBelow spF rem ∗ ptsToU64 slotPtr .full bufPtr ∗
      OptBlockOwn m.Block bufPtr cap ∗ m.Heap pa sa) ∗ Frame)
    (hstep : ∀ [SepPersistent (CodeAtomLoaded subAtom
        (shiftAtomPl pl parentId subAtom.id startOff) ∗ ctx)],
      Reaches onExit pcStart
        ((CodeAtomLoaded subAtom (shiftAtomPl pl parentId subAtom.id startOff) ∗ ctx) ∗
          regsOwn r ∗ StackBelow spF rem ∗ ptsToU64 slotPtr .full bufPtr ∗
          OptBlockOwn m.Block bufPtr cap ∗ m.Heap pa sa)
        (fun pc' => ⌜pc' = pcEnd⌝ ∗ ∃ₛ r', ⌜CalleeSavedPreserved r r'⌝ ∗
          regsOwn r' ∗ StackBelow spF rem ∗ ptsToU64 slotPtr .full bufPtr ∗ m.Heap pa sa))
    (hcont : ∀ r', CalleeSavedPreserved r r' →
      Reaches onExit pcEnd ((CodeAtomLoaded subAtom
          (shiftAtomPl pl parentId subAtom.id startOff) ∗ ctx) ∗
        regsOwn r' ∗ StackBelow spF rem ∗ ptsToU64 slotPtr .full bufPtr ∗
        m.Heap pa sa ∗ Frame) post) :
    Reaches onExit pcStart Pre post :=
  reaches_framed_sub parentId ctx subAtom startOff r spF rem
    (ExtraIn := ptsToU64 slotPtr .full bufPtr ∗ OptBlockOwn m.Block bufPtr cap ∗ m.Heap pa sa)
    (ExtraOut := ptsToU64 slotPtr .full bufPtr ∗ m.Heap pa sa)
    hframe hstep (fun r' hcs => by simpa only [sepConj_assoc] using hcont r' hcs)

/-- Exits a sub-atom window back to `parentId + targetOff`. -/
macro "mdp_exit_to " parentId:term:arg c:term:arg targetOff:term : tactic =>
  `(tactic| (
    apply exit_sub $parentId $c $targetOff
    on_goal 1 => (
      dsimp only [shiftAtomPl, shiftAtomAddr]
      simp only [BEq.rfl, ↓reduceIte, BitVec.sub_eq_add_neg,
        BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
      first | rfl | bv_omega)))

/-- Discharges a conditional `cbz x8, +nextOff; ...; blr x8` no-op future drop without
restating the surrounding separation-logic frame. -/
macro "mdp_drop_noop " pl:term:arg parentId:term:arg ctx:term:arg subAtom:term:arg startOff:term:arg
    rPre:term:arg spF:term:arg rem:term:arg nextOff:term:arg hspF_al:term:arg
    hnoop:term:arg rOut:ident hcsOut:ident : tactic =>
  `(tactic| (
    refine reaches_step_sub (pl := $pl) $parentId $ctx $subAtom $startOff $rPre $spF $rem
      (pcEnd := (shiftAtomPl $pl $parentId ($subAtom).id $startOff).atomAddr
        ($subAtom).id + $nextOff)
      (by sep_frame; exact Entails.rfl)
      (fun [_] => by
        sym_branch hdz
        · sym_pack_post
        · sym_steps 1; sym_step; sym_bind_regs rCD
          refine reaches_blr_call (rb := rCD) (cap := $rem)
            (nextPc := (shiftAtomPl $pl $parentId ($subAtom).id $startOff).atomAddr
              ($subAtom).id + $nextOff)
            (liftSubAtomOk $parentId $subAtom $startOff $hnoop)
            $hspF_al rfl (by dsimp [noopRetSpec]; omega)
            (by dsimp only [noopRetSpec]; sep_frame; exact Entails.rfl) fun _ _ => ?_
          dsimp only [noopRetSpec]; sym_pack_post)
      fun $rOut:ident $hcsOut:ident => ?_))

/-- Discharges a `cbz` conditional `dealloc` inside `reaches_cond_dealloc_{sub,slot}`. -/
macro "mdp_cond_dealloc " parentId:term:arg m:term:arg hplR:term:arg hrt:term:arg hm:term:arg
    subAtom:term:arg off:term:arg cap:ident hcap63:term:arg bufPtr:term:arg
    pa:term:arg sa:term:arg : tactic => `(tactic|
  ((try dsimp only [OptBlockOwn, ptsToU64]); cases $cap:ident with
   | zero => simp only [↓reduceIte, emp_sepConj]; sym_steps; sym_pack_post
   | succ c =>
     have hnz : BitVec.ofNat 64 (c + 1) ≠ 0#64 :=
       (cap64_zero_iff $hcap63).not.mpr (Nat.succ_ne_zero c)
     simp only [Nat.succ_ne_zero, ↓reduceIte]; (try sym_steps); sym_branch hz
     · exact False.elim (hnz (by simpa using hz))
     · sym_steps
       sym_call (liftSubSymOk $parentId $subAtom $off
         (dealloc_no_refund_in_rt_ctx $m $bufPtr (c + 1) $pa $sa $hplR $hrt $hm))
       (try dsimp only [ptsToU64]); sym_pack_post))

/-- Steps a non-empty `Vec<u8>::clone` (`cbz -> rust_no_alloc_shim -> alloc -> cbz -> memcpy`)
inside a `SynOpkPool` sub-atom window, binding output pointer `outPtr` and preserved proofs. -/
macro "mdp_clone_nonempty_vec " parentId:term:arg subAtom:term:arg startOff:term:arg
    preSteps:num copySteps:num
    hplR:term:arg hrt:term:arg hpool:term:arg hmem_ok:term:arg
    bs:term:arg srcBuf:term:arg hne0:term:arg hmax:term:arg hbndSrc:term:arg
    paCur:term:arg saCur:term:arg
    outPtr:ident houtNe:ident houtBnd:ident hcsS:ident hcsA:ident hcsM:ident : tactic =>
  `(tactic| (
    sym_steps $preSteps; sym_branch hcbz_v
    · exact False.elim ($hne0 ((ofNat64_eq_zero_iff (by omega)).mp hcbz_v))
    sym_steps 1
    sym_call (liftSubSymOk $parentId $subAtom $startOff (rust_no_alloc_shim_in_runtime_ctx $hplR $hrt))
    have $hcsS:ident := ‹CalleeSavedPreserved _ _›
    sym_steps 2
    obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (n := ($bs).length) (pa := $paCur) (sa := $saCur)
      (by omega) $hmax (by omega) (by omega)
    sym_call (liftSubSymOk $parentId $subAtom $startOff (($hpool).alloc_std_ok $paCur $saCur))
    have $hcsA:ident := ‹CalleeSavedPreserved _ _›
    sym_bind_regs rA_v; let $outPtr:ident := rA_v.x0
    rw [ofNat64_toNat (by omega)]
    refine reaches_strip_alloc_pure (o := $outPtr) (n := ($bs).length)
      (by sep_frame; exact Entails.rfl) fun $houtNe:ident _ $houtBnd:ident => ?_
    sym_branch hcbz_o
    · exact False.elim ($houtNe (by simpa using hcbz_o))
    sym_steps $copySteps
    obtain ⟨_, _, _⟩ := memcpy_u8_pure (n := ($bs).length) (dst := $outPtr) (src := $srcBuf)
      $hmax $houtBnd $hbndSrc
    sym_call (liftSubSymOk $parentId $subAtom $startOff ($hmem_ok .full $bs))
    have $hcsM:ident := ‹CalleeSavedPreserved _ _›))

/-! ## 5. Epilogue Packing & Closure-to-Outer Composition Helpers -/

/-- Packs `PollReadyVecResultOwn (some pt)` and `MdpFutDone` at the end of `ret_XXXX`. -/
theorem mdp_ret_finish_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {a : MdpArgs} {rb0 rb rbFin : MachineRegs}
    {rem frameSize : Nat} {pt vecBs24 tail16 : List (BitVec 8)}
    {C Frame Out : SepProp}
    (hsret_48 : a.pollSretPtr.toNat + 48 ≤ 2 ^ 64)
    (hvec24 : vecBs24.length = 24) (ht16 : tail16.length = 16)
    (hw22 : rb.x22.truncate 32 = word32OfBytesLE vecBs24 0)
    (hcs : CalleeSavedPreserved rb0 rbFin)
    (hwand : (PollReadyVecResultOwn m.Block a.pollSretPtr (some pt) ∗
      MdpFutDone a) ∗ Frame ⊢ Out) :
    let tail40 := vecBs24 ++ tail16
    Reaches onExit rb0.x30
      (C ∗ regsOwn rbFin ∗ StackBelow rb0.sp (rem + frameSize) ∗
        ptsToU64 a.pollSretPtr .full resultOkNeg2Word ∗
        ptsToU32 (a.pollSretPtr + 8#64) .full (rb.x22.truncate 32) ∗
        ptsToU128 (a.pollSretPtr + 0xc#64) .full (word128OfBytesLE (tail40.drop 4) 0) ∗
        ptsToU128 (a.pollSretPtr + 0x1c#64) .full (word128OfBytesLE (tail40.drop 20) 0) ∗
        ptsToU32 (a.pollSretPtr + 0x2c#64) .full (word32OfBytesLE (tail40.drop 36) 0) ∗
        (ptsTo (a.pollSretPtr + 8#64) .full vecBs24 -∗
          RustVecU8Own m.Block (a.pollSretPtr + 8#64) .full pt) ∗
        MdpFutDone a ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb0.sp (rem + frameSize) ∗ Out) := by
  intro tail40
  have ht40 : tail40.length = 40 := by simp [tail40, hvec24, ht16]
  have ⟨hw0_eq, _, _⟩ := tail40_words hvec24 ht16
  have ht40_reasm :
      (ptsToU32 (a.pollSretPtr + 8#64) .full (rb.x22.truncate 32) ∗
        ptsToU128 (a.pollSretPtr + 0xc#64) .full (word128OfBytesLE (tail40.drop 4) 0) ∗
        ptsToU128 (a.pollSretPtr + 0x1c#64) .full (word128OfBytesLE (tail40.drop 20) 0) ∗
        ptsToU32 (a.pollSretPtr + 0x2c#64) .full (word32OfBytesLE (tail40.drop 36) 0)) =
      ptsTo (a.pollSretPtr + 8#64) .full tail40 := by
    rw [hw22, hw0_eq, split_tail40_for_exit (a.pollSretPtr + 8#64) ht40]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; rfl
  have hsp_t40 : ptsTo (a.pollSretPtr + 8#64) .full tail40 =
      (ptsTo (a.pollSretPtr + 8#64) .full vecBs24 ∗ ptsTo (a.pollSretPtr + 32#64) .full tail16) := by
    dsimp only [tail40]
    rw [ptsTo_append (addr := a.pollSretPtr + 8#64) (by simp [hvec24, ht16]), hvec24,
        show (a.pollSretPtr + 8#64) + BitVec.ofNat 64 24 = a.pollSretPtr + 32#64 by bv_omega]
  have hres_ok :
      (ptsToU64 a.pollSretPtr .full resultOkNeg2Word ∗
        ptsTo (a.pollSretPtr + 8#64) .full vecBs24 ∗
        ptsTo (a.pollSretPtr + 32#64) .full tail16 ∗
        (ptsTo (a.pollSretPtr + 8#64) .full vecBs24 -∗
          RustVecU8Own m.Block (a.pollSretPtr + 8#64) .full pt)) ⊢
      PollReadyVecResultOwn m.Block a.pollSretPtr (some pt) := by
    dsimp only [PollReadyVecResultOwn]
    refine Entails.trans ?_ (sepExists_intro _ tail16)
    refine pure_sepConj_intro_left ⟨hsret_48, ht16⟩ ?_
    refine Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono_left _
        (sepImp_mp_swap (ptsTo (a.pollSretPtr + 8#64) .full vecBs24)
          (RustVecU8Own m.Block (a.pollSretPtr + 8#64) .full pt))) (by sep_perm))
  have hpack_out :
      (ptsToU64 a.pollSretPtr .full resultOkNeg2Word ∗
        ptsToU32 (a.pollSretPtr + 8#64) .full (rb.x22.truncate 32) ∗
        ptsToU128 (a.pollSretPtr + 0xc#64) .full (word128OfBytesLE (tail40.drop 4) 0) ∗
        ptsToU128 (a.pollSretPtr + 0x1c#64) .full (word128OfBytesLE (tail40.drop 20) 0) ∗
        ptsToU32 (a.pollSretPtr + 0x2c#64) .full (word32OfBytesLE (tail40.drop 36) 0) ∗
        (ptsTo (a.pollSretPtr + 8#64) .full vecBs24 -∗
          RustVecU8Own m.Block (a.pollSretPtr + 8#64) .full pt) ∗
        MdpFutDone a ∗ Frame) ⊢ Out :=
    Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono_left _ (Entails.of_eq (ht40_reasm.trans hsp_t40)))
        (Entails.trans (by sep_perm)
          (Entails.trans (sepConj_mono_left _ hres_ok) (Entails.trans (by sep_perm) hwand))))
  refine Reaches.mono_post (fun _ => sepConj_mono_right _ ?_) (Reaches.refl onExit rb0.x30 _)
  refine Entails.trans (sepConj_elim_right _ _)
    (Entails.trans ?_ (sepExists_intro
      (fun r => ⌜CalleeSavedPreserved rb0 r⌝ ∗ regsOwn r ∗
        StackBelow rb0.sp (rem + frameSize) ∗ Out) rbFin))
  refine pure_sepConj_intro_left hcs ?_
  exact Entails.trans (by sep_perm) (sepConj_mono_right _ (sepConj_mono_right _ hpack_out))

/-- Physical-memory & slot-cost budget inequalities shared by fresh-Bob `opk = none` MDP proofs. -/
theorem mdp_fresh_bob_v3_budgets {bobSd : ProtoSessionData} {ctLen serLen : Nat}
    (hct_le : ctLen ≤ serLen + 4096)
    (hclone_p : amortizedSessionClonePhysCost bobSd ≤ 33554432)
    (hclone_s : amortizedSessionCloneSlotsCost bobSd ≤ 16384) :
    ((mallocPhysCost 24 + cliStoresSpqrOps.sessPollPhys + mallocPhysCost 32 +
        cliStoresSpqrOps.pollPhys + mallocPhysCost 33 + synOpkProtocolOps.callPhys) +
      (mallocPhysCost 16 + cliStoresSpqrOps.spkPollPhys + mallocPhysCost 16) +
      (cliStoresSpqrOps.kpkPollPhys + mallocPhysCost 1568 + mallocPhysCost 3168 +
        mallocPhysCost 21 + mallocPhysCost 16) +
      (cliStoresSpqrOps.keyPollPhys + synOpkProtocolOps.callPhys + mallocPhysCost 16) +
      (cliStoresSpqrOps.pollPhys + synOpkProtocolOps.callPhys)) +
    ((SMALL_POOL_ENTRY_PHYS + amortizedSessionClonePhysCost bobSd) +
      (tryDecryptPhysCost synOpkProtocolOps ctLen + synOpkProtocolOps.callPhys) +
      (mallocPhysCost 32 + cliStoresSpqrOps.pollPhys +
        mallocPhysCost 32 + cliStoresSpqrOps.keyPollPhys) +
      (mallocPhysCost 32 + cliStoresSpqrOps.sessPollPhys)) ≤
      handshakeDecPrekeyPhys synOpkProtocolOps cliStoresSpqrOps serLen ∧
    ((mallocSlotsCost 24 + cliStoresSpqrOps.sessPollSlots + mallocSlotsCost 32 +
        cliStoresSpqrOps.pollSlots + mallocSlotsCost 33 + synOpkProtocolOps.callSlots) +
      (mallocSlotsCost 16 + cliStoresSpqrOps.spkPollSlots + mallocSlotsCost 16) +
      (cliStoresSpqrOps.kpkPollSlots + mallocSlotsCost 1568 + mallocSlotsCost 3168 +
        mallocSlotsCost 21 + mallocSlotsCost 16) +
      (cliStoresSpqrOps.keyPollSlots + synOpkProtocolOps.callSlots + mallocSlotsCost 16) +
      (cliStoresSpqrOps.pollSlots + synOpkProtocolOps.callSlots)) +
    ((SMALL_POOL_ENTRY_SLOTS + amortizedSessionCloneSlotsCost bobSd) +
      (tryDecryptSlotsCost synOpkProtocolOps ctLen + synOpkProtocolOps.callSlots) +
      (mallocSlotsCost 32 + cliStoresSpqrOps.pollSlots +
        mallocSlotsCost 32 + cliStoresSpqrOps.keyPollSlots) +
      (mallocSlotsCost 32 + cliStoresSpqrOps.sessPollSlots)) ≤
      handshakeDecPrekeySlots synOpkProtocolOps cliStoresSpqrOps serLen := by
  constructor
  · unfold handshakeDecPrekeyPhys
    obtain ⟨hm16, hm21, hm24, hm32, hm33⟩ := mdp_small_malloc_phys
    have hm1568 : mallocPhysCost 1568 ≤ 1085000 :=
      le_trans (mallocPhysCost_le_linear 1568) (by omega)
    have hm3168 : mallocPhysCost 3168 ≤ 1085000 :=
      le_trans (mallocPhysCost_le_linear 3168) (by omega)
    have htry_p := tryDecryptPhysCost_le_linear synOpkProtocolOps ctLen
    have hsmall_p : SMALL_POOL_ENTRY_PHYS = 295168 := rfl
    omega
  · unfold handshakeDecPrekeySlots
    have hm16 := mallocSlotsCost_le_const 16
    have hm21 := mallocSlotsCost_le_const 21
    have hm24 := mallocSlotsCost_le_const 24
    have hm32 := mallocSlotsCost_le_const 32
    have hm33 := mallocSlotsCost_le_const 33
    have hm1568 := mallocSlotsCost_le_const 1568
    have hm3168 := mallocSlotsCost_le_const 3168
    have htry_s := tryDecryptSlotsCost_le_const synOpkProtocolOps ctLen
    have hsmall_s : SMALL_POOL_ENTRY_SLOTS = 112 := rfl
    omega

/-- Generic twin-outer `decrypt_prekey` wrapper (564 B) lifting any `mdpClosureSpecFor` proof
to `handshakeDecryptPrekeySpec` via `outer_decrypt_prekey_564_ok`. -/
theorem mdp_outer_564_of_closure_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (hops : CliHrmModelOps) (abortEnv : SepProp)
    (outerAtom mdpAtom : CodeAtom) (wakerVtId cleanWakerVtId : AtomId) (rm : PlRemap)
    (houter_twin : checkTwinCodeAtom rm outerAtom handshakeDecryptPrekeyAtom = true)
    (hmap_out : rm.idMapsTo handshakeDecryptPrekeyAtom.id outerAtom.id = true := by decide)
    (hmap_mdp : rm.idMapsTo messageDecryptPrekeyClosureAtom.id mdpAtom.id = true := by decide)
    (hmap_wk : rm.idMapsTo cleanWakerVtId wakerVtId = true := by decide)
    (hsym : pl.symAddr handshakeDecryptPrekeySym = pl.atomAddr outerAtom.id)
    (houter : ctx ⊢ CodeAtomLoaded outerAtom pl)
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hclean_wk : cleanWakerVtId =
      LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_1Atom.id := by rfl)
    (sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr : BitVec 64)
    (dqCt dqR dqL dqSpk dqFs dqTape dqSp : Dfrac) (entries : FsPath → Option FsEntry)
    (pm : PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hphys_le : handshakeDecPrekeyPhys synOpkProtocolOps cliStoresSpqrOps pm.serialized.length ≤
      hops.hrmPhys pm.serialized.length)
    (hslots_le : handshakeDecPrekeySlots synOpkProtocolOps cliStoresSpqrOps pm.serialized.length ≤
      hops.hrmSlots pm.serialized.length)
    (hstack : handshakeDecPrekeyStack m synOpkProtocolOps cliStoresSpqrOps ≤ hops.hrmStack)
    (hcl : ∀ (pollSretPtr futPtr cxPtr csprngPtr : BitVec 64),
      AbiCallOk onExit (pl.atomAddr mdpAtom.id) ctx
        (mdpClosureSpecFor m synOpkProtocolOps cliStoresSpqrOps hops abortEnv
          pollSretPtr futPtr cxPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr
          csprngPtr (pl.atomAddr wakerVtId) nextPtr
          dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs rName rDev lName lDev
          chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail)) :
    AbiCallOk onExit (pl.symAddr handshakeDecryptPrekeySym) ctx
      (handshakeDecryptPrekeySpec m hops abortEnv
        sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr
        dqCt dqR dqL dqSpk dqFs dqTape dqSp entries pm innerAddrs rName rDev lName lDev
        chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail) := by
  subst hclean_wk
  have hcode' : ctx ⊢ CodeAtomLoaded handshakeDecryptPrekeyAtom (rm.apply pl) :=
    ctx_codeAtomLoaded_of_checkTwin houter houter_twin
  have hsym' : pl.symAddr handshakeDecryptPrekeySym =
      (rm.apply pl).atomAddr handshakeDecryptPrekeyAtom.id := by
    rw [rm.apply_idMapsTo_addr hmap_out]; exact hsym
  have hv60' : (rm.apply pl).veneerAt handshakeDecryptPrekeyAtom.id 0x60 = none := by
    rw [rm.apply_idMapsTo_veneer hmap_out 0x60]; exact hno_ven _ _
  have hcl' : ∀ (pollSretPtr futPtr cxPtr csprngPtr : BitVec 64),
      AbiCallOk onExit ((rm.apply pl).atomAddr messageDecryptPrekeyClosureAtom.id) ctx
        (mdpClosureSpecFor m synOpkProtocolOps cliStoresSpqrOps hops abortEnv
          pollSretPtr futPtr cxPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr
          csprngPtr ((rm.apply pl).atomAddr
            LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_1Atom.id) nextPtr
          dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs rName rDev lName lDev
          chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail) := by
    intro pollSretPtr futPtr cxPtr csprngPtr
    rw [rm.apply_idMapsTo_addr hmap_mdp, rm.apply_idMapsTo_addr hmap_wk]
    exact hcl pollSretPtr futPtr cxPtr csprngPtr
  exact outer_decrypt_prekey_564_ok (plCode := rm.apply pl)
    m synOpkProtocolOps cliStoresSpqrOps hops abortEnv
    sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr
    dqCt dqR dqL dqSpk dqFs dqTape dqSp entries pm innerAddrs rName rDev lName lDev
    chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail
    hsym' hcode' hv60' hcl' hphys_le hslots_le hstack

/-- Pure helper: when `evalLoadSession = some none`, no non-empty session file exists. -/
theorem mdp_deser_bounded_of_load_none {entries : FsPath → Option FsEntry} {chSess : DirChanges}
    {rName : List (BitVec 8)} {rDev : BitVec 8}
    (hload : evalLoadSession cliStoresSpqrOps.sessDec entries chSess rName rDev = some none) :
    ∀ bs, LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.dirGetOpt entries
      LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.sessionsDirBytes chSess
      (addressTextBytes rName rDev) = some bs →
      bs ≠ [] → cliStoresSpqrOps.sessDeserBounded bs := fun bs hbs _ => by
  exfalso; unfold evalLoadSession at hload; rw [hbs] at hload
  cases hdec : cliStoresSpqrOps.sessDec bs <;> simp [hdec] at hload

/-- Pure `Nat` budget-chaining helpers avoiding `omega` blowup on record projections. -/
theorem mdp_nat_le_of_add {a b c : Nat} (h : a + b ≤ c) : a ≤ c :=
  Nat.le_trans (Nat.le_add_right a b) h

theorem mdp_nat_sub_step {a b p0 p1 : Nat} (h : a + b ≤ p0) (h1 : p0 - a ≤ p1) : b ≤ p1 := by
  omega

theorem mdp_nat_sub_trans {a b p0 p1 p2 : Nat} (h1 : p0 - a ≤ p1) (h2 : p1 - b ≤ p2) :
    p0 - (a + b) ≤ p2 := by omega

theorem mdp_nat_sub_le_of_le {a b p0 p1 : Nat} (hab : a ≤ b) (h : p0 - a ≤ p1) :
    p0 - b ≤ p1 := by omega

theorem mdp_nat_assoc9 {c1 c2 c3 c4 c5 c6 c7 c8 c9 t : Nat}
    (h : ((c1 + c2 + c3 + c4 + c5) + (c6 + c7 + c8 + c9)) ≤ t) :
    c1 + (c2 + (c3 + (c4 + (c5 + (c6 + (c7 + (c8 + c9))))))) ≤ t := by omega

/-- Splits a Stage 3a session-clone budget into head/tail/post inequalities without `omega`. -/
theorem mdp_clone_split_budgets {p s p0 s0 p1 s1 p2 s2 p3 s3 p5 s5 p6 s6 pSc sSc pa sa : Nat}
    (hcp : p0 + p ≤ pa) (hcs : s0 + s ≤ sa)
    (heqp : p1 + p2 + p3 + pSc + p5 + p6 = p)
    (heqs : s1 + s2 + s3 + sSc + s5 + s6 = s) :
    (p0 + p1 + p2 + p3 + pSc ≤ pa) ∧ (s0 + s1 + s2 + s3 + sSc ≤ sa) ∧
    (p5 + p6 ≤ pa - p0 - p1 - p2 - p3 - pSc) ∧
    (s5 + s6 ≤ sa - s0 - s1 - s2 - s3 - sSc) ∧
    (pa - (p0 + p) ≤ pa - p0 - p1 - p2 - p3 - pSc - p5 - p6) ∧
    (sa - (s0 + s) ≤ sa - s0 - s1 - s2 - s3 - sSc - s5 - s6) := by
  omega

/-- Pre-discharges all 9 per-stage stack bounds for `messageDecryptPrekeyClosureStack`. -/
theorem mdp_v3_closure_stacks {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (frameSize : Nat) (hf : frameSize ≤ 3328) :
    let stTot := messageDecryptPrekeyClosureStack m synOpkProtocolOps cliStoresSpqrOps
    (frameSize + 48 + m.mallocStackNeed + m.freeStackNeed +
      cliStoresSpqrOps.pollStack + synOpkProtocolOps.callStack ≤ stTot) ∧
    (304 + m.mallocStackNeed + m.freeStackNeed + cliStoresSpqrOps.pollStack ≤ stTot - frameSize) ∧
    (64 + m.mallocStackNeed + m.freeStackNeed + cliStoresSpqrOps.pollStack ≤ stTot - frameSize) ∧
    (1184 + m.mallocStackNeed + m.freeStackNeed + synOpkProtocolOps.callStack +
      cliStoresSpqrOps.pollStack ≤ stTot - frameSize) ∧
    (48 + m.freeStackNeed + synOpkProtocolOps.callStack +
      cliStoresSpqrOps.pollStack ≤ stTot - frameSize) ∧
    (256 + m.mallocStackNeed ≤ stTot - frameSize) ∧
    (256 + tryDecryptStackNeed m synOpkProtocolOps + synOpkProtocolOps.callStack +
      m.freeStackNeed ≤ stTot - frameSize) ∧
    (128 + m.mallocStackNeed + m.freeStackNeed + cliStoresSpqrOps.pollStack ≤ stTot - frameSize) ∧
    (stTot - frameSize + frameSize = stTot) := by
  dsimp only [messageDecryptPrekeyClosureStack]; omega

/-- Packs the existential `MdpClosureReadyPost` output of `mdpClosureSpecFor`. -/
theorem mdp_pack_closure_ready_post {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (a : MdpArgs) {Extra : SepProp}
    {wakerVt nextPtr : BitVec 64} {dqCt dqR dqL dqSpk dqFs dqTape : Dfrac}
    {entries : FsPath → Option FsEntry} {pm : PreKeySignalMessage}
    {innerAddrs : Option (List (BitVec 8))} {pt : List (BitVec 8)}
    {rName lName : List (BitVec 8)} {rDev lDev : BitVec 8}
    {chIdOwn chIdPeers' chSpk chKpkOt' chKpkLr' chOpk chSess' : DirChanges}
    {tp' : List (BitVec 8)} {physAvail slotsAvail physCost slotsCost paFin saFin : Nat}
    (hpa : physAvail - physCost ≤ paFin) (hsa : slotsAvail - slotsCost ≤ saFin) :
    (Extra ∗
      PollReadyVecResultOwn m.Block a.pollSretPtr (some pt) ∗
      MdpFutDone a ∗
      PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
      CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
      CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
      DirOwn m.Block (a.identityStorePtr + 40#64)
        (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers' ∗
      DirOwn m.Block a.kyberPreKeyStorePtr
        (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full chKpkOt' ∗
      DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64)
        (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full chKpkLr' ∗
      DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full chSess' ∗
      CoinsState pl dqTape nextPtr tp' ∗ CliHwStorageInv pl ∗ openatCap ∗
      fsEntries dqFs entries ∗ m.Heap paFin saFin ∗
      MdpWakerCtxOwn a.cxPtr wakerVt ∗
      DirOwn m.Block a.identityStorePtr 1#64 0 .full chIdOwn ∗
      DirOwn m.Block a.signedPreKeyStorePtr
        (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗
      DirOwn m.Block a.preKeyStorePtr
        (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full chOpk) ⊢
    ∃ₛ (pa sa : Nat) (np : BitVec 64) (tp : List (BitVec 8)),
      ⌜physAvail - physCost ≤ pa ∧ slotsAvail - slotsCost ≤ sa⌝ ∗
      MdpClosureReadyPost m a.pollSretPtr a.futPtr a.cxPtr a.ctPtr a.remoteAddrPtr
        a.localAddrPtr a.sessionStorePtr a.identityStorePtr a.preKeyStorePtr
        a.signedPreKeyStorePtr a.kyberPreKeyStorePtr wakerVt np dqCt dqR dqL dqSpk dqFs dqTape
        entries pm innerAddrs (some pt) rName rDev lName lDev chIdOwn chIdPeers' chSpk
        chKpkOt' chKpkLr' chOpk chSess' tp pa sa := by
  refine Entails.trans (sepConj_elim_right _ _) ?_
  refine Entails.trans ?_ (sepExists_intro _ paFin)
  refine Entails.trans ?_ (sepExists_intro _ saFin)
  refine Entails.trans ?_ (sepExists_intro _ nextPtr)
  refine Entails.trans ?_ (sepExists_intro _ tp')
  rw [pure_eq_emp ⟨hpa, hsa⟩, emp_sepConj]
  dsimp only [MdpClosureReadyPost, MdpEnvOwn, MdpFutDone]
  sep_perm

end BugInjection.Proofs.Computational.PrekeyReject.MdpKit
