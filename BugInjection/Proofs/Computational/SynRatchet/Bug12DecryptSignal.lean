/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.MuslRust -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import VerifiedLibraries.RustStd -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SmallClonePool2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDecrypt1 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.SynRatchet.WhisperRefute -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.SynRatchet.DecryptSignalHappy -- proof-setup: allow-public-import
public import GeneratedLean.BugInjectionMutantAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Common.AtomSepHoareBase
public import LibsignalBinary.Proofs.Runtime.Defs
import LibsignalBinary.Proofs.Common.RflKernel
import LibsignalBinary.Proofs.Runtime.AllocShims
import BugInjection.Proofs.Computational.SynRatchet.SubAtomKit
import LibsignalBinary.Proofs.Protocol.Placement
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
import LibsignalBinary.Proofs.Cli.Coins
import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
import LibsignalBinary.Proofs.Cli.ParseProstVarint1
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
import LibsignalBinary.Proofs.Cli.SmallClonePool1
import LibsignalBinary.Proofs.Cli.SmallClonePool
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetDrop3
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import LibsignalBinary.Proofs.Cli.RatchetEncrypt4
import LibsignalBinary.Proofs.Cli.RatchetDecrypt3a
import LibsignalBinary.Proofs.Cli.RatchetDecrypt3
import LibsignalBinary.Proofs.Cli.RatchetDecrypt4a
import LibsignalBinary.Proofs.Cli.LinkBudgets
import GeneratedLean.CliAtoms

/-!
# Mutated `libsignal_cli_ratchet::decrypt_signal` Contract for `Synthetic/Bug12` (`SynRatchet.Bug12DecryptSignal`)

Proves `bug12_decrypt_signal_happy_ok` establishing `HrmSpecs.ratchetDecryptSignalSpec` on Bug 12's
mutated `decrypt_signal` (`synthetic-decrypt-clone-not-persisted`, which drops the mutated clone
`sdAfter` via `drop_glue<SessionStructure>` instead of calling `record.set_session_state`) over
`mkSynHops evalTry (fun sd _ => sd)` (`persistMut := fun sd _ => sd`).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048

public section

namespace BugInjection.Proofs.Computational.SynRatchet.Bug12DecryptSignal

open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk CalleeSavedPreserved Dfrac Entails GName MachineRegs Reaches
  SepPersistent SepProp StackBelow emp emp_sepConj fdCredit fsEntries pers_dup
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit ptsToUninit_zero ptsTo_append
  pure_sepConj_elim_left pure_sepConj_intro_left regsOwn sepConj_assoc sepConj_comm
  sepConj_elim_left sepConj_elim_right sepConj_mono_left sepConj_mono_right sepExists_elim
  sepExists_intro sepExists_sepConj_left sepImp_intro sepImp_mp stackBelow_free_uninit
)
open AtomSep.ObjLink (AtomId CodeAtom LinkPlacement CodeAtomLoaded)
open CryptoGames.LibsignalSession (IdentityKey ShaCompress SignalMessage)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.LibsignalTripleRatchetRepr (serviceIdParse uuidTryParse)
open VerifiedLibraries.MuslRust (MuslAllocVmaDepsIfaceAt memcpyUninitSpec)
open VerifiedLibraries.Mallocng (MallocngIface MallocngPlacement MallocngBlock mkMallocngIfaceGib2)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open LibsignalBinary.Proofs.Common.AtomSepHoareBase (
  UninitSegments listNatSum ptsToUninit_eq_segments
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.Placement (maxLogLevelFilterSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  IdentityKeyAt OptPendingKyberOwn OptPendingPreKeyOwn OptProtoChainOwn
  OptSessionStructureOwn ProtoChainData ProtoChainOwn ProtoChainSliceOwn
  ProtoPendingKyberData ProtoPendingPreKeyData ProtoSessionData ProtocolAddressOwn
  PublicKeyAt RustBoxSliceOwn RustVecU8Own RustVecU8SliceOwn RustVecVecU8Own
  SessionRecordRawOwn SessionStructureOwn SignalMessageOwn VecProtoChainOwn
  OptBoxSliceOwn messageTypeByte resultOkNeg2Word vecNoneNicheWord
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.HrmSpecs (
  CliHrmModelOps DirChanges HrmEval ratchetDecryptSignalSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (ratchetDecryptSignalSym)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  CliAddressOwn CliAddressRef CliHwStorageInv DirOwn PollReadyVecResultOwn addressTextBytes
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (
  decodeIdentityKey sessionStateRemoteIkSym
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol2 (
  sessionStateRemoteIkSpec sessionStateRemoteIkSpec_frameX16 sessionStateRemoteIkSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  BoxedFuture24AddrOwn BoxedFuture32Ptr3Own BoxedFuture32TrustOwn DirValidRead
  DynFutureVtableLoaded LoadSessionPollResultOwn StoresTraitVtablesLoaded
  dirGetOpt dirUpsert evalLoadSession evalPeerIdentity identitiesDirBytes identityStoreVtAtom
  isTrustedIdentityFutVtAtom isTrustedIdentitySym loadSessionFutVtAtom loadSessionSym
  noopRetSpec noopRetSpec_frameX16 noopRetSpec_frameX30 saveIdentityFutVtAtom
  saveIdentitySym sessionStoreVtAtom sessionsDirBytes storeSessionFutVtAtom
  storeSessionSym
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (
  boxed24AddrTraitSpec boxed24AddrTraitSpec_frameX16 boxed24AddrTraitSpec_frameX30
  boxed32Ptr3TraitSpec isTrustedIdentityPollSpec isTrustedIdentitySpec
  loadSessionPollSpec loadSessionSpec saveIdentityPollSpec saveIdentitySpec
  storeSessionPollSpec storeSessionSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliExtStoresSpqr CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.ParseProstVarint1 (
  codeAtomLoaded_rebindAtoms rebindPlAtoms remapReloc remapTargetInj
)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (
  carveSubAtom checkSubCodeAtom codeAtomLoaded_subAtom shiftAtomPl shiftAtomPl_atomAddr_ne
  shiftAtomPl_atomAddr_self shiftAtomPl_no_veneers shiftAtomPl_symAddr_apply
)
open scoped LibsignalBinary.Proofs.Common.RflKernel
open BugInjection.Proofs.Computational.SynRatchet.SubAtomKit (
  codeAtomLoaded_subAtom_place codeAtomLoaded_subAtom_rebind_place
)
open LibsignalBinary.Proofs.Cli.SmallClonePool1 (
  POOL_PHYS_POT_MAX POOL_PHYS_RESERVE POOL_SLOTS_RESERVE POOL_SLOTS_WARMUP
  SMALL_POOL_ENTRY_PHYS SMALL_POOL_ENTRY_SLOTS
)
open LibsignalBinary.Proofs.Cli.SmallClonePool2 (amortized_chain_clone_raw_ok)
open LibsignalBinary.Proofs.Cli.SmallClonePool (
  SmallClonePoolHeap enter_smallClonePool exit_smallClonePool smallClonePoolHeap_mono
  rust_alloc_amortized_in_runtime_ctx rust_alloc_std_small_pool_in_runtime_ctx
)
open LibsignalBinary.Proofs.Cli.RatchetDefs (
  SessionStructureCloneBounded amortizedOptChainClonePhys amortizedOptChainCloneSlots
  amortizedProtoChainClonePhys amortizedProtoChainCloneSlots amortizedSessionClonePhysCost
  amortizedSessionCloneSlotsCost amortizedVecChainClonePhys amortizedVecChainCloneSlots
  chainCloneAtom dropChainAtom dropSessionStructureAtom
  mallocPhysCost_le_linear mallocSlotsCost_le_const optPendingKyberClonePhysCost
  optPendingKyberCloneSlotsCost optPendingPreKeyClonePhysCost
  optPendingPreKeyCloneSlotsCost ratchetPhys ratchetSlots ratchetStack
  vecU8ClonePhysCost vecU8CloneSlotsCost
)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (
  ClonedVecParts alloc_u8_pure clonedVecParts_nonempty max_malloc_req_lt_pow63
  memcpy_u8_pure ofNat64_eq_zero_iff ofNat64_toNat pack_clonedVecParts ptsToU64_pair_eq
  pure_eq_emp reaches_contradict_false reaches_forget_ptsTo reaches_pure_4th
  reaches_strip_alloc_pure reloc_protoChain reloc_vecU8
)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (
  dealloc_no_refund_in_rt_ctx freeBlockNoRefundSpec_frameX16
  freeBlockNoRefundSpec_frameX30 reaches_forget_vecHdr24
)
open LibsignalBinary.Proofs.Cli.RatchetDrop3 (
  DropDeps dropGlueSessionStructureSpec_frameX16 dropGlueSessionStructureSpec_frameX30
  drop_glue_session_structure_code_ok
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (
  IsVecCapWord reaches_blr_call reaches_materialize_uninit relocHead_sessionStructure
  split_ptsTo_word64
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (
  reaches_forget_boxed24 reaches_forget_boxed32Ptr3 reaches_forget_boxed32Trust
  reaches_forget_ptsTo_len reaches_forget_u64 reaches_forget_u8
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (
  ptsToU128_pair_eq reaches_apply_sub readSlice_zero_leBytes128_pair
  sessionStructure_peek_cap ss_cap_ne_neg1 word128OfBytesLE_leBytes128_pair_0
  word128OfBytesLE_leBytes128_pair_16
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt4 (
  cliAddressOwn_as_ref pollReadyBool_some pollReadyUnit_true reaches_clean_ctx
)
open LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0 (
  cliAddressOwn_as_protocolAddr tryDecryptPhysCost tryDecryptSlotsCost tryDecryptStackNeed
)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt1 (
  DecArgSlots DecClosureEnv DecSavedRegs DecWakerCtx DupCtxFrom
  SimdV10To15Eq StripDecCtx Words96At Words104At
  leBytes32_word32_exact peek_rustVecU8_len
  peek_vecProtoChain_len ppkIdField_pack ppkIdTag ppkIdVal protoChain_peek_cap
  ptsToU32_pair_u64 ptsTo_eq_words96 ptsTo_eq_words104
  reaches_pers_extract readSlice16_leBytes64_pair sepImp_mp_swap simdV10To15Eq_refl
  simdV10To15Eq_step simdV10To15Eq_upd split_ptsTo_word32 stage1aPhys stage1aSlots
  unpack_rustVecU8_full unpack_rustVecU8_nonempty word64_leBytes64_pair_0
  word64_leBytes64_pair_8 zext128_trunc64 zext32_or_shift32_hi zext32_or_shift32_lo
)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt3a (
  DecExitPost DecSpeVecOwn DecSpillSlots Words36At bfi_step_eq
  dec_ubfm_lsr8_word32 evalBfiW32 evalBfiW32_ubfm_lsr8 ptsTo_40_eq_u32_words36
  ptsTo_eq_words36 reaches_forget_decArgWaker reaches_forget_decClosureEnv
  reaches_forget_decSpillSlots reaches_forget_words36 words36_of_16_4_16
)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt3 (decArgSlots_u64 decWin2128Atom)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt4a (DecSignalPost split_u64_zero_u32_pair)
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliStoresSpqrOps)
open LibsignalBinary.Generated.Cli (
  cst8Atom lanon_003f00a79e91920624d59726495b7b90_51Atom
  lanon_0e93aae8a0e82aa84a1b3de7af9ca450_8Atom
)
open CryptoVerification.BugInjection.MutantAtoms (
  lanon_0e93aae8a0e82aa84a1b3de7af9ca450_100AtomId
  lanon_0e93aae8a0e82aa84a1b3de7af9ca450_125AtomId
  lanon_0e93aae8a0e82aa84a1b3de7af9ca450_39AtomId
  lanon_0e93aae8a0e82aa84a1b3de7af9ca450_8AtomId
  libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_rNvCsc0EQJte0mPO_21libsignal_cli_ratchet14decrypt_signalAtomId
  libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom
  libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtomId
  libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_rNvXsq_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtomId
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsc0EQJte0mPO_21libsignal_cli_ratchetAtomId
  rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom
  rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtomId
  rINvNtCsgkHwHkA7nyL_3log13_private_api3loguNtB2_12GlobalLoggerECsc0EQJte0mPO_21libsignal_cli_ratchetAtomId
  rINvXs1_CsdsoXup5iQRd_3hexRShNtB6_5ToHex10encode_hexNtNtCshlmZ2E5RoO1_5alloc6string6StringECsc0EQJte0mPO_21libsignal_cli_ratchetAtomId
  rNvCsc0EQJte0mPO_21libsignal_cli_ratchet14decrypt_signalAtom
  rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtCsam87zzszM7h_14libsignal_core7address15ProtocolAddressNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtomId
  str1_1_off64dAtomId
)
open BugInjection.Proofs.Computational.SynRatchet.WhisperRefute (
  mkSynHops synDecSignalDom synDecSignalEval synHrmStack synProtocolOps synTryHappyDom
)
open BugInjection.Proofs.Computational.SynRatchet.DecryptSignalHappy (
  DecHappyCoreDeps DecHighUninit decBlk0000Atom decBlk00dcAtom decBlk201cAtom
  decBlk236cAtom decBlk2414Atom decBlk24d4Atom dec_forget_stage2_spills
  dec_loaded_pack_154 dec_pack_cloned_ss dec_pt24_pack dec_repack_ss dec_rik_forget_320
  dec_rik_pack_128 dec_rik_split_128 decrypt_signal_happy_driver_ok
  isVecCapWord_ne_neg123 isVecCapWord_of_lt63 optKyber_some_pack optKyber_some_peek
  optKyber_some_unpack optPpk_some_pack optPpk_some_peek optPpk_some_unpack
  pack_empty_vecVec_from_parts peek_pollReadyVec_some ptsToU32_regIds_eq
  ratchet_budget_split ratchet_stack_split regIdsWord signalMessage_peek_ver
  split_ptsTo_24_u32_u128_u32 synTryDecryptHappySpec synTryDecryptHappySpec_frameX16
  synTryDecryptHappySpec_frameX30
)

attribute [local simp]
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0
  word128OfBytesLE_leBytes128_pair_16 readSlice16_leBytes64_pair
  word64_leBytes64_pair_0 word64_leBytes64_pair_8
  boxed24AddrTraitSpec_frameX16 boxed24AddrTraitSpec_frameX30
  sessionStateRemoteIkSpec_frameX16 sessionStateRemoteIkSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dropGlueSessionStructureSpec_frameX16 dropGlueSessionStructureSpec_frameX30
  noopRetSpec_frameX16 noopRetSpec_frameX30
  synTryDecryptHappySpec_frameX16 synTryDecryptHappySpec_frameX30

local macro "split_seg" base:term:max ns:term:max : tactic =>
  `(tactic| (have hseg := ptsToUninit_eq_segments (base := $base) $ns (by decide)
             dsimp only [UninitSegments, listNatSum] at hseg
             simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at hseg
             rw [hseg]))

local macro "merge_seg" base:term:max ns:term:max : tactic =>
  `(tactic| (have hseg := ptsToUninit_eq_segments (base := $base) $ns (by decide)
             dsimp only [UninitSegments, listNatSum] at hseg
             simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at hseg
             refine reaches_apply_sub (Entails.of_eq hseg.symm)
               (by sep_frame; exact Entails.rfl) ?_))

/-! ## 1. Mutated Atom Aliases, Sub-Atom Windows, Narrow Dependencies, & Pool Builder -/

/-- Mutated `libsignal_cli_ratchet::decrypt_signal` code atom for `Synthetic/Bug12`. -/
abbrev bug12DecryptSignalAtom : CodeAtom :=
  rNvCsc0EQJte0mPO_21libsignal_cli_ratchet14decrypt_signalAtom

/-- Byte-identical `Chain::clone` code atom in Bug 12's recompiled ratchet CGU. -/
abbrev bug12ChainCloneAtom : CodeAtom :=
  libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom

/-- Byte-identical `try_decrypt_with_state<Coins>` code atom in Bug 12's recompiled ratchet CGU. -/
abbrev bug12TryDecryptAtom : CodeAtom :=
  rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom

/-- Waker vtable `AtomId` referenced at `0x24..0x28` of `bug12DecryptSignalAtom`. -/
abbrev b12WakerVtAtomId : AtomId :=
  lanon_0e93aae8a0e82aa84a1b3de7af9ca450_8AtomId

/-- `drop_glue<SessionStructure>` `AtomId` referenced at `0x1958` and `0x2474`. -/
abbrev b12DropSsAtomId : AtomId :=
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsc0EQJte0mPO_21libsignal_cli_ratchetAtomId

private def b12Win013cAtom : CodeAtom := carveSubAtom bug12DecryptSignalAtom "__bug12_dec_sub" 0x013c 0x0c8
private def b12Win0200Atom : CodeAtom := carveSubAtom bug12DecryptSignalAtom "__bug12_dec_sub" 0x0200 0x498
private def b12Win0690Atom : CodeAtom := carveSubAtom bug12DecryptSignalAtom "__bug12_dec_sub" 0x0690 0x050
private def b12Win194cAtom : CodeAtom := carveSubAtom bug12DecryptSignalAtom "__bug12_dec_sub" 0x194c 0x014
private def b12Win1e8cAtom : CodeAtom := carveSubAtom bug12DecryptSignalAtom "__bug12_dec_sub" 0x1e8c 0x0e4
private def b12Win1f70Atom : CodeAtom := carveSubAtom bug12DecryptSignalAtom "__bug12_dec_sub" 0x1f70 0x074
private def b12Bne23bcAtom : CodeAtom := carveSubAtom bug12DecryptSignalAtom "__bug12_dec_sub" 0x23bc 0x004
private def b12Blk0000Raw : CodeAtom := carveSubAtom bug12DecryptSignalAtom "__b12_blk" 0x0000 0x0a0
private def b12Blk2414Raw : CodeAtom := carveSubAtom bug12DecryptSignalAtom "__b12_blk" 0x23fc 0x084

private theorem b12Win013cAtom_ok : checkSubCodeAtom bug12DecryptSignalAtom b12Win013cAtom 0x013c = true := by rfl_kernel
private theorem b12Win0200Atom_ok : checkSubCodeAtom bug12DecryptSignalAtom b12Win0200Atom 0x0200 = true := by rfl_kernel
private theorem b12Win0690Atom_ok : checkSubCodeAtom bug12DecryptSignalAtom b12Win0690Atom 0x0690 = true := by rfl_kernel
private theorem b12Win194cAtom_ok : checkSubCodeAtom bug12DecryptSignalAtom b12Win194cAtom 0x194c = true := by rfl_kernel
private theorem b12Win1e8cAtom_ok : checkSubCodeAtom bug12DecryptSignalAtom b12Win1e8cAtom 0x1e8c = true := by rfl_kernel
private theorem b12Win1f70Atom_ok : checkSubCodeAtom bug12DecryptSignalAtom b12Win1f70Atom 0x1f70 = true := by rfl_kernel
private theorem b12Bne23bcAtom_ok : checkSubCodeAtom bug12DecryptSignalAtom b12Bne23bcAtom 0x23bc = true := by rfl_kernel
private theorem b12Blk0000Raw_ok : checkSubCodeAtom bug12DecryptSignalAtom b12Blk0000Raw 0x0000 = true := by rfl_kernel
private theorem b12Blk2414Raw_ok : checkSubCodeAtom bug12DecryptSignalAtom b12Blk2414Raw 0x23fc = true := by rfl_kernel

private def b12Blk0000Map : List (AtomId × AtomId) :=
  [(decBlk0000Atom.id, b12Blk0000Raw.id),
   (lanon_0e93aae8a0e82aa84a1b3de7af9ca450_8Atom.id, b12WakerVtAtomId)]

private def b12Blk2414Map : List (AtomId × AtomId) :=
  [(decBlk2414Atom.id, b12Blk2414Raw.id),
   (dropSessionStructureAtom.id, b12DropSsAtomId)]

private theorem b12Blk00dc_ok : checkSubCodeAtom bug12DecryptSignalAtom decBlk00dcAtom 0x00dc = true := by rfl_kernel
private theorem b12Blk201c_ok : checkSubCodeAtom bug12DecryptSignalAtom decBlk201cAtom 0x1fe4 = true := by rfl_kernel
private theorem b12Blk2128_ok : checkSubCodeAtom bug12DecryptSignalAtom decWin2128Atom 0x20f0 = true := by rfl_kernel
private theorem b12Blk236c_ok : checkSubCodeAtom bug12DecryptSignalAtom decBlk236cAtom 0x2334 = true := by rfl_kernel
private theorem b12Blk24d4_ok : checkSubCodeAtom bug12DecryptSignalAtom decBlk24d4Atom 0x24bc = true := by rfl_kernel

private theorem decBlk0000_reloc_waker :
    ∀ r ∈ decBlk0000Atom.relocs, match r.target with
      | .atom id _ => id = lanon_0e93aae8a0e82aa84a1b3de7af9ca450_8Atom.id
      | .sym _ _ => True := by
  have h : decBlk0000Atom.relocs.all (fun r => match r.target with
      | .atom id _ => id == lanon_0e93aae8a0e82aa84a1b3de7af9ca450_8Atom.id
      | .sym _ _ => true) = true := by rfl_kernel
  intro r hr; have h1 := List.all_eq_true.mp h r hr
  cases ht : r.target with
  | sym _ _ => trivial
  | atom id _ => rw [ht] at h1; exact beq_iff_eq.mp h1

private theorem decBlk2414_reloc_drop_ss :
    ∀ r ∈ decBlk2414Atom.relocs, match r.target with
      | .atom id _ => id = dropSessionStructureAtom.id
      | .sym _ _ => True := by
  have h : decBlk2414Atom.relocs.all (fun r => match r.target with
      | .atom id _ => id == dropSessionStructureAtom.id
      | .sym _ _ => true) = true := by rfl_kernel
  intro r hr; have h1 := List.all_eq_true.mp h r hr
  cases ht : r.target with
  | sym _ _ => trivial
  | atom id _ => rw [ht] at h1; exact beq_iff_eq.mp h1


/-- Minimal narrow dependencies for the single-path happy execution of Bug 12's mutated
`decrypt_signal` (zero `CliHrmPlacement`, `CliHrmLoadedCtx`, or `set_session_state` dependency). -/
structure Bug12DecryptDeps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) (m : MallocngIface onExit pl) : Prop where
  no_veneers : ∀ id off, pl.veneerAt id off = none
  sym_decrypt_signal : pl.symAddr ratchetDecryptSignalSym = pl.atomAddr bug12DecryptSignalAtom.id
  addr_waker_vt : pl.atomAddr b12WakerVtAtomId =
    pl.atomAddr lanon_0e93aae8a0e82aa84a1b3de7af9ca450_8Atom.id
  addr_drop_ss : pl.atomAddr b12DropSsAtomId = pl.atomAddr dropSessionStructureAtom.id
  runtime : RuntimePlacement pl
  code_dec : ctx ⊢ CodeAtomLoaded bug12DecryptSignalAtom pl
  code_drop_ss : ctx ⊢ CodeAtomLoaded dropSessionStructureAtom pl
  code_drop_ch : ctx ⊢ CodeAtomLoaded dropChainAtom pl
  memcpy : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq bs)
  vt_stores : ctx ⊢ StoresTraitVtablesLoaded pl
  rt : ctx ⊢ RuntimeLoadedCtx pl
  m_ctx : ctx ⊢ m.Ctx

/-- Session-wide small-allocation pool interface targeting `bug12ChainCloneAtom.id`. -/
structure Bug12SmallPoolFor (PoolHeap : Nat → Nat → SepProp)
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) (m : MallocngIface onExit pl) : Prop where
  mono : ∀ {pa' pa0 sa' sa0 : Nat}, pa' ≤ pa0 → sa' ≤ sa0 → PoolHeap pa0 sa0 ⊢ PoolHeap pa' sa'
  enter : ∀ pa sa, m.Heap (pa + SMALL_POOL_ENTRY_PHYS) (sa + SMALL_POOL_ENTRY_SLOTS) ⊢ PoolHeap pa sa
  exit : ∀ pa sa, PoolHeap pa sa ⊢ m.Heap pa sa
  alloc_std_ok : ∀ pa sa,
    AbiCallOk onExit (pl.symAddr VerifiedLibraries.RustStd.rustAllocSym) ctx
      (VerifiedLibraries.RustStd.rdlAllocSpec PoolHeap m.Block pa sa m.mallocStackNeed)
  chain_clone_ok : ∀ srcBlock sretPtr srcPtr dq ch pa sa,
    AbiCallOk onExit (pl.atomAddr bug12ChainCloneAtom.id) ctx
      (LibsignalBinary.Proofs.Cli.SmallClonePool2.amortizedChainCloneSpec
        PoolHeap m.Block srcBlock sretPtr srcPtr dq ch pa sa m.mallocStackNeed)

/-- Existential wrapper hiding the concrete `SmallClonePoolHeap` representation for Bug 12. -/
def Bug12SmallPool (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) (m : MallocngIface onExit pl) : Prop :=
  ∃ PoolHeap : Nat → Nat → SepProp, Bug12SmallPoolFor PoolHeap onExit pl ctx m

private def b12ChainCloneMap : List (AtomId × AtomId) :=
  [(chainCloneAtom.id, bug12ChainCloneAtom.id)]

set_option maxRecDepth 50000 in
private theorem b12ChainClone_bytes_eq :
    bug12ChainCloneAtom.bytes == chainCloneAtom.bytes := by
  decide

private theorem b12ChainClone_relocs_eq :
    bug12ChainCloneAtom.relocs == chainCloneAtom.relocs.map (remapReloc b12ChainCloneMap) := by
  decide

/-- Builds `Bug12SmallPool` from `CodeAtomLoaded bug12ChainCloneAtom pl` by rebinding
`amortized_chain_clone_raw_ok` across the 1-entry `b12ChainCloneMap`. -/
theorem bug12SmallPool_of_code {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hplR : RuntimePlacement pl)
    (hcode_cc : ctx ⊢ CodeAtomLoaded bug12ChainCloneAtom pl)
    (hmemcpy : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq bs))
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx) :
    Bug12SmallPool onExit pl ctx
      (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ) := by
  refine ⟨SmallClonePoolHeap γ pl,
   { mono := smallClonePoolHeap_mono
     enter := enter_smallClonePool γ pl
     exit := exit_smallClonePool γ pl
     alloc_std_ok := fun pa sa =>
       rust_alloc_std_small_pool_in_runtime_ctx hplM muslDeps auxvPtr pairs randPtr rand16
         secureByte γ hplR hrt hm pa sa
     chain_clone_ok := fun srcBlock sretPtr srcPtr dq ch pa sa => ?_ }⟩
  let pl' := rebindPlAtoms pl b12ChainCloneMap
  have hcode' : ctx ⊢ CodeAtomLoaded chainCloneAtom pl' :=
    Entails.trans hcode_cc
      (codeAtomLoaded_rebindAtoms bug12ChainCloneAtom chainCloneAtom pl b12ChainCloneMap
        (by decide) (beq_iff_eq.mp b12ChainClone_bytes_eq)
        (beq_iff_eq.mp b12ChainClone_relocs_eq) (by decide) (by decide))
  have hven' : ∀ off, pl'.veneerAt chainCloneAtom.id off = none := fun off => by
    dsimp only [pl', rebindPlAtoms]; exact hno_ven _ off
  have haddr : pl'.atomAddr chainCloneAtom.id = pl.atomAddr bug12ChainCloneAtom.id := by
    dsimp only [pl', rebindPlAtoms, b12ChainCloneMap, LibsignalBinary.Proofs.Cli.ParseProstVarint1.remapAtomId]
    simp
  rw [← haddr]
  exact amortized_chain_clone_raw_ok (pl := pl') (SmallClonePoolHeap γ pl) (MallocngBlock γ) 4880
    srcBlock sretPtr srcPtr dq ch pa sa hcode' hven'
    (rust_no_alloc_shim_in_runtime_ctx (pl := pl) (onExit := onExit) hplR hrt)
    (hmemcpy dq) smallClonePoolHeap_mono
    (fun pa' sa' => rust_alloc_amortized_in_runtime_ctx (pl := pl) hplM muslDeps auxvPtr pairs
      randPtr rand16 secureByte γ hplR hrt hm pa' sa')

/-- Lifts `Bug12SmallPool` across `mallocngWithFrame`. -/
theorem bug12SmallPool_withFrame {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hp : Bug12SmallPool onExit pl ctx m) (R : SepProp) :
    Bug12SmallPool onExit pl ctx
      (LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a.mallocngWithFrame m R) := by
  rcases hp with ⟨PoolHeap, hpFor⟩
  exact ⟨fun pa sa => PoolHeap pa sa ∗ R,
    { mono := fun hp' hs' => sepConj_mono_left R (hpFor.mono hp' hs')
      enter := fun pa sa => sepConj_mono_left R (hpFor.enter pa sa)
      exit := fun pa sa => sepConj_mono_left R (hpFor.exit pa sa)
      alloc_std_ok := fun pa sa =>
        LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a.abiCallOk_frame_conseq R
          (hpFor.alloc_std_ok pa sa) (Nat.le_refl _)
          (fun _ => Entails.of_eq (by
            dsimp only [VerifiedLibraries.RustStd.rdlAllocSpec,
              LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a.mallocngWithFrame]; sep_perm))
          (fun _ _ => Entails.of_eq (by
            dsimp only [VerifiedLibraries.RustStd.rdlAllocSpec,
              LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a.mallocngWithFrame]; sep_perm))
      chain_clone_ok := fun srcBlock sretPtr srcPtr dq ch pa sa =>
        LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a.abiCallOk_frame_conseq R
          (hpFor.chain_clone_ok srcBlock sretPtr srcPtr dq ch pa sa) (Nat.le_refl _)
          (fun _ => Entails.of_eq (by
            dsimp only [LibsignalBinary.Proofs.Cli.SmallClonePool2.amortizedChainCloneSpec,
              LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a.mallocngWithFrame]; sep_perm))
          (fun _ _ => Entails.of_eq (by
            dsimp only [LibsignalBinary.Proofs.Cli.SmallClonePool2.amortizedChainCloneSpec,
              LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a.mallocngWithFrame]; sep_perm)) }⟩

private theorem liftB12SymOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (subAtom : CodeAtom) (startOff : Nat) {sym : String} {spec : AbiSpec}
    (h : AbiCallOk onExit (pl.symAddr sym) ctx spec) :
    AbiCallOk onExit ((shiftAtomPl pl bug12DecryptSignalAtom.id subAtom.id startOff).symAddr sym)
      (CodeAtomLoaded subAtom (shiftAtomPl pl bug12DecryptSignalAtom.id subAtom.id startOff) ∗ ctx) spec := by
  rw [shiftAtomPl_symAddr_apply]; exact AbiCallOk.mono_ctx (sepConj_elim_right _ _) h

private theorem liftB12AtomOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (subAtom : CodeAtom) (startOff : Nat) {calleeId : AtomId} {spec : AbiSpec}
    (h : AbiCallOk onExit (pl.atomAddr calleeId) ctx spec) (hne : calleeId ≠ subAtom.id := by decide) :
    AbiCallOk onExit ((shiftAtomPl pl bug12DecryptSignalAtom.id subAtom.id startOff).atomAddr calleeId)
      (CodeAtomLoaded subAtom (shiftAtomPl pl bug12DecryptSignalAtom.id subAtom.id startOff) ∗ ctx) spec := by
  rw [shiftAtomPl_atomAddr_ne pl bug12DecryptSignalAtom.id subAtom.id calleeId startOff hne]
  exact AbiCallOk.mono_ctx (sepConj_elim_right _ _) h

private theorem reaches_exit_b12Sub {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    {P rest : SepProp} {post : BitVec 64 → SepProp}
    (ctx : SepProp) [SepPersistent ctx] {pcSub : BitVec 64} (targetOff : BitVec 64)
    [hd : DupCtxFrom ctx P] [hs : StripDecCtx ctx P rest]
    (hpc : pcSub = pl.atomAddr bug12DecryptSignalAtom.id + targetOff)
    (hk : Reaches onExit (pl.atomAddr bug12DecryptSignalAtom.id + targetOff) (ctx ∗ rest) post) :
    Reaches onExit pcSub P post := by
  rw [hpc]; exact Reaches.mono_pre (Entails.trans hd.dup (sepConj_mono_right ctx hs.entails)) hk

local macro "exit_b12_sub" pl:term:max c:term:max tgt:term:max : tactic =>
  `(tactic| refine reaches_exit_b12Sub $pl $c $tgt
      (by (try rw [shiftAtomPl_atomAddr_self]); bv_omega) ?_)

private theorem b12Sub_ret_eq (pl : LinkPlacement) (subAtom : CodeAtom) (startOff nextLocal nextFull : Nat)
    (h : startOff + nextLocal = nextFull := by decide) :
    (shiftAtomPl pl bug12DecryptSignalAtom.id subAtom.id startOff).atomAddr subAtom.id + BitVec.ofNat 64 nextLocal =
      pl.atomAddr bug12DecryptSignalAtom.id + BitVec.ofNat 64 nextFull := by
  subst h; rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem reaches_with_b12Sub {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P rest : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (subAtom : CodeAtom) (startOff localOff : Nat) {offBv : BitVec 64}
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded bug12DecryptSignalAtom pl)
    (hok : checkSubCodeAtom bug12DecryptSignalAtom subAtom startOff = true)
    (hoff : offBv = BitVec.ofNat 64 (startOff + localOff) := by decide)
    [hd : DupCtxFrom ctx P] [hs : StripDecCtx ctx P rest]
    (hk :
      ∀ [SepPersistent (CodeAtomLoaded subAtom (shiftAtomPl pl bug12DecryptSignalAtom.id subAtom.id startOff) ∗ ctx)],
        (CodeAtomLoaded subAtom (shiftAtomPl pl bug12DecryptSignalAtom.id subAtom.id startOff) ∗ ctx ⊢
          CodeAtomLoaded subAtom (shiftAtomPl pl bug12DecryptSignalAtom.id subAtom.id startOff)) →
        (∀ id off, (shiftAtomPl pl bug12DecryptSignalAtom.id subAtom.id startOff).veneerAt id off = none) →
        Reaches onExit ((shiftAtomPl pl bug12DecryptSignalAtom.id subAtom.id startOff).atomAddr subAtom.id + BitVec.ofNat 64 localOff)
          ((CodeAtomLoaded subAtom (shiftAtomPl pl bug12DecryptSignalAtom.id subAtom.id startOff) ∗ ctx) ∗ rest) post) :
    Reaches onExit (pl.atomAddr bug12DecryptSignalAtom.id + offBv) P post := by
  subst hoff
  refine Reaches.mono_pre (Entails.trans hd.dup (sepConj_mono_right ctx hs.entails)) ?_
  let plSub := shiftAtomPl pl bug12DecryptSignalAtom.id subAtom.id startOff
  have hsub : ctx ⊢ CodeAtomLoaded subAtom plSub :=
    Entails.trans hcode (codeAtomLoaded_subAtom hok)
  have hdup : ctx ⊢ (CodeAtomLoaded subAtom plSub ∗ ctx) :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_left ctx hsub)
  have hpc : pl.atomAddr bug12DecryptSignalAtom.id + BitVec.ofNat 64 (startOff + localOff) =
      plSub.atomAddr subAtom.id + BitVec.ofNat 64 localOff := by
    dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hven : ∀ id off, plSub.veneerAt id off = none :=
    shiftAtomPl_no_veneers (parentId := bug12DecryptSignalAtom.id) (subId := subAtom.id)
      (startOff := startOff) hno_ven
  rw [hpc]
  exact Reaches.mono_pre (sepConj_mono_left rest hdup) (@hk inferInstance (sepConj_elim_left _ _) hven)
private theorem Bug12DecryptDeps.toCore {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (h : Bug12DecryptDeps onExit pl ctx m) :
    DecHappyCoreDeps onExit pl ctx m (pl.atomAddr bug12DecryptSignalAtom.id) 0x1fe4 0x23fc where
  no_veneers := h.no_veneers
  sym_decrypt_signal := h.sym_decrypt_signal
  runtime := h.runtime
  blk0000 := Entails.trans h.code_dec
    (codeAtomLoaded_subAtom_rebind_place (pairs := b12Blk0000Map) h.no_veneers b12Blk0000Raw_ok
      (by rfl_kernel) (by rfl_kernel) (by rfl_kernel) (by rfl_kernel)
      (by rfl_kernel) (by rfl_kernel) (by rfl_kernel)
      fun r hr => by
        have ht := decBlk0000_reloc_waker r hr
        cases hrt : r.target with
        | sym _ _ => trivial
        | atom id _ =>
          rw [hrt] at ht; subst ht; dsimp only
          rw [show LibsignalBinary.Proofs.Cli.ParseProstVarint1.remapAtomId b12Blk0000Map
              lanon_0e93aae8a0e82aa84a1b3de7af9ca450_8Atom.id = b12WakerVtAtomId by rfl_kernel]
          exact h.addr_waker_vt)
  blk00dc := Entails.trans h.code_dec (codeAtomLoaded_subAtom_place h.no_veneers b12Blk00dc_ok (by rfl_kernel))
  blk201c := Entails.trans h.code_dec (codeAtomLoaded_subAtom_place h.no_veneers b12Blk201c_ok (by rfl_kernel))
  blk2128 := Entails.trans h.code_dec (codeAtomLoaded_subAtom_place h.no_veneers b12Blk2128_ok (by rfl_kernel))
  blk236c := Entails.trans h.code_dec (codeAtomLoaded_subAtom_place h.no_veneers b12Blk236c_ok (by rfl_kernel))
  blk2414 := Entails.trans h.code_dec
    (codeAtomLoaded_subAtom_rebind_place (pairs := b12Blk2414Map) h.no_veneers b12Blk2414Raw_ok
      (by rfl_kernel) (by rfl_kernel) (by rfl_kernel) (by rfl_kernel)
      (by rfl_kernel) (by rfl_kernel) (by rfl_kernel)
      fun r hr => by
        have ht := decBlk2414_reloc_drop_ss r hr
        cases hrt : r.target with
        | sym _ _ => trivial
        | atom id _ =>
          rw [hrt] at ht; subst ht; dsimp only
          rw [show LibsignalBinary.Proofs.Cli.ParseProstVarint1.remapAtomId b12Blk2414Map
              dropSessionStructureAtom.id = b12DropSsAtomId by rfl_kernel]
          exact h.addr_drop_ss)
  blk24d4 := Entails.trans h.code_dec (codeAtomLoaded_subAtom_place h.no_veneers b12Blk24d4_ok (by rfl_kernel))
  jump_ne := fun rb Frame post hz hcont => by
    refine reaches_with_b12Sub b12Bne23bcAtom 0x23bc 0x00 h.no_veneers h.code_dec
      b12Bne23bcAtom_ok rfl fun hsub _ => ?_
    have _ := hsub
    have hrz : rb = { rb with pstate := { rb.pstate with z := false } } := by
      cases rb; rename_i ps _ _; cases ps; dsimp only at hz ⊢; rw [hz]
    rw [hrz]; sym_branch _hne; exit_b12_sub pl ctx 0x23fc#64
    exact Reaches.mono_pre (by rw [← hrz]; exact Entails.rfl) hcont
  code_drop_ss := h.code_drop_ss
  code_drop_ch := h.code_drop_ch
  memcpy := h.memcpy
  vt_stores := h.vt_stores
  rt := h.rt
  m_ctx := h.m_ctx

/-! ## 2. Bug12-Specific Middle Stages (`+0x013c → +0x1fe4`) -/

section Stages
attribute [local irreducible] DecHighUninit RustVecU8Own SessionStructureOwn OptSessionStructureOwn
  SignalMessageOwn ProtocolAddressOwn CliAddressOwn CliAddressRef DirOwn CoinsState
  CliHwStorageInv PollReadyVecResultOwn DecSignalPost VecProtoChainOwn OptProtoChainOwn
  OptPendingPreKeyOwn OptPendingKyberOwn ClonedVecParts

private theorem dec_happy_loaded_013c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (hdeps : Bug12DecryptDeps onExit pl ctx m)
    {rb0 rb : MachineRegs} {spF : BitVec 64} {rem prevCap : Nat}
    {sretPtr smPtr remotePtr localPtr sessPtr idPtr prevBuf wOpt0 : BitVec 64}
    {dqSm : Dfrac} {sm : SignalMessage} {smAddrs : Option (List (BitVec 8))}
    {bs336 : List (BitVec 8)} {sd : ProtoSessionData}
    {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : spF.toNat % 16 = 0) (hf_bnd : spF.toNat + 3856 ≤ 2 ^ 64)
    (hrem : 16 ≤ rem) (hsm_ne : smPtr ≠ 0#64)
    (hpv_lt : prevCap < 2 ^ 63) (hpv_24 : 24 * prevCap < 2 ^ 63) (hpv_ne : prevBuf ≠ 0#64)
    (hpv_al : prevBuf.toNat % 8 = 0) (hpv_bnd : prevBuf.toNat + 24 * prevCap ≤ 2 ^ 64)
    (hl336 : bs336.length = 336) (hwOpt : IsVecCapWord wOpt0)
    (hsp : rb.sp = spF) (hx20 : rb.x20 = BitVec.ofNat 64 prevCap) (hx21 : rb.x21 = 0#64)
    (hx23 : rb.x23 = spF + 0x610#64) (hx25 : rb.x25 = prevBuf) (hx27 : rb.x27 = sretPtr)
    (hsimd : SimdV10To15Eq rb0 rb)
    (hk : ∀ rOut : MachineRegs,
      rOut.sp = spF → rOut.x20 = spF + 0xcc0#64 → SimdV10To15Eq rb0 rOut →
      Reaches onExit (pl.atomAddr bug12DecryptSignalAtom.id + 0x0204#64)
        (ctx ∗ regsOwn rOut ∗ StackBelow spF rem ∗
          DecSpillSlots spF sretPtr localPtr smPtr (sm.messageVersion.zeroExtend 32) ∗
          DecArgSlots spF pl smPtr remotePtr localPtr sessPtr idPtr ∗
          RustVecVecU8Own m.Block (spF + 0x140#64) .full [] ∗
          SessionStructureOwn m.Block (spF + 0x158#64) .full sd ∗
          ptsToUninit (spF + 0x2b0#64) 0x50 ∗ DecWakerCtx spF pl ∗ ptsToUninit (spF + 0x318#64) 8 ∗
          ptsToUninit (spF + 0x320#64) 0x2b0 ∗ DecClosureEnv spF smPtr remotePtr ∗
          DecSpeVecOwn m.Block spF false ∗ ptsToUninit (spF + 0x610#64) 0x890 ∗
          DecSavedRegs (spF + 0xea0#64) rb0 ∗ SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗ Frame) post) :
    let bs348 := leBytes32 0#32 ++ leBytes64 wOpt0 ++ bs336
    Reaches onExit (pl.atomAddr bug12DecryptSignalAtom.id + 0x013c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗
        ptsToUninit spF 0xc0 ∗ DecArgSlots spF pl smPtr remotePtr localPtr sessPtr idPtr ∗
        ptsToUninit (spF + 0x140#64) 0x1c0 ∗ DecWakerCtx spF pl ∗ ptsToUninit (spF + 0x318#64) 8 ∗
        ptsToUninit (spF + 0x320#64) 0x28 ∗ ptsTo (spF + 0x348#64) .full (bs348.drop 36) ∗
        Words36At (spF + 0x480#64) (bs348.take 36) ∗ ptsToUninit (spF + 0x4a4#64) 0x16c ∗
        ptsToUninit (spF + 0x610#64) 0x890 ∗ DecSavedRegs (spF + 0xea0#64) rb0 ∗
        (if prevCap = 0 then emp else ptsToUninit prevBuf (24 * prevCap) ∗ m.Block prevBuf (24 * prevCap)) ∗
        ((ptsToU64 (spF + 0x158#64) .full wOpt0 ∗ ptsTo (spF + 0x160#64) .full bs336) -∗
          SessionStructureOwn m.Block (spF + 0x158#64) .full sd) ∗
        SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗ Frame) post := by
  intro bs348; have _ := hsp_al; have _ := hf_bnd; have _ := hrem; have _ := hsm_ne
  have hpv_ne123 := isVecCapWord_ne_neg123 (isVecCapWord_of_lt63 hpv_lt)
  have hwOpt_ne := (isVecCapWord_ne_neg123 hwOpt).2.2
  split_seg spF [0x58, 8, 0x18, 8, 0x18, 8, 4, 4, 0x18]
  split_seg (spF + 0x140#64) [16, 4, 16, 16, 4, 312, 0x50]
  split_seg (spF + 0x4a4#64) [0x12c, 8, 4, 1, 3, 8, 8, 8, 8, 8, 8]
  rw [decArgSlots_u64 spF pl smPtr remotePtr localPtr sessPtr idPtr]
  sep_rw [signalMessage_peek_ver m.Block smPtr dqSm sm smAddrs]; sym_open_inv as ⟨hsm_120⟩
  have _ : (smPtr + 0x70#64).toNat + 1 ≤ 2 ^ 64 := by bv_omega
  dsimp only [Words36At]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_with_b12Sub b12Win013cAtom 0x013c 0x0000 hdeps.no_veneers hdeps.code_dec
    b12Win013cAtom_ok rfl fun hsub hven => ?_
  have _ := hsub; have _ := hven b12Win013cAtom.id 0x6c
  have hr : rb = { rb with
      sp := spF, x20 := BitVec.ofNat 64 prevCap, x21 := 0#64, x23 := spF + 0x610#64,
      x25 := prevBuf, x27 := sretPtr } := by
    cases rb; dsimp only at hsp hx20 hx21 hx23 hx25 hx27 ⊢; rw [hsp, hx20, hx21, hx23, hx25, hx27]
  rw [hr]; sym_steps 1; sym_branch hbr2
  · sym_steps 2; sym_branch hbr1
    · exfalso; exact hpv_ne123.2.2 (beq_iff_eq.mp hbr1)
    · sym_steps 14
      have _ : spF + 0x178#64 ≠ 0#64 := by bv_omega
      have _ : spF + 0x348#64 ≠ 0#64 := by bv_omega
      have _ : (spF + 0x178#64).toNat + 312 ≤ (spF + 0x348#64).toNat := by bv_omega
      have hl348 : bs348.length = 348 := by dsimp only [bs348]; simp [hl336]
      have _ : (bs348.drop 36).length = 312 := by simp [hl348]
      sym_call (liftB12SymOk b12Win013cAtom 0x013c (hdeps.memcpy .full (bs348.drop 36)))
      have hs1 := simdV10To15Eq_step (simdV10To15Eq_upd hsimd) ‹CalleeSavedPreserved _ _›
      refine reaches_apply_sub (Entails.of_eq (dec_loaded_pack_154 spF wOpt0 hl336))
        (by dsimp only [ptsToU32, ptsToU128]; simp only [sepConj_assoc]; sep_frame; exact Entails.rfl) ?_
      sym_steps 21; sym_branch hopt_none
      · exfalso; exact hwOpt_ne (beq_iff_eq.mp hopt_none)
      · exit_b12_sub pl ctx 0x0204#64; sym_bind_regs r0200
        sep_rw [sepImp_mp_swap (ptsToU8 (smPtr + 0x70#64) dqSm sm.messageVersion)
          (SignalMessageOwn m.Block smPtr dqSm sm smAddrs)]
        sep_rw [sepImp_mp_swap (ptsToU64 (spF + 0x158#64) .full wOpt0 ∗ ptsTo (spF + 0x160#64) .full bs336)
          (SessionStructureOwn m.Block (spF + 0x158#64) .full sd)]
        refine reaches_apply_sub (Entails.of_eq (decArgSlots_u64 spF pl smPtr remotePtr localPtr sessPtr idPtr).symm)
          (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl)
          (reaches_apply_sub (pack_empty_vecVec_from_parts m.Block (spF + 0x140#64) prevBuf prevCap
              (by bv_omega) hpv_lt hpv_24 hpv_ne hpv_al hpv_bnd)
            (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl)
            (reaches_forget_ptsTo_len (spF + 0x348#64) 312 (bs := bs348.drop 36) (by simp [hl348])
              (by sep_frame; exact Entails.rfl)
              (reaches_forget_words36 (spF + 0x480#64) (bs := bs348.take 36) (by simp [hl348])
                (by dsimp only [Words36At, ptsToU32, ptsToU128]; sep_frame; exact Entails.rfl) ?_)))
        merge_seg (spF + 0x320#64) [0x28, 312, 36, 0x12c]
        have htr8 : (BitVec.zeroExtend 64 (BitVec.truncate 32 2#64)).truncate 8 = 2#8 := rfl
        have htr8_64 : BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) = 8#64 := rfl
        exact Reaches.mono_pre
          (by dsimp only [DecSpillSlots, DecClosureEnv, DecSpeVecOwn, ptsToU8, ptsToU32, ptsToU64]
              rw [htr8, htr8_64]; sep_perm)
          (hk r0200 rfl rfl (simdV10To15Eq_upd hs1))
  · exfalso; apply hpv_ne123.2.1
    have heq : BitVec.ofNat 64 prevCap + 2#64 = 0#64 := bne_eq_false_iff_eq.mp hbr2
    dsimp only [resultOkNeg2Word]; bv_omega

/-! ## 4. Single-Path Zero-Loop `SessionStructure::clone` (`+0x0200 → +0x0690`) -/

private theorem dec_happy_clone_stage1a {PoolHeap : Nat → Nat → SepProp}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hpool : Bug12SmallPoolFor PoolHeap onExit pl ctx m)
    (hdeps : Bug12DecryptDeps onExit pl ctx m)
    (rb0 rb : MachineRegs) (spF : BitVec 64) (rem pa sa : Nat) (sd : ProtoSessionData)
    (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hsp_al : spF.toNat % 16 = 0) (hstk : 208 + m.mallocStackNeed ≤ rem)
    (h1ne : sd.localIdentityPublic.length ≠ 0) (h2ne : sd.remoteIdentityPublic.length ≠ 0)
    (h3ne : sd.rootKey.length ≠ 0)
    (hm1 : sd.localIdentityPublic.length ≤ MAX_MALLOC_REQ)
    (hm2 : sd.remoteIdentityPublic.length ≤ MAX_MALLOC_REQ)
    (hm3 : sd.rootKey.length ≤ MAX_MALLOC_REQ)
    (hpa : stage1aPhys sd ≤ pa) (hsa : stage1aSlots sd ≤ sa)
    (hsp : rb.sp = spF) (hx20 : rb.x20 = spF + 0xcc0#64) (hsimd : SimdV10To15Eq rb0 rb)
    (hk : ∀ (rb3 : MachineRegs) (o1 o2 o3 : BitVec 64),
      rb3.sp = spF → rb3.x20 = spF + 0xcc0#64 → rb3.x24 = sd.sessionVersion.zeroExtend 64 →
      rb3.x25 = BitVec.ofNat 64 sd.localIdentityPublic.length → rb3.x21 = o1 →
      rb3.x22 = BitVec.ofNat 64 sd.remoteIdentityPublic.length → rb3.x23 = o2 →
      rb3.x26 = BitVec.ofNat 64 sd.rootKey.length → SimdV10To15Eq rb0 rb3 →
      Reaches onExit (pl.atomAddr bug12DecryptSignalAtom.id + 0x30c#64)
        (ctx ∗ regsOwn rb3 ∗ StackBelow spF rem ∗ ptsToU64 (spF + 0x48#64) .full o3 ∗
          ClonedVecParts m.Block o1 sd.localIdentityPublic ∗
          ClonedVecParts m.Block o2 sd.remoteIdentityPublic ∗
          ClonedVecParts m.Block o3 sd.rootKey ∗
          RustVecU8Own m.Block (spF + 0x158#64) .full sd.localIdentityPublic ∗
          RustVecU8Own m.Block (spF + 0x170#64) .full sd.remoteIdentityPublic ∗
          RustVecU8Own m.Block (spF + 0x188#64) .full sd.rootKey ∗
          ptsToU32 (spF + 0x2a0#64) .full sd.sessionVersion ∗
          PoolHeap (pa - stage1aPhys sd) (sa - stage1aSlots sd) ∗ Frame) post) :
    Reaches onExit (pl.atomAddr bug12DecryptSignalAtom.id + 0x204#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x48#64) 8 ∗
        RustVecU8Own m.Block (spF + 0x158#64) .full sd.localIdentityPublic ∗
        RustVecU8Own m.Block (spF + 0x170#64) .full sd.remoteIdentityPublic ∗
        RustVecU8Own m.Block (spF + 0x188#64) .full sd.rootKey ∗
        ptsToU32 (spF + 0x2a0#64) .full sd.sessionVersion ∗ PoolHeap pa sa ∗ Frame) post := by
  have hshim0 := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hdeps.runtime hdeps.rt
  have hlt63 := max_malloc_req_lt_pow63
  dsimp only [stage1aPhys, stage1aSlots, vecU8ClonePhysCost, vecU8CloneSlotsCost] at hpa hsa
  simp only [h1ne, h2ne, h3ne, ↓reduceIte] at hpa hsa
  have hr0 : rb = { rb with sp := spF, x20 := spF + 0xcc0#64 } := by
    cases rb; dsimp only at hsp hx20 ⊢; rw [hsp, hx20]
  sep_rw [peek_rustVecU8_len m.Block (spF + 0x170#64) sd.remoteIdentityPublic]
  sep_rw [unpack_rustVecU8_full m.Block (spF + 0x158#64) sd.localIdentityPublic h1ne]
  sym_open_inv as ⟨b1, hbnd_1⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_with_b12Sub b12Win0200Atom 0x0200 0x004 hdeps.no_veneers hdeps.code_dec
    b12Win0200Atom_ok rfl fun hsub hven => ?_
  have _ := hsub; have _ := hven b12Win0200Atom.id 0x14; have _ := hven b12Win0200Atom.id 0x20
  have _ := hven b12Win0200Atom.id 0x34; have _ := hsp_al; have _ := hstk
  rw [hr0]; sym_steps 2; sym_branch hbr1
  · exfalso; exact h1ne ((ofNat64_eq_zero_iff (n := sd.localIdentityPublic.length) (by omega)).mp hbr1)
  · sym_steps 1; sym_call (liftB12SymOk b12Win0200Atom 0x0200 hshim0)
    have hs0a := simdV10To15Eq_step hsimd ‹CalleeSavedPreserved _ _›; sym_steps 2
    obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (pa := pa) (sa := sa) (by omega) hm1 (by omega) (by omega)
    sym_call (liftB12SymOk b12Win0200Atom 0x0200 (hpool.alloc_std_ok pa sa))
    have hs0b := simdV10To15Eq_step hs0a ‹CalleeSavedPreserved _ _›; sym_branch hbr_oom
    · simp only [beq_iff_eq] at hbr_oom; simp only [hbr_oom, ne_eq, not_true_eq_false, false_and]
      exact reaches_contradict_false (by sep_cancel)
    · let o1 := rb_ret.x0; rw [ofNat64_toNat (by omega)]
      refine reaches_strip_alloc_pure (o := o1) (n := sd.localIdentityPublic.length)
        (by sep_frame; exact Entails.rfl) fun ho1Ne _ ho1Bnd => ?_
      sym_steps 3; obtain ⟨_, _, _⟩ := memcpy_u8_pure hm1 ho1Bnd hbnd_1
      sym_call (liftB12SymOk b12Win0200Atom 0x0200 (hdeps.memcpy .full sd.localIdentityPublic))
      have hs0c := simdV10To15Eq_step hs0b ‹CalleeSavedPreserved _ _›; sym_steps 1
      sym_branch hbr2
      · exfalso; exact h2ne ((ofNat64_eq_zero_iff (n := sd.remoteIdentityPublic.length) (by omega)).mp hbr2)
      · exit_b12_sub pl ctx 0x240#64; sym_bind_regs rb1
        sep_rw [sepImp_mp_swap (ptsToU64 (spF + 384#64) .full (BitVec.ofNat 64 sd.remoteIdentityPublic.length))
          (RustVecU8Own m.Block (spF + 368#64) .full sd.remoteIdentityPublic)]
        sep_rw [sepImp_mp_swap (ptsToU64 (spF + 352#64) .full b1 ∗
            ptsToU64 (spF + 360#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
            ptsTo b1 .full sd.localIdentityPublic)
          (RustVecU8Own m.Block (spF + 344#64) .full sd.localIdentityPublic)]
        sep_rw [clonedVecParts_nonempty (block := m.Block) (outBuf := o1) h1ne (by omega) ho1Ne ho1Bnd]
        sep_rw [peek_rustVecU8_len m.Block (spF + 0x188#64) sd.rootKey]
        sep_rw [unpack_rustVecU8_nonempty m.Block (spF + 0x170#64) sd.remoteIdentityPublic h2ne]
        sym_open_inv as ⟨b2, hbnd_2⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
        let pa1 := pa - mallocPhysCost sd.localIdentityPublic.length
        let sa1 := sa - mallocSlotsCost sd.localIdentityPublic.length
        refine reaches_with_b12Sub b12Win0200Atom 0x0200 0x040 hdeps.no_veneers hdeps.code_dec
          b12Win0200Atom_ok rfl fun hsub2 hven2 => ?_
        have _ := hsub2; have _ := hven2 b12Win0200Atom.id 0x44; have _ := hven2 b12Win0200Atom.id 0x50
        have _ := hven2 b12Win0200Atom.id 0x64
        sym_steps 1; sym_call (liftB12SymOk b12Win0200Atom 0x0200 hshim0)
        have hs1a := simdV10To15Eq_step (simdV10To15Eq_upd hs0c) ‹CalleeSavedPreserved _ _›; sym_steps 2
        obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (pa := pa1) (sa := sa1) (by omega) hm2 (by omega) (by omega)
        sym_call (liftB12SymOk b12Win0200Atom 0x0200 (hpool.alloc_std_ok pa1 sa1))
        have hs1b := simdV10To15Eq_step hs1a ‹CalleeSavedPreserved _ _›; sym_branch hbr_oom2
        · simp only [beq_iff_eq] at hbr_oom2; simp only [hbr_oom2, ne_eq, not_true_eq_false, false_and]
          exact reaches_contradict_false (by sep_cancel)
        · let o2 := rb_ret.x0; rw [ofNat64_toNat (by omega)]
          refine reaches_strip_alloc_pure (o := o2) (n := sd.remoteIdentityPublic.length)
            (by sep_frame; exact Entails.rfl) fun ho2Ne _ ho2Bnd => ?_
          sym_steps 3; obtain ⟨_, _, _⟩ := memcpy_u8_pure hm2 ho2Bnd hbnd_2
          sym_call (liftB12SymOk b12Win0200Atom 0x0200 (hdeps.memcpy .full sd.remoteIdentityPublic))
          have hs1c := simdV10To15Eq_step hs1b ‹CalleeSavedPreserved _ _›; sym_steps 1
          sym_branch hbr3
          · exfalso; exact h3ne ((ofNat64_eq_zero_iff (n := sd.rootKey.length) (by omega)).mp hbr3)
          · exit_b12_sub pl ctx 0x270#64; sym_bind_regs rb2
            sep_rw [sepImp_mp_swap (ptsToU64 (spF + 408#64) .full (BitVec.ofNat 64 sd.rootKey.length))
              (RustVecU8Own m.Block (spF + 392#64) .full sd.rootKey)]
            sep_rw [sepImp_mp_swap (ptsToU64 (spF + 376#64) .full b2 ∗ ptsTo b2 .full sd.remoteIdentityPublic)
              (RustVecU8Own m.Block (spF + 368#64) .full sd.remoteIdentityPublic)]
            sep_rw [clonedVecParts_nonempty (block := m.Block) (outBuf := o2) h2ne (by omega) ho2Ne ho2Bnd]
            sep_rw [unpack_rustVecU8_nonempty m.Block (spF + 0x188#64) sd.rootKey h3ne]
            sym_open_inv as ⟨b3, hbnd_3⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
            let pa2 := pa1 - mallocPhysCost sd.remoteIdentityPublic.length
            let sa2 := sa1 - mallocSlotsCost sd.remoteIdentityPublic.length
            refine reaches_with_b12Sub b12Win0200Atom 0x0200 0x070 hdeps.no_veneers hdeps.code_dec
              b12Win0200Atom_ok rfl fun hsub3 hven3 => ?_
            have _ := hsub3; have _ := hven3 b12Win0200Atom.id 0x74
            have _ := hven3 b12Win0200Atom.id 0x80; have _ := hven3 b12Win0200Atom.id 0x94
            sym_steps 1; sym_call (liftB12SymOk b12Win0200Atom 0x0200 hshim0)
            have hs2a := simdV10To15Eq_step (simdV10To15Eq_upd hs1c) ‹CalleeSavedPreserved _ _›; sym_steps 2
            obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (pa := pa2) (sa := sa2) (by omega) hm3 (by omega) (by omega)
            sym_call (liftB12SymOk b12Win0200Atom 0x0200 (hpool.alloc_std_ok pa2 sa2))
            have hs2b := simdV10To15Eq_step hs2a ‹CalleeSavedPreserved _ _›; sym_branch hbr_oom3
            · simp only [beq_iff_eq] at hbr_oom3; simp only [hbr_oom3, ne_eq, not_true_eq_false, false_and]
              exact reaches_contradict_false (by sep_cancel)
            · let o3 := rb_ret.x0; rw [ofNat64_toNat (by omega)]
              refine reaches_strip_alloc_pure (o := o3) (n := sd.rootKey.length)
                (by sep_frame; exact Entails.rfl) fun ho3Ne _ ho3Bnd => ?_
              sym_steps 3; obtain ⟨_, _, _⟩ := memcpy_u8_pure hm3 ho3Bnd hbnd_3
              sym_call (liftB12SymOk b12Win0200Atom 0x0200 (hdeps.memcpy .full sd.rootKey))
              have hs2c := simdV10To15Eq_step hs2b ‹CalleeSavedPreserved _ _›
              sym_steps 1; exit_b12_sub pl ctx 0x30c#64; sym_bind_regs rb3
              have hp3 : pa2 - mallocPhysCost sd.rootKey.length = pa - stage1aPhys sd := by
                dsimp only [pa2, pa1, stage1aPhys, vecU8ClonePhysCost]
                simp only [h1ne, h2ne, h3ne, ↓reduceIte]; omega
              have hs3_eq : sa2 - mallocSlotsCost sd.rootKey.length = sa - stage1aSlots sd := by
                dsimp only [sa2, sa1, stage1aSlots, vecU8CloneSlotsCost]
                simp only [h1ne, h2ne, h3ne, ↓reduceIte]; omega
              sep_rw [sepImp_mp_swap (ptsToU64 (spF + 400#64) .full b3 ∗ ptsTo b3 .full sd.rootKey)
                (RustVecU8Own m.Block (spF + 392#64) .full sd.rootKey)]
              sep_rw [clonedVecParts_nonempty (block := m.Block) (outBuf := o3) h3ne (by omega) ho3Ne ho3Bnd]
              exact Reaches.mono_pre (by rw [hp3, hs3_eq]; dsimp only [ptsToU64]; sep_cancel)
                (hk rb3 o1 o2 o3 rfl rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hs2c))

private def stage1bPhys (sd : ProtoSessionData) : Nat :=
  amortizedOptChainClonePhys sd.senderChain + amortizedVecChainClonePhys sd.receiverChains

private def stage1bSlots (sd : ProtoSessionData) : Nat :=
  amortizedOptChainCloneSlots sd.senderChain + amortizedVecChainCloneSlots sd.receiverChains

private theorem dec_happy_clone_stage1b {PoolHeap : Nat → Nat → SepProp}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hpool : Bug12SmallPoolFor PoolHeap onExit pl ctx m)
    (hdeps : Bug12DecryptDeps onExit pl ctx m)
    (rb0 rb3 : MachineRegs) (spF o1 o2 : BitVec 64) (rem pa sa : Nat)
    (sd : ProtoSessionData) (sc rc : ProtoChainData)
    (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hsp_al : spF.toNat % 16 = 0) (hstk : 208 + m.mallocStackNeed ≤ rem)
    (hsret_bnd : (spF + 0xcc0#64).toNat + 104 ≤ 2 ^ 64)
    (h6a0_bnd : (spF + 0x6a0#64).toNat + 104 ≤ 2 ^ 64)
    (h658_24 : (spF + 0x658#64).toNat + 24 ≤ 2 ^ 64)
    (hsc_eq : sd.senderChain = some sc) (hrc_eq : sd.receiverChains = [rc])
    (hcl_bnd : SessionStructureCloneBounded sd)
    (hpa : stage1bPhys sd ≤ pa) (hsa : stage1bSlots sd ≤ sa)
    (hsp : rb3.sp = spF) (hx20 : rb3.x20 = spF + 0xcc0#64)
    (hx24 : rb3.x24 = sd.sessionVersion.zeroExtend 64)
    (hx25 : rb3.x25 = BitVec.ofNat 64 sd.localIdentityPublic.length)
    (hx21 : rb3.x21 = o1) (hx22 : rb3.x22 = BitVec.ofNat 64 sd.remoteIdentityPublic.length)
    (hx23 : rb3.x23 = o2) (hx26 : rb3.x26 = BitVec.ofNat 64 sd.rootKey.length)
    (hsimd : SimdV10To15Eq rb0 rb3)
    (hk : ∀ (rb4 : MachineRegs) (scW0 rcOut : BitVec 64) (scTail96 : List (BitVec 8)),
      scTail96.length = 96 → rb4.sp = spF → rb4.x24 = sd.sessionVersion.zeroExtend 64 →
      rb4.x25 = BitVec.ofNat 64 sd.localIdentityPublic.length →
      rb4.x26 = 1#64 → rb4.x28 = rcOut → SimdV10To15Eq rb0 rb4 →
      Reaches onExit (pl.atomAddr bug12DecryptSignalAtom.id + 0x410#64)
        (ctx ∗ regsOwn rb4 ∗ StackBelow spF rem ∗ ptsToU64 (spF + 0x40#64) .full scW0 ∗
          ptsToU32 (spF + 0x54#64) .full sd.previousCounter ∗
          ptsToU64 (spF + 0x60#64) .full (BitVec.ofNat 64 sd.rootKey.length) ∗
          ptsToU64 (spF + 0x80#64) .full o2 ∗
          ptsToU64 (spF + 0xa8#64) .full (BitVec.ofNat 64 sd.remoteIdentityPublic.length) ∗
          ptsToU64 (spF + 0xb0#64) .full o1 ∗ ptsToUninit (spF + 0xcc0#64) 104 ∗
          Words96At (spF + 0xb60#64) scTail96 ∗
          ((ptsToU64 (spF + 0x6a0#64) .full scW0 ∗ Words96At (spF + 0x6a8#64) scTail96) -∗
            OptProtoChainOwn m.Block (spF + 0x6a0#64) .full sd.senderChain) ∗
          ((ptsToU64 (spF + 0x658#64) .full 1#64 ∗ ptsToU64 (spF + 0x660#64) .full rcOut ∗
            ptsToU64 (spF + 0x668#64) .full 1#64) -∗
            VecProtoChainOwn m.Block (spF + 0x658#64) .full sd.receiverChains) ∗
          VecProtoChainOwn m.Block (spF + 0x1a0#64) .full sd.receiverChains ∗
          OptProtoChainOwn m.Block (spF + 0x1e8#64) .full sd.senderChain ∗
          ptsToU32 (spF + 0x2a4#64) .full sd.previousCounter ∗
          PoolHeap (pa - stage1bPhys sd) (sa - stage1bSlots sd) ∗ Frame) post) :
    Reaches onExit (pl.atomAddr bug12DecryptSignalAtom.id + 0x30c#64)
      (ctx ∗ regsOwn rb3 ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x40#64) 8 ∗
        ptsToUninit (spF + 0x54#64) 4 ∗ ptsToUninit (spF + 0x60#64) 8 ∗
        ptsToUninit (spF + 0x80#64) 8 ∗ ptsToUninit (spF + 0xa8#64) 8 ∗
        ptsToUninit (spF + 0xb0#64) 8 ∗
        ptsToUninit (spF + 0xcc0#64) 104 ∗ ptsToUninit (spF + 0xb60#64) 96 ∗
        VecProtoChainOwn m.Block (spF + 0x1a0#64) .full sd.receiverChains ∗
        OptProtoChainOwn m.Block (spF + 0x1e8#64) .full sd.senderChain ∗
        ptsToU32 (spF + 0x2a4#64) .full sd.previousCounter ∗ PoolHeap pa sa ∗ Frame) post := by
  rcases hcl_bnd with ⟨_, _, _, hsc_bnd, hrc_max, hrc_all, _⟩
  rw [hsc_eq] at hsc_bnd
  have hrc_bnd : _ := hrc_all rc (by rw [hrc_eq]; exact List.mem_cons_self ..)
  have hshim0 := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hdeps.runtime hdeps.rt
  have hlt63 := max_malloc_req_lt_pow63
  dsimp only [stage1bPhys, stage1bSlots, amortizedOptChainClonePhys, amortizedOptChainCloneSlots,
    amortizedVecChainClonePhys, amortizedVecChainCloneSlots] at hpa hsa
  rw [hsc_eq, hrc_eq] at hpa hsa
  dsimp only [List.length_singleton, LibsignalBinary.Proofs.Cli.RatchetDefs.amortizedChainSliceClonePhys,
    LibsignalBinary.Proofs.Cli.RatchetDefs.amortizedChainSliceCloneSlots] at hpa hsa
  simp only [Nat.one_ne_zero, ↓reduceIte, Nat.mul_one, Nat.add_zero] at hpa hsa
  have hr3 : rb3 = { rb3 with
      sp := spF, x20 := spF + 0xcc0#64, x24 := sd.sessionVersion.zeroExtend 64,
      x25 := BitVec.ofNat 64 sd.localIdentityPublic.length, x21 := o1,
      x22 := BitVec.ofNat 64 sd.remoteIdentityPublic.length, x23 := o2,
      x26 := BitVec.ofNat 64 sd.rootKey.length } := by
    cases rb3; dsimp only at hsp hx20 hx24 hx25 hx21 hx22 hx23 hx26 ⊢
    rw [hsp, hx20, hx24, hx25, hx21, hx22, hx23, hx26]
  sep_rw [peek_vecProtoChain_len m.Block (spF + 0x1a0#64) sd.receiverChains]
  rw [hsc_eq]; conv_lhs => unfold OptProtoChainOwn
  dsimp only
  sep_rw [protoChain_peek_cap m.Block (spF + 0x1e8#64) sc]; sym_open_inv as ⟨scCap, hsc63⟩
  refine reaches_with_b12Sub b12Win0200Atom 0x0200 0x10c hdeps.no_veneers hdeps.code_dec
    b12Win0200Atom_ok rfl fun hsub hven => ?_
  have _ := hsub; have _ := hven b12Win0200Atom.id 0x138; have _ := hsp_al; have _ := hstk
  rw [hr3, hrc_eq]; simp only [List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps 7; sym_branch hcmn
  · exact False.elim (ss_cap_ne_neg1 hsc63 (beq_iff_eq.mp hcmn))
  · sep_rw [sepImp_mp_swap (ptsToU64 (spF + 488#64) .full (BitVec.ofNat 64 scCap))
      (ProtoChainOwn m.Block (spF + 488#64) .full sc)]
    sym_steps 3
    sym_call (liftB12AtomOk b12Win0200Atom 0x0200
      (hpool.chain_clone_ok m.Block (spF + 0xcc0#64) (spF + 488#64) .full sc pa sa))
    have hs1 := simdV10To15Eq_step hsimd ‹CalleeSavedPreserved _ _›
    sep_rw [reloc_protoChain m.Block .full sc (spF + 0xcc0#64) (spF + 0x6a0#64) h6a0_bnd]
    sym_open_inv as ⟨raw104, hraw104⟩
    have hraw_sp : ptsTo (spF + 0xcc0#64) .full raw104 =
        (ptsToU64 (spF + 0xcc0#64) .full (word64OfBytesLE raw104 0) ∗
          Words96At (spF + 0xcc8#64) (raw104.drop 8)) := by
      rw [split_ptsTo_word64 (spF + 0xcc0#64) (n := 96) hraw104,
          ptsTo_eq_words96 ((spF + 0xcc0#64) + 8#64) (by simp [hraw104])]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [hraw_sp]; dsimp only [Words96At]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sym_steps 16; sym_branch _hbr_rc
    · exit_b12_sub pl ctx 0x380#64; sym_bind_regs r378
      refine reaches_apply_sub (Entails.of_eq hraw_sp.symm)
        (by dsimp only [Words96At]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_ptsTo (spF + 0xcc0#64) 104 (by sep_frame; exact Entails.rfl) hraw104 ?_
      sep_rw [sepImp_mp_swap (ptsToU64 (spF + 432#64) .full 1#64)
        (VecProtoChainOwn m.Block (spF + 416#64) .full [rc])]
      have hwand_sc_dst : (ptsTo (spF + 0x6a0#64) .full raw104 -∗ ProtoChainOwn m.Block (spF + 0x6a0#64) .full sc) ⊢
          ((ptsToU64 (spF + 0x6a0#64) .full (word64OfBytesLE raw104 0) ∗
            Words96At (spF + 0x6a8#64) (raw104.drop 8)) -∗
            OptProtoChainOwn m.Block (spF + 0x6a0#64) .full (some sc)) := by
        refine sepImp_intro ?_
        have h6a0_eq : (ptsToU64 (spF + 0x6a0#64) .full (word64OfBytesLE raw104 0) ∗
            Words96At (spF + 0x6a8#64) (raw104.drop 8)) = ptsTo (spF + 0x6a0#64) .full raw104 := by
          rw [split_ptsTo_word64 (spF + 0x6a0#64) (n := 96) hraw104,
              ptsTo_eq_words96 ((spF + 0x6a0#64) + 8#64) (by simp [hraw104])]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
        unfold OptProtoChainOwn; dsimp only; rw [h6a0_eq]; exact sepImp_mp _ _
      sep_rw [hwand_sc_dst]
      conv_lhs => unfold VecProtoChainOwn
      sym_open_inv as ⟨rcCap, rcSrcBuf, h1a0_24, hrcLe, hrc63, hrc104, hrcSrcNe, hrcSrcAl, hrcSrcBnd⟩
      have hrcCapNe : rcCap ≠ 0 := by simp at hrcLe; omega
      simp only [List.length_singleton, hrcCapNe, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
      let pa1 := pa - amortizedProtoChainClonePhys sc
      let sa1 := sa - amortizedProtoChainCloneSlots sc
      refine reaches_with_b12Sub b12Win0200Atom 0x0200 0x180 hdeps.no_veneers hdeps.code_dec
        b12Win0200Atom_ok rfl fun hsub2 hven2 => ?_
      have _ := hsub2; have _ := hven2 b12Win0200Atom.id 0x18c; have _ := hven2 b12Win0200Atom.id 0x198
      have _ := hven2 b12Win0200Atom.id 0x1d0
      sym_steps 3
      rw [show (1#64 : BitVec 64) * BitVec.zeroExtend 64 (BitVec.truncate 32 104#64) = 104#64 from rfl]
      sym_call (liftB12SymOk b12Win0200Atom 0x0200 hshim0)
      have hsA := simdV10To15Eq_step (simdV10To15Eq_upd hs1) ‹CalleeSavedPreserved _ _›; sym_steps 2
      have h104_max : (104#64 : BitVec 64).toNat ≤ MAX_MALLOC_REQ := by decide
      have h8_le_104 : (8#64 : BitVec 64).toNat ≤ (104#64 : BitVec 64).toNat := by decide
      have _ : 1 ≤ (104#64 : BitVec 64).toNat := by decide
      have _ : (8#64 : BitVec 64).toNat ≤ 16 := by decide
      have _ : mallocPhysCost (104#64 : BitVec 64).toNat ≤ pa1 := by
        rw [show (104#64 : BitVec 64).toNat = 104 from rfl]; omega
      have _ : mallocSlotsCost (104#64 : BitVec 64).toNat ≤ sa1 := by
        rw [show (104#64 : BitVec 64).toNat = 104 from rfl]; omega
      sym_call (liftB12SymOk b12Win0200Atom 0x0200 (hpool.alloc_std_ok pa1 sa1))
      have hsB := simdV10To15Eq_step hsA ‹CalleeSavedPreserved _ _›; sym_branch hbr_oom
      · simp only [beq_iff_eq] at hbr_oom; simp only [hbr_oom, ne_eq, not_true_eq_false, false_and]
        exact reaches_contradict_false (by sep_cancel)
      · let rcOut := rb_ret.x0
        refine reaches_strip_alloc_pure (o := rcOut) (n := 104) (by sep_frame; exact Entails.rfl)
          fun hrcOutNe _ hrcOutBnd => ?_
        dsimp only [ProtoChainSliceOwn]
        sym_steps 7; sym_branch _hbr_eq; sym_steps 4
        let pa2 := pa1 - mallocPhysCost 104
        let sa2 := sa1 - mallocSlotsCost 104
        sym_call (liftB12AtomOk b12Win0200Atom 0x0200
          (hpool.chain_clone_ok m.Block (spF + 0xcc0#64) rcSrcBuf .full rc pa2 sa2))
        have hsC := simdV10To15Eq_step hsB ‹CalleeSavedPreserved _ _›
        sep_rw [reloc_protoChain m.Block .full rc (spF + 0xcc0#64) rcOut hrcOutBnd]
        sym_open_inv as ⟨rawRc, hrawRc⟩
        rw [ptsTo_eq_words104 (spF + 0xcc0#64) hrawRc]
        dsimp only [Words104At, Words96At]; simp only [List.drop_take]
        sym_steps 14; sym_branch _hbr_more
        exit_b12_sub pl ctx 0x410#64; sym_bind_regs rb4
        repeat rw [← ptsToU128_pair_eq]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        have hpack_dst : (Words104At rcOut rawRc ∗
            (ptsTo rcOut .full rawRc -∗ ProtoChainOwn m.Block rcOut .full rc)) ⊢
            ProtoChainOwn m.Block rcOut .full rc := by
          rw [← ptsTo_eq_words104 rcOut hrawRc]; exact sepImp_mp_swap _ _
        have hforget_sret : Words104At (spF + 0xcc0#64) rawRc = ptsTo (spF + 0xcc0#64) .full rawRc :=
          (ptsTo_eq_words104 (spF + 0xcc0#64) hrawRc).symm
        refine reaches_forget_ptsTo (spF + 0xcc0#64) 104
          (by dsimp only [Words104At, Words96At] at hforget_sret
              simp only [List.drop_take] at hforget_sret; rw [← hforget_sret]; sep_frame; exact Entails.rfl)
          hrawRc
          (reaches_apply_sub hpack_dst
            (by dsimp only [Words104At, Words96At]; simp only [List.drop_take]
                sep_frame; exact Entails.rfl) ?_)
        have hpack_src_rc : (ptsToU64 (spF + 416#64) .full (BitVec.ofNat 64 rcCap) ∗
            ptsToU64 (spF + 424#64) .full rcSrcBuf ∗ ptsToU64 (spF + 432#64) .full 1#64 ∗
            ProtoChainOwn m.Block rcSrcBuf .full rc ∗
            ptsToUninit (rcSrcBuf + 104#64) (104 * (rcCap - 1)) ∗ m.Block rcSrcBuf (104 * rcCap)) ⊢
            VecProtoChainOwn m.Block (spF + 0x1a0#64) .full [rc] := by
          unfold VecProtoChainOwn
          simp only [ProtoChainSliceOwn, List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd, Nat.mul_one]
          refine Entails.trans ?_ (sepExists_intro _ rcCap)
          refine Entails.trans ?_ (sepExists_intro _ rcSrcBuf)
          rw [pure_eq_emp ⟨h1a0_24, by simpa using hrcLe, hrc63, hrc104, hrcSrcNe, hrcSrcAl, hrcSrcBnd⟩, emp_sepConj]
          simp only [hrcCapNe, ↓reduceIte, AtomSep.sepConj_emp]; sep_perm
        have hwand_dst_rc : (ProtoChainOwn m.Block rcOut .full rc ∗ m.Block rcOut 104) ⊢
            ((ptsToU64 (spF + 0x658#64) .full 1#64 ∗ ptsToU64 (spF + 0x660#64) .full rcOut ∗
              ptsToU64 (spF + 0x668#64) .full 1#64) -∗
              VecProtoChainOwn m.Block (spF + 0x658#64) .full [rc]) := by
          refine sepImp_intro ?_; unfold VecProtoChainOwn
          simp only [ProtoChainSliceOwn, List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd]
          refine Entails.trans ?_ (sepExists_intro _ 1); refine Entails.trans ?_ (sepExists_intro _ rcOut)
          rw [pure_eq_emp ⟨h658_24, Nat.le_refl _, by decide, by decide, hrcOutNe, by omega, hrcOutBnd⟩, emp_sepConj]
          simp only [Nat.one_ne_zero, ↓reduceIte, Nat.sub_self, Nat.mul_zero, Nat.mul_one,
            ptsToUninit_zero, emp_sepConj, AtomSep.sepConj_emp]; sep_perm
        sep_rw [hpack_src_rc]; sep_rw [hwand_dst_rc]
        have hp_fin : pa2 - amortizedProtoChainClonePhys rc = pa - stage1bPhys sd := by
          dsimp only [pa2, pa1, stage1bPhys, amortizedOptChainClonePhys, amortizedVecChainClonePhys]
          rw [hsc_eq, hrc_eq]
          dsimp only [List.length_singleton, LibsignalBinary.Proofs.Cli.RatchetDefs.amortizedChainSliceClonePhys]
          simp only [Nat.one_ne_zero, ↓reduceIte, Nat.mul_one, Nat.add_zero]; omega
        have hs_fin : sa2 - amortizedProtoChainCloneSlots rc = sa - stage1bSlots sd := by
          dsimp only [sa2, sa1, stage1bSlots, amortizedOptChainCloneSlots, amortizedVecChainCloneSlots]
          rw [hsc_eq, hrc_eq]
          dsimp only [List.length_singleton, LibsignalBinary.Proofs.Cli.RatchetDefs.amortizedChainSliceCloneSlots]
          simp only [Nat.one_ne_zero, ↓reduceIte, Nat.mul_one, Nat.add_zero]; omega
        rw [hp_fin, hs_fin, ← hsc_eq, ← hrc_eq]
        exact Reaches.mono_pre
          (by rw [hsc_eq]; unfold OptProtoChainOwn; dsimp only [Words96At, ptsToU64, ptsToU32, ptsToU128]
              simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel)
          (hk rb4 (word64OfBytesLE raw104 0) rcOut (raw104.drop 8) (by simp [hraw104])
            rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsC))

private def stage2Phys (sd : ProtoSessionData) : Nat :=
  optPendingPreKeyClonePhysCost sd.pendingPreKey + optPendingKyberClonePhysCost sd.pendingKyberPreKey +
  vecU8ClonePhysCost sd.aliceBaseKey + vecU8ClonePhysCost sd.pqRatchetState

private def stage2Slots (sd : ProtoSessionData) : Nat :=
  optPendingPreKeyCloneSlotsCost sd.pendingPreKey + optPendingKyberCloneSlotsCost sd.pendingKyberPreKey +
  vecU8CloneSlotsCost sd.aliceBaseKey + vecU8CloneSlotsCost sd.pqRatchetState

private theorem dec_happy_clone_stage2 {PoolHeap : Nat → Nat → SepProp}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hpool : Bug12SmallPoolFor PoolHeap onExit pl ctx m)
    (hdeps : Bug12DecryptDeps onExit pl ctx m)
    (rb0 rb4 : MachineRegs) (spF o1 o2 o3 scW0 rcOut : BitVec 64) (msgVer32 : BitVec 32)
    (scTail96 : List (BitVec 8)) (rem pa sa : Nat)
    (sd : ProtoSessionData) (ppk : ProtoPendingPreKeyData) (pkk : ProtoPendingKyberData)
    (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hsp_al : spF.toNat % 16 = 0) (hstk : 208 + m.mallocStackNeed ≤ rem)
    (h610_bnd : (spF + 0x610#64).toNat + 344 ≤ 2 ^ 64)
    (hcl_bnd : SessionStructureCloneBounded sd)
    (hver_nz : sd.sessionVersion ≠ 0#32) (hver_eq : sd.sessionVersion = msgVer32)
    (hppk_eq : sd.pendingPreKey = some ppk) (hppk_ne : ppk.baseKey.length ≠ 0)
    (hpkk_eq : sd.pendingKyberPreKey = some pkk) (hpkk_ne : pkk.ciphertext.length ≠ 0)
    (ha_ne : sd.aliceBaseKey.length ≠ 0) (hpq_ne : sd.pqRatchetState.length ≠ 0)
    (hrc_len1 : sd.receiverChains.length = 1) (hsc96 : scTail96.length = 96)
    (hpa : stage2Phys sd ≤ pa) (hsa : stage2Slots sd ≤ sa)
    (hsp : rb4.sp = spF) (hx24 : rb4.x24 = sd.sessionVersion.zeroExtend 64)
    (hx25 : rb4.x25 = BitVec.ofNat 64 sd.localIdentityPublic.length)
    (hx26 : rb4.x26 = 1#64) (hx28 : rb4.x28 = rcOut) (hsimd : SimdV10To15Eq rb0 rb4)
    (hk : ∀ rbOut : MachineRegs, rbOut.sp = spF → SimdV10To15Eq rb0 rbOut →
      Reaches onExit (pl.atomAddr bug12DecryptSignalAtom.id + 0x698#64)
        (ctx ∗ regsOwn rbOut ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x08#64) 0x50 ∗
          ptsToUninit (spF + 0x60#64) 8 ∗ ptsToUninit (spF + 0x80#64) 8 ∗
          ptsToU32 (spF + 0xa4#64) .full msgVer32 ∗ ptsToUninit (spF + 0xa8#64) 16 ∗
          ptsToUninit (spF + 0xb60#64) 96 ∗ SessionStructureOwn m.Block (spF + 0x610#64) .full sd ∗
          RustVecU8Own m.Block (spF + 0x1b8#64) .full sd.aliceBaseKey ∗
          RustVecU8Own m.Block (spF + 0x1d0#64) .full sd.pqRatchetState ∗
          OptPendingPreKeyOwn m.Block (spF + 0x250#64) .full sd.pendingPreKey ∗
          OptPendingKyberOwn m.Block (spF + 0x280#64) .full sd.pendingKyberPreKey ∗
          ptsToU32 (spF + 0x2a8#64) .full sd.remoteRegistrationId ∗
          ptsToU32 (spF + 0x2ac#64) .full sd.localRegistrationId ∗
          PoolHeap (pa - stage2Phys sd) (sa - stage2Slots sd) ∗ Frame) post) :
    Reaches onExit (pl.atomAddr bug12DecryptSignalAtom.id + 0x410#64)
      (ctx ∗ regsOwn rb4 ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x08#64) 0x38 ∗
        ptsToU64 (spF + 0x40#64) .full scW0 ∗ ptsToU64 (spF + 0x48#64) .full o3 ∗
        ptsToUninit (spF + 0x50#64) 4 ∗ ptsToU32 (spF + 0x54#64) .full sd.previousCounter ∗
        ptsToU64 (spF + 0x60#64) .full (BitVec.ofNat 64 sd.rootKey.length) ∗
        ptsToU64 (spF + 0x80#64) .full o2 ∗ ptsToU32 (spF + 0xa4#64) .full msgVer32 ∗
        ptsToU64 (spF + 0xa8#64) .full (BitVec.ofNat 64 sd.remoteIdentityPublic.length) ∗
        ptsToU64 (spF + 0xb0#64) .full o1 ∗ Words96At (spF + 0xb60#64) scTail96 ∗
        ptsToUninit (spF + 0x610#64) 344 ∗
        ClonedVecParts m.Block o1 sd.localIdentityPublic ∗
        ClonedVecParts m.Block o2 sd.remoteIdentityPublic ∗
        ClonedVecParts m.Block o3 sd.rootKey ∗
        ((ptsToU64 (spF + 0x6a0#64) .full scW0 ∗ Words96At (spF + 0x6a8#64) scTail96) -∗
          OptProtoChainOwn m.Block (spF + 0x6a0#64) .full sd.senderChain) ∗
        ((ptsToU64 (spF + 0x658#64) .full 1#64 ∗ ptsToU64 (spF + 0x660#64) .full rcOut ∗
          ptsToU64 (spF + 0x668#64) .full 1#64) -∗
          VecProtoChainOwn m.Block (spF + 0x658#64) .full sd.receiverChains) ∗
        RustVecU8Own m.Block (spF + 0x1b8#64) .full sd.aliceBaseKey ∗
        RustVecU8Own m.Block (spF + 0x1d0#64) .full sd.pqRatchetState ∗
        OptPendingPreKeyOwn m.Block (spF + 0x250#64) .full sd.pendingPreKey ∗
        OptPendingKyberOwn m.Block (spF + 0x280#64) .full sd.pendingKyberPreKey ∗
        ptsToU32 (spF + 0x2a8#64) .full sd.remoteRegistrationId ∗
        ptsToU32 (spF + 0x2ac#64) .full sd.localRegistrationId ∗ PoolHeap pa sa ∗ Frame) post := by
  rcases hcl_bnd with ⟨_, _, _, _, _, _, hppk_bnd, hpkk_bnd, ha_max, hpq_max⟩
  rw [hppk_eq] at hppk_bnd; rw [hpkk_eq] at hpkk_bnd
  have hshim0 := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hdeps.runtime hdeps.rt
  have hlt63 := max_malloc_req_lt_pow63
  dsimp only [stage2Phys, stage2Slots, optPendingPreKeyClonePhysCost, optPendingPreKeyCloneSlotsCost,
    optPendingKyberClonePhysCost, optPendingKyberCloneSlotsCost, vecU8ClonePhysCost,
    vecU8CloneSlotsCost] at hpa hsa
  rw [hppk_eq, hpkk_eq] at hpa hsa
  simp only [hppk_ne, hpkk_ne, ha_ne, hpq_ne, ↓reduceIte] at hpa hsa
  split_seg (spF + 0x08#64) [8, 8, 4, 4, 8, 8, 8, 8]
  rw [hppk_eq, hpkk_eq]
  sep_rw [optPpk_some_peek m.Block (spF + 0x250#64) ppk]; sym_open_inv as ⟨pw0, hpw0⟩
  have hr4 : rb4 = { rb4 with
      sp := spF, x24 := sd.sessionVersion.zeroExtend 64,
      x25 := BitVec.ofNat 64 sd.localIdentityPublic.length, x26 := 1#64, x28 := rcOut } := by
    cases rb4; dsimp only at hsp hx24 hx25 hx26 hx28 ⊢; rw [hsp, hx24, hx25, hx26, hx28]
  refine reaches_with_b12Sub b12Win0200Atom 0x0200 0x210 hdeps.no_veneers hdeps.code_dec
    b12Win0200Atom_ok rfl fun hsub hven => ?_
  have _ := hsub; have _ := hsp_al; have _ := hstk
  have _ := hven b12Win0200Atom.id 0x238; have _ := hven b12Win0200Atom.id 0x244
  have _ := hven b12Win0200Atom.id 0x258; have _ := hven b12Win0200Atom.id 0x284
  have _ := hven b12Win0200Atom.id 0x290; have _ := hven b12Win0200Atom.id 0x2a4
  have _ := hven b12Win0200Atom.id 0x2b8; have _ := hven b12Win0200Atom.id 0x2c4
  have _ := hven b12Win0200Atom.id 0x2d8; have _ := hven b12Win0200Atom.id 0x300
  have _ := hven b12Win0200Atom.id 0x30c; have _ := hven b12Win0200Atom.id 0x320
  rw [hr4]; sym_steps 2; sym_branch hbr_p
  · exfalso; exact hpw0 (beq_iff_eq.mp hbr_p)
  · sep_rw [sepImp_mp_swap (ptsToU64 (spF + 592#64) .full pw0)
      (OptPendingPreKeyOwn m.Block (spF + 592#64) .full (some ppk))]
    sep_rw [optKyber_some_peek m.Block (spF + 0x280#64) pkk]; sym_open_inv as ⟨kw0, hkw0⟩
    sep_rw [optPpk_some_unpack m.Block (spF + 0x250#64) ppk]
    sym_open_inv as ⟨padOpt, padEnd, h250_48, hpadEnd, hpadOpt⟩
    sep_rw [unpack_rustVecU8_full m.Block (spF + 0x250#64) ppk.baseKey hppk_ne]
    sym_open_inv as ⟨bPpk, hbnd_p⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sym_steps 5; sym_branch hbr_p0
    · exfalso; exact hppk_ne ((ofNat64_eq_zero_iff (n := ppk.baseKey.length) (by omega)).mp hbr_p0)
    · sym_steps 1; sym_call (liftB12SymOk b12Win0200Atom 0x0200 hshim0)
      have hsP1 := simdV10To15Eq_step hsimd ‹CalleeSavedPreserved _ _›; sym_steps 2
      obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (pa := pa) (sa := sa) (by omega) hppk_bnd (by omega) (by omega)
      sym_call (liftB12SymOk b12Win0200Atom 0x0200 (hpool.alloc_std_ok pa sa))
      have hsP2 := simdV10To15Eq_step hsP1 ‹CalleeSavedPreserved _ _›; sym_branch hbr_oomP
      · simp only [beq_iff_eq] at hbr_oomP; simp only [hbr_oomP, ne_eq, not_true_eq_false, false_and]
        exact reaches_contradict_false (by sep_cancel)
      · let oPpk := rb_ret.x0; rw [ofNat64_toNat (by omega)]
        refine reaches_strip_alloc_pure (o := oPpk) (n := ppk.baseKey.length)
          (by sep_frame; exact Entails.rfl) fun hoPNe _ hoPBnd => ?_
        sym_steps 3; obtain ⟨_, _, _⟩ := memcpy_u8_pure hppk_bnd hoPBnd hbnd_p
        sym_call (liftB12SymOk b12Win0200Atom 0x0200 (hdeps.memcpy .full ppk.baseKey))
        have hsP3 := simdV10To15Eq_step hsP2 ‹CalleeSavedPreserved _ _›; sym_steps 4
        sym_branch hbr_k
        · exfalso; exact hkw0 (beq_iff_eq.mp hbr_k)
        · sep_rw [sepImp_mp_swap (ptsToU64 (spF + 640#64) .full kw0)
            (OptPendingKyberOwn m.Block (spF + 640#64) .full (some pkk))]
          sep_rw [sepImp_mp_swap (ptsToU64 (spF + 600#64) .full bPpk ∗
              ptsToU64 (spF + 608#64) .full (BitVec.ofNat 64 ppk.baseKey.length) ∗
              ptsTo bPpk .full ppk.baseKey)
            (RustVecU8Own m.Block (spF + 592#64) .full ppk.baseKey)]
          sep_rw [optPpk_some_pack m.Block (spF + 592#64) ppk h250_48 hpadEnd hpadOpt]
          sep_rw [clonedVecParts_nonempty (block := m.Block) (outBuf := oPpk) hppk_ne (by omega) hoPNe hoPBnd]
          have hreg_eq : (ptsToU32 (spF + 680#64) .full sd.remoteRegistrationId ∗
              ptsToU32 (spF + 684#64) .full sd.localRegistrationId) =
              ptsToU64 (spF + 680#64) .full (regIdsWord sd) := by
            simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
              ptsToU32_regIds_eq (spF + 0x2a8#64) sd
          sep_rw [Entails.of_eq hreg_eq]
          sep_rw [peek_rustVecU8_len m.Block (spF + 0x1b8#64) sd.aliceBaseKey]
          sep_rw [optKyber_some_unpack m.Block (spF + 0x280#64) pkk]
          sym_open_inv as ⟨padKyb, h280_32, hpadKyb⟩
          sep_rw [unpack_rustVecU8_full m.Block (spF + 0x280#64) pkk.ciphertext hpkk_ne]
          sym_open_inv as ⟨bKyb, hbnd_k⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
          let pa1 := pa - mallocPhysCost ppk.baseKey.length
          let sa1 := sa - mallocSlotsCost ppk.baseKey.length
          sym_steps 3; sym_branch hbr_k0
          · exfalso; exact hpkk_ne ((ofNat64_eq_zero_iff (n := pkk.ciphertext.length) (by omega)).mp hbr_k0)
          · sym_steps 1; sym_call (liftB12SymOk b12Win0200Atom 0x0200 hshim0)
            have hsK1 := simdV10To15Eq_step hsP3 ‹CalleeSavedPreserved _ _›; sym_steps 2
            obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (pa := pa1) (sa := sa1) (by omega) hpkk_bnd (by omega) (by omega)
            sym_call (liftB12SymOk b12Win0200Atom 0x0200 (hpool.alloc_std_ok pa1 sa1))
            have hsK2 := simdV10To15Eq_step hsK1 ‹CalleeSavedPreserved _ _›; sym_branch hbr_oomK
            · simp only [beq_iff_eq] at hbr_oomK; simp only [hbr_oomK, ne_eq, not_true_eq_false, false_and]
              exact reaches_contradict_false (by sep_cancel)
            · let oKyb := rb_ret.x0; rw [ofNat64_toNat (by omega)]
              refine reaches_strip_alloc_pure (o := oKyb) (n := pkk.ciphertext.length)
                (by sep_frame; exact Entails.rfl) fun hoKNe _ hoKBnd => ?_
              sym_steps 3; obtain ⟨_, _, _⟩ := memcpy_u8_pure hpkk_bnd hoKBnd hbnd_k
              sym_call (liftB12SymOk b12Win0200Atom 0x0200 (hdeps.memcpy .full pkk.ciphertext))
              have hsK3 := simdV10To15Eq_step hsK2 ‹CalleeSavedPreserved _ _›; sym_steps 2
              sym_branch hbr_a
              · exfalso; exact ha_ne ((ofNat64_eq_zero_iff (n := sd.aliceBaseKey.length) (by omega)).mp hbr_a)
              · sep_rw [sepImp_mp_swap (ptsToU64 (spF + 456#64) .full (BitVec.ofNat 64 sd.aliceBaseKey.length))
                  (RustVecU8Own m.Block (spF + 440#64) .full sd.aliceBaseKey)]
                sep_rw [sepImp_mp_swap (ptsToU64 (spF + 648#64) .full bKyb ∗
                    ptsToU64 (spF + 656#64) .full (BitVec.ofNat 64 pkk.ciphertext.length) ∗
                    ptsTo bKyb .full pkk.ciphertext)
                  (RustVecU8Own m.Block (spF + 640#64) .full pkk.ciphertext)]
                sep_rw [optKyber_some_pack m.Block (spF + 640#64) pkk h280_32 hpadKyb]
                sep_rw [clonedVecParts_nonempty (block := m.Block) (outBuf := oKyb) hpkk_ne (by omega) hoKNe hoKBnd]
                sep_rw [peek_rustVecU8_len m.Block (spF + 0x1d0#64) sd.pqRatchetState]
                sep_rw [unpack_rustVecU8_nonempty m.Block (spF + 0x1b8#64) sd.aliceBaseKey ha_ne]
                sym_open_inv as ⟨bAlice, hbnd_a⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
                let pa2 := pa1 - mallocPhysCost pkk.ciphertext.length
                let sa2 := sa1 - mallocSlotsCost pkk.ciphertext.length
                sym_steps 1; sym_call (liftB12SymOk b12Win0200Atom 0x0200 hshim0)
                have hcsA1 := ‹CalleeSavedPreserved _ _›; have hsA1 := simdV10To15Eq_step hsK3 hcsA1
                sym_steps 2
                obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (pa := pa2) (sa := sa2) (by omega) ha_max (by omega) (by omega)
                sym_call (liftB12SymOk b12Win0200Atom 0x0200 (hpool.alloc_std_ok pa2 sa2))
                have hcsA2 := ‹CalleeSavedPreserved _ _›; have hsA2 := simdV10To15Eq_step hsA1 hcsA2
                sym_branch hbr_oomA
                · simp only [beq_iff_eq] at hbr_oomA; simp only [hbr_oomA, ne_eq, not_true_eq_false, false_and]
                  exact reaches_contradict_false (by sep_cancel)
                · let oAlice := rb_ret.x0; rw [ofNat64_toNat (by omega)]
                  refine reaches_strip_alloc_pure (o := oAlice) (n := sd.aliceBaseKey.length)
                    (by sep_frame; exact Entails.rfl) fun hoANe _ hoABnd => ?_
                  sym_steps 3; obtain ⟨_, _, _⟩ := memcpy_u8_pure ha_max hoABnd hbnd_a
                  sym_call (liftB12SymOk b12Win0200Atom 0x0200 (hdeps.memcpy .full sd.aliceBaseKey))
                  have hcsA3 := ‹CalleeSavedPreserved _ _›; have hsA3 := simdV10To15Eq_step hsA2 hcsA3
                  sym_steps 2; sym_branch hbr_pq
                  · exfalso; exact hpq_ne ((ofNat64_eq_zero_iff (n := sd.pqRatchetState.length) (by omega)).mp hbr_pq)
                  · sep_rw [sepImp_mp_swap (ptsToU64 (spF + 480#64) .full (BitVec.ofNat 64 sd.pqRatchetState.length))
                      (RustVecU8Own m.Block (spF + 464#64) .full sd.pqRatchetState)]
                    sep_rw [sepImp_mp_swap (ptsToU64 (spF + 448#64) .full bAlice ∗ ptsTo bAlice .full sd.aliceBaseKey)
                      (RustVecU8Own m.Block (spF + 440#64) .full sd.aliceBaseKey)]
                    sep_rw [clonedVecParts_nonempty (block := m.Block) (outBuf := oAlice) ha_ne (by omega) hoANe hoABnd]
                    sep_rw [unpack_rustVecU8_nonempty m.Block (spF + 0x1d0#64) sd.pqRatchetState hpq_ne]
                    sym_open_inv as ⟨bPq, hbnd_pq⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
                    let pa3 := pa2 - mallocPhysCost sd.aliceBaseKey.length
                    let sa3 := sa2 - mallocSlotsCost sd.aliceBaseKey.length
                    sym_steps 6; sym_call (liftB12SymOk b12Win0200Atom 0x0200 hshim0)
                    have hcsQ1 := ‹CalleeSavedPreserved _ _›; have hsQ1 := simdV10To15Eq_step hsA3 hcsQ1
                    sym_steps 2
                    obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (pa := pa3) (sa := sa3) (by omega) hpq_max (by omega) (by omega)
                    sym_call (liftB12SymOk b12Win0200Atom 0x0200 (hpool.alloc_std_ok pa3 sa3))
                    have hcsQ2 := ‹CalleeSavedPreserved _ _›; have hsQ2 := simdV10To15Eq_step hsQ1 hcsQ2
                    sym_branch hbr_oomQ
                    · simp only [beq_iff_eq] at hbr_oomQ; simp only [hbr_oomQ, ne_eq, not_true_eq_false, false_and]
                      exact reaches_contradict_false (by sep_cancel)
                    · let oPq := rb_ret.x0; rw [ofNat64_toNat (by omega)]
                      refine reaches_strip_alloc_pure (o := oPq) (n := sd.pqRatchetState.length)
                        (by sep_frame; exact Entails.rfl) fun hoQNe _ hoQBnd => ?_
                      sym_steps 3; obtain ⟨_, _, _⟩ := memcpy_u8_pure hpq_max hoQBnd hbnd_pq
                      sym_call (liftB12SymOk b12Win0200Atom 0x0200 (hdeps.memcpy .full sd.pqRatchetState))
                      have hcsQ3 := ‹CalleeSavedPreserved _ _›; have hsQ3 := simdV10To15Eq_step hsQ2 hcsQ3
                      sym_steps 6; sym_bind_regs rAsm
                      sep_rw [sepImp_mp_swap (ptsToU64 (spF + 472#64) .full bPq ∗ ptsTo bPq .full sd.pqRatchetState)
                        (RustVecU8Own m.Block (spF + 464#64) .full sd.pqRatchetState)]
                      sep_rw [clonedVecParts_nonempty (block := m.Block) (outBuf := oPq) hpq_ne (by omega) hoQNe hoQBnd]
                      split_seg (spF + 0x610#64)
                        [8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8, 16,16,16,16,16,16, 8,8,8,4,4,8,4,4,8,8,8,4,4,4,4,8]
                      refine reaches_materialize_uninit (spF + 0x734#64) 4 (by sep_frame; exact Entails.rfl)
                        fun padPpkDst hpPpkDst =>
                        reaches_materialize_uninit (spF + 0x754#64) 4 (by sep_frame; exact Entails.rfl)
                          fun padKybDst hpKybDst => ?_
                      have hd8_asm : rAsm.simd.v8.truncate 64 = regIdsWord sd := by
                        dsimp only [rAsm]
                        rw [hcsQ3.d8_eq]; dsimp only; rw [hcsQ2.d8_eq]; dsimp only; rw [hcsQ1.d8_eq]
                        dsimp only; rw [hcsA3.d8_eq]; dsimp only; rw [hcsA2.d8_eq]; dsimp only
                        rw [hcsA1.d8_eq]; exact zext128_trunc64 _
                      have hx24_asm : rAsm.x24 = sd.sessionVersion.zeroExtend 64 := by
                        dsimp only [rAsm]; apply BitVec.eq_of_getLsbD_eq; intro i hi
                        by_cases h32 : i < 32 <;> simp [h32]
                      have hx23_asm : rAsm.x23.truncate 32 = ppkIdVal ppk.preKeyId padOpt := by
                        dsimp only [rAsm]; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
                      dsimp only [Words96At]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
                      sym_steps 53; sym_bind_regs rc1
                      have hz_or : ∀ w : BitVec 32,
                          BitVec.zeroExtend 64 (BitVec.truncate 32
                            (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
                              BitVec.zeroExtend 64 (BitVec.truncate 32
                                (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
                                  BitVec.zeroExtend 64 w)))) =
                          BitVec.zeroExtend 64 w := by
                        intro w; apply BitVec.eq_of_getLsbD_eq; intro i hi
                        by_cases h32 : i < 32 <;> simp [h32]
                      have ht32 : ∀ w : BitVec 32,
                          BitVec.truncate 32 (BitVec.zeroExtend 64 w) = w := by
                        intro w; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
                      have hrc1_x8 : rc1.x8 = msgVer32.zeroExtend 64 := by
                        dsimp only [rc1]; rw [hver_eq]
                        have hnz : msgVer32 ≠ 0#32 := by rw [← hver_eq]; exact hver_nz
                        have hz0 : BitVec.truncate 32
                            (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
                              BitVec.zeroExtend 64 (BitVec.truncate 32
                                (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
                                  BitVec.zeroExtend 64 msgVer32))) = msgVer32 := by
                          apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
                        rw [hz0, show BitVec.truncate 32 (0#64 : BitVec 64) = 0#32 from rfl]
                        simp only [beq_iff_eq, hnz, ↓reduceIte, ht32]
                      have hrc1_rw : rc1 = { rc1 with x8 := msgVer32.zeroExtend 64 } := by
                        rw [← hrc1_x8]
                      rw [hrc1_rw]; sym_steps 11
                      simp only [hz_or]
                      try rw [hd8_asm]
                      sym_branch _hbr_ver
                      · exit_b12_sub pl ctx 0x698#64; sym_bind_regs rbOut
                        have hp_end : pa3 - mallocPhysCost sd.pqRatchetState.length = pa - stage2Phys sd := by
                          dsimp only [pa3, pa2, pa1, stage2Phys, optPendingPreKeyClonePhysCost,
                            optPendingKyberClonePhysCost, vecU8ClonePhysCost]
                          rw [hppk_eq, hpkk_eq]; simp only [hppk_ne, hpkk_ne, ha_ne, hpq_ne, ↓reduceIte]; omega
                        have hs_end : sa3 - mallocSlotsCost sd.pqRatchetState.length = sa - stage2Slots sd := by
                          dsimp only [sa3, sa2, sa1, stage2Slots, optPendingPreKeyCloneSlotsCost,
                            optPendingKyberCloneSlotsCost, vecU8CloneSlotsCost]
                          rw [hppk_eq, hpkk_eq]; simp only [hppk_ne, hpkk_ne, ha_ne, hpq_ne, ↓reduceIte]; omega
                        rw [hp_end, hs_end, ← ptsToU32_regIds_eq (spF + 0x2a8#64) sd]
                        refine reaches_apply_sub
                          (dec_pack_cloned_ss m.Block (spF + 0x610#64) sd ppk pkk o1 o2 o3 oAlice oPq oPpk oKyb
                            scW0 rcOut scTail96 padOpt padPpkDst padKybDst h610_bnd hppk_eq hpkk_eq hpPpkDst hpadOpt hpKybDst)
                          (by dsimp only [Words96At, ptsToU32, ptsToU64, ptsToU128]
                              simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
                        refine dec_forget_stage2_spills (spF := spF) rfl rfl rfl hsc96
                          (by dsimp only [Words96At, ptsToU128]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
                              sep_frame; exact Entails.rfl) ?_
                        rw [← hppk_eq, ← hpkk_eq]
                        exact Reaches.mono_pre (by sep_cancel)
                          (hk rbOut rfl (simdV10To15Eq_upd hsQ3))

/-! ## 5. Drop Clone & Remote Identity Key (`+0x194c → +0x1fe4`) -/

private theorem b12_drop_clone_and_rik_194c {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (hdeps : Bug12DecryptDeps onExit pl ctx m)
    (hrem_ik : ∀ sretPtr selfPtr dq sd0,
      AbiCallOk onExit (pl.symAddr sessionStateRemoteIkSym) ctx
        (sessionStateRemoteIkSpec m.Block sretPtr selfPtr dq sd0 synProtocolOps.callStack))
    {rb0 rb : MachineRegs} {spF : BitVec 64} {rem pa sa : Nat}
    {sretPtr smPtr remotePtr localPtr sessPtr idPtr : BitVec 64} {msgVer32 : BitVec 32}
    {sd sdAfter : ProtoSessionData} {pt : List (BitVec 8)} {remoteIk : IdentityKey}
    {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : spF.toNat % 16 = 0) (hf_bnd : spF.toNat + 3856 ≤ 2 ^ 64)
    (hrem : max (160 + m.freeStackNeed) synProtocolOps.callStack ≤ rem)
    (hrik_ne : ¬ sd.remoteIdentityPublic.isEmpty)
    (hrik_dec : decodeIdentityKey sd.remoteIdentityPublic = .ok remoteIk)
    (hrik_63 : sd.remoteIdentityPublic.length < 2 ^ 63)
    (hsp : rb.sp = spF) (hx28 : rb.x28 = spF + 0xc0#64)
    (hsimd : SimdV10To15Eq rb0 rb)
    (hk : ∀ rOut : MachineRegs, rOut.sp = spF → rOut.x0 = idPtr →
      rOut.x8 = pl.atomAddr identityStoreVtAtom.id → rOut.x19 = spF + 0x2c8#64 →
      rOut.x22 = spF + 0x2b4#64 → rOut.x27 = sretPtr → rOut.x28 = spF + 0xc0#64 →
      SimdV10To15Eq rb0 rOut →
      Reaches onExit (pl.atomAddr bug12DecryptSignalAtom.id + 0x1fe4#64)
        (ctx ∗ regsOwn rOut ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗
          ptsToUninit spF 0xc0 ∗ DecArgSlots spF pl smPtr remotePtr localPtr sessPtr idPtr ∗
          RustVecVecU8Own m.Block (spF + 0x140#64) .full [] ∗
          SessionStructureOwn m.Block (spF + 0x158#64) .full sd ∗
          RustVecU8Own m.Block (spF + 0x2b0#64) .full pt ∗
          IdentityKeyAt (spF + 0x2c8#64) .full remoteIk ∗
          ptsToUninit (spF + 0x2e8#64) 0x18 ∗ DecWakerCtx spF pl ∗ ptsToUninit (spF + 0x318#64) 8 ∗
          ptsToUninit (spF + 0x320#64) 0xb80 ∗ DecSavedRegs (spF + 0xea0#64) rb0 ∗
          m.Heap pa sa ∗ Frame) post) :
    Reaches onExit (pl.atomAddr bug12DecryptSignalAtom.id + 0x194c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗
        DecSpillSlots spF sretPtr localPtr smPtr msgVer32 ∗
        DecArgSlots spF pl smPtr remotePtr localPtr sessPtr idPtr ∗
        RustVecVecU8Own m.Block (spF + 0x140#64) .full [] ∗
        SessionStructureOwn m.Block (spF + 0x158#64) .full sd ∗
        ptsToUninit (spF + 0x2b0#64) 0x50 ∗ DecWakerCtx spF pl ∗ ptsToUninit (spF + 0x318#64) 8 ∗
        ptsToUninit (spF + 0x320#64) 0x1b0 ∗ PollReadyVecResultOwn m.Block (spF + 0x4d0#64) (some pt) ∗
        ptsToUninit (spF + 0x500#64) 0xd0 ∗ DecClosureEnv spF smPtr remotePtr ∗
        DecSpeVecOwn m.Block spF false ∗
        SessionStructureOwn m.Block (spF + 0x610#64) .full sdAfter ∗
        ptsToUninit (spF + 0x768#64) 0x738 ∗
        DecSavedRegs (spF + 0xea0#64) rb0 ∗ m.Heap pa sa ∗ Frame) post := by
  have _ : 160 + m.freeStackNeed ≤ rem := by omega
  have _ : synProtocolOps.callStack ≤ rem := by omega
  have _ := hsp_al
  have hdrop_deps : DropDeps onExit pl ctx m.Heap m.Block m.freeStackNeed :=
    ⟨hdeps.no_veneers, fun ptr req pa' sa' =>
      dealloc_no_refund_in_rt_ctx m ptr req pa' sa' hdeps.runtime hdeps.rt hdeps.m_ctx⟩
  dsimp only [DecSpillSlots]
  refine reaches_with_b12Sub b12Win194cAtom 0x194c 0x000 hdeps.no_veneers hdeps.code_dec
    b12Win194cAtom_ok rfl fun hsub hven => ?_
  have _ := hsub; have _ := hven b12Win194cAtom.id 0x0c
  have hr0 : rb = { rb with sp := spF, x28 := spF + 0xc0#64 } := by
    cases rb; dsimp only at hsp hx28 ⊢; rw [hsp, hx28]
  rw [hr0]; sym_steps 3
  have hdrop_ss_610 := drop_glue_session_structure_code_ok m (spF + 0x610#64) sdAfter pa sa
    hdrop_deps hdeps.code_drop_ss hdeps.code_drop_ch
  rw [← hdeps.addr_drop_ss] at hdrop_ss_610
  sym_call (liftB12AtomOk b12Win194cAtom 0x194c hdrop_ss_610)
  have hs1 := simdV10To15Eq_step hsimd ‹CalleeSavedPreserved _ _›
  sym_steps 1; exit_b12_sub pl ctx 0x1e8c#64; sym_bind_regs r1e8c
  refine reaches_forget_decSpillSlots spF sretPtr localPtr smPtr msgVer32
    (by dsimp only [DecSpillSlots]; sep_frame; exact Entails.rfl)
    (reaches_forget_decClosureEnv spF smPtr remotePtr (by sep_frame; exact Entails.rfl) ?_)
  merge_seg (spF + 0x500#64) [0xd0, 0x28]
  merge_seg (spF + 0x610#64) [344, 0x738]
  dsimp only [DecSpeVecOwn]
  refine reaches_with_b12Sub b12Win1e8cAtom 0x1e8c 0x000 hdeps.no_veneers hdeps.code_dec
    b12Win1e8cAtom_ok rfl fun hsubS _ => ?_
  have _ := hsubS
  sym_steps 2; sym_branch _hlen0; sym_steps 1; sym_branch _hcap0
  exit_b12_sub pl ctx 0x1f50#64; sym_bind_regs r1f50
  refine reaches_forget_u64 (spF + 0x5f8#64) 0#64 (by sep_frame; exact Entails.rfl)
    (reaches_forget_u64 (spF + 0x600#64) 8#64 (by sep_frame; exact Entails.rfl)
      (reaches_forget_u64 (spF + 0x608#64) 0#64 (by sep_frame; exact Entails.rfl) ?_))
  merge_seg (spF + 0x500#64) [0xf8, 8, 8, 8]
  unfold PollReadyVecResultOwn; dsimp only; sym_open_inv as ⟨tail16, _, htail16⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [reloc_vecU8 m.Block .full pt (spF + 0x4d8#64) (spF + 0x2b0#64) (by bv_omega)]
  sym_open_inv as ⟨bsPt24, hbsPt24⟩
  have hpt_sp := split_ptsTo_24_u32_u128_u32 (spF + 0x4d8#64) hbsPt24
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpt_sp
  split_seg (spF + 0x320#64) [0x190, 16, 4, 12]
  split_seg (spF + 0x2b0#64) [4, 16, 4, 32, 0x18]
  split_seg (spF + 0x610#64) [56, 0x678, 16, 16, 0x1c0]
  rw [hpt_sp]
  refine reaches_with_b12Sub b12Win1e8cAtom 0x1e8c 0x0c4 hdeps.no_veneers hdeps.code_dec
    b12Win1e8cAtom_ok rfl fun hsubE _ => ?_
  have _ := hsubE; sym_steps 7; sym_branch _hneg2; exit_b12_sub pl ctx 0x1f70#64
  sep_rw [sessionStructure_peek_cap (block := m.Block) (spF + 0x158#64) sd]
  sym_open_inv as ⟨ssCap, ssRest, hss63⟩
  refine reaches_with_b12Sub b12Win1f70Atom 0x1f70 0x000 hdeps.no_veneers hdeps.code_dec
    b12Win1f70Atom_ok rfl fun hsubF hvenF => ?_
  have _ := hsubF; have _ := hvenF b12Win1f70Atom.id 0x30
  sym_steps 9; sym_branch hss_neg1
  · exact False.elim (ss_cap_ne_neg1 hss63 (beq_iff_eq.mp hss_neg1))
  · sep_rw [sepImp_mp_swap (ptsToU64 (spF + 0x158#64) .full (BitVec.ofNat 64 ssCap) ∗ ssRest)
      (SessionStructureOwn m.Block (spF + 0x158#64) .full sd)]
    sym_steps 2; rw [show spF + BitVec.ofNat 64 (192 + 152) = spF + 0x158#64 by bv_omega]
    sym_call (liftB12SymOk b12Win1f70Atom 0x1f70
      (hrem_ik (spF + 0x610#64) (spF + 0x158#64) .full sd))
    have hs4 := simdV10To15Eq_step (simdV10To15Eq_upd (simdV10To15Eq_upd hs1))
      ‹CalleeSavedPreserved _ _›
    rw [hrik_dec]
    dsimp only [LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.RemoteIkResultOwn, Except.map]
    sym_open_inv as ⟨pad22, _, hpad22⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    dsimp only [IdentityKeyAt, PublicKeyAt, List.Vector.toList]; sym_open_inv as ⟨_⟩
    rw [dec_rik_split_128 (spF + 0x612#64) remoteIk]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [decArgSlots_u64 spF pl smPtr remotePtr localPtr sessPtr idPtr]
    sep_rw [Entails.of_eq (ptsToU64_pair_eq (spF + 0x128#64) idPtr (pl.atomAddr identityStoreVtAtom.id))]
    sym_steps 2; sym_branch _htag; sym_steps 6; sym_branch _hzero; sym_steps 6
    exit_b12_sub pl ctx 0x1fe4#64; sym_bind_regs rOut
    rw [← ptsToU64_pair_eq (spF + 0x128#64)]
    refine reaches_apply_sub (Entails.of_eq (decArgSlots_u64 spF pl smPtr remotePtr localPtr sessPtr idPtr).symm)
      (by dsimp only [ptsToU64]; simp only [sepConj_assoc]; sep_frame; exact Entails.rfl) ?_
    rw [← ptsToU128_pair_eq (spF + 0x2c8#64)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_apply_sub (dec_rik_pack_128 (spF + 0x2c8#64) remoteIk (by bv_omega))
      (by dsimp only [ptsToU128]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
      (reaches_apply_sub (Entails.trans (sepConj_mono_left _ (dec_pt24_pack (spF + 0x2b0#64) hbsPt24))
          (sepImp_mp_swap (ptsTo (spF + 0x2b0#64) .full bsPt24)
            (RustVecU8Own m.Block (spF + 0x2b0#64) .full pt)))
        (by dsimp only [ptsToU32, ptsToU128]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_)
    refine dec_rik_forget_320 (spF := spF) (bsPt24 := bsPt24) (remoteIk := remoteIk) htail16 hpad22
      (by sep_frame; exact Entails.rfl) ?_
    exact Reaches.mono_pre (by sep_perm)
      (hk rOut rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hs4))

/-! ## 6. Top-Level `bug12_decrypt_signal_happy_ok` -/

/-- Single-path happy-path AAPCS64 contract for clean `libsignal_cli_ratchet::decrypt_signal`
(`bug12DecryptSignalAtom`) over `mkSynHops evalTry (fun sd _ => sd)`, parameterized by a happy-path
`try_decrypt_with_state<Coins>` contract (`synTryDecryptHappySpec`) and narrow `Bug12DecryptDeps`. -/
theorem bug12_decrypt_signal_happy_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hpool : Bug12SmallPool onExit pl ctx m)
    (F : ShaCompress) (K : MlKem)
    (evalTry : ProtoSessionData → SignalMessage → List (BitVec 8) → BitVec 8 →
      List (BitVec 8) → BitVec 8 → List (BitVec 8) →
      HrmEval (List (BitVec 8) × ProtoSessionData × IdentityKey))
    (abortEnv : SepProp) {abortPre : SepProp}
    (sretPtr smPtr remotePtr localPtr sessPtr idPtr nextPtr : BitVec 64)
    (dqSm dqR dqL dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSess : DirChanges) (tape : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hdeps : Bug12DecryptDeps onExit pl ctx m)
    (hmaxLogOff : ctx ⊢ MaxLogOffCtx pl)
    (hrem_ik : ∀ sretP selfP dq sd0,
      AbiCallOk onExit (pl.symAddr sessionStateRemoteIkSym) ctx
        (sessionStateRemoteIkSpec m.Block sretP selfP dq sd0 synProtocolOps.callStack))
    {popsHs : CliProtocolModelOps}
    (hs : CliExtStoresSpqr onExit pl ctx m F K popsHs cliStoresSpqrOps abortPre)
    (hrik : ∀ sd sm0 rNm rDv lNm lDv tp pt sd' rik,
      evalTry sd sm0 rNm rDv lNm lDv tp = .ok (pt, sd', rik) →
      sd'.remoteIdentityPublic = sd.remoteIdentityPublic ∧
      decodeIdentityKey sd.remoteIdentityPublic = .ok rik)
    (htry : ∀ sretP stateP senderP receiverP smP nextP dS dR dSm dTp sd0 sdAfter sm0 smA
        sNm sDv32 sDv rNm rDv32 rDv tp pt rik pA sA,
      sDv32.truncate 8 = sDv → rDv32.truncate 8 = rDv →
      evalTry sd0 sm0 sNm sDv rNm rDv tp = .ok (pt, sdAfter, rik) →
      AbiCallOk onExit (pl.atomAddr bug12TryDecryptAtom.id) ctx
        (synTryDecryptHappySpec m synProtocolOps sretP stateP senderP receiverP smP nextP
          dS dR dSm dTp sd0 sdAfter sm0 smA sNm sDv32 rNm rDv32 tp pt pA sA))
    (hstack : ratchetStack m.mallocStackNeed m.freeStackNeed synProtocolOps cliStoresSpqrOps ≤
      synHrmStack := by omega) :
    AbiCallOk onExit (pl.symAddr ratchetDecryptSignalSym) ctx
      (ratchetDecryptSignalSpec m (mkSynHops evalTry (fun sd _ => sd)) abortEnv
        sretPtr smPtr remotePtr localPtr sessPtr idPtr nextPtr
        dqSm dqR dqL dqFs dqTape entries sm smAddrs rName rDev lName lDev
        chIdOwn chIdPeers chSess tape physAvail slotsAvail) := by
  have hseq : cliStoresSpqrOps =
      { cliStoresSpqrOps with otrPqrValid := cliStoresSpqrOps.otrPqrValid } := rfl
  refine decrypt_signal_happy_driver_ok (otrPqrValid := cliStoresSpqrOps.otrPqrValid)
    m F K evalTry (fun sd _ => sd) abortEnv
    sretPtr smPtr remotePtr localPtr sessPtr idPtr nextPtr dqSm dqR dqL dqFs dqTape entries
    sm smAddrs rName rDev lName lDev chIdOwn chIdPeers chSess tape physAvail slotsAvail
    hdeps.toCore (hseq ▸ hs) hstack ?_
  intro rb0 r13c prevCap paL saL prevBuf wOpt0 bs336 sd pt sdAfter remoteIk sc rc ppk pkk Out
    hsp0 hf_le hspF_al hf_bnd hsm_ne hsm_al hrem_ne hrem_al hloc_ne hloc_al hrName_le hr_sid hl_sid
    hsm_ser8 hsm_ser58 hsm_pq hsm_ct_max hsm_ct_ser hsm_addrs hpa_in hsa_in hpaL hsaL
    hpv_lt hpv_24 hpv_ne hpv_al hpv_bnd hl336 hwOpt hsv_nz hsv_eq hloc33 hrem33 hrk32 halice33 hpq_ne
    hsc_eq hrc_eq hppk_eq hppk_ne hpkk_eq hpkk_ne hcl_bnd hcl_phys hcl_slots htry_eq htry_dom
    q_sp q_20 q_21 q_23 q_25 q_27 hsD hcont
  let rem := synHrmStack - 3856
  let spF := rb0.sp - 3856#64
  have hstkS := ratchet_stack_split m synProtocolOps cliStoresSpqrOps synHrmStack hstack
  obtain ⟨_, hrik_dec⟩ := hrik sd sm rName rDev lName lDev tape pt sdAfter remoteIk htry_eq
  have hrik_ne : ¬ sd.remoteIdentityPublic.isEmpty := by
    cases h : sd.remoteIdentityPublic with | nil => simp [h] at hrem33 | cons _ _ => simp
  have hrik_63 : sd.remoteIdentityPublic.length < 2 ^ 63 := by rw [hrem33]; decide
  refine Reaches.mono_pre (by dsimp only [spF]; sep_perm)
    (dec_happy_loaded_013c m hdeps (rb0 := rb0) (rb := r13c) (spF := spF) (rem := rem)
      (prevCap := prevCap) (sretPtr := sretPtr) (smPtr := smPtr) (remotePtr := remotePtr)
      (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr) (prevBuf := prevBuf)
      (wOpt0 := wOpt0) (dqSm := dqSm) (sm := sm) (smAddrs := smAddrs) (bs336 := bs336) (sd := sd)
      (Frame := ptsToUninit sretPtr 48 ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        CliAddressOwn m.Block localPtr dqL lName lDev ∗
        DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ openatCap ∗
        fsEntries dqFs entries ∗ m.Heap paL saL)
      hspF_al hf_bnd (by have := hstkS.2.2.2.1; omega) hsm_ne hpv_lt hpv_24 hpv_ne hpv_al hpv_bnd hl336 hwOpt
      q_sp q_20 q_21 q_23 q_25 q_27 hsD fun r0200 s_sp s_20 hs200 => ?_)
  rcases hpool with ⟨PoolHeap, hpFor⟩
  let paP := paL - SMALL_POOL_ENTRY_PHYS
  let saP := saL - SMALL_POOL_ENTRY_SLOTS
  have hbudL := ratchet_budget_split synProtocolOps cliStoresSpqrOps sm.serialized.length
    sm.ciphertext.length physAvail slotsAvail paL saL hsm_ct_ser hpa_in hsa_in hpaL hsaL
  have hpaL_ge := hbudL.2.2.1
  have hsaL_ge := hbudL.2.2.2.1
  have hpaOrig_le := hbudL.2.2.2.2.1
  have hsaOrig_le := hbudL.2.2.2.2.2
  have hpaP_eq : paL = paP + SMALL_POOL_ENTRY_PHYS := by omega
  have hsaP_eq : saL = saP + SMALL_POOL_ENTRY_SLOTS := by omega
  rw [hpaP_eq, hsaP_eq]
  refine reaches_apply_sub (hpFor.enter paP saP) (by sep_frame; exact Entails.rfl) ?_
  have hcl_sum_p : stage1aPhys sd + stage1bPhys sd + stage2Phys sd = amortizedSessionClonePhysCost sd := by
    dsimp only [stage1aPhys, stage1bPhys, stage2Phys, amortizedSessionClonePhysCost]; omega
  have hcl_sum_s : stage1aSlots sd + stage1bSlots sd + stage2Slots sd = amortizedSessionCloneSlotsCost sd := by
    dsimp only [stage1aSlots, stage1bSlots, stage2Slots, amortizedSessionCloneSlotsCost]; omega
  dsimp only [DecSpillSlots]
  split_seg spF [8, 0x38, 8, 8, 4, 4]
  split_seg (spF + 0x60#64) [8, 0x10]
  split_seg (spF + 0x80#64) [8, 0x10]
  split_seg (spF + 0xa8#64) [8, 8, 8]
  split_seg (spF + 0x610#64) [344, 0x3f8, 96, 0x100, 104, 0x178]
  conv in (SessionStructureOwn m.Block (spF + 0x158#64) .full sd) => unfold SessionStructureOwn
  sym_open_inv as ⟨hss_bnd⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine Reaches.mono_pre (by sep_perm)
    (dec_happy_clone_stage1a m hpFor hdeps rb0 r0200 spF rem paP saP sd _ _
      hspF_al hstkS.2.2.2.2.1 (by omega) (by omega) (by omega) hcl_bnd.1 hcl_bnd.2.1 hcl_bnd.2.2.1
      (by omega) (by omega) s_sp s_20 hs200 fun rb3 o1 o2 o3 b3_sp b3_20 b3_24 b3_25 b3_21 b3_22 b3_23 b3_26 hs3 => ?_)
  refine Reaches.mono_pre (by sep_perm)
    (dec_happy_clone_stage1b m hpFor hdeps rb0 rb3 spF o1 o2 rem (paP - stage1aPhys sd) (saP - stage1aSlots sd)
      sd sc rc _ _ hspF_al hstkS.2.2.2.2.1 (by dsimp only [spF]; bv_omega) (by dsimp only [spF]; bv_omega)
      (by dsimp only [spF]; bv_omega) hsc_eq hrc_eq hcl_bnd (by omega) (by omega)
      b3_sp b3_20 b3_24 b3_25 b3_21 b3_22 b3_23 b3_26 hs3
      fun rb4 scW0 rcOut scTail96 hsc96 b4_sp b4_24 b4_25 b4_26 b4_28 hs4 => ?_)
  refine Reaches.mono_pre (by sep_perm)
    (dec_happy_clone_stage2 m hpFor hdeps rb0 rb4 spF o1 o2 o3 scW0 rcOut
      (sm.messageVersion.zeroExtend 32) scTail96 rem (paP - stage1aPhys sd - stage1bPhys sd)
      (saP - stage1aSlots sd - stage1bSlots sd) sd ppk pkk _ _
      hspF_al hstkS.2.2.2.2.1 (by dsimp only [spF]; bv_omega) hcl_bnd hsv_nz hsv_eq
      hppk_eq hppk_ne hpkk_eq hpkk_ne (by omega) hpq_ne (by simp [hrc_eq]) hsc96
      (by omega) (by omega) b4_sp b4_24 b4_25 b4_26 b4_28 hs4 fun r0698 o_sp hs0698 => ?_)
  let paAfterCl := paP - stage1aPhys sd - stage1bPhys sd - stage2Phys sd
  let saAfterCl := saP - stage1aSlots sd - stage1bSlots sd - stage2Slots sd
  refine reaches_apply_sub (hpFor.exit paAfterCl saAfterCl) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (dec_repack_ss m.Block spF sd hss_bnd) (by sep_frame; exact Entails.rfl) ?_
  merge_seg spF [8, 0x50]
  merge_seg (spF + 0x60#64) [8, 0x10]
  merge_seg (spF + 0x80#64) [8, 0x10]
  merge_seg (spF + 0xa8#64) [16, 8]
  merge_seg (spF + 0x768#64) [0x3f8, 96, 0x100, 104, 0x178]
  have hs4d0_ne : spF + 0x4d0#64 ≠ 0#64 := by dsimp only [spF]; bv_omega
  have hs4d0_al : (spF + 0x4d0#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have hs4d0_48 : (spF + 0x4d0#64).toNat + 48 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hs610_ne : spF + 0x610#64 ≠ 0#64 := by dsimp only [spF]; bv_omega
  have hs610_al : (spF + 0x610#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have _ : tryDecryptStackNeed m synProtocolOps ≤ rem := hstkS.2.1
  have _ : tryDecryptPhysCost synProtocolOps sm.ciphertext.length ≤ paAfterCl := by omega
  have _ : tryDecryptSlotsCost synProtocolOps sm.ciphertext.length ≤ saAfterCl := by omega
  have _ : sd.localIdentityPublic.length < 2 ^ 63 := by omega
  have _ : sd.remoteIdentityPublic.length < 2 ^ 63 := by omega
  have _ : rName.length < 2 ^ 30 := by omega
  refine reaches_apply_sub
    (Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right ctx hmaxLogOff))
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [MaxLogOffCtx]
  split_seg (spF + 0x320#64) [0x1b0, 48, 0xd0]
  sep_rw [cliAddressOwn_as_protocolAddr m.Block remotePtr dqR rName rDev]
  sym_open_inv as ⟨rDev32, hrDev32⟩
  sep_rw [cliAddressOwn_as_protocolAddr m.Block localPtr dqL lName lDev]
  sym_open_inv as ⟨lDev32, hlDev32⟩
  dsimp only [DecClosureEnv]
  refine reaches_with_b12Sub b12Win0690Atom 0x0690 0x008 hdeps.no_veneers hdeps.code_dec
    b12Win0690Atom_ok rfl fun hsubT hvenT => ?_
  have _ := hsubT; have _ := hvenT b12Win0690Atom.id 0x24
  have hr698 : r0698 = { r0698 with sp := spF } := by cases r0698; dsimp only at o_sp ⊢; rw [o_sp]
  rw [hr698]; sym_steps 7
  sym_call (liftB12AtomOk b12Win0690Atom 0x0690
    (htry (spF + 0x4d0#64) (spF + 0x610#64) remotePtr localPtr smPtr nextPtr dqR dqL dqSm dqTape
      sd sdAfter sm smAddrs rName rDev32 rDev lName lDev32 lDev tape pt remoteIk paAfterCl saAfterCl
      hrDev32 hlDev32 htry_eq))
  have hsAfterTry := simdV10To15Eq_step (simdV10To15Eq_upd hs0698) ‹CalleeSavedPreserved _ _›
  sym_open_inv as ⟨pa1, sa1, np', tp', hpa1, hsa1⟩
  sep_rw [sepImp_mp_swap (ProtocolAddressOwn m.Block remotePtr dqR rName rDev32)
    (CliAddressOwn m.Block remotePtr dqR rName rDev)]
  sep_rw [sepImp_mp_swap (ProtocolAddressOwn m.Block localPtr dqL lName lDev32)
    (CliAddressOwn m.Block localPtr dqL lName lDev)]
  sep_rw [cliAddressOwn_as_ref m.Block remotePtr dqR rName rDev]
  sep_rw [peek_pollReadyVec_some m.Block (spF + 0x4d0#64) pt]
  rw [← shiftAtomPl_symAddr_apply (pl := pl) (parentId := bug12DecryptSignalAtom.id)
      (subId := b12Win0690Atom.id) (startOff := 0x0690) (sym := maxLogLevelFilterSym)]
  dsimp only [maxLogLevelFilterSym]; sym_steps 3; sym_branch _hne2; sym_steps 3; sym_branch _hlog_lo
  exit_b12_sub pl ctx 0x194c#64; sym_bind_regs r194c
  sep_rw [sepImp_mp_swap (ptsToU64 (spF + 0x4d0#64) .full resultOkNeg2Word)
    (PollReadyVecResultOwn m.Block (spF + 0x4d0#64) (some pt))]
  (apply reaches_clean_ctx ctx; (case h => infer_instance); (case hdup => sep_cancel))
  exact Reaches.mono_pre (by dsimp only [DecSpillSlots, DecClosureEnv, spF]; sep_perm)
    (b12_drop_clone_and_rik_194c m hdeps hrem_ik (rb0 := rb0) (rb := r194c) (spF := spF)
      (rem := rem) (pa := pa1) (sa := sa1) (sretPtr := sretPtr) (smPtr := smPtr)
      (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr)
      (msgVer32 := sm.messageVersion.zeroExtend 32) (sd := sd) (sdAfter := sdAfter) (pt := pt)
      (remoteIk := remoteIk)
      (Frame := CliAddressRef m.Block remotePtr dqR rName rDev ∗
        (CliAddressRef m.Block remotePtr dqR rName rDev -∗ CliAddressOwn m.Block remotePtr dqR rName rDev) ∗
        SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
        CliAddressOwn m.Block localPtr dqL lName lDev ∗
        DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗ openatCap ∗ fsEntries dqFs entries)
      hspF_al hf_bnd hstkS.2.2.2.2.2 hrik_ne hrik_dec hrik_63 rfl rfl (simdV10To15Eq_upd hsAfterTry)
      fun r1fe4 s_sp s_0 s_8 s_19 s_22 s_27 s_28 hs1fe4 =>
        Reaches.mono_pre (by dsimp only [spF]; sep_perm)
          (hcont r1fe4 pa1 sa1 np' tp' (by omega) (by omega)
            (Nat.le_trans hpaOrig_le (by omega)) (Nat.le_trans hsaOrig_le (by omega))
            s_sp s_0 s_8 s_19 s_22 s_27 s_28 hs1fe4))

end Stages

end BugInjection.Proofs.Computational.SynRatchet.Bug12DecryptSignal
