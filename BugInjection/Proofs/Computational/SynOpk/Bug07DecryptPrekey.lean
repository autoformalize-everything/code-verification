/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Computational.SynOpk.PromotedMdpKit -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.SynOpk.Bug07Witness
public import BugInjection.Proofs.Computational.SynOpk.Bug07Atoms
import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Defs
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol2
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
import LibsignalBinary.Proofs.Cli.LinkBudgets
import LibsignalBinary.Proofs.Cli.RatchetDefs
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import LibsignalBinary.Proofs.Cli.SmallClonePool1
import LibsignalBinary.Proofs.Cli.SmallClonePool3
import LibsignalBinary.Proofs.Cli.StoresDropSpe
import LibsignalBinary.Proofs.Cli.HandshakeBase
import LibsignalBinary.Proofs.Cli.HandshakeClone0
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3b1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2a
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyOuter

/-!
# Mutated `decrypt_prekey` Contract for `Synthetic/Bug07` (`SynOpk.Bug07DecryptPrekey`)

Verifies `Synthetic/Bug07`'s mutated `message_decrypt_prekey::{closure#0}` (`bug07MdpAtom`) and
outer `libsignal_cli_handshake::decrypt_prekey` (`bug07OuterAtom`) on the implicit-reject-MAC
domain `bug07DecPrekeyDom` (`bug07Hops`), with zero dependence on monolithic `CliHrmLoadedCtx`
or `CliHrmPlacement`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace BugInjection.Proofs.Computational.SynOpk.Bug07DecryptPrekey

open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved AbiCallOk
  CodeAtomLoaded RODataAtomLoaded StackBelow stackBelow_free_uninit Reaches emp regsOwn
  ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToU128 ptsToUninit fdCredit fsEntries
  emp_sepConj sepConj_emp sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepConj_elim_left sepConj_elim_right sepExists_intro sepExists_mono
  pure_sepConj_intro_left sepImp_intro pers_dup ptsTo_append ptsToUninit_add
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (
  memcpyAtom memcpyUninitSpec memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
)
open CryptoGames.LibsignalSession (PublicKey IdentityKey)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage)
open CryptoVerification.SignalSession (realCrypto realPqxdhPrims)
open LibsignalBinary.Generated.Cli (
  cst8Atom
  lanon_003f00a79e91920624d59726495b7b90_46Atom
  lanon_003f00a79e91920624d59726495b7b90_47Atom
  lanon_003f00a79e91920624d59726495b7b90_48Atom
  lanon_003f00a79e91920624d59726495b7b90_49Atom
  lanon_003f00a79e91920624d59726495b7b90_51Atom
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.Placement (maxLogLevelFilterSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  resultOkNeg2Word speTagBaseWord SignalProtocolErrorValOwn SignalProtocolErrorAnyOwn
  RustVecU8Own RustVecU8SliceOwn RustVecVecU8Own
  PublicKeyAt IdentityKeyAt ProtoChainData ProtoChainOwn ProtoChainSliceOwn VecProtoChainOwn
  OptProtoChainOwn ProtoPendingPreKeyData OptPendingPreKeyOwn ProtoPendingKyberData
  OptPendingKyberOwn ProtoSessionData SessionStructureOwn OptSessionStructureOwn
  SessionRecordRawOwn SignalMessageOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.DropGlue (
  dropGlueSessionStructureSpec dropGlueSessionStructureSpec_frameX16
  dropGlueSessionStructureSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges handshakeDecryptPrekeySpec)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (handshakeDecryptPrekeySym)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  addressTextBytes CliAddressRef CliAddressOwn PreKeySignalMessageOwn
  PollReadyUnitResultOwn PollReadyVecResultOwn DirOwn CliHwStorageInv
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (
  decodeIdentityKey BoxSliceRegsOwn PromoteMatchingResultOwn RemoteIkResultOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (
  publicKeySerializeSpec_frameX16 publicKeySerializeSpec_frameX30
  publicKeyEqSpec_frameX16 publicKeyEqSpec_frameX30
  cliAddressOwn_to_protocolAddressOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol2 (
  sessionRecordPromoteMatchingSpec_frameX16 sessionRecordPromoteMatchingSpec_frameX30
  sessionStateRemoteIkSpec_frameX16 sessionStateRemoteIkSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (
  rawVecGrowOneSpec_frameX16 rawVecGrowOneSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  sessionStoreVtAtom identityStoreVtAtom preKeyStoreVtAtom signedPreKeyStoreVtAtom
  kyberPreKeyStoreVtAtom loadSessionFutVtAtom isTrustedIdentityFutVtAtom
  saveIdentityFutVtAtom storeSessionFutVtAtom StoresTraitVtablesLoaded
  noopRetSpec_frameX16 noopRetSpec_frameX30 dirUpsert DirValidRead
  identitiesDirBytes sessionsDirBytes evalPeerIdentity evalLoadSession
  LoadSessionPollResultOwn PollReadyBoolResultOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (
  loadSessionSpec isTrustedIdentitySpec saveIdentitySpec storeSessionSpec boxed24AddrTraitSpec
  boxed32Ptr3TraitSpec loadSessionPollSpec isTrustedIdentityPollSpec saveIdentityPollSpec
  storeSessionPollSpec isTrustedIdentitySpec_frameX16 isTrustedIdentitySpec_frameX30
  boxed24AddrTraitSpec_frameX16 boxed24AddrTraitSpec_frameX30
  boxed32Ptr3TraitSpec_frameX16 boxed32Ptr3TraitSpec_frameX30
  loadSessionPollSpec_frameX16 loadSessionPollSpec_frameX30
  isTrustedIdentityPollSpec_frameX16 isTrustedIdentityPollSpec_frameX30
  saveIdentityPollSpec_frameX16 saveIdentityPollSpec_frameX30
  storeSessionPollSpec_frameX16 storeSessionPollSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliExtStoresSpqr)
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliProtocolOps cliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (shiftAtomPl)
open LibsignalBinary.Proofs.Cli.RatchetDefs (
  vecU8ClonePhysCost vecU8CloneSlotsCost amortizedProtoChainClonePhys
  amortizedProtoChainCloneSlots amortizedSessionClonePhysCost amortizedSessionCloneSlotsCost
  ProtoChainCloneBounded SessionStructureCloneBounded
)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (pure_eq_emp ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_in_rt_ctx reaches_forget_vecHdr24
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (
  relocAt_of_relocHead relocHead_speAny leBytes128_word128_exact reaches_blr_call
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0
  word128OfBytesLE_leBytes128_pair_16 ptsToU128_pair_eq reaches_apply_sub sessionStructure_peek_cap
)
open LibsignalBinary.Proofs.Cli.SmallClonePool1 (SMALL_POOL_ENTRY_PHYS SMALL_POOL_ENTRY_SLOTS)
open LibsignalBinary.Proofs.Cli.SmallClonePool3 (
  amortizedProtoChainCloneSpec_frameX16 amortizedProtoChainCloneSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.StoresDropSpe (
  dropGlueSpeAnySpec dropGlueSpeAnySpec_frameX16 dropGlueSpeAnySpec_frameX30
)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  dropGlueProcessPrekeyImplNoopSpec dropGlueProcessPrekeyImplNoopSpec_frameX16
  dropGlueProcessPrekeyImplNoopSpec_frameX30 tryDecryptFromRecordClosureSpec
  tryDecryptFromRecordClosureSpec_frameX16 tryDecryptFromRecordClosureSpec_frameX30
  reaches_pure_4th
)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (
  reaches_forget_ptsTo reaches_mat_uninit ofNat64_toNat ofNat64_eq_zero_iff
  ofNat64_add_one_ne_zero reaches_strip_alloc_pure reloc_protoChain ClonedVecParts
  max_malloc_req_lt_pow63
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 (
  TryDecryptWithStateBounded tryDecryptWithStateSpec tryDecryptWithStateSpec_frameX16
  tryDecryptWithStateSpec_frameX30 tryDecryptPhysCost tryDecryptSlotsCost tryDecryptStackNeed
  evalTryDecryptWithState
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (
  MdpSavedRegs SimdV10To15Eq simdV10To15Eq_refl simdV10To15Eq_step
  BoxedFutRawOwn boxedFut24Addr_to_raw boxedFut32Trust_to_raw boxedFut32Ptr3_to_raw
  evalTryDecryptWithState_dev32_eq handshakeDecPrekeyPhys handshakeDecPrekeySlots
  handshakeDecPrekeyStack
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 (
  MdpArgs MdpArgsValid simdV10To15Eq_upd split_tail40_for_exit forget_ptsTo_len
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (
  MdpArgsBlock regIdWord ptsToU32_regIds_eq Words96At Words104At ptsTo_eq_words104 ppkIdBytes
  readSlice8_leBytes32_pair word32_leBytes32_pair_0 word32_leBytes32_pair_4
  unpack_rustVecU8_nonempty repack_vec_nonempty protoChain_peek_cap pksm_peek_msgVer
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a1 (
  reaches_forget_argsBlock repack_tail36_3558 split_ptsTo_48_q3
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3b1 (split_vec24_4_16_4)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1 (
  regs_eq_of_fields readSlice16_leBytes64_pair word64_leBytes64_pair_0 word64_leBytes64_pair_8
  zext128_trunc64 neg1_add1_ne_zero neg2_add2_ne_zero neg3_add3_ne_zero
  split_uninit reaches_pers_extract reaches_bupd_sub reaches_with_fut_vt sepImp_mp_swap
  split_tail40_words5 split_u64_1_4_2_1 ptsToU32_pair_u64
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2a (split_ptsTo_32_4_2_8_8_8_2)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyOuter (
  MdpFutureInitOwn MdpWakerCtxOwn MdpEnvOwn MdpClosureReadyPost messageDecryptPrekeyClosureStack
)
open BugInjection.Proofs.Computational.SynOpk.Ops (synOpkProtocolOps)
open BugInjection.Proofs.Computational.SynOpk.MdpCommon (
  PromotedCloneShape memcpy_uninit_of_code SynOpkPoolFor SynOpkPool
  liftSubSymOk liftSubAtomOk reaches_with_sub
)
open BugInjection.Proofs.Computational.SynOpk.OuterDecryptPrekey (mdpClosureSpecFor)
open BugInjection.Proofs.Computational.PrekeyReject.MdpKit (
  MdpFutDone mdp_vt_load_session mdp_vt_store_session mdp_vt_save_id mdp_vt_is_trusted
  mdp_drop_spe_any_ok bv8_le2_cases mdp_with_maxLog mdp_with_rodata mdp_free_stack
  mdp_simd_after_call cliAddressOwn_split_ref cliAddressOwn_of_ref publicKey_serialize_len
  split_bs360 zero_or_zext64_trunc32 repack_pksm_own repack_pksm_addrs join_bool_tail40 tail40_words
  reloc_sc_split_104 mul24_shift_eq restore_ss_cap_wand mdp_args70_pairs
  mdp_ret_finish_ok mdp_outer_564_of_closure_ok mdp_nat_le_of_add mdp_nat_sub_step
  mdp_nat_sub_trans mdp_pack_closure_ready_post
)
open BugInjection.Proofs.Computational.SynOpk.PromotedMdpKit (
  leBytes128_word128_pair64 word128_quad64_16_r setWidth64_append64 truncate64_append64
  leBytes128_append64 word128_pair64_trunc64 zext64_trunc32 zext64_trunc8
  ptsTo_pair64_split ptsTo_quad64_split mdp_init_pairs mdp_h70_norm split_pko16_u32
  relocHead_sessionRecordRawOwn repack_sr_tail352 fold_sr_pair_tail352
  unpack_sessionRecordRaw_some repack_sessionRecordRaw_some repack_sessionStructure_raw
  repack_promoted_sessionStructure unpack_ppk_nonempty repack_ppk_nonempty
  unpack_pkp_nonempty repack_pkp_nonempty repack_rc_singleton pack_cloned_rc_104
  sc_wand_split_104 pack_cloned_ss_promoted promoted_clone_costs mdp_ver_eq_elim
  mdp_promoted_budgets
)
open BugInjection.Proofs.Computational.SynOpk.Bug07Witness (
  bug07DecPrekeyDom bug07DecPrekeyEval bug07Hops
)
open BugInjection.Proofs.Computational.SynOpk.Bug07Atoms (
  bug07OuterAtom bug07MdpAtom bug07WakerVtId bug07TryDecryptId bug07TryDecRecAtom bug07TryDecRecId
  bug07ChainCloneId bug07DropSsId bug07DropSpeAtom bug07DropSpeId bug07DropSpeJtAtom
  bug07DropPpiAtom bug07DropPpiId bug07Lanon20Atom bug07Cst16Off40Atom cleanHsWakerVtId
  bug07OuterRemap bug07OuterAtom_twin_ok bug07DropSpeRemap bug07DropSpeAtom_twin_ok
  bug07DropSpeJtAtom_twin_ok
  b07Win0000Atom b07Win0000Atom_ok b07Win01c0Atom b07Win01c0Atom_ok
  b07Win030cAtom b07Win030cAtom_ok b07Win0378Atom b07Win0378Atom_ok
  b07Win0600Atom b07Win0600Atom_ok b07Win0de0Atom b07Win0de0Atom_ok
  b07Win13c0Atom b07Win13c0Atom_ok b07Win1660Atom b07Win1660Atom_ok
  b07Win17e0Atom b07Win17e0Atom_ok b07Win193cAtom b07Win193cAtom_ok
  b07Win2b10Atom b07Win2b10Atom_ok b07Win2c5cAtom b07Win2c5cAtom_ok
  b07Win32a0Atom b07Win32a0Atom_ok b07Win3430Atom b07Win3430Atom_ok
  b07Win35b8Atom b07Win35b8Atom_ok
)

attribute [local irreducible] CliHwStorageInv mallocPhysCost mallocSlotsCost
  amortizedSessionClonePhysCost amortizedSessionCloneSlotsCost RuntimeLoadedCtx
  handshakeDecPrekeyPhys handshakeDecPrekeySlots

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  noopRetSpec_frameX16 noopRetSpec_frameX30
  isTrustedIdentitySpec_frameX16 isTrustedIdentitySpec_frameX30
  boxed24AddrTraitSpec_frameX16 boxed24AddrTraitSpec_frameX30
  boxed32Ptr3TraitSpec_frameX16 boxed32Ptr3TraitSpec_frameX30
  loadSessionPollSpec_frameX16 loadSessionPollSpec_frameX30
  isTrustedIdentityPollSpec_frameX16 isTrustedIdentityPollSpec_frameX30
  saveIdentityPollSpec_frameX16 saveIdentityPollSpec_frameX30
  storeSessionPollSpec_frameX16 storeSessionPollSpec_frameX30
  publicKeySerializeSpec_frameX16 publicKeySerializeSpec_frameX30
  publicKeyEqSpec_frameX16 publicKeyEqSpec_frameX30
  sessionRecordPromoteMatchingSpec_frameX16 sessionRecordPromoteMatchingSpec_frameX30
  sessionStateRemoteIkSpec_frameX16 sessionStateRemoteIkSpec_frameX30
  rawVecGrowOneSpec_frameX16 rawVecGrowOneSpec_frameX30
  amortizedProtoChainCloneSpec_frameX16 amortizedProtoChainCloneSpec_frameX30
  tryDecryptWithStateSpec_frameX16 tryDecryptWithStateSpec_frameX30
  dropGlueSessionStructureSpec_frameX16 dropGlueSessionStructureSpec_frameX30
  dropGlueSpeAnySpec_frameX16 dropGlueSpeAnySpec_frameX30
  dropGlueProcessPrekeyImplNoopSpec_frameX16 dropGlueProcessPrekeyImplNoopSpec_frameX30
  tryDecryptFromRecordClosureSpec_frameX16 tryDecryptFromRecordClosureSpec_frameX30
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0
  word128OfBytesLE_leBytes128_pair_16 readSlice16_leBytes64_pair
  word64_leBytes64_pair_0 word64_leBytes64_pair_8 zext128_trunc64
  readSlice8_leBytes32_pair word32_leBytes32_pair_0 word32_leBytes32_pair_4
  leBytes128_word128_pair64 setWidth64_append64 truncate64_append64
  leBytes128_append64 word128_quad64_16_r word128_pair64_trunc64
  zext64_trunc32 zext64_trunc8

/-! ## 1. Bug07-Specific Helpers & Small Atom Contracts -/

private theorem b07_drop_ppi_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (selfPtr : BitVec 64) (dq : Dfrac) (st : BitVec 8)
    (hcode : ctx ⊢ CodeAtomLoaded bug07DropPpiAtom pl) :
    AbiCallOk onExit (pl.atomAddr bug07DropPpiId) ctx
      (dropGlueProcessPrekeyImplNoopSpec selfPtr dq st) := by
  have _ := hcode
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [dropGlueProcessPrekeyImplNoopSpec]
  refine reaches_pure_4th fun ⟨hx0, hst⟩ => ?_
  subst hx0
  rcases bv8_le2_cases hst with rfl | rfl | rfl <;>
    (sym_stack_alloc 48; sym_steps; sym_stack_free; sym_ret)

private theorem b07_try_dec_rec_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded bug07TryDecRecAtom pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl) :
    AbiCallOk onExit (pl.atomAddr bug07TryDecRecId) ctx
      tryDecryptFromRecordClosureSpec := by
  have hlog_pts : ctx ⊢ ptsToU64 (pl.symAddr maxLogLevelFilterSym) .discarded 0#64 := hlog
  apply AbiCallOk.mono_ctx (Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono hcode hlog_pts))
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [tryDecryptFromRecordClosureSpec]
  sym_stack_alloc 432; sym_steps; sym_stack_free; sym_ret

private theorem word64_cons_trunc8 {b : BitVec 8} (tl : List (BitVec 8)) (h : 7 ≤ tl.length) :
    (word64OfBytesLE (b :: tl) 0).truncate 8 = b := by
  have h1 := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := b :: tl) (off := 0) (by simp; omega)
  have h2 : (leBytes64 (word64OfBytesLE (b :: tl) 0)).head? =
      some ((word64OfBytesLE (b :: tl) 0).truncate 8) := rfl
  rw [h1, List.drop_zero] at h2; injection h2 with heq; exact heq.symm

private theorem decodeIdentityKey_serialize (ik : IdentityKey) :
    decodeIdentityKey ik.serialize = .ok ik := by
  rcases ik with ⟨⟨⟨bs, h32⟩⟩⟩
  have hpk : PublicKey.deserialize (PublicKey.mk ⟨bs, h32⟩).serialize = .ok (PublicKey.mk ⟨bs, h32⟩) := by
    unfold PublicKey.deserialize PublicKey.serialize
    simp only [List.Vector.toList, ne_eq, not_true_eq_false, ↓reduceIte, h32, Nat.le_refl]
    exact congrArg Except.ok (congrArg PublicKey.mk (Subtype.ext (List.take_of_length_le (Nat.le_of_eq h32))))
  simp only [decodeIdentityKey, IdentityKey.serialize, hpk, Except.map]

private theorem identityKey_serialize_isEmpty (ik : IdentityKey) :
    ik.serialize.isEmpty = false := by
  simp [IdentityKey.serialize, PublicKey.serialize]

private theorem b07_pko_word_low32 (x22 : BitVec 64) :
    let x22' := (BitVec.zeroExtend 64 (BitVec.truncate 32 2#64)) ||| (x22 <<< 32)
    let x8' := x22' >>> 8
    let w := ((2#64 : BitVec 64) &&& ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 56 - 1) <<< 8)) |||
      ((x8' &&& BitVec.ofNat 64 (Nat.shiftLeft 1 56 - 1)) <<< 8)
    w.truncate 32 = 2#32 := by
  dsimp only
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat]
  by_cases h8 : i < 8
  · simp only [h8, show i < 64 by omega, decide_true, Bool.true_and, Bool.not_true,
      Bool.and_false, Bool.false_and, Bool.not_false, Bool.and_true, Bool.or_false]
  · have h2 : Nat.testBit 2 i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 2 < 2 ^ 8)
        (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [h8, decide_false, Bool.not_false, show 8 + (i - 8) = i by omega, hi,
      show i < 64 by omega, decide_true, Bool.true_and, h2, Bool.and_false, Bool.not_true,
      Bool.false_and, Bool.or_false]

private theorem b07_empty_vec_own (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (hp : p.toNat + 24 ≤ 2 ^ 64) :
    ptsTo p .full (leBytes64 0#64 ++ leBytes64 1#64 ++ leBytes64 0#64) ⊢
      RustVecU8Own block p .full [] := by
  have ha1 := ptsTo_append (addr := p) (dq := .full)
    (bs1 := leBytes64 0#64 ++ leBytes64 1#64) (bs2 := leBytes64 0#64) (by simp)
  have ha2 := ptsTo_append (addr := p) (dq := .full)
    (bs1 := leBytes64 0#64) (bs2 := leBytes64 1#64) (by simp)
  simp only [List.length_append, show ∀ x, (leBytes64 x).length = 8 by simp, Nat.reduceAdd] at ha1 ha2
  rw [ha1, ha2]; unfold RustVecU8Own
  refine Entails.trans ?_ (sepExists_intro _ 0)
  refine Entails.trans ?_ (sepExists_intro _ 1#64)
  refine pure_sepConj_intro_left ⟨hp, by decide, by decide, by decide, by decide⟩ ?_
  simp only [↓reduceIte, sepConj_emp]; dsimp only [ptsToU64]; sep_perm

private theorem b07_pack_invalid_msg_spe (block : BitVec 64 → Nat → SepProp)
    (sretPtr strPtr : BitVec 64) (bs16 tail15 : List (BitVec 8))
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hstr_ne : strPtr ≠ 0#64)
    (hstr_bnd : strPtr.toNat + 17 ≤ 2 ^ 64) (hl16 : bs16.length = 16) (hl15 : tail15.length = 15) :
    ptsTo sretPtr .full (leBytes64 0x8000000000000018#64 ++ leBytes64 17#64) ∗
    ptsToU64 (sretPtr + 16#64) .full strPtr ∗ ptsToU64 (sretPtr + 24#64) .full 17#64 ∗
    ptsToU8 (sretPtr + 32#64) .full 3#8 ∗ ptsTo (sretPtr + 33#64) .full tail15 ∗
    ptsTo strPtr .full bs16 ∗ ptsToU8 (strPtr + 16#64) .full 0x64#8 ∗ block strPtr 17 ⊢
      SignalProtocolErrorAnyOwn block sretPtr .full := by
  have htag_cap := ptsTo_pair64_split sretPtr 0x8000000000000018#64 17#64
  have hstr17 : (ptsTo strPtr .full bs16 ∗ ptsToU8 (strPtr + 16#64) .full 0x64#8) =
      ptsTo strPtr .full (bs16 ++ [0x64#8]) := by
    dsimp only [ptsToU8]
    have h := ptsTo_append (addr := strPtr) (dq := .full) (bs1 := bs16) (bs2 := [0x64#8]) (by simp [hl16])
    rw [hl16] at h; exact h.symm
  have htail16 : (ptsToU8 (sretPtr + 32#64) .full 3#8 ∗ ptsTo (sretPtr + 33#64) .full tail15) =
      ptsTo (sretPtr + 32#64) .full (3#8 :: tail15) := by
    dsimp only [ptsToU8]
    have h := ptsTo_append (addr := sretPtr + 32#64) (dq := .full) (bs1 := [3#8]) (bs2 := tail15) (by simp [hl15])
    simpa [List.singleton_append, BitVec.add_assoc, BitVec.reduceAdd] using h.symm
  have hvec : (ptsToU64 (sretPtr + 8#64) .full 17#64 ∗ ptsToU64 (sretPtr + 16#64) .full strPtr ∗
      ptsToU64 (sretPtr + 24#64) .full 17#64 ∗ ptsTo strPtr .full (bs16 ++ [0x64#8]) ∗
      block strPtr 17) ⊢ RustVecU8Own block (sretPtr + 8#64) .full (bs16 ++ [0x64#8]) := by
    have hl17 : (bs16 ++ [0x64#8]).length = 17 := by simp [hl16]
    unfold RustVecU8Own
    refine Entails.trans ?_ (sepExists_intro _ 17); refine Entails.trans ?_ (sepExists_intro _ strPtr)
    refine pure_sepConj_intro_left ⟨by clear * - hsret48; bv_omega, by omega, by decide, hstr_ne, hstr_bnd⟩ ?_
    simp only [show (17 : Nat) ≠ 0 by decide, ↓reduceIte, hl17, Nat.sub_self,
      AtomSep.ptsToUninit_zero, emp_sepConj, BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  unfold SignalProtocolErrorAnyOwn
  refine Entails.trans ?_ (sepExists_intro _ (.withString 24 (bs16 ++ [0x64#8]) (3#8 :: tail15)))
  dsimp only [SignalProtocolErrorValOwn]
  refine pure_sepConj_intro_left ⟨hsret48, by decide, by simp [hl15]⟩ ?_
  rw [htag_cap, show (0x8000000000000018#64 : BitVec 64) = speTagBaseWord + BitVec.ofNat 64 24 from rfl]
  refine Entails.trans (by sep_perm)
    (sepConj_mono_right _ (Entails.trans (by rw [← hstr17, ← htail16]; sep_perm)
      (sepConj_mono hvec Entails.rfl)))

private theorem b07_lanon20_bytes_take16 :
    bug07Lanon20Atom.bytes.length = 17 ∧ (bug07Lanon20Atom.bytes.take 16).length = 16 ∧
    leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bug07Lanon20Atom.bytes 0 16) 0) =
      bug07Lanon20Atom.bytes.take 16 := by decide

private theorem b07_cst16_off40_bytes_eq :
    bug07Cst16Off40Atom.bytes.length = 16 ∧
    leBytes128 (word128OfBytesLE bug07Cst16Off40Atom.bytes 0) =
      leBytes64 0x8000000000000018#64 ++ leBytes64 17#64 := by decide

/-- Own-state predicate for the `errs : Vec<SignalProtocolError>` slot at `spF + 0x3a8..0x3c0`. -/
private def B07ErrsVecOwn (block : BitVec 64 → Nat → SepProp) (spF : BitVec 64)
    (hasErr : Bool) : SepProp :=
  if hasErr then
    ∃ₛ (cap : Nat) (bufPtr : BitVec 64),
      ⌜1 ≤ cap ∧ cap < 2 ^ 63 ∧ 48 * cap < 2 ^ 63 ∧
        bufPtr ≠ 0#64 ∧ bufPtr.toNat % 8 = 0 ∧ bufPtr.toNat + 48 * cap ≤ 2 ^ 64⌝ ∗
      ptsToU64 (spF + 0x3a8#64) .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (spF + 0x3b0#64) .full bufPtr ∗ ptsToU64 (spF + 0x3b8#64) .full 1#64 ∗
      SignalProtocolErrorAnyOwn block bufPtr .full ∗
      ptsToUninit (bufPtr + 48#64) (48 * cap - 48) ∗ block bufPtr (48 * cap)
  else
    ptsToU64 (spF + 0x3a8#64) .full 0#64 ∗ ptsToU64 (spF + 0x3b0#64) .full 8#64 ∗
    ptsToU64 (spF + 0x3b8#64) .full 0#64

/-! ## 2. Stage 1 (`+0x0000 -> +0x1660`): `load_session`, `is_trusted_identity`, `promote_matching`, `remote_identity_key`, `PublicKey::eq`, & `localIdentityPublic` Clone -/

/-- Stage 1a (`+0x0000 -> +0x0600`): prologue, `load_session` + poll + copy + drop,
`is_trusted_identity` + poll (`Ok(true)`) + drop, and initial `MdpPpiEnv` setup. -/
private theorem b07_stage1a_load_trust_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpArgs)
    (abortPre : SepProp) {rb0 : MachineRegs} {rem pa sa : Nat}
    {dqCt dqR dqFs : Dfrac} {entries : FsPath → Option FsEntry}
    {pm : PreKeySignalMessage} {innerAddrs : Option (List (BitVec 8))}
    {rName : List (BitVec 8)} {rDev : BitVec 8}
    {chIdPeers chSess : DirChanges} {sd : ProtoSessionData}
    {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hmc_sym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hmc_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hmdp : ctx ⊢ CodeAtomLoaded bug07MdpAtom pl)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl) (hm : ctx ⊢ m.Ctx)
    (sdeps : CliExtStoresSpqr onExit pl ctx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps cliStoresSpqrOps abortPre)
    (ha : MdpArgsValid a) (hid80 : a.identityStorePtr.toNat + 80 ≤ 2 ^ 64)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3264 ≤ rb0.sp.toNat)
    (hrem : 3264 + 256 + cliStoresSpqrOps.pollStack + m.mallocStackNeed + m.freeStackNeed ≤ rem)
    (hrx0 : rb0.x0 = a.pollSretPtr) (hrx1 : rb0.x1 = a.futPtr) (hrx2 : rb0.x2 = a.cxPtr)
    (hrn : rName.length ≤ 8180)
    (hdvr_s : DirValidRead entries sessionsDirBytes chSess (addressTextBytes rName rDev))
    (hdvr_p : DirValidRead entries identitiesDirBytes chIdPeers rName)
    (hdeser_b : ∀ bs, LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.dirGetOpt entries
      sessionsDirBytes chSess (addressTextBytes rName rDev) = some bs →
      bs ≠ [] → cliStoresSpqrOps.sessDeserBounded bs)
    (hload : evalLoadSession cliStoresSpqrOps.sessDec entries chSess rName rDev =
      some (some ([], some sd)))
    (hpeer : evalPeerIdentity entries chIdPeers rName = some (some pm.identityKey))
    (hpa : mallocPhysCost 24 + cliStoresSpqrOps.sessPollPhys + mallocPhysCost 32 +
      cliStoresSpqrOps.pollPhys ≤ pa)
    (hsa : mallocSlotsCost 24 + cliStoresSpqrOps.sessPollSlots + mallocSlotsCost 32 +
      cliStoresSpqrOps.pollSlots ≤ sa)
    (hcont : ∀ (r0600 : MachineRegs) (pa1 sa1 : Nat) (wD0 : BitVec 64),
      r0600.sp = rb0.sp - 0xcc0#64 → r0600.x9 = a.ctPtr → r0600.x19 = a.futPtr →
      r0600.x23 = a.futPtr + 0xe0#64 → r0600.x27 = a.futPtr + 0x4f2#64 →
      r0600.x28 = a.cxPtr → SimdV10To15Eq rb0 r0600 →
      pa - (mallocPhysCost 24 + cliStoresSpqrOps.sessPollPhys +
        mallocPhysCost 32 + cliStoresSpqrOps.pollPhys) ≤ pa1 →
      sa - (mallocSlotsCost 24 + cliStoresSpqrOps.sessPollSlots +
        mallocSlotsCost 32 + cliStoresSpqrOps.pollSlots) ≤ sa1 →
      let spF := rb0.sp - 0xcc0#64
      Reaches onExit (pl.atomAddr bug07MdpAtom.id + 0x0600#64)
        (ctx ∗ regsOwn r0600 ∗ StackBelow spF (rem - 3264) ∗
          MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
          SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some sd) ∗
          ptsToUninit a.futPtr 0x70 ∗ ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗
          ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 0x6f ∗
          ptsToU64 (a.futPtr + 0x330#64) .full a.remoteAddrPtr ∗
          ptsToUninit (a.futPtr + 0x338#64) 0x50 ∗
          ptsToU64 (a.futPtr + 0x388#64) .full (a.ctPtr + 0xc8#64) ∗
          ptsToUninit (a.futPtr + 0x390#64) 0x162 ∗
          ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗ ptsToUninit (a.futPtr + 0x4f3#64) 0x2e5 ∗
          ptsToUninit spF 0xa0 ∗ ptsToU64 (spF + 0xa0#64) .full (a.futPtr + 0x398#64) ∗
          ptsToUninit (spF + 0xa8#64) 0x18 ∗ ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗
          ptsToUninit (spF + 0xc8#64) 8 ∗ ptsToU64 (spF + 0xd0#64) .full wD0 ∗
          ptsToUninit (spF + 0xd8#64) 8 ∗ ptsToU64 (spF + 0xe0#64) .full a.pollSretPtr ∗
          ptsToUninit (spF + 0xe8#64) 0xb68 ∗ MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
          DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
          DirOwn m.Block (a.identityStorePtr + 40#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
          openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa1 sa1 ∗ Frame) post) :
    Reaches onExit (pl.atomAddr bug07MdpAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp rem ∗
        MdpFutureInitOwn pl a.futPtr a.ctPtr a.remoteAddrPtr a.localAddrPtr
          a.sessionStorePtr a.identityStorePtr a.preKeyStorePtr a.signedPreKeyStorePtr
          a.kyberPreKeyStorePtr a.csprngPtr ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
        DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        DirOwn m.Block (a.identityStorePtr + 40#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa sa ∗ Frame) post := by
  let spF := rb0.sp - 0xcc0#64
  rcases ha with ⟨_, _, _, _, _, hfut_bnd, _, _, _, _, _, hct_248, _⟩
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; clear * - hsp0 hf_le; bv_omega
  have hsp_lt : spF.toNat + 0xc50 ≤ 2 ^ 64 := by dsimp only [spF]; clear * - hf_le; bv_omega
  have h3c0_al : (spF + 0x3c0#64).toNat % 8 = 0 := by clear * - hspF_al hsp_lt; bv_omega
  have h3c0_368 : (spF + 0x3c0#64).toNat + 368 ≤ 2 ^ 64 := by clear * - hsp_lt; bv_omega
  have h3c0_48 : (spF + 0x3c0#64).toNat + 48 ≤ 2 ^ 64 := by clear * - hsp_lt; bv_omega
  have hmem_ok : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq bs) :=
    fun dq bs => memcpy_uninit_of_code dq bs hmc_sym hmc_code
  have hdealloc_ok := fun ptr req pa' sa' =>
    dealloc_no_refund_in_rt_ctx m ptr req pa' sa' hplR sdeps.runtimeCtx hm
  dsimp only [MdpFutureInitOwn]
  sep_rw [cliAddressOwn_split_ref m.Block a.remoteAddrPtr dqR rName rDev]
  sym_open_inv as ⟨pad7R, hpad7R⟩
  have hst_alloc : StackBelow rb0.sp rem ⊢
      StackBelow spF (rem - 3264) ∗ ptsToUninit spF 0xc50 ∗ ptsToUninit (rb0.sp - 0x70#64) 112 := by
    conv_lhs =>
      rw [show rem = (rem - 3264) + 3264 by clear * - hrem; omega,
        ← stackBelow_free_uninit (sp := rb0.sp) (rem := rem - 3264) (frame := 3264) hf_le]
    have hsp := split_uninit spF 0xc50 112 3264 (by decide)
    rw [show spF + BitVec.ofNat 64 0xc50 = rb0.sp - 0x70#64 by dsimp only [spF]; bv_omega] at hsp
    dsimp only [spF]; rw [hsp]; sep_perm
  refine reaches_apply_sub hst_alloc (by sep_frame; exact Entails.rfl) ?_
  sep_rw [Entails.of_eq (mdp_init_pairs pl a.futPtr a)]
  mdp_split_uninit (a.futPtr + 0x70#64) [32, 32, 32, 16, 0x1e0]
  mdp_split_uninit (a.futPtr + 0x2c1#64) [7, 8, 8, 0x500]
  mdp_split_uninit spF [8, 0xd8, 8, 0x2d8, 368, 0x720]
  mdp_split_uninit (rb0.sp - 0x70#64) [16, 16, 16, 16, 16, 16, 16]
  refine reaches_pers_extract (mdp_vt_load_session hvt) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_fut_vt sdeps.vt_load_session (by sep_frame; exact Entails.rfl) ?_
  dsimp only
  rw [← BitVec.add_zero (pl.atomAddr bug07MdpAtom.id)]
  refine reaches_with_sub bug07MdpAtom b07Win0000Atom 0x0000 0 hmdp hno_ven b07Win0000Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub0 _ => ?_
  have _ := hsub0
  rw [regs_eq_of_fields rb0 { rb0 with x0 := a.pollSretPtr, x1 := a.futPtr, x2 := a.cxPtr }
    (h0 := hrx0) (h1 := hrx1) (h2 := hrx2)]
  sym_steps to 0x24
  rw [show rb0.sp - 112#64 - 3152#64 = spF by dsimp only [spF]; bv_omega]
  sym_steps to 0x0cc
  sep_rw [Entails.of_eq (ptsTo_pair64_split a.futPtr a.ctPtr a.remoteAddrPtr),
    Entails.of_eq (ptsTo_pair64_split (a.futPtr + 16#64) a.localAddrPtr a.sessionStorePtr)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps to 0x0f0; simp only [truncate64_append64]; sym_steps to 0x0f4; sym_step; sym_bind_regs rCallL
  have hsimd0 : SimdV10To15Eq rb0 rCallL := simdV10To15Eq_upd (simdV10To15Eq_refl rb0)
  refine reaches_blr_call (rb := rCallL) (cap := rem - 3264)
    (nextPc := (shiftAtomPl pl bug07MdpAtom.id b07Win0000Atom.id 0x0000).atomAddr b07Win0000Atom.id + 0xf8#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (sdeps.load_session_ok a.sessionStorePtr a.remoteAddrPtr pa sa))
    hspF_al rfl (by dsimp [loadSessionSpec, boxed24AddrTraitSpec]; clear * - hrem; omega)
    (by dsimp only [loadSessionSpec, boxed24AddrTraitSpec]
        rw [pure_eq_emp ⟨rfl, rfl, by clear * - hpa; omega, by clear * - hsa; omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rL1 hcsL1 => ?_
  dsimp only [loadSessionSpec, boxed24AddrTraitSpec]; sym_open_inv as ⟨hvt_l1⟩
  have hsimdL1 : SimdV10To15Eq rb0 rL1 := simdV10To15Eq_step hsimd0 hcsL1
  rw [regs_eq_of_fields rL1
    { rL1 with sp := spF, x1 := pl.atomAddr loadSessionFutVtAtom.id, x19 := a.futPtr,
               x26 := spF + 0x350#64, x27 := spF + 0x220#64, x28 := a.cxPtr }
    (hsp := hcsL1.sp_eq) (h1 := hvt_l1) (h19 := hcsL1.x19_eq) (h26 := hcsL1.x26_eq)
    (h27 := hcsL1.x27_eq) (h28 := hcsL1.x28_eq)]
  sym_steps to 0x110; sym_step; sym_bind_regs rPollL
  refine reaches_blr_call (rb := rPollL) (cap := rem - 3264)
    (nextPc := (shiftAtomPl pl bug07MdpAtom.id b07Win0000Atom.id 0x0000).atomAddr b07Win0000Atom.id + 0x114#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (sdeps.poll_load_session_ok (spF + 0x3c0#64) rL1.x0 a.sessionStorePtr a.remoteAddrPtr
        .full dqR dqFs entries chSess rName rDev (pa - mallocPhysCost 24) (sa - mallocSlotsCost 24)))
    hspF_al rfl (by dsimp [loadSessionPollSpec]; clear * - hrem; omega)
    (by dsimp only [loadSessionPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h3c0_al, h3c0_368, hrn, hdvr_s, hdeser_b,
          by clear * - hpa; omega, by clear * - hsa; omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rL2 hcsL2 => ?_
  dsimp only [loadSessionPollSpec]; sym_open_inv as ⟨paL, saL, hpaL, hsaL⟩
  have hsimdL2 : SimdV10To15Eq rb0 rL2 := simdV10To15Eq_step hsimdL1 hcsL2
  refine reaches_bupd_sub (boxedFut24Addr_to_raw m.Block rL1.x0 a.sessionStorePtr a.remoteAddrPtr 1#8)
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [BoxedFutRawOwn]; sym_open_inv as ⟨hls_ne, _, _⟩
  rw [hload]; dsimp only [LoadSessionPollResultOwn]
  refine reaches_apply_sub (relocHead_sessionRecordRawOwn m.Block [] (some sd) (spF + 0x3c0#64)
    (a.futPtr + 0xe0#64) (by clear * - hfut_bnd; bv_omega)) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨wCapL, bs360, hwCapL, hbs360⟩
  rw [regs_eq_of_fields rL2
    { rL2 with sp := spF, x19 := a.futPtr, x21 := spF + 0x3c0#64, x26 := spF + 0x350#64,
               x27 := spF + 0x220#64, x28 := a.cxPtr }
    (hsp := hcsL2.sp_eq) (h19 := hcsL2.x19_eq) (h21 := hcsL2.x21_eq) (h26 := hcsL2.x26_eq)
    (h27 := hcsL2.x27_eq) (h28 := hcsL2.x28_eq)]
  sym_steps; sym_branch hbr3; swap
  · exact False.elim (neg3_add3_ne_zero hwCapL.2.2 (by simpa using hbr3))
  sym_bind_regs r1c0
  have hsimd1c0 : SimdV10To15Eq rb0 r1c0 := simdV10To15Eq_upd hsimdL2
  mdp_exit_to bug07MdpAtom.id ctx 0x01c0#64
  -- 2. `b07Win01c0Atom`: copy 312 B + drop `load_session` future
  have h360_sp := split_bs360 (spF + 0x3c8#64) hbs360
  have h40_sp := split_tail40_for_exit (spF + 0x3d0#64) (tail40 := (bs360.drop 8).take 40) (by simp [hbs360])
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h360_sp h40_sp
  sep_rw [Entails.of_eq h360_sp, Entails.of_eq h40_sp]
  mdp_split_uninit (spF + 0xe8#64) [312, 32, 4, 0x17c]
  refine reaches_with_fut_vt sdeps.vt_load_session (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_sub bug07MdpAtom b07Win01c0Atom 0x01c0 0 hmdp hno_ven b07Win01c0Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub1c0 hven1c0 => ?_
  have _ := hsub1c0; have _ := hven1c0 b07Win01c0Atom.id 0x28; have _ := hven1c0 b07Win01c0Atom.id 0x54
  sym_steps 10
  have h312_len : (bs360.drop 48).length = (BitVec.zeroExtend 64 (BitVec.truncate 32 312#64)).toNat := by
    simp [hbs360]
  have h312_dst : (spF + 0xe8#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 312#64)).toNat ≤ 2 ^ 64 := by
    clear * - hsp_lt; bv_omega
  have h312_src : (spF + 0x3f8#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 312#64)).toNat ≤ 2 ^ 64 := by
    clear * - hsp_lt; bv_omega
  sym_call (liftSubSymOk bug07MdpAtom.id b07Win01c0Atom 0x01c0 (hmem_ok .full (bs360.drop 48)))
  have hcsMc1 := ‹CalleeSavedPreserved _ _›
  sym_steps to 0x38; sym_bind_regs rPreD1
  have hsimdPD1 : SimdV10To15Eq rb0 rPreD1 := mdp_simd_after_call hsimd1c0 hcsMc1
  mdp_drop_noop pl bug07MdpAtom.id ctx b07Win01c0Atom 0x01c0 rPreD1 spF (rem - 3264) 0x44#64
    hspF_al sdeps.fut_drop_noop_ok rD1 hcsD1
  have hsimdD1 : SimdV10To15Eq rb0 rD1 := simdV10To15Eq_step hsimdPD1 hcsD1
  rw [regs_eq_of_fields rD1
    { rD1 with sp := spF, x19 := a.futPtr, x21 := rL1.x0, x22 := word64OfBytesLE bs360 0,
               x23 := (word32OfBytesLE ((bs360.drop 8).take 40) 0).zeroExtend 64,
               x24 := pl.atomAddr loadSessionFutVtAtom.id, x25 := wCapL, x26 := spF + 0x350#64,
               x27 := spF + 0x220#64, x28 := a.cxPtr }
    (hsp := hcsD1.sp_eq) (h19 := hcsD1.x19_eq) (h21 := hcsD1.x21_eq) (h22 := hcsD1.x22_eq)
    (h23 := hcsD1.x23_eq) (h24 := hcsD1.x24_eq) (h25 := hcsD1.x25_eq) (h26 := hcsD1.x26_eq)
    (h27 := hcsD1.x27_eq) (h28 := hcsD1.x28_eq)]
  have hfree_rem : m.freeStackNeed ≤ rem - 3264 := by clear * - hrem; omega
  sym_steps to 0x54
  sym_call (liftSubSymOk bug07MdpAtom.id b07Win01c0Atom 0x01c0 (hdealloc_ok rL1.x0 24 paL saL))
  have hcsDe1 := ‹CalleeSavedPreserved _ _›
  sym_steps; sym_branch hbr2; swap
  · exact False.elim (neg2_add2_ne_zero hwCapL.2.1 (by simpa using hbr2))
  sym_bind_regs r30c
  have hsimd30c : SimdV10To15Eq rb0 r30c := mdp_simd_after_call hsimdD1 hcsDe1
  mdp_exit_to bug07MdpAtom.id ctx 0x030c#64
  -- 3. `b07Win030cAtom`: copy 352 B into `a.futPtr + 0xe0`
  mdp_split_uninit (a.futPtr + 0xe0#64) [16, 4, 16, 16, 4, 312, 0x70]
  refine reaches_with_sub bug07MdpAtom b07Win030cAtom 0x030c 0 hmdp hno_ven b07Win030cAtom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub30c hven30c => ?_
  have _ := hsub30c; have _ := hven30c b07Win030cAtom.id 0x34
  sym_steps 3; sym_branch hbr1
  · exact False.elim (neg1_add1_ne_zero hwCapL.1 (by simpa using hbr1))
  have hp220 := ptsToU128_pair_eq (spF + 0x220#64)
    (word128OfBytesLE (((bs360.drop 8).take 40).drop 4) 0)
    (word128OfBytesLE (((bs360.drop 8).take 40).drop 20) 0)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp220
  sep_rw [← hp220]
  sym_steps to 0x34
  have h312_dst2 : (a.futPtr + 0x118#64).toNat +
      (BitVec.zeroExtend 64 (BitVec.truncate 32 312#64)).toNat ≤ 2 ^ 64 := by clear * - hfut_bnd; bv_omega
  have h312_src2 : (spF + 0xe8#64).toNat +
      (BitVec.zeroExtend 64 (BitVec.truncate 32 312#64)).toNat ≤ 2 ^ 64 := by clear * - hsp_lt; bv_omega
  sym_call (liftSubSymOk bug07MdpAtom.id b07Win030cAtom 0x030c (hmem_ok .full (bs360.drop 48)))
  have hcsMc2 := ‹CalleeSavedPreserved _ _›
  sym_steps; sym_bind_regs r378
  have hsimd378 : SimdV10To15Eq rb0 r378 := mdp_simd_after_call hsimd30c hcsMc2
  mdp_exit_to bug07MdpAtom.id ctx 0x0378#64
  -- 4. Clean up `load_session` scratch & run `is_trusted_identity` (`b07Win0378Atom`)
  have h352_r := repack_sr_tail352 (a.futPtr + 0xf0#64) hbs360
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h352_r
  refine reaches_apply_sub h352_r (by dsimp only [ptsToU32, ptsToU128]; sep_frame; exact Entails.rfl) ?_
  have hbs312 : (bs360.drop 48).length = 312 := by simp [hbs360]
  refine reaches_forget_ptsTo (spF + 0xe8#64) 312 (by sep_frame; exact Entails.rfl) hbs312 ?_
  refine reaches_forget_ptsTo (spF + 0x3f8#64) 312 (by sep_frame; exact Entails.rfl) hbs312 ?_
  mdp_forget [(a.futPtr, 8), (a.futPtr + 8#64, 8), (a.futPtr + 16#64, 8), (a.futPtr + 24#64, 8),
    (a.futPtr + 32#64, 16), (a.futPtr + 48#64, 16), (a.futPtr + 64#64, 16), (a.futPtr + 80#64, 16),
    (a.futPtr + 96#64, 16), (a.futPtr + 0x2c0#64, 1), (a.futPtr + 0x2c8#64, 8),
    (a.futPtr + 0x2d0#64, 8), (spF, 8), (spF + 0x220#64, 16), (spF + 0x230#64, 16),
    (spF + 0x240#64, 4), (spF + 0x3c0#64, 8), (spF + 0x3c8#64, 8), (spF + 0x3d0#64, 4),
    (spF + 0x3d4#64, 16), (spF + 0x3e4#64, 16), (spF + 0x3f4#64, 4)]
  mdp_merge_uninit a.futPtr [8, 8, 8, 8, 16, 16, 16, 16, 16]
  mdp_merge_uninit (a.futPtr + 0x2c8#64) [8, 8, 0x500]
  mdp_merge_uninit spF [8, 0xd8]
  mdp_merge_uninit (spF + 0xe8#64) [312, 16, 16, 4, 0x17c, 8, 8, 4, 16, 16, 4, 312, 0x720]
  have h70_n := mdp_h70_norm pl (a.futPtr + 0x70#64) a
  have hargs_378 := mdp_args70_pairs pl (a.futPtr + 0x70#64) a
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h70_n hargs_378
  simp only [word128_quad64_16_r, leBytes128_word128_pair64, leBytes128_append64]
  sep_rw [Entails.of_eq h70_n, Entails.of_eq hargs_378]
  mdp_split_uninit (a.futPtr + 0x2c8#64)
    [16, 8, 8, 32, 32, 8, 32, 32, 16, 8, 8, 1, 7, 8, 8, 0x80,
     8, 8, 8, 8, 8, 8, 8, 8, 0x28, 8, 8, 8, 8, 0x42, 1, 0x2e5]
  mdp_split_uninit spF [0xa0, 8, 8, 16, 16, 8, 8]
  mdp_split_uninit (spF + 0xe8#64) [0x2d8, 48, 0x860]
  dsimp only [PreKeySignalMessageOwn]; sym_open_inv as ⟨pad7Pm, _, hpad7Pm⟩
  refine reaches_pers_extract (mdp_vt_is_trusted hvt) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_fut_vt sdeps.vt_is_trusted_id (by sep_frame; exact Entails.rfl) ?_
  dsimp only
  refine reaches_with_sub bug07MdpAtom b07Win0378Atom 0x0378 0 hmdp hno_ven b07Win0378Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub378 hven378 => ?_
  have _ := hsub378; have _ := hven378 b07Win0378Atom.id 0x10c
  sym_steps to 0x3c; simp only [leBytes128_append64]
  sep_rw [Entails.of_eq (ptsTo_pair64_split (a.futPtr + 0x2c8#64) a.ctPtr a.remoteAddrPtr),
    Entails.of_eq (ptsTo_quad64_split (a.futPtr + 0x2e8#64) a.identityStorePtr
      (pl.atomAddr identityStoreVtAtom.id) a.preKeyStorePtr (pl.atomAddr preKeyStoreVtAtom.id)),
    Entails.of_eq (ptsTo_quad64_split (a.futPtr + 0x308#64) a.signedPreKeyStorePtr
      (pl.atomAddr signedPreKeyStoreVtAtom.id) a.kyberPreKeyStorePtr
      (pl.atomAddr kyberPreKeyStoreVtAtom.id))]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hfold_sr := fold_sr_pair_tail352 m.Block (a.futPtr + 0xe0#64) wCapL hbs360 sd
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hfold_sr
  refine reaches_apply_sub hfold_sr (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  have hq2d0 := (ptsTo_quad64_split (a.futPtr + 0x2d0#64) a.remoteAddrPtr a.localAddrPtr
    (a.futPtr + 0xe0#64) a.identityStorePtr).symm
  have hq2f0 := (ptsTo_quad64_split (a.futPtr + 0x2f0#64) (pl.atomAddr identityStoreVtAtom.id)
    a.preKeyStorePtr (pl.atomAddr preKeyStoreVtAtom.id) a.signedPreKeyStorePtr).symm
  have hp310 := (ptsTo_pair64_split (a.futPtr + 0x310#64) (pl.atomAddr signedPreKeyStoreVtAtom.id)
    a.kyberPreKeyStorePtr).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hq2d0 hq2f0 hp310
  sep_rw [Entails.of_eq hq2d0]; sym_steps to 0x40; sep_rw [Entails.of_eq hq2d0.symm]
  sym_steps to 0x54; sep_rw [Entails.of_eq hq2f0]; sym_steps to 0x58; sep_rw [Entails.of_eq hq2f0.symm]
  sym_steps to 0x6c; sep_rw [Entails.of_eq hp310]; sym_steps to 0x7c; sep_rw [Entails.of_eq hp310.symm]
  simp only [truncate64_append64, word128_quad64_16_r, leBytes128_word128_pair64, leBytes128_append64]
  sym_steps to 0x80; sym_step; sym_bind_regs rCallT
  have hsimdCT : SimdV10To15Eq rb0 rCallT := simdV10To15Eq_upd hsimd378
  refine reaches_blr_call (rb := rCallT) (cap := rem - 3264)
    (nextPc := (shiftAtomPl pl bug07MdpAtom.id b07Win0378Atom.id 0x0378).atomAddr b07Win0378Atom.id + 0x84#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (sdeps.is_trusted_id_ok a.identityStorePtr a.remoteAddrPtr (a.ctPtr + 0xc8#64) 1#8 paL saL))
    hspF_al rfl (by dsimp [isTrustedIdentitySpec]; clear * - hrem; omega)
    (by dsimp only [isTrustedIdentitySpec]
        rw [pure_eq_emp ⟨rfl, rfl, rfl, rfl, by clear * - hpa hpaL; omega, by clear * - hsa hsaL; omega⟩,
          emp_sepConj]
        sep_frame; exact Entails.rfl) fun rT1 hcsT1 => ?_
  dsimp only [isTrustedIdentitySpec]; sym_open_inv as ⟨hvt_t1⟩
  have hsimdT1 : SimdV10To15Eq rb0 rT1 := simdV10To15Eq_step hsimdCT hcsT1
  rw [regs_eq_of_fields rT1
    { rT1 with sp := spF, x1 := pl.atomAddr isTrustedIdentityFutVtAtom.id, x19 := a.futPtr,
               x21 := a.futPtr + 0x390#64, x26 := spF + 0x350#64, x28 := a.cxPtr }
    (hsp := hcsT1.sp_eq) (h1 := hvt_t1) (h19 := hcsT1.x19_eq) (h21 := hcsT1.x21_eq)
    (h26 := hcsT1.x26_eq) (h28 := hcsT1.x28_eq)]
  sym_steps to 0x98; sym_step; sym_bind_regs rPollT
  refine reaches_blr_call (rb := rPollT) (cap := rem - 3264)
    (nextPc := (shiftAtomPl pl bug07MdpAtom.id b07Win0378Atom.id 0x0378).atomAddr b07Win0378Atom.id + 0x9c#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (sdeps.poll_is_trusted_id_ok (spF + 0x3c0#64) rT1.x0 a.identityStorePtr a.remoteAddrPtr
        (a.ctPtr + 0xc8#64) 1#8 .full dqR dqCt dqFs entries chIdPeers rName rDev pm.identityKey
        (paL - mallocPhysCost 32) (saL - mallocSlotsCost 32)))
    hspF_al rfl (by dsimp [isTrustedIdentityPollSpec]; clear * - hrem; omega)
    (by dsimp only [isTrustedIdentityPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h3c0_al, h3c0_48, hid80, hrn, hdvr_p,
          by clear * - hpa hpaL; omega, by clear * - hsa hsaL; omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rT2 hcsT2 => ?_
  dsimp only [isTrustedIdentityPollSpec]; sym_open_inv as ⟨paT, saT, hpaT, hsaT⟩
  have hsimdT2 : SimdV10To15Eq rb0 rT2 := simdV10To15Eq_step hsimdT1 hcsT2
  refine reaches_bupd_sub (boxedFut32Trust_to_raw m.Block rT1.x0 a.identityStorePtr a.remoteAddrPtr
    (a.ctPtr + 0xc8#64) 1#8 1#8) (by sep_frame; exact Entails.rfl) ?_
  dsimp only [BoxedFutRawOwn]; sym_open_inv as ⟨htr_ne, _, _⟩
  rw [hpeer]; dsimp only [Option.map, PollReadyBoolResultOwn]
  simp only [beq_self_eq_true, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
  sym_open_inv as ⟨tail39T, _, hl39T⟩
  let bsT : List (BitVec 8) := 1#8 :: tail39T
  have hlT : bsT.length = 40 := by simp [bsT, hl39T]
  have hjoinT := join_bool_tail40 (spF + 0x3c8#64) 1#8 hl39T
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hjoinT
  sep_rw [Entails.of_eq hjoinT]
  have h40T_sp := split_tail40_words5 (spF + 0x3c8#64) hlT
  have hu64T_sp := split_u64_1_4_2_1 (spF + 0x3c8#64) (word64OfBytesLE bsT 0)
  have hu32T_sp := (ptsToU32_pair_u64 (spF + 0x3d8#64) (word64OfBytesLE (bsT.drop 16) 0)).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h40T_sp hu64T_sp hu32T_sp
  sep_rw [Entails.of_eq h40T_sp, Entails.of_eq hu64T_sp, Entails.of_eq hu32T_sp]
  rw [regs_eq_of_fields rT2
    { rT2 with sp := spF, x19 := a.futPtr, x21 := a.futPtr + 0x390#64,
               x26 := spF + 0x350#64, x28 := a.cxPtr }
    (hsp := hcsT2.sp_eq) (h19 := hcsT2.x19_eq) (h21 := hcsT2.x21_eq) (h26 := hcsT2.x26_eq)
    (h28 := hcsT2.x28_eq)]
  sym_steps to 0xf0; sym_bind_regs rPreD2
  have hsimdPD2 : SimdV10To15Eq rb0 rPreD2 := simdV10To15Eq_upd hsimdT2
  mdp_drop_noop pl bug07MdpAtom.id ctx b07Win0378Atom 0x0378 rPreD2 spF (rem - 3264) 0xfc#64
    hspF_al sdeps.fut_drop_noop_ok rD2 hcsD2
  have hsimdD2 : SimdV10To15Eq rb0 rD2 := simdV10To15Eq_step hsimdPD2 hcsD2
  have hw23_tr : ((word64OfBytesLE bsT 0).truncate 8).zeroExtend 64 = (1#64 : BitVec 64) := by
    rw [word64_cons_trunc8 tail39T (by omega)]; rfl
  rw [regs_eq_of_fields rD2
    { rD2 with sp := spF, x19 := a.futPtr, x21 := rT1.x0, x22 := resultOkNeg2Word,
               x23 := 1#64, x24 := pl.atomAddr isTrustedIdentityFutVtAtom.id }
    (hsp := hcsD2.sp_eq) (h19 := hcsD2.x19_eq) (h21 := hcsD2.x21_eq)
    (h22 := hcsD2.x22_eq) (h23 := hcsD2.x23_eq.trans hw23_tr) (h24 := hcsD2.x24_eq)]
  sym_steps to 0x10c
  sym_call (liftSubSymOk bug07MdpAtom.id b07Win0378Atom 0x0378 (hdealloc_ok rT1.x0 32 paT saT))
  have hcsDe2 := ‹CalleeSavedPreserved _ _›
  sep_rw [
    Entails.of_eq (ptsTo_quad64_split (a.futPtr + 0x330#64) a.remoteAddrPtr a.localAddrPtr
      (a.futPtr + 0xe0#64) a.identityStorePtr),
    Entails.of_eq (ptsTo_quad64_split (a.futPtr + 0x350#64)
      (pl.atomAddr identityStoreVtAtom.id) a.preKeyStorePtr
      (pl.atomAddr preKeyStoreVtAtom.id) a.signedPreKeyStorePtr),
    Entails.of_eq (ptsTo_pair64_split (a.futPtr + 0x370#64)
      (pl.atomAddr signedPreKeyStoreVtAtom.id) a.kyberPreKeyStorePtr),
    Entails.of_eq (ptsTo_pair64_split (spF + 0xc0#64) a.cxPtr (a.futPtr + 0x390#64))]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps; sym_bind_regs r0600
  have hsimd0600 : SimdV10To15Eq rb0 r0600 := mdp_simd_after_call hsimdD2 hcsDe2
  mdp_exit_to bug07MdpAtom.id ctx 0x0600#64
  sep_rw [Entails.of_eq hargs_378.symm]
  refine reaches_apply_sub (repack_pksm_own hct_248 hpad7Pm) (by sep_frame; exact Entails.rfl) ?_
  sep_rw [cliAddressOwn_of_ref m.Block a.remoteAddrPtr dqR rName rDev hpad7R]
  sep_rw [Entails.of_eq hu64T_sp.symm, Entails.of_eq hu32T_sp.symm, Entails.of_eq h40T_sp.symm]
  refine reaches_forget_ptsTo (spF + 0x3c8#64) 40 (by sep_frame; exact Entails.rfl) hlT ?_
  mdp_forget [(spF + 0x3c0#64, 8), (spF + 0xb0#64, 16), (spF + 0xc8#64, 8),
    (a.futPtr + 0x390#64, 1)]
  mdp_forget_u64s (a.futPtr + 0x2c8#64) [_, _, _, _, _, _, _, _, _, _, _, _, _]
  mdp_forget_u64s (a.futPtr + 0x338#64) [_, _, _, _, _, _, _, _, _, _]
  mdp_forget_u64s (a.futPtr + 0x398#64) [_, _]
  mdp_forget_u64s (a.futPtr + 0x428#64) [_, _, _, _, _, _, _, _]
  mdp_forget_u64s (a.futPtr + 0x490#64) [_, _, _, _]
  mdp_merge_uninit (a.futPtr + 0x2c1#64) [7, 104]
  mdp_merge_uninit (a.futPtr + 0x390#64) [1, 7, 16, 0x80, 64, 0x28, 32, 0x42]
  mdp_merge_uninit (spF + 0xa8#64) [8, 16]
  mdp_merge_uninit (spF + 0xe8#64) [0x2d8, 8, 40, 0x860]
  exact Reaches.mono_pre
    (by dsimp only [MdpArgsBlock, MdpSavedRegs, spF, ptsToU8, ptsToU64]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel)
    (hcont r0600 paT saT (((word64OfBytesLE (bsT.drop 16) 0).truncate 32).zeroExtend 64)
      rfl rfl rfl rfl rfl rfl hsimd0600
      (by clear * - hpaL hpaT; omega) (by clear * - hsaL hsaT; omega))

/-- Stage 1b (`+0x0600 -> +0x1660`): `PublicKey::serialize`, `promote_matching_session` (`Ok(true)`),
`remote_identity_key` (`Ok(Some(pm.identityKey))`), `PublicKey::eq` = `true`,
`drop_glue<process_prekey_impl>` noop, `pko = 2`, `errs = []`, `closureEnv`, and `localIdentityPublic` clone. -/
private theorem b07_stage1b_promote_and_init_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpArgs)
    (PoolHeap : Nat → Nat → SepProp) (abortPre : SepProp)
    {rb0 r0600 : MachineRegs} {rem pa1 sa1 : Nat} {wD0 : BitVec 64}
    {dqCt : Dfrac} {pm : PreKeySignalMessage} {innerAddrs : Option (List (BitVec 8))}
    {sd : ProtoSessionData} {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hmc_sym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hmc_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hmdp : ctx ⊢ CodeAtomLoaded bug07MdpAtom pl)
    (hdppi : ctx ⊢ CodeAtomLoaded bug07DropPpiAtom pl)
    (hm : ctx ⊢ m.Ctx) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (pext : CliExtProtocol onExit pl ctx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps abortPre)
    (hpool : SynOpkPoolFor PoolHeap onExit pl ctx m bug07ChainCloneId)
    (ha : MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3264 ≤ rb0.sp.toNat)
    (hrem : 256 + synOpkProtocolOps.callStack + m.mallocStackNeed + m.freeStackNeed ≤ rem)
    (hprom_b : synOpkProtocolOps.promoteMatchingBounded [] (some sd))
    (hprom_m : synOpkProtocolOps.promoteMatch [] (some sd) pm.messageVersion.toNat
      pm.baseKey.serialize = some (true, [], some sd))
    (hrem_ik : sd.remoteIdentityPublic = pm.identityKey.serialize)
    (hshape : PromotedCloneShape sd) (hbnd_ss : SessionStructureCloneBounded sd)
    (hpa1 : mallocPhysCost 33 + synOpkProtocolOps.callPhys +
      SMALL_POOL_ENTRY_PHYS + vecU8ClonePhysCost sd.localIdentityPublic ≤ pa1)
    (hsa1 : mallocSlotsCost 33 + synOpkProtocolOps.callSlots +
      SMALL_POOL_ENTRY_SLOTS + vecU8CloneSlotsCost sd.localIdentityPublic ≤ sa1)
    (hr_sp : r0600.sp = rb0.sp - 0xcc0#64) (hr_x9 : r0600.x9 = a.ctPtr)
    (hr_x19 : r0600.x19 = a.futPtr) (hr_x23 : r0600.x23 = a.futPtr + 0xe0#64)
    (hr_x27 : r0600.x27 = a.futPtr + 0x4f2#64) (hr_x28 : r0600.x28 = a.cxPtr)
    (hsimd0 : SimdV10To15Eq rb0 r0600)
    (hcont : ∀ (r1660 : MachineRegs) (o1 : BitVec 64) (paP1 saP1 : Nat),
      r1660.sp = rb0.sp - 0xcc0#64 → r1660.x19 = a.futPtr → r1660.x26 = (rb0.sp - 0xcc0#64) + 0x350#64 →
      SimdV10To15Eq rb0 r1660 →
      pa1 - (mallocPhysCost 33 + synOpkProtocolOps.callPhys +
        SMALL_POOL_ENTRY_PHYS + vecU8ClonePhysCost sd.localIdentityPublic) ≤ paP1 →
      sa1 - (mallocSlotsCost 33 + synOpkProtocolOps.callSlots +
        SMALL_POOL_ENTRY_SLOTS + vecU8CloneSlotsCost sd.localIdentityPublic) ≤ saP1 →
      let spF := rb0.sp - 0xcc0#64
      Reaches onExit (pl.atomAddr bug07MdpAtom.id + 0x1660#64)
        (ctx ∗ regsOwn r1660 ∗ StackBelow spF rem ∗
          MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
          RustVecVecU8Own m.Block (a.futPtr + 0xe0#64) .full [] ∗
          SessionStructureOwn m.Block (a.futPtr + 0xf8#64) .full sd ∗
          ClonedVecParts m.Block o1 sd.localIdentityPublic ∗
          ptsToUninit a.futPtr 0x70 ∗ ptsToUninit (a.futPtr + 0x250#64) 0x48 ∗
          ptsToU32 (a.futPtr + 0x298#64) .full 2#32 ∗ ptsToUninit (a.futPtr + 0x29c#64) 0x24 ∗
          ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
          ptsToUninit spF 0x60 ∗ ptsToU64 (spF + 0x60#64) .full (a.futPtr + 0xf8#64) ∗
          ptsToU64 (spF + 0x68#64) .full (a.futPtr + 0xe0#64) ∗
          ptsToU64 (spF + 0x70#64) .full a.remoteAddrPtr ∗
          ptsToU64 (spF + 0x78#64) .full (a.ctPtr + 0xc8#64) ∗
          ptsToUninit (spF + 0x80#64) 0x18 ∗ ptsToU64 (spF + 0x98#64) .full a.localAddrPtr ∗
          ptsToU64 (spF + 0xa0#64) .full o1 ∗ ptsToUninit (spF + 0xa8#64) 8 ∗
          ptsToU64 (spF + 0xb0#64) .full a.ctPtr ∗
          ptsToU32 (spF + 0xb8#64) .full (pm.message.messageVersion.zeroExtend 32) ∗
          ptsToUninit (spF + 0xbc#64) 4 ∗ ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗
          ptsToU64 (spF + 0xc8#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
          ptsToU32 (spF + 0xd0#64) .full sd.sessionVersion ∗
          ptsToUninit (spF + 0xd4#64) 12 ∗ ptsToU64 (spF + 0xe0#64) .full a.pollSretPtr ∗
          ptsToUninit (spF + 0xe8#64) 0x298 ∗ ptsToU64 (spF + 0x380#64) .full a.remoteAddrPtr ∗
          ptsToUninit (spF + 0x388#64) 4 ∗ ptsToU8 (spF + 0x38c#64) .full 3#8 ∗
          ptsToUninit (spF + 0x38d#64) 3 ∗ ptsToU64 (spF + 0x390#64) .full (spF + 0x38c#64) ∗
          ptsToU64 (spF + 0x398#64) .full a.ctPtr ∗ ptsToU64 (spF + 0x3a0#64) .full (spF + 0x380#64) ∗
          ptsToU64 (spF + 0x3a8#64) .full 0#64 ∗ ptsToU64 (spF + 0x3b0#64) .full 8#64 ∗
          ptsToU64 (spF + 0x3b8#64) .full 0#64 ∗ ptsToUninit (spF + 0x3c0#64) 0x890 ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          PoolHeap paP1 saP1 ∗ Frame) post) :
    let spF := rb0.sp - 0xcc0#64
    Reaches onExit (pl.atomAddr bug07MdpAtom.id + 0x0600#64)
      (ctx ∗ regsOwn r0600 ∗ StackBelow spF rem ∗
        MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some sd) ∗
        ptsToUninit a.futPtr 0x70 ∗ ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗
        ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 0x6f ∗
        ptsToU64 (a.futPtr + 0x330#64) .full a.remoteAddrPtr ∗
        ptsToUninit (a.futPtr + 0x338#64) 0x50 ∗
        ptsToU64 (a.futPtr + 0x388#64) .full (a.ctPtr + 0xc8#64) ∗
        ptsToUninit (a.futPtr + 0x390#64) 0x162 ∗
        ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗ ptsToUninit (a.futPtr + 0x4f3#64) 0x2e5 ∗
        ptsToUninit spF 0xa0 ∗ ptsToU64 (spF + 0xa0#64) .full (a.futPtr + 0x398#64) ∗
        ptsToUninit (spF + 0xa8#64) 0x18 ∗ ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗
        ptsToUninit (spF + 0xc8#64) 8 ∗ ptsToU64 (spF + 0xd0#64) .full wD0 ∗
        ptsToUninit (spF + 0xd8#64) 8 ∗ ptsToU64 (spF + 0xe0#64) .full a.pollSretPtr ∗
        ptsToUninit (spF + 0xe8#64) 0xb68 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        m.Heap pa1 sa1 ∗ Frame) post := by
  intro spF
  rcases ha with ⟨_, _, _, _, _, hfut_bnd, _, _, _, _, _, hct_248, _⟩
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; clear * - hsp0 hf_le; bv_omega
  have hsp_lt : spF.toNat + 0xc50 ≤ 2 ^ 64 := by dsimp only [spF]; clear * - hf_le; bv_omega
  have h3c0_al : (spF + 0x3c0#64).toNat % 8 = 0 := by clear * - hspF_al hsp_lt; bv_omega
  have h3c0_56 : (spF + 0x3c0#64).toNat + 56 ≤ 2 ^ 64 := by clear * - hsp_lt; bv_omega
  have hmem_ok : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq bs) :=
    fun dq bs => memcpy_uninit_of_code dq bs hmc_sym hmc_code
  have hdealloc_ok := fun ptr req pa' sa' =>
    dealloc_no_refund_in_rt_ctx m ptr req pa' sa' hplR hrt hm
  -- 1. `b07Win0600Atom`: `PublicKey::serialize`, `promote_matching_session`, `dealloc`, `remote_identity_key`
  mdp_split_uninit (a.futPtr + 0x390#64)
    [1, 0x67, 8, 8, 8, 8, 8, 8, 0x40, 8, 8, 8, 8, 0x69, 1]
  mdp_split_uninit (spF + 0xa8#64) [8, 8, 8]
  mdp_split_uninit (spF + 0xe8#64) [0x2d8, 56, 0x858]
  dsimp only [PreKeySignalMessageOwn]; sym_open_inv as ⟨pad7Pm, _, hpad7Pm⟩
  refine reaches_with_sub bug07MdpAtom b07Win0600Atom 0x0600 0 hmdp hno_ven b07Win0600Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub0600 hven0600 => ?_
  have _ := hsub0600
  have _ := hven0600 b07Win0600Atom.id 0x34; have _ := hven0600 b07Win0600Atom.id 0x54
  have _ := hven0600 b07Win0600Atom.id 0x94; have _ := hven0600 b07Win0600Atom.id 0xc4
  have _ := hven0600 b07Win0600Atom.id 0xdc
  rw [regs_eq_of_fields r0600
    { r0600 with sp := spF, x9 := a.ctPtr, x19 := a.futPtr, x23 := a.futPtr + 0xe0#64,
                 x27 := a.futPtr + 0x4f2#64, x28 := a.cxPtr }
    (hsp := hr_sp) (h9 := hr_x9) (h19 := hr_x19) (h23 := hr_x23) (h27 := hr_x27) (h28 := hr_x28)]
  sym_steps to 0x34
  have hpa33 : mallocPhysCost 33 ≤ pa1 := by clear * - hpa1; omega
  have hsa33 : mallocSlotsCost 33 ≤ sa1 := by clear * - hsa1; omega
  have hser_st : 256 + m.mallocStackNeed ≤ rem := by clear * - hrem; omega
  sym_call (liftSubSymOk bug07MdpAtom.id b07Win0600Atom 0x0600
    (pext.public_key_serialize_ok (a.ctPtr + 0xa8#64) dqCt pm.baseKey pa1 sa1))
  have hcsPk := ‹CalleeSavedPreserved _ _›
  sym_bind_regs rPk
  have hsimdPk : SimdV10To15Eq rb0 rPk := mdp_simd_after_call hsimd0 hcsPk
  dsimp only [BoxSliceRegsOwn]; sym_open_inv as ⟨hbk63, hbk_nz, hbk_bnd, hbk_len⟩
  have hbk33 := publicKey_serialize_len pm.baseKey
  have hbk_ne0 : pm.baseKey.serialize.length ≠ 0 := by omega
  simp only [hbk_ne0, ↓reduceIte]
  rw [regs_eq_of_fields rPk { rPk with x1 := 33#64 } (h1 := by rw [hbk_len, hbk33])]
  mdp_split_uninit (spF + 0x3c0#64) [16, 40]
  sym_steps to 0x54
  have hpr_phys : synOpkProtocolOps.callPhys ≤ pa1 - mallocPhysCost 33 := by clear * - hpa1; omega
  have hpr_slots : synOpkProtocolOps.callSlots ≤ sa1 - mallocSlotsCost 33 := by clear * - hsa1; omega
  have hpr_stack : synOpkProtocolOps.callStack ≤ rem := by clear * - hrem; omega
  have hpmv_lt : pm.messageVersion.toNat < 256 := pm.messageVersion.isLt
  have hf_e0_ne : a.futPtr + 0xe0#64 ≠ 0#64 := by clear * - hfut_bnd; bv_omega
  have hbk33_bv : (33#64 : BitVec 64) = BitVec.ofNat 64 pm.baseKey.serialize.length := by rw [hbk33]
  sym_call (liftSubSymOk bug07MdpAtom.id b07Win0600Atom 0x0600
    (pext.session_record_promote_matching_ok (spF + 0x3c0#64) (a.futPtr + 0xe0#64) rPk.x0 .full
      [] (some sd) pm.messageVersion.toNat pm.baseKey.serialize
      (pa1 - mallocPhysCost 33) (sa1 - mallocSlotsCost 33)))
  have hcsPr := ‹CalleeSavedPreserved _ _›
  sym_bind_regs rPr
  have hsimdPr : SimdV10To15Eq rb0 rPr := mdp_simd_after_call hsimdPk hcsPr
  sym_open_inv as ⟨paPr, saPr, hpaPr, hsaPr⟩
  dsimp only [synOpkProtocolOps, cliProtocolOps] at hprom_m
  rw [hprom_m]; dsimp only [PromoteMatchingResultOwn, ↓reduceIte]
  sym_open_inv as ⟨prPad7, _, hprPad7⟩
  sym_steps to 0xc4
  sep_rw [forget_ptsTo_len rPk.x0 pm.baseKey.serialize 33 hbk33,
    Entails.of_eq (congrArg (m.Block rPk.x0) hbk33)]
  have hfree_rem : m.freeStackNeed ≤ rem := by clear * - hrem; omega
  sym_call (liftSubSymOk bug07MdpAtom.id b07Win0600Atom 0x0600 (hdealloc_ok rPk.x0 33 paPr saPr))
  have hcsDe3 := ‹CalleeSavedPreserved _ _›
  have hunp_sr := unpack_sessionRecordRaw_some m.Block (a.futPtr + 0xe0#64) sd
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hunp_sr
  refine reaches_apply_sub hunp_sr (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨hrec368⟩
  refine reaches_apply_sub (sessionStructure_peek_cap (a.futPtr + 0xf8#64) sd)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨cap0, RestSS, hcap63⟩
  sym_steps 4; sym_branch hcmn_ss
  · exact False.elim (Bool.eq_false_iff.mp (ofNat64_add_one_ne_zero hcap63) hcmn_ss)
  refine reaches_apply_sub (restore_ss_cap_wand m.Block (a.futPtr + 0xf8#64) cap0 sd RestSS)
    (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (spF + 0x3c9#64) 7 (by sep_frame; exact Entails.rfl) hprPad7 ?_
  mdp_forget [(spF + 0x3c0#64, 8), (spF + 0x3c8#64, 1)]
  mdp_merge_uninit (spF + 0x3c0#64) [8, 1, 7, 40]
  sym_steps to 0xdc
  have hrem_lt63 : sd.remoteIdentityPublic.length < 2 ^ 63 := by
    rw [hrem_ik]; simp [IdentityKey.serialize, PublicKey.serialize]
  sym_call (liftSubSymOk bug07MdpAtom.id b07Win0600Atom 0x0600
    (pext.session_state_remote_ik_ok (spF + 0x3c0#64) (a.futPtr + 0xf8#64) .full sd))
  have hcsRik := ‹CalleeSavedPreserved _ _›
  rw [hrem_ik, identityKey_serialize_isEmpty, decodeIdentityKey_serialize]
  simp only [Bool.false_eq_true, ↓reduceIte, Except.map]
  dsimp only [RemoteIkResultOwn, IdentityKeyAt]
  sym_open_inv as ⟨pad22Rik, _, hpad22Rik⟩
  sym_steps; sym_bind_regs r0de0
  have hsimd0de0 : SimdV10To15Eq rb0 r0de0 :=
    mdp_simd_after_call (mdp_simd_after_call hsimdPr hcsDe3) hcsRik
  mdp_exit_to bug07MdpAtom.id ctx 0x0de0#64
  -- 2. `b07Win0de0Atom`: unpack 32-byte key & `PublicKey::eq` = `true` -> `+0x13c0`
  dsimp only [PublicKeyAt]; sym_open_inv as ⟨_⟩
  have hpk32 : pm.identityKey.publicKey.bytes.toList.length = 32 := pm.identityKey.publicKey.bytes.property
  have hrik32 := split_ptsTo_32_4_2_8_8_8_2 (spF + 0x3c2#64) hpk32
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hrik32
  sep_rw [Entails.of_eq hrik32]
  mdp_split_uninit (spF + 0x3f8#64) [0x508, 4, 2, 0x16a, 8, 2, 0x1d6]
  refine reaches_with_sub bug07MdpAtom b07Win0de0Atom 0x0de0 0 hmdp hno_ven b07Win0de0Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub0de0 hven0de0 => ?_
  have _ := hsub0de0; have _ := hven0de0 b07Win0de0Atom.id 0x64
  sym_steps to 0x30
  mdp_forget [(spF + 0x3c0#64, 1), (spF + 0x3c1#64, 1), (spF + 0x3c2#64, 4), (spF + 0x3c6#64, 2),
    (spF + 0x3c8#64, 8), (spF + 0x3d0#64, 8), (spF + 0x3d8#64, 8), (spF + 0x3e0#64, 2)]
  mdp_merge_uninit (spF + 0x3c0#64) [1, 1, 4, 2, 8, 8, 8]
  mdp_split_uninit (spF + 0x3c0#64) [4, 2, 8, 8, 8, 2]
  sym_steps to 0x64
  have hjoin_rem :
      (ptsTo (spF + 0x3c0#64) .full (leBytes32 (word32OfBytesLE pm.identityKey.publicKey.bytes.toList 0)) ∗
        ptsTo (spF + 0x3c4#64) .full (leBytes16 (word16OfBytesLE (pm.identityKey.publicKey.bytes.toList.drop 4) 0)) ∗
        ptsTo (spF + 0x3c6#64) .full (leBytes64 (word64OfBytesLE (pm.identityKey.publicKey.bytes.toList.drop 6) 0)) ∗
        ptsTo (spF + 0x3ce#64) .full (leBytes64 (word64OfBytesLE (pm.identityKey.publicKey.bytes.toList.drop 14) 0)) ∗
        ptsTo (spF + 0x3d6#64) .full (leBytes64 (word64OfBytesLE (pm.identityKey.publicKey.bytes.toList.drop 22) 0)) ∗
        ptsTo (spF + 0x3de#64) .full (leBytes16 (word16OfBytesLE (pm.identityKey.publicKey.bytes.toList.drop 30) 0))) ⊢
      PublicKeyAt (spF + 0x3c0#64) .full pm.identityKey.publicKey := by
    have hj := (split_ptsTo_32_4_2_8_8_8_2 (spF + 0x3c0#64) hpk32).symm
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hj ⊢
    dsimp only [PublicKeyAt]
    rw [pure_eq_emp (by clear * - hsp_lt; bv_omega), emp_sepConj, ← hj]
    dsimp only [ptsToU16, ptsToU32, ptsToU64]; exact Entails.rfl
  refine reaches_apply_sub hjoin_rem
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  have hpk_ct : ptsTo (a.ctPtr + 0xc8#64) dqCt pm.identityKey.publicKey.bytes.toList ⊢
      PublicKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey.publicKey := by
    dsimp only [PublicKeyAt]; rw [pure_eq_emp (by clear * - hct_248; bv_omega), emp_sepConj]; exact Entails.rfl
  refine reaches_apply_sub hpk_ct (by sep_frame; exact Entails.rfl) ?_
  sym_call (liftSubSymOk bug07MdpAtom.id b07Win0de0Atom 0x0de0
    (pext.public_key_eq_ok (a.ctPtr + 0xc8#64) (spF + 0x3c0#64) dqCt .full
      pm.identityKey.publicKey pm.identityKey.publicKey))
  have hcsEq := ‹CalleeSavedPreserved _ _›
  sym_bind_regs rEq
  have hsimdEq : SimdV10To15Eq rb0 rEq := mdp_simd_after_call hsimd0de0 hcsEq
  sym_open_inv as ⟨hx0_eq⟩
  rw [regs_eq_of_fields rEq { rEq with x0 := 1#64 } (h0 := by simpa [beq_self_eq_true] using hx0_eq)]
  sym_steps; sym_bind_regs r13c0
  have hsimd13c0 : SimdV10To15Eq rb0 r13c0 := simdV10To15Eq_upd hsimdEq
  mdp_exit_to bug07MdpAtom.id ctx 0x13c0#64
  -- 3. `b07Win13c0Atom`: `drop_glue<ppi>`, `pko = 2`, `errs = []`, `closureEnv`, clone `localIdentityPublic`
  have hpk_bk : ptsTo (a.ctPtr + 0xa8#64) dqCt pm.baseKey.bytes.toList ⊢
      PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey := by
    dsimp only [PublicKeyAt]; rw [pure_eq_emp (by clear * - hct_248; bv_omega), emp_sepConj]; exact Entails.rfl
  refine reaches_apply_sub hpk_bk (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (repack_pksm_own hct_248 hpad7Pm)
    (by dsimp only [IdentityKeyAt]; sep_frame; exact Entails.rfl) ?_
  dsimp only [PublicKeyAt]; sym_open_inv as ⟨_⟩
  refine reaches_forget_ptsTo (spF + 0x3c0#64) 32 (by sep_frame; exact Entails.rfl) hpk32 ?_
  refine reaches_forget_ptsTo (spF + 0x3e2#64) 22 (by sep_frame; exact Entails.rfl) hpad22Rik ?_
  mdp_forget [(spF + 0x900#64, 4), (spF + 0x904#64, 2), (spF + 0xa70#64, 8), (spF + 0xa78#64, 2),
    (a.futPtr + 0x4f1#64, 1)]
  mdp_forget_u64s (a.futPtr + 0x3f8#64) [_, _, _, _, _, _]
  mdp_forget_u64s (a.futPtr + 0x468#64) [_, _, _, _]
  mdp_merge_uninit (spF + 0x3c0#64) [32, 2, 22, 0x508, 4, 2, 0x16a, 8, 2, 0x1d6]
  mdp_merge_uninit (a.futPtr + 0x391#64) [0x67, 48, 0x40, 32, 0x69, 1]
  mdp_split_uninit (a.futPtr + 0x250#64) [8, 8, 8, 4, 4, 8, 8, 0x18, 16, 4, 0x14]
  mdp_split_uninit spF [0x60, 16, 16, 0x18, 8]
  mdp_split_uninit (spF + 0xb8#64) [4, 4]
  mdp_split_uninit (spF + 0xe8#64) [0x298, 8, 4, 1, 3, 8, 8, 8, 8, 8, 8]
  have hcp : synOpkProtocolOps.callPhys = 5500000 := rfl
  have hcs_o : synOpkProtocolOps.callSlots = 896 := rfl
  let paP0 := paPr - SMALL_POOL_ENTRY_PHYS
  let saP0 := saPr - SMALL_POOL_ENTRY_SLOTS
  have henter_p : m.Heap paPr saPr ⊢ PoolHeap paP0 saP0 := by
    rw [show paPr = paP0 + SMALL_POOL_ENTRY_PHYS from
          (Nat.sub_add_cancel (by clear * - hpa1 hpaPr hcp; omega)).symm,
        show saPr = saP0 + SMALL_POOL_ENTRY_SLOTS from
          (Nat.sub_add_cancel (by clear * - hsa1 hsaPr hcs_o; omega)).symm]
    exact hpool.enter paP0 saP0
  refine reaches_apply_sub henter_p (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (sessionStructure_peek_cap (a.futPtr + 0xf8#64) sd)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨cap1, RestSS1, hcap1_63⟩
  refine reaches_apply_sub (pksm_peek_msgVer m.Block a.ctPtr dqCt pm innerAddrs)
    (by sep_frame; exact Entails.rfl) ?_
  have hp70 := ptsToU64_pair_eq (a.futPtr + 0x70#64) a.ctPtr a.remoteAddrPtr
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp70
  dsimp only [MdpArgsBlock]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [hp70]
  refine reaches_with_sub bug07MdpAtom b07Win13c0Atom 0x13c0 0 hmdp hno_ven b07Win13c0Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub13c0 hven13c0 => ?_
  have _ := hsub13c0
  have _ := hven13c0 b07Win13c0Atom.id 0x4c; have _ := hven13c0 b07Win13c0Atom.id 0x150
  have _ := hven13c0 b07Win13c0Atom.id 0x15c; have _ := hven13c0 b07Win13c0Atom.id 0x170
  sym_steps to 0x4c
  rw [show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)) = 1#8 from rfl]
  have hdppi_st : (48 : Nat) ≤ rem := by clear * - hrem; omega
  sym_call (liftSubAtomOk bug07MdpAtom.id b07Win13c0Atom 0x13c0
    (b07_drop_ppi_ok (a.futPtr + 0x398#64) .full 1#8 hdppi))
  have hcsPpi := ‹CalleeSavedPreserved _ _›
  sym_steps to 0xcc
  have hp258 := ptsToU64_pair_eq (a.futPtr + 0x258#64)
    (((2#64 : BitVec 64) &&& ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 56 - 1) <<< 8)) |||
      (((((BitVec.zeroExtend 64 (BitVec.truncate 32 2#64)) ||| (r13c0.x22 <<< 32)) >>> 8) &&&
        BitVec.ofNat 64 (Nat.shiftLeft 1 56 - 1)) <<< 8))
    (((0#64 : BitVec 64) &&& ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) <<< 32)) |||
      ((r13c0.x24 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)) <<< 32))
  dsimp only [ptsToU64] at hp258; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp258
  sep_rw [hp258]
  sym_steps to 0x134; sym_branch hcmn1
  · exact False.elim (Bool.eq_false_iff.mp (ofNat64_add_one_ne_zero hcap1_63) hcmn1)
  refine reaches_apply_sub (restore_ss_cap_wand m.Block (a.futPtr + 0xf8#64) cap1 sd RestSS1)
    (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (sepImp_mp_swap (ptsToU8 (a.ctPtr + 0x70#64) dqCt pm.message.messageVersion)
      (PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs))
    (by dsimp only [ptsToU8]; sep_frame; exact Entails.rfl) ?_
  have hd0_sp := (ptsToU32_pair_u64 (spF + 0xd0#64) wD0).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hd0_sp
  sep_rw [Entails.of_eq hd0_sp]
  mdp_forget [(spF + 0xd0#64, 4), (spF + 0xd4#64, 4)]
  rcases hshape with ⟨h1_ne, _⟩
  have h10 : sd.localIdentityPublic.length ≠ 0 := by intro h; exact h1_ne (List.eq_nil_of_length_eq_zero h)
  have h1m : sd.localIdentityPublic.length ≤ MAX_MALLOC_REQ := hbnd_ss.1
  have h1_63 : sd.localIdentityPublic.length < 2 ^ 63 := lt_of_le_of_lt h1m max_malloc_req_lt_pow63
  have h1_p_le : mallocPhysCost sd.localIdentityPublic.length ≤ paP0 := by
    unfold vecU8ClonePhysCost at hpa1; simp only [h10, ↓reduceIte] at hpa1
    clear * - hpa1 hpaPr hcp; dsimp only [paP0]; omega
  have h1_s_le : mallocSlotsCost sd.localIdentityPublic.length ≤ saP0 := by
    unfold vecU8CloneSlotsCost at hsa1; simp only [h10, ↓reduceIte] at hsa1
    clear * - hsa1 hsaPr hcs_o; dsimp only [saP0]; omega
  dsimp only [SessionStructureOwn]; sym_open_inv as ⟨hss344⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [unpack_rustVecU8_nonempty m.Block (a.futPtr + 0xf8#64) sd.localIdentityPublic h10]
  sym_open_inv as ⟨b1, hbnd1⟩
  mdp_clone_nonempty_vec bug07MdpAtom.id b07Win13c0Atom 0x13c0 5 4 hplR hrt hpool hmem_ok
    sd.localIdentityPublic b1 h10 h1m hbnd1 paP0 saP0 o1 ho1_ne ho1_bnd hcs_s1 hcs_a1 hcs_m1
  sym_steps; sym_bind_regs r1660
  have hsimd1660 : SimdV10To15Eq rb0 r1660 :=
    mdp_simd_after_call (mdp_simd_after_call (mdp_simd_after_call
      (mdp_simd_after_call hsimd13c0 hcsPpi) hcs_s1) hcs_a1) hcs_m1
  mdp_exit_to bug07MdpAtom.id ctx 0x1660#64
  refine reaches_apply_sub
    (repack_vec_nonempty m.Block (a.futPtr + 0xf8#64) b1 o1 h10 h1_63 ho1_ne ho1_bnd)
    (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  have hss_r := repack_sessionStructure_raw m.Block (a.futPtr + 0xf8#64) sd hss344
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hss_r
  refine reaches_apply_sub hss_r (by sep_frame; exact Entails.rfl) ?_
  sep_rw [← hp70]
  have hp60_unp := (ptsToU64_pair_eq (spF + 0x60#64) (a.futPtr + 0xf8#64) ((a.futPtr + 0xf8#64) - 0x18#64)).symm
  have hp70s_unp := (ptsToU64_pair_eq (spF + 0x70#64) a.remoteAddrPtr (a.ctPtr + 0xc8#64)).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp60_unp hp70s_unp
  sep_rw [hp60_unp, hp70s_unp]
  rw [show (a.futPtr + 0xf8#64) - 0x18#64 = a.futPtr + 0xe0#64 by bv_omega]
  simp only [leBytes128_append64]
  have hpko_298 := split_pko16_u32 (a.futPtr + 0x298#64) _
    (((0#64 : BitVec 64) &&& ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) <<< 32)) |||
      ((r13c0.x24 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)) <<< 32))
    (b07_pko_word_low32 r13c0.x22)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpko_298
  sep_rw [hpko_298]
  mdp_forget [(a.futPtr + 0x250#64, 8), (a.futPtr + 0x258#64, 16), (a.futPtr + 0x268#64, 4),
    (a.futPtr + 0x26c#64, 4), (a.futPtr + 0x270#64, 8), (a.futPtr + 0x278#64, 8),
    (a.futPtr + 0x29c#64, 12), (a.futPtr + 0x2a8#64, 4), (a.futPtr + 0x330#64, 8),
    (a.futPtr + 0x388#64, 8), (a.futPtr + 0x390#64, 1), (a.futPtr + 0x4f2#64, 1)]
  mdp_merge_uninit (a.futPtr + 0x250#64) [8, 16, 4, 4, 8, 8, 0x18]
  mdp_merge_uninit (a.futPtr + 0x29c#64) [12, 4, 0x14]
  mdp_merge_uninit (a.futPtr + 0x2c1#64) [0x6f, 8, 0x50, 8, 1, 0x161, 1, 0x2e5]
  mdp_merge_uninit (spF + 0xd4#64) [4, 8]
  exact Reaches.mono_pre
    (by dsimp only [MdpArgsBlock, spF, ptsToU8, ptsToU32, ptsToU64]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel)
    (hcont r1660 o1 (paP0 - mallocPhysCost sd.localIdentityPublic.length)
      (saP0 - mallocSlotsCost sd.localIdentityPublic.length)
      rfl rfl rfl hsimd1660
      (by unfold vecU8ClonePhysCost; simp only [h10, ↓reduceIte]; clear * - hpaPr hcp; dsimp only [paP0]; omega)
      (by unfold vecU8CloneSlotsCost; simp only [h10, ↓reduceIte]; clear * - hsaPr hcs_o; dsimp only [saP0]; omega))

/-! ## 3. Stage 2 (`+0x1660 -> +0x2b10`): Clone Remaining `SessionStructure` & `try_decrypt_with_state` = `.err` -/

/-- Stage 2a (`+0x1660 -> +0x17e0`): clones `remoteIdentityPublic`, `rootKey`, `senderChain`, and
`receiverChains = [rc]` inside `b07Win1660Atom`. -/
private theorem b07_stage2a_clone_head_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpArgs)
    (PoolHeap : Nat → Nat → SepProp) {Frame : SepProp} {post : BitVec 64 → SepProp}
    {rb0 r1660 : MachineRegs} {rem paP1 saP1 : Nat}
    {sd : ProtoSessionData} {sc rc : ProtoChainData}
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hmc_sym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hmc_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hmdp : ctx ⊢ CodeAtomLoaded bug07MdpAtom pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hpool : SynOpkPoolFor PoolHeap onExit pl ctx m bug07ChainCloneId)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3264 ≤ rb0.sp.toNat)
    (hrem : 256 + m.mallocStackNeed ≤ rem)
    (h20 : sd.remoteIdentityPublic.length ≠ 0) (h30 : sd.rootKey.length ≠ 0)
    (h2m : sd.remoteIdentityPublic.length ≤ MAX_MALLOC_REQ)
    (h3m : sd.rootKey.length ≤ MAX_MALLOC_REQ)
    (hsc_b : ProtoChainCloneBounded sc) (hrc_b0 : ProtoChainCloneBounded rc)
    (hpa1 : mallocPhysCost sd.remoteIdentityPublic.length + mallocPhysCost sd.rootKey.length +
      amortizedProtoChainClonePhys sc + mallocPhysCost 104 + amortizedProtoChainClonePhys rc ≤ paP1)
    (hsa1 : mallocSlotsCost sd.remoteIdentityPublic.length + mallocSlotsCost sd.rootKey.length +
      amortizedProtoChainCloneSlots sc + mallocSlotsCost 104 + amortizedProtoChainCloneSlots rc ≤ saP1)
    (hr_sp : r1660.sp = rb0.sp - 0xcc0#64) (hr_x19 : r1660.x19 = a.futPtr)
    (hr_x26 : r1660.x26 = (rb0.sp - 0xcc0#64) + 0x350#64) (hsimd1 : SimdV10To15Eq rb0 r1660)
    (hcont : ∀ (r17e0 : MachineRegs) (o2 o3 rcOut : BitVec 64) (scBs : List (BitVec 8)),
      r17e0.sp = rb0.sp - 0xcc0#64 → r17e0.x19 = a.futPtr →
      r17e0.x23 = BitVec.ofNat 64 sd.remoteIdentityPublic.length →
      r17e0.x24 = BitVec.ofNat 64 sd.rootKey.length → r17e0.x25 = rcOut →
      SimdV10To15Eq rb0 r17e0 →
      rcOut ≠ 0#64 → rcOut.toNat % 8 = 0 → rcOut.toNat + 104 ≤ 2 ^ 64 → scBs.length = 104 →
      let spF := rb0.sp - 0xcc0#64
      let paP6 := paP1 - mallocPhysCost sd.remoteIdentityPublic.length -
        mallocPhysCost sd.rootKey.length - amortizedProtoChainClonePhys sc -
        mallocPhysCost 104 - amortizedProtoChainClonePhys rc
      let saP6 := saP1 - mallocSlotsCost sd.remoteIdentityPublic.length -
        mallocSlotsCost sd.rootKey.length - amortizedProtoChainCloneSlots sc -
        mallocSlotsCost 104 - amortizedProtoChainCloneSlots rc
      Reaches onExit (pl.atomAddr bug07MdpAtom.id + 0x17e0#64)
        (ctx ∗ regsOwn r17e0 ∗ StackBelow spF rem ∗
          RustVecU8Own m.Block (a.futPtr + 0x110#64) .full sd.remoteIdentityPublic ∗
          RustVecU8Own m.Block (a.futPtr + 0x128#64) .full sd.rootKey ∗
          VecProtoChainOwn m.Block (a.futPtr + 0x140#64) .full [rc] ∗
          ProtoChainOwn m.Block (a.futPtr + 0x188#64) .full sc ∗
          ptsToU32 (a.futPtr + 0x244#64) .full sd.previousCounter ∗
          ClonedVecParts m.Block o2 sd.remoteIdentityPublic ∗
          ClonedVecParts m.Block o3 sd.rootKey ∗
          ProtoChainOwn m.Block rcOut .full rc ∗ m.Block rcOut 104 ∗
          ((ptsToU64 (spF + 0xb00#64) .full (word64OfBytesLE scBs 0) ∗
            Words96At (spF + 0xb08#64) (scBs.drop 8)) -∗
            ProtoChainOwn m.Block (spF + 0xb00#64) .full sc) ∗
          ptsToU64 (spF + 0x30#64) .full (BitVec.ofNat 64 sd.remoteIdentityPublic.length) ∗
          ptsToU64 (spF + 0x40#64) .full 1#64 ∗
          ptsToU64 (spF + 0x48#64) .full (word64OfBytesLE scBs 0) ∗
          ptsToU64 (spF + 0x50#64) .full o3 ∗
          ptsToU32 (spF + 0x5c#64) .full sd.previousCounter ∗
          ptsToU64 (spF + 0x80#64) .full o2 ∗ ptsToUninit (spF + 0x3c0#64) 104 ∗
          ptsTo (spF + 0x910#64) .full
            (leBytes128 (word128OfBytesLE (scBs.drop 8) 0) ++
              leBytes128 (word128OfBytesLE ((scBs.drop 8).drop 16) 0)) ∗
          ptsTo (spF + 0x930#64) .full
            (leBytes128 (word128OfBytesLE ((scBs.drop 8).drop 32) 0) ++
              leBytes128 (word128OfBytesLE ((scBs.drop 8).drop 48) 0)) ∗
          ptsTo (spF + 0x950#64) .full
            (leBytes128 (word128OfBytesLE ((scBs.drop 8).drop 64) 0) ++
              leBytes128 (word128OfBytesLE ((scBs.drop 8).drop 80) 0)) ∗
          PoolHeap paP6 saP6 ∗ Frame) post) :
    let spF := rb0.sp - 0xcc0#64
    Reaches onExit (pl.atomAddr bug07MdpAtom.id + 0x1660#64)
      (ctx ∗ regsOwn r1660 ∗ StackBelow spF rem ∗
        RustVecU8Own m.Block (a.futPtr + 0x110#64) .full sd.remoteIdentityPublic ∗
        RustVecU8Own m.Block (a.futPtr + 0x128#64) .full sd.rootKey ∗
        VecProtoChainOwn m.Block (a.futPtr + 0x140#64) .full [rc] ∗
        ProtoChainOwn m.Block (a.futPtr + 0x188#64) .full sc ∗
        ptsToU32 (a.futPtr + 0x244#64) .full sd.previousCounter ∗
        ptsToUninit (spF + 0x30#64) 8 ∗ ptsToUninit (spF + 0x40#64) 8 ∗
        ptsToUninit (spF + 0x48#64) 8 ∗ ptsToUninit (spF + 0x50#64) 8 ∗
        ptsToUninit (spF + 0x5c#64) 4 ∗ ptsToUninit (spF + 0x80#64) 8 ∗
        ptsToUninit (spF + 0x3c0#64) 104 ∗ ptsToUninit (spF + 0x910#64) 32 ∗
        ptsToUninit (spF + 0x930#64) 32 ∗ ptsToUninit (spF + 0x950#64) 32 ∗
        PoolHeap paP1 saP1 ∗ Frame) post := by
  intro spF
  have hlt63 := max_malloc_req_lt_pow63
  have h2_63 : sd.remoteIdentityPublic.length < 2 ^ 63 := lt_of_le_of_lt h2m hlt63
  have h3_63 : sd.rootKey.length < 2 ^ 63 := lt_of_le_of_lt h3m hlt63
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; clear * - hsp0 hf_le; bv_omega
  have hsp_lt : spF.toNat + 0xc50 ≤ 2 ^ 64 := by dsimp only [spF]; clear * - hf_le; bv_omega
  have hmem_ok : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq bs) :=
    fun dq bs => memcpy_uninit_of_code dq bs hmc_sym hmc_code
  sep_rw [unpack_rustVecU8_nonempty m.Block (a.futPtr + 0x110#64) sd.remoteIdentityPublic h20]
  sym_open_inv as ⟨b2, hbnd2⟩
  sep_rw [unpack_rustVecU8_nonempty m.Block (a.futPtr + 0x128#64) sd.rootKey h30]
  sym_open_inv as ⟨b3, hbnd3⟩
  refine reaches_apply_sub (protoChain_peek_cap m.Block (a.futPtr + 0x188#64) sc)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨scCap, hscCap63⟩
  dsimp only [VecProtoChainOwn]
  sym_open_inv as ⟨rcSrcCap, rcSrcBuf, hrc24, hrcLe, hrcCap63, hrc104Cap, hrcSrcNe, hrcSrcAl, hrcSrcBnd⟩
  have hrcSrcCapNe : rcSrcCap ≠ 0 := by simp at hrcLe; omega
  simp only [hrcSrcCapNe, List.length_singleton, ↓reduceIte]
  dsimp only [ProtoChainSliceOwn]; rw [sepConj_emp]
  refine reaches_with_sub bug07MdpAtom b07Win1660Atom 0x1660 0 hmdp hno_ven b07Win1660Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub1660 hven1660 => ?_
  have _ := hsub1660
  have _ := hven1660 b07Win1660Atom.id 0x10; have _ := hven1660 b07Win1660Atom.id 0x1c
  have _ := hven1660 b07Win1660Atom.id 0x30; have _ := hven1660 b07Win1660Atom.id 0x4c
  have _ := hven1660 b07Win1660Atom.id 0x58; have _ := hven1660 b07Win1660Atom.id 0x6c
  have _ := hven1660 b07Win1660Atom.id 0x98; have _ := hven1660 b07Win1660Atom.id 0xf0
  have _ := hven1660 b07Win1660Atom.id 0xfc; have _ := hven1660 b07Win1660Atom.id 0x134
  rw [regs_eq_of_fields r1660 { r1660 with sp := spF, x19 := a.futPtr, x26 := spF + 0x350#64 }
    (hsp := hr_sp) (h19 := hr_x19) (h26 := hr_x26)]
  mdp_clone_nonempty_vec bug07MdpAtom.id b07Win1660Atom 0x1660 3 4 hplR hrt hpool hmem_ok
    sd.remoteIdentityPublic b2 h20 h2m hbnd2 paP1 saP1 o2 ho2_ne ho2_bnd hcs_s2 hcs_a2 hcs_m2
  let paP2 := paP1 - mallocPhysCost sd.remoteIdentityPublic.length
  let saP2 := saP1 - mallocSlotsCost sd.remoteIdentityPublic.length
  mdp_clone_nonempty_vec bug07MdpAtom.id b07Win1660Atom 0x1660 3 4 hplR hrt hpool hmem_ok
    sd.rootKey b3 h30 h3m hbnd3 paP2 saP2 o3 ho3_ne ho3_bnd hcs_s3 hcs_a3 hcs_m3
  let paP3 := paP2 - mallocPhysCost sd.rootKey.length
  let saP3 := saP2 - mallocSlotsCost sd.rootKey.length
  sym_steps 6; sym_branch hcmn_sc
  · exact False.elim (Bool.eq_false_iff.mp (ofNat64_add_one_ne_zero hscCap63) hcmn_sc)
  refine reaches_apply_sub (sepImp_mp_swap (ptsToU64 (a.futPtr + 0x188#64) .full (BitVec.ofNat 64 scCap))
      (ProtoChainOwn m.Block (a.futPtr + 0x188#64) .full sc))
    (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  sym_steps 2
  have h3c0_104 : (spF + 0x3c0#64).toNat + 104 ≤ 2 ^ 64 := by clear * - hsp_lt; bv_omega
  have hsc_p : amortizedProtoChainClonePhys sc ≤ paP3 := by clear * - hpa1; dsimp only [paP3, paP2]; omega
  have hsc_s : amortizedProtoChainCloneSlots sc ≤ saP3 := by clear * - hsa1; dsimp only [saP3, saP2]; omega
  sym_call (liftSubAtomOk bug07MdpAtom.id b07Win1660Atom 0x1660
    (hpool.chain_clone_ok m.Block (spF + 0x3c0#64) (a.futPtr + 0x188#64) .full sc paP3 saP3))
  have hcs_sc := ‹CalleeSavedPreserved _ _›
  refine reaches_apply_sub
    (reloc_protoChain m.Block .full sc (spF + 0x3c0#64) (spF + 0xb00#64) (by clear * - hsp_lt; bv_omega))
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨scBs, hscBs⟩
  sep_rw [Entails.of_eq (reloc_sc_split_104 (spF + 0x3c0#64) hscBs),
    sc_wand_split_104 m.Block (spF + 0xb00#64) sc hscBs]
  dsimp only [Words96At]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps 13
  let paP4 := paP3 - amortizedProtoChainClonePhys sc
  let saP4 := saP3 - amortizedProtoChainCloneSlots sc
  mdp_forget [(spF + 0x3c0#64, 8), (spF + 0x3c8#64, 16), (spF + 0x3d8#64, 16),
    (spF + 0x3e8#64, 16), (spF + 0x3f8#64, 16), (spF + 0x408#64, 16), (spF + 0x418#64, 16)]
  mdp_merge_uninit (spF + 0x3c0#64) [8, 16, 16, 16, 16, 16, 16]
  sym_steps 8
  sym_call (liftSubSymOk bug07MdpAtom.id b07Win1660Atom 0x1660 (rust_no_alloc_shim_in_runtime_ctx hplR hrt))
  have hcs_src := ‹CalleeSavedPreserved _ _›
  sym_steps 2
  have hrc1 : 1 ≤ (1#64 * BitVec.zeroExtend 64 (BitVec.truncate 32 104#64)).toNat := by decide
  have hrc2 : (1#64 * BitVec.zeroExtend 64 (BitVec.truncate 32 104#64)).toNat ≤ MAX_MALLOC_REQ := by decide
  have hrc3 : (BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)).toNat ≤ 16 := by decide
  have hrc4 : (BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)).toNat ≤
      (1#64 * BitVec.zeroExtend 64 (BitVec.truncate 32 104#64)).toNat := by decide
  have hrc5 : mallocPhysCost (1#64 * BitVec.zeroExtend 64 (BitVec.truncate 32 104#64)).toNat ≤ paP4 := by
    change mallocPhysCost 104 ≤ paP4; clear * - hpa1; dsimp only [paP4, paP3, paP2]; omega
  have hrc6 : mallocSlotsCost (1#64 * BitVec.zeroExtend 64 (BitVec.truncate 32 104#64)).toNat ≤ saP4 := by
    change mallocSlotsCost 104 ≤ saP4; clear * - hsa1; dsimp only [saP4, saP3, saP2]; omega
  sym_call (liftSubSymOk bug07MdpAtom.id b07Win1660Atom 0x1660 (hpool.alloc_std_ok paP4 saP4))
  have hcs_arc := ‹CalleeSavedPreserved _ _›
  sym_bind_regs rArc; let rcOut := rArc.x0
  rw [show (1#64 * BitVec.zeroExtend 64 (BitVec.truncate 32 104#64)).toNat = 104 by decide]
  refine reaches_strip_alloc_pure (o := rcOut) (n := 104)
    (by sep_frame; exact Entails.rfl) fun hrcOut_ne hrcOut_al hrcOut_bnd => ?_
  sym_branch hcbz_rc
  · exact False.elim (hrcOut_ne (by simpa using hcbz_rc))
  mdp_split_uninit rcOut [32, 16, 32, 16, 8]
  sym_steps 13
  let paP5 := paP4 - mallocPhysCost 104
  let saP5 := saP4 - mallocSlotsCost 104
  have hrc_p : amortizedProtoChainClonePhys rc ≤ paP5 := by
    clear * - hpa1; dsimp only [paP5, paP4, paP3, paP2]; omega
  have hrc_s : amortizedProtoChainCloneSlots rc ≤ saP5 := by
    clear * - hsa1; dsimp only [saP5, saP4, saP3, saP2]; omega
  sym_call (liftSubAtomOk bug07MdpAtom.id b07Win1660Atom 0x1660
    (hpool.chain_clone_ok m.Block (spF + 0x3c0#64) rcSrcBuf .full rc paP5 saP5))
  have hcs_rc := ‹CalleeSavedPreserved _ _›
  refine reaches_apply_sub (reloc_protoChain m.Block .full rc (spF + 0x3c0#64) rcOut hrcOut_bnd)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨rcBs, hrcBs⟩
  sep_rw [ptsTo_eq_words104 (spF + 0x3c0#64) hrcBs]
  dsimp only [Words104At, Words96At]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hrc_pair1 := ptsToU128_pair_eq (spF + 0x3d0#64)
    (word128OfBytesLE ((rcBs.take 96).drop 0x10) 0) (word128OfBytesLE ((rcBs.take 96).drop 0x20) 0)
  have hrc_pair2 := ptsToU128_pair_eq (spF + 0x3f0#64)
    (word128OfBytesLE ((rcBs.take 96).drop 0x30) 0) (word128OfBytesLE ((rcBs.take 96).drop 0x40) 0)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hrc_pair1 hrc_pair2
  sep_rw [Entails.of_eq hrc_pair1, Entails.of_eq hrc_pair2]
  sym_steps 17; sym_bind_regs r17e0
  have hsimd_17e0 : SimdV10To15Eq rb0 r17e0 :=
    mdp_simd_after_call (mdp_simd_after_call (mdp_simd_after_call (mdp_simd_after_call
      (mdp_simd_after_call (mdp_simd_after_call (mdp_simd_after_call (mdp_simd_after_call
        (mdp_simd_after_call (mdp_simd_after_call hsimd1 hcs_s2) hcs_a2) hcs_m2)
        hcs_s3) hcs_a3) hcs_m3) hcs_sc) hcs_src) hcs_arc) hcs_rc
  mdp_exit_to bug07MdpAtom.id ctx 0x17e0#64
  refine reaches_apply_sub (pack_cloned_rc_104 m.Block rcOut rc hrcBs)
    (by dsimp only [ptsToU128, ptsToU64]; sep_frame; exact Entails.rfl) ?_
  mdp_forget [(spF + 0x3c0#64, 16), (spF + 0x3d0#64, 32), (spF + 0x3f0#64, 32),
    (spF + 0x410#64, 16), (spF + 0x420#64, 8)]
  mdp_merge_uninit (spF + 0x3c0#64) [16, 32, 32, 16, 8]
  refine reaches_apply_sub
    (repack_vec_nonempty m.Block (a.futPtr + 0x110#64) b2 o2 h20 h2_63 ho2_ne ho2_bnd)
    (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub
    (repack_vec_nonempty m.Block (a.futPtr + 0x128#64) b3 o3 h30 h3_63 ho3_ne ho3_bnd)
    (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  have hrc_r := repack_rc_singleton m.Block (a.futPtr + 0x140#64) rcSrcBuf rcSrcCap rc
    hrc24 (by simp at hrcLe; omega) hrcCap63 hrc104Cap hrcSrcNe hrcSrcAl hrcSrcBnd
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hrc_r
  refine reaches_apply_sub hrc_r
    (by dsimp only [ptsToU64]; simp only [Nat.mul_one]; sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre
    (by dsimp only [spF, Words96At, ptsToU128, ptsToU64, ptsToU32]
        simp only [BitVec.add_assoc, BitVec.reduceAdd, List.drop_drop, Nat.reduceAdd]; sep_perm)
    (hcont r17e0 o2 o3 rcOut scBs rfl rfl rfl (by dsimp only [r17e0]) (by dsimp only [r17e0])
      hsimd_17e0 hrcOut_ne (by omega) hrcOut_bnd hscBs)

/-- Stage 2b1 (`+0x17e0 -> +0x193c`): clones `pendingPreKey = some ppk`, `pendingKyberPreKey = some pkp`,
`aliceBaseKey`, and `pqRatchetState` (`b07Win17e0Atom`), repacks the `futPtr` fields, and exits
`SynOpkPool`. -/
private theorem b07_stage2b1_clone_tail_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpArgs)
    (PoolHeap : Nat → Nat → SepProp) {Frame : SepProp} {post : BitVec 64 → SepProp}
    {rb0 r17e0 : MachineRegs} {rem paP6 saP6 : Nat} {rcOut : BitVec 64}
    {sd : ProtoSessionData} {ppk : ProtoPendingPreKeyData} {pkp : ProtoPendingKyberData}
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hmc_sym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hmc_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hmdp : ctx ⊢ CodeAtomLoaded bug07MdpAtom pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hpool : SynOpkPoolFor PoolHeap onExit pl ctx m bug07ChainCloneId)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hrem : 256 + m.mallocStackNeed ≤ rem)
    (h50 : sd.aliceBaseKey.length ≠ 0) (h60 : sd.pqRatchetState.length ≠ 0)
    (hppk0 : ppk.baseKey.length ≠ 0) (hpkp0 : pkp.ciphertext.length ≠ 0)
    (hppk_b : ppk.baseKey.length ≤ MAX_MALLOC_REQ)
    (hpkp_b : pkp.ciphertext.length ≤ MAX_MALLOC_REQ)
    (h5m : sd.aliceBaseKey.length ≤ MAX_MALLOC_REQ)
    (h6m : sd.pqRatchetState.length ≤ MAX_MALLOC_REQ)
    (hpa6 : mallocPhysCost ppk.baseKey.length + mallocPhysCost pkp.ciphertext.length +
      mallocPhysCost sd.aliceBaseKey.length + mallocPhysCost sd.pqRatchetState.length ≤ paP6)
    (hsa6 : mallocSlotsCost ppk.baseKey.length + mallocSlotsCost pkp.ciphertext.length +
      mallocSlotsCost sd.aliceBaseKey.length + mallocSlotsCost sd.pqRatchetState.length ≤ saP6)
    (hr_sp : r17e0.sp = rb0.sp - 0xcc0#64) (hr_x19 : r17e0.x19 = a.futPtr)
    (hr_x23 : r17e0.x23 = BitVec.ofNat 64 sd.remoteIdentityPublic.length)
    (hr_x24 : r17e0.x24 = BitVec.ofNat 64 sd.rootKey.length)
    (hr_x25 : r17e0.x25 = rcOut) (hsimd_17e0 : SimdV10To15Eq rb0 r17e0)
    (hcont : ∀ (r193c : MachineRegs) (oPpk oPkp o5 o6 : BitVec 64) (ppkPadOpt : List (BitVec 8)),
      r193c.sp = rb0.sp - 0xcc0#64 → r193c.x19 = a.futPtr →
      r193c.x20.truncate 32 = word32OfBytesLE ((ppkIdBytes ppk.preKeyId ppkPadOpt).drop 4) 0 →
      r193c.x21 = o6 →
      r193c.x22.truncate 32 = word32OfBytesLE (ppkIdBytes ppk.preKeyId ppkPadOpt) 0 →
      r193c.x23 = BitVec.ofNat 64 sd.remoteIdentityPublic.length →
      r193c.x24 = BitVec.ofNat 64 sd.aliceBaseKey.length →
      r193c.x25 = rcOut → r193c.x26 = BitVec.ofNat 64 sd.pqRatchetState.length →
      r193c.x27 = o5 → r193c.x28 = BitVec.ofNat 64 ppk.baseKey.length →
      r193c.simd.v8.truncate 64 = regIdWord sd →
      SimdV10To15Eq rb0 r193c →
      Option.elim ppk.preKeyId (ppkPadOpt.length = 4) (fun _ => True) →
      oPpk ≠ 0#64 → oPpk.toNat + ppk.baseKey.length ≤ 2 ^ 64 →
      oPkp ≠ 0#64 → oPkp.toNat + pkp.ciphertext.length ≤ 2 ^ 64 →
      let spF := rb0.sp - 0xcc0#64
      let paP10 := paP6 - mallocPhysCost ppk.baseKey.length - mallocPhysCost pkp.ciphertext.length -
        mallocPhysCost sd.aliceBaseKey.length - mallocPhysCost sd.pqRatchetState.length
      let saP10 := saP6 - mallocSlotsCost ppk.baseKey.length - mallocSlotsCost pkp.ciphertext.length -
        mallocSlotsCost sd.aliceBaseKey.length - mallocSlotsCost sd.pqRatchetState.length
      Reaches onExit (pl.atomAddr bug07MdpAtom.id + 0x193c#64)
        (ctx ∗ regsOwn r193c ∗ StackBelow spF rem ∗
          RustVecU8Own m.Block (a.futPtr + 0x158#64) .full sd.aliceBaseKey ∗
          RustVecU8Own m.Block (a.futPtr + 0x170#64) .full sd.pqRatchetState ∗
          OptPendingPreKeyOwn m.Block (a.futPtr + 0x1f0#64) .full (some ppk) ∗
          OptPendingKyberOwn m.Block (a.futPtr + 0x220#64) .full (some pkp) ∗
          ptsToU32 (a.futPtr + 0x248#64) .full sd.remoteRegistrationId ∗
          ptsToU32 (a.futPtr + 0x24c#64) .full sd.localRegistrationId ∗
          ClonedVecParts m.Block o5 sd.aliceBaseKey ∗
          ClonedVecParts m.Block o6 sd.pqRatchetState ∗
          ptsTo oPpk .full ppk.baseKey ∗ m.Block oPpk ppk.baseKey.length ∗
          ptsTo oPkp .full pkp.ciphertext ∗ m.Block oPkp pkp.ciphertext.length ∗
          ptsToU32 (spF + 0xc#64) .full (word32OfBytesLE (ppkIdBytes ppk.preKeyId ppkPadOpt) 0) ∗
          ptsToU64 (spF + 0x10#64) .full oPkp ∗
          ptsToU64 (spF + 0x18#64) .full ppk.timestamp ∗
          ptsToU64 (spF + 0x20#64) .full oPpk ∗
          ptsToU32 (spF + 0x28#64) .full pkp.preKeyId ∗
          ptsToU32 (spF + 0x2c#64) .full ppk.signedPreKeyId ∗
          ptsToU64 (spF + 0x30#64) .full (BitVec.ofNat 64 pkp.ciphertext.length) ∗
          ptsToU64 (spF + 0x38#64) .full (BitVec.ofNat 64 sd.rootKey.length) ∗
          m.Heap paP10 saP10 ∗ Frame) post) :
    let spF := rb0.sp - 0xcc0#64
    Reaches onExit (pl.atomAddr bug07MdpAtom.id + 0x17e0#64)
      (ctx ∗ regsOwn r17e0 ∗ StackBelow spF rem ∗
        RustVecU8Own m.Block (a.futPtr + 0x158#64) .full sd.aliceBaseKey ∗
        RustVecU8Own m.Block (a.futPtr + 0x170#64) .full sd.pqRatchetState ∗
        OptPendingPreKeyOwn m.Block (a.futPtr + 0x1f0#64) .full (some ppk) ∗
        OptPendingKyberOwn m.Block (a.futPtr + 0x220#64) .full (some pkp) ∗
        ptsToU32 (a.futPtr + 0x248#64) .full sd.remoteRegistrationId ∗
        ptsToU32 (a.futPtr + 0x24c#64) .full sd.localRegistrationId ∗
        ptsToUninit (spF + 0xc#64) 4 ∗ ptsToUninit (spF + 0x10#64) 8 ∗
        ptsToUninit (spF + 0x18#64) 8 ∗ ptsToUninit (spF + 0x20#64) 8 ∗
        ptsToUninit (spF + 0x28#64) 4 ∗ ptsToUninit (spF + 0x2c#64) 4 ∗
        ptsToU64 (spF + 0x30#64) .full (BitVec.ofNat 64 sd.remoteIdentityPublic.length) ∗
        ptsToUninit (spF + 0x38#64) 8 ∗ PoolHeap paP6 saP6 ∗ Frame) post := by
  intro spF
  have hlt63 := max_malloc_req_lt_pow63
  have h5_63 : sd.aliceBaseKey.length < 2 ^ 63 := lt_of_le_of_lt h5m hlt63
  have h6_63 : sd.pqRatchetState.length < 2 ^ 63 := lt_of_le_of_lt h6m hlt63
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; clear * - hsp0; bv_omega
  have hmem_ok : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq bs) :=
    fun dq bs => memcpy_uninit_of_code dq bs hmc_sym hmc_code
  sep_rw [unpack_rustVecU8_nonempty m.Block (a.futPtr + 0x158#64) sd.aliceBaseKey h50]
  sym_open_inv as ⟨b5, hbnd5⟩
  sep_rw [unpack_rustVecU8_nonempty m.Block (a.futPtr + 0x170#64) sd.pqRatchetState h60]
  sym_open_inv as ⟨b6, hbnd6⟩
  sep_rw [unpack_ppk_nonempty m.Block (a.futPtr + 0x1f0#64) ppk hppk0]
  sym_open_inv as ⟨ppkPadOpt, ppkPadEnd, ppkCap, ppkBuf, hppk48, hppkPadE, hppkPadO,
    hppkCap63, hppkLe, hppkBufNe, hppkBufBnd⟩
  sep_rw [unpack_pkp_nonempty m.Block (a.futPtr + 0x220#64) pkp hpkp0]
  sym_open_inv as ⟨pkpPadEnd, pkpCap, pkpBuf, hpkp32, hpkpPadE, hpkpCap63, hpkpLe,
    hpkpBufNe, hpkpBufBnd⟩
  have hreg_eq := ptsToU32_regIds_eq (a.futPtr + 0x248#64) sd
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hreg_eq ⊢
  sep_rw [hreg_eq]
  refine reaches_with_sub bug07MdpAtom b07Win17e0Atom 0x17e0 0 hmdp hno_ven b07Win17e0Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub17e0 hven17e0 => ?_
  have _ := hsub17e0
  have _ := hven17e0 b07Win17e0Atom.id 0x28; have _ := hven17e0 b07Win17e0Atom.id 0x34
  have _ := hven17e0 b07Win17e0Atom.id 0x48; have _ := hven17e0 b07Win17e0Atom.id 0x8c
  have _ := hven17e0 b07Win17e0Atom.id 0x98; have _ := hven17e0 b07Win17e0Atom.id 0xac
  have _ := hven17e0 b07Win17e0Atom.id 0xd8; have _ := hven17e0 b07Win17e0Atom.id 0xe4
  have _ := hven17e0 b07Win17e0Atom.id 0xf8; have _ := hven17e0 b07Win17e0Atom.id 0x120
  have _ := hven17e0 b07Win17e0Atom.id 0x12c; have _ := hven17e0 b07Win17e0Atom.id 0x140
  rw [regs_eq_of_fields r17e0
    { r17e0 with sp := spF, x19 := a.futPtr,
                 x23 := BitVec.ofNat 64 sd.remoteIdentityPublic.length,
                 x24 := BitVec.ofNat 64 sd.rootKey.length, x25 := rcOut }
    (hsp := hr_sp) (h19 := hr_x19) (h23 := hr_x23) (h24 := hr_x24) (h25 := hr_x25)]
  sym_steps 3; sym_branch hcmn_ppk
  · exact False.elim (Bool.eq_false_iff.mp (ofNat64_add_one_ne_zero hppkCap63) hcmn_ppk)
  have hppkBuf_bnd : ppkBuf.toNat + ppk.baseKey.length ≤ 2 ^ 64 := by clear * - hppkLe hppkBufBnd; omega
  promoted_clone_vec bug07MdpAtom.id b07Win17e0Atom 0x17e0 6 1 4 hplR hrt hpool hmem_ok
    ppk.baseKey ppkBuf hppk0 hppk_b hppkBuf_bnd paP6 saP6 oPpk hoPpk_ne hoPpk_bnd hcs_sppk hcs_appk hcs_mppk
  let paP7 := paP6 - mallocPhysCost ppk.baseKey.length
  let saP7 := saP6 - mallocSlotsCost ppk.baseKey.length
  sym_steps 7; sym_branch hcmn_pkp
  · exact False.elim (Bool.eq_false_iff.mp (ofNat64_add_one_ne_zero hpkpCap63) hcmn_pkp)
  have hpkpBuf_bnd : pkpBuf.toNat + pkp.ciphertext.length ≤ 2 ^ 64 := by clear * - hpkpLe hpkpBufBnd; omega
  promoted_clone_vec bug07MdpAtom.id b07Win17e0Atom 0x17e0 4 1 4 hplR hrt hpool hmem_ok
    pkp.ciphertext pkpBuf hpkp0 hpkp_b hpkpBuf_bnd paP7 saP7 oPkp hoPkp_ne hoPkp_bnd hcs_spkp hcs_apkp hcs_mpkp
  let paP8 := paP7 - mallocPhysCost pkp.ciphertext.length
  let saP8 := saP7 - mallocSlotsCost pkp.ciphertext.length
  promoted_clone_vec bug07MdpAtom.id b07Win17e0Atom 0x17e0 5 1 4 hplR hrt hpool hmem_ok
    sd.aliceBaseKey b5 h50 h5m hbnd5 paP8 saP8 o5 ho5_ne ho5_bnd hcs_s5 hcs_a5 hcs_m5
  let paP9 := paP8 - mallocPhysCost sd.aliceBaseKey.length
  let saP9 := saP8 - mallocSlotsCost sd.aliceBaseKey.length
  promoted_clone_vec bug07MdpAtom.id b07Win17e0Atom 0x17e0 3 6 4 hplR hrt hpool hmem_ok
    sd.pqRatchetState b6 h60 h6m hbnd6 paP9 saP9 o6 ho6_ne ho6_bnd hcs_s6 hcs_a6 hcs_m6
  sym_steps 5; sym_bind_regs r193c
  have hsimd_193c : SimdV10To15Eq rb0 r193c :=
    mdp_simd_after_call (mdp_simd_after_call (mdp_simd_after_call (mdp_simd_after_call
      (mdp_simd_after_call (mdp_simd_after_call (mdp_simd_after_call (mdp_simd_after_call
        (mdp_simd_after_call (mdp_simd_after_call (mdp_simd_after_call
          (mdp_simd_after_call hsimd_17e0 hcs_sppk) hcs_appk) hcs_mppk)
          hcs_spkp) hcs_apkp) hcs_mpkp) hcs_s5) hcs_a5) hcs_m5) hcs_s6) hcs_a6) hcs_m6
  mdp_exit_to bug07MdpAtom.id ctx 0x193c#64
  sep_rw [← hreg_eq]
  refine reaches_apply_sub
    (repack_vec_nonempty m.Block (a.futPtr + 0x158#64) b5 o5 h50 h5_63 ho5_ne ho5_bnd)
    (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub
    (repack_vec_nonempty m.Block (a.futPtr + 0x170#64) b6 o6 h60 h6_63 ho6_ne ho6_bnd)
    (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub
    (repack_ppk_nonempty m.Block (a.futPtr + 0x1f0#64) ppk ppkPadOpt ppkPadEnd ppkCap ppkBuf
      ⟨hppk48, hppkPadE, hppkPadO, hppkCap63, hppkLe, hppkBufNe, hppkBufBnd⟩ hppk0)
    (by dsimp only [ptsToU64, ptsToU32]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub
    (repack_pkp_nonempty m.Block (a.futPtr + 0x220#64) pkp pkpPadEnd pkpCap pkpBuf
      ⟨hpkp32, hpkpPadE, hpkpCap63, hpkpLe, hpkpBufNe, hpkpBufBnd⟩ hpkp0)
    (by dsimp only [ptsToU64, ptsToU32]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  let paP10 := paP9 - mallocPhysCost sd.pqRatchetState.length
  let saP10 := saP9 - mallocSlotsCost sd.pqRatchetState.length
  refine reaches_apply_sub (hpool.exit paP10 saP10) (by sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre (by dsimp only [spF, ptsToU64, ptsToU32]; sep_perm)
    (hcont r193c oPpk oPkp o5 o6 ppkPadOpt rfl rfl
      (by dsimp only [r193c]; simp only [zero_or_zext64_trunc32]; bv_omega) rfl
      (by dsimp only [r193c]; bv_omega)
      rfl rfl rfl rfl rfl rfl
      (by dsimp only [r193c]
          rw [hcs_m6.d8_eq, hcs_a6.d8_eq, hcs_s6.d8_eq, hcs_m5.d8_eq, hcs_a5.d8_eq, hcs_s5.d8_eq,
            zext128_trunc64])
      hsimd_193c hppkPadO hoPpk_ne hoPpk_bnd hoPkp_ne hoPkp_bnd)

/-- Stage 2b2 (`+0x193c -> +0x2b10`): packs cloned `SessionStructureOwn` at `spF + 0xa70`
(`b07Win193cAtom`), verifies version, runs `try_decrypt_with_state` = `.err`, and branches to
`+0x2b10`. -/
private theorem b07_stage2b2_pack_and_try_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpArgs)
    {abortPre Frame : SepProp} {post : BitVec 64 → SepProp}
    {rb0 r193c : MachineRegs} {rem paP10 saP10 : Nat}
    {o1 o2 o3 o5 o6 rcOut oPpk oPkp nextPtr : BitVec 64}
    {scBs ppkPadOpt : List (BitVec 8)} {dqCt dqR dqL dqTape : Dfrac} {pm : PreKeySignalMessage}
    {innerAddrs : Option (List (BitVec 8))} {rName lName : List (BitVec 8)}
    {rDev lDev : BitVec 8} {tape : List (BitVec 8)} {sd : ProtoSessionData}
    {sc rc : ProtoChainData} {ppk : ProtoPendingPreKeyData} {pkp : ProtoPendingKyberData}
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hmdp : ctx ⊢ CodeAtomLoaded bug07MdpAtom pl)
    (htry_dec : ∀ sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
      sd sm smAddrs msgType sessType sN sD rN rD tape pa sa,
      AbiCallOk onExit (pl.atomAddr bug07TryDecryptId) ctx
        (tryDecryptWithStateSpec m realCrypto.F realPqxdhPrims.K synOpkProtocolOps abortPre
          sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
          sd sm smAddrs msgType sessType sN sD rN rD tape pa sa))
    (ha : MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3264 ≤ rb0.sp.toNat)
    (hrem : 256 + tryDecryptStackNeed m synOpkProtocolOps ≤ rem)
    (hsc_eq : sd.senderChain = some sc) (hrc_eq : sd.receiverChains = [rc])
    (hppk_eq : sd.pendingPreKey = some ppk) (hpkp_eq : sd.pendingKyberPreKey = some pkp)
    (hppk0 : ppk.baseKey.length ≠ 0) (hpkp0 : pkp.ciphertext.length ≠ 0)
    (hppk_63 : ppk.baseKey.length < 2 ^ 63) (hpkp_63 : pkp.ciphertext.length < 2 ^ 63)
    (hppkPadO : Option.elim ppk.preKeyId (ppkPadOpt.length = 4) (fun _ => True))
    (hoPpk_ne : oPpk ≠ 0#64) (hoPpk_bnd : oPpk.toNat + ppk.baseKey.length ≤ 2 ^ 64)
    (hoPkp_ne : oPkp ≠ 0#64) (hoPkp_bnd : oPkp.toNat + pkp.ciphertext.length ≤ 2 ^ 64)
    (hrcOut_ne : rcOut ≠ 0#64) (hrcOut_al : rcOut.toNat % 8 = 0)
    (hrcOut_bnd : rcOut.toNat + 104 ≤ 2 ^ 64)
    (hver_eq : (if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion) =
      pm.message.messageVersion.zeroExtend 32)
    (hsm_addrs : innerAddrs = pm.message.addresses)
    (htry_bnd : TryDecryptWithStateBounded realCrypto.F realPqxdhPrims.K
      synOpkProtocolOps sd pm.message rName lName tape)
    (htry_err : evalTryDecryptWithState realCrypto.F realPqxdhPrims.K synOpkProtocolOps
      sd pm.message .preKey rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32) tape = .err)
    (hpa10 : tryDecryptPhysCost synOpkProtocolOps pm.message.ciphertext.length ≤ paP10)
    (hsa10 : tryDecryptSlotsCost synOpkProtocolOps pm.message.ciphertext.length ≤ saP10)
    (hr_sp : r193c.sp = rb0.sp - 0xcc0#64) (hr_x19 : r193c.x19 = a.futPtr)
    (hr_x20 : r193c.x20.truncate 32 = word32OfBytesLE ((ppkIdBytes ppk.preKeyId ppkPadOpt).drop 4) 0)
    (hr_x21 : r193c.x21 = o6)
    (hr_x22 : r193c.x22.truncate 32 = word32OfBytesLE (ppkIdBytes ppk.preKeyId ppkPadOpt) 0)
    (hr_x23 : r193c.x23 = BitVec.ofNat 64 sd.remoteIdentityPublic.length)
    (hr_x24 : r193c.x24 = BitVec.ofNat 64 sd.aliceBaseKey.length)
    (hr_x25 : r193c.x25 = rcOut) (hr_x26 : r193c.x26 = BitVec.ofNat 64 sd.pqRatchetState.length)
    (hr_x27 : r193c.x27 = o5) (hr_x28 : r193c.x28 = BitVec.ofNat 64 ppk.baseKey.length)
    (hr_v8 : r193c.simd.v8.truncate 64 = regIdWord sd)
    (hsimd_193c : SimdV10To15Eq rb0 r193c)
    (hcont : ∀ (r2b10 : MachineRegs) (sdErr : ProtoSessionData) (w0 : BitVec 64)
        (tail40 : List (BitVec 8)) (pa2 sa2 : Nat) (np' : BitVec 64) (tp' : List (BitVec 8)),
      r2b10.sp = rb0.sp - 0xcc0#64 → r2b10.x8 = w0 → r2b10.x19 = a.futPtr →
      r2b10.x25 = a.remoteAddrPtr → r2b10.x27 = (rb0.sp - 0xcc0#64) + 0x220#64 →
      r2b10.x28 = a.cxPtr → SimdV10To15Eq rb0 r2b10 →
      w0 ≠ resultOkNeg2Word ∧ w0 ≠ (-3#64 : BitVec 64) → tail40.length = 40 →
      paP10 - tryDecryptPhysCost synOpkProtocolOps pm.message.ciphertext.length ≤ pa2 →
      saP10 - tryDecryptSlotsCost synOpkProtocolOps pm.message.ciphertext.length ≤ sa2 →
      let spF := rb0.sp - 0xcc0#64
      Reaches onExit (pl.atomAddr bug07MdpAtom.id + 0x2b10#64)
        (ctx ∗ regsOwn r2b10 ∗ StackBelow spF rem ∗
          ptsToUninit spF 0x78 ∗ ptsToU64 (spF + 0x78#64) .full (a.ctPtr + 0xc8#64) ∗
          ptsToUninit (spF + 0x80#64) 0x60 ∗ ptsToU64 (spF + 0xe0#64) .full a.pollSretPtr ∗
          ptsToUninit (spF + 0xe8#64) 0x178 ∗ ptsToU64 (spF + 0x260#64) .full w0 ∗
          ptsTo (spF + 0x268#64) .full tail40 ∗
          ((ptsToU64 (spF + 0x260#64) .full w0 ∗ ptsTo (spF + 0x268#64) .full tail40) -∗
            SignalProtocolErrorAnyOwn m.Block (spF + 0x260#64) .full) ∗
          ptsToUninit (spF + 0x290#64) 0xf0 ∗ ptsToU64 (spF + 0x380#64) .full a.remoteAddrPtr ∗
          ptsToUninit (spF + 0x388#64) 4 ∗ ptsToU8 (spF + 0x38c#64) .full 3#8 ∗
          ptsToUninit (spF + 0x38d#64) 3 ∗ ptsToU64 (spF + 0x390#64) .full (spF + 0x38c#64) ∗
          ptsToU64 (spF + 0x398#64) .full a.ctPtr ∗ ptsToU64 (spF + 0x3a0#64) .full (spF + 0x380#64) ∗
          ptsToU64 (spF + 0x3a8#64) .full 0#64 ∗ ptsToU64 (spF + 0x3b0#64) .full 8#64 ∗
          ptsToU64 (spF + 0x3b8#64) .full 0#64 ∗ ptsToUninit (spF + 0x3c0#64) 0x6b0 ∗
          SessionStructureOwn m.Block (spF + 0xa70#64) .full sdErr ∗
          ptsToUninit (spF + 0xbc8#64) 0x88 ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
          CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
          CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗ m.Heap pa2 sa2 ∗ Frame) post) :
    let spF := rb0.sp - 0xcc0#64
    Reaches onExit (pl.atomAddr bug07MdpAtom.id + 0x193c#64)
      (ctx ∗ regsOwn r193c ∗ StackBelow spF rem ∗
        ClonedVecParts m.Block o1 sd.localIdentityPublic ∗
        ClonedVecParts m.Block o2 sd.remoteIdentityPublic ∗
        ClonedVecParts m.Block o3 sd.rootKey ∗
        ClonedVecParts m.Block o5 sd.aliceBaseKey ∗
        ClonedVecParts m.Block o6 sd.pqRatchetState ∗
        ptsTo oPpk .full ppk.baseKey ∗ m.Block oPpk ppk.baseKey.length ∗
        ptsTo oPkp .full pkp.ciphertext ∗ m.Block oPkp pkp.ciphertext.length ∗
        ProtoChainOwn m.Block rcOut .full rc ∗ m.Block rcOut 104 ∗
        ((ptsToU64 (spF + 0xb00#64) .full (word64OfBytesLE scBs 0) ∗
          Words96At (spF + 0xb08#64) (scBs.drop 8)) -∗
          ProtoChainOwn m.Block (spF + 0xb00#64) .full sc) ∗
        ptsToUninit spF 12 ∗
        ptsToU32 (spF + 0xc#64) .full (word32OfBytesLE (ppkIdBytes ppk.preKeyId ppkPadOpt) 0) ∗
        ptsToU64 (spF + 0x10#64) .full oPkp ∗
        ptsToU64 (spF + 0x18#64) .full ppk.timestamp ∗
        ptsToU64 (spF + 0x20#64) .full oPpk ∗
        ptsToU32 (spF + 0x28#64) .full pkp.preKeyId ∗
        ptsToU32 (spF + 0x2c#64) .full ppk.signedPreKeyId ∗
        ptsToU64 (spF + 0x30#64) .full (BitVec.ofNat 64 pkp.ciphertext.length) ∗
        ptsToU64 (spF + 0x38#64) .full (BitVec.ofNat 64 sd.rootKey.length) ∗
        ptsToU64 (spF + 0x40#64) .full 1#64 ∗
        ptsToU64 (spF + 0x48#64) .full (word64OfBytesLE scBs 0) ∗
        ptsToU64 (spF + 0x50#64) .full o3 ∗ ptsToUninit (spF + 0x58#64) 4 ∗
        ptsToU32 (spF + 0x5c#64) .full sd.previousCounter ∗
        ptsToU64 (spF + 0x60#64) .full (a.futPtr + 0xf8#64) ∗
        ptsToU64 (spF + 0x68#64) .full (a.futPtr + 0xe0#64) ∗
        ptsToU64 (spF + 0x70#64) .full a.remoteAddrPtr ∗
        ptsToU64 (spF + 0x78#64) .full (a.ctPtr + 0xc8#64) ∗
        ptsToU64 (spF + 0x80#64) .full o2 ∗ ptsToUninit (spF + 0x88#64) 16 ∗
        ptsToU64 (spF + 0x98#64) .full a.localAddrPtr ∗ ptsToU64 (spF + 0xa0#64) .full o1 ∗
        ptsToUninit (spF + 0xa8#64) 8 ∗ ptsToU64 (spF + 0xb0#64) .full a.ctPtr ∗
        ptsToU32 (spF + 0xb8#64) .full (pm.message.messageVersion.zeroExtend 32) ∗
        ptsToUninit (spF + 0xbc#64) 4 ∗ ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗
        ptsToU64 (spF + 0xc8#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
        ptsToU32 (spF + 0xd0#64) .full sd.sessionVersion ∗
        ptsToUninit (spF + 0xd4#64) 12 ∗ ptsToU64 (spF + 0xe0#64) .full a.pollSretPtr ∗
        ptsToUninit (spF + 0xe8#64) 0x298 ∗ ptsToU64 (spF + 0x380#64) .full a.remoteAddrPtr ∗
        ptsToUninit (spF + 0x388#64) 4 ∗ ptsToU8 (spF + 0x38c#64) .full 3#8 ∗
        ptsToUninit (spF + 0x38d#64) 3 ∗ ptsToU64 (spF + 0x390#64) .full (spF + 0x38c#64) ∗
        ptsToU64 (spF + 0x398#64) .full a.ctPtr ∗ ptsToU64 (spF + 0x3a0#64) .full (spF + 0x380#64) ∗
        ptsToU64 (spF + 0x3a8#64) .full 0#64 ∗ ptsToU64 (spF + 0x3b0#64) .full 8#64 ∗
        ptsToU64 (spF + 0x3b8#64) .full 0#64 ∗ ptsToUninit (spF + 0x3c0#64) 104 ∗
        ptsToUninit (spF + 0x428#64) 0x4e8 ∗
        ptsTo (spF + 0x910#64) .full
          (leBytes128 (word128OfBytesLE (scBs.drop 8) 0) ++
            leBytes128 (word128OfBytesLE ((scBs.drop 8).drop 16) 0)) ∗
        ptsTo (spF + 0x930#64) .full
          (leBytes128 (word128OfBytesLE ((scBs.drop 8).drop 32) 0) ++
            leBytes128 (word128OfBytesLE ((scBs.drop 8).drop 48) 0)) ∗
        ptsTo (spF + 0x950#64) .full
          (leBytes128 (word128OfBytesLE ((scBs.drop 8).drop 64) 0) ++
            leBytes128 (word128OfBytesLE ((scBs.drop 8).drop 80) 0)) ∗
        ptsToUninit (spF + 0x970#64) 0x100 ∗ ptsToUninit (spF + 0xa70#64) 344 ∗
        ptsToUninit (spF + 0xbc8#64) 0x88 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
        CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
        CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ m.Heap paP10 saP10 ∗ Frame) post := by
  intro spF
  rcases ha with ⟨_, _, _, _, _, _, _, _, _, hct_ne, hct_al, hct_248,
    hrm_ne, hrm_al, hlc_ne, hlc_al, _⟩
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; clear * - hsp0 hf_le; bv_omega
  have hsp_lt : spF.toNat + 0xc50 ≤ 2 ^ 64 := by dsimp only [spF]; clear * - hf_le; bv_omega
  have hp18 := ptsToU64_pair_eq (spF + 0x18#64) ppk.timestamp oPpk
  have hp38 := ptsToU64_pair_eq (spF + 0x38#64) (BitVec.ofNat 64 sd.rootKey.length) 1#64
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp18 hp38
  sep_rw [hp18, hp38]
  mdp_split_uninit (spF + 0xa70#64)
    [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 16, 16, 16, 16, 16, 16,
     8, 8, 8, 4, 4, 8, 4, 4, 8, 8, 8, 4, 4, 4, 4, 8]
  mdp_split_uninit (spF + 0xe8#64) [0x178, 48, 0xf0]
  sep_rw [cliAddressOwn_to_protocolAddressOwn m.Block a.remoteAddrPtr dqR rName rDev]
  sym_open_inv as ⟨rDev32, hr32⟩
  sep_rw [cliAddressOwn_to_protocolAddressOwn m.Block a.localAddrPtr dqL lName lDev]
  sym_open_inv as ⟨lDev32, hl32⟩
  dsimp only [PreKeySignalMessageOwn]; sym_open_inv as ⟨pad7Pm, _, hpad7Pm⟩
  have heval_eq := evalTryDecryptWithState_dev32_eq realCrypto.F realPqxdhPrims.K synOpkProtocolOps
    sd pm.message .preKey rName rDev32 rDev lName lDev32 lDev tape hr32 hl32
  refine reaches_with_sub bug07MdpAtom b07Win193cAtom 0x193c 0 hmdp hno_ven b07Win193cAtom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub193c hven193c => ?_
  have _ := hsub193c; have _ := hven193c b07Win193cAtom.id 0x118
  rw [regs_eq_of_fields r193c
    { r193c with sp := spF, x19 := a.futPtr, x21 := o6,
                 x23 := BitVec.ofNat 64 sd.remoteIdentityPublic.length,
                 x24 := BitVec.ofNat 64 sd.aliceBaseKey.length, x25 := rcOut,
                 x26 := BitVec.ofNat 64 sd.pqRatchetState.length, x27 := o5,
                 x28 := BitVec.ofNat 64 ppk.baseKey.length }
    (hsp := hr_sp) (h19 := hr_x19) (h21 := hr_x21)
    (h23 := hr_x23) (h24 := hr_x24) (h25 := hr_x25) (h26 := hr_x26) (h27 := hr_x27) (h28 := hr_x28)]
  sym_steps 62; sym_branch hbr_ver
  · exact False.elim (mdp_ver_eq_elim hver_eq hbr_ver)
  rw [hr_v8, hr_x20, hr_x22]
  refine reaches_mat_uninit (spF + 0xb94#64) 4 (by sep_frame; exact Entails.rfl) fun padPpkDst hpPpkDst => ?_
  refine reaches_mat_uninit (spF + 0xbb4#64) 4 (by sep_frame; exact Entails.rfl) fun padPkpDst hpPkpDst => ?_
  have hpack_ss := pack_cloned_ss_promoted (block := m.Block) (base := spF + 0xa70#64)
    (o1 := o1) (o2 := o2) (o3 := o3) (oAlice := o5) (oPq := o6) (rcOut := rcOut)
    (oPpk := oPpk) (oPkp := oPkp) (scBs := scBs) (ppkPadOpt := ppkPadOpt)
    (padPpkDst := padPpkDst) (padPkpDst := padPkpDst) (sd := sd)
    (by clear * - hsp_lt; bv_omega) hpPpkDst hpPkpDst hsc_eq hrc_eq hppk_eq hpkp_eq
    hppk0 hppk_63 hoPpk_ne hoPpk_bnd hppkPadO hpkp0 hpkp_63 hoPkp_ne hoPkp_bnd
    hrcOut_ne hrcOut_al hrcOut_bnd
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_ss
  refine reaches_apply_sub hpack_ss
    (by dsimp only [Words96At, ptsToU128, ptsToU64, ptsToU32]
        simp only [BitVec.add_assoc, BitVec.reduceAdd, List.drop_drop, Nat.reduceAdd]
        sep_frame; exact Entails.rfl) ?_
  sym_steps 7
  have hcall_try := htry_dec (spF + 0x260#64) (spF + 0xa70#64) a.remoteAddrPtr a.localAddrPtr a.ctPtr
    nextPtr dqR dqL dqCt dqTape sd pm.message innerAddrs .preKey 0#64 rName rDev32 lName lDev32 tape paP10 saP10
  dsimp only [tryDecryptWithStateSpec] at hcall_try
  rw [heval_eq, htry_err] at hcall_try
  simp only [LibsignalBinary.Proofs.Cli.HrmSpecs.HrmEval.isPanic, Bool.false_eq_true, ↓reduceIte] at hcall_try
  have htry_stack : tryDecryptStackNeed m synOpkProtocolOps ≤ rem := by clear * - hrem; omega
  have htry_phys : tryDecryptPhysCost synOpkProtocolOps pm.message.ciphertext.length ≤ paP10 := hpa10
  have htry_slots : tryDecryptSlotsCost synOpkProtocolOps pm.message.ciphertext.length ≤ saP10 := hsa10
  have h260_ne : spF + 0x260#64 ≠ 0#64 := by clear * - hsp_lt; bv_omega
  have h260_al : (spF + 0x260#64).toNat % 8 = 0 := by clear * - hspF_al hsp_lt; bv_omega
  have h260_48 : (spF + 0x260#64).toNat + 48 ≤ 2 ^ 64 := by clear * - hsp_lt; bv_omega
  have ha70_ne : spF + 0xa70#64 ≠ 0#64 := by clear * - hsp_lt; bv_omega
  have ha70_al : (spF + 0xa70#64).toNat % 8 = 0 := by clear * - hspF_al hsp_lt; bv_omega
  sym_call (liftSubAtomOk bug07MdpAtom.id b07Win193cAtom 0x193c hcall_try)
  have hcsTry := ‹CalleeSavedPreserved _ _›
  sym_open_inv as ⟨pa2, sa2, sdErr, np', tp', hpa2, hsa2⟩
  refine reaches_apply_sub (repack_pksm_addrs hct_248 hpad7Pm hr32 hl32)
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [PollReadyVecResultOwn]
  refine reaches_apply_sub (relocHead_speAny m.Block (spF + 0x260#64) (spF + 0x260#64) h260_48)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨w0, tail40, hw0, htl40⟩
  sym_steps 5; sym_branch hbr_ok; swap
  · exact False.elim (neg2_add2_ne_zero hw0.1 (by simpa using hbr_ok))
  sym_bind_regs r2b10
  have hsimd_2b10 : SimdV10To15Eq rb0 r2b10 := mdp_simd_after_call hsimd_193c hcsTry
  mdp_exit_to bug07MdpAtom.id ctx 0x2b10#64
  sep_rw [← hp18, ← hp38]
  mdp_forget_u64s (spF + 0x10#64) [_, _, _]
  mdp_forget_u64s (spF + 0x30#64) [_, _, _, _, _]
  mdp_forget_u64s (spF + 0x60#64) [_, _, _]
  mdp_forget_u64s (spF + 0x98#64) [_, _]
  mdp_forget_u64s (spF + 0xc0#64) [_, _]
  mdp_forget [(spF + 0xc#64, 4), (spF + 0x28#64, 4), (spF + 0x2c#64, 4), (spF + 0x5c#64, 4),
    (spF + 0x80#64, 8), (spF + 0xb0#64, 8), (spF + 0xb8#64, 4), (spF + 0xd0#64, 4),
    (spF + 0x910#64, 32), (spF + 0x930#64, 32), (spF + 0x950#64, 32)]
  mdp_merge_uninit spF [12, 4, 24, 4, 4, 40, 4, 4, 24]
  mdp_merge_uninit (spF + 0x80#64) [8, 16, 16, 8, 8, 4, 4, 16, 4, 12]
  mdp_merge_uninit (spF + 0x3c0#64) [104, 0x4e8, 32, 32, 32, 0x100]
  exact Reaches.mono_pre
    (by dsimp only [spF, ptsToU8, ptsToU32, ptsToU64]; sep_perm)
    (hcont r2b10 sdErr w0 tail40 pa2 sa2 np' tp' rfl rfl rfl rfl rfl rfl hsimd_2b10 hw0 htl40
      hpa2 hsa2)

/-- Stage 2 (`+0x1660 -> +0x2b10`): composes `b07_stage2a_clone_head_ok` and
`b07_stage2b_clone_tail_and_try_ok` on `PromotedCloneShape sd`. -/
private theorem b07_stage2_clone_and_try_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpArgs)
    (PoolHeap : Nat → Nat → SepProp) {abortPre Frame : SepProp} {post : BitVec 64 → SepProp}
    {rb0 r1660 : MachineRegs} {rem paP1 saP1 : Nat} {o1 nextPtr : BitVec 64}
    {dqCt dqR dqL dqTape : Dfrac} {pm : PreKeySignalMessage}
    {innerAddrs : Option (List (BitVec 8))} {rName lName : List (BitVec 8)}
    {rDev lDev : BitVec 8} {tape : List (BitVec 8)} {sd : ProtoSessionData}
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hmc_sym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hmc_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hmdp : ctx ⊢ CodeAtomLoaded bug07MdpAtom pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hpool : SynOpkPoolFor PoolHeap onExit pl ctx m bug07ChainCloneId)
    (htry_dec : ∀ sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
      sd sm smAddrs msgType sessType sN sD rN rD tape pa sa,
      AbiCallOk onExit (pl.atomAddr bug07TryDecryptId) ctx
        (tryDecryptWithStateSpec m realCrypto.F realPqxdhPrims.K synOpkProtocolOps abortPre
          sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
          sd sm smAddrs msgType sessType sN sD rN rD tape pa sa))
    (ha : MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3264 ≤ rb0.sp.toNat)
    (hrem : 256 + tryDecryptStackNeed m synOpkProtocolOps + m.mallocStackNeed ≤ rem)
    (hshape : PromotedCloneShape sd) (hbnd_ss : SessionStructureCloneBounded sd)
    (hver_eq : (if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion) =
      pm.message.messageVersion.zeroExtend 32)
    (hsm_addrs : innerAddrs = pm.message.addresses)
    (htry_bnd : TryDecryptWithStateBounded realCrypto.F realPqxdhPrims.K
      synOpkProtocolOps sd pm.message rName lName tape)
    (htry_err : evalTryDecryptWithState realCrypto.F realPqxdhPrims.K synOpkProtocolOps
      sd pm.message .preKey rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32) tape = .err)
    (hpa1 : amortizedSessionClonePhysCost sd - vecU8ClonePhysCost sd.localIdentityPublic +
      tryDecryptPhysCost synOpkProtocolOps pm.message.ciphertext.length ≤ paP1)
    (hsa1 : amortizedSessionCloneSlotsCost sd - vecU8CloneSlotsCost sd.localIdentityPublic +
      tryDecryptSlotsCost synOpkProtocolOps pm.message.ciphertext.length ≤ saP1)
    (hr_sp : r1660.sp = rb0.sp - 0xcc0#64) (hr_x19 : r1660.x19 = a.futPtr)
    (hr_x26 : r1660.x26 = (rb0.sp - 0xcc0#64) + 0x350#64) (hsimd1 : SimdV10To15Eq rb0 r1660)
    (hcont : ∀ (r2b10 : MachineRegs) (sdErr : ProtoSessionData) (w0 : BitVec 64)
        (tail40 : List (BitVec 8)) (pa2 sa2 : Nat) (np' : BitVec 64) (tp' : List (BitVec 8)),
      r2b10.sp = rb0.sp - 0xcc0#64 → r2b10.x8 = w0 → r2b10.x19 = a.futPtr →
      r2b10.x25 = a.remoteAddrPtr → r2b10.x27 = (rb0.sp - 0xcc0#64) + 0x220#64 →
      r2b10.x28 = a.cxPtr → SimdV10To15Eq rb0 r2b10 →
      w0 ≠ resultOkNeg2Word ∧ w0 ≠ (-3#64 : BitVec 64) → tail40.length = 40 →
      paP1 - (amortizedSessionClonePhysCost sd - vecU8ClonePhysCost sd.localIdentityPublic) -
        tryDecryptPhysCost synOpkProtocolOps pm.message.ciphertext.length ≤ pa2 →
      saP1 - (amortizedSessionCloneSlotsCost sd - vecU8CloneSlotsCost sd.localIdentityPublic) -
        tryDecryptSlotsCost synOpkProtocolOps pm.message.ciphertext.length ≤ sa2 →
      let spF := rb0.sp - 0xcc0#64
      Reaches onExit (pl.atomAddr bug07MdpAtom.id + 0x2b10#64)
        (ctx ∗ regsOwn r2b10 ∗ StackBelow spF rem ∗
          MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
          RustVecVecU8Own m.Block (a.futPtr + 0xe0#64) .full [] ∗
          SessionStructureOwn m.Block (a.futPtr + 0xf8#64) .full sd ∗
          ptsToUninit a.futPtr 0x70 ∗ ptsToUninit (a.futPtr + 0x250#64) 0x48 ∗
          ptsToU32 (a.futPtr + 0x298#64) .full 2#32 ∗ ptsToUninit (a.futPtr + 0x29c#64) 0x24 ∗
          ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
          ptsToUninit spF 0x78 ∗ ptsToU64 (spF + 0x78#64) .full (a.ctPtr + 0xc8#64) ∗
          ptsToUninit (spF + 0x80#64) 0x60 ∗ ptsToU64 (spF + 0xe0#64) .full a.pollSretPtr ∗
          ptsToUninit (spF + 0xe8#64) 0x178 ∗ ptsToU64 (spF + 0x260#64) .full w0 ∗
          ptsTo (spF + 0x268#64) .full tail40 ∗
          ((ptsToU64 (spF + 0x260#64) .full w0 ∗ ptsTo (spF + 0x268#64) .full tail40) -∗
            SignalProtocolErrorAnyOwn m.Block (spF + 0x260#64) .full) ∗
          ptsToUninit (spF + 0x290#64) 0xf0 ∗ ptsToU64 (spF + 0x380#64) .full a.remoteAddrPtr ∗
          ptsToUninit (spF + 0x388#64) 4 ∗ ptsToU8 (spF + 0x38c#64) .full 3#8 ∗
          ptsToUninit (spF + 0x38d#64) 3 ∗ ptsToU64 (spF + 0x390#64) .full (spF + 0x38c#64) ∗
          ptsToU64 (spF + 0x398#64) .full a.ctPtr ∗ ptsToU64 (spF + 0x3a0#64) .full (spF + 0x380#64) ∗
          ptsToU64 (spF + 0x3a8#64) .full 0#64 ∗ ptsToU64 (spF + 0x3b0#64) .full 8#64 ∗
          ptsToU64 (spF + 0x3b8#64) .full 0#64 ∗ ptsToUninit (spF + 0x3c0#64) 0x6b0 ∗
          SessionStructureOwn m.Block (spF + 0xa70#64) .full sdErr ∗
          ptsToUninit (spF + 0xbc8#64) 0x88 ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
          CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
          CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗ m.Heap pa2 sa2 ∗ Frame) post) :
    let spF := rb0.sp - 0xcc0#64
    Reaches onExit (pl.atomAddr bug07MdpAtom.id + 0x1660#64)
      (ctx ∗ regsOwn r1660 ∗ StackBelow spF rem ∗
        MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
        RustVecVecU8Own m.Block (a.futPtr + 0xe0#64) .full [] ∗
        SessionStructureOwn m.Block (a.futPtr + 0xf8#64) .full sd ∗
        ClonedVecParts m.Block o1 sd.localIdentityPublic ∗
        ptsToUninit a.futPtr 0x70 ∗ ptsToUninit (a.futPtr + 0x250#64) 0x48 ∗
        ptsToU32 (a.futPtr + 0x298#64) .full 2#32 ∗ ptsToUninit (a.futPtr + 0x29c#64) 0x24 ∗
        ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
        ptsToUninit spF 0x60 ∗ ptsToU64 (spF + 0x60#64) .full (a.futPtr + 0xf8#64) ∗
        ptsToU64 (spF + 0x68#64) .full (a.futPtr + 0xe0#64) ∗
        ptsToU64 (spF + 0x70#64) .full a.remoteAddrPtr ∗
        ptsToU64 (spF + 0x78#64) .full (a.ctPtr + 0xc8#64) ∗
        ptsToUninit (spF + 0x80#64) 0x18 ∗ ptsToU64 (spF + 0x98#64) .full a.localAddrPtr ∗
        ptsToU64 (spF + 0xa0#64) .full o1 ∗ ptsToUninit (spF + 0xa8#64) 8 ∗
        ptsToU64 (spF + 0xb0#64) .full a.ctPtr ∗
        ptsToU32 (spF + 0xb8#64) .full (pm.message.messageVersion.zeroExtend 32) ∗
        ptsToUninit (spF + 0xbc#64) 4 ∗ ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗
        ptsToU64 (spF + 0xc8#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
        ptsToU32 (spF + 0xd0#64) .full sd.sessionVersion ∗
        ptsToUninit (spF + 0xd4#64) 12 ∗ ptsToU64 (spF + 0xe0#64) .full a.pollSretPtr ∗
        ptsToUninit (spF + 0xe8#64) 0x298 ∗ ptsToU64 (spF + 0x380#64) .full a.remoteAddrPtr ∗
        ptsToUninit (spF + 0x388#64) 4 ∗ ptsToU8 (spF + 0x38c#64) .full 3#8 ∗
        ptsToUninit (spF + 0x38d#64) 3 ∗ ptsToU64 (spF + 0x390#64) .full (spF + 0x38c#64) ∗
        ptsToU64 (spF + 0x398#64) .full a.ctPtr ∗ ptsToU64 (spF + 0x3a0#64) .full (spF + 0x380#64) ∗
        ptsToU64 (spF + 0x3a8#64) .full 0#64 ∗ ptsToU64 (spF + 0x3b0#64) .full 8#64 ∗
        ptsToU64 (spF + 0x3b8#64) .full 0#64 ∗ ptsToUninit (spF + 0x3c0#64) 0x890 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
        CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
        CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ PoolHeap paP1 saP1 ∗ Frame) post := by
  intro spF
  rcases hshape with ⟨hne1, hne2, hne3, hne5, hne6, ⟨sc, hsc_eq⟩, ⟨rc, hrc_eq⟩,
    ⟨ppk, hppk_eq, hppk_ne⟩, ⟨pkp, hpkp_eq, hpkp_ne⟩⟩
  have h10 : sd.localIdentityPublic.length ≠ 0 := by simpa [List.length_eq_zero_iff] using hne1
  have h20 : sd.remoteIdentityPublic.length ≠ 0 := by simpa [List.length_eq_zero_iff] using hne2
  have h30 : sd.rootKey.length ≠ 0 := by simpa [List.length_eq_zero_iff] using hne3
  have h50 : sd.aliceBaseKey.length ≠ 0 := by simpa [List.length_eq_zero_iff] using hne5
  have h60 : sd.pqRatchetState.length ≠ 0 := by simpa [List.length_eq_zero_iff] using hne6
  have hppk0 : ppk.baseKey.length ≠ 0 := by simpa [List.length_eq_zero_iff] using hppk_ne
  have hpkp0 : pkp.ciphertext.length ≠ 0 := by simpa [List.length_eq_zero_iff] using hpkp_ne
  rcases hbnd_ss with ⟨_, h2m, h3m, hsc_b, _, hrc_b, hppk_b, hpkp_b, h5m, h6m⟩
  rw [hsc_eq] at hsc_b; rw [hrc_eq] at hrc_b; rw [hppk_eq] at hppk_b; rw [hpkp_eq] at hpkp_b
  have hrc_b0 : ProtoChainCloneBounded rc := hrc_b rc (.head _)
  have ⟨hcost_p, hcost_s⟩ := promoted_clone_costs h10 h20 h30 h50 h60 hppk0 hpkp0
    hsc_eq hrc_eq hppk_eq hpkp_eq
  have hv1p : vecU8ClonePhysCost sd.localIdentityPublic = mallocPhysCost sd.localIdentityPublic.length := by
    unfold vecU8ClonePhysCost; simp [h10]
  have hv1s : vecU8CloneSlotsCost sd.localIdentityPublic = mallocSlotsCost sd.localIdentityPublic.length := by
    unfold vecU8CloneSlotsCost; simp [h10]
  dsimp only [SessionStructureOwn]; sym_open_inv as ⟨hss344⟩
  rw [hsc_eq, hrc_eq, hppk_eq, hpkp_eq]; dsimp only [OptProtoChainOwn]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  mdp_split_uninit spF [12, 4, 8, 8, 8, 4, 4, 8, 8, 8, 8, 8, 4, 4]
  mdp_split_uninit (spF + 0x80#64) [8, 16]
  mdp_split_uninit (spF + 0x3c0#64) [104, 0x4e8, 32, 32, 32, 0x100, 344, 0x88]
  refine Reaches.mono_pre (by sep_perm)
    (b07_stage2a_clone_head_ok m a PoolHeap (rb0 := rb0) (r1660 := r1660) (rem := rem)
      (paP1 := paP1) (saP1 := saP1) (sd := sd) (sc := sc) (rc := rc)
      hplR hno_ven hmc_sym hmc_code hmdp hrt hpool hsp0 hf_le (by clear * - hrem; omega)
      h20 h30 h2m h3m hsc_b hrc_b0
      (by clear * - hpa1 hcost_p hv1p; omega) (by clear * - hsa1 hcost_s hv1s; omega)
      hr_sp hr_x19 hr_x26 hsimd1
      fun r17e0 o2 o3 rcOut scBs hsp_1 h19_1 h23_1 h24_1 h25_1 hsimd_1 hrcNe hrcAl hrcBnd _ => ?_)
  let paP6 := paP1 - mallocPhysCost sd.remoteIdentityPublic.length -
    mallocPhysCost sd.rootKey.length - amortizedProtoChainClonePhys sc -
    mallocPhysCost 104 - amortizedProtoChainClonePhys rc
  let saP6 := saP1 - mallocSlotsCost sd.remoteIdentityPublic.length -
    mallocSlotsCost sd.rootKey.length - amortizedProtoChainCloneSlots sc -
    mallocSlotsCost 104 - amortizedProtoChainCloneSlots rc
  refine Reaches.mono_pre (by sep_perm)
    (b07_stage2b1_clone_tail_ok m a PoolHeap (rb0 := rb0) (r17e0 := r17e0) (rem := rem)
      (paP6 := paP6) (saP6 := saP6)
      (rcOut := rcOut) (sd := sd) (ppk := ppk) (pkp := pkp)
      hplR hno_ven hmc_sym hmc_code hmdp hrt hpool hsp0 (by clear * - hrem; omega)
      h50 h60 hppk0 hpkp0 hppk_b hpkp_b h5m h6m
      (by clear * - hpa1 hcost_p hv1p; dsimp only [paP6]; omega)
      (by clear * - hsa1 hcost_s hv1s; dsimp only [saP6]; omega)
      hsp_1 h19_1 h23_1 h24_1 h25_1 hsimd_1
      fun r193c oPpk oPkp o5 o6 ppkPadOpt hsp_2 h19_2 h20_2 h21_2 h22_2 h23_2 h24_2 h25_2 h26_2
        h27_2 h28_2 hv8_2 hsimd_2 hppkPadO hoPpk_ne hoPpk_bnd hoPkp_ne hoPkp_bnd => ?_)
  have hss_r := repack_promoted_sessionStructure m.Block (a.futPtr + 0xf8#64) sd sc rc ppk pkp
    hss344 hsc_eq hrc_eq hppk_eq hpkp_eq
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hss_r
  refine reaches_apply_sub hss_r (by sep_frame; exact Entails.rfl) ?_
  have hlt63 := max_malloc_req_lt_pow63
  let paP10 := paP6 - mallocPhysCost ppk.baseKey.length - mallocPhysCost pkp.ciphertext.length -
    mallocPhysCost sd.aliceBaseKey.length - mallocPhysCost sd.pqRatchetState.length
  let saP10 := saP6 - mallocSlotsCost ppk.baseKey.length - mallocSlotsCost pkp.ciphertext.length -
    mallocSlotsCost sd.aliceBaseKey.length - mallocSlotsCost sd.pqRatchetState.length
  refine Reaches.mono_pre (by sep_perm)
    (b07_stage2b2_pack_and_try_ok m a (rb0 := rb0) (r193c := r193c) (rem := rem)
      (paP10 := paP10) (saP10 := saP10)
      (o1 := o1) (o2 := o2) (o3 := o3) (o5 := o5) (o6 := o6) (rcOut := rcOut) (oPpk := oPpk)
      (oPkp := oPkp) (nextPtr := nextPtr) (scBs := scBs) (ppkPadOpt := ppkPadOpt)
      (dqCt := dqCt) (dqR := dqR) (dqL := dqL) (dqTape := dqTape) (pm := pm)
      (innerAddrs := innerAddrs) (rName := rName) (lName := lName) (rDev := rDev) (lDev := lDev)
      (tape := tape) (sd := sd) (sc := sc) (rc := rc) (ppk := ppk) (pkp := pkp)
      hno_ven hmdp htry_dec ha hsp0 hf_le (by clear * - hrem; omega)
      hsc_eq hrc_eq hppk_eq hpkp_eq hppk0 hpkp0 (lt_of_le_of_lt hppk_b hlt63)
      (lt_of_le_of_lt hpkp_b hlt63) hppkPadO hoPpk_ne hoPpk_bnd hoPkp_ne hoPkp_bnd
      hrcNe hrcAl hrcBnd hver_eq hsm_addrs htry_bnd htry_err
      (by clear * - hpa1 hcost_p hv1p; dsimp only [paP10, paP6]; omega)
      (by clear * - hsa1 hcost_s hv1s; dsimp only [saP10, saP6]; omega)
      hsp_2 h19_2 h20_2 h21_2 h22_2 h23_2 h24_2 h25_2 h26_2 h27_2 h28_2 hv8_2 hsimd_2
      fun r2b10 sdErr w0 tail40 pa2 sa2 np' tp' hsp3 h8_3 h19_3 h25_3 h27_3 h28_3 hsimd3 hw0 htl40 hpa2 hsa2 => ?_)
  exact Reaches.mono_pre (by sep_perm)
    (hcont r2b10 sdErr w0 tail40 pa2 sa2 np' tp' hsp3 h8_3 h19_3 h25_3 h27_3 h28_3 hsimd3 hw0 htl40
      (by dsimp only [paP10, paP6] at hpa2; clear * - hpa2 hcost_p hv1p; omega)
      (by dsimp only [saP10, saP6] at hsa2; clear * - hsa2 hcost_s hv1s; omega))

/-! ## 4. Stage 3 (`+0x2b10 -> ret`): Error Handling, `.unwrap_or_default()`, `save_identity`, `store_session`, & Epilogue -/

/-- Drops `SessionStructureOwn (spF + 0xa70)` and `B07ErrsVecOwn m.Block spF hasErr` at
`+0x32a0 -> +0x32e8`, framing out all other resources. -/
private theorem b07_drop_ss_and_errs_32a0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpArgs)
    {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hmdp : ctx ⊢ CodeAtomLoaded bug07MdpAtom pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ m.Ctx)
    (hdrop_ss : ∀ ptr sd pa sa,
      AbiCallOk onExit (pl.atomAddr bug07DropSsId) ctx
        (dropGlueSessionStructureSpec m.Heap m.Block ptr sd pa sa m.freeStackNeed))
    (hdrop_spe : ∀ ptr pa sa,
      AbiCallOk onExit (pl.atomAddr bug07DropSpeId) ctx
        (dropGlueSpeAnySpec m.Heap m.Block ptr pa sa m.freeStackNeed))
    {rb0 r32 : MachineRegs} {rem pa sa : Nat} {hasErr : Bool} {sdErr : ProtoSessionData}
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hrem : 256 + m.freeStackNeed ≤ rem)
    (hr_sp : r32.sp = rb0.sp - 0xcc0#64) (hr_x19 : r32.x19 = a.futPtr)
    (hr_x25 : r32.x25 = a.remoteAddrPtr) (hr_x26 : r32.x26 = (rb0.sp - 0xcc0#64) + 0x350#64)
    (hr_x27 : r32.x27 = (rb0.sp - 0xcc0#64) + 0x220#64) (hr_x28 : r32.x28 = a.cxPtr)
    (hsimd : SimdV10To15Eq rb0 r32)
    (hcont : ∀ rE : MachineRegs,
      rE.sp = rb0.sp - 0xcc0#64 → rE.x19 = a.futPtr → rE.x23 = r32.x23 →
      rE.x25 = a.remoteAddrPtr → rE.x26 = (rb0.sp - 0xcc0#64) + 0x350#64 →
      rE.x27 = (rb0.sp - 0xcc0#64) + 0x220#64 → rE.x28 = a.cxPtr → SimdV10To15Eq rb0 rE →
      let spF := rb0.sp - 0xcc0#64
      Reaches onExit (pl.atomAddr bug07MdpAtom.id + 0x32e8#64)
        (ctx ∗ regsOwn rE ∗ StackBelow spF rem ∗
          ptsToUninit (spF + 0x3a8#64) 24 ∗ ptsToUninit (spF + 0xa70#64) 344 ∗
          m.Heap pa sa ∗ Frame) post) :
    let spF := rb0.sp - 0xcc0#64
    Reaches onExit (pl.atomAddr bug07MdpAtom.id + 0x32a0#64)
      (ctx ∗ regsOwn r32 ∗ StackBelow spF rem ∗
        B07ErrsVecOwn m.Block spF hasErr ∗
        SessionStructureOwn m.Block (spF + 0xa70#64) .full sdErr ∗
        m.Heap pa sa ∗ Frame) post := by
  intro spF
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; clear * - hsp0; bv_omega
  have hdealloc_ok := fun ptr req pa' sa' =>
    dealloc_no_refund_in_rt_ctx m ptr req pa' sa' hplR hrt hm
  refine reaches_with_sub bug07MdpAtom b07Win32a0Atom 0x32a0 0 hmdp hno_ven b07Win32a0Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub32a0 hven32a0 => ?_
  have _ := hsub32a0
  have _ := hven32a0 b07Win32a0Atom.id 0x4; have _ := hven32a0 b07Win32a0Atom.id 0x1c
  have _ := hven32a0 b07Win32a0Atom.id 0x44
  rw [regs_eq_of_fields r32
    { r32 with sp := spF, x19 := a.futPtr, x25 := a.remoteAddrPtr,
               x26 := spF + 0x350#64, x27 := spF + 0x220#64, x28 := a.cxPtr }
    (hsp := hr_sp) (h19 := hr_x19) (h25 := hr_x25) (h26 := hr_x26) (h27 := hr_x27) (h28 := hr_x28)]
  sym_steps 1
  have hdss_st : (256 + m.freeStackNeed : Nat) ≤ rem := by clear * - hrem; omega
  sym_call (liftSubAtomOk bug07MdpAtom.id b07Win32a0Atom 0x32a0 (hdrop_ss (spF + 0xa70#64) sdErr pa sa))
  have hcsDss1 := ‹CalleeSavedPreserved _ _›
  cases hasErr with
  | false =>
    dsimp only [B07ErrsVecOwn]; simp only [Bool.false_eq_true, ↓reduceIte]
    sym_steps 5; sym_bind_regs rE0
    mdp_exit_to bug07MdpAtom.id ctx 0x32e8#64
    refine reaches_forget_vecHdr24 (spF + 0x3a8#64) _ _ _
      (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    exact Reaches.mono_pre (by sep_perm)
      (hcont rE0 rfl rfl rfl rfl rfl rfl rfl (mdp_simd_after_call hsimd hcsDss1))
  | true =>
    dsimp only [B07ErrsVecOwn]; simp only [↓reduceIte]
    sym_open_inv as ⟨errCap, errBuf, h1le, hc63, h48_63, hbufNe, hbufAl, hbufBnd⟩
    sym_steps 5
    have hdspe_st : (32 + m.freeStackNeed : Nat) ≤ rem := by clear * - hrem; omega
    sym_call (liftSubAtomOk bug07MdpAtom.id b07Win32a0Atom 0x32a0 (hdrop_spe errBuf pa sa))
    have hcsDspe1 := ‹CalleeSavedPreserved _ _›
    have herr_mrg : (ptsToUninit errBuf 48 ∗ ptsToUninit (errBuf + 48#64) (48 * errCap - 48)) =
        ptsToUninit errBuf (48 * errCap) := by
      have h := (ptsToUninit_add (addr := errBuf) (m := 48) (n := 48 * errCap - 48) (by omega)).symm
      rw [show 48 + (48 * errCap - 48) = 48 * errCap by omega] at h; exact h
    sep_rw [Entails.of_eq herr_mrg]
    sym_steps 5; sym_branch hcbz_cap
    · exact False.elim ((by omega : errCap ≠ 0) ((ofNat64_eq_zero_iff (by omega)).mp hcbz_cap))
    sym_steps 4
    have hmul48 : ((BitVec.ofNat 64 errCap + (BitVec.ofNat 64 errCap <<< 1)) <<< 4) =
        BitVec.ofNat 64 (48 * errCap) := by
      have hc1 : (BitVec.ofNat 64 errCap).toNat = errCap := ofNat64_toNat (by omega)
      have hc48 : (BitVec.ofNat 64 (48 * errCap)).toNat = 48 * errCap := ofNat64_toNat (by omega)
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, hc1, hc48, Nat.shiftLeft_eq, Nat.reducePow]; omega
    rw [hmul48]
    have hfree_rem : m.freeStackNeed ≤ rem := by clear * - hrem; omega
    sym_call (liftSubSymOk bug07MdpAtom.id b07Win32a0Atom 0x32a0
      (hdealloc_ok errBuf (48 * errCap) pa sa))
    have hcsDeE := ‹CalleeSavedPreserved _ _›
    sym_bind_regs rE1
    mdp_exit_to bug07MdpAtom.id ctx 0x32e8#64
    refine reaches_forget_vecHdr24 (spF + 0x3a8#64) _ _ _
      (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    exact Reaches.mono_pre (by sep_perm)
      (hcont rE1 rfl rfl rfl rfl rfl rfl rfl
        (mdp_simd_after_call (mdp_simd_after_call (mdp_simd_after_call hsimd hcsDss1) hcsDspe1) hcsDeE))

/-- Common return tail `+0x35d4 -> ret` (`b07Win35b8Atom` localOff `0x1c`), writing
`Poll::Ready(Ok([]))`, restoring `MdpSavedRegs`, freeing stack frame `3264`, and returning. -/
private theorem b07_ret_35d4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpArgs)
    {rb0 rR : MachineRegs} {rem prevCap : Nat} {prevBuf : BitVec 64}
    {vecBs24 tail16 : List (BitVec 8)} {Frame Out : SepProp}
    (hmdp : ctx ⊢ CodeAtomLoaded bug07MdpAtom pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (ha : MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3264 ≤ rb0.sp.toNat)
    (hvec24 : vecBs24.length = 24) (ht16 : tail16.length = 16)
    (hvec_eq : vecBs24 = leBytes64 0#64 ++ leBytes64 1#64 ++ leBytes64 0#64)
    (hR_sp : rR.sp = rb0.sp - 0xcc0#64) (hR_19 : rR.x19 = a.futPtr)
    (hR_23 : rR.x23.truncate 32 = word32OfBytesLE vecBs24 0)
    (hR_27 : rR.x27 = (rb0.sp - 0xcc0#64) + 0x220#64) (hsimdR : SimdV10To15Eq rb0 rR)
    (hwand : (PollReadyVecResultOwn m.Block a.pollSretPtr (some []) ∗ MdpFutDone a) ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 0xcc0#64
    let tail40 := vecBs24 ++ tail16
    Reaches onExit (pl.atomAddr bug07MdpAtom.id + 0x35d4#64)
      (ctx ∗ regsOwn rR ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
        ptsToUninit a.futPtr 0xe0 ∗
        ptsToU64 (a.futPtr + 0xe0#64) .full (BitVec.ofNat 64 prevCap) ∗
        ptsToU64 (a.futPtr + 0xe8#64) .full prevBuf ∗ ptsToU64 (a.futPtr + 0xf0#64) .full 0#64 ∗
        ptsToUninit (a.futPtr + 0xf8#64) 0x1c8 ∗
        ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
        ptsToUninit spF 0xe0 ∗ ptsToU64 (spF + 0xe0#64) .full a.pollSretPtr ∗
        ptsToUninit (spF + 0xe8#64) 0x268 ∗
        ptsTo (spF + 0x350#64) .full
          (leBytes128 (word128OfBytesLE (tail40.drop 4) 0) ++
            leBytes128 (word128OfBytesLE (tail40.drop 20) 0)) ∗
        ptsToU32 (spF + 0x370#64) .full (word32OfBytesLE (tail40.drop 36) 0) ∗
        ptsToUninit (spF + 0x374#64) 0x8dc ∗ MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 3264) ∗ Out) := by
  intro spF tail40
  rcases ha with ⟨_, hsret_al, hsret_48, _, _, hfut_bnd, _⟩
  have _ := hsret_al; have _ := hsp0
  refine reaches_with_sub bug07MdpAtom b07Win35b8Atom 0x35b8 0x1c hmdp hno_ven b07Win35b8Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub _ => ?_
  have _ := hsub
  rw [regs_eq_of_fields rR
    { rR with sp := spF, x19 := a.futPtr, x27 := spF + 0x220#64 }
    (hsp := hR_sp) (h19 := hR_19) (h27 := hR_27)]
  dsimp only [spF, MdpSavedRegs]
  rw [← ptsToU128_pair_eq,
    show ((rb0.sp - 0xcc0#64) + 0x350#64) + 16#64 = (rb0.sp - 0xcc0#64) + 0x360#64 by bv_omega]
  sym_steps 19
  refine reaches_forget_vecHdr24 (a.futPtr + 0xe0#64) _ _ _
    (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  mdp_forget [((rb0.sp - 0xcc0#64) + 0xe0#64, 8), ((rb0.sp - 0xcc0#64) + 0x350#64, 16),
    ((rb0.sp - 0xcc0#64) + 0x360#64, 16), ((rb0.sp - 0xcc0#64) + 0x370#64, 4)]
  mdp_merge_uninit a.futPtr [0xe0, 24, 0x1c8]
  mdp_merge_uninit (rb0.sp - 0xcc0#64) [0xe0, 8, 0x268, 16, 16, 4, 0x8dc]
  refine mdp_free_stack 3264 0xc50 rfl (by decide) hf_le
    (by dsimp only [MdpSavedRegs]; sep_frame; exact Entails.rfl) ?_
  sym_steps 1; sym_bind_regs rbFin
  have hcs : CalleeSavedPreserved rb0 rbFin := by
    rcases hsimdR with ⟨e10, e11, e12, e13, e14, e15⟩
    exact { x19_eq := by simp [rbFin], x20_eq := by simp [rbFin], x21_eq := by simp [rbFin],
            x22_eq := by simp [rbFin], x23_eq := by simp [rbFin], x24_eq := by simp [rbFin],
            x25_eq := by simp [rbFin], x26_eq := by simp [rbFin], x27_eq := by simp [rbFin],
            x28_eq := by simp [rbFin], x29_eq := by simp [rbFin], sp_eq := by dsimp only [rbFin],
            d8_eq := by simp [rbFin], d9_eq := by simp [rbFin],
            d10_eq := e10, d11_eq := e11, d12_eq := e12, d13_eq := e13, d14_eq := e14, d15_eq := e15 }
  have hx30_fin : word64OfBytesLE (AtomSep.Pure.readSlice (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) 0 16) 8 = rb0.x30 := by
    rw [readSlice16_leBytes64_pair, word64_leBytes64_pair_8]
  try rw [hx30_fin]
  have hemp_w : emp ⊢ (ptsTo (a.pollSretPtr + 8#64) .full vecBs24 -∗
      RustVecU8Own m.Block (a.pollSretPtr + 8#64) .full []) :=
    sepImp_intro (Entails.trans (sepConj_elim_right _ _)
      (by rw [hvec_eq]; exact b07_empty_vec_own m.Block (a.pollSretPtr + 8#64) (by clear * - hsret_48; bv_omega)))
  refine Reaches.mono_pre (by rw [← emp_sepConj (regsOwn rbFin)]; exact Entails.rfl) ?_
  refine reaches_apply_sub hemp_w (by sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre
    (by dsimp only [tail40, MdpFutDone, ptsToU64, ptsToU32, ptsToU128, ptsToU8]
        simp only [
          show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)) = 1#8 from rfl]
        sep_frame; exact Entails.rfl)
    (mdp_ret_finish_ok (m := m) (a := a) (rb0 := rb0) (rb := { rR with x22 := rR.x23 })
      (rbFin := rbFin) (rem := rem) (frameSize := 3264) (pt := []) (vecBs24 := vecBs24)
      (tail16 := tail16) (Frame := Frame) (Out := Out) hsret_48 hvec24 ht16 hR_23 hcs hwand)

/-- Join point `+0x32a0 -> ret`: drops cloned `SessionStructure`, `errs`, and error at `spF + 0x260`,
writes empty `Vec<u8>` (`.unwrap_or_default()`), runs `save_identity` and `store_session`,
drops the loaded session record, and returns `Poll::Ready(Ok([]))`. -/
private theorem b07_join_32a0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpArgs)
    {abortPre Frame Out : SepProp}
    (sdeps : CliExtStoresSpqr onExit pl ctx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps cliStoresSpqrOps abortPre)
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hmdp : ctx ⊢ CodeAtomLoaded bug07MdpAtom pl) (hm : ctx ⊢ m.Ctx)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl)
    (hdrop_ss : ∀ ptr sd pa sa,
      AbiCallOk onExit (pl.atomAddr bug07DropSsId) ctx
        (dropGlueSessionStructureSpec m.Heap m.Block ptr sd pa sa m.freeStackNeed))
    (hdrop_spe : ∀ ptr pa sa,
      AbiCallOk onExit (pl.atomAddr bug07DropSpeId) ctx
        (dropGlueSpeAnySpec m.Heap m.Block ptr pa sa m.freeStackNeed))
    {rb0 r32 : MachineRegs} {rem pa sa : Nat} {hasErr : Bool}
    {dqCt dqR dqFs : Dfrac} {entries : FsPath → Option FsEntry}
    {pm : PreKeySignalMessage} {innerAddrs : Option (List (BitVec 8))}
    {rName : List (BitVec 8)} {rDev : BitVec 8}
    {chIdPeers chSess : DirChanges} {sd sdErr : ProtoSessionData} {serBs : List (BitVec 8)}
    (ha : MdpArgsValid a) (hid80 : a.identityStorePtr.toNat + 80 ≤ 2 ^ 64)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3264 ≤ rb0.sp.toNat)
    (hrem : 256 + cliStoresSpqrOps.pollStack + m.mallocStackNeed + m.freeStackNeed ≤ rem)
    (hrn : rName.length ≤ 8180)
    (hch_peers : chIdPeers.length ≤ 64) (hv_peers : DirValidRead entries identitiesDirBytes chIdPeers rName)
    (hpeer : evalPeerIdentity entries chIdPeers rName = some (some pm.identityKey))
    (hch_sess : chSess.length ≤ 64)
    (hser_bnd : cliStoresSpqrOps.sessSerBounded [] (some sd))
    (hser_ok : cliStoresSpqrOps.sessEnc [] (some sd) = some serBs)
    (hpa : mallocPhysCost 32 + cliStoresSpqrOps.pollPhys +
      mallocPhysCost 32 + cliStoresSpqrOps.sessPollPhys ≤ pa)
    (hsa : mallocSlotsCost 32 + cliStoresSpqrOps.pollSlots +
      mallocSlotsCost 32 + cliStoresSpqrOps.sessPollSlots ≤ sa)
    (hr_sp : r32.sp = rb0.sp - 0xcc0#64) (hr_x19 : r32.x19 = a.futPtr)
    (hr_x23_ne : r32.x23 ≠ resultOkNeg2Word) (hr_x25 : r32.x25 = a.remoteAddrPtr)
    (hr_x26 : r32.x26 = (rb0.sp - 0xcc0#64) + 0x350#64)
    (hr_x27 : r32.x27 = (rb0.sp - 0xcc0#64) + 0x220#64)
    (hr_x28 : r32.x28 = a.cxPtr) (hsimd : SimdV10To15Eq rb0 r32)
    (hout : ∀ paFin saFin,
      pa - (mallocPhysCost 32 + cliStoresSpqrOps.pollPhys +
        mallocPhysCost 32 + cliStoresSpqrOps.sessPollPhys) ≤ paFin →
      sa - (mallocSlotsCost 32 + cliStoresSpqrOps.pollSlots +
        mallocSlotsCost 32 + cliStoresSpqrOps.sessPollSlots) ≤ saFin →
      (PollReadyVecResultOwn m.Block a.pollSretPtr (some []) ∗ MdpFutDone a ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
        DirOwn m.Block (a.identityStorePtr + 40#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full
          (dirUpsert chIdPeers rName pm.identityKey.publicKey.serialize) ∗
        DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full
          (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap paFin saFin ∗ Frame) ⊢ Out) :
    let spF := rb0.sp - 0xcc0#64
    Reaches onExit (pl.atomAddr bug07MdpAtom.id + 0x32a0#64)
      (ctx ∗ regsOwn r32 ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
        MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
        RustVecVecU8Own m.Block (a.futPtr + 0xe0#64) .full [] ∗
        SessionStructureOwn m.Block (a.futPtr + 0xf8#64) .full sd ∗
        ptsToUninit a.futPtr 0x70 ∗ ptsToUninit (a.futPtr + 0x250#64) 0x48 ∗
        ptsToU32 (a.futPtr + 0x298#64) .full 2#32 ∗ ptsToUninit (a.futPtr + 0x29c#64) 0x24 ∗
        ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
        ptsToUninit spF 0x78 ∗ ptsToU64 (spF + 0x78#64) .full (a.ctPtr + 0xc8#64) ∗
        ptsToUninit (spF + 0x80#64) 0x60 ∗ ptsToU64 (spF + 0xe0#64) .full a.pollSretPtr ∗
        ptsToUninit (spF + 0xe8#64) 0x178 ∗
        SignalProtocolErrorAnyOwn m.Block (spF + 0x260#64) .full ∗
        ptsToUninit (spF + 0x290#64) 0x118 ∗ B07ErrsVecOwn m.Block spF hasErr ∗
        ptsToUninit (spF + 0x3c0#64) 0x6b0 ∗
        SessionStructureOwn m.Block (spF + 0xa70#64) .full sdErr ∗
        ptsToUninit (spF + 0xbc8#64) 0x88 ∗ MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
        DirOwn m.Block (a.identityStorePtr + 40#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa sa ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 3264) ∗ Out) := by
  intro spF
  have ha_valid := ha
  rcases ha with ⟨_, _, _, _, _, hfut_bnd, _, _, _, _, _, hct_248, _⟩
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; clear * - hsp0 hf_le; bv_omega
  have hsp_lt : spF.toNat + 0xc50 ≤ 2 ^ 64 := by dsimp only [spF]; clear * - hf_le; bv_omega
  have h3c0_al : (spF + 0x3c0#64).toNat % 8 = 0 := by clear * - hspF_al hsp_lt; bv_omega
  have h3c0_48 : (spF + 0x3c0#64).toNat + 48 ≤ 2 ^ 64 := by clear * - hsp_lt; bv_omega
  have hdealloc_ok := fun ptr req pa' sa' =>
    dealloc_no_refund_in_rt_ctx m ptr req pa' sa' hplR sdeps.runtimeCtx hm
  refine Reaches.mono_pre (by sep_perm)
    (b07_drop_ss_and_errs_32a0 m a hplR hno_ven hmdp sdeps.runtimeCtx hm hdrop_ss hdrop_spe
      (rb0 := rb0) (r32 := r32) (rem := rem) (pa := pa) (sa := sa) (hasErr := hasErr) (sdErr := sdErr)
      hsp0 (by clear * - hrem; omega) hr_sp hr_x19 hr_x25 hr_x26 hr_x27 hr_x28 hsimd
      fun rE hE_sp hE_19 hE_23 hE_25 hE_26 hE_27 hE_28 hsimdE => ?_)
  -- 1. `b07Win32a0Atom` (`localOff = 0x48`): `.unwrap_or_default()`, `drop_spe`, `save_identity` -> `+0x3430`
  dsimp only
  sep_rw [cliAddressOwn_split_ref m.Block a.remoteAddrPtr dqR rName rDev]
  sym_open_inv as ⟨pad7R, hpad7R⟩
  dsimp only [PreKeySignalMessageOwn]; sym_open_inv as ⟨pad7Pm, _, hpad7Pm⟩
  dsimp only [MdpArgsBlock]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hp_98 := ptsToU64_pair_eq (a.futPtr + 0x98#64) a.identityStorePtr (pl.atomAddr identityStoreVtAtom.id)
  have hp_88 := ptsToU64_pair_eq (a.futPtr + 0x88#64) a.sessionStorePtr (pl.atomAddr sessionStoreVtAtom.id)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp_98 hp_88
  sep_rw [hp_98]
  mdp_split_uninit (a.futPtr + 0x250#64) [0x30, 8, 8, 8]
  mdp_split_uninit (a.futPtr + 0x2c1#64) [7, 8, 8, 0x500]
  mdp_split_uninit (spF + 0x290#64) [32, 4, 0xf4]
  mdp_split_uninit (spF + 0x3c0#64) [48, 0x680]
  refine reaches_pers_extract (mdp_vt_save_id hvt) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_fut_vt sdeps.vt_save_identity (by sep_frame; exact Entails.rfl) ?_
  dsimp only
  refine reaches_with_sub bug07MdpAtom b07Win32a0Atom 0x32a0 0x48 hmdp hno_ven b07Win32a0Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub32a0 hven32a0 => ?_
  have _ := hsub32a0
  have _ := hven32a0 b07Win32a0Atom.id 0x7c; have _ := hven32a0 b07Win32a0Atom.id 0x10c
  rw [regs_eq_of_fields rE
    { rE with sp := spF, x19 := a.futPtr, x23 := r32.x23, x25 := a.remoteAddrPtr,
              x26 := spF + 0x350#64, x27 := spF + 0x220#64, x28 := a.cxPtr }
    (hsp := hE_sp) (h19 := hE_19) (h23 := hE_23) (h25 := hE_25)
    (h26 := hE_26) (h27 := hE_27) (h28 := hE_28)]
  sym_steps 2; sym_branch hbr_neg2; swap
  · exact False.elim (neg2_add2_ne_zero hr_x23_ne (by simpa using hbr_neg2))
  sym_steps 5
  have hdspe_st : (32 + m.freeStackNeed : Nat) ≤ rem := by clear * - hrem; omega
  sym_call (liftSubAtomOk bug07MdpAtom.id b07Win32a0Atom 0x32a0 (hdrop_spe (spF + 0x260#64) pa sa))
  have hcsDspe0 := ‹CalleeSavedPreserved _ _›
  sym_steps 4; sym_step; sym_bind_regs rCallS
  have hsimdCS : SimdV10To15Eq rb0 rCallS := mdp_simd_after_call hsimdE hcsDspe0
  refine reaches_blr_call (rb := rCallS) (cap := rem)
    (nextPc := (shiftAtomPl pl bug07MdpAtom.id b07Win32a0Atom.id 0x32a0).atomAddr b07Win32a0Atom.id + 0x94#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (sdeps.save_identity_ok a.identityStorePtr a.remoteAddrPtr (a.ctPtr + 0xc8#64) pa sa))
    hspF_al rfl (by dsimp [saveIdentitySpec, boxed32Ptr3TraitSpec]; clear * - hrem; omega)
    (by dsimp only [saveIdentitySpec, boxed32Ptr3TraitSpec]
        rw [pure_eq_emp ⟨rfl, rfl, rfl, by clear * - hpa; omega, by clear * - hsa; omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rS1 hcsS1 => ?_
  dsimp only [saveIdentitySpec, boxed32Ptr3TraitSpec]; sym_open_inv as ⟨hvt_s1⟩
  have hsimdS1 : SimdV10To15Eq rb0 rS1 := simdV10To15Eq_step hsimdCS hcsS1
  rw [regs_eq_of_fields rS1
    { rS1 with sp := spF, x1 := pl.atomAddr saveIdentityFutVtAtom.id, x19 := a.futPtr,
               x25 := a.remoteAddrPtr, x26 := spF + 0x350#64, x27 := spF + 0x220#64, x28 := a.cxPtr }
    (hsp := hcsS1.sp_eq) (h1 := hvt_s1) (h19 := hcsS1.x19_eq) (h25 := hcsS1.x25_eq)
    (h26 := hcsS1.x26_eq) (h27 := hcsS1.x27_eq) (h28 := hcsS1.x28_eq)]
  sym_steps 5; sym_step; sym_bind_regs rPollS
  refine reaches_blr_call (rb := rPollS) (cap := rem)
    (nextPc := (shiftAtomPl pl bug07MdpAtom.id b07Win32a0Atom.id 0x32a0).atomAddr b07Win32a0Atom.id + 0xac#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (sdeps.poll_save_identity_ok (spF + 0x3c0#64) rS1.x0 a.identityStorePtr a.remoteAddrPtr
        (a.ctPtr + 0xc8#64) dqR dqCt dqFs entries chIdPeers rName rDev pm.identityKey
        (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32)))
    hspF_al rfl (by dsimp [saveIdentityPollSpec]; clear * - hrem; omega)
    (by dsimp only [saveIdentityPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h3c0_al, h3c0_48, hid80, hrn, hch_peers, hv_peers,
          by clear * - hpa; omega, by clear * - hsa; omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rS2 hcsS2 => ?_
  dsimp only [saveIdentityPollSpec]; sym_open_inv as ⟨paS, saS, hpaS, hsaS⟩
  have hsimdS2 : SimdV10To15Eq rb0 rS2 := simdV10To15Eq_step hsimdS1 hcsS2
  refine reaches_bupd_sub (boxedFut32Ptr3_to_raw m.Block rS1.x0 a.identityStorePtr a.remoteAddrPtr
    (a.ctPtr + 0xc8#64) 1#8) (by sep_frame; exact Entails.rfl) ?_
  dsimp only [BoxedFutRawOwn]; sym_open_inv as ⟨hsf_ne, _, _⟩
  rw [hpeer]; dsimp only [PollReadyBoolResultOwn]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
  sym_open_inv as ⟨t39S, _, ht39S⟩
  have hjoinS := join_bool_tail40 (spF + 0x3c8#64) 0#8 ht39S
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hjoinS
  sep_rw [Entails.of_eq hjoinS]
  let bs40S : List (BitVec 8) := 0#8 :: t39S
  have hbs40S : bs40S.length = 40 := by simp [bs40S, ht39S]
  have h40S_sp := split_tail40_for_exit (spF + 0x3c8#64) hbs40S
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h40S_sp
  sep_rw [Entails.of_eq h40S_sp]
  rw [regs_eq_of_fields rS2
    { rS2 with sp := spF, x19 := a.futPtr, x25 := a.remoteAddrPtr,
               x26 := spF + 0x350#64, x27 := spF + 0x220#64, x28 := a.cxPtr }
    (hsp := hcsS2.sp_eq) (h19 := hcsS2.x19_eq) (h25 := hcsS2.x25_eq)
    (h26 := hcsS2.x26_eq) (h27 := hcsS2.x27_eq) (h28 := hcsS2.x28_eq)]
  sym_steps 12; sym_bind_regs rPreDS
  have hsimdPDS : SimdV10To15Eq rb0 rPreDS := simdV10To15Eq_upd hsimdS2
  mdp_drop_noop pl bug07MdpAtom.id ctx b07Win32a0Atom 0x32a0 rPreDS spF rem 0xfc#64
    hspF_al sdeps.fut_drop_noop_ok rDS hcsDS
  have hsimdDS : SimdV10To15Eq rb0 rDS := simdV10To15Eq_step hsimdPDS hcsDS
  rw [regs_eq_of_fields rDS
    { rDS with sp := spF, x19 := a.futPtr, x21 := rS1.x0, x22 := resultOkNeg2Word,
               x24 := pl.atomAddr saveIdentityFutVtAtom.id, x25 := a.remoteAddrPtr,
               x26 := spF + 0x350#64, x27 := spF + 0x220#64, x28 := a.cxPtr }
    (hsp := hcsDS.sp_eq) (h19 := hcsDS.x19_eq) (h21 := hcsDS.x21_eq) (h22 := hcsDS.x22_eq)
    (h24 := hcsDS.x24_eq) (h25 := hcsDS.x25_eq) (h26 := hcsDS.x26_eq)
    (h27 := hcsDS.x27_eq) (h28 := hcsDS.x28_eq)]
  have hfree_rem : m.freeStackNeed ≤ rem := by clear * - hrem; omega
  sym_steps 4
  sym_call (liftSubSymOk bug07MdpAtom.id b07Win32a0Atom 0x32a0 (hdealloc_ok rS1.x0 32 paS saS))
  have hcsDeS := ‹CalleeSavedPreserved _ _›
  sym_steps 5; sym_bind_regs r3430
  have hsimd3430 : SimdV10To15Eq rb0 r3430 := mdp_simd_after_call hsimdDS hcsDeS
  mdp_exit_to bug07MdpAtom.id ctx 0x3430#64
  -- 2. `b07Win3430Atom` (`+0x3430 -> +0x35b8`): `store_session`, drop `SessionStructure`
  sep_rw [← hp_98, hp_88, Entails.of_eq h40S_sp.symm]
  refine reaches_apply_sub (repack_pksm_own hct_248 hpad7Pm) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (spF + 0x3c8#64) 40 (by sep_frame; exact Entails.rfl) hbs40S ?_
  mdp_forget [(a.futPtr + 0x2c8#64, 8), (a.futPtr + 0x2d0#64, 8), (a.futPtr + 0x298#64, 4),
    (spF + 0x78#64, 8), (spF + 0x290#64, 32), (spF + 0x2b0#64, 4), (spF + 0x3c0#64, 8)]
  mdp_merge_uninit spF [0x78, 8, 0x60]
  mdp_merge_uninit (spF + 0xe8#64) [0x178, 48, 32, 4, 0xf4, 24]
  mdp_merge_uninit (spF + 0x3c0#64) [8, 40]
  mdp_split_uninit (spF + 0xe8#64) [0x238, 32, 4, 12, 16, 4, 16, 0x4c]
  have hsr_repack := repack_sessionRecordRaw_some m.Block (a.futPtr + 0xe0#64) sd (by clear * - hfut_bnd; bv_omega)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsr_repack
  refine reaches_apply_sub hsr_repack (by sep_frame; exact Entails.rfl) ?_
  refine reaches_pers_extract (mdp_vt_store_session hvt) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_fut_vt sdeps.vt_store_session (by sep_frame; exact Entails.rfl) ?_
  dsimp only
  refine reaches_with_sub bug07MdpAtom b07Win3430Atom 0x3430 0 hmdp hno_ven b07Win3430Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub3430 hven3430 => ?_
  have _ := hsub3430; have _ := hven3430 b07Win3430Atom.id 0x8c; have _ := hven3430 b07Win3430Atom.id 0xc0
  sym_steps 4; sym_step; sym_bind_regs rCallT
  have hsimdCT : SimdV10To15Eq rb0 rCallT := simdV10To15Eq_upd hsimd3430
  refine reaches_blr_call (rb := rCallT) (cap := rem)
    (nextPc := (shiftAtomPl pl bug07MdpAtom.id b07Win3430Atom.id 0x3430).atomAddr b07Win3430Atom.id + 0x14#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (sdeps.store_session_ok a.sessionStorePtr a.remoteAddrPtr (a.futPtr + 0xe0#64) paS saS))
    hspF_al rfl (by dsimp [storeSessionSpec, boxed32Ptr3TraitSpec]; clear * - hrem; omega)
    (by dsimp only [storeSessionSpec, boxed32Ptr3TraitSpec]
        rw [pure_eq_emp ⟨rfl, rfl, rfl, by clear * - hpa hpaS; omega, by clear * - hsa hsaS; omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rT1 hcsT1 => ?_
  dsimp only [storeSessionSpec, boxed32Ptr3TraitSpec]; sym_open_inv as ⟨hvt_t1⟩
  have hsimdT1 : SimdV10To15Eq rb0 rT1 := simdV10To15Eq_step hsimdCT hcsT1
  rw [regs_eq_of_fields rT1
    { rT1 with sp := spF, x1 := pl.atomAddr storeSessionFutVtAtom.id, x19 := a.futPtr,
               x26 := spF + 0x350#64, x27 := spF + 0x220#64, x28 := a.cxPtr }
    (hsp := hcsT1.sp_eq) (h1 := hvt_t1) (h19 := hcsT1.x19_eq) (h26 := hcsT1.x26_eq)
    (h27 := hcsT1.x27_eq) (h28 := hcsT1.x28_eq)]
  sym_steps 5; sym_step; sym_bind_regs rPollT
  refine reaches_blr_call (rb := rPollT) (cap := rem)
    (nextPc := (shiftAtomPl pl bug07MdpAtom.id b07Win3430Atom.id 0x3430).atomAddr b07Win3430Atom.id + 0x2c#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (sdeps.poll_store_session_ok (spF + 0x3c0#64) rT1.x0 a.sessionStorePtr a.remoteAddrPtr
        (a.futPtr + 0xe0#64) dqR .full chSess rName rDev [] (some sd)
        (paS - mallocPhysCost 32) (saS - mallocSlotsCost 32)))
    hspF_al rfl (by dsimp [storeSessionPollSpec]; clear * - hrem; omega)
    (by dsimp only [storeSessionPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h3c0_al, h3c0_48, hrn, hch_sess, hser_bnd,
          by clear * - hpa hpaS; omega, by clear * - hsa hsaS; omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rT2 hcsT2 => ?_
  dsimp only [storeSessionPollSpec]; sym_open_inv as ⟨paT, saT, hpaT, hsaT⟩
  have hsimdT2 : SimdV10To15Eq rb0 rT2 := simdV10To15Eq_step hsimdT1 hcsT2
  refine reaches_bupd_sub (boxedFut32Ptr3_to_raw m.Block rT1.x0 a.sessionStorePtr a.remoteAddrPtr
    (a.futPtr + 0xe0#64) 1#8) (by sep_frame; exact Entails.rfl) ?_
  dsimp only [BoxedFutRawOwn]; sym_open_inv as ⟨htf_ne, _, _⟩
  rw [hser_ok]; dsimp only [PollReadyUnitResultOwn]; simp only [↓reduceIte]
  sym_open_inv as ⟨tail40U, _, ht40U⟩
  have h40U_sp := split_tail40_for_exit (spF + 0x3c8#64) ht40U
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h40U_sp
  sep_rw [Entails.of_eq h40U_sp]
  rw [regs_eq_of_fields rT2
    { rT2 with sp := spF, x19 := a.futPtr, x26 := spF + 0x350#64,
               x27 := spF + 0x220#64, x28 := a.cxPtr }
    (hsp := hcsT2.sp_eq) (h19 := hcsT2.x19_eq) (h26 := hcsT2.x26_eq)
    (h27 := hcsT2.x27_eq) (h28 := hcsT2.x28_eq)]
  sym_steps 12; sym_bind_regs rPreDT
  have hsimdPDT : SimdV10To15Eq rb0 rPreDT := simdV10To15Eq_upd hsimdT2
  mdp_drop_noop pl bug07MdpAtom.id ctx b07Win3430Atom 0x3430 rPreDT spF rem 0x7c#64
    hspF_al sdeps.fut_drop_noop_ok rDT hcsDT
  have hsimdDT : SimdV10To15Eq rb0 rDT := simdV10To15Eq_step hsimdPDT hcsDT
  rw [regs_eq_of_fields rDT
    { rDT with sp := spF, x19 := a.futPtr, x21 := rT1.x0, x22 := resultOkNeg2Word,
               x24 := pl.atomAddr storeSessionFutVtAtom.id, x26 := spF + 0x350#64,
               x27 := spF + 0x220#64, x28 := a.cxPtr }
    (hsp := hcsDT.sp_eq) (h19 := hcsDT.x19_eq) (h21 := hcsDT.x21_eq) (h22 := hcsDT.x22_eq)
    (h24 := hcsDT.x24_eq) (h26 := hcsDT.x26_eq) (h27 := hcsDT.x27_eq) (h28 := hcsDT.x28_eq)]
  sym_steps 4
  sym_call (liftSubSymOk bug07MdpAtom.id b07Win3430Atom 0x3430 (hdealloc_ok rT1.x0 32 paT saT))
  have hcsDeT := ‹CalleeSavedPreserved _ _›
  let vecBs24 : List (BitVec 8) := leBytes64 0#64 ++ leBytes64 1#64 ++ leBytes64 0#64
  have hvec24 : vecBs24.length = 24 := by simp [vecBs24]
  have hjoin_v24 :
      (ptsToU64 (a.futPtr + 0x280#64) .full 0#64 ∗ ptsToU64 (a.futPtr + 0x288#64) .full 1#64 ∗
        ptsToU64 (a.futPtr + 0x290#64) .full 0#64) = ptsTo (a.futPtr + 0x280#64) .full vecBs24 := by
    dsimp only [ptsToU64, vecBs24]
    have ha1 := (ptsTo_append (addr := a.futPtr + 0x280#64) (dq := .full)
      (bs1 := leBytes64 0#64) (bs2 := leBytes64 1#64) (by simp)).symm
    have ha2 := (ptsTo_append (addr := a.futPtr + 0x280#64) (dq := .full)
      (bs1 := leBytes64 0#64 ++ leBytes64 1#64) (bs2 := leBytes64 0#64) (by simp)).symm
    simp only [List.length_append, show ∀ x, (leBytes64 x).length = 8 by simp, Nat.reduceAdd,
      BitVec.add_assoc, BitVec.reduceAdd] at ha1 ha2
    rw [← ha2, ← ha1, sepConj_assoc]
  have hv24_sp := split_vec24_4_16_4 (a.futPtr + 0x280#64) hvec24
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hv24_sp
  sep_rw [Entails.of_eq hjoin_v24, Entails.of_eq hv24_sp]
  dsimp only [SessionRecordRawOwn, OptSessionStructureOwn]; sym_open_inv as ⟨_⟩
  rw [show (a.futPtr + 0xe0#64) + 0x18#64 = a.futPtr + 0xf8#64 by bv_omega]
  refine reaches_apply_sub (sessionStructure_peek_cap (a.futPtr + 0xf8#64) sd)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨cap0, RestSS0, hcap0_63⟩
  sym_steps 12; sym_branch hcmn0
  · exact False.elim (Bool.eq_false_iff.mp (ofNat64_add_one_ne_zero hcap0_63) hcmn0)
  refine reaches_apply_sub (restore_ss_cap_wand m.Block (a.futPtr + 0xf8#64) cap0 sd RestSS0)
    (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  sym_call (liftSubAtomOk bug07MdpAtom.id b07Win3430Atom 0x3430 (hdrop_ss (a.futPtr + 0xf8#64) sd paT saT))
  have hcsDss2 := ‹CalleeSavedPreserved _ _›
  dsimp only [RustVecVecU8Own]
  sym_open_inv as ⟨prevCap, prevBuf, _, _, hprevCap63, hprevCap24, hprevBufNe, _, hprevBufBnd⟩
  have hp_e8 := ptsToU64_pair_eq (a.futPtr + 0xe8#64) prevBuf 0#64
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp_e8
  sep_rw [hp_e8]
  sym_steps 2; sym_bind_regs r35b8
  have hsimd35b8 : SimdV10To15Eq rb0 r35b8 :=
    mdp_simd_after_call (mdp_simd_after_call hsimdDT hcsDeT) hcsDss2
  mdp_exit_to bug07MdpAtom.id ctx 0x35b8#64
  -- 3. `b07Win35b8Atom` (`+0x35b8 -> ret`): dealloc `prev` if `cap ≠ 0`, finish via `b07_ret_35d4`
  sep_rw [← hp_88, ← hp_e8, Entails.of_eq h40U_sp.symm]
  sep_rw [cliAddressOwn_of_ref m.Block a.remoteAddrPtr dqR rName rDev hpad7R]
  refine reaches_forget_argsBlock (a.futPtr + 0x70#64) a (by clear * - hfut_bnd; bv_omega)
    (by dsimp only [MdpArgsBlock, ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (spF + 0x3c8#64) 40 (by sep_frame; exact Entails.rfl) ht40U ?_
  mdp_forget [(a.futPtr + 0x280#64, 4), (a.futPtr + 0x284#64, 16), (a.futPtr + 0x294#64, 4),
    (a.futPtr + 0x2c8#64, 8), (a.futPtr + 0x2d0#64, 8), (spF + 0x320#64, 32),
    (spF + 0x340#64, 4), (spF + 0x3c0#64, 8)]
  mdp_merge_uninit a.futPtr [0x70, 0x70]
  mdp_merge_uninit (a.futPtr + 0xf8#64) [344, 0x30, 4, 16, 4, 4, 0x24]
  mdp_merge_uninit (a.futPtr + 0x2c1#64) [7, 8, 8, 0x500]
  mdp_merge_uninit (spF + 0xe8#64) [0x238, 32, 4, 12]
  mdp_merge_uninit (spF + 0x374#64) [0x4c, 8, 40, 0x680, 344, 0x88]
  refine reaches_mat_uninit (spF + 0x364#64) 16 (by sep_frame; exact Entails.rfl) fun tail16 ht16 => ?_
  let tail40 := vecBs24 ++ tail16
  have ht40 : tail40.length = 40 := by simp [tail40, hvec24, ht16]
  have ⟨_, hw4_eq, hw20_eq⟩ := tail40_words hvec24 ht16
  have ht16_u128 : ptsTo (spF + 0x364#64) .full tail16 =
      ptsToU128 (spF + 0x364#64) .full (word128OfBytesLE (tail40.drop 24) 0) := by
    have hd24 : tail40.drop 24 = tail16 := by simp [tail40, hvec24]
    dsimp only [ptsToU128]; rw [hd24, leBytes128_word128_exact ht16]
  have hrepack36 := repack_tail36_3558 (spF + 0x350#64) ht40
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hrepack36
  rw [hw4_eq, hw20_eq]; sep_rw [ht16_u128, hrepack36]
  refine reaches_with_sub bug07MdpAtom b07Win35b8Atom 0x35b8 0 hmdp hno_ven b07Win35b8Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub35b8 hven35b8 => ?_
  have _ := hsub35b8; have _ := hven35b8 b07Win35b8Atom.id 0x18
  let RetFrame :=
    PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
    CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
    DirOwn m.Block (a.identityStorePtr + 40#64)
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full
      (dirUpsert chIdPeers rName pm.identityKey.publicKey.serialize) ∗
    DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full
      (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗
    openatCap ∗ fsEntries dqFs entries ∗ m.Heap paT saT ∗ Frame
  sym_steps 2; sym_branch hcbz_prev
  · have hpc0 : prevCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcbz_prev
    subst hpc0; simp only [↓reduceIte, emp_sepConj]; sym_bind_regs r35d4
    mdp_exit_to bug07MdpAtom.id ctx 0x35d4#64
    exact Reaches.mono_pre (by dsimp only [RetFrame, ptsToU64]; sep_cancel)
      (b07_ret_35d4 m a (rR := r35d4) (prevCap := 0) (prevBuf := prevBuf) (vecBs24 := vecBs24)
        (tail16 := tail16) (Frame := RetFrame) (Out := Out) hmdp hno_ven ha_valid hsp0 hf_le
        hvec24 ht16 rfl rfl rfl (by dsimp only [r35d4]; bv_omega) rfl
        (simdV10To15Eq_upd hsimd35b8)
        (Entails.trans (by dsimp only [RetFrame]; sep_perm)
          (hout paT saT (by clear * - hpaS hpaT; omega) (by clear * - hsaS hsaT; omega))))
  · have hpc_ne : prevCap ≠ 0 := fun h0 => by subst h0; simp at hcbz_prev
    simp only [hpc_ne, ↓reduceIte, RustVecU8SliceOwn, List.length_nil, Nat.mul_zero,
      Nat.sub_zero, emp_sepConj]
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    sym_steps 5; rw [mul24_shift_eq (by clear * - hprevCap24; omega)]
    have _ := hprevBufNe; have _ := hprevBufBnd
    sym_call (liftSubSymOk bug07MdpAtom.id b07Win35b8Atom 0x35b8
      (hdealloc_ok prevBuf (24 * prevCap) paT saT))
    have hcsPrev := ‹CalleeSavedPreserved _ _›
    sym_bind_regs rAfterPrev
    mdp_exit_to bug07MdpAtom.id ctx 0x35d4#64
    exact Reaches.mono_pre (by dsimp only [RetFrame, ptsToU64]; sep_cancel)
      (b07_ret_35d4 m a (rR := rAfterPrev) (prevCap := prevCap) (prevBuf := prevBuf) (vecBs24 := vecBs24)
        (tail16 := tail16) (Frame := RetFrame) (Out := Out) hmdp hno_ven ha_valid hsp0 hf_le
        hvec24 ht16 rfl rfl rfl
        (by dsimp only [rAfterPrev]; bv_omega) rfl (mdp_simd_after_call hsimd35b8 hcsPrev)
        (Entails.trans (by dsimp only [RetFrame]; sep_perm)
          (hout paT saT (by clear * - hpaS hpaT; omega) (by clear * - hsaS hsaT; omega))))

/-- Stage 3 (`+0x2b10 -> ret`): dispatches `DuplicatedMessage` (`0x8000000000000017`) vs all other
`try_decrypt_with_state` errors (`try_decrypt_from_record::{closure#0}`, `grow_one_spe`, `"decryption failed"`
`InvalidMessage` construction) and finishes via `b07_join_32a0`. -/
private theorem b07_stage3_err_and_store_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpArgs)
    {abortPre Frame Out : SepProp}
    (pext : CliExtProtocol onExit pl ctx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps abortPre)
    (sdeps : CliExtStoresSpqr onExit pl ctx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps cliStoresSpqrOps abortPre)
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hmdp : ctx ⊢ CodeAtomLoaded bug07MdpAtom pl) (hm : ctx ⊢ m.Ctx)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (htry_rec : ctx ⊢ CodeAtomLoaded bug07TryDecRecAtom pl)
    (hlanon20 : ctx ⊢ RODataAtomLoaded bug07Lanon20Atom pl)
    (hcst40 : ctx ⊢ RODataAtomLoaded bug07Cst16Off40Atom pl)
    (hdrop_ss : ∀ ptr sd pa sa,
      AbiCallOk onExit (pl.atomAddr bug07DropSsId) ctx
        (dropGlueSessionStructureSpec m.Heap m.Block ptr sd pa sa m.freeStackNeed))
    (hdrop_spe : ∀ ptr pa sa,
      AbiCallOk onExit (pl.atomAddr bug07DropSpeId) ctx
        (dropGlueSpeAnySpec m.Heap m.Block ptr pa sa m.freeStackNeed))
    {rb0 r2b10 : MachineRegs} {rem pa2 sa2 : Nat} {w0 : BitVec 64} {tail40 : List (BitVec 8)}
    {dqCt dqR dqFs : Dfrac} {entries : FsPath → Option FsEntry}
    {pm : PreKeySignalMessage} {innerAddrs : Option (List (BitVec 8))}
    {rName : List (BitVec 8)} {rDev : BitVec 8}
    {chIdPeers chSess : DirChanges} {sd sdErr : ProtoSessionData} {serBs : List (BitVec 8)}
    (ha : MdpArgsValid a) (hid80 : a.identityStorePtr.toNat + 80 ≤ 2 ^ 64)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3264 ≤ rb0.sp.toNat)
    (hrem : 432 + synOpkProtocolOps.callStack + cliStoresSpqrOps.pollStack +
      m.mallocStackNeed + m.freeStackNeed ≤ rem)
    (hrn : rName.length ≤ 8180)
    (hch_peers : chIdPeers.length ≤ 64) (hv_peers : DirValidRead entries identitiesDirBytes chIdPeers rName)
    (hpeer : evalPeerIdentity entries chIdPeers rName = some (some pm.identityKey))
    (hch_sess : chSess.length ≤ 64)
    (hser_bnd : cliStoresSpqrOps.sessSerBounded [] (some sd))
    (hser_ok : cliStoresSpqrOps.sessEnc [] (some sd) = some serBs)
    (hpa2 : synOpkProtocolOps.callPhys + mallocPhysCost 17 + mallocPhysCost 32 +
      cliStoresSpqrOps.pollPhys + mallocPhysCost 32 + cliStoresSpqrOps.sessPollPhys ≤ pa2)
    (hsa2 : synOpkProtocolOps.callSlots + mallocSlotsCost 17 + mallocSlotsCost 32 +
      cliStoresSpqrOps.pollSlots + mallocSlotsCost 32 + cliStoresSpqrOps.sessPollSlots ≤ sa2)
    (hr_sp : r2b10.sp = rb0.sp - 0xcc0#64) (hr_x8 : r2b10.x8 = w0) (hr_x19 : r2b10.x19 = a.futPtr)
    (hr_x25 : r2b10.x25 = a.remoteAddrPtr) (hr_x27 : r2b10.x27 = (rb0.sp - 0xcc0#64) + 0x220#64)
    (hr_x28 : r2b10.x28 = a.cxPtr) (hsimd : SimdV10To15Eq rb0 r2b10)
    (htl40 : tail40.length = 40)
    (hout : ∀ paFin saFin,
      pa2 - (synOpkProtocolOps.callPhys + mallocPhysCost 17 + mallocPhysCost 32 +
        cliStoresSpqrOps.pollPhys + mallocPhysCost 32 + cliStoresSpqrOps.sessPollPhys) ≤ paFin →
      sa2 - (synOpkProtocolOps.callSlots + mallocSlotsCost 17 + mallocSlotsCost 32 +
        cliStoresSpqrOps.pollSlots + mallocSlotsCost 32 + cliStoresSpqrOps.sessPollSlots) ≤ saFin →
      (PollReadyVecResultOwn m.Block a.pollSretPtr (some []) ∗ MdpFutDone a ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
        DirOwn m.Block (a.identityStorePtr + 40#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full
          (dirUpsert chIdPeers rName pm.identityKey.publicKey.serialize) ∗
        DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full
          (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap paFin saFin ∗ Frame) ⊢ Out) :
    let spF := rb0.sp - 0xcc0#64
    Reaches onExit (pl.atomAddr bug07MdpAtom.id + 0x2b10#64)
      (ctx ∗ regsOwn r2b10 ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
        MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
        RustVecVecU8Own m.Block (a.futPtr + 0xe0#64) .full [] ∗
        SessionStructureOwn m.Block (a.futPtr + 0xf8#64) .full sd ∗
        ptsToUninit a.futPtr 0x70 ∗ ptsToUninit (a.futPtr + 0x250#64) 0x48 ∗
        ptsToU32 (a.futPtr + 0x298#64) .full 2#32 ∗ ptsToUninit (a.futPtr + 0x29c#64) 0x24 ∗
        ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
        ptsToUninit spF 0x78 ∗ ptsToU64 (spF + 0x78#64) .full (a.ctPtr + 0xc8#64) ∗
        ptsToUninit (spF + 0x80#64) 0x60 ∗ ptsToU64 (spF + 0xe0#64) .full a.pollSretPtr ∗
        ptsToUninit (spF + 0xe8#64) 0x178 ∗ ptsToU64 (spF + 0x260#64) .full w0 ∗
        ptsTo (spF + 0x268#64) .full tail40 ∗
        ((ptsToU64 (spF + 0x260#64) .full w0 ∗ ptsTo (spF + 0x268#64) .full tail40) -∗
          SignalProtocolErrorAnyOwn m.Block (spF + 0x260#64) .full) ∗
        ptsToUninit (spF + 0x290#64) 0xf0 ∗ ptsToU64 (spF + 0x380#64) .full a.remoteAddrPtr ∗
        ptsToUninit (spF + 0x388#64) 4 ∗ ptsToU8 (spF + 0x38c#64) .full 3#8 ∗
        ptsToUninit (spF + 0x38d#64) 3 ∗ ptsToU64 (spF + 0x390#64) .full (spF + 0x38c#64) ∗
        ptsToU64 (spF + 0x398#64) .full a.ctPtr ∗ ptsToU64 (spF + 0x3a0#64) .full (spF + 0x380#64) ∗
        ptsToU64 (spF + 0x3a8#64) .full 0#64 ∗ ptsToU64 (spF + 0x3b0#64) .full 8#64 ∗
        ptsToU64 (spF + 0x3b8#64) .full 0#64 ∗ ptsToUninit (spF + 0x3c0#64) 0x6b0 ∗
        SessionStructureOwn m.Block (spF + 0xa70#64) .full sdErr ∗
        ptsToUninit (spF + 0xbc8#64) 0x88 ∗ MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
        DirOwn m.Block (a.identityStorePtr + 40#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa2 sa2 ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 3264) ∗ Out) := by
  intro spF
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; clear * - hsp0 hf_le; bv_omega
  have hsp_lt : spF.toNat + 0xc50 ≤ 2 ^ 64 := by dsimp only [spF]; clear * - hf_le; bv_omega
  refine mdp_with_maxLog bug07MdpAtom.id b07Win2b10Atom 0x2b10 hlog (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_sub bug07MdpAtom b07Win2b10Atom 0x2b10 0 hmdp hno_ven b07Win2b10Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub2b10 hven2b10 => ?_
  have _ := hsub2b10; have _ := hven2b10 b07Win2b10Atom.id 0x44; have _ := hven2b10 b07Win2b10Atom.id 0x5c
  rw [regs_eq_of_fields r2b10
    { r2b10 with sp := spF, x8 := w0, x19 := a.futPtr, x25 := a.remoteAddrPtr,
                 x27 := spF + 0x220#64, x28 := a.cxPtr }
    (hsp := hr_sp) (h8 := hr_x8) (h19 := hr_x19) (h25 := hr_x25) (h27 := hr_x27) (h28 := hr_x28)]
  sym_steps 5; sym_branch hdup23
  · -- Case A: `w0 == DuplicatedMessage` -> jump to `0x32a0` (`hasErr = false`)
    sym_bind_regs r32a0_dup
    mdp_exit_to bug07MdpAtom.id ctx 0x32a0#64
    refine reaches_apply_sub (sepImp_mp_swap
        (ptsToU64 (spF + 0x260#64) .full w0 ∗ ptsTo (spF + 0x268#64) .full tail40)
        (SignalProtocolErrorAnyOwn m.Block (spF + 0x260#64) .full))
      (by sep_frame; exact Entails.rfl) ?_
    mdp_forget [(spF + 0x380#64, 8), (spF + 0x38c#64, 1), (spF + 0x390#64, 8),
      (spF + 0x398#64, 8), (spF + 0x3a0#64, 8)]
    mdp_merge_uninit (spF + 0x290#64) [0xf0, 8, 4, 1, 3, 8, 8, 8]
    exact Reaches.mono_pre
      (by dsimp only [B07ErrsVecOwn, spF]; simp only [Bool.false_eq_true, ↓reduceIte]; sep_cancel)
      (b07_join_32a0 m a sdeps hplR hno_ven hmdp hm hvt hdrop_ss hdrop_spe
        (hasErr := false) (pa := pa2) (sa := sa2) (r32 := r32a0_dup) (sdErr := sdErr)
        (Frame := Frame) (Out := Out) ha hid80 hsp0 hf_le (by clear * - hrem; omega) hrn
        hch_peers hv_peers hpeer hch_sess hser_bnd hser_ok (by clear * - hpa2; omega)
        (by clear * - hsa2; omega) rfl rfl (by dsimp only [r32a0_dup, resultOkNeg2Word]; decide)
        rfl rfl rfl rfl (simdV10To15Eq_upd hsimd) fun paFin saFin hpaF hsaF =>
          hout paFin saFin (by clear * - hpaF; omega) (by clear * - hsaF; omega))
  · -- Case B: `w0 ≠ DuplicatedMessage` -> `try_decrypt_from_record`, `grow_one_spe`, `"decryption failed"` -> `0x32a0`
    let bs48_0 : List (BitVec 8) := leBytes64 w0 ++ tail40
    have hbs48_0 : bs48_0.length = 48 := by simp [bs48_0, htl40]
    have h260_sp : (ptsToU64 (spF + 0x260#64) .full w0 ∗ ptsTo (spF + 0x268#64) .full tail40) =
        (ptsToU128 (spF + 0x260#64) .full (word128OfBytesLE bs48_0 0) ∗
          ptsToU128 (spF + 0x270#64) .full (word128OfBytesLE (bs48_0.drop 16) 0) ∗
          ptsToU128 (spF + 0x280#64) .full (word128OfBytesLE (bs48_0.drop 32) 0)) := by
      dsimp only [ptsToU64, bs48_0]
      have ha := (ptsTo_append (addr := spF + 0x260#64) (dq := .full) (bs1 := leBytes64 w0)
        (bs2 := tail40) (by simp [htl40])).symm
      rw [show (leBytes64 w0).length = 8 by simp] at ha; simp only [BitVec.add_assoc, BitVec.reduceAdd] at ha
      rw [ha]; simpa only [bs48_0, BitVec.add_assoc, BitVec.reduceAdd] using split_ptsTo_48_q3 (spF + 0x260#64) hbs48_0
    sep_rw [Entails.of_eq h260_sp]
    mdp_split_uninit (spF + 0x3c0#64) [0x550, 32, 16, 0x130]
    sym_steps 11
    have htdr_st : (432 : Nat) ≤ rem := by clear * - hrem; omega
    sym_call (liftSubAtomOk bug07MdpAtom.id b07Win2b10Atom 0x2b10 (b07_try_dec_rec_ok htry_rec hlog))
    have hcsTdr := ‹CalleeSavedPreserved _ _›
    sym_steps 5
    have h3a8_al : (spF + 0x3a8#64).toNat % 8 = 0 := by clear * - hspF_al hsp_lt; bv_omega
    have h3a8_16 : (spF + 0x3a8#64).toNat + 16 ≤ 2 ^ 64 := by clear * - hsp_lt; bv_omega
    have hgr_st : synOpkProtocolOps.callStack ≤ rem := by clear * - hrem; omega
    have hgr_p : synOpkProtocolOps.callPhys ≤ pa2 := by clear * - hpa2; omega
    have hgr_s : synOpkProtocolOps.callSlots ≤ sa2 := by clear * - hsa2; omega
    sym_call (liftSubSymOk bug07MdpAtom.id b07Win2b10Atom 0x2b10
      (pext.grow_one_spe_ok (spF + 0x3a8#64) 8#64 0 [] pa2 sa2 (by decide)))
    have hcsGr := ‹CalleeSavedPreserved _ _›
    sym_open_inv as ⟨errCap, errBuf, pa3, sa3, h0lt, hc63, h48_63, hbufNe, hbufAl, hbufBnd, hpa3, hsa3⟩
    have herr_48 : errBuf.toNat + 48 ≤ 2 ^ 64 := by clear * - h0lt hbufBnd; omega
    simp only [AtomSep.ptsTo_nil, emp_sepConj, Nat.sub_zero]
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl]
    have hrepack260 :
        (ptsToU128 (spF + 0x260#64) .full (word128OfBytesLE bs48_0 0) ∗
          ptsToU128 (spF + 0x270#64) .full (word128OfBytesLE (bs48_0.drop 16) 0) ∗
          ptsToU128 (spF + 0x280#64) .full (word128OfBytesLE (bs48_0.drop 32) 0) ∗
          ((ptsToU64 (spF + 0x260#64) .full w0 ∗ ptsTo (spF + 0x268#64) .full tail40) -∗
            SignalProtocolErrorAnyOwn m.Block (spF + 0x260#64) .full)) ⊢
        SignalProtocolErrorAnyOwn m.Block (spF + 0x260#64) .full := by
      rw [← sepConj_assoc, ← sepConj_assoc, sepConj_assoc (ptsToU128 _ _ _), h260_sp.symm]
      exact sepImp_mp_swap _ _
    refine reaches_apply_sub hrepack260
      (by dsimp only [ptsToU128]; simp only [sepConj_assoc]; sep_frame; exact Entails.rfl) ?_
    sep_rw [relocAt_of_relocHead (relocHead_speAny m.Block) (by decide) (spF + 0x260#64) errBuf herr_48]
    sym_open_inv as ⟨bs48, hbs48⟩
    have h260_u128 : ptsTo (spF + 0x260#64) .full bs48 =
        (ptsToU128 (spF + 0x260#64) .full (word128OfBytesLE bs48 0) ∗
          ptsToU128 (spF + 0x270#64) .full (word128OfBytesLE (bs48.drop 16) 0) ∗
          ptsToU128 (spF + 0x280#64) .full (word128OfBytesLE (bs48.drop 32) 0)) := by
      simpa only [BitVec.add_assoc, BitVec.reduceAdd] using split_ptsTo_48_q3 (spF + 0x260#64) hbs48
    have hbuf_sp : ptsToUninit errBuf (48 * errCap) =
        (ptsToUninit errBuf 32 ∗ ptsToUninit (errBuf + 32#64) 16 ∗ ptsToUninit (errBuf + 48#64) (48 * errCap - 48)) := by
      conv_lhs => rw [show 48 * errCap = 32 + (16 + (48 * errCap - 48)) by omega]
      rw [ptsToUninit_add (m := 32) (n := 16 + (48 * errCap - 48)) (by omega),
          ptsToUninit_add (addr := errBuf + 32#64) (m := 16) (n := 48 * errCap - 48) (by omega)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [h260_u128, hbuf_sp]
    sym_steps 9
    rw [show (0#64 : BitVec 64) * BitVec.zeroExtend 64 (BitVec.truncate 32 48#64) = 0#64 by decide, BitVec.add_zero]
    sym_steps 8; sym_bind_regs r2c5c
    have hsimd2c5c : SimdV10To15Eq rb0 r2c5c := mdp_simd_after_call (mdp_simd_after_call hsimd hcsTdr) hcsGr
    mdp_exit_to bug07MdpAtom.id ctx 0x2c5c#64
    rw [← ptsToU128_pair_eq errBuf]
    have herr_spe :
        (ptsTo errBuf .full (leBytes128 (word128OfBytesLE bs48 0)) ∗
          ptsTo (errBuf + 16#64) .full (leBytes128 (word128OfBytesLE (bs48.drop 16) 0)) ∗
          ptsTo (errBuf + 32#64) .full (leBytes128 (word128OfBytesLE (bs48.drop 32) 0)) ∗
          (ptsTo errBuf .full bs48 -∗ SignalProtocolErrorAnyOwn m.Block errBuf .full)) ⊢
        SignalProtocolErrorAnyOwn m.Block errBuf .full := by
      have hp := (split_ptsTo_48_q3 errBuf hbs48).symm; dsimp only [ptsToU128] at hp
      rw [← sepConj_assoc, ← sepConj_assoc, sepConj_assoc (ptsTo errBuf _ _), hp]; exact sepImp_mp_swap _ _
    refine reaches_apply_sub herr_spe
      (by dsimp only [ptsToU128]; simp only [sepConj_assoc]; sep_frame; exact Entails.rfl) ?_
    have herrs_own :
        (ptsToU64 (spF + 0x3a8#64) .full (BitVec.ofNat 64 errCap) ∗
          ptsToU64 (spF + 0x3b0#64) .full errBuf ∗ ptsToU64 (spF + 0x3b8#64) .full 1#64 ∗
          SignalProtocolErrorAnyOwn m.Block errBuf .full ∗
          ptsToUninit (errBuf + 48#64) (48 * errCap - 48) ∗ m.Block errBuf (48 * errCap)) ⊢
        B07ErrsVecOwn m.Block spF true := by
      dsimp only [B07ErrsVecOwn]
      refine Entails.trans ?_ (sepExists_intro _ errCap); refine Entails.trans ?_ (sepExists_intro _ errBuf)
      rw [pure_eq_emp ⟨by omega, hc63, h48_63, hbufNe, hbufAl, hbufBnd⟩, emp_sepConj]
      dsimp only [ptsToU64]; sep_perm
    refine reaches_apply_sub herrs_own
      (by dsimp only [ptsToU64]; simp only [sepConj_assoc]; sep_frame; exact Entails.rfl) ?_
    mdp_forget [(spF + 0x260#64, 16), (spF + 0x270#64, 16), (spF + 0x280#64, 16),
      (spF + 0x910#64, 32), (spF + 0x930#64, 16)]
    mdp_split_uninit (spF + 0x270#64) [8, 8]
    mdp_split_uninit (spF + 0x280#64) [1, 15]
    mdp_merge_uninit (spF + 0x3c0#64) [0x550, 32, 16, 0x130]
    refine mdp_with_rodata bug07MdpAtom.id b07Win2c5cAtom 0x2c5c bug07Lanon20Atom (by decide) hlanon20
      (by sep_frame; exact Entails.rfl) ?_
    refine mdp_with_rodata bug07MdpAtom.id b07Win2c5cAtom 0x2c5c bug07Cst16Off40Atom (by decide) hcst40
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_with_sub bug07MdpAtom b07Win2c5cAtom 0x2c5c 0 hmdp hno_ven b07Win2c5cAtom_ok rfl
      (by sep_frame; exact Entails.rfl) fun hsub2c5c hven2c5c => ?_
    have _ := hsub2c5c; have _ := hven2c5c b07Win2c5cAtom.id 0x0; have _ := hven2c5c b07Win2c5cAtom.id 0xc
    sym_call (liftSubSymOk bug07MdpAtom.id b07Win2c5cAtom 0x2c5c
      (rust_no_alloc_shim_in_runtime_ctx hplR sdeps.runtimeCtx))
    have hcs_sn := ‹CalleeSavedPreserved _ _›
    sym_steps 2
    have h17_1 : 1 ≤ (BitVec.zeroExtend 64 (BitVec.truncate 32 17#64)).toNat := by decide
    have h17_max : (BitVec.zeroExtend 64 (BitVec.truncate 32 17#64)).toNat ≤ MAX_MALLOC_REQ := by decide
    have h17_al1 : (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 16 := by decide
    have h17_al2 : (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤
        (BitVec.zeroExtend 64 (BitVec.truncate 32 17#64)).toNat := by decide
    have hcp : synOpkProtocolOps.callPhys = 5500000 := rfl
    have hcs_o : synOpkProtocolOps.callSlots = 896 := rfl
    have h17_p : mallocPhysCost (BitVec.zeroExtend 64 (BitVec.truncate 32 17#64)).toNat ≤ pa3 := by
      change mallocPhysCost 17 ≤ pa3; clear * - hpa2 hpa3 hcp; omega
    have h17_s : mallocSlotsCost (BitVec.zeroExtend 64 (BitVec.truncate 32 17#64)).toNat ≤ sa3 := by
      change mallocSlotsCost 17 ≤ sa3; clear * - hsa2 hsa3 hcs_o; omega
    sym_call (liftSubSymOk bug07MdpAtom.id b07Win2c5cAtom 0x2c5c
      (rust_alloc_in_runtime_ctx m pa3 sa3 hplR sdeps.runtimeCtx hm))
    have hcs_a17 := ‹CalleeSavedPreserved _ _›
    sym_bind_regs rA17; let strPtr := rA17.x0
    rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 17#64)).toNat = 17 by decide]
    refine reaches_strip_alloc_pure (o := strPtr) (n := 17)
      (by sep_frame; exact Entails.rfl) fun hstr_ne _ hstr_bnd => ?_
    sym_branch hcbz_str
    · exact False.elim (hstr_ne (by simpa using hcbz_str))
    mdp_split_uninit strPtr [16, 1]
    sym_steps; sym_bind_regs r32a0_inv
    have hsimd32_inv : SimdV10To15Eq rb0 r32a0_inv :=
      mdp_simd_after_call (mdp_simd_after_call hsimd2c5c hcs_sn) hcs_a17
    mdp_exit_to bug07MdpAtom.id ctx 0x32a0#64
    refine reaches_mat_uninit (spF + 0x281#64) 15 (by sep_frame; exact Entails.rfl) fun tail15 ht15 => ?_
    obtain ⟨_, htake16_len, htake16_eq⟩ := b07_lanon20_bytes_take16
    obtain ⟨_, hcst40_eq⟩ := b07_cst16_off40_bytes_eq
    rw [htake16_eq, hcst40_eq]
    refine reaches_apply_sub
      (b07_pack_invalid_msg_spe m.Block (spF + 0x260#64) strPtr
        (bug07Lanon20Atom.bytes.take 16) tail15 (by clear * - hsp_lt; bv_omega)
        hstr_ne hstr_bnd htake16_len ht15)
      (by dsimp only [ptsToU64, ptsToU8]
          simp only [BitVec.add_assoc, BitVec.reduceAdd,
            show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 3#64)) = 3#8 from rfl,
            show BitVec.zeroExtend 64 (BitVec.truncate 32 17#64) = 17#64 from rfl,
            show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 100#64)) = 0x64#8 from rfl]
          sep_frame; exact Entails.rfl) ?_
    mdp_forget [(spF + 0x380#64, 8), (spF + 0x38c#64, 1), (spF + 0x390#64, 8),
      (spF + 0x398#64, 8), (spF + 0x3a0#64, 8)]
    mdp_merge_uninit (spF + 0x290#64) [0xf0, 8, 4, 1, 3, 8, 8, 8]
    exact Reaches.mono_pre (by sep_cancel)
      (b07_join_32a0 m a sdeps hplR hno_ven hmdp hm hvt hdrop_ss hdrop_spe
        (hasErr := true) (pa := pa3 - mallocPhysCost 17) (sa := sa3 - mallocSlotsCost 17)
        (r32 := r32a0_inv) (sdErr := sdErr) (Frame := Frame) (Out := Out)
        ha hid80 hsp0 hf_le (by clear * - hrem; omega) hrn hch_peers hv_peers hpeer hch_sess
        hser_bnd hser_ok (by clear * - hpa2 hpa3 hcp; omega) (by clear * - hsa2 hsa3 hcs_o; omega) rfl rfl
        (by dsimp only [r32a0_inv, resultOkNeg2Word]; decide) rfl rfl rfl rfl hsimd32_inv
        fun paFin saFin hpaF hsaF => hout paFin saFin (by clear * - hpa3 hpaF hcp; omega)
          (by clear * - hsa3 hsaF hcs_o; omega))

/-! ## 5. Full Mutated Closure & Outer `decrypt_prekey` Contracts for `Synthetic/Bug07` -/

/-- Full closure contract (`bug07MdpAtom`) on `bug07DecPrekeyDom` / `bug07DecPrekeyEval`. -/
theorem bug07_mdp_closure_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) {abortPre : SepProp}
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hmc_sym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hmc_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hmdp : ctx ⊢ CodeAtomLoaded bug07MdpAtom pl)
    (hdppi : ctx ⊢ CodeAtomLoaded bug07DropPpiAtom pl)
    (htry_rec : ctx ⊢ CodeAtomLoaded bug07TryDecRecAtom pl)
    (hdrop_spe_code : ctx ⊢ CodeAtomLoaded bug07DropSpeAtom pl)
    (hdrop_spe_jt : ctx ⊢ RODataAtomLoaded bug07DropSpeJtAtom pl)
    (hlanon20 : ctx ⊢ RODataAtomLoaded bug07Lanon20Atom pl)
    (hcst40 : ctx ⊢ RODataAtomLoaded bug07Cst16Off40Atom pl)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hm : ctx ⊢ m.Ctx)
    (pext : CliExtProtocol onExit pl ctx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps abortPre)
    (sdeps : CliExtStoresSpqr onExit pl ctx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps cliStoresSpqrOps abortPre)
    (hpool : SynOpkPool onExit pl ctx m bug07ChainCloneId)
    (htry_dec : ∀ sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
      sd sm smAddrs msgType sessType sN sD rN rD tape pa sa,
      AbiCallOk onExit (pl.atomAddr bug07TryDecryptId) ctx
        (tryDecryptWithStateSpec m realCrypto.F realPqxdhPrims.K synOpkProtocolOps abortPre
          sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
          sd sm smAddrs msgType sessType sN sD rN rD tape pa sa))
    (hdrop_ss : ∀ ptr sd pa sa,
      AbiCallOk onExit (pl.atomAddr bug07DropSsId) ctx
        (dropGlueSessionStructureSpec m.Heap m.Block ptr sd pa sa m.freeStackNeed))
    (pollSretPtr futPtr cxPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr csprngPtr
      wakerVt nextPtr : BitVec 64)
    (dqCt dqR dqL dqSpk dqFs dqTape : Dfrac)
    (entries : FsPath → Option FsEntry) (pm : PreKeySignalMessage)
    (innerAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr bug07MdpAtom.id) ctx
      (mdpClosureSpecFor m synOpkProtocolOps cliStoresSpqrOps bug07Hops abortPre
        pollSretPtr futPtr cxPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr
        csprngPtr wakerVt nextPtr dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs
        rName rDev lName lDev chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape
        physAvail slotsAvail) := by
  have hdrop_spe : ∀ ptr pa sa,
      AbiCallOk onExit (pl.atomAddr bug07DropSpeId) ctx
        (dropGlueSpeAnySpec m.Heap m.Block ptr pa sa m.freeStackNeed) := fun ptr pa sa =>
    mdp_drop_spe_any_ok m bug07DropSpeAtom bug07DropSpeJtAtom bug07DropSpeRemap
      (by decide) rfl (by decide) bug07DropSpeAtom_twin_ok bug07DropSpeJtAtom_twin_ok
      ptr pa sa hplR hno_ven sdeps.runtimeCtx hm hdrop_spe_code hdrop_spe_jt
  rcases hpool with ⟨PoolHeap, hpool⟩
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [mdpClosureSpecFor, bug07Hops, BugInjection.Proofs.Computational.SynOpk.Ops.mkSynOpkHops]
  refine reaches_pure_4th fun ⟨hrx0, hrx1, hrx2, hs1, hs2, hs3, hf1, hf2, hf3, hcx1, hcx2, hcx3,
    hct1, hct2, hct3, hrm1, hrm2, hlc1, hlc2, hse1, hse2, hid1, hid2, hid80, hop1, hop2,
    hsp1, hsp2, hkp1, hkp2, _, hcs1, hinner_addrs, _, hdom, hphys_av, hslots_av⟩ => ?_
  rcases hdom with ⟨hrn, _, _, _, _, _, _, _, _, _, hct_le, hv_sess, hv_peers,
    hch_peers, hch_sess, ⟨bs0, hget0, _, hdeser0⟩,
    ⟨sd, serBs, hload, hpeer, hprom_b, hprom_m, hrem_ik, hver_eq, hready, hshape,
      htry_err, hser_bnd, hser_ok⟩⟩
  have hdeser_b : ∀ bs,
      LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.dirGetOpt entries sessionsDirBytes chSess
        (addressTextBytes rName rDev) = some bs → bs ≠ [] → cliStoresSpqrOps.sessDeserBounded bs :=
    fun bs hget _ => by rw [hget0] at hget; cases hget; exact hdeser0
  have heval_ok : bug07DecPrekeyEval entries pm rName rDev lName lDev
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape =
      .ok ([], chIdOwn, dirUpsert chIdPeers rName pm.identityKey.publicKey.serialize,
        chKpkOt, chKpkLr, chOpk, dirUpsert chSess (addressTextBytes rName rDev) serBs) := by
    unfold bug07DecPrekeyEval; rw [hload]; dsimp only; rw [hser_ok]
  rw [heval_ok]
  simp only [LibsignalBinary.Proofs.Cli.HrmSpecs.HrmEval.isPanic, Bool.false_eq_true, ↓reduceIte, MdpEnvOwn]
  let a : MdpArgs :=
    { pollSretPtr, futPtr, cxPtr, ctPtr, remoteAddrPtr := remotePtr, localAddrPtr := localPtr,
      sessionStorePtr := sessPtr, identityStorePtr := idPtr, preKeyStorePtr := opkPtr,
      signedPreKeyStorePtr := spkPtr, kyberPreKeyStorePtr := kpkPtr, csprngPtr, wakerVt }
  have ha : MdpArgsValid a :=
    ⟨hs1, hs2, hs3, hf1, hf2, hf3, hcx1, hcx2, hcx3, hct1, hct2, hct3, hrm1, hrm2, hlc1, hlc2,
     hse1, hse2, hid1, hid2, hop1, hop2, hsp1, hsp2, hkp1, hkp2, hcs1⟩
  apply Reaches.assert_pure
    (φ := messageDecryptPrekeyClosureStack m synOpkProtocolOps cliStoresSpqrOps ≤ rb0.sp.toNat)
    (by dsimp only [StackBelow]; sep_frame)
  intro hsp_ge
  let stTot := messageDecryptPrekeyClosureStack m synOpkProtocolOps cliStoresSpqrOps
  have hst_ge : 3264 + (432 + tryDecryptStackNeed m synOpkProtocolOps +
      synOpkProtocolOps.callStack + cliStoresSpqrOps.pollStack +
      m.mallocStackNeed + m.freeStackNeed) ≤ stTot := by
    dsimp only [stTot, messageDecryptPrekeyClosureStack]; clear * -; omega
  have hst_eq : stTot - 3264 + 3264 = stTot := by clear * - hst_ge; omega
  have ⟨hphys_all, hslots_all⟩ := mdp_promoted_budgets hct_le hready.2.2.1 hready.2.2.2.1
  have hv1p : vecU8ClonePhysCost sd.localIdentityPublic ≤ amortizedSessionClonePhysCost sd := by
    unfold amortizedSessionClonePhysCost; omega
  have hv1s : vecU8CloneSlotsCost sd.localIdentityPublic ≤ amortizedSessionCloneSlotsCost sd := by
    unfold amortizedSessionCloneSlotsCost; omega
  let cP1a := mallocPhysCost 24 + cliStoresSpqrOps.sessPollPhys + mallocPhysCost 32 + cliStoresSpqrOps.pollPhys
  let cP1b := mallocPhysCost 33 + synOpkProtocolOps.callPhys + SMALL_POOL_ENTRY_PHYS +
    vecU8ClonePhysCost sd.localIdentityPublic
  let cP2 := amortizedSessionClonePhysCost sd - vecU8ClonePhysCost sd.localIdentityPublic +
    tryDecryptPhysCost synOpkProtocolOps pm.message.ciphertext.length
  let cP3 := synOpkProtocolOps.callPhys + mallocPhysCost 17 + mallocPhysCost 32 +
    cliStoresSpqrOps.pollPhys + mallocPhysCost 32 + cliStoresSpqrOps.sessPollPhys
  let cS1a := mallocSlotsCost 24 + cliStoresSpqrOps.sessPollSlots + mallocSlotsCost 32 + cliStoresSpqrOps.pollSlots
  let cS1b := mallocSlotsCost 33 + synOpkProtocolOps.callSlots + SMALL_POOL_ENTRY_SLOTS +
    vecU8CloneSlotsCost sd.localIdentityPublic
  let cS2 := amortizedSessionCloneSlotsCost sd - vecU8CloneSlotsCost sd.localIdentityPublic +
    tryDecryptSlotsCost synOpkProtocolOps pm.message.ciphertext.length
  let cS3 := synOpkProtocolOps.callSlots + mallocSlotsCost 17 + mallocSlotsCost 32 +
    cliStoresSpqrOps.pollSlots + mallocSlotsCost 32 + cliStoresSpqrOps.sessPollSlots
  have hPtot : cP1a + (cP1b + (cP2 + cP3)) ≤ handshakeDecPrekeyPhys synOpkProtocolOps cliStoresSpqrOps pm.serialized.length := by
    dsimp only [cP1a, cP1b, cP2, cP3]; clear * - hphys_all hv1p; omega
  have hStot : cS1a + (cS1b + (cS2 + cS3)) ≤ handshakeDecPrekeySlots synOpkProtocolOps cliStoresSpqrOps pm.serialized.length := by
    dsimp only [cS1a, cS1b, cS2, cS3]; clear * - hslots_all hv1s; omega
  have hPav : cP1a + (cP1b + (cP2 + cP3)) ≤ physAvail := Nat.le_trans hPtot hphys_av
  have hSav : cS1a + (cS1b + (cS2 + cS3)) ≤ slotsAvail := Nat.le_trans hStot hslots_av
  refine Reaches.mono_pre (by dsimp only [a]; sep_frame; exact Entails.rfl)
    (b07_stage1a_load_trust_ok m a abortPre (rem := stTot) (pa := physAvail) (sa := slotsAvail)
      (dqCt := dqCt) (dqR := dqR) (dqFs := dqFs) (entries := entries) (pm := pm)
      (innerAddrs := innerAddrs) (rName := rName) (rDev := rDev)
      (chIdPeers := chIdPeers) (chSess := chSess) (sd := sd)
      hplR hno_ven hmc_sym hmc_code hmdp hvt hm sdeps ha hid80 hsp0
      (by clear * - hsp_ge hst_ge; omega) (by clear * - hst_ge; omega)
      hrx0 hrx1 hrx2 hrn hv_sess hv_peers hdeser_b hload hpeer
      (mdp_nat_le_of_add hPav) (mdp_nat_le_of_add hSav)
      fun r0600 pa1 sa1 wD0 hsp1 hx9_1 hx19_1 hx23_1 hx27_1 hx28_1 hsimd1 hpa1 hsa1 => ?_)
  have hP1 := mdp_nat_sub_step hPav hpa1
  have hS1 := mdp_nat_sub_step hSav hsa1
  refine Reaches.mono_pre (by dsimp only [a]; sep_frame; exact Entails.rfl)
    (b07_stage1b_promote_and_init_ok m a PoolHeap abortPre (rb0 := rb0) (r0600 := r0600)
      (rem := stTot - 3264) (pa1 := pa1) (sa1 := sa1) (wD0 := wD0) (dqCt := dqCt) (pm := pm)
      (innerAddrs := innerAddrs) (sd := sd) hplR hno_ven hmc_sym hmc_code hmdp hdppi hm
      sdeps.runtimeCtx pext hpool ha hsp0 (by clear * - hsp_ge hst_ge; omega)
      (by clear * - hst_ge; omega) hprom_b hprom_m hrem_ik hshape hready.1
      (mdp_nat_le_of_add hP1) (mdp_nat_le_of_add hS1) hsp1 hx9_1 hx19_1 hx23_1 hx27_1 hx28_1 hsimd1
      fun r1660 o1 paP1 saP1 hsp2 hx19_2 hx26_2 hsimd2 hpaP1 hsaP1 => ?_)
  have hP2 := mdp_nat_sub_step hP1 hpaP1
  have hS2 := mdp_nat_sub_step hS1 hsaP1
  refine Reaches.mono_pre (by dsimp only [a]; sep_frame; exact Entails.rfl)
    (b07_stage2_clone_and_try_ok m a PoolHeap (rb0 := rb0) (r1660 := r1660) (rem := stTot - 3264)
      (paP1 := paP1) (saP1 := saP1) (o1 := o1) (nextPtr := nextPtr) (dqCt := dqCt) (dqR := dqR)
      (dqL := dqL) (dqTape := dqTape) (pm := pm) (innerAddrs := innerAddrs) (rName := rName)
      (lName := lName) (rDev := rDev) (lDev := lDev) (tape := tape) (sd := sd)
      hplR hno_ven hmc_sym hmc_code hmdp sdeps.runtimeCtx hpool htry_dec ha hsp0
      (by clear * - hsp_ge hst_ge; omega) (by clear * - hst_ge; omega) hshape hready.1 hver_eq
      hinner_addrs hready.2.2.2.2.1 htry_err (mdp_nat_le_of_add hP2) (mdp_nat_le_of_add hS2)
      hsp2 hx19_2 hx26_2 hsimd2
      fun r2b10 sdErr w0 tail40 pa2 sa2 np' tp' hsp3 hx8_3 hx19_3 hx25_3 hx27_3 hx28_3 hsimd3 _ htl40 hpa2 hsa2 => ?_)
  have hP3 := mdp_nat_sub_step hP2 (by clear * - hpa2; dsimp only [cP2]; omega : paP1 - cP2 ≤ pa2)
  have hS3 := mdp_nat_sub_step hS2 (by clear * - hsa2; dsimp only [cS2]; omega : saP1 - cS2 ≤ sa2)
  refine Reaches.mono_post
    (fun pc' => sepConj_mono_right _ (sepExists_mono fun rb' =>
      sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_left _ (Entails.of_eq (congrArg (StackBelow rb0.sp) hst_eq))))))
    (Reaches.mono_pre (by dsimp only [a]; sep_frame; exact Entails.rfl)
      (b07_stage3_err_and_store_ok m a pext sdeps hplR hno_ven hmdp hm hvt hlog htry_rec
        hlanon20 hcst40 hdrop_ss hdrop_spe (rb0 := rb0) (r2b10 := r2b10) (rem := stTot - 3264)
        (pa2 := pa2) (sa2 := sa2) (w0 := w0) (tail40 := tail40) (dqCt := dqCt) (dqR := dqR)
        (dqFs := dqFs) (entries := entries) (pm := pm) (innerAddrs := innerAddrs) (rName := rName)
        (rDev := rDev) (chIdPeers := chIdPeers) (chSess := chSess) (sd := sd) (sdErr := sdErr)
        (serBs := serBs) ha hid80 hsp0 (by clear * - hsp_ge hst_ge; omega)
        (by clear * - hst_ge; omega) hrn hch_peers hv_peers hpeer hch_sess hser_bnd hser_ok
        hP3 hS3 hsp3 hx8_3 hx19_3 hx25_3 hx27_3 hx28_3 hsimd3 htl40 fun paFin saFin hpaFin hsaFin => ?_))
  have hpaF : physAvail - handshakeDecPrekeyPhys synOpkProtocolOps cliStoresSpqrOps pm.serialized.length ≤ paFin := by
    have h1 := mdp_nat_sub_trans hpa1 (mdp_nat_sub_trans hpaP1
      (mdp_nat_sub_trans (by clear * - hpa2; dsimp only [cP2]; omega : paP1 - cP2 ≤ pa2) hpaFin))
    clear * - h1 hPtot; omega
  have hsaF : slotsAvail - handshakeDecPrekeySlots synOpkProtocolOps cliStoresSpqrOps pm.serialized.length ≤ saFin := by
    have h1 := mdp_nat_sub_trans hsa1 (mdp_nat_sub_trans hsaP1
      (mdp_nat_sub_trans (by clear * - hsa2; dsimp only [cS2]; omega : saP1 - cS2 ≤ sa2) hsaFin))
    clear * - h1 hStot; omega
  exact Entails.trans (by dsimp only [a]; sep_frame; exact Entails.rfl)
    (mdp_pack_closure_ready_post m a hpaF hsaF)

/-- Outer `libsignal_cli_handshake::decrypt_prekey` contract (`bug07OuterAtom`) for `Synthetic/Bug07`,
matching `handshakeDecryptPrekeySpec m bug07Hops ...` with zero `CliHrmLoadedCtx` / `CliHrmPlacement`
dependency. -/
theorem bug07_decrypt_prekey_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (abortPre : SepProp)
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hdec_sym : pl.symAddr handshakeDecryptPrekeySym = pl.atomAddr bug07OuterAtom.id)
    (hmc_sym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hmc_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (houter : ctx ⊢ CodeAtomLoaded bug07OuterAtom pl)
    (hmdp : ctx ⊢ CodeAtomLoaded bug07MdpAtom pl)
    (hdppi : ctx ⊢ CodeAtomLoaded bug07DropPpiAtom pl)
    (htry_rec : ctx ⊢ CodeAtomLoaded bug07TryDecRecAtom pl)
    (hdrop_spe_code : ctx ⊢ CodeAtomLoaded bug07DropSpeAtom pl)
    (hdrop_spe_jt : ctx ⊢ RODataAtomLoaded bug07DropSpeJtAtom pl)
    (hlanon20 : ctx ⊢ RODataAtomLoaded bug07Lanon20Atom pl)
    (hcst40 : ctx ⊢ RODataAtomLoaded bug07Cst16Off40Atom pl)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hm : ctx ⊢ m.Ctx)
    (pext : CliExtProtocol onExit pl ctx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps abortPre)
    (sdeps : CliExtStoresSpqr onExit pl ctx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps cliStoresSpqrOps abortPre)
    (hpool : SynOpkPool onExit pl ctx m bug07ChainCloneId)
    (htry_dec : ∀ sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
      sd sm smAddrs msgType sessType sN sD rN rD tape pa sa,
      AbiCallOk onExit (pl.atomAddr bug07TryDecryptId) ctx
        (tryDecryptWithStateSpec m realCrypto.F realPqxdhPrims.K synOpkProtocolOps abortPre
          sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
          sd sm smAddrs msgType sessType sN sD rN rD tape pa sa))
    (hdrop_ss : ∀ ptr sd pa sa,
      AbiCallOk onExit (pl.atomAddr bug07DropSsId) ctx
        (dropGlueSessionStructureSpec m.Heap m.Block ptr sd pa sa m.freeStackNeed))
    (hstack : handshakeDecPrekeyStack m synOpkProtocolOps cliStoresSpqrOps ≤ bug07Hops.hrmStack)
    (sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr : BitVec 64)
    (dqCt dqR dqL dqSpk dqFs dqTape dqSp : Dfrac)
    (entries : FsPath → Option FsEntry) (pm : PreKeySignalMessage)
    (innerAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr handshakeDecryptPrekeySym) ctx
      (handshakeDecryptPrekeySpec m bug07Hops abortPre
        sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr
        dqCt dqR dqL dqSpk dqFs dqTape dqSp entries pm innerAddrs rName rDev lName lDev
        chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail) :=
  mdp_outer_564_of_closure_ok m bug07Hops abortPre bug07OuterAtom bug07MdpAtom bug07WakerVtId
    cleanHsWakerVtId bug07OuterRemap bug07OuterAtom_twin_ok (by decide) (by decide) (by decide)
    hdec_sym houter hno_ven rfl sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr
    nextPtr dqCt dqR dqL dqSpk dqFs dqTape dqSp entries pm innerAddrs rName rDev lName lDev
    chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail
    (by dsimp only [bug07Hops, BugInjection.Proofs.Computational.SynOpk.Ops.mkSynOpkHops,
          LibsignalBinary.Proofs.Cli.MainBridge8.defaultHrmModelOps,
          LibsignalBinary.Proofs.Cli.MainBridge8.concreteHrmModelOps]
        exact Nat.le_max_left _ _)
    (by dsimp only [bug07Hops, BugInjection.Proofs.Computational.SynOpk.Ops.mkSynOpkHops,
          LibsignalBinary.Proofs.Cli.MainBridge8.defaultHrmModelOps,
          LibsignalBinary.Proofs.Cli.MainBridge8.concreteHrmModelOps]
        exact Nat.le_max_left _ _)
    hstack fun pollSretPtr futPtr cxPtr csprngPtr =>
      bug07_mdp_closure_ok m hplR hno_ven hmc_sym hmc_code hmdp hdppi htry_rec
        hdrop_spe_code hdrop_spe_jt hlanon20 hcst40 hvt hlog hm pext sdeps hpool htry_dec hdrop_ss
        pollSretPtr futPtr cxPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr
        csprngPtr (pl.atomAddr bug07WakerVtId) nextPtr dqCt dqR dqL dqSpk dqFs dqTape entries pm
        innerAddrs rName rDev lName lDev chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess
        tape physAvail slotsAvail

end BugInjection.Proofs.Computational.SynOpk.Bug07DecryptPrekey
