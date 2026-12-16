/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Computational.SynOpk.PromotedMdpKit -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.SynOpk.Bug06Witness
public import BugInjection.Proofs.Computational.SynOpk.Bug06Atoms
import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Defs
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol2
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
import LibsignalBinary.Proofs.Cli.HandshakeBase
import LibsignalBinary.Proofs.Cli.HandshakeClone0
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3b1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyOuter

/-!
# Mutated `decrypt_prekey` Contract for `Synthetic/Bug06` (`SynOpk.Bug06DecryptPrekey`)

Verifies `Synthetic/Bug06`'s mutated `message_decrypt_prekey::{closure#0}` (`bug06MdpAtom`) and
outer `libsignal_cli_handshake::decrypt_prekey` (`bug06OuterAtom`) on the promoted-session
trust-skipping domain `bug06DecPrekeyDom` (`bug06Hops`), with zero dependence on monolithic
`CliHrmLoadedCtx` or `CliHrmPlacement`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace BugInjection.Proofs.Computational.SynOpk.Bug06DecryptPrekey

open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved AbiCallOk
  CodeAtomLoaded StackBelow Reaches emp regsOwn
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit fdCredit fsEntries
  emp_sepConj sepConj_emp sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepConj_elim_left sepConj_elim_right pure_sepConj_intro_left sepExists_mono ptsTo_append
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
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  resultOkNeg2Word RustVecU8Own RustVecU8SliceOwn RustVecVecU8Own
  ProtoChainData ProtoChainOwn ProtoChainSliceOwn VecProtoChainOwn
  OptProtoChainOwn ProtoPendingPreKeyData OptPendingPreKeyOwn ProtoPendingKyberData
  OptPendingKyberOwn ProtoSessionData SessionStructureOwn OptSessionStructureOwn
  SessionRecordRawOwn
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
  addressTextBytes CliAddressOwn PreKeySignalMessageOwn
  PollReadyUnitResultOwn PollReadyVecResultOwn DirOwn CliHwStorageInv
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (BoxSliceRegsOwn PromoteMatchingResultOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (
  publicKeySerializeSpec_frameX16 publicKeySerializeSpec_frameX30
  cliAddressOwn_to_protocolAddressOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol2 (
  setSessionStateRawSpec_frameX16 setSessionStateRawSpec_frameX30
  sessionRecordPromoteMatchingSpec_frameX16 sessionRecordPromoteMatchingSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  sessionStoreVtAtom identityStoreVtAtom
  loadSessionFutVtAtom saveIdentityFutVtAtom storeSessionFutVtAtom
  StoresTraitVtablesLoaded noopRetSpec noopRetSpec_frameX16 noopRetSpec_frameX30
  dirUpsert DirValidRead identitiesDirBytes evalPeerIdentity evalLoadSession
  LoadSessionPollResultOwn PollReadyBoolResultOwn BoxedFuture24AddrOwn BoxedFuture32Ptr3Own
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (
  loadSessionSpec saveIdentitySpec storeSessionSpec boxed24AddrTraitSpec boxed32Ptr3TraitSpec
  loadSessionPollSpec saveIdentityPollSpec storeSessionPollSpec
  boxed24AddrTraitSpec_frameX16 boxed24AddrTraitSpec_frameX30
  boxed32Ptr3TraitSpec_frameX16 boxed32Ptr3TraitSpec_frameX30
  loadSessionPollSpec_frameX16 loadSessionPollSpec_frameX30
  saveIdentityPollSpec_frameX16 saveIdentityPollSpec_frameX30
  storeSessionPollSpec_frameX16 storeSessionPollSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliExtStoresSpqr)
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliProtocolOps cliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (shiftAtomPl)
open LibsignalBinary.Proofs.Cli.RatchetDefs (
  amortizedProtoChainClonePhys amortizedProtoChainCloneSlots
  amortizedSessionClonePhysCost amortizedSessionCloneSlotsCost
  ProtoChainCloneBounded SessionStructureCloneBounded
)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (pure_eq_emp ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_in_rt_ctx reaches_forget_vecHdr24
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (
  relocAt_of_relocHead relocHead_sessionStructure leBytes128_word128_exact reaches_blr_call
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0
  word128OfBytesLE_leBytes128_pair_16 ptsToU128_pair_eq reaches_apply_sub sessionStructure_peek_cap
)
open LibsignalBinary.Proofs.Cli.SmallClonePool1 (SMALL_POOL_ENTRY_PHYS SMALL_POOL_ENTRY_SLOTS)
open LibsignalBinary.Proofs.Cli.SmallClonePool3 (
  amortizedProtoChainCloneSpec_frameX16 amortizedProtoChainCloneSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.HandshakeBase (reaches_pure_4th)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (
  reaches_forget_ptsTo reaches_mat_uninit ofNat64_toNat ofNat64_eq_zero_iff
  ofNat64_add_one_ne_zero reaches_strip_alloc_pure reloc_vecU8 reloc_protoChain
  ClonedVecParts max_malloc_req_lt_pow63 alloc_u8_pure memcpy_u8_pure
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 (
  TryDecryptWithStateBounded tryDecryptWithStateSpec tryDecryptWithStateSpec_frameX16
  tryDecryptWithStateSpec_frameX30 tryDecryptPhysCost tryDecryptSlotsCost tryDecryptStackNeed
  evalTryDecryptWithState
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (
  MdpSavedRegs SimdV10To15Eq simdV10To15Eq_refl simdV10To15Eq_step
  BoxedFutRawOwn boxedFut24Addr_to_raw boxedFut32Ptr3_to_raw
  evalTryDecryptWithState_dev32_eq handshakeDecPrekeyPhys handshakeDecPrekeySlots
  handshakeDecPrekeyStack
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 (
  MdpArgs MdpArgsValid simdV10To15Eq_upd split_tail40_for_exit forget_ptsTo_len
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (
  MdpArgsBlock ptsToU32_regIds_eq Words96At Words104At ptsTo_eq_words104
  readSlice8_leBytes32_pair word32_leBytes32_pair_0 word32_leBytes32_pair_4
  reaches_forget_at unpack_rustVecU8_nonempty repack_vec_nonempty protoChain_peek_cap
  pksm_peek_msgVer ppkIdBytes
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a1 (
  reaches_forget_argsBlock repack_tail36_3558
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3b1 (split_vec24_4_16_4)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1 (
  regs_eq_of_fields readSlice16_leBytes64_pair word64_leBytes64_pair_0 word64_leBytes64_pair_8
  zext128_trunc64 neg1_add1_ne_zero neg2_add2_ne_zero neg3_add3_ne_zero
  reaches_pers_extract reaches_bupd_sub reaches_with_fut_vt sepImp_mp_swap
)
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
  MdpFutDone mdp_vt_load_session mdp_vt_store_session mdp_vt_save_id
  mdp_with_maxLog mdp_free_stack mdp_simd_after_call
  cliAddressOwn_split_ref cliAddressOwn_of_ref publicKey_serialize_len
  split_bs360 word128_quad64_0 repack_pksm_own repack_pksm_addrs
  join_bool_tail40 tail40_words reloc_sc_split_104 mul24_shift_eq restore_ss_cap_wand
  mdp_args70_pairs mdp_ret_finish_ok mdp_outer_564_of_closure_ok
  mdp_nat_le_of_add mdp_nat_sub_step mdp_nat_sub_trans mdp_pack_closure_ready_post
)
open BugInjection.Proofs.Computational.SynOpk.PromotedMdpKit (
  leBytes128_word128_pair64 readSlice32_leBytes64_quad word128_quad64_16
  word128_quad64_0_r word128_quad64_16_r setWidth64_append64 truncate64_append64
  leBytes128_append64 word128_pair64_trunc64 zext64_trunc32 zext64_trunc8
  mdp_init_pairs mdp_h70_norm mdp_2c8_regroup split_pko16_u32
  relocHead_sessionRecordRawOwn repack_sr_head48_tail312
  unpack_sessionRecordRaw_some repack_sessionStructure_raw repack_promoted_sessionRecordRaw
  unpack_ppk_nonempty repack_ppk_nonempty unpack_pkp_nonempty repack_pkp_nonempty
  repack_rc_singleton pack_cloned_rc_104 sc_wand_split_104 pack_cloned_ss_promoted
  promoted_clone_costs mdp_ver_eq_elim mdp_promoted_budgets
)
open BugInjection.Proofs.Computational.SynOpk.Bug06Witness (
  bug06DecPrekeyDom bug06DecPrekeyEval bug06Hops
)
open BugInjection.Proofs.Computational.SynOpk.Bug06Atoms (
  bug06OuterAtom bug06MdpAtom bug06WakerVtId bug06TryDecryptId bug06ChainCloneId bug06DropSsId
  cleanHsWakerVtId bug06OuterRemap bug06OuterAtom_twin_ok
  b06Win0000Atom b06Win0000Atom_ok b06Win0204Atom b06Win0204Atom_ok
  b06Win0278Atom b06Win0278Atom_ok b06Win03f4Atom b06Win03f4Atom_ok
  b06Win05ecAtom b06Win05ecAtom_ok b06Win08d4Atom b06Win08d4Atom_ok
  b06Win1874Atom b06Win1874Atom_ok b06Win19c4Atom b06Win19c4Atom_ok
  b06Win1ca8Atom b06Win1ca8Atom_ok b06Win1d98Atom b06Win1d98Atom_ok
  b06Win1fc4Atom b06Win1fc4Atom_ok b06Win36acAtom b06Win36acAtom_ok
  b06Win37b8Atom b06Win37b8Atom_ok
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
  boxed24AddrTraitSpec_frameX16 boxed24AddrTraitSpec_frameX30
  boxed32Ptr3TraitSpec_frameX16 boxed32Ptr3TraitSpec_frameX30
  loadSessionPollSpec_frameX16 loadSessionPollSpec_frameX30
  saveIdentityPollSpec_frameX16 saveIdentityPollSpec_frameX30
  storeSessionPollSpec_frameX16 storeSessionPollSpec_frameX30
  publicKeySerializeSpec_frameX16 publicKeySerializeSpec_frameX30
  sessionRecordPromoteMatchingSpec_frameX16 sessionRecordPromoteMatchingSpec_frameX30
  setSessionStateRawSpec_frameX16 setSessionStateRawSpec_frameX30
  amortizedProtoChainCloneSpec_frameX16 amortizedProtoChainCloneSpec_frameX30
  tryDecryptWithStateSpec_frameX16 tryDecryptWithStateSpec_frameX30
  dropGlueSessionStructureSpec_frameX16 dropGlueSessionStructureSpec_frameX30
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0
  word128OfBytesLE_leBytes128_pair_16 readSlice16_leBytes64_pair
  word64_leBytes64_pair_0 word64_leBytes64_pair_8 zext128_trunc64
  readSlice8_leBytes32_pair word32_leBytes32_pair_0 word32_leBytes32_pair_4
  leBytes128_word128_pair64 readSlice32_leBytes64_quad word128_quad64_0 word128_quad64_16
  word128_quad64_0_r word128_quad64_16_r setWidth64_append64 truncate64_append64
  leBytes128_append64 word128_pair64_trunc64 zext64_trunc32 zext64_trunc8

/-! ## 1. Local Bitfield Helper -/

private theorem pko_word_low32 (x12 : BitVec 64) {w24 w23 : BitVec 64}
    (h24 : w24.truncate 32 = 0#32) (h23 : w23.truncate 32 = 2#32) :
    ((BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 w24) <<< 8)) &&&
        ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 8 - 1)) |||
      (w23 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 8 - 1)) |||
      (x12 <<< 32)).truncate 32 = 2#32 := by
  rw [h24,
    show (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (0#32 : BitVec 32) <<< 8)) &&&
      ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 8 - 1)) = 0#64 by decide,
    BitVec.zero_or,
    show BitVec.ofNat 64 (Nat.shiftLeft 1 8 - 1) = (BitVec.allOnes 8).zeroExtend 64 by decide]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hb := congrArg (fun v => v.getLsbD i) h23
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes, hi, show i < 64 by omega,
    decide_true, Bool.true_and] at hb ⊢
  rw [hb]
  by_cases hi8 : i < 8
  · simp [hi8]
  · have h2 : (2#32 : BitVec 32).getLsbD i = false := by
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      exact Nat.testBit_lt_two_pow
        (lt_of_lt_of_le (by decide : 2 < 2 ^ 8) (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hi8, h2]

/-! ## 2. Stage 1: Entry (`+0x0000`) -> `load_session` -> `promote_matching_session` (`+0x1874`) -/

private theorem b06_stage1_front_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (a : MdpArgs) (abortPre : SepProp)
    {rb0 : MachineRegs} {rem pa sa : Nat}
    {dqCt dqR dqFs : Dfrac} {entries : FsPath → Option FsEntry}
    {pm : PreKeySignalMessage} {innerAddrs : Option (List (BitVec 8))}
    {rName : List (BitVec 8)} {rDev : BitVec 8} {chSess : DirChanges}
    {sd : ProtoSessionData} {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hmc_sym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hmc_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hmdp : ctx ⊢ CodeAtomLoaded bug06MdpAtom pl)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl) (hm : ctx ⊢ m.Ctx)
    (pext : CliExtProtocol onExit pl ctx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps abortPre)
    (sdeps : CliExtStoresSpqr onExit pl ctx m realCrypto.F realPqxdhPrims.K
      synOpkProtocolOps cliStoresSpqrOps abortPre)
    (ha : MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
    (hrem : 3312 + 208 + synOpkProtocolOps.callStack + cliStoresSpqrOps.pollStack +
      m.mallocStackNeed + m.freeStackNeed ≤ rem)
    (hrx0 : rb0.x0 = a.pollSretPtr) (hrx1 : rb0.x1 = a.futPtr) (hrx2 : rb0.x2 = a.cxPtr)
    (hrn : rName.length ≤ 8180)
    (hdvr_s : DirValidRead entries LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.sessionsDirBytes
      chSess (addressTextBytes rName rDev))
    (hdeser_b : ∀ bs,
      LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.dirGetOpt entries
        LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.sessionsDirBytes chSess
        (addressTextBytes rName rDev) = some bs →
      bs ≠ [] → cliStoresSpqrOps.sessDeserBounded bs)
    (hload : evalLoadSession cliStoresSpqrOps.sessDec entries chSess rName rDev =
      some (some ([], some sd)))
    (hprom_b : synOpkProtocolOps.promoteMatchingBounded [] (some sd))
    (hprom_m : synOpkProtocolOps.promoteMatch [] (some sd) pm.messageVersion.toNat
      pm.baseKey.serialize = some (true, [], some sd))
    (hpa : mallocPhysCost 24 + cliStoresSpqrOps.sessPollPhys + mallocPhysCost 33 +
      synOpkProtocolOps.callPhys ≤ pa)
    (hsa : mallocSlotsCost 24 + cliStoresSpqrOps.sessPollSlots + mallocSlotsCost 33 +
      synOpkProtocolOps.callSlots ≤ sa)
    (hcont : ∀ (r1 : MachineRegs) (pa1 sa1 : Nat),
      r1.sp = rb0.sp - 0xcf0#64 → r1.x19 = a.futPtr → r1.x26 = a.pollSretPtr →
      r1.x10 = a.remoteAddrPtr → r1.x25 = a.ctPtr + 0xc8#64 →
      r1.x24.truncate 32 = 0#32 → r1.x23.truncate 32 = 2#32 → r1.x11 = (-2#64 : BitVec 64) →
      SimdV10To15Eq rb0 r1 →
      pa - (mallocPhysCost 24 + cliStoresSpqrOps.sessPollPhys + mallocPhysCost 33 +
        synOpkProtocolOps.callPhys) ≤ pa1 →
      sa - (mallocSlotsCost 24 + cliStoresSpqrOps.sessPollSlots + mallocSlotsCost 33 +
        synOpkProtocolOps.callSlots) ≤ sa1 →
      let spF := rb0.sp - 0xcf0#64
      Reaches onExit (pl.atomAddr bug06MdpAtom.id + 0x1874#64)
        (ctx ∗ regsOwn r1 ∗ StackBelow spF (rem - 3312) ∗
          MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
          SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some sd) ∗
          ptsToUninit a.futPtr 0x70 ∗
          ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗
          ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
          ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
          ptsToUninit spF 0xb0 ∗
          ptsToU64 (spF + 0xb0#64) .full a.cxPtr ∗
          ptsToUninit (spF + 0xb8#64) 0xbc8 ∗
          MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
          DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
          openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa1 sa1 ∗ Frame) post) :
    Reaches onExit (pl.atomAddr bug06MdpAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp rem ∗
        MdpFutureInitOwn pl a.futPtr a.ctPtr a.remoteAddrPtr a.localAddrPtr
          a.sessionStorePtr a.identityStorePtr a.preKeyStorePtr a.signedPreKeyStorePtr
          a.kyberPreKeyStorePtr a.csprngPtr ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
        DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa sa ∗ Frame) post := by
  let spF := rb0.sp - 0xcf0#64
  have hrem_eq : rem = 3312 + (rem - 3312) := by clear * - hrem; omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; clear * - hsp0 hf_le; bv_omega
  have hspF_bnd : spF.toNat + 0xc80 ≤ 2 ^ 64 := by dsimp only [spF]; clear * - hf_le; bv_omega
  have hfut_al : a.futPtr.toNat % 8 = 0 := by have := ha.2.2.2.2.1; omega
  have hfut_bnd : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hct_bnd : a.ctPtr.toNat + 248 ≤ 2 ^ 64 := ha.2.2.2.2.2.2.2.2.2.2.2.1
  have hfut_e0_nz : a.futPtr + 0xe0#64 ≠ 0#64 := by clear * - hfut_bnd; bv_omega
  have hfut_e0_al : (a.futPtr + 0xe0#64).toNat % 8 = 0 := by clear * - hfut_al hfut_bnd; bv_omega
  have hfut_e0_368 : (a.futPtr + 0xe0#64).toNat + 368 ≤ 2 ^ 64 := by clear * - hfut_bnd; bv_omega
  have h3f0_al : (spF + 0x3f0#64).toNat % 8 = 0 := by clear * - hspF_al hspF_bnd; bv_omega
  have h3f0_368 : (spF + 0x3f0#64).toNat + 368 ≤ 2 ^ 64 := by clear * - hspF_bnd; bv_omega
  have h3f0_16 : (spF + 0x3f0#64).toNat + 16 ≤ 2 ^ 64 := by clear * - hspF_bnd; bv_omega
  have hmem_ok : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq bs) :=
    fun dq bs => memcpy_uninit_of_code dq bs hmc_sym hmc_code
  have hdealloc_ok := fun ptr req pa' sa' =>
    dealloc_no_refund_in_rt_ctx m ptr req pa' sa' hplR sdeps.runtimeCtx hm
  dsimp only [MdpFutureInitOwn]
  sep_rw [cliAddressOwn_split_ref m.Block a.remoteAddrPtr dqR rName rDev]
  sym_open_inv as ⟨rPad7, hrPad7⟩
  sep_rw [Entails.of_eq (mdp_init_pairs pl a.futPtr a)]
  mdp_split_uninit (a.futPtr + 0x70#64) [32, 32, 32, 16, 0x170, 0x70]
  mdp_split_uninit (a.futPtr + 0x2c1#64) [7, 8, 8, 0x500]
  refine reaches_pers_extract (mdp_vt_load_session hvt) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_fut_vt sdeps.vt_load_session (by sep_frame; exact Entails.rfl) ?_
  rw [show pl.atomAddr bug06MdpAtom.id = pl.atomAddr bug06MdpAtom.id + 0#64 by bv_omega]
  refine reaches_with_sub bug06MdpAtom b06Win0000Atom 0x0000 0 hmdp hno_ven b06Win0000Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode0 _ => ?_
  have _ := hcode0
  rw [regs_eq_of_fields rb0 { rb0 with x0 := a.pollSretPtr, x1 := a.futPtr, x2 := a.cxPtr }
    (h0 := hrx0) (h1 := hrx1) (h2 := hrx2), hrem_eq]
  sym_stack_alloc 3312; sym_steps to 0x118; simp only [truncate64_append64]; sym_steps to 0x11c
  rw [show (rb0.sp - 112#64) - 3200#64 = spF by dsimp only [spF]; bv_omega]
  sym_step; sym_bind_regs rL0
  have hsimd0 : SimdV10To15Eq rb0 rL0 := simdV10To15Eq_upd (simdV10To15Eq_refl rb0)
  refine reaches_blr_call (rb := rL0) (cap := rem - 3312)
    (nextPc := (shiftAtomPl pl bug06MdpAtom.id b06Win0000Atom.id 0x0000).atomAddr b06Win0000Atom.id + 0x120#64)
    (liftSubSymOk bug06MdpAtom.id b06Win0000Atom 0x0000
      (sdeps.load_session_ok a.sessionStorePtr a.remoteAddrPtr pa sa))
    hspF_al rfl (by dsimp [loadSessionSpec, boxed24AddrTraitSpec]; clear * - hrem; omega)
    (by dsimp only [rL0, loadSessionSpec, boxed24AddrTraitSpec]
        rw [pure_eq_emp ⟨rfl, rfl, by clear * - hpa; omega, by clear * - hsa; omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rL1 hcsL1 => ?_
  dsimp only [loadSessionSpec, boxed24AddrTraitSpec]; sym_open_inv as ⟨hlVt⟩
  have hsimd1 : SimdV10To15Eq rb0 rL1 := simdV10To15Eq_step hsimd0 hcsL1
  mdp_split_uninit (spF + 8#64) [0x3e8, 368, 0x720]
  rw [regs_eq_of_fields rL1
    { rL1 with sp := spF, x1 := pl.atomAddr loadSessionFutVtAtom.id, x19 := a.futPtr,
               x24 := spF + 0x380#64, x25 := a.cxPtr, x26 := a.pollSretPtr, x28 := spF + 0x220#64 }
    (hsp := hcsL1.sp_eq) (h1 := hlVt) (h19 := hcsL1.x19_eq) (h24 := hcsL1.x24_eq)
    (h25 := hcsL1.x25_eq) (h26 := hcsL1.x26_eq) (h28 := hcsL1.x28_eq)]
  sym_steps to 0x138; sym_step; sym_bind_regs rP0
  refine reaches_blr_call (rb := rP0) (cap := rem - 3312)
    (nextPc := (shiftAtomPl pl bug06MdpAtom.id b06Win0000Atom.id 0x0000).atomAddr b06Win0000Atom.id + 0x13c#64)
    (liftSubAtomOk bug06MdpAtom.id b06Win0000Atom 0x0000
      (sdeps.poll_load_session_ok (spF + 0x3f0#64) rL1.x0 a.sessionStorePtr a.remoteAddrPtr
        .full dqR dqFs entries chSess rName rDev (pa - mallocPhysCost 24) (sa - mallocSlotsCost 24)))
    hspF_al rfl (by dsimp [loadSessionPollSpec]; clear * - hrem; omega)
    (by dsimp only [rP0, loadSessionPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h3f0_al, h3f0_368, hrn, hdvr_s, hdeser_b,
          by clear * - hpa; omega, by clear * - hsa; omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rP1 hcsP1 => ?_
  dsimp only [loadSessionPollSpec]; sym_open_inv as ⟨paP, saP, hpaP, hsaP⟩
  have hsimd2 : SimdV10To15Eq rb0 rP1 := simdV10To15Eq_step (simdV10To15Eq_upd hsimd1) hcsP1
  rw [regs_eq_of_fields rP1
    { rP1 with sp := spF, x19 := a.futPtr, x20 := spF + 0x3f0#64, x24 := spF + 0x380#64,
               x25 := a.cxPtr, x26 := a.pollSretPtr, x28 := spF + 0x220#64 }
    (hsp := hcsP1.sp_eq) (h19 := hcsP1.x19_eq) (h20 := hcsP1.x20_eq) (h24 := hcsP1.x24_eq)
    (h25 := hcsP1.x25_eq) (h26 := hcsP1.x26_eq) (h28 := hcsP1.x28_eq)]
  rw [hload]; dsimp only [LoadSessionPollResultOwn]
  sep_rw [relocHead_sessionRecordRawOwn m.Block [] (some sd) (spF + 0x3f0#64) (a.futPtr + 0xe0#64) hfut_e0_368]
  sym_open_inv as ⟨srW0, srBs360, hsrW0, hsr360⟩
  have hsr40 : ((srBs360.drop 8).take 40).length = 40 := by simp [hsr360]
  have hsr312 : (srBs360.drop 48).length = 312 := by simp [hsr360]
  sep_rw [Entails.of_eq (split_bs360 ((spF + 0x3f0#64) + 8#64) hsr360)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [Entails.of_eq (split_tail40_for_exit (spF + 0x400#64) hsr40)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps; sym_branch hbr_sr3; swap
  · exact False.elim (neg3_add3_ne_zero hsrW0.2.2 (by simpa using hbr_sr3))
  sym_bind_regs r204
  have hsimd3 : SimdV10To15Eq rb0 r204 := simdV10To15Eq_upd hsimd2
  mdp_exit_to bug06MdpAtom.id ctx 0x0204#64
  -- `b06Win0204Atom` (`+0x0204..+0x0264`): copy 312 B + drop `load_session` future
  mdp_split_uninit (spF + 8#64) [0xe0, 312, 32, 4, 0x1ac]
  refine reaches_with_fut_vt sdeps.vt_load_session (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_sub bug06MdpAtom b06Win0204Atom 0x0204 0 hmdp hno_ven b06Win0204Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode204 hven204 => ?_
  have _ := hcode204; have _ := hven204 b06Win0204Atom.id 0x28; have _ := hven204 b06Win0204Atom.id 0x54
  sym_steps to 0x28
  sym_call (liftSubSymOk bug06MdpAtom.id b06Win0204Atom 0x0204 (hmem_ok .full (srBs360.drop 48)))
  have hcsMc1 := ‹CalleeSavedPreserved _ _›
  sym_bind_regs rMc1
  have hsimd4 : SimdV10To15Eq rb0 rMc1 := mdp_simd_after_call hsimd3 hcsMc1
  refine reaches_bupd_sub (boxedFut24Addr_to_raw m.Block rL1.x0 a.sessionStorePtr a.remoteAddrPtr 1#8)
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [BoxedFutRawOwn]; sym_open_inv as ⟨hfp_nz, hfp_al, hfp_24⟩
  sym_steps; sym_bind_regs rPreD
  mdp_drop_noop pl bug06MdpAtom.id ctx b06Win0204Atom 0x0204 rPreD spF (rem - 3312) 0x44#64
    hspF_al sdeps.fut_drop_noop_ok rDrp1 hcsDrp1
  have hsimd5 : SimdV10To15Eq rb0 rDrp1 := mdp_simd_after_call hsimd4 hcsDrp1
  rw [regs_eq_of_fields rDrp1
    { rDrp1 with sp := spF, x19 := a.futPtr, x20 := rL1.x0, x21 := rPreD.x21, x22 := rPreD.x22,
                 x23 := rPreD.x23, x24 := pl.atomAddr loadSessionFutVtAtom.id, x25 := a.cxPtr,
                 x26 := a.pollSretPtr, x28 := spF + 0x220#64 }
    (hsp := hcsDrp1.sp_eq) (h19 := hcsDrp1.x19_eq) (h20 := hcsDrp1.x20_eq)
    (h21 := hcsDrp1.x21_eq) (h22 := hcsDrp1.x22_eq) (h23 := hcsDrp1.x23_eq)
    (h24 := hcsDrp1.x24_eq) (h25 := hcsDrp1.x25_eq) (h26 := hcsDrp1.x26_eq)
    (h28 := hcsDrp1.x28_eq)]
  sym_steps to 0x54
  sym_call (liftSubSymOk bug06MdpAtom.id b06Win0204Atom 0x0204 (hdealloc_ok rL1.x0 24 paP saP))
  have hcsDl1 := ‹CalleeSavedPreserved _ _›
  sym_bind_regs rDl1
  have hsimd6 : SimdV10To15Eq rb0 rDl1 := mdp_simd_after_call hsimd5 hcsDl1
  sym_steps; sym_branch hbr_sr2; swap
  · exact False.elim (neg2_add2_ne_zero hsrW0.2.1 (by simpa using hbr_sr2))
  sym_bind_regs r4e8
  have hsimd7 : SimdV10To15Eq rb0 r4e8 := simdV10To15Eq_upd hsimd6
  mdp_exit_to bug06MdpAtom.id ctx 0x04e8#64
  -- `b06Win03f4Atom` (`localOff = 0xf4`): copy `SessionRecord` into `a.futPtr + 0xe0`
  mdp_split_uninit (a.futPtr + 0xe0#64) [16, 4, 16, 16, 4, 312]
  refine reaches_with_sub bug06MdpAtom b06Win03f4Atom 0x03f4 0xf4 hmdp hno_ven b06Win03f4Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode4e8 hven4e8 => ?_
  have _ := hcode4e8; have _ := hven4e8 b06Win03f4Atom.id 0x128
  sym_steps; sym_branch hbr_sr1
  · exact False.elim (neg1_add1_ne_zero hsrW0.1 (by simpa using hbr_sr1))
  sym_steps to 0x128
  sym_call (liftSubSymOk bug06MdpAtom.id b06Win03f4Atom 0x03f4 (hmem_ok .full (srBs360.drop 48)))
  have hcsMc2 := ‹CalleeSavedPreserved _ _›
  sym_bind_regs rMc2
  have hsimd8 : SimdV10To15Eq rb0 rMc2 := mdp_simd_after_call hsimd7 hcsMc2
  sym_steps; sym_bind_regs r5ec
  have hsimd9 : SimdV10To15Eq rb0 r5ec := simdV10To15Eq_upd hsimd8
  mdp_exit_to bug06MdpAtom.id ctx 0x05ec#64
  -- Clean up `load_session` scratch and prepare `b06Win05ecAtom` (`promote_matching_session`)
  refine reaches_forget_ptsTo (spF + 0xe8#64) 312 (by sep_frame; exact Entails.rfl) hsr312 ?_
  refine reaches_forget_ptsTo (spF + 0x428#64) 312 (by sep_frame; exact Entails.rfl) hsr312 ?_
  mdp_forget [(spF, 8), (spF + 0x220#64, 32), (spF + 0x240#64, 4), (spF + 0x3f0#64, 8),
    (spF + 0x3f8#64, 8), (spF + 0x400#64, 4), (spF + 0x404#64, 16), (spF + 0x414#64, 16),
    (spF + 0x424#64, 4), (a.futPtr + 0x2c8#64, 8), (a.futPtr + 0x2d0#64, 8)]
  mdp_merge_uninit spF [8, 0xe0, 312, 32, 4, 0x1ac, 8, 8, 4, 16, 16, 4, 312, 0x720]
  mdp_merge_uninit (a.futPtr + 0x2c8#64) [8, 8, 0x500]
  have h70_n := mdp_h70_norm pl (a.futPtr + 0x70#64) a
  have hargs_5ec := mdp_args70_pairs pl (a.futPtr + 0x70#64) a
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h70_n hargs_5ec
  simp only [word128_quad64_16_r, leBytes128_word128_pair64, leBytes128_append64]
  sep_rw [Entails.of_eq h70_n, Entails.of_eq hargs_5ec]
  mdp_split_uninit (a.futPtr + 0x2c8#64) [16, 8, 8, 32, 32, 8, 32, 32, 16, 8, 8, 1, 0x447]
  mdp_split_uninit spF [0xb0, 8, 0x18, 16, 0x310, 16, 0x880]
  refine reaches_with_sub bug06MdpAtom b06Win05ecAtom 0x05ec 0 hmdp hno_ven b06Win05ecAtom_ok rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode5ec hven5ec => ?_
  have _ := hcode5ec; have _ := hven5ec b06Win05ecAtom.id 0x78
  have _ := hven5ec b06Win05ecAtom.id 0x9c; have _ := hven5ec b06Win05ecAtom.id 0x10c
  sym_steps to 0x3c
  have hsr_r := repack_sr_head48_tail312 (a.futPtr + 0xe0#64) srW0 hsr360
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsr_r
  sep_rw [Entails.of_eq hsr_r]
  refine reaches_apply_sub (sepImp_mp_swap
      (ptsToU64 (a.futPtr + 0xe0#64) .full srW0 ∗ ptsTo (a.futPtr + 0xe8#64) .full srBs360)
      (SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some sd)))
    (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  have h2c8_rg := mdp_2c8_regroup pl a
  simp only [leBytes128_append64]
  dsimp only [ptsToU64] at h2c8_rg; sep_rw [Entails.of_eq h2c8_rg]
  dsimp only [PreKeySignalMessageOwn]; sym_open_inv as ⟨pmPad7, _, hpmPad7⟩
  sym_steps to 0x78
  have hpk_nz : a.ctPtr + 0xa8#64 ≠ 0#64 := by clear * - hct_bnd; bv_omega
  have hpaP_33 : mallocPhysCost 33 ≤ paP := by clear * - hpa hpaP; omega
  have hsaP_33 : mallocSlotsCost 33 ≤ saP := by clear * - hsa hsaP; omega
  sym_call (liftSubSymOk bug06MdpAtom.id b06Win05ecAtom 0x05ec
    (pext.public_key_serialize_ok (a.ctPtr + 0xa8#64) dqCt pm.baseKey paP saP))
  have hcsPk := ‹CalleeSavedPreserved _ _›
  sym_bind_regs rPk
  have hsimd10 : SimdV10To15Eq rb0 rPk := mdp_simd_after_call hsimd9 hcsPk
  dsimp only [BoxSliceRegsOwn]; sym_open_inv as ⟨hbk63, hbk_nz, hbk_bnd, hbk_len⟩
  have hbk33 : pm.baseKey.serialize.length = 33 := publicKey_serialize_len pm.baseKey
  have hbk_ne0 : pm.baseKey.serialize.length ≠ 0 := by omega
  simp only [hbk_ne0, ↓reduceIte]
  rw [regs_eq_of_fields rPk { rPk with x1 := 33#64 } (h1 := by rw [hbk_len, hbk33])]
  sym_steps to 0x9c
  have hpr_phys : synOpkProtocolOps.callPhys ≤ paP - mallocPhysCost 33 := by
    clear * - hpa hpaP; omega
  have hpr_slots : synOpkProtocolOps.callSlots ≤ saP - mallocSlotsCost 33 := by
    clear * - hsa hsaP; omega
  have hpr_stack : (262144 : Nat) ≤ rem - 3312 := by
    have : synOpkProtocolOps.callStack = 262144 := rfl; clear * - hrem this; omega
  have hpmv_lt : pm.messageVersion.toNat < 256 := pm.messageVersion.isLt
  have hbk33_bv : (33#64 : BitVec 64) = BitVec.ofNat 64 pm.baseKey.serialize.length := by rw [hbk33]
  sym_call (liftSubSymOk bug06MdpAtom.id b06Win05ecAtom 0x05ec
    (pext.session_record_promote_matching_ok (spF + 0x3f0#64) (a.futPtr + 0xe0#64) rPk.x0 .full
      [] (some sd) pm.messageVersion.toNat pm.baseKey.serialize
      (paP - mallocPhysCost 33) (saP - mallocSlotsCost 33)))
  have hcsPr := ‹CalleeSavedPreserved _ _›
  sym_bind_regs rPr
  have hsimd11 : SimdV10To15Eq rb0 rPr := mdp_simd_after_call hsimd10 hcsPr
  sym_open_inv as ⟨paPr, saPr, hpaPr, hsaPr⟩
  dsimp only [synOpkProtocolOps, cliProtocolOps] at hprom_m
  rw [hprom_m]; dsimp only [PromoteMatchingResultOwn, ↓reduceIte]
  sym_open_inv as ⟨prPad7, _, hprPad7⟩
  sym_steps to 0x10c
  sep_rw [forget_ptsTo_len rPk.x0 pm.baseKey.serialize 33 hbk33,
    Entails.of_eq (congrArg (m.Block rPk.x0) hbk33)]
  sym_call (liftSubSymOk bug06MdpAtom.id b06Win05ecAtom 0x05ec (hdealloc_ok rPk.x0 33 paPr saPr))
  have hcsDl2 := ‹CalleeSavedPreserved _ _›
  sym_bind_regs rDl2
  have hsimd12 : SimdV10To15Eq rb0 rDl2 := mdp_simd_after_call hsimd11 hcsDl2
  have h330_sp :
      ptsTo (a.futPtr + 0x330#64) .full
        (leBytes64 a.remoteAddrPtr ++ leBytes64 a.localAddrPtr ++
          (leBytes64 (a.futPtr + 0xe0#64) ++ leBytes64 a.identityStorePtr)) =
      (ptsToU64 (a.futPtr + 0x330#64) .full a.remoteAddrPtr ∗
        ptsTo (a.futPtr + 0x338#64) .full
          (leBytes64 a.localAddrPtr ++
            (leBytes64 (a.futPtr + 0xe0#64) ++ leBytes64 a.identityStorePtr))) := by
    have ha1 := ptsTo_append (addr := a.futPtr + 0x330#64) (dq := .full)
      (bs1 := leBytes64 a.remoteAddrPtr ++ leBytes64 a.localAddrPtr)
      (bs2 := leBytes64 (a.futPtr + 0xe0#64) ++ leBytes64 a.identityStorePtr) (by simp)
    have ha2 := ptsTo_append (addr := a.futPtr + 0x338#64) (dq := .full)
      (bs1 := leBytes64 a.localAddrPtr)
      (bs2 := leBytes64 (a.futPtr + 0xe0#64) ++ leBytes64 a.identityStorePtr) (by simp)
    simp only [List.length_append, show ∀ x, (leBytes64 x).length = 8 by simp, Nat.reduceAdd,
      BitVec.add_assoc, BitVec.reduceAdd] at ha1 ha2
    rw [ha1, ← ptsToU64_pair_eq (a.futPtr + 0x330#64), ha2, sepConj_assoc]
    dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  simp only [leBytes128_append64, word128_quad64_16_r, leBytes128_word128_pair64]
  sep_rw [Entails.of_eq h330_sp]
  sym_steps; sym_bind_regs r1874
  have hsimd13 : SimdV10To15Eq rb0 r1874 := simdV10To15Eq_upd hsimd12
  mdp_exit_to bug06MdpAtom.id ctx 0x1874#64
  sep_rw [Entails.of_eq hargs_5ec.symm]
  refine reaches_apply_sub (repack_pksm_own hct_bnd hpmPad7) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (cliAddressOwn_of_ref m.Block a.remoteAddrPtr dqR rName rDev hrPad7)
    (by sep_frame; exact Entails.rfl) ?_
  mdp_forget [(a.futPtr, 16), (a.futPtr + 0x10#64, 16), (a.futPtr + 0x20#64, 16),
    (a.futPtr + 0x30#64, 16), (a.futPtr + 0x40#64, 16), (a.futPtr + 0x50#64, 16),
    (a.futPtr + 0x60#64, 16), (a.futPtr + 0x2c0#64, 1), (a.futPtr + 0x2c8#64, 8),
    (a.futPtr + 0x2d0#64, 32), (a.futPtr + 0x2f0#64, 32), (a.futPtr + 0x310#64, 16),
    (a.futPtr + 0x320#64, 8), (a.futPtr + 0x328#64, 8), (a.futPtr + 0x330#64, 8),
    (a.futPtr + 0x338#64, 24), (a.futPtr + 0x350#64, 32), (a.futPtr + 0x370#64, 16),
    (a.futPtr + 0x380#64, 8), (a.futPtr + 0x388#64, 8), (a.futPtr + 0x390#64, 1),
    (spF + 0xd0#64, 16), (spF + 0x3f0#64, 8), (spF + 0x3f8#64, 1)]
  refine reaches_forget_ptsTo (spF + 0x3f9#64) 7 (by sep_frame; exact Entails.rfl) hprPad7 ?_
  mdp_merge_uninit a.futPtr [16, 16, 16, 16, 16, 16, 16]
  mdp_merge_uninit (a.futPtr + 0x2c1#64) [7, 8, 32, 32, 16, 8, 8, 8, 24, 32, 16, 8, 8, 1, 0x447]
  mdp_merge_uninit (spF + 0xb8#64) [0x18, 16, 0x310, 8, 1, 7, 0x880]
  have hcall_p : synOpkProtocolOps.callPhys = 5500000 := rfl
  have hcall_s : synOpkProtocolOps.callSlots = 896 := rfl
  refine Reaches.mono_pre (by dsimp only [MdpSavedRegs]; sep_perm)
    (hcont r1874 paPr saPr rfl rfl rfl rfl rfl (by dsimp only [r1874]; rfl)
      (by dsimp only [r1874]; rfl) (by dsimp only [r1874]; rfl) hsimd13
      (by clear * - hpa hpaP hpaPr hcall_p; omega)
      (by clear * - hsa hsaP hsaPr hcall_s; omega))

/-! ## 3. Stage 2: Promoted Setup & `SessionStructure::clone` (`+0x1874 -> +0x1e98`) -/

private theorem b06_stage2a_clone_head_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (a : MdpArgs) (PoolHeap : Nat → Nat → SepProp)
    {rb0 r1 : MachineRegs} {rem paP0 saP0 : Nat}
    {dqCt : Dfrac} {pm : PreKeySignalMessage} {innerAddrs : Option (List (BitVec 8))}
    {sd : ProtoSessionData} {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hmc_sym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hmc_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hmdp : ctx ⊢ CodeAtomLoaded bug06MdpAtom pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hpool : SynOpkPoolFor PoolHeap onExit pl ctx m bug06ChainCloneId)
    (ha : MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
    (hrem : 208 + m.mallocStackNeed ≤ rem)
    (h10 : sd.localIdentityPublic.length ≠ 0) (h20 : sd.remoteIdentityPublic.length ≠ 0)
    (h30 : sd.rootKey.length ≠ 0)
    (hm1 : sd.localIdentityPublic.length ≤ MAX_MALLOC_REQ)
    (hm2 : sd.remoteIdentityPublic.length ≤ MAX_MALLOC_REQ)
    (hm3 : sd.rootKey.length ≤ MAX_MALLOC_REQ)
    (hpa0 : mallocPhysCost sd.localIdentityPublic.length +
      mallocPhysCost sd.remoteIdentityPublic.length + mallocPhysCost sd.rootKey.length ≤ paP0)
    (hsa0 : mallocSlotsCost sd.localIdentityPublic.length +
      mallocSlotsCost sd.remoteIdentityPublic.length + mallocSlotsCost sd.rootKey.length ≤ saP0)
    (hr_sp : r1.sp = rb0.sp - 0xcf0#64) (hr_19 : r1.x19 = a.futPtr)
    (hr_26 : r1.x26 = a.pollSretPtr) (hr_10 : r1.x10 = a.remoteAddrPtr)
    (hr_25 : r1.x25 = a.ctPtr + 0xc8#64) (hr_24 : r1.x24.truncate 32 = 0#32)
    (hr_23 : r1.x23.truncate 32 = 2#32) (hr_11 : r1.x11 = (-2#64 : BitVec 64))
    (hsimd1 : SimdV10To15Eq rb0 r1)
    (hcont : ∀ (r19c4 : MachineRegs) (o1 o2 o3 : BitVec 64),
      r19c4.sp = rb0.sp - 0xcf0#64 → r19c4.x19 = a.futPtr →
      r19c4.x21 = BitVec.ofNat 64 sd.remoteIdentityPublic.length →
      r19c4.x23 = BitVec.ofNat 64 sd.localIdentityPublic.length →
      r19c4.x24 = BitVec.ofNat 64 sd.rootKey.length →
      r19c4.x27 = (rb0.sp - 0xcf0#64) + 0x380#64 →
      r19c4.x28 = sd.sessionVersion.zeroExtend 64 →
      SimdV10To15Eq rb0 r19c4 →
      let spF := rb0.sp - 0xcf0#64
      let paP3 := paP0 - mallocPhysCost sd.localIdentityPublic.length -
        mallocPhysCost sd.remoteIdentityPublic.length - mallocPhysCost sd.rootKey.length
      let saP3 := saP0 - mallocSlotsCost sd.localIdentityPublic.length -
        mallocSlotsCost sd.remoteIdentityPublic.length - mallocSlotsCost sd.rootKey.length
      Reaches onExit (pl.atomAddr bug06MdpAtom.id + 0x19c4#64)
        (ctx ∗ regsOwn r19c4 ∗ StackBelow spF rem ∗
          MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
          SessionStructureOwn m.Block (a.futPtr + 0xf8#64) .full sd ∗
          ptsToUninit (a.futPtr + 0x250#64) 0x48 ∗
          ptsToU32 (a.futPtr + 0x298#64) .full 2#32 ∗
          ptsToUninit (a.futPtr + 0x29c#64) 0x24 ∗
          ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
          ptsToUninit spF 0x48 ∗ ptsToU64 (spF + 0x48#64) .full o3 ∗
          ptsToUninit (spF + 0x50#64) 8 ∗ ptsToU64 (spF + 0x58#64) .full (a.futPtr + 0xf8#64) ∗
          ptsToU64 (spF + 0x60#64) .full (a.ctPtr + 0xc8#64) ∗
          ptsToU64 (spF + 0x68#64) .full a.remoteAddrPtr ∗
          ptsToU64 (spF + 0x70#64) .full (a.futPtr + 0xe0#64) ∗
          ptsToU64 (spF + 0x78#64) .full a.pollSretPtr ∗
          ptsToUninit (spF + 0x80#64) 0x18 ∗ ptsToU64 (spF + 0x98#64) .full a.localAddrPtr ∗
          ptsToUninit (spF + 0xa0#64) 0x10 ∗ ptsToU64 (spF + 0xb0#64) .full a.cxPtr ∗
          ptsToU64 (spF + 0xb8#64) .full a.ctPtr ∗
          ptsToU32 (spF + 0xc0#64) .full (pm.message.messageVersion.zeroExtend 32) ∗
          ptsToUninit (spF + 0xc4#64) 4 ∗ ptsToU64 (spF + 0xc8#64) .full o2 ∗
          ptsToU64 (spF + 0xd0#64) .full o1 ∗ ptsToUninit (spF + 0xd8#64) 0x2d8 ∗
          ptsToU64 (spF + 0x3b0#64) .full a.remoteAddrPtr ∗ ptsToUninit (spF + 0x3b8#64) 4 ∗
          ptsToU8 (spF + 0x3bc#64) .full 3#8 ∗ ptsToUninit (spF + 0x3bd#64) 3 ∗
          ptsToU64 (spF + 0x3c0#64) .full (spF + 0x3bc#64) ∗
          ptsToU64 (spF + 0x3c8#64) .full a.ctPtr ∗
          ptsToU64 (spF + 0x3d0#64) .full (spF + 0x3b0#64) ∗
          ptsToU64 (spF + 0x3d8#64) .full 0#64 ∗ ptsToU64 (spF + 0x3e0#64) .full 8#64 ∗
          ptsToU64 (spF + 0x3e8#64) .full 0#64 ∗
          ClonedVecParts m.Block o1 sd.localIdentityPublic ∗
          ClonedVecParts m.Block o2 sd.remoteIdentityPublic ∗
          ClonedVecParts m.Block o3 sd.rootKey ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          PoolHeap paP3 saP3 ∗ Frame) post) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr bug06MdpAtom.id + 0x1874#64)
      (ctx ∗ regsOwn r1 ∗ StackBelow spF rem ∗
        MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
        SessionStructureOwn m.Block (a.futPtr + 0xf8#64) .full sd ∗
        ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗
        ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
        ptsToUninit spF 0xb0 ∗ ptsToU64 (spF + 0xb0#64) .full a.cxPtr ∗
        ptsToUninit (spF + 0xb8#64) 0x338 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        PoolHeap paP0 saP0 ∗ Frame) post := by
  intro spF
  have hlt63 := max_malloc_req_lt_pow63
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; clear * - hsp0 hf_le; bv_omega
  have hspF_bnd : spF.toNat + 0xc80 ≤ 2 ^ 64 := by dsimp only [spF]; clear * - hf_le; bv_omega
  have hfut_bnd : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hmem_ok : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq bs) :=
    fun dq bs => memcpy_uninit_of_code dq bs hmc_sym hmc_code
  mdp_split_uninit (a.futPtr + 0x250#64) [8, 8, 8, 4, 4, 8, 8, 0x18, 16, 4, 0x14]
  mdp_split_uninit (a.futPtr + 0x2c1#64) [0xcf, 1, 0x447]
  mdp_split_uninit spF [0x48, 8, 8, 16, 8, 16, 0x18, 8, 0x10]
  mdp_split_uninit (spF + 0xb8#64) [8, 4, 4, 8, 8, 0x2d8, 8, 4, 1, 3, 8, 8, 8, 8, 8, 8]
  refine reaches_apply_sub (sessionStructure_peek_cap (a.futPtr + 0xf8#64) sd)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨cap0, RestSS, hcap63⟩
  refine reaches_apply_sub (pksm_peek_msgVer m.Block a.ctPtr dqCt pm innerAddrs)
    (by sep_frame; exact Entails.rfl) ?_
  have hp70 := ptsToU64_pair_eq (a.futPtr + 0x70#64) a.ctPtr a.remoteAddrPtr
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp70
  dsimp only [MdpArgsBlock]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [hp70]
  refine reaches_with_sub bug06MdpAtom b06Win1874Atom 0x1874 0 hmdp hno_ven b06Win1874Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub1874 hven1874 => ?_
  have _ := hsub1874
  have _ := hven1874 b06Win1874Atom.id 0xcc; have _ := hven1874 b06Win1874Atom.id 0xd8
  have _ := hven1874 b06Win1874Atom.id 0xec; have _ := hven1874 b06Win1874Atom.id 0xfc
  have _ := hven1874 b06Win1874Atom.id 0x108; have _ := hven1874 b06Win1874Atom.id 0x11c
  have _ := hven1874 b06Win1874Atom.id 0x12c; have _ := hven1874 b06Win1874Atom.id 0x138
  have _ := hven1874 b06Win1874Atom.id 0x14c
  rw [regs_eq_of_fields r1
    { r1 with sp := spF, x19 := a.futPtr, x26 := a.pollSretPtr, x10 := a.remoteAddrPtr,
              x25 := a.ctPtr + 0xc8#64, x11 := (-2#64 : BitVec 64) }
    (hsp := hr_sp) (h19 := hr_19) (h26 := hr_26) (h10 := hr_10) (h25 := hr_25) (h11 := hr_11)]
  sym_steps to 0x38
  have hp258 := ptsToU64_pair_eq (a.futPtr + 0x258#64)
    ((BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 r1.x24) <<< 8)) &&&
        ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 8 - 1)) |||
      (r1.x23 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 8 - 1)) |||
      (r1.x12 <<< 32)) r1.x27
  dsimp only [ptsToU64] at hp258; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp258
  sep_rw [hp258]
  sym_steps to 0xb8; sym_branch hcmn0
  · exact False.elim (Bool.eq_false_iff.mp (ofNat64_add_one_ne_zero hcap63) hcmn0)
  refine reaches_apply_sub (restore_ss_cap_wand m.Block (a.futPtr + 0xf8#64) cap0 sd RestSS)
    (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (sepImp_mp_swap (ptsToU8 (a.ctPtr + 0x70#64) dqCt pm.message.messageVersion)
      (PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs))
    (by dsimp only [ptsToU8]; sep_frame; exact Entails.rfl) ?_
  dsimp only [SessionStructureOwn]; sym_open_inv as ⟨hss344⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [unpack_rustVecU8_nonempty m.Block (a.futPtr + 0xf8#64) sd.localIdentityPublic h10]
  sym_open_inv as ⟨b1, hbnd1⟩
  sep_rw [unpack_rustVecU8_nonempty m.Block (a.futPtr + 0x110#64) sd.remoteIdentityPublic h20]
  sym_open_inv as ⟨b2, hbnd2⟩
  sep_rw [unpack_rustVecU8_nonempty m.Block (a.futPtr + 0x128#64) sd.rootKey h30]
  sym_open_inv as ⟨b3, hbnd3⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  mdp_clone_nonempty_vec bug06MdpAtom.id b06Win1874Atom 0x1874 3 4 hplR hrt hpool hmem_ok
    sd.localIdentityPublic b1 h10 hm1 hbnd1 paP0 saP0 o1 ho1_ne ho1_bnd hcs_s1 hcs_a1 hcs_m1
  let paP1 := paP0 - mallocPhysCost sd.localIdentityPublic.length
  let saP1 := saP0 - mallocSlotsCost sd.localIdentityPublic.length
  mdp_clone_nonempty_vec bug06MdpAtom.id b06Win1874Atom 0x1874 1 4 hplR hrt hpool hmem_ok
    sd.remoteIdentityPublic b2 h20 hm2 hbnd2 paP1 saP1 o2 ho2_ne ho2_bnd hcs_s2 hcs_a2 hcs_m2
  let paP2 := paP1 - mallocPhysCost sd.remoteIdentityPublic.length
  let saP2 := saP1 - mallocSlotsCost sd.remoteIdentityPublic.length
  mdp_clone_nonempty_vec bug06MdpAtom.id b06Win1874Atom 0x1874 1 4 hplR hrt hpool hmem_ok
    sd.rootKey b3 h30 hm3 hbnd3 paP2 saP2 o3 ho3_ne ho3_bnd hcs_s3 hcs_a3 hcs_m3
  sym_bind_regs r19c4
  have hsimd_19c4 : SimdV10To15Eq rb0 r19c4 :=
    mdp_simd_after_call (mdp_simd_after_call (mdp_simd_after_call (mdp_simd_after_call
      (mdp_simd_after_call (mdp_simd_after_call (mdp_simd_after_call (mdp_simd_after_call
        (mdp_simd_after_call hsimd1 hcs_s1) hcs_a1) hcs_m1) hcs_s2) hcs_a2) hcs_m2) hcs_s3) hcs_a3) hcs_m3
  mdp_exit_to bug06MdpAtom.id ctx 0x19c4#64
  refine reaches_apply_sub
    (repack_vec_nonempty m.Block (a.futPtr + 0xf8#64) b1 o1 h10 (by omega) ho1_ne ho1_bnd)
    (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub
    (repack_vec_nonempty m.Block (a.futPtr + 0x110#64) b2 o2 h20 (by omega) ho2_ne ho2_bnd)
    (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub
    (repack_vec_nonempty m.Block (a.futPtr + 0x128#64) b3 o3 h30 (by omega) ho3_ne ho3_bnd)
    (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  have hss_r := repack_sessionStructure_raw m.Block (a.futPtr + 0xf8#64) sd hss344
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hss_r
  refine reaches_apply_sub hss_r (by sep_frame; exact Entails.rfl) ?_
  sep_rw [← hp70]
  have hp58_unp := (ptsToU64_pair_eq (spF + 0x58#64) (a.futPtr + 0xf8#64) (a.ctPtr + 0xc8#64)).symm
  have hp70s_unp := (ptsToU64_pair_eq (spF + 0x70#64) ((a.futPtr + 0xf8#64) - 0x18#64) a.pollSretPtr).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp58_unp hp70s_unp
  sep_rw [hp58_unp, hp70s_unp]
  rw [show (a.futPtr + 0xf8#64) - 0x18#64 = a.futPtr + 0xe0#64 by bv_omega]
  simp only [leBytes128_append64]
  have hpko_298 := split_pko16_u32 (a.futPtr + 0x298#64) _ r1.x27 (pko_word_low32 r1.x12 hr_24 hr_23)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpko_298
  sep_rw [hpko_298]
  mdp_forget [(a.futPtr + 0x250#64, 8), (a.futPtr + 0x258#64, 16), (a.futPtr + 0x268#64, 4),
    (a.futPtr + 0x26c#64, 4), (a.futPtr + 0x270#64, 8), (a.futPtr + 0x278#64, 8),
    (a.futPtr + 0x29c#64, 12), (a.futPtr + 0x2a8#64, 4), (a.futPtr + 0x390#64, 1)]
  mdp_merge_uninit (a.futPtr + 0x250#64) [8, 16, 4, 4, 8, 8, 0x18]
  mdp_merge_uninit (a.futPtr + 0x29c#64) [12, 4, 0x14]
  mdp_merge_uninit (a.futPtr + 0x2c1#64) [0xcf, 1, 0x447]
  exact Reaches.mono_pre
    (by dsimp only [MdpArgsBlock, ptsToU64, ptsToU32, ptsToU8]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
    (hcont r19c4 o1 o2 o3 rfl rfl rfl rfl rfl rfl rfl hsimd_19c4)

private theorem b06_stage2b_clone_tail_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (a : MdpArgs) (PoolHeap : Nat → Nat → SepProp)
    {rb0 r1ca8 : MachineRegs} {rem paP7 saP7 : Nat}
    {pm : PreKeySignalMessage} {sd : ProtoSessionData}
    {sc rc : ProtoChainData} {ppk : ProtoPendingPreKeyData} {pkp : ProtoPendingKyberData}
    {o1 o2 o3 rcOut oPpk : BitVec 64} {ppkPadOpt scBs104 : List (BitVec 8)}
    {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hmc_sym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hmc_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hmdp : ctx ⊢ CodeAtomLoaded bug06MdpAtom pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hpool : SynOpkPoolFor PoolHeap onExit pl ctx m bug06ChainCloneId)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
    (hrem : 208 + m.mallocStackNeed ≤ rem)
    (hsc_eq : sd.senderChain = some sc) (hrc_eq : sd.receiverChains = [rc])
    (hppk_eq : sd.pendingPreKey = some ppk) (hpkp_eq : sd.pendingKyberPreKey = some pkp)
    (ha0 : sd.aliceBaseKey.length ≠ 0) (hpq0 : sd.pqRatchetState.length ≠ 0)
    (hppk0 : ppk.baseKey.length ≠ 0) (hpkp0 : pkp.ciphertext.length ≠ 0)
    (hppk_bnd : ppk.baseKey.length ≤ MAX_MALLOC_REQ)
    (hpkp_bnd : pkp.ciphertext.length ≤ MAX_MALLOC_REQ)
    (ha_max : sd.aliceBaseKey.length ≤ MAX_MALLOC_REQ)
    (hpq_max : sd.pqRatchetState.length ≤ MAX_MALLOC_REQ)
    (hppkPadO : Option.elim ppk.preKeyId (ppkPadOpt.length = 4) (fun _ => True))
    (hoPpk_ne : oPpk ≠ 0#64) (hoPpk_bnd : oPpk.toNat + ppk.baseKey.length ≤ 2 ^ 64)
    (hrcOut_ne : rcOut ≠ 0#64) (hrcOut_al : rcOut.toNat % 8 = 0)
    (hrcOut_bnd : rcOut.toNat + 104 ≤ 2 ^ 64)
    (hver_eq : (if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion) =
      pm.message.messageVersion.zeroExtend 32)
    (hpa7 : mallocPhysCost pkp.ciphertext.length + mallocPhysCost sd.aliceBaseKey.length +
      mallocPhysCost sd.pqRatchetState.length ≤ paP7)
    (hsa7 : mallocSlotsCost pkp.ciphertext.length + mallocSlotsCost sd.aliceBaseKey.length +
      mallocSlotsCost sd.pqRatchetState.length ≤ saP7)
    (hr_sp : r1ca8.sp = rb0.sp - 0xcf0#64) (hr_19 : r1ca8.x19 = a.futPtr)
    (hr_22 : r1ca8.x22 = 1#64)
    (hr_23 : r1ca8.x23 = BitVec.ofNat 64 sd.localIdentityPublic.length)
    (hr_24 : r1ca8.x24 = BitVec.ofNat 64 sd.rootKey.length)
    (hr_25 : r1ca8.x25 = rcOut)
    (hr_27 : r1ca8.x27 = BitVec.ofNat 64 ppk.baseKey.length)
    (hsimd_1ca8 : SimdV10To15Eq rb0 r1ca8)
    (hcont : ∀ (r2 : MachineRegs),
      r2.sp = rb0.sp - 0xcf0#64 → r2.x19 = a.futPtr →
      r2.x24 = (rb0.sp - 0xcf0#64) + 0x380#64 →
      SimdV10To15Eq rb0 r2 →
      let spF := rb0.sp - 0xcf0#64
      let paP10 := paP7 - mallocPhysCost pkp.ciphertext.length -
        mallocPhysCost sd.aliceBaseKey.length - mallocPhysCost sd.pqRatchetState.length
      let saP10 := saP7 - mallocSlotsCost pkp.ciphertext.length -
        mallocSlotsCost sd.aliceBaseKey.length - mallocSlotsCost sd.pqRatchetState.length
      Reaches onExit (pl.atomAddr bug06MdpAtom.id + 0x1e98#64)
        (ctx ∗ regsOwn r2 ∗ StackBelow spF rem ∗
          ptsToU64 (a.futPtr + 0x210#64) .full ppk.timestamp ∗
          OptPendingKyberOwn m.Block (a.futPtr + 0x220#64) .full (some pkp) ∗
          RustVecU8Own m.Block (a.futPtr + 0x158#64) .full sd.aliceBaseKey ∗
          RustVecU8Own m.Block (a.futPtr + 0x170#64) .full sd.pqRatchetState ∗
          ptsToU32 (a.futPtr + 0x248#64) .full sd.remoteRegistrationId ∗
          ptsToU32 (a.futPtr + 0x24c#64) .full sd.localRegistrationId ∗
          ptsToUninit (spF + 8#64) 0x50 ∗ ptsToUninit (spF + 0x80#64) 8 ∗
          ptsToUninit (spF + 0xa0#64) 4 ∗ ptsToUninit (spF + 0xc0#64) 4 ∗
          ptsToUninit (spF + 0xc8#64) 16 ∗ ptsToUninit (spF + 0x940#64) 0x160 ∗
          SessionStructureOwn m.Block (spF + 0xaa0#64) .full sd ∗
          ptsToUninit (spF + 0xbf8#64) 0x88 ∗ m.Heap paP10 saP10 ∗ Frame) post) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr bug06MdpAtom.id + 0x1ca8#64)
      (ctx ∗ regsOwn r1ca8 ∗ StackBelow spF rem ∗
        ptsToU64 (a.futPtr + 0x210#64) .full ppk.timestamp ∗
        OptPendingKyberOwn m.Block (a.futPtr + 0x220#64) .full (some pkp) ∗
        RustVecU8Own m.Block (a.futPtr + 0x158#64) .full sd.aliceBaseKey ∗
        RustVecU8Own m.Block (a.futPtr + 0x170#64) .full sd.pqRatchetState ∗
        ptsToU32 (a.futPtr + 0x248#64) .full sd.remoteRegistrationId ∗
        ptsToU32 (a.futPtr + 0x24c#64) .full sd.localRegistrationId ∗
        ptsToUninit (spF + 8#64) 8 ∗ ptsToUninit (spF + 0x10#64) 8 ∗
        ptsToU64 (spF + 0x18#64) .full oPpk ∗ ptsToUninit (spF + 0x20#64) 4 ∗
        ptsToU32 (spF + 0x24#64) .full ppk.signedPreKeyId ∗
        ptsTo (spF + 0x28#64) .full
          (leBytes32 (word32OfBytesLE (ppkIdBytes ppk.preKeyId ppkPadOpt) 0) ++
            leBytes32 (word32OfBytesLE ((ppkIdBytes ppk.preKeyId ppkPadOpt).drop 4) 0)) ∗
        ptsToUninit (spF + 0x30#64) 8 ∗ ptsToUninit (spF + 0x38#64) 8 ∗
        ptsToU64 (spF + 0x40#64) .full (word64OfBytesLE scBs104 0) ∗
        ptsToU64 (spF + 0x48#64) .full o3 ∗ ptsToUninit (spF + 0x50#64) 4 ∗
        ptsToU32 (spF + 0x54#64) .full sd.previousCounter ∗
        ptsToU64 (spF + 0x80#64) .full (BitVec.ofNat 64 sd.remoteIdentityPublic.length) ∗
        ptsToU32 (spF + 0xa0#64) .full sd.sessionVersion ∗
        ptsToU32 (spF + 0xc0#64) .full (pm.message.messageVersion.zeroExtend 32) ∗
        ptsToU64 (spF + 0xc8#64) .full o2 ∗ ptsToU64 (spF + 0xd0#64) .full o1 ∗
        ptsTo (spF + 0x940#64) .full
          (leBytes128 (word128OfBytesLE (scBs104.drop 8) 0) ++
            leBytes128 (word128OfBytesLE ((scBs104.drop 8).drop 16) 0)) ∗
        ptsTo (spF + 0x960#64) .full
          (leBytes128 (word128OfBytesLE ((scBs104.drop 8).drop 32) 0) ++
            leBytes128 (word128OfBytesLE ((scBs104.drop 8).drop 48) 0)) ∗
        ptsTo (spF + 0x980#64) .full
          (leBytes128 (word128OfBytesLE ((scBs104.drop 8).drop 64) 0) ++
            leBytes128 (word128OfBytesLE ((scBs104.drop 8).drop 80) 0)) ∗
        ptsToUninit (spF + 0x9a0#64) 0x2e0 ∗
        ClonedVecParts m.Block o1 sd.localIdentityPublic ∗
        ClonedVecParts m.Block o2 sd.remoteIdentityPublic ∗
        ClonedVecParts m.Block o3 sd.rootKey ∗
        ProtoChainOwn m.Block rcOut .full rc ∗ m.Block rcOut 104 ∗
        ptsTo oPpk .full ppk.baseKey ∗ m.Block oPpk ppk.baseKey.length ∗
        ((ptsToU64 (spF + 0xb30#64) .full (word64OfBytesLE scBs104 0) ∗
          Words96At (spF + 0xb38#64) (scBs104.drop 8)) -∗
          ProtoChainOwn m.Block (spF + 0xb30#64) .full sc) ∗
        PoolHeap paP7 saP7 ∗ Frame) post := by
  intro spF
  have hlt63 := max_malloc_req_lt_pow63
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; clear * - hsp0 hf_le; bv_omega
  have hspF_bnd : spF.toNat + 0xc80 ≤ 2 ^ 64 := by dsimp only [spF]; clear * - hf_le; bv_omega
  have hmem_ok : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq bs) :=
    fun dq bs => memcpy_uninit_of_code dq bs hmc_sym hmc_code
  sep_rw [unpack_pkp_nonempty m.Block (a.futPtr + 0x220#64) pkp hpkp0]
  sym_open_inv as ⟨pkpPadEnd, pkpCap, pkpBuf, hpkp32, hpkpPadE, hpkpCap63, hpkpLe, hpkpBufNe, hpkpBufBnd⟩
  sep_rw [unpack_rustVecU8_nonempty m.Block (a.futPtr + 0x158#64) sd.aliceBaseKey ha0]
  sym_open_inv as ⟨bAl, hbndA⟩
  sep_rw [unpack_rustVecU8_nonempty m.Block (a.futPtr + 0x170#64) sd.pqRatchetState hpq0]
  sym_open_inv as ⟨bPq, hbndPq⟩
  have hreg_p := ptsToU32_regIds_eq (a.futPtr + 0x248#64) sd
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hreg_p ⊢
  sep_rw [hreg_p]
  refine reaches_with_sub bug06MdpAtom b06Win1ca8Atom 0x1ca8 0 hmdp hno_ven b06Win1ca8Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub1ca8 hven1ca8 => ?_
  have _ := hsub1ca8
  have _ := hven1ca8 b06Win1ca8Atom.id 0x2c; have _ := hven1ca8 b06Win1ca8Atom.id 0x38
  have _ := hven1ca8 b06Win1ca8Atom.id 0x4c; have _ := hven1ca8 b06Win1ca8Atom.id 0x78
  have _ := hven1ca8 b06Win1ca8Atom.id 0x84; have _ := hven1ca8 b06Win1ca8Atom.id 0x9c
  have _ := hven1ca8 b06Win1ca8Atom.id 0xb0; have _ := hven1ca8 b06Win1ca8Atom.id 0xbc
  have _ := hven1ca8 b06Win1ca8Atom.id 0xd0
  rw [regs_eq_of_fields r1ca8
    { r1ca8 with sp := spF, x19 := a.futPtr, x22 := 1#64,
                 x23 := BitVec.ofNat 64 sd.localIdentityPublic.length,
                 x24 := BitVec.ofNat 64 sd.rootKey.length,
                 x25 := rcOut, x27 := BitVec.ofNat 64 ppk.baseKey.length }
    (hsp := hr_sp) (h19 := hr_19) (h22 := hr_22) (h23 := hr_23) (h24 := hr_24)
    (h25 := hr_25) (h27 := hr_27)]
  sym_steps 5; sym_branch hcmn_pkp
  · exact False.elim (Bool.eq_false_iff.mp (ofNat64_add_one_ne_zero hpkpCap63) hcmn_pkp)
  have hpkpBuf_bnd' : pkpBuf.toNat + pkp.ciphertext.length ≤ 2 ^ 64 := by
    clear * - hpkpLe hpkpBufBnd; omega
  mdp_clone_nonempty_vec bug06MdpAtom.id b06Win1ca8Atom 0x1ca8 3 4 hplR hrt hpool hmem_ok
    pkp.ciphertext pkpBuf hpkp0 hpkp_bnd hpkpBuf_bnd' paP7 saP7 oPkp hoPkp_ne hoPkp_bnd
    hcs_spkp hcs_apkp hcs_mpkp
  let paP8 := paP7 - mallocPhysCost pkp.ciphertext.length
  let saP8 := saP7 - mallocSlotsCost pkp.ciphertext.length
  mdp_clone_nonempty_vec bug06MdpAtom.id b06Win1ca8Atom 0x1ca8 4 5 hplR hrt hpool hmem_ok
    sd.aliceBaseKey bAl ha0 ha_max hbndA paP8 saP8 oAlice hoAlice_ne hoAlice_bnd
    hcs_sal hcs_aal hcs_mal
  let paP9 := paP8 - mallocPhysCost sd.aliceBaseKey.length
  let saP9 := saP8 - mallocSlotsCost sd.aliceBaseKey.length
  mdp_clone_nonempty_vec bug06MdpAtom.id b06Win1ca8Atom 0x1ca8 2 4 hplR hrt hpool hmem_ok
    sd.pqRatchetState bPq hpq0 hpq_max hbndPq paP9 saP9 oPq hoPq_ne hoPq_bnd
    hcs_spq hcs_apq hcs_mpq
  sym_steps 1; sym_bind_regs r1d98
  have hsimd_1d98 : SimdV10To15Eq rb0 r1d98 :=
    mdp_simd_after_call (mdp_simd_after_call (mdp_simd_after_call (mdp_simd_after_call
      (mdp_simd_after_call (mdp_simd_after_call (mdp_simd_after_call (mdp_simd_after_call
        (mdp_simd_after_call hsimd_1ca8 hcs_spkp) hcs_apkp) hcs_mpkp)
        hcs_sal) hcs_aal) hcs_mal) hcs_spq) hcs_apq) hcs_mpq
  mdp_exit_to bug06MdpAtom.id ctx 0x1d98#64
  let paP10 := paP9 - mallocPhysCost sd.pqRatchetState.length
  let saP10 := saP9 - mallocSlotsCost sd.pqRatchetState.length
  refine reaches_apply_sub
    (repack_vec_nonempty m.Block (a.futPtr + 0x158#64) bAl oAlice ha0 (by omega) hoAlice_ne hoAlice_bnd)
    (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub
    (repack_vec_nonempty m.Block (a.futPtr + 0x170#64) bPq oPq hpq0 (by omega) hoPq_ne hoPq_bnd)
    (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub
    (repack_pkp_nonempty m.Block (a.futPtr + 0x220#64) pkp pkpPadEnd pkpCap pkpBuf
      ⟨hpkp32, hpkpPadE, hpkpCap63, hpkpLe, hpkpBufNe, hpkpBufBnd⟩ hpkp0)
    (by dsimp only [ptsToU64, ptsToU32]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  sep_rw [← hreg_p]
  have hp_c8 := ptsToU64_pair_eq (spF + 0xc8#64) o2 o1
  have hp_38 := ptsToU64_pair_eq (spF + 0x38#64) 1#64 (word64OfBytesLE scBs104 0)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp_c8 hp_38
  sep_rw [hp_c8, hp_38]
  mdp_split_uninit (spF + 0x9a0#64) [0x100, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8,
    8, 16, 16, 16, 16, 16, 16, 8, 8, 8, 4, 4, 8, 4, 4, 8, 8, 8, 4, 4, 4, 4, 8, 0x88]
  refine reaches_with_sub bug06MdpAtom b06Win1d98Atom 0x1d98 0 hmdp hno_ven b06Win1d98Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub1d98 _ => ?_
  have _ := hsub1d98
  sym_steps 63; sym_branch hne_ver
  · exact False.elim (mdp_ver_eq_elim hver_eq hne_ver)
  sym_bind_regs r1e98
  have hsimd_1e98 : SimdV10To15Eq rb0 r1e98 := simdV10To15Eq_upd hsimd_1d98
  mdp_exit_to bug06MdpAtom.id ctx 0x1e98#64
  rw [hcs_mpq.d8_eq, hcs_apq.d8_eq, hcs_spq.d8_eq, hcs_mal.d8_eq, hcs_aal.d8_eq, hcs_sal.d8_eq,
    zext128_trunc64]
  refine reaches_mat_uninit (spF + 0xbc4#64) 4 (by sep_frame; exact Entails.rfl) fun padPpkDst hpPpkDst => ?_
  refine reaches_mat_uninit (spF + 0xbe4#64) 4 (by sep_frame; exact Entails.rfl) fun padPkpDst hpPkpDst => ?_
  have hpack_ss := pack_cloned_ss_promoted (block := m.Block) (base := spF + 0xaa0#64)
    (o1 := o1) (o2 := o2) (o3 := o3) (oAlice := oAlice) (oPq := oPq) (rcOut := rcOut)
    (oPpk := oPpk) (oPkp := oPkp) (scBs := scBs104) (ppkPadOpt := ppkPadOpt)
    (padPpkDst := padPpkDst) (padPkpDst := padPkpDst) (sd := sd)
    (by clear * - hspF_bnd; bv_omega) hpPpkDst hpPkpDst hsc_eq hrc_eq hppk_eq hpkp_eq
    hppk0 (by omega) hoPpk_ne hoPpk_bnd hppkPadO hpkp0 (by omega) hoPkp_ne hoPkp_bnd
    hrcOut_ne hrcOut_al hrcOut_bnd
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_ss
  refine reaches_apply_sub hpack_ss
    (by dsimp only [Words96At, ptsToU128, ptsToU64, ptsToU32]
        simp only [BitVec.add_assoc, BitVec.reduceAdd, List.drop_drop, Nat.reduceAdd]
        sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (hpool.exit paP10 saP10) (by sep_frame; exact Entails.rfl) ?_
  mdp_forget [(spF + 8#64, 8), (spF + 0x10#64, 8), (spF + 0x18#64, 8), (spF + 0x20#64, 4),
    (spF + 0x24#64, 4), (spF + 0x28#64, 8), (spF + 0x30#64, 8), (spF + 0x38#64, 16),
    (spF + 0x48#64, 8), (spF + 0x54#64, 4), (spF + 0x80#64, 8), (spF + 0xa0#64, 4),
    (spF + 0xc0#64, 4), (spF + 0xc8#64, 16), (spF + 0x940#64, 32), (spF + 0x960#64, 32),
    (spF + 0x980#64, 32)]
  mdp_merge_uninit (spF + 8#64) [8, 8, 8, 4, 4, 8, 8, 16, 8, 4, 4]
  mdp_merge_uninit (spF + 0x940#64) [32, 32, 32, 0x100]
  exact Reaches.mono_pre (by sep_perm) (hcont r1e98 rfl rfl rfl hsimd_1e98)

private theorem b06_stage2_clone_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpArgs)
    {rb0 r1 : MachineRegs} {rem pa1 sa1 : Nat}
    {dqCt : Dfrac} {pm : PreKeySignalMessage} {innerAddrs : Option (List (BitVec 8))}
    {sd : ProtoSessionData} {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hmc_sym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hmc_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hmdp : ctx ⊢ CodeAtomLoaded bug06MdpAtom pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hpoolAll : SynOpkPool onExit pl ctx m bug06ChainCloneId)
    (ha : MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
    (hrem : 208 + m.mallocStackNeed ≤ rem)
    (hshape : PromotedCloneShape sd) (hcl_bnd : SessionStructureCloneBounded sd)
    (hver_eq : (if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion) =
      pm.message.messageVersion.zeroExtend 32)
    (hpa : SMALL_POOL_ENTRY_PHYS + amortizedSessionClonePhysCost sd ≤ pa1)
    (hsa : SMALL_POOL_ENTRY_SLOTS + amortizedSessionCloneSlotsCost sd ≤ sa1)
    (hr_sp : r1.sp = rb0.sp - 0xcf0#64) (hr_19 : r1.x19 = a.futPtr)
    (hr_26 : r1.x26 = a.pollSretPtr) (hr_10 : r1.x10 = a.remoteAddrPtr)
    (hr_25 : r1.x25 = a.ctPtr + 0xc8#64) (hr_24 : r1.x24.truncate 32 = 0#32)
    (hr_23 : r1.x23.truncate 32 = 2#32) (hr_11 : r1.x11 = (-2#64 : BitVec 64))
    (hsimd1 : SimdV10To15Eq rb0 r1)
    (hcont : ∀ (r2 : MachineRegs) (pa2 sa2 : Nat),
      r2.sp = rb0.sp - 0xcf0#64 → r2.x19 = a.futPtr →
      r2.x24 = (rb0.sp - 0xcf0#64) + 0x380#64 →
      SimdV10To15Eq rb0 r2 →
      pa1 - (SMALL_POOL_ENTRY_PHYS + amortizedSessionClonePhysCost sd) ≤ pa2 →
      sa1 - (SMALL_POOL_ENTRY_SLOTS + amortizedSessionCloneSlotsCost sd) ≤ sa2 →
      let spF := rb0.sp - 0xcf0#64
      Reaches onExit (pl.atomAddr bug06MdpAtom.id + 0x1e98#64)
        (ctx ∗ regsOwn r2 ∗ StackBelow spF rem ∗
          MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
          SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some sd) ∗
          ptsToUninit a.futPtr 0x70 ∗ ptsToUninit (a.futPtr + 0x250#64) 0x48 ∗
          ptsToU32 (a.futPtr + 0x298#64) .full 2#32 ∗
          ptsToUninit (a.futPtr + 0x29c#64) 0x24 ∗
          ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
          ptsToUninit spF 0x58 ∗ ptsToU64 (spF + 0x58#64) .full (a.futPtr + 0xf8#64) ∗
          ptsToU64 (spF + 0x60#64) .full (a.ctPtr + 0xc8#64) ∗
          ptsToU64 (spF + 0x68#64) .full a.remoteAddrPtr ∗
          ptsToU64 (spF + 0x70#64) .full (a.futPtr + 0xe0#64) ∗
          ptsToU64 (spF + 0x78#64) .full a.pollSretPtr ∗
          ptsToUninit (spF + 0x80#64) 0x18 ∗ ptsToU64 (spF + 0x98#64) .full a.localAddrPtr ∗
          ptsToUninit (spF + 0xa0#64) 0x10 ∗ ptsToU64 (spF + 0xb0#64) .full a.cxPtr ∗
          ptsToU64 (spF + 0xb8#64) .full a.ctPtr ∗ ptsToUninit (spF + 0xc0#64) 0x2f0 ∗
          ptsToU64 (spF + 0x3b0#64) .full a.remoteAddrPtr ∗ ptsToUninit (spF + 0x3b8#64) 4 ∗
          ptsToU8 (spF + 0x3bc#64) .full 3#8 ∗ ptsToUninit (spF + 0x3bd#64) 3 ∗
          ptsToU64 (spF + 0x3c0#64) .full (spF + 0x3bc#64) ∗
          ptsToU64 (spF + 0x3c8#64) .full a.ctPtr ∗
          ptsToU64 (spF + 0x3d0#64) .full (spF + 0x3b0#64) ∗
          ptsToU64 (spF + 0x3d8#64) .full 0#64 ∗ ptsToU64 (spF + 0x3e0#64) .full 8#64 ∗
          ptsToU64 (spF + 0x3e8#64) .full 0#64 ∗ ptsToUninit (spF + 0x3f0#64) 0x6b0 ∗
          SessionStructureOwn m.Block (spF + 0xaa0#64) .full sd ∗
          ptsToUninit (spF + 0xbf8#64) 0x88 ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          m.Heap pa2 sa2 ∗ Frame) post) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr bug06MdpAtom.id + 0x1874#64)
      (ctx ∗ regsOwn r1 ∗ StackBelow spF rem ∗
        MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some sd) ∗
        ptsToUninit a.futPtr 0x70 ∗ ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗
        ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
        ptsToUninit spF 0xb0 ∗ ptsToU64 (spF + 0xb0#64) .full a.cxPtr ∗
        ptsToUninit (spF + 0xb8#64) 0xbc8 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        m.Heap pa1 sa1 ∗ Frame) post := by
  intro spF
  rcases hpoolAll with ⟨PoolHeap, hpool⟩
  rcases hshape with ⟨hne1, hne2, hne3, hneA, hnePq, ⟨sc, hsc_eq⟩, ⟨rc, hrc_eq⟩,
    ⟨ppk, hppk_eq, hppk_ne⟩, ⟨pkp, hpkp_eq, hpkp_ne⟩⟩
  have h10 : sd.localIdentityPublic.length ≠ 0 := by simpa [List.length_eq_zero_iff] using hne1
  have h20 : sd.remoteIdentityPublic.length ≠ 0 := by simpa [List.length_eq_zero_iff] using hne2
  have h30 : sd.rootKey.length ≠ 0 := by simpa [List.length_eq_zero_iff] using hne3
  have ha0 : sd.aliceBaseKey.length ≠ 0 := by simpa [List.length_eq_zero_iff] using hneA
  have hpq0 : sd.pqRatchetState.length ≠ 0 := by simpa [List.length_eq_zero_iff] using hnePq
  have hppk0 : ppk.baseKey.length ≠ 0 := by simpa [List.length_eq_zero_iff] using hppk_ne
  have hpkp0 : pkp.ciphertext.length ≠ 0 := by simpa [List.length_eq_zero_iff] using hpkp_ne
  rcases hcl_bnd with ⟨hm1, hm2, hm3, hsc_bnd, hrc_max, hrc_all, hppk_bnd, hpkp_bnd, ha_max, hpq_max⟩
  rw [hsc_eq] at hsc_bnd; rw [hrc_eq] at hrc_max hrc_all
  rw [hppk_eq] at hppk_bnd; rw [hpkp_eq] at hpkp_bnd
  have hrc_bnd : ProtoChainCloneBounded rc := hrc_all rc (.head _)
  have hlt63 := max_malloc_req_lt_pow63
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; clear * - hsp0 hf_le; bv_omega
  have hspF_bnd : spF.toNat + 0xc80 ≤ 2 ^ 64 := by dsimp only [spF]; clear * - hf_le; bv_omega
  have hmem_ok : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq bs) :=
    fun dq bs => memcpy_uninit_of_code dq bs hmc_sym hmc_code
  let paP0 := pa1 - SMALL_POOL_ENTRY_PHYS
  let saP0 := sa1 - SMALL_POOL_ENTRY_SLOTS
  have ⟨hcost_phys, hcost_slots⟩ :=
    promoted_clone_costs h10 h20 h30 ha0 hpq0 hppk0 hpkp0 hsc_eq hrc_eq hppk_eq hpkp_eq
  rw [show pa1 = paP0 + SMALL_POOL_ENTRY_PHYS by clear * - hpa; dsimp only [paP0]; omega,
      show sa1 = saP0 + SMALL_POOL_ENTRY_SLOTS by clear * - hsa; dsimp only [saP0]; omega]
  refine reaches_apply_sub (hpool.enter paP0 saP0) (by sep_frame; exact Entails.rfl) ?_
  mdp_split_uninit (spF + 0xb8#64) [0x338, 0x890]
  refine reaches_apply_sub (unpack_sessionRecordRaw_some m.Block (a.futPtr + 0xe0#64) sd)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨hrec368⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (b06_stage2a_clone_head_ok m a PoolHeap hplR hno_ven hmc_sym hmc_code hmdp hrt hpool
      ha hsp0 hf_le hrem h10 h20 h30 hm1 hm2 hm3
      (by clear * - hpa hcost_phys; dsimp only [paP0]; omega)
      (by clear * - hsa hcost_slots; dsimp only [saP0]; omega)
      hr_sp hr_19 hr_26 hr_10 hr_25 hr_24 hr_23 hr_11 hsimd1
      fun r19c4 o1 o2 o3 hr19_sp hr19_19 hr19_21 hr19_23 hr19_24 hr19_27 hr19_28 hsimd_19c4 => ?_)
  dsimp only
  let paP3 := paP0 - mallocPhysCost sd.localIdentityPublic.length -
    mallocPhysCost sd.remoteIdentityPublic.length - mallocPhysCost sd.rootKey.length
  let saP3 := saP0 - mallocSlotsCost sd.localIdentityPublic.length -
    mallocSlotsCost sd.remoteIdentityPublic.length - mallocSlotsCost sd.rootKey.length
  dsimp only [SessionStructureOwn]; sym_open_inv as ⟨hss344⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  mdp_split_uninit spF [8, 8, 8, 8, 4, 4, 8, 8, 8, 8]
  mdp_split_uninit (spF + 0x50#64) [4, 4]
  mdp_split_uninit (spF + 0x80#64) [8, 0x10]
  mdp_split_uninit (spF + 0xa0#64) [4, 12]
  mdp_split_uninit (spF + 0x3f0#64) [104, 0x4e8, 32, 32, 32, 0x2e0]
  rw [hsc_eq, hrc_eq, hppk_eq]; dsimp only [OptProtoChainOwn]
  refine reaches_apply_sub (protoChain_peek_cap m.Block (a.futPtr + 0x188#64) sc)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨scCap, hscCap63⟩
  dsimp only [VecProtoChainOwn]
  sym_open_inv as ⟨rcSrcCap, rcSrcBuf, hrc24, hrcLe, hrcCap63, hrcCap104, hrcSrcNe, hrcSrcAl, hrcSrcBnd⟩
  have hrcSrcCapNe : rcSrcCap ≠ 0 := by simp at hrcLe; omega
  simp only [hrcSrcCapNe, List.length_singleton, ↓reduceIte]
  dsimp only [ProtoChainSliceOwn]; rw [sepConj_emp]
  sep_rw [unpack_ppk_nonempty m.Block (a.futPtr + 0x1f0#64) ppk hppk0]
  sym_open_inv as ⟨ppkPadOpt, ppkPadEnd, ppkCap, ppkBuf, hppk48, hppkPadE, hppkPadO,
    hppkCap63, hppkLe, hppkBufNe, hppkBufBnd⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_with_sub bug06MdpAtom b06Win19c4Atom 0x19c4 0 hmdp hno_ven b06Win19c4Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub19c4 hven19c4 => ?_
  have _ := hsub19c4
  have _ := hven19c4 b06Win19c4Atom.id 0x1c; have _ := hven19c4 b06Win19c4Atom.id 0x74
  have _ := hven19c4 b06Win19c4Atom.id 0x80; have _ := hven19c4 b06Win19c4Atom.id 0xb8
  have _ := hven19c4 b06Win19c4Atom.id 0x128; have _ := hven19c4 b06Win19c4Atom.id 0x134
  have _ := hven19c4 b06Win19c4Atom.id 0x148
  rw [regs_eq_of_fields r19c4
    { r19c4 with sp := spF, x19 := a.futPtr,
                 x21 := BitVec.ofNat 64 sd.remoteIdentityPublic.length,
                 x23 := BitVec.ofNat 64 sd.localIdentityPublic.length,
                 x24 := BitVec.ofNat 64 sd.rootKey.length,
                 x27 := spF + 0x380#64, x28 := sd.sessionVersion.zeroExtend 64 }
    (hsp := hr19_sp) (h19 := hr19_19) (h21 := hr19_21) (h23 := hr19_23)
    (h24 := hr19_24) (h27 := hr19_27) (h28 := hr19_28)]
  sym_steps 4; sym_branch hcmn_sc
  · exact False.elim (Bool.eq_false_iff.mp (ofNat64_add_one_ne_zero hscCap63) hcmn_sc)
  refine reaches_apply_sub (sepImp_mp_swap (ptsToU64 (a.futPtr + 0x188#64) .full (BitVec.ofNat 64 scCap))
      (ProtoChainOwn m.Block (a.futPtr + 0x188#64) .full sc))
    (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  sym_steps 2
  have h3f0_104 : (spF + 0x3f0#64).toNat + 104 ≤ 2 ^ 64 := by clear * - hspF_bnd; bv_omega
  have hsc_p : amortizedProtoChainClonePhys sc ≤ paP3 := by
    clear * - hpa hcost_phys; dsimp only [paP3, paP0]; omega
  have hsc_s : amortizedProtoChainCloneSlots sc ≤ saP3 := by
    clear * - hsa hcost_slots; dsimp only [saP3, saP0]; omega
  sym_call (liftSubAtomOk bug06MdpAtom.id b06Win19c4Atom 0x19c4
    (hpool.chain_clone_ok m.Block (spF + 0x3f0#64) (a.futPtr + 0x188#64) .full sc paP3 saP3))
  have hcs_sc := ‹CalleeSavedPreserved _ _›
  refine reaches_apply_sub
    (reloc_protoChain m.Block .full sc (spF + 0x3f0#64) (spF + 0xb30#64) (by clear * - hspF_bnd; bv_omega))
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨scBs104, hsc104⟩
  sep_rw [Entails.of_eq (reloc_sc_split_104 (spF + 0x3f0#64) hsc104),
    sc_wand_split_104 m.Block (spF + 0xb30#64) sc hsc104]
  dsimp only [Words96At]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps 21
  mdp_forget [(spF + 0x3f0#64, 8), (spF + 0x3f8#64, 16), (spF + 0x408#64, 16),
    (spF + 0x418#64, 16), (spF + 0x428#64, 16), (spF + 0x438#64, 16), (spF + 0x448#64, 16)]
  mdp_merge_uninit (spF + 0x3f0#64) [8, 16, 16, 16, 16, 16, 16]
  sym_call (liftSubSymOk bug06MdpAtom.id b06Win19c4Atom 0x19c4 (rust_no_alloc_shim_in_runtime_ctx hplR hrt))
  have hcs_src := ‹CalleeSavedPreserved _ _›
  sym_steps 2
  let paP4 := paP3 - amortizedProtoChainClonePhys sc
  let saP4 := saP3 - amortizedProtoChainCloneSlots sc
  have hrc1 : 1 ≤ (1#64 * 104#64 : BitVec 64).toNat := by decide
  have hrc2 : (1#64 * 104#64 : BitVec 64).toNat ≤ MAX_MALLOC_REQ := by decide
  have hrc3 : (BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)).toNat ≤ 16 := by decide
  have hrc4 : (BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)).toNat ≤ (1#64 * 104#64 : BitVec 64).toNat := by decide
  have hrc5 : mallocPhysCost (1#64 * 104#64 : BitVec 64).toNat ≤ paP4 := by
    change mallocPhysCost 104 ≤ paP4; clear * - hpa hcost_phys; dsimp only [paP4, paP3, paP0]; omega
  have hrc6 : mallocSlotsCost (1#64 * 104#64 : BitVec 64).toNat ≤ saP4 := by
    change mallocSlotsCost 104 ≤ saP4; clear * - hsa hcost_slots; dsimp only [saP4, saP3, saP0]; omega
  sym_call (liftSubSymOk bug06MdpAtom.id b06Win19c4Atom 0x19c4 (hpool.alloc_std_ok paP4 saP4))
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
    clear * - hpa hcost_phys; dsimp only [paP5, paP4, paP3, paP0]; omega
  have hrc_s : amortizedProtoChainCloneSlots rc ≤ saP5 := by
    clear * - hsa hcost_slots; dsimp only [saP5, saP4, saP3, saP0]; omega
  sym_call (liftSubAtomOk bug06MdpAtom.id b06Win19c4Atom 0x19c4
    (hpool.chain_clone_ok m.Block (spF + 0x3f0#64) rcSrcBuf .full rc paP5 saP5))
  have hcs_rc := ‹CalleeSavedPreserved _ _›
  refine reaches_apply_sub (reloc_protoChain m.Block .full rc (spF + 0x3f0#64) rcOut hrcOut_bnd)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨rcBs104, hrc104⟩
  sep_rw [ptsTo_eq_words104 (spF + 0x3f0#64) hrc104]
  dsimp only [Words104At, Words96At]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hp_400 := ptsToU128_pair_eq (spF + 0x400#64)
    (word128OfBytesLE ((rcBs104.take 96).drop 0x10) 0)
    (word128OfBytesLE ((rcBs104.take 96).drop 0x20) 0)
  have hp_420 := ptsToU128_pair_eq (spF + 0x420#64)
    (word128OfBytesLE ((rcBs104.take 96).drop 0x30) 0)
    (word128OfBytesLE ((rcBs104.take 96).drop 0x40) 0)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp_400 hp_420
  sep_rw [hp_400, hp_420]
  sym_steps 18; sym_branch hcmn_ppk
  · exact False.elim (Bool.eq_false_iff.mp (ofNat64_add_one_ne_zero hppkCap63) hcmn_ppk)
  refine reaches_apply_sub (pack_cloned_rc_104 m.Block rcOut rc hrc104)
    (by dsimp only [ptsToU128, ptsToU64]; sep_frame; exact Entails.rfl) ?_
  mdp_forget [(spF + 0x3f0#64, 16), (spF + 0x400#64, 32), (spF + 0x420#64, 32),
    (spF + 0x440#64, 16), (spF + 0x450#64, 8)]
  mdp_merge_uninit (spF + 0x3f0#64) [16, 32, 32, 16, 8]
  let paP6 := paP5 - amortizedProtoChainClonePhys rc
  let saP6 := saP5 - amortizedProtoChainCloneSlots rc
  have hppk_p : mallocPhysCost ppk.baseKey.length ≤ paP6 := by
    clear * - hpa hcost_phys; dsimp only [paP6, paP5, paP4, paP3, paP0]; omega
  have hppk_s : mallocSlotsCost ppk.baseKey.length ≤ saP6 := by
    clear * - hsa hcost_slots; dsimp only [saP6, saP5, saP4, saP3, saP0]; omega
  have hppkBuf_bnd' : ppkBuf.toNat + ppk.baseKey.length ≤ 2 ^ 64 := by
    clear * - hppkLe hppkBufBnd; omega
  mdp_clone_nonempty_vec bug06MdpAtom.id b06Win19c4Atom 0x19c4 6 4 hplR hrt hpool hmem_ok
    ppk.baseKey ppkBuf hppk0 hppk_bnd hppkBuf_bnd' paP6 saP6 oPpk hoPpk_ne hoPpk_bnd
    hcs_sppk hcs_appk hcs_mppk
  sym_steps 1; sym_bind_regs r1ca8
  have hsimd_1ca8 : SimdV10To15Eq rb0 r1ca8 :=
    mdp_simd_after_call (mdp_simd_after_call (mdp_simd_after_call (mdp_simd_after_call
      (mdp_simd_after_call (mdp_simd_after_call (mdp_simd_after_call hsimd_19c4 hcs_sc) hcs_src) hcs_arc)
      hcs_rc) hcs_sppk) hcs_appk) hcs_mppk
  mdp_exit_to bug06MdpAtom.id ctx 0x1ca8#64
  refine reaches_forget_at (spF + 0x38#64) 8 ?_
  have hrc_r := repack_rc_singleton m.Block (a.futPtr + 0x140#64) rcSrcBuf rcSrcCap rc
    hrc24 (by simp at hrcLe; omega) hrcCap63 hrcCap104 hrcSrcNe hrcSrcAl hrcSrcBnd
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hrc_r
  refine reaches_apply_sub hrc_r
    (by dsimp only [ptsToU64]; simp only [Nat.mul_one]; sep_frame; exact Entails.rfl) ?_
  rw [hpkp_eq]
  refine Reaches.mono_pre
    (by dsimp only [Words96At, ptsToU128, ptsToU64, ptsToU32]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
    (b06_stage2b_clone_tail_ok m a PoolHeap hplR hno_ven hmc_sym hmc_code hmdp hrt hpool
      hsp0 hf_le hrem hsc_eq hrc_eq hppk_eq hpkp_eq ha0 hpq0 hppk0 hpkp0
      hppk_bnd hpkp_bnd ha_max hpq_max hppkPadO hoPpk_ne hoPpk_bnd hrcOut_ne (by omega) hrcOut_bnd
      hver_eq (by clear * - hpa hcost_phys; dsimp only [paP6, paP5, paP4, paP3, paP0]; omega)
      (by clear * - hsa hcost_slots; dsimp only [saP6, saP5, saP4, saP3, saP0]; omega)
      rfl rfl rfl rfl rfl rfl rfl hsimd_1ca8 fun r1e98 hr2_sp hr2_19 hr2_24 hsimd_1e98 => ?_)
  dsimp only
  refine reaches_apply_sub
    (repack_ppk_nonempty m.Block (a.futPtr + 0x1f0#64) ppk ppkPadOpt ppkPadEnd ppkCap ppkBuf
      ⟨hppk48, hppkPadE, hppkPadO, hppkCap63, hppkLe, hppkBufNe, hppkBufBnd⟩ hppk0)
    (by dsimp only [ptsToU64, ptsToU32]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  have hrec_r := repack_promoted_sessionRecordRaw m.Block (a.futPtr + 0xe0#64) sd sc rc ppk pkp
    hrec368 (by rw [show (a.futPtr + 0xe0#64) + 0x18#64 = a.futPtr + 0xf8#64 by bv_omega]; exact hss344)
    hsc_eq hrc_eq hppk_eq hpkp_eq
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hrec_r
  refine reaches_apply_sub hrec_r (by sep_frame; exact Entails.rfl) ?_
  mdp_merge_uninit spF [8, 0x50]
  mdp_merge_uninit (spF + 0x80#64) [8, 0x10]
  mdp_merge_uninit (spF + 0xa0#64) [4, 12]
  mdp_merge_uninit (spF + 0xc0#64) [4, 4, 16, 0x2d8]
  mdp_merge_uninit (spF + 0x3f0#64) [104, 0x4e8, 0x160]
  let pa7 := paP6 - mallocPhysCost ppk.baseKey.length - mallocPhysCost pkp.ciphertext.length -
    mallocPhysCost sd.aliceBaseKey.length - mallocPhysCost sd.pqRatchetState.length
  let sa7 := saP6 - mallocSlotsCost ppk.baseKey.length - mallocSlotsCost pkp.ciphertext.length -
    mallocSlotsCost sd.aliceBaseKey.length - mallocSlotsCost sd.pqRatchetState.length
  exact Reaches.mono_pre
    (Entails.trans
      (by dsimp only [spF, pa7, sa7, MdpArgsBlock, ptsToU64, ptsToU32, ptsToU8]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
      (sepConj_elim_left _ _))
    (hcont r1e98 pa7 sa7 hr2_sp hr2_19 hr2_24 hsimd_1e98
      (by clear * - hcost_phys; dsimp only [pa7, paP6, paP5, paP4, paP3, paP0]; omega)
      (by clear * - hcost_slots; dsimp only [sa7, saP6, saP5, saP4, saP3, saP0]; omega))

/-! ## 4. Stage 3: `try_decrypt_with_state`, `save_identity`, `store_session`, & Exit (`+0x1e98 -> ret`) -/

private theorem b06_ret_37b8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpArgs)
    {rb0 rb : MachineRegs} {rem : Nat} {pt vecBs24 tail16 : List (BitVec 8)}
    {Frame Out : SepProp}
    (hmdp : ctx ⊢ CodeAtomLoaded bug06MdpAtom pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (ha : MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
    (hvec24 : vecBs24.length = 24) (ht16 : tail16.length = 16)
    (hsp : rb.sp = rb0.sp - 0xcf0#64) (hx19 : rb.x19 = a.futPtr)
    (hw21 : rb.x21.truncate 32 = word32OfBytesLE vecBs24 0)
    (hx22 : rb.x22 = resultOkNeg2Word) (hx26 : rb.x26 = a.pollSretPtr)
    (hx28 : rb.x28 = (rb0.sp - 0xcf0#64) + 0x220#64) (hsimd : SimdV10To15Eq rb0 rb)
    (hwand : (PollReadyVecResultOwn m.Block a.pollSretPtr (some pt) ∗ MdpFutDone a) ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr bug06MdpAtom.id + 0x37b8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
        ptsToUninit a.futPtr 0x2c0 ∗ ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
        ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗ ptsToUninit spF 0x380 ∗
        ptsToU128 (spF + 0x380#64) .full (word128OfBytesLE (vecBs24.drop 4) 0) ∗
        ptsToU32 (spF + 0x390#64) .full (word32OfBytesLE (vecBs24.drop 20) 0) ∗
        ptsTo (spF + 0x394#64) .full tail16 ∗ ptsToUninit (spF + 0x3a4#64) 0x8dc ∗
        MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
        (ptsTo (a.pollSretPtr + 8#64) .full vecBs24 -∗
          RustVecU8Own m.Block (a.pollSretPtr + 8#64) .full pt) ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 3312) ∗ Out) := by
  intro spF
  rcases ha with ⟨_, hsret_al, hsret_48, _, _, hfut_bnd, _⟩
  have hsp_bnd : spF.toNat + 0xc80 ≤ 2 ^ 64 := by dsimp only [spF]; clear * - hf_le; bv_omega
  let tail40 := vecBs24 ++ tail16
  have ht40 : tail40.length = 40 := by simp [tail40, hvec24, ht16]
  have ⟨_, hw4_eq, hw20_eq⟩ := tail40_words hvec24 ht16
  have ht16_u128 : ptsTo (spF + 0x394#64) .full tail16 =
      ptsToU128 (spF + 0x394#64) .full (word128OfBytesLE (tail40.drop 24) 0) := by
    have hd24 : tail40.drop 24 = tail16 := by simp [tail40, hvec24]
    dsimp only [ptsToU128]; rw [hd24, leBytes128_word128_exact ht16]
  have hrepack36 := repack_tail36_3558 (spF + 0x380#64) ht40
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hrepack36
  rw [hw4_eq, hw20_eq]; sep_rw [ht16_u128, hrepack36]
  refine reaches_with_sub bug06MdpAtom b06Win37b8Atom 0x37b8 0 hmdp hno_ven b06Win37b8Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub _ => ?_
  have _ := hsub; have _ := hsret_al; have _ := hsp0
  rw [regs_eq_of_fields rb
    { rb with sp := spF, x19 := a.futPtr, x22 := resultOkNeg2Word,
              x26 := a.pollSretPtr, x28 := spF + 0x220#64 }
    (hsp := hsp) (h19 := hx19) (h22 := hx22) (h26 := hx26) (h28 := hx28)]
  dsimp only [spF, MdpSavedRegs]
  rw [← ptsToU128_pair_eq,
    show ((rb0.sp - 0xcf0#64) + 0x380#64) + 16#64 = (rb0.sp - 0xcf0#64) + 0x390#64 by bv_omega]
  sym_steps 17
  mdp_forget [((rb0.sp - 0xcf0#64) + 0x380#64, 16), ((rb0.sp - 0xcf0#64) + 0x390#64, 16),
    ((rb0.sp - 0xcf0#64) + 0x3a0#64, 4)]
  mdp_merge_uninit (rb0.sp - 0xcf0#64) [0x380, 16, 16, 4, 0x8dc]
  refine mdp_free_stack 3312 0xc80 rfl (by decide) hf_le
    (by dsimp only [MdpSavedRegs]; sep_frame; exact Entails.rfl) ?_
  sym_steps 1; sym_bind_regs rbFin
  have hcs : CalleeSavedPreserved rb0 rbFin := by
    rcases hsimd with ⟨e10, e11, e12, e13, e14, e15⟩
    exact { x19_eq := by simp [rbFin], x20_eq := by simp [rbFin], x21_eq := by simp [rbFin],
            x22_eq := by simp [rbFin], x23_eq := by simp [rbFin], x24_eq := by simp [rbFin],
            x25_eq := by simp [rbFin], x26_eq := by simp [rbFin], x27_eq := by simp [rbFin],
            x28_eq := by simp [rbFin], x29_eq := by simp [rbFin], sp_eq := by dsimp only [rbFin],
            d8_eq := by simp [rbFin], d9_eq := by simp [rbFin],
            d10_eq := e10, d11_eq := e11, d12_eq := e12, d13_eq := e13, d14_eq := e14, d15_eq := e15 }
  have hx30_fin : word64OfBytesLE (AtomSep.Pure.readSlice (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) 0 16) 8 = rb0.x30 := by
    rw [readSlice16_leBytes64_pair, word64_leBytes64_pair_8]
  try rw [hx30_fin]
  exact Reaches.mono_pre
    (by dsimp only [tail40, MdpFutDone, ptsToU64, ptsToU32, ptsToU128, ptsToU8]
        simp only [BitVec.add_assoc, BitVec.reduceAdd,
          show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)) = 1#8 from rfl]
        sep_frame; exact Entails.rfl)
    (mdp_ret_finish_ok (m := m) (a := a) (rb0 := rb0) (rb := { rb with x22 := rb.x21 })
      (rbFin := rbFin) (rem := rem) (frameSize := 3312) (pt := pt) (vecBs24 := vecBs24)
      (tail16 := tail16) (Frame := Frame) (Out := Out) hsret_48 hvec24 ht16 hw21 hcs hwand)

/-- Stage 3a (`+0x1e98 -> +0x03f4`): `try_decrypt_with_state` = `.ok (pt, sd'')`,
`set_session_state`, and `save_identity` + poll + drop. -/
private theorem b06_stage3a_try_and_save_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpArgs)
    {abortPre Frame : SepProp} {post : BitVec 64 → SepProp}
    (pext : CliExtProtocol onExit pl ctx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps abortPre)
    (sdeps : CliExtStoresSpqr onExit pl ctx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps cliStoresSpqrOps abortPre)
    (hmdp : ctx ⊢ CodeAtomLoaded bug06MdpAtom pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hplR : RuntimePlacement pl) (hm : ctx ⊢ m.Ctx)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hmc_sym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hmc_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (htry_dec : ∀ sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
      sd sm smAddrs msgType sessType sN sD rN rD tape pa sa,
      AbiCallOk onExit (pl.atomAddr bug06TryDecryptId) ctx
        (tryDecryptWithStateSpec m realCrypto.F realPqxdhPrims.K synOpkProtocolOps abortPre
          sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
          sd sm smAddrs msgType sessType sN sD rN rD tape pa sa))
    {rb0 r2 : MachineRegs} {rem pa2 sa2 : Nat} {nextPtr : BitVec 64}
    {dqCt dqR dqL dqFs dqTape : Dfrac} {entries : FsPath → Option FsEntry}
    {pm : PreKeySignalMessage} {innerAddrs : Option (List (BitVec 8))}
    {rName lName : List (BitVec 8)} {rDev lDev : BitVec 8}
    {chIdPeers : DirChanges} {tape : List (BitVec 8)}
    {sd sd'' : ProtoSessionData} {pt : List (BitVec 8)}
    (ha : MdpArgsValid a) (hid80 : a.identityStorePtr.toNat + 80 ≤ 2 ^ 64)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
    (hrem : 512 + tryDecryptStackNeed m synOpkProtocolOps + synOpkProtocolOps.callStack +
      cliStoresSpqrOps.pollStack + m.mallocStackNeed + m.freeStackNeed ≤ rem)
    (hrn : rName.length ≤ 8180) (hsm_addrs : innerAddrs = pm.message.addresses)
    (htry_bnd : TryDecryptWithStateBounded realCrypto.F realPqxdhPrims.K
      synOpkProtocolOps sd pm.message rName lName tape)
    (htry_ok : evalTryDecryptWithState realCrypto.F realPqxdhPrims.K synOpkProtocolOps
      sd pm.message .preKey rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32) tape = .ok (pt, sd''))
    (hch_peers : chIdPeers.length ≤ 64) (hv_peers : DirValidRead entries identitiesDirBytes chIdPeers rName)
    (hpeer_some : (evalPeerIdentity entries chIdPeers rName).isSome = true)
    (hpa2 : tryDecryptPhysCost synOpkProtocolOps pm.message.ciphertext.length +
      synOpkProtocolOps.callPhys + mallocPhysCost 32 + cliStoresSpqrOps.pollPhys ≤ pa2)
    (hsa2 : tryDecryptSlotsCost synOpkProtocolOps pm.message.ciphertext.length +
      synOpkProtocolOps.callSlots + mallocSlotsCost 32 + cliStoresSpqrOps.pollSlots ≤ sa2)
    (hsp : r2.sp = rb0.sp - 0xcf0#64) (hx19 : r2.x19 = a.futPtr)
    (hx24 : r2.x24 = (rb0.sp - 0xcf0#64) + 0x380#64) (hsimd : SimdV10To15Eq rb0 r2)
    (hcont : ∀ (r03f4 : MachineRegs) (pa4 sa4 : Nat) (np' : BitVec 64) (tp' : List (BitVec 8)),
      r03f4.sp = rb0.sp - 0xcf0#64 → r03f4.x19 = a.futPtr →
      r03f4.x24 = (rb0.sp - 0xcf0#64) + 0x380#64 → r03f4.x25 = a.cxPtr →
      r03f4.x26 = a.pollSretPtr → r03f4.x28 = (rb0.sp - 0xcf0#64) + 0x220#64 →
      SimdV10To15Eq rb0 r03f4 →
      pa2 - (tryDecryptPhysCost synOpkProtocolOps pm.message.ciphertext.length +
        synOpkProtocolOps.callPhys + mallocPhysCost 32 + cliStoresSpqrOps.pollPhys) ≤ pa4 →
      sa2 - (tryDecryptSlotsCost synOpkProtocolOps pm.message.ciphertext.length +
        synOpkProtocolOps.callSlots + mallocSlotsCost 32 + cliStoresSpqrOps.pollSlots) ≤ sa4 →
      let spF := rb0.sp - 0xcf0#64
      Reaches onExit (pl.atomAddr bug06MdpAtom.id + 0x03f4#64)
        (ctx ∗ regsOwn r03f4 ∗ StackBelow spF rem ∗
          MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
          SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some sd'') ∗
          ptsToUninit a.futPtr 0x70 ∗ ptsToUninit (a.futPtr + 0x250#64) 0x30 ∗
          RustVecU8Own m.Block (a.futPtr + 0x280#64) .full pt ∗
          ptsToUninit (a.futPtr + 0x298#64) 0x28 ∗
          ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
          ptsToUninit spF 0xc80 ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
          CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
          DirOwn m.Block (a.identityStorePtr + 40#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full
            (dirUpsert chIdPeers rName pm.identityKey.publicKey.serialize) ∗
          CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗
          openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa4 sa4 ∗ Frame) post) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr bug06MdpAtom.id + 0x1e98#64)
      (ctx ∗ regsOwn r2 ∗ StackBelow spF rem ∗
        MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some sd) ∗
        ptsToUninit a.futPtr 0x70 ∗ ptsToUninit (a.futPtr + 0x250#64) 0x48 ∗
        ptsToU32 (a.futPtr + 0x298#64) .full 2#32 ∗ ptsToUninit (a.futPtr + 0x29c#64) 0x24 ∗
        ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
        ptsToUninit spF 0x58 ∗ ptsToU64 (spF + 0x58#64) .full (a.futPtr + 0xf8#64) ∗
        ptsToU64 (spF + 0x60#64) .full (a.ctPtr + 0xc8#64) ∗
        ptsToU64 (spF + 0x68#64) .full a.remoteAddrPtr ∗
        ptsToU64 (spF + 0x70#64) .full (a.futPtr + 0xe0#64) ∗
        ptsToU64 (spF + 0x78#64) .full a.pollSretPtr ∗
        ptsToUninit (spF + 0x80#64) 0x18 ∗ ptsToU64 (spF + 0x98#64) .full a.localAddrPtr ∗
        ptsToUninit (spF + 0xa0#64) 0x10 ∗ ptsToU64 (spF + 0xb0#64) .full a.cxPtr ∗
        ptsToU64 (spF + 0xb8#64) .full a.ctPtr ∗ ptsToUninit (spF + 0xc0#64) 0x2f0 ∗
        ptsToU64 (spF + 0x3b0#64) .full a.remoteAddrPtr ∗ ptsToUninit (spF + 0x3b8#64) 4 ∗
        ptsToU8 (spF + 0x3bc#64) .full 3#8 ∗ ptsToUninit (spF + 0x3bd#64) 3 ∗
        ptsToU64 (spF + 0x3c0#64) .full (spF + 0x3bc#64) ∗
        ptsToU64 (spF + 0x3c8#64) .full a.ctPtr ∗
        ptsToU64 (spF + 0x3d0#64) .full (spF + 0x3b0#64) ∗
        ptsToU64 (spF + 0x3d8#64) .full 0#64 ∗ ptsToU64 (spF + 0x3e0#64) .full 8#64 ∗
        ptsToU64 (spF + 0x3e8#64) .full 0#64 ∗ ptsToUninit (spF + 0x3f0#64) 0x6b0 ∗
        SessionStructureOwn m.Block (spF + 0xaa0#64) .full sd ∗
        ptsToUninit (spF + 0xbf8#64) 0x88 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
        CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
        DirOwn m.Block (a.identityStorePtr + 40#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa2 sa2 ∗ Frame) post := by
  intro spF
  rcases ha with ⟨_, _, _, _, _, hf3, _, _, _, hct_nz, hct_al, hct_248,
    hrem_nz, hrem_al, hloc_nz, hloc_al, _⟩
  have hsp_bnd : spF.toNat + 0xc80 ≤ 2 ^ 64 := by dsimp only [spF]; clear * - hf_le; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; clear * - hsp0 hf_le; bv_omega
  have h280_nz : spF + 0x280#64 ≠ 0#64 := by clear * - hsp_bnd; bv_omega
  have h280_al : (spF + 0x280#64).toNat % 8 = 0 := by clear * - hspF_al hsp_bnd; bv_omega
  have h280_48 : (spF + 0x280#64).toNat + 48 ≤ 2 ^ 64 := by clear * - hsp_bnd; bv_omega
  have haa0_nz : spF + 0xaa0#64 ≠ 0#64 := by clear * - hsp_bnd; bv_omega
  have haa0_al : (spF + 0xaa0#64).toNat % 8 = 0 := by clear * - hspF_al hsp_bnd; bv_omega
  have h3f0_al : (spF + 0x3f0#64).toNat % 8 = 0 := by clear * - hspF_al hsp_bnd; bv_omega
  have h3f0_48 : (spF + 0x3f0#64).toNat + 48 ≤ 2 ^ 64 := by clear * - hsp_bnd; bv_omega
  have hmem_ok : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq bs) :=
    fun dq bs => memcpy_uninit_of_code dq bs hmc_sym hmc_code
  have hdealloc_ok := fun ptr req pa' sa' =>
    dealloc_no_refund_in_rt_ctx m ptr req pa' sa' hplR sdeps.runtimeCtx hm
  -- 1. `try_decrypt_with_state` (`b06Win1d98Atom` at `localOff = 0x100`)
  sep_rw [cliAddressOwn_to_protocolAddressOwn m.Block a.remoteAddrPtr dqR rName rDev]
  sym_open_inv as ⟨rDev32, hr32⟩
  sep_rw [cliAddressOwn_to_protocolAddressOwn m.Block a.localAddrPtr dqL lName lDev]
  sym_open_inv as ⟨lDev32, hl32⟩
  dsimp only [PreKeySignalMessageOwn]; sym_open_inv as ⟨pad7Pm, _, hpad7Pm⟩
  mdp_split_uninit (spF + 0xc0#64) [0x1c0, 48, 0x100]
  have heval_eq := evalTryDecryptWithState_dev32_eq realCrypto.F realPqxdhPrims.K synOpkProtocolOps
    sd pm.message .preKey rName rDev32 rDev lName lDev32 lDev tape hr32 hl32
  refine mdp_with_maxLog bug06MdpAtom.id b06Win1d98Atom 0x1d98 hlog (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_sub bug06MdpAtom b06Win1d98Atom 0x1d98 0x100 hmdp hno_ven b06Win1d98Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub1e98 hven1e98 => ?_
  have _ := hsub1e98; have _ := hven1e98 b06Win1d98Atom.id 0x11c
  rw [regs_eq_of_fields r2 { r2 with sp := spF, x19 := a.futPtr, x24 := spF + 0x380#64 }
    (hsp := hsp) (h19 := hx19) (h24 := hx24)]
  sym_steps 7
  have hcall_try := htry_dec (spF + 0x280#64) (spF + 0xaa0#64) a.remoteAddrPtr a.localAddrPtr
    a.ctPtr nextPtr dqR dqL dqCt dqTape sd pm.message innerAddrs .preKey 0#64 rName rDev32
    lName lDev32 tape pa2 sa2
  dsimp only [tryDecryptWithStateSpec] at hcall_try
  rw [heval_eq, htry_ok] at hcall_try
  simp only [LibsignalBinary.Proofs.Cli.HrmSpecs.HrmEval.isPanic, Bool.false_eq_true, ↓reduceIte] at hcall_try
  have htry_stack : tryDecryptStackNeed m synOpkProtocolOps ≤ rem := by clear * - hrem; omega
  have htry_phys : tryDecryptPhysCost synOpkProtocolOps pm.message.ciphertext.length ≤ pa2 := by
    clear * - hpa2; omega
  have htry_slots : tryDecryptSlotsCost synOpkProtocolOps pm.message.ciphertext.length ≤ sa2 := by
    clear * - hsa2; omega
  sym_call (liftSubAtomOk bug06MdpAtom.id b06Win1d98Atom 0x1d98 hcall_try)
  have hcsTry := ‹CalleeSavedPreserved _ _›
  sym_open_inv as ⟨pa3, sa3, np', tp', hpa3, hsa3⟩
  refine reaches_apply_sub (repack_pksm_addrs hct_248 hpad7Pm hr32 hl32)
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [PollReadyVecResultOwn, resultOkNeg2Word]
  rw [show (spF + 0x280#64) + 8#64 = spF + 0x288#64 by bv_omega,
      show (spF + 0x280#64) + 32#64 = spF + 0x2a0#64 by bv_omega]
  sym_open_inv as ⟨tail16Ok, _, htail16Ok⟩
  sym_steps 10; sym_bind_regs r1fc4
  have hsimd_1fc4 : SimdV10To15Eq rb0 r1fc4 := mdp_simd_after_call hsimd hcsTry
  mdp_exit_to bug06MdpAtom.id ctx 0x1fc4#64
  -- 2. `memcpy 344` + `set_session_state` (`b06Win1fc4Atom`)
  mdp_split_uninit (spF + 0x3f0#64) [344, 0x558]
  sep_rw [(relocAt_of_relocHead (relocHead_sessionStructure m.Block sd''))
    (spF + 0xaa0#64) (spF + 0x3f0#64) (by clear * - hsp_bnd; bv_omega)]
  sym_open_inv as ⟨ssBs344, hss344⟩
  refine reaches_with_sub bug06MdpAtom b06Win1fc4Atom 0x1fc4 0 hmdp hno_ven b06Win1fc4Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub1fc4 hven1fc4 => ?_
  have _ := hsub1fc4; have _ := hven1fc4 b06Win1fc4Atom.id 0xc; have _ := hven1fc4 b06Win1fc4Atom.id 0x18
  sym_steps 3
  have hmc344_len : ssBs344.length = (BitVec.zeroExtend 64 (BitVec.truncate 32 344#64)).toNat := hss344
  have hmc344_dst : (spF + 0x3f0#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 344#64)).toNat ≤ 2 ^ 64 := by
    clear * - hsp_bnd; bv_omega
  have hmc344_src : (spF + 0xaa0#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 344#64)).toNat ≤ 2 ^ 64 := by
    clear * - hsp_bnd; bv_omega
  sym_call (liftSubSymOk bug06MdpAtom.id b06Win1fc4Atom 0x1fc4 (hmem_ok .full ssBs344))
  have hcsMc := ‹CalleeSavedPreserved _ _›
  refine reaches_apply_sub
    (sepImp_mp_swap (ptsTo (spF + 0x3f0#64) .full ssBs344)
      (SessionStructureOwn m.Block (spF + 0x3f0#64) .full sd''))
    (by sep_frame; exact Entails.rfl) ?_
  sym_steps 2
  have hset_stack : synOpkProtocolOps.callStack ≤ rem := by clear * - hrem; omega
  have hset_phys : synOpkProtocolOps.callPhys ≤ pa3 := by clear * - hpa2 hpa3; omega
  have hset_slots : synOpkProtocolOps.callSlots ≤ sa3 := by clear * - hsa2 hsa3; omega
  sym_call (liftSubSymOk bug06MdpAtom.id b06Win1fc4Atom 0x1fc4
    (pext.session_record_set_state_ok trivial (a.futPtr + 0xe0#64) (spF + 0x3f0#64) [] (some sd) sd'' pa3 sa3))
  have hcsSet := ‹CalleeSavedPreserved _ _›
  sym_steps 2; sym_bind_regs r36ac
  have hsimd_36ac : SimdV10To15Eq rb0 r36ac :=
    mdp_simd_after_call (mdp_simd_after_call hsimd_1fc4 hcsMc) hcsSet
  mdp_exit_to bug06MdpAtom.id ctx 0x36ac#64
  -- 3. Relocate `pt` to `a.futPtr + 0x280`, call `save_identity` (`b06Win36acAtom`)
  sep_rw [reloc_vecU8 m.Block .full pt (spF + 0x288#64) (a.futPtr + 0x280#64) (by clear * - hf3; bv_omega)]
  sym_open_inv as ⟨vecBs24, hvec24⟩
  mdp_split_uninit (a.futPtr + 0x250#64) [0x30, 4, 16, 4]
  mdp_split_uninit (a.futPtr + 0x2c1#64) [7, 8, 8, 0x500]
  mdp_split_uninit (spF + 0xc0#64) [0x1a0, 16, 4, 12]
  sep_rw [split_vec24_4_16_4 (spF + 0x288#64) hvec24]
  dsimp only [MdpArgsBlock]
  have hp_98 := ptsToU64_pair_eq (a.futPtr + 0x98#64) a.identityStorePtr (pl.atomAddr identityStoreVtAtom.id)
  have hp_60 := ptsToU64_pair_eq (spF + 0x60#64) (a.ctPtr + 0xc8#64) a.remoteAddrPtr
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp_98 hp_60 ⊢
  sep_rw [hp_98, hp_60]
  refine reaches_pers_extract (mdp_vt_save_id hvt) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_sub bug06MdpAtom b06Win36acAtom 0x36ac 0 hmdp hno_ven b06Win36acAtom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub36ac _ => ?_
  have _ := hsub36ac
  sym_steps 21; sym_step; sym_bind_regs rCallS
  have hsimdCS : SimdV10To15Eq rb0 rCallS := simdV10To15Eq_upd hsimd_36ac
  refine reaches_blr_call (rb := rCallS) (cap := rem)
    (nextPc := (shiftAtomPl pl bug06MdpAtom.id b06Win36acAtom.id 0x36ac).atomAddr b06Win36acAtom.id + 0x84#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (sdeps.save_identity_ok a.identityStorePtr a.remoteAddrPtr (a.ctPtr + 0xc8#64) pa3 sa3))
    hspF_al rfl (by dsimp [saveIdentitySpec, boxed32Ptr3TraitSpec]; clear * - hrem; omega)
    (by dsimp only [saveIdentitySpec, boxed32Ptr3TraitSpec]
        rw [pure_eq_emp ⟨rfl, rfl, rfl, by clear * - hpa2 hpa3; omega, by clear * - hsa2 hsa3; omega⟩,
          emp_sepConj]
        sep_frame; exact Entails.rfl) fun rS1 hcsS1 => ?_
  dsimp only [saveIdentitySpec, boxed32Ptr3TraitSpec]; sym_open_inv as ⟨hvt_s1⟩
  have hsimdS1 : SimdV10To15Eq rb0 rS1 := simdV10To15Eq_step hsimdCS hcsS1
  rw [regs_eq_of_fields rS1
    { rS1 with sp := spF, x1 := pl.atomAddr saveIdentityFutVtAtom.id, x19 := a.futPtr,
               x24 := spF + 0x380#64, x25 := a.cxPtr, x26 := a.pollSretPtr, x28 := spF + 0x220#64 }
    (hsp := hcsS1.sp_eq) (h1 := hvt_s1) (h19 := hcsS1.x19_eq) (h24 := hcsS1.x24_eq)
    (h25 := hcsS1.x25_eq) (h26 := hcsS1.x26_eq) (h28 := hcsS1.x28_eq)]
  sym_steps 3; sym_bind_regs r0060
  have hsimd0060 : SimdV10To15Eq rb0 r0060 := simdV10To15Eq_upd hsimdS1
  mdp_exit_to bug06MdpAtom.id ctx 0x0060#64
  sep_rw [← hp_98, ← hp_60]
  have hpack_pt :
      (ptsToU32 (a.futPtr + 0x280#64) .full (word32OfBytesLE vecBs24 0) ∗
        ptsToU128 (a.futPtr + 0x284#64) .full (word128OfBytesLE (vecBs24.drop 4) 0) ∗
        ptsToU32 (a.futPtr + 0x294#64) .full (word32OfBytesLE (vecBs24.drop 20) 0) ∗
        (ptsTo (a.futPtr + 0x280#64) .full vecBs24 -∗ RustVecU8Own m.Block (a.futPtr + 0x280#64) .full pt)) ⊢
      RustVecU8Own m.Block (a.futPtr + 0x280#64) .full pt := by
    have heq := (split_vec24_4_16_4 (a.futPtr + 0x280#64) hvec24).symm
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at heq
    exact Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ (Entails.of_eq heq)) (sepImp_mp_swap _ _))
  refine reaches_apply_sub hpack_pt (by dsimp only [ptsToU32, ptsToU128]; sep_frame; exact Entails.rfl) ?_
  mdp_forget_u64s (spF + 0x58#64) [_, _, _, _, _]
  mdp_forget_u64s (spF + 0x3c0#64) [_, _, _, _, _, _]
  mdp_forget [(spF + 0x98#64, 8), (spF + 0xb0#64, 8), (spF + 0xb8#64, 8), (spF + 0x260#64, 16),
    (spF + 0x270#64, 4), (spF + 0x280#64, 8), (spF + 0x288#64, 4), (spF + 0x28c#64, 16),
    (spF + 0x29c#64, 4), (spF + 0x3b0#64, 8), (spF + 0x3bc#64, 1)]
  refine reaches_forget_ptsTo (spF + 0x2a0#64) 16 (by sep_frame; exact Entails.rfl) htail16Ok ?_
  refine reaches_forget_ptsTo (spF + 0xaa0#64) 344 (by sep_frame; exact Entails.rfl) hss344 ?_
  mdp_merge_uninit spF [0x58, 40, 0x18, 8, 0x10, 8, 8, 0x1a0, 16, 4, 12, 8, 4, 16, 4, 16, 0x100,
    8, 4, 1, 3, 48, 344, 0x558, 344, 0x88]
  mdp_split_uninit spF [0x2c0, 32, 4, 0x10c, 48, 0x860]
  -- 4. `save_identity::poll` (`b06Win0000Atom` at `localOff = 0x60`) + drop (`b06Win0278Atom`)
  refine reaches_with_fut_vt sdeps.vt_save_identity (by sep_frame; exact Entails.rfl) ?_
  dsimp only
  sep_rw [cliAddressOwn_split_ref m.Block a.remoteAddrPtr dqR rName rDev]
  sym_open_inv as ⟨pad7R, hpad7R⟩
  dsimp only [PreKeySignalMessageOwn]; sym_open_inv as ⟨pad7Pm2, _, hpad7Pm2⟩
  refine reaches_with_sub bug06MdpAtom b06Win0000Atom 0x0000 0x60 hmdp hno_ven b06Win0000Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub0060 _ => ?_
  have _ := hsub0060
  sym_steps 3; sym_step; sym_bind_regs rPollS
  have hsimdPS : SimdV10To15Eq rb0 rPollS := simdV10To15Eq_upd hsimd0060
  refine reaches_blr_call (rb := rPollS) (cap := rem)
    (nextPc := (shiftAtomPl pl bug06MdpAtom.id b06Win0000Atom.id 0x0000).atomAddr b06Win0000Atom.id + 0x70#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (sdeps.poll_save_identity_ok (spF + 0x3f0#64) rS1.x0 a.identityStorePtr
        a.remoteAddrPtr (a.ctPtr + 0xc8#64) dqR dqCt dqFs entries chIdPeers rName rDev pm.identityKey
        (pa3 - mallocPhysCost 32) (sa3 - mallocSlotsCost 32)))
    hspF_al rfl (by dsimp [saveIdentityPollSpec]; clear * - hrem; omega)
    (by dsimp only [saveIdentityPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h3f0_al, h3f0_48, hid80, hrn, hch_peers, hv_peers,
          by clear * - hpa2 hpa3; omega, by clear * - hsa2 hsa3; omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rS2 hcsS2 => ?_
  dsimp only [saveIdentityPollSpec]; sym_open_inv as ⟨pa4, sa4, hpa4, hsa4⟩
  obtain ⟨peerOpt, hpeer_eq⟩ := Option.isSome_iff_exists.mp hpeer_some
  rw [hpeer_eq]; dsimp only [PollReadyBoolResultOwn]; sym_open_inv as ⟨tail39, _, hl39⟩
  let replaced := match peerOpt with | some known => known != pm.identityKey | none => false
  let bs40S : List (BitVec 8) := (if replaced then 1#8 else 0#8) :: tail39
  have hbs40S : bs40S.length = 40 := by simp [bs40S, hl39]
  rw [show (spF + 0x3f0#64) + 8#64 = spF + 0x3f8#64 by bv_omega,
      show (spF + 0x3f0#64) + 9#64 = (spF + 0x3f8#64) + 1#64 by bv_omega]
  have hj40 := join_bool_tail40 (spF + 0x3f8#64) (if replaced then 1#8 else 0#8) hl39
  dsimp only [replaced] at hj40; sep_rw [hj40]
  refine reaches_bupd_sub
    (boxedFut32Ptr3_to_raw m.Block rS1.x0 a.identityStorePtr a.remoteAddrPtr (a.ctPtr + 0xc8#64) 1#8)
    (by sep_frame; exact Entails.rfl) ?_
  have hsimdS2 : SimdV10To15Eq rb0 rS2 := simdV10To15Eq_step hsimdPS hcsS2
  rw [regs_eq_of_fields rS2
    { rS2 with sp := spF, x19 := a.futPtr, x24 := spF + 0x380#64,
               x25 := a.cxPtr, x26 := a.pollSretPtr, x28 := spF + 0x220#64 }
    (hsp := hcsS2.sp_eq) (h19 := hcsS2.x19_eq) (h24 := hcsS2.x24_eq)
    (h25 := hcsS2.x25_eq) (h26 := hcsS2.x26_eq) (h28 := hcsS2.x28_eq)]
  dsimp only [resultOkNeg2Word]; sym_steps 3; sym_bind_regs r0278
  have hsimd0278 : SimdV10To15Eq rb0 r0278 := simdV10To15Eq_upd hsimdS2
  mdp_exit_to bug06MdpAtom.id ctx 0x0278#64
  sep_rw [cliAddressOwn_of_ref m.Block a.remoteAddrPtr dqR rName rDev hpad7R]
  refine reaches_apply_sub (repack_pksm_own hct_248 hpad7Pm2) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_fut_vt sdeps.vt_save_identity (by sep_frame; exact Entails.rfl) ?_
  dsimp only [BoxedFutRawOwn]; sym_open_inv as ⟨hfpS_ne, hfpS_al, hfpS_bnd⟩
  have hsp40S := split_tail40_for_exit (spF + 0x3f8#64) hbs40S
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsp40S
  sep_rw [hsp40S]
  refine reaches_with_sub bug06MdpAtom b06Win0278Atom 0x0278 0 hmdp hno_ven b06Win0278Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub0278 hven0278 => ?_
  have _ := hsub0278; have _ := hven0278 b06Win0278Atom.id 0x40
  sym_steps 9; sym_bind_regs rPreS
  have hsimdPreS : SimdV10To15Eq rb0 rPreS := simdV10To15Eq_upd hsimd0278
  mdp_drop_noop pl bug06MdpAtom.id ctx b06Win0278Atom 0x0278 rPreS spF rem 0x30#64
    hspF_al sdeps.fut_drop_noop_ok rDS hcsDS
  have hsimdDS : SimdV10To15Eq rb0 rDS := simdV10To15Eq_step hsimdPreS hcsDS
  rw [regs_eq_of_fields rDS
    { rDS with sp := spF, x19 := a.futPtr, x20 := rS1.x0, x22 := -2#64,
               x23 := pl.atomAddr saveIdentityFutVtAtom.id, x24 := spF + 0x380#64,
               x25 := a.cxPtr, x26 := a.pollSretPtr, x28 := spF + 0x220#64 }
    (hsp := hcsDS.sp_eq) (h19 := hcsDS.x19_eq) (h20 := hcsDS.x20_eq) (h22 := hcsDS.x22_eq)
    (h23 := hcsDS.x23_eq) (h24 := hcsDS.x24_eq) (h25 := hcsDS.x25_eq) (h26 := hcsDS.x26_eq)
    (h28 := hcsDS.x28_eq)]
  sym_steps 4
  have _ := hfpS_ne; have _ := hfpS_al; have _ := hfpS_bnd
  have hfr_rem : m.freeStackNeed ≤ rem := by clear * - hrem; omega
  sym_call (liftSubSymOk bug06MdpAtom.id b06Win0278Atom 0x0278 (hdealloc_ok rS1.x0 32 pa4 sa4))
  have hcsDeS := ‹CalleeSavedPreserved _ _›
  sym_steps 5; sym_bind_regs r03f4
  have hsimd03f4 : SimdV10To15Eq rb0 r03f4 := mdp_simd_after_call hsimdDS hcsDeS
  mdp_exit_to bug06MdpAtom.id ctx 0x03f4#64
  sep_rw [hsp40S.symm]
  mdp_forget [(a.futPtr + 0x2c8#64, 8), (a.futPtr + 0x2d0#64, 8), (a.futPtr + 0x298#64, 4),
    (spF + 0x2c0#64, 32), (spF + 0x2e0#64, 4), (spF + 0x3f0#64, 8)]
  refine reaches_forget_ptsTo (spF + 0x3f8#64) 40 (by sep_frame; exact Entails.rfl) hbs40S ?_
  mdp_merge_uninit (a.futPtr + 0x298#64) [4, 0x24]
  mdp_merge_uninit (a.futPtr + 0x2c1#64) [7, 8, 8, 0x500]
  mdp_merge_uninit spF [0x2c0, 32, 4, 0x10c, 8, 40, 0x860]
  exact Reaches.mono_pre
    (by dsimp only [MdpArgsBlock, ptsToU64, ptsToU32]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
    (hcont r03f4 pa4 sa4 np' tp' rfl rfl rfl rfl rfl rfl hsimd03f4
      (by clear * - hpa3 hpa4; omega) (by clear * - hsa3 hsa4; omega))

/-- Stage 3b (`+0x03f4 -> ret`): `store_session` + poll + drop, `drop_glue<SessionStructure>`,
`prev = []` buffer drop, and `Poll::Ready(Ok(pt))` epilogue. -/
private theorem b06_stage3b_store_and_ret_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpArgs)
    {abortPre Frame Out : SepProp}
    (sdeps : CliExtStoresSpqr onExit pl ctx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps cliStoresSpqrOps abortPre)
    (hmdp : ctx ⊢ CodeAtomLoaded bug06MdpAtom pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hplR : RuntimePlacement pl) (hm : ctx ⊢ m.Ctx) (hvt : ctx ⊢ StoresTraitVtablesLoaded pl)
    (hdrop_ss : ∀ ptr sd pa sa,
      AbiCallOk onExit (pl.atomAddr bug06DropSsId) ctx
        (dropGlueSessionStructureSpec m.Heap m.Block ptr sd pa sa m.freeStackNeed))
    {rb0 r03f4 : MachineRegs} {rem pa4 sa4 : Nat}
    {dqR : Dfrac} {rName : List (BitVec 8)} {rDev : BitVec 8}
    {chSess : DirChanges} {sd'' : ProtoSessionData} {pt serBs : List (BitVec 8)}
    (ha : MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
    (hrem : 256 + cliStoresSpqrOps.pollStack + m.mallocStackNeed + m.freeStackNeed ≤ rem)
    (hrn : rName.length ≤ 8180) (hch_sess : chSess.length ≤ 64)
    (hser_bnd : cliStoresSpqrOps.sessSerBounded [] (some sd''))
    (hser_ok : cliStoresSpqrOps.sessEnc [] (some sd'') = some serBs)
    (hpa4 : mallocPhysCost 32 + cliStoresSpqrOps.sessPollPhys ≤ pa4)
    (hsa4 : mallocSlotsCost 32 + cliStoresSpqrOps.sessPollSlots ≤ sa4)
    (hsp : r03f4.sp = rb0.sp - 0xcf0#64) (hx19 : r03f4.x19 = a.futPtr)
    (hx24 : r03f4.x24 = (rb0.sp - 0xcf0#64) + 0x380#64) (hx25 : r03f4.x25 = a.cxPtr)
    (hx26 : r03f4.x26 = a.pollSretPtr) (hx28 : r03f4.x28 = (rb0.sp - 0xcf0#64) + 0x220#64)
    (hsimd : SimdV10To15Eq rb0 r03f4)
    (hout : ∀ pa5 sa5,
      pa4 - (mallocPhysCost 32 + cliStoresSpqrOps.sessPollPhys) ≤ pa5 →
      sa4 - (mallocSlotsCost 32 + cliStoresSpqrOps.sessPollSlots) ≤ sa5 →
      (PollReadyVecResultOwn m.Block a.pollSretPtr (some pt) ∗ MdpFutDone a ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
        DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full
          (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗
        m.Heap pa5 sa5) ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr bug06MdpAtom.id + 0x03f4#64)
      (ctx ∗ regsOwn r03f4 ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
        MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some sd'') ∗
        ptsToUninit a.futPtr 0x70 ∗ ptsToUninit (a.futPtr + 0x250#64) 0x30 ∗
        RustVecU8Own m.Block (a.futPtr + 0x280#64) .full pt ∗
        ptsToUninit (a.futPtr + 0x298#64) 0x28 ∗
        ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
        ptsToUninit spF 0xc80 ∗ MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
        DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        m.Heap pa4 sa4 ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 3312) ∗ Out) := by
  intro spF
  have ha_valid := ha
  rcases ha with ⟨_, _, hs3, _, hf2, hf3, _⟩
  have hsp_bnd : spF.toNat + 0xc80 ≤ 2 ^ 64 := by dsimp only [spF]; clear * - hf_le; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; clear * - hsp0 hf_le; bv_omega
  have h3f0_al : (spF + 0x3f0#64).toNat % 8 = 0 := by clear * - hspF_al hsp_bnd; bv_omega
  have h3f0_48 : (spF + 0x3f0#64).toNat + 48 ≤ 2 ^ 64 := by clear * - hsp_bnd; bv_omega
  have hdealloc_ok := fun ptr req pa' sa' =>
    dealloc_no_refund_in_rt_ctx m ptr req pa' sa' hplR sdeps.runtimeCtx hm
  mdp_split_uninit (a.futPtr + 0x2c1#64) [7, 8, 8, 0x500]
  mdp_split_uninit spF [0x350, 32, 4, 0x7c, 48, 0x860]
  dsimp only [MdpArgsBlock]
  have hp_88 := ptsToU64_pair_eq (a.futPtr + 0x88#64) a.sessionStorePtr (pl.atomAddr sessionStoreVtAtom.id)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp_88 ⊢
  sep_rw [hp_88]
  refine reaches_pers_extract (mdp_vt_store_session hvt) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_fut_vt sdeps.vt_store_session (by sep_frame; exact Entails.rfl) ?_
  dsimp only
  sep_rw [cliAddressOwn_split_ref m.Block a.remoteAddrPtr dqR rName rDev]
  sym_open_inv as ⟨pad7R2, hpad7R2⟩
  refine reaches_with_sub bug06MdpAtom b06Win03f4Atom 0x03f4 0 hmdp hno_ven b06Win03f4Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub03f4 hven03f4 => ?_
  have _ := hsub03f4; have _ := hven03f4 b06Win03f4Atom.id 0x88
  have _ := hven03f4 b06Win03f4Atom.id 0xbc; have _ := hven03f4 b06Win03f4Atom.id 0x168
  rw [regs_eq_of_fields r03f4
    { r03f4 with sp := spF, x19 := a.futPtr, x24 := spF + 0x380#64,
                 x25 := a.cxPtr, x26 := a.pollSretPtr, x28 := spF + 0x220#64 }
    (hsp := hsp) (h19 := hx19) (h24 := hx24) (h25 := hx25) (h26 := hx26) (h28 := hx28)]
  sym_steps 4; sym_step; sym_bind_regs rCallT
  have hsimdCT : SimdV10To15Eq rb0 rCallT := simdV10To15Eq_upd hsimd
  refine reaches_blr_call (rb := rCallT) (cap := rem)
    (nextPc := (shiftAtomPl pl bug06MdpAtom.id b06Win03f4Atom.id 0x03f4).atomAddr b06Win03f4Atom.id + 0x14#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (sdeps.store_session_ok a.sessionStorePtr a.remoteAddrPtr (a.futPtr + 0xe0#64) pa4 sa4))
    hspF_al rfl (by dsimp [storeSessionSpec, boxed32Ptr3TraitSpec]; clear * - hrem; omega)
    (by dsimp only [storeSessionSpec, boxed32Ptr3TraitSpec]
        rw [pure_eq_emp ⟨rfl, rfl, rfl, by clear * - hpa4; omega, by clear * - hsa4; omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rT1 hcsT1 => ?_
  dsimp only [storeSessionSpec, boxed32Ptr3TraitSpec]; sym_open_inv as ⟨hvt_t1⟩
  have hsimdT1 : SimdV10To15Eq rb0 rT1 := simdV10To15Eq_step hsimdCT hcsT1
  rw [regs_eq_of_fields rT1
    { rT1 with sp := spF, x1 := pl.atomAddr storeSessionFutVtAtom.id, x19 := a.futPtr,
               x24 := spF + 0x380#64, x25 := a.cxPtr, x26 := a.pollSretPtr, x28 := spF + 0x220#64 }
    (hsp := hcsT1.sp_eq) (h1 := hvt_t1) (h19 := hcsT1.x19_eq) (h24 := hcsT1.x24_eq)
    (h25 := hcsT1.x25_eq) (h26 := hcsT1.x26_eq) (h28 := hcsT1.x28_eq)]
  sym_steps 5; sym_step; sym_bind_regs rPollT
  have hsimdPT : SimdV10To15Eq rb0 rPollT := simdV10To15Eq_upd hsimdT1
  refine reaches_blr_call (rb := rPollT) (cap := rem)
    (nextPc := (shiftAtomPl pl bug06MdpAtom.id b06Win03f4Atom.id 0x03f4).atomAddr b06Win03f4Atom.id + 0x2c#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (sdeps.poll_store_session_ok (spF + 0x3f0#64) rT1.x0 a.sessionStorePtr a.remoteAddrPtr
        (a.futPtr + 0xe0#64) dqR .full chSess rName rDev [] (some sd'')
        (pa4 - mallocPhysCost 32) (sa4 - mallocSlotsCost 32)))
    hspF_al rfl (by dsimp [storeSessionPollSpec]; clear * - hrem; omega)
    (by dsimp only [storeSessionPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h3f0_al, h3f0_48, hrn, hch_sess, hser_bnd,
          by clear * - hpa4; omega, by clear * - hsa4; omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rT2 hcsT2 => ?_
  dsimp only [storeSessionPollSpec]; sym_open_inv as ⟨pa5, sa5, hpa5, hsa5⟩
  rw [hser_ok]; simp only [PollReadyUnitResultOwn, ↓reduceIte, resultOkNeg2Word]
  sym_open_inv as ⟨tail40U, _, ht40U⟩
  have hsimdT2 : SimdV10To15Eq rb0 rT2 := simdV10To15Eq_step hsimdPT hcsT2
  sep_rw [cliAddressOwn_of_ref m.Block a.remoteAddrPtr dqR rName rDev hpad7R2]
  refine reaches_bupd_sub
    (boxedFut32Ptr3_to_raw m.Block rT1.x0 a.sessionStorePtr a.remoteAddrPtr (a.futPtr + 0xe0#64) 1#8)
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [BoxedFutRawOwn]; sym_open_inv as ⟨hfpT_ne, hfpT_al, hfpT_bnd⟩
  rw [show (spF + 0x3f0#64) + 8#64 = spF + 0x3f8#64 by bv_omega]
  have hsp40U := split_tail40_for_exit (spF + 0x3f8#64) ht40U
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsp40U
  sep_rw [hsp40U]
  rw [regs_eq_of_fields rT2
    { rT2 with sp := spF, x19 := a.futPtr, x24 := spF + 0x380#64,
               x25 := a.cxPtr, x26 := a.pollSretPtr, x28 := spF + 0x220#64 }
    (hsp := hcsT2.sp_eq) (h19 := hcsT2.x19_eq) (h24 := hcsT2.x24_eq)
    (h25 := hcsT2.x25_eq) (h26 := hcsT2.x26_eq) (h28 := hcsT2.x28_eq)]
  sym_steps 12; sym_bind_regs rPreT
  have hsimdPreT : SimdV10To15Eq rb0 rPreT := simdV10To15Eq_upd hsimdT2
  mdp_drop_noop pl bug06MdpAtom.id ctx b06Win03f4Atom 0x03f4 rPreT spF rem 0x78#64
    hspF_al sdeps.fut_drop_noop_ok rDT hcsDT
  have hsimdDT : SimdV10To15Eq rb0 rDT := simdV10To15Eq_step hsimdPreT hcsDT
  rw [regs_eq_of_fields rDT
    { rDT with sp := spF, x19 := a.futPtr, x20 := rT1.x0, x22 := -2#64,
               x23 := pl.atomAddr storeSessionFutVtAtom.id, x24 := spF + 0x380#64,
               x25 := a.cxPtr, x26 := a.pollSretPtr, x28 := spF + 0x220#64 }
    (hsp := hcsDT.sp_eq) (h19 := hcsDT.x19_eq) (h20 := hcsDT.x20_eq) (h22 := hcsDT.x22_eq)
    (h23 := hcsDT.x23_eq) (h24 := hcsDT.x24_eq) (h25 := hcsDT.x25_eq) (h26 := hcsDT.x26_eq)
    (h28 := hcsDT.x28_eq)]
  sym_steps 4
  have _ := hfpT_ne; have _ := hfpT_al; have _ := hfpT_bnd
  have hfr_rem : m.freeStackNeed ≤ rem := by clear * - hrem; omega
  sym_call (liftSubSymOk bug06MdpAtom.id b06Win03f4Atom 0x03f4 (hdealloc_ok rT1.x0 32 pa5 sa5))
  have hcsDeT := ‹CalleeSavedPreserved _ _›
  sep_rw [hsp40U.symm]
  mdp_forget [(a.futPtr + 0x2c8#64, 8), (a.futPtr + 0x2d0#64, 8), (spF + 0x350#64, 32),
    (spF + 0x370#64, 4), (spF + 0x3f0#64, 8)]
  refine reaches_forget_ptsTo (spF + 0x3f8#64) 40 (by sep_frame; exact Entails.rfl) ht40U ?_
  mdp_merge_uninit (a.futPtr + 0x2c1#64) [7, 8, 8, 0x500]
  mdp_merge_uninit spF [0x350, 32, 4, 0x7c, 8, 40, 0x860]
  mdp_split_uninit spF [0x380, 16, 4, 16, 0x8dc]
  sep_rw [reloc_vecU8 m.Block .full pt (a.futPtr + 0x280#64) (a.pollSretPtr + 8#64)
    (by clear * - hs3; bv_omega)]
  sym_open_inv as ⟨vecBs24F, hvec24F⟩
  sep_rw [split_vec24_4_16_4 (a.futPtr + 0x280#64) hvec24F]
  dsimp only [SessionRecordRawOwn, OptSessionStructureOwn]
  rw [show (a.futPtr + 0xe0#64) + 0x18#64 = a.futPtr + 0xf8#64 by bv_omega]
  sym_open_inv as ⟨_⟩
  sep_rw [sessionStructure_peek_cap (block := m.Block) (a.futPtr + 0xf8#64) sd'']
  sym_open_inv as ⟨ssCap, ssRest, hss63⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps 11; sym_branch hcmn_ss
  · exact False.elim (Bool.eq_false_iff.mp (ofNat64_add_one_ne_zero hss63) hcmn_ss)
  refine reaches_apply_sub (restore_ss_cap_wand m.Block (a.futPtr + 0xf8#64) ssCap sd'' ssRest)
    (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  have hf8_al : (a.futPtr + 0xf8#64).toNat % 8 = 0 := by clear * - hf2 hf3; bv_omega
  have hf8_nz : a.futPtr + 0xf8#64 ≠ 0#64 := by clear * - hf3; bv_omega
  sym_call (liftSubAtomOk bug06MdpAtom.id b06Win03f4Atom 0x03f4 (hdrop_ss (a.futPtr + 0xf8#64) sd'' pa5 sa5))
  have hcsSS := ‹CalleeSavedPreserved _ _›
  dsimp only [RustVecVecU8Own]
  sym_open_inv as ⟨prevCap, prevBuf, _, _, hprevCap63, hprevCap24, hprevBufNe, _, hprevBufBnd⟩
  have hp_e8 := ptsToU64_pair_eq (a.futPtr + 0xe8#64) prevBuf 0#64
  simp only [List.length_nil, BitVec.add_assoc, BitVec.reduceAdd] at hp_e8 ⊢
  sep_rw [hp_e8]
  -- Shared exit helper for both `prevCap = 0` and `prevCap ≠ 0`
  have hret_join : ∀ r37b8 : MachineRegs,
      r37b8.sp = spF → r37b8.x19 = a.futPtr → r37b8.x21.truncate 32 = word32OfBytesLE vecBs24F 0 →
      r37b8.x22 = resultOkNeg2Word → r37b8.x26 = a.pollSretPtr → r37b8.x28 = spF + 0x220#64 →
      SimdV10To15Eq rb0 r37b8 →
      Reaches onExit (pl.atomAddr bug06MdpAtom.id + 0x37b8#64)
        (ctx ∗ regsOwn r37b8 ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
          MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
          ptsToU64 (a.futPtr + 0xe0#64) .full (BitVec.ofNat 64 prevCap) ∗
          ptsToU64 (a.futPtr + 0xe8#64) .full prevBuf ∗ ptsToU64 (a.futPtr + 0xf0#64) .full 0#64 ∗
          ptsToUninit (a.futPtr + 0xf8#64) 344 ∗
          ptsToUninit a.futPtr 0x70 ∗ ptsToUninit (a.futPtr + 0x250#64) 0x30 ∗
          ptsToU32 (a.futPtr + 0x280#64) .full (word32OfBytesLE vecBs24F 0) ∗
          ptsToU128 (a.futPtr + 0x284#64) .full (word128OfBytesLE (vecBs24F.drop 4) 0) ∗
          ptsToU32 (a.futPtr + 0x294#64) .full (word32OfBytesLE (vecBs24F.drop 20) 0) ∗
          ptsToUninit (a.futPtr + 0x298#64) 0x28 ∗
          ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
          ptsToUninit spF 0x380 ∗
          ptsToU128 (spF + 0x380#64) .full (word128OfBytesLE (vecBs24F.drop 4) 0) ∗
          ptsToU32 (spF + 0x390#64) .full (word32OfBytesLE (vecBs24F.drop 20) 0) ∗
          ptsToUninit (spF + 0x394#64) 16 ∗ ptsToUninit (spF + 0x3a4#64) 0x8dc ∗
          MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
          (ptsTo (a.pollSretPtr + 8#64) .full vecBs24F -∗
            RustVecU8Own m.Block (a.pollSretPtr + 8#64) .full pt) ∗
          CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
          DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full
            (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗
          m.Heap pa5 sa5 ∗ Frame)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 3312) ∗ Out) := by
    intro r37b8 h1 h2 h3 h4 h5 h6 h7
    refine reaches_forget_argsBlock (a.futPtr + 0x70#64) a (by clear * - hf3; bv_omega)
      (by dsimp only [MdpArgsBlock, ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_vecHdr24 (a.futPtr + 0xe0#64) _ _ _
      (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    mdp_forget [(a.futPtr + 0x280#64, 4), (a.futPtr + 0x284#64, 16), (a.futPtr + 0x294#64, 4)]
    mdp_merge_uninit a.futPtr [0x70, 0x70, 24, 344, 0x30, 4, 16, 4, 0x28]
    refine reaches_mat_uninit (spF + 0x394#64) 16 (by sep_frame; exact Entails.rfl) fun tail16 ht16 => ?_
    exact Reaches.mono_pre (by sep_perm)
      (b06_ret_37b8 m a (rb := r37b8) (pt := pt) (vecBs24 := vecBs24F) (tail16 := tail16)
        (Frame := CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
          DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full
            (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗
          m.Heap pa5 sa5 ∗ Frame)
        hmdp hno_ven ha_valid hsp0 hf_le hvec24F ht16 h1 h2 h3 h4 h5 h6 h7
        (Entails.trans (by sep_perm) (hout pa5 sa5 (by clear * - hpa5; omega) (by clear * - hsa5; omega))))
  sym_steps 3; sym_branch hcbz_prev
  · have hpc0 : prevCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcbz_prev
    subst hpc0; simp only [↓reduceIte]; sym_bind_regs r08d4
    mdp_exit_to bug06MdpAtom.id ctx 0x08d4#64
    refine reaches_with_sub bug06MdpAtom b06Win08d4Atom 0x08d4 0 hmdp hno_ven b06Win08d4Atom_ok rfl
      (by sep_frame; exact Entails.rfl) fun hsub08d4 _ => ?_
    have _ := hsub08d4; sym_steps 2; sym_bind_regs r37b8
    have hsimd37b8 : SimdV10To15Eq rb0 r37b8 :=
      simdV10To15Eq_upd (mdp_simd_after_call (mdp_simd_after_call hsimdDT hcsDeT) hcsSS)
    mdp_exit_to bug06MdpAtom.id ctx 0x37b8#64
    sep_rw [← hp_88, ← hp_e8]
    exact Reaches.mono_pre
      (by dsimp only [MdpArgsBlock, ptsToU64, ptsToU32, ptsToU128]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel)
      (hret_join r37b8 rfl rfl (by dsimp only [r37b8]; simp) rfl rfl rfl hsimd37b8)
  · have hpc_ne : prevCap ≠ 0 := fun h0 => by subst h0; simp at hcbz_prev
    simp only [hpc_ne, ↓reduceIte, RustVecU8SliceOwn, Nat.mul_zero, BitVec.add_zero,
      Nat.sub_zero, emp_sepConj]
    sym_steps 4
    rw [mul24_shift_eq (by clear * - hprevCap24; omega)]
    have _ := hprevBufNe; have _ := hprevBufBnd
    sym_call (liftSubSymOk bug06MdpAtom.id b06Win03f4Atom 0x03f4
      (hdealloc_ok prevBuf (24 * prevCap) pa5 sa5))
    have hcsPrev := ‹CalleeSavedPreserved _ _›
    sym_steps 2; sym_bind_regs r37b8
    have hsimd37b8 : SimdV10To15Eq rb0 r37b8 :=
      mdp_simd_after_call (mdp_simd_after_call (mdp_simd_after_call hsimdDT hcsDeT) hcsSS) hcsPrev
    mdp_exit_to bug06MdpAtom.id ctx 0x37b8#64
    sep_rw [← hp_88, ← hp_e8]
    exact Reaches.mono_pre
      (by dsimp only [MdpArgsBlock, ptsToU64, ptsToU32, ptsToU128]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel)
      (hret_join r37b8 rfl rfl (by dsimp only [r37b8]; simp) rfl rfl rfl hsimd37b8)

/-! ## 5. Full Mutant Closure & Outer `decrypt_prekey` Contracts for `Synthetic/Bug06` -/

/-- Composes Stages 1–3 into `mdpClosureSpecFor` for `Synthetic/Bug06`'s mutated closure
`bug06MdpAtom` on `bug06Hops` (`bug06DecPrekeyDom` / `bug06DecPrekeyEval`). -/
theorem bug06_mdp_closure_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (abortEnv : SepProp)
    (pext : CliExtProtocol onExit pl ctx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps abortEnv)
    (sdeps : CliExtStoresSpqr onExit pl ctx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps cliStoresSpqrOps abortEnv)
    (hpool : SynOpkPool onExit pl ctx m bug06ChainCloneId)
    (hmdp : ctx ⊢ CodeAtomLoaded bug06MdpAtom pl)
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hplR : RuntimePlacement pl) (hm : ctx ⊢ m.Ctx)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hmc_sym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hmc_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (htry_dec : ∀ sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
      sd sm smAddrs msgType sessType sN sD rN rD tape pa sa,
      AbiCallOk onExit (pl.atomAddr bug06TryDecryptId) ctx
        (tryDecryptWithStateSpec m realCrypto.F realPqxdhPrims.K synOpkProtocolOps abortEnv
          sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
          sd sm smAddrs msgType sessType sN sD rN rD tape pa sa))
    (hdrop_ss : ∀ ptr sd pa sa,
      AbiCallOk onExit (pl.atomAddr bug06DropSsId) ctx
        (dropGlueSessionStructureSpec m.Heap m.Block ptr sd pa sa m.freeStackNeed))
    (pollSretPtr futPtr cxPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr
      csprngPtr wakerVt nextPtr : BitVec 64)
    (dqCt dqR dqL dqSpk dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (pm : PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr bug06MdpAtom.id) ctx
      (mdpClosureSpecFor m synOpkProtocolOps cliStoresSpqrOps bug06Hops abortEnv
        pollSretPtr futPtr cxPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr
        csprngPtr wakerVt nextPtr dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs
        rName rDev lName lDev chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess
        tape physAvail slotsAvail) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [mdpClosureSpecFor, bug06Hops, BugInjection.Proofs.Computational.SynOpk.Ops.mkSynOpkHops]
  refine reaches_pure_4th fun ⟨hrx0, hrx1, hrx2, hs1, hs2, hs3, hf1, hf2, hf3, hcx1, hcx2, hcx3,
    hct1, hct2, hct3, hrm1, hrm2, hlc1, hlc2, hse1, hse2, hid1, hid2, hid80, hop1, hop2,
    hsp1, hsp2, hkp1, hkp2, _, hcs1, hinner_addrs, _, hdom, hpa_in, hsa_in⟩ => ?_
  rcases hdom with ⟨hrn, _, _, _, _, _, _, _, _, _, hct_le_ser, hv_sess, hv_peers, hpeer_some,
    hch_peers, hch_sess, ⟨bs0, hget0, _, hdeser0⟩,
    ⟨sd, pt, sd'', serBs, hload, hprom_b, hprom_m, hver_eq, hready, hshape, htry_ok, hser_bnd, hser_ok⟩⟩
  have hdeser_b : ∀ bs,
      LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.dirGetOpt entries
        LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.sessionsDirBytes chSess
        (addressTextBytes rName rDev) = some bs →
      bs ≠ [] → cliStoresSpqrOps.sessDeserBounded bs := fun bs hget _ => by
    rw [hget0] at hget; cases hget; exact hdeser0
  have heval_ok : bug06DecPrekeyEval entries pm rName rDev lName lDev
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape =
      .ok (pt, chIdOwn, dirUpsert chIdPeers rName pm.identityKey.publicKey.serialize,
        chKpkOt, chKpkLr, chOpk, dirUpsert chSess (addressTextBytes rName rDev) serBs) := by
    unfold bug06DecPrekeyEval; rw [hload]; dsimp only; rw [htry_ok]; dsimp only; rw [hser_ok]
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
  have hst_ge : 3312 + (512 + tryDecryptStackNeed m synOpkProtocolOps +
      synOpkProtocolOps.callStack + cliStoresSpqrOps.pollStack +
      m.mallocStackNeed + m.freeStackNeed) ≤ stTot := by
    dsimp only [stTot, messageDecryptPrekeyClosureStack]; clear * -; omega
  have hst_eq : stTot - 3312 + 3312 = stTot := by clear * - hst_ge; omega
  have ⟨hphys_all, hslots_all⟩ := mdp_promoted_budgets hct_le_ser hready.2.2.1 hready.2.2.2.1
  let cP1 := mallocPhysCost 24 + cliStoresSpqrOps.sessPollPhys + mallocPhysCost 33 + synOpkProtocolOps.callPhys
  let cP2 := SMALL_POOL_ENTRY_PHYS + amortizedSessionClonePhysCost sd
  let cP3a := tryDecryptPhysCost synOpkProtocolOps pm.message.ciphertext.length +
    synOpkProtocolOps.callPhys + mallocPhysCost 32 + cliStoresSpqrOps.pollPhys
  let cP3b := mallocPhysCost 32 + cliStoresSpqrOps.sessPollPhys
  let cS1 := mallocSlotsCost 24 + cliStoresSpqrOps.sessPollSlots + mallocSlotsCost 33 + synOpkProtocolOps.callSlots
  let cS2 := SMALL_POOL_ENTRY_SLOTS + amortizedSessionCloneSlotsCost sd
  let cS3a := tryDecryptSlotsCost synOpkProtocolOps pm.message.ciphertext.length +
    synOpkProtocolOps.callSlots + mallocSlotsCost 32 + cliStoresSpqrOps.pollSlots
  let cS3b := mallocSlotsCost 32 + cliStoresSpqrOps.sessPollSlots
  have hPtot : cP1 + (cP2 + (cP3a + cP3b)) ≤ handshakeDecPrekeyPhys synOpkProtocolOps cliStoresSpqrOps pm.serialized.length := by
    dsimp only [cP1, cP2, cP3a, cP3b]; clear * - hphys_all; omega
  have hStot : cS1 + (cS2 + (cS3a + cS3b)) ≤ handshakeDecPrekeySlots synOpkProtocolOps cliStoresSpqrOps pm.serialized.length := by
    dsimp only [cS1, cS2, cS3a, cS3b]; clear * - hslots_all; omega
  have hPav : cP1 + (cP2 + (cP3a + cP3b)) ≤ physAvail := Nat.le_trans hPtot hpa_in
  have hSav : cS1 + (cS2 + (cS3a + cS3b)) ≤ slotsAvail := Nat.le_trans hStot hsa_in
  refine Reaches.mono_pre (by dsimp only [a]; sep_frame; exact Entails.rfl)
    (b06_stage1_front_ok m a abortEnv (rem := stTot) (pa := physAvail) (sa := slotsAvail)
      (dqCt := dqCt) (dqR := dqR) (dqFs := dqFs) (entries := entries) (pm := pm)
      (innerAddrs := innerAddrs) (rName := rName) (rDev := rDev) (chSess := chSess) (sd := sd)
      hplR hno_ven hmc_sym hmc_code hmdp hvt hm pext sdeps ha hsp0
      (by clear * - hsp_ge hst_ge; omega) (by clear * - hst_ge; omega)
      hrx0 hrx1 hrx2 hrn hv_sess hdeser_b hload hprom_b hprom_m
      (mdp_nat_le_of_add hPav) (mdp_nat_le_of_add hSav)
      fun r1 pa1 sa1 hsp1 h19_1 h26_1 h10_1 h25_1 h24_1 h23_1 h11_1 hsimd1 hpa1 hsa1 => ?_)
  have hP1 := mdp_nat_sub_step hPav hpa1
  have hS1 := mdp_nat_sub_step hSav hsa1
  refine Reaches.mono_pre (by dsimp only [a]; sep_frame; exact Entails.rfl)
    (b06_stage2_clone_ok m a (rb0 := rb0) (r1 := r1) (rem := stTot - 3312) (pa1 := pa1) (sa1 := sa1)
      (dqCt := dqCt) (pm := pm) (innerAddrs := innerAddrs) (sd := sd)
      hplR hno_ven hmc_sym hmc_code hmdp sdeps.runtimeCtx hpool ha hsp0
      (by clear * - hsp_ge hst_ge; omega) (by clear * - hst_ge; omega)
      hshape hready.1 hver_eq (mdp_nat_le_of_add hP1) (mdp_nat_le_of_add hS1)
      hsp1 h19_1 h26_1 h10_1 h25_1 h24_1 h23_1 h11_1 hsimd1
      fun r2 pa2 sa2 hsp2 h19_2 h24_2 hsimd2 hpa2 hsa2 => ?_)
  have hP2 := mdp_nat_sub_step hP1 hpa2
  have hS2 := mdp_nat_sub_step hS1 hsa2
  refine Reaches.mono_pre (by dsimp only [a]; sep_frame; exact Entails.rfl)
    (b06_stage3a_try_and_save_ok m a pext sdeps hmdp hno_ven hplR hm hvt hlog hmc_sym hmc_code
      htry_dec (rb0 := rb0) (r2 := r2) (rem := stTot - 3312) (pa2 := pa2) (sa2 := sa2)
      (nextPtr := nextPtr) (dqCt := dqCt) (dqR := dqR) (dqL := dqL) (dqFs := dqFs) (dqTape := dqTape)
      (entries := entries) (pm := pm) (innerAddrs := innerAddrs) (rName := rName) (rDev := rDev)
      (lName := lName) (lDev := lDev) (chIdPeers := chIdPeers) (tape := tape) (sd := sd) (sd'' := sd'')
      (pt := pt) ha hid80 hsp0 (by clear * - hsp_ge hst_ge; omega) (by clear * - hst_ge; omega)
      hrn hinner_addrs hready.2.2.2.2.1 htry_ok hch_peers hv_peers hpeer_some
      (mdp_nat_le_of_add hP2) (mdp_nat_le_of_add hS2) hsp2 h19_2 h24_2 hsimd2
      fun r03f4 pa4 sa4 np' tp' hsp3 h19_3 h24_3 h25_3 h26_3 h28_3 hsimd3 hpa4 hsa4 => ?_)
  have hP3 := mdp_nat_sub_step hP2 hpa4
  have hS3 := mdp_nat_sub_step hS2 hsa4
  refine Reaches.mono_post
    (fun pc' => sepConj_mono_right _ (sepExists_mono fun rb' =>
      sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_left _ (Entails.of_eq (congrArg (StackBelow rb0.sp) hst_eq))))))
    (Reaches.mono_pre (by dsimp only [a]; sep_frame; exact Entails.rfl)
      (b06_stage3b_store_and_ret_ok m a sdeps hmdp hno_ven hplR hm hvt hdrop_ss
        (rb0 := rb0) (r03f4 := r03f4) (rem := stTot - 3312) (pa4 := pa4) (sa4 := sa4)
        (dqR := dqR) (rName := rName) (rDev := rDev) (chSess := chSess) (sd'' := sd'')
        (pt := pt) (serBs := serBs) ha hsp0 (by clear * - hsp_ge hst_ge; omega)
        (by clear * - hst_ge; omega) hrn hch_sess hser_bnd hser_ok hP3 hS3
        hsp3 h19_3 h24_3 h25_3 h26_3 h28_3 hsimd3 fun pa5 sa5 hpa5 hsa5 => ?_))
  have hpaF : physAvail - handshakeDecPrekeyPhys synOpkProtocolOps cliStoresSpqrOps pm.serialized.length ≤ pa5 := by
    have h1 := mdp_nat_sub_trans hpa1 (mdp_nat_sub_trans hpa2 (mdp_nat_sub_trans hpa4 hpa5))
    clear * - h1 hPtot; omega
  have hsaF : slotsAvail - handshakeDecPrekeySlots synOpkProtocolOps cliStoresSpqrOps pm.serialized.length ≤ sa5 := by
    have h1 := mdp_nat_sub_trans hsa1 (mdp_nat_sub_trans hsa2 (mdp_nat_sub_trans hsa4 hsa5))
    clear * - h1 hStot; omega
  exact Entails.trans (by dsimp only [a]; sep_frame; exact Entails.rfl)
    (mdp_pack_closure_ready_post m a hpaF hsaF)

/-- End-to-end mutant `libsignal_cli_handshake::decrypt_prekey` contract for `Synthetic/Bug06`
(`bug06OuterAtom` + `bug06MdpAtom`), matching `HrmSpecs.handshakeDecryptPrekeySpec` on `bug06Hops`. -/
theorem bug06_decrypt_prekey_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (abortEnv : SepProp)
    (pext : CliExtProtocol onExit pl ctx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps abortEnv)
    (sdeps : CliExtStoresSpqr onExit pl ctx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps cliStoresSpqrOps abortEnv)
    (hpool : SynOpkPool onExit pl ctx m bug06ChainCloneId)
    (hsym : pl.symAddr handshakeDecryptPrekeySym = pl.atomAddr bug06OuterAtom.id)
    (houter : ctx ⊢ CodeAtomLoaded bug06OuterAtom pl)
    (hmdp : ctx ⊢ CodeAtomLoaded bug06MdpAtom pl)
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hplR : RuntimePlacement pl) (hm : ctx ⊢ m.Ctx)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hmc_sym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hmc_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (htry_dec : ∀ sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
      sd sm smAddrs msgType sessType sN sD rN rD tape pa sa,
      AbiCallOk onExit (pl.atomAddr bug06TryDecryptId) ctx
        (tryDecryptWithStateSpec m realCrypto.F realPqxdhPrims.K synOpkProtocolOps abortEnv
          sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
          sd sm smAddrs msgType sessType sN sD rN rD tape pa sa))
    (hdrop_ss : ∀ ptr sd pa sa,
      AbiCallOk onExit (pl.atomAddr bug06DropSsId) ctx
        (dropGlueSessionStructureSpec m.Heap m.Block ptr sd pa sa m.freeStackNeed))
    (hstack : handshakeDecPrekeyStack m synOpkProtocolOps cliStoresSpqrOps ≤ bug06Hops.hrmStack)
    (sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr : BitVec 64)
    (dqCt dqR dqL dqSpk dqFs dqTape dqSp : Dfrac) (entries : FsPath → Option FsEntry)
    (pm : PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr handshakeDecryptPrekeySym) ctx
      (handshakeDecryptPrekeySpec m bug06Hops abortEnv
        sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr
        dqCt dqR dqL dqSpk dqFs dqTape dqSp entries pm innerAddrs rName rDev lName lDev
        chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail) :=
  mdp_outer_564_of_closure_ok m bug06Hops abortEnv bug06OuterAtom bug06MdpAtom bug06WakerVtId
    cleanHsWakerVtId bug06OuterRemap bug06OuterAtom_twin_ok (by decide) (by decide) (by decide)
    hsym houter hno_ven rfl sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr
    nextPtr dqCt dqR dqL dqSpk dqFs dqTape dqSp entries pm innerAddrs rName rDev lName lDev
    chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail
    (by dsimp only [bug06Hops, BugInjection.Proofs.Computational.SynOpk.Ops.mkSynOpkHops,
          LibsignalBinary.Proofs.Cli.MainBridge8.defaultHrmModelOps,
          LibsignalBinary.Proofs.Cli.MainBridge8.concreteHrmModelOps]
        exact Nat.le_max_left _ _)
    (by dsimp only [bug06Hops, BugInjection.Proofs.Computational.SynOpk.Ops.mkSynOpkHops,
          LibsignalBinary.Proofs.Cli.MainBridge8.defaultHrmModelOps,
          LibsignalBinary.Proofs.Cli.MainBridge8.concreteHrmModelOps]
        exact Nat.le_max_left _ _)
    hstack fun pollSretPtr futPtr cxPtr csprngPtr =>
      bug06_mdp_closure_ok m abortEnv pext sdeps hpool hmdp hno_ven hplR hm hvt hlog
        hmc_sym hmc_code htry_dec hdrop_ss pollSretPtr futPtr cxPtr ctPtr remotePtr localPtr
        sessPtr idPtr opkPtr spkPtr kpkPtr csprngPtr (pl.atomAddr bug06WakerVtId) nextPtr
        dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs rName rDev lName lDev
        chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail

end BugInjection.Proofs.Computational.SynOpk.Bug06DecryptPrekey
