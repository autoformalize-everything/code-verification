/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeInitiate0 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.NatTail.Bug06Initiate1 -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import VerifiedLibraries.MuslRust
import LibsignalBinary.Specifications.Curve25519
import LibsignalBinary.Proofs.Common.RflKernel
import LibsignalBinary.Proofs.Common.AtomSepHoareBase
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.Placement
import LibsignalBinary.Proofs.Cli.AutoCliTransfer
import LibsignalBinary.Proofs.Cli.Coins
import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol2
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
import LibsignalBinary.Proofs.Cli.RatchetDefs
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetDrop3
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import LibsignalBinary.Proofs.Cli.HandshakeInitiate1
import LibsignalBinary.Proofs.Cli.HandshakeInitiate2b
import LibsignalBinary.Proofs.Cli.HandshakeInitiate2b2
import LibsignalBinary.Proofs.Cli.HandshakeInitiate2b4
import BugInjection.Proofs.Computational.NatTail.InitiateHelpers

/-!
# Natural/Bug06 Mutated `libsignal_cli_handshake::initiate` Back Half & Top-Level Contract

Proves the happy-path back half (`0xaf4..ret`) and assembles the end-to-end AAPCS64
`handshakeInitiateSpec` contract `bug06_handshake_initiate_ok` for `Natural/Bug06`
(`natural-06-bundle-missing-kyber-sig-check`), without `CliHrmLoadedCtx`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 200000

public section

namespace BugInjection.Proofs.Computational.NatTail.Bug06Initiate2

open Arm64
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved AbiCallOk
  StackBelow Reaches emp regsOwn ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128
  ptsToUninit fdCredit fsEntries emp_sepConj sepConj_emp sepConj_comm sepConj_assoc
  sepConj_mono sepConj_mono_left sepConj_mono_right sepExists_intro
  ptsTo_append ptsToUninit_add
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Common (clampScalarBytes)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.RFC7748 (x25519Ref)
open CryptoGames.MLKEM (Kyber1024EncapsTerminates)
open CryptoGames.LibsignalSession (
  ShaCompress PublicKey PrivateKey KeyPair IdentityKey ChainKey
)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open scoped LibsignalBinary.Proofs.Common.RflKernel
open LibsignalBinary.Generated.Cli (cst8Atom lanon_003f00a79e91920624d59726495b7b90_51Atom)
open LibsignalBinary.Proofs.Common.AtomSepHoareBase (UninitSegments)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.Placement (maxLogLevelFilterSym)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  resultOkNeg2Word RustVecU8Own RustVecVecU8Own RustVecU8SliceOwn PublicKeyAt PrivateKeyAt
  KeyPairAt IdentityKeyAt ChainKeyAt ProtoSessionData SessionStructureOwn
  OptSessionStructureOwn SessionRecordRawOwn
)
open LibsignalBinary.Proofs.Protocol.DropGlue (
  dropGlueSessionStructureSpec dropGlueSessionStructureSpec_frameX16
  dropGlueSessionStructureSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.AutoCliTransfer (
  PlRemap checkTwinCodeAtom ctx_codeAtomLoaded_of_checkTwin abiCallOk_of_twin_entry
)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState coinsDraw coinsDraw_fst_length)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (handshakeInitiateSym)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  addressTextBytes CliAddressRef CliAddressOwn OptPreKeyIdAt PreKeyBundleData PreKeyBundleOwn
  HandshakeKeysAt PollReadyUnitResultOwn DirOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (
  BoxSliceRegsOwn CreateChainResultOwn SpqrParamsOwn SpqrByteVecResultOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (
  isSameAccountBool kemCiphertextSerializeSpec_frameX16 kemCiphertextSerializeSpec_frameX30
  privateKeyDerivePubBytesSpec_frameX16 privateKeyDerivePubBytesSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol2 (
  protoSessionNew sessionStateNewSpec_frameX16 sessionStateNewSpec_frameX30
  sessionStateWithReceiverChainSpec_frameX16 sessionStateWithReceiverChainSpec_frameX30
  sessionStateWithSenderChainSpec_frameX16 sessionStateWithSenderChainSpec_frameX30
  sessionStateSetUnackPreKeyMsgSpec_frameX16 sessionStateSetUnackPreKeyMsgSpec_frameX30
  setUnackKyberPreKeyIdSpec_frameX16 setUnackKyberPreKeyIdSpec_frameX30
  setKyberCiphertextSpec_frameX16 setKyberCiphertextSpec_frameX30
  sessionRecordPromoteStateSpec_frameX16 sessionRecordPromoteStateSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (
  handshakeKeysDeriveSpec_frameX16 handshakeKeysDeriveSpec_frameX30
  kyber1024EncapsulateSpec_frameX16 kyber1024EncapsulateSpec_frameX30
  rootKeyCreateChainSpec_frameX16 rootKeyCreateChainSpec_frameX30
  x25519Drop32CallSpec_frameX16 x25519Drop32CallSpec_frameX30
  spqrChainParamsSpec_frameX16 spqrChainParamsSpec_frameX30
  spqrInitialStateRes spqrInitialStateSpec_frameX16 spqrInitialStateSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  BoxedFuture16SelfOwn BoxedFuture32Ptr3Own
  identityStoreVtAtom getLocalRegistrationIdFutVtAtom saveIdentityFutVtAtom storeSessionFutVtAtom
  DynFutureVtableLoaded noopRetSpec dirUpsert DirValidRead regIdFileBytes identitiesDirBytes
  evalGetLocalRegId evalPeerIdentity PollReadyU32ResultOwn PollReadyBoolResultOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (
  boxed16SelfTraitSpec boxed32Ptr3TraitSpec
  getLocalRegistrationIdSpec getLocalRegistrationIdPollSpec saveIdentitySpec saveIdentityPollSpec
  storeSessionSpec storeSessionPollSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps CliExtStoresSpqr)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges CliHrmModelOps handshakeInitiateSpec)
open LibsignalBinary.Proofs.Cli.RatchetDefs (dropChainAtom dropSessionStructureAtom)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (
  SimdCsEq simdCsEq_upd simdCsEq_v8_15 pure_eq_emp ptsToU64_pair_eq ofNat64_eq_zero_iff
  reloc_vecU8 reloc_sessionStructure reaches_contradict_false
)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_in_rt_ctx reaches_forget_vecHdr24 reaches_merge_uninit
)
open LibsignalBinary.Proofs.Cli.RatchetDrop3 (drop_glue_session_structure_code_ok)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (
  SavedRegs96 split_ptsTo_word64 split_ptsTo_word128
  reaches_materialize_uninit reaches_ptsTo_lt_pow64 reaches_blr_call relocHead_sessionStructure
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (
  reaches_forget_ptsTo_len reaches_forget_u64 reaches_forget_u8 reaches_forget_boxed32Ptr3
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0
  word128OfBytesLE_leBytes128_pair_16 ptsToU128_pair_eq reaches_apply_sub
  sessionStructure_peek_cap
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate0 (
  initKeyPairFromRaw32 initKemCoins initKemCoins_length initBuildSecrets initSpqrParams
  initBuildSessionState handshakeInitPhys handshakeInitSlots handshakeInitStack
  coinsFillUninitDropSpec_frameX16 coinsFillUninitDropSpec_frameX30 clampScalar_toList_eq
  reaches_forget_boxed16Self InitiateLocals mallocPhysCost_le_of_le_1600 mallocSlotsCost_le_32
  mul24_bv_eq ss_cap_ne_neg1
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate1 (
  regs_eq_of_fields simdCsEq_of_cs reaches_pers_extract reaches_clean_ctx
  cliAddressOwn_as_ref neg1_add1_ne_zero_iff sepImp_mp_swap split_ptsTo_40_5x64
  split_ptsTo_48_6x64 reaches_forget_poll48_5x64
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate2b (
  drop_min_length_eq clampScalarBytes_split32 InitiateParams75c
  reaches_forget_keyPair reaches_forget_paramsStack_298
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate2b2 (
  reaches_mono_pre' sub_step le_sub_of_le sub_mono_l
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate2b4 (
  InitiateParams45a initPreRegSessionState
)
open BugInjection.Proofs.Computational.NatTail.InitiateHelpers (
  InitiateWakerSlotsAt memcpy_uninit_ctx_ok coins_fill_uninit_drop_ctx_ok
  cst8_off48_u64_of_ro vt_slot_get_local_reg_ok vt_slot_save_identity_ok
  vt_slot_store_session_ok drawWord npAfter coins4StepSpec_frameX16 coins4StepSpec_frameX30
  coins4_step_ctx_ok join_kem_coins_32 uninit_seg split32_qpair split32_8_16_8
  ptsToU32_pair_eq pack64_lo32 pack64_hi32 reaches_forget_u32 reaches_forget_chainKey
  kemCtSerializeBorrowSpec_frameX16 kemCtSerializeBorrowSpec_frameX30
  kem_ct_serialize_borrowed_ok split_createChain_ok fold_spqrParamsOwn
  reaches_forget_spqrParams params75c_kpk_lens params75c_spk408_selfS_lens
  initiateParams75c_to_45a merge_460_slots params75c_build_keys_lens params45a_unack_lens
  optPreKeyIdAt_as_u32_pair preKeyBundleOwn_ids_reg_ik_lens sessionStructure_set_regs_lens
  save_id_slots_eq
)
open BugInjection.Proofs.Computational.NatTail.Bug06Initiate1 (
  bug06InitiateAtom bug06Cst8Off48Atom bug06WakerVtAtom bug06DropGlueSsAtom
  bug06DropGlueChainAtom Bug06InitPlacement Bug06InitCtx bug06InitDom bug06InitEval
  bug06InitEval_isPanic_false bug06_epilogue_258 bug06_prechecks_000_to_340
  bug06_step1_340_to_6e8 bug06_step2_6e8_to_af4
)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  coinsFillUninitDropSpec_frameX16 coinsFillUninitDropSpec_frameX30
  coins4StepSpec_frameX16 coins4StepSpec_frameX30
  kemCtSerializeBorrowSpec_frameX16 kemCtSerializeBorrowSpec_frameX30
  kemCiphertextSerializeSpec_frameX16 kemCiphertextSerializeSpec_frameX30
  privateKeyDerivePubBytesSpec_frameX16 privateKeyDerivePubBytesSpec_frameX30
  handshakeKeysDeriveSpec_frameX16 handshakeKeysDeriveSpec_frameX30
  kyber1024EncapsulateSpec_frameX16 kyber1024EncapsulateSpec_frameX30
  rootKeyCreateChainSpec_frameX16 rootKeyCreateChainSpec_frameX30
  x25519Drop32CallSpec_frameX16 x25519Drop32CallSpec_frameX30
  spqrChainParamsSpec_frameX16 spqrChainParamsSpec_frameX30
  spqrInitialStateSpec_frameX16 spqrInitialStateSpec_frameX30
  dropGlueSessionStructureSpec_frameX16 dropGlueSessionStructureSpec_frameX30
  sessionStateNewSpec_frameX16 sessionStateNewSpec_frameX30
  sessionStateWithReceiverChainSpec_frameX16 sessionStateWithReceiverChainSpec_frameX30
  sessionStateWithSenderChainSpec_frameX16 sessionStateWithSenderChainSpec_frameX30
  sessionStateSetUnackPreKeyMsgSpec_frameX16 sessionStateSetUnackPreKeyMsgSpec_frameX30
  setUnackKyberPreKeyIdSpec_frameX16 setUnackKyberPreKeyIdSpec_frameX30
  setKyberCiphertextSpec_frameX16 setKyberCiphertextSpec_frameX30
  sessionRecordPromoteStateSpec_frameX16 sessionRecordPromoteStateSpec_frameX30
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0
  word128OfBytesLE_leBytes128_pair_16

@[local simp] private theorem readSlice_leBytes32_pair (a b : BitVec 32) :
    AtomSep.Pure.readSlice (leBytes32 a ++ leBytes32 b) 0 8 = leBytes32 a ++ leBytes32 b := rfl
@[local simp] private theorem word32_leBytes32_pair_0 (a b : BitVec 32) :
    word32OfBytesLE (leBytes32 a ++ leBytes32 b) 0 = a := by simp
@[local simp] private theorem word32_leBytes32_pair_4 (a b : BitVec 32) :
    word32OfBytesLE (leBytes32 a ++ leBytes32 b) 4 = b := by simp
@[local simp] private theorem trunc8_zext64_32 (w : BitVec 32) :
    (w.zeroExtend 64).truncate 8 = w.truncate 8 := by ext i hi; simp [BitVec.truncate]
@[local simp] private theorem readSlice_leBytes64_pair (a b : BitVec 64) :
    AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := rfl
@[local simp] private theorem word64_leBytes64_pair_0 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 0 = a := by simp
@[local simp] private theorem word64_leBytes64_pair_8 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 8 = b := by simp
@[local simp] private theorem readSlice_leBytes64_pair_8 (a b : BitVec 64) :
    AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 8 8 = leBytes64 b := rfl
@[local simp] private theorem truncate8_zeroExtend64 (b : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 b) = b := by bv_omega
@[local simp] private theorem truncate32_zeroExtend64 (w : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 w) = w := by bv_omega
@[local simp] private theorem trunc32_0 : BitVec.truncate 32 0#64 = 0#32 := rfl
@[local simp] private theorem trunc32_1 : BitVec.truncate 32 1#64 = 1#32 := rfl
@[local simp] private theorem add_1c90_sub_50 (a : BitVec 64) :
    (a + 0x1c90#64) - 0x50#64 = a + 0x1c40#64 := by bv_omega
@[local simp] private theorem add_1c90_sub_30 (a : BitVec 64) :
    (a + 0x1c90#64) - 0x30#64 = a + 0x1c60#64 := by bv_omega

/-! ## 1. Mutant `drop_glue<SessionStructure>` Twin Transfer & Shared Helpers -/

section Private

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps}
  {sops : CliStoresSpqrOps} {abortP abortPre : SepProp}

private def bug06DropSsRemap : PlRemap :=
  { atoms := [
      (dropSessionStructureAtom.id, .atom bug06DropGlueSsAtom.id 0),
      (dropChainAtom.id, .atom bug06DropGlueChainAtom.id 0)
    ] }

private theorem bug06_dropSs_twin_ok :
    checkTwinCodeAtom bug06DropSsRemap bug06DropGlueSsAtom dropSessionStructureAtom = true := by
  rfl_kernel

private theorem bug06_dropChain_twin_ok :
    checkTwinCodeAtom bug06DropSsRemap bug06DropGlueChainAtom dropChainAtom = true := by
  rfl_kernel

private theorem bug06_drop_glue_ss_ok
    (m : MallocngIface onExit pl) (selfPtr : BitVec 64) (sd : ProtoSessionData) (pa sa : Nat)
    (hpl : Bug06InitPlacement pl) (hctx : Bug06InitCtx pl ctx)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr bug06DropGlueSsAtom.id) ctx
      (dropGlueSessionStructureSpec m.Heap m.Block selfPtr sd pa sa m.freeStackNeed) := by
  have hok := drop_glue_session_structure_code_ok (bug06DropSsRemap.liftMallocng m) selfPtr sd pa sa
    ⟨bug06DropSsRemap.apply_no_veneers hpl.no_veneers,
     fun ptr req pa' sa' => dealloc_no_refund_in_rt_ctx m ptr req pa' sa' hpl.runtime hs.runtimeCtx hm⟩
    (ctx_codeAtomLoaded_of_checkTwin hctx.dropSs bug06_dropSs_twin_ok)
    (ctx_codeAtomLoaded_of_checkTwin hctx.dropChain bug06_dropChain_twin_ok)
  have hok' := abiCallOk_of_twin_entry (m := bug06DropSsRemap)
    (aSrc := bug06DropGlueSsAtom) (aDst := dropSessionStructureAtom) (by decide) hok
  exact AbiCallOk.conseq
    (spec := LibsignalBinary.Proofs.Cli.RatchetDrop3.dropGlueSessionStructureSpec
      m.Heap m.Block selfPtr sd pa sa m.freeStackNeed)
    (by dsimp [LibsignalBinary.Proofs.Cli.RatchetDrop3.dropGlueSessionStructureSpec,
      dropGlueSessionStructureSpec]; omega)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hok'

omit [SepPersistent ctx] in
private theorem bug06_cst8_off48_u64 (hctx : Bug06InitCtx pl ctx) :
    ctx ⊢ ptsToU64 (pl.atomAddr bug06Cst8Off48Atom.id) .discarded 0x0000000100000000#64 :=
  cst8_off48_u64_of_ro hctx.cst8Off48 rfl rfl rfl

private abbrev bug06Sd3 (ourIk : IdentityKey) (bundle : PreKeyBundleData) (basePub : PublicKey)
    (sendKp : KeyPair) (sendRk : List (BitVec 8)) (ck sendCk : ChainKey)
    (pqState ctBs : List (BitVec 8)) : ProtoSessionData :=
  { localIdentityPublic := ourIk.serialize, remoteIdentityPublic := bundle.identityKey.serialize
    rootKey := sendRk, aliceBaseKey := basePub.serialize, pqRatchetState := pqState
    receiverChains := [{ senderRatchetKey := bundle.signedPreKeyPublic.serialize
                         senderRatchetKeyPrivate := [], messageKeys := []
                         chainKey := some (.ofChainKey ck) }]
    senderChain := some { senderRatchetKey := sendKp.publicKey.serialize
                          senderRatchetKeyPrivate := sendKp.privateKey.bytes.toList
                          messageKeys := [], chainKey := some (.ofChainKey sendCk) }
    pendingPreKey := none
    pendingKyberPreKey := some { ciphertext := 8#8 :: ctBs, preKeyId := 0xffffffff#32 }
    sessionVersion := 4#32, previousCounter := 0#32
    remoteRegistrationId := 0#32, localRegistrationId := 0#32 }

private theorem frame_bounds {sp0 : BitVec 64} (hsp0 : sp0.toNat % 16 = 0)
    (hf_le : 7408 ≤ sp0.toNat) :
    let spF := sp0 - 7408#64
    spF.toNat % 16 = 0 ∧ (spF + 0x128#64) ≠ 0#64 ∧ (spF + 0x128#64).toNat % 8 = 0 ∧
    (spF + 0xfe0#64).toNat % 8 = 0 ∧ (spF + 0xfe0#64).toNat + 344 ≤ 2 ^ 64 ∧
    (spF + 0x1600#64).toNat % 8 = 0 ∧ (spF + 0x1600#64).toNat + 344 ≤ 2 ^ 64 ∧
    (spF + 0x1600#64).toNat + 48 ≤ 2 ^ 64 ∧ (spF + 0x1c40#64).toNat + 32 ≤ 2 ^ 64 ∧
    (spF + 0x1c60#64).toNat + 24 ≤ 2 ^ 64 := by
  dsimp only
  exact ⟨by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega,
    by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega⟩

private theorem leBytes64_take4_eq_leBytes32 (w : BitVec 64) :
    (leBytes64 w).take 4 = leBytes32 (w.truncate 32) := by
  unfold leBytes64 leBytes32
  simp only [List.take_succ_cons, List.take_zero, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext i hi; simp [BitVec.truncate_eq_setWidth]; omega)

private theorem word64_truncate32_leBytes32_append (id : BitVec 32) {rest : List (BitVec 8)}
    (hr : 4 ≤ rest.length) :
    (word64OfBytesLE (leBytes32 id ++ rest) 0).truncate 32 = id := by
  have hle := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := leBytes32 id ++ rest) (off := 0)
    (by simp [show (leBytes32 id).length = 4 from rfl]; omega)
  rw [List.drop_zero] at hle
  have ht4 := congrArg (List.take 4) hle
  have h4 : (leBytes32 id).length = 4 := rfl
  rw [leBytes64_take4_eq_leBytes32, List.take_take, show min 4 8 = 4 from rfl,
    List.take_append_of_le_length (Nat.le_of_eq h4.symm),
    List.take_of_length_le (Nat.le_of_eq h4)] at ht4
  simpa using congrArg (fun xs => word32OfBytesLE xs 0) ht4

private theorem split_ptsTo_1608 (spF : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 40) :
    ptsTo (spF + 0x1608#64) .full bs =
      (ptsToU64 (spF + 0x1608#64) .full (word64OfBytesLE bs 0) ∗
        ptsToU64 (spF + 0x1610#64) .full (word64OfBytesLE (bs.drop 8) 0) ∗
        ptsToU64 (spF + 0x1618#64) .full (word64OfBytesLE (bs.drop 16) 0) ∗
        ptsToU64 (spF + 0x1620#64) .full (word64OfBytesLE (bs.drop 24) 0) ∗
        ptsToU64 (spF + 0x1628#64) .full (word64OfBytesLE (bs.drop 32) 0)) := by
  simpa only [BitVec.add_assoc, BitVec.reduceAdd] using split_ptsTo_40_5x64 (spF + 0x1608#64) hl

private theorem split_ptsTo_1600_plus_8 (spF : BitVec 64) {bs : List (BitVec 8)}
    (hl : bs.length = 40) :
    ptsTo ((spF + 0x1600#64) + 8#64) .full bs =
      (ptsToU64 (spF + 0x1608#64) .full (word64OfBytesLE bs 0) ∗
        ptsToU64 (spF + 0x1610#64) .full (word64OfBytesLE (bs.drop 8) 0) ∗
        ptsToU64 (spF + 0x1618#64) .full (word64OfBytesLE (bs.drop 16) 0) ∗
        ptsToU64 (spF + 0x1620#64) .full (word64OfBytesLE (bs.drop 24) 0) ∗
        ptsToU64 (spF + 0x1628#64) .full (word64OfBytesLE (bs.drop 32) 0)) := by
  rw [show (spF + 0x1600#64) + 8#64 = spF + 0x1608#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd]]
  exact split_ptsTo_1608 spF hl

private theorem reaches_reset_5c0_2x8 {pc : BitVec 64} {P R : SepProp} (spF : BitVec 64)
    {v0 v1 : BitVec 64} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (ptsToU64 (spF + 0x5c0#64) .full v0 ∗ ptsToU64 (spF + 0x5c8#64) .full v1 ∗
      ptsToUninit (spF + 0x5d0#64) 8) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit (spF + 0x5c0#64) 24 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm (reaches_forget_u64 (spF + 0x5c0#64) v0 (by sep_frame; exact Entails.rfl)
    (reaches_forget_u64 (spF + 0x5c8#64) v1 (by sep_frame; exact Entails.rfl) ?_))
  have hm := uninit_seg (spF + 0x5c0#64) [8, 8, 8] (N := 24)
  exact Reaches.mono_pre
    (by rw [hm]; dsimp only [UninitSegments]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm) hk

private theorem reaches_reset_5f0_poll48 {pc : BitVec 64} {P R : SepProp} (spF : BitVec 64)
    {w0 : BitVec 64} {bs : List (BitVec 8)} (hl40 : bs.length = 40) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (ptsToUninit (spF + 0x5f0#64) 0x1010 ∗
      (ptsToU64 (spF + 0x1600#64) .full w0 ∗ ptsToU64 (spF + 0x1608#64) .full (word64OfBytesLE bs 0) ∗
        ptsToU64 (spF + 0x1610#64) .full (word64OfBytesLE (bs.drop 8) 0) ∗
        ptsToU64 (spF + 0x1618#64) .full (word64OfBytesLE (bs.drop 16) 0) ∗
        ptsToU64 (spF + 0x1620#64) .full (word64OfBytesLE (bs.drop 24) 0) ∗
        ptsToU64 (spF + 0x1628#64) .full (word64OfBytesLE (bs.drop 32) 0)) ∗
      ptsToUninit (spF + 0x1630#64) 0x660) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm (reaches_forget_poll48_5x64 (spF + 0x1600#64) hl40
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_)
  have hm := uninit_seg (spF + 0x5f0#64) [0x1010, 48, 0x660] (N := 0x16a0)
  exact Reaches.mono_pre
    (by rw [hm]; dsimp only [UninitSegments]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm) hk

local macro "bug06_opt_drop_proof" rb:ident "," dropFn:ident "," rem:ident "," Frame:ident ","
    hctx:ident "," hdrop:ident "," hsp:ident "," hx8:ident "," hpre:ident "," hcont:ident "," nextOff:term : tactic =>
  `(tactic| (
    have _ := Bug06InitCtx.initiate $hctx; refine Reaches.mono_pre $hpre ?_
    rw [regs_eq_of_fields $rb { $rb with x8 := $dropFn } (h8 := $hx8)]; sym_branch hdz
    { sym_bind_regs r0
      have hcs0 : CalleeSavedPreserved $rb r0 :=
        { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl,
          x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
          d8_eq := rfl, d9_eq := rfl, d10_eq := rfl, d11_eq := rfl, d12_eq := rfl, d13_eq := rfl,
          d14_eq := rfl, d15_eq := rfl }
      exact $hcont r0 hcs0 }
    { sym_steps; sym_step; sym_bind_regs rC
      have hcsC : CalleeSavedPreserved $rb rC :=
        { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl,
          x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
          d8_eq := rfl, d9_eq := rfl, d10_eq := rfl, d11_eq := rfl, d12_eq := rfl, d13_eq := rfl,
          d14_eq := rfl, d15_eq := rfl }
      exact reaches_blr_call (Frame := $Frame) (rb := rC) (cap := $rem)
        (nextPc := pl.atomAddr bug06InitiateAtom.id + $nextOff) $hdrop $hsp rfl (Nat.zero_le $rem)
        (by dsimp only [noopRetSpec]; rw [show rC.sp = MachineRegs.sp $rb from rfl, emp_sepConj]; sep_perm)
        fun rb' hcs => Reaches.mono_pre
          (by dsimp only [noopRetSpec]; rw [show rC.sp = MachineRegs.sp $rb from rfl, emp_sepConj]; sep_perm)
          ($hcont rb' (CalleeSavedPreserved.trans hcsC hcs)) }))

private theorem bug06_opt_drop_1594 {P Frame : SepProp} {rb : MachineRegs} {dropFn : BitVec 64}
    {rem : Nat} {post : BitVec 64 → SepProp}
    (hctx : Bug06InitCtx pl ctx) (hdrop : AbiCallOk onExit dropFn ctx noopRetSpec)
    (hsp : rb.sp.toNat % 16 = 0) (hx8 : rb.x8 = dropFn)
    (hpre : P ⊢ ctx ∗ regsOwn rb ∗ StackBelow rb.sp rem ∗ Frame)
    (hcont : ∀ rb', CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0x15a0#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp rem ∗ Frame) post) :
    Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0x1594#64) P post := by
  bug06_opt_drop_proof rb, dropFn, rem, Frame, hctx, hdrop, hsp, hx8, hpre, hcont, 0x15a0#64

private theorem bug06_opt_drop_1694 {P Frame : SepProp} {rb : MachineRegs} {dropFn : BitVec 64}
    {rem : Nat} {post : BitVec 64 → SepProp}
    (hctx : Bug06InitCtx pl ctx) (hdrop : AbiCallOk onExit dropFn ctx noopRetSpec)
    (hsp : rb.sp.toNat % 16 = 0) (hx8 : rb.x8 = dropFn)
    (hpre : P ⊢ ctx ∗ regsOwn rb ∗ StackBelow rb.sp rem ∗ Frame)
    (hcont : ∀ rb', CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0x16a0#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp rem ∗ Frame) post) :
    Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0x1694#64) P post := by
  bug06_opt_drop_proof rb, dropFn, rem, Frame, hctx, hdrop, hsp, hx8, hpre, hcont, 0x16a0#64

private theorem bug06_opt_drop_1770 {P Frame : SepProp} {rb : MachineRegs} {dropFn : BitVec 64}
    {rem : Nat} {post : BitVec 64 → SepProp}
    (hctx : Bug06InitCtx pl ctx) (hdrop : AbiCallOk onExit dropFn ctx noopRetSpec)
    (hsp : rb.sp.toNat % 16 = 0) (hx8 : rb.x8 = dropFn)
    (hpre : P ⊢ ctx ∗ regsOwn rb ∗ StackBelow rb.sp rem ∗ Frame)
    (hcont : ∀ rb', CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0x177c#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp rem ∗ Frame) post) :
    Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0x1770#64) P post := by
  bug06_opt_drop_proof rb, dropFn, rem, Frame, hctx, hdrop, hsp, hx8, hpre, hcont, 0x177c#64

/-! ## 2. Step 3 (`0xaf4..0x1028`): 32 `coins_fill(4)` Draws, ML-KEM `encapsulate`, & `derive` -/

private def CoinsFrameEq (r0 r : MachineRegs) : Prop :=
  r.x19 = r0.x19 ∧ r.x20 = r0.x20 ∧ r.x21 = r0.x21 ∧ r.x29 = r0.x29

private theorem coinsFrameEq_trans {a b c : MachineRegs}
    (h1 : CoinsFrameEq a b) (h2 : CoinsFrameEq b c) : CoinsFrameEq a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩

local macro "bug06_coins4_quad" ctx:ident "," hpl:ident "," hctx:ident "," dqTape:ident ","
    rb0:ident "," np1:ident "," tape1:ident "," hsimd:ident ","
    o0:num "," k0:num "," o1:num "," k1:num "," o2:num "," k2:num "," o3:num "," k3:num : tactic =>
  `(tactic| (
    have v0 := Bug06InitPlacement.no_veneers $hpl bug06InitiateAtom.id $o0; sym_steps to $o0
    (apply reaches_clean_ctx $ctx; (case h => infer_instance))
    sym_call (coins4_step_ctx_ok $dqTape ((MachineRegs.sp $rb0 - 7408#64) + 0x1600#64) $np1 $tape1 $k0 (Bug06InitPlacement.coins $hpl) (Bug06InitCtx.coins $hctx))
    have cs := ‹CalleeSavedPreserved _ _›; replace $hsimd := simdCsEq_of_cs $hsimd cs; clear cs v0
    have v1 := Bug06InitPlacement.no_veneers $hpl bug06InitiateAtom.id $o1; sym_steps to $o1
    (apply reaches_clean_ctx $ctx; (case h => infer_instance))
    sym_call (coins4_step_ctx_ok $dqTape ((MachineRegs.sp $rb0 - 7408#64) + 0x1600#64) $np1 $tape1 $k1 (Bug06InitPlacement.coins $hpl) (Bug06InitCtx.coins $hctx))
    have cs := ‹CalleeSavedPreserved _ _›; replace $hsimd := simdCsEq_of_cs $hsimd cs; clear cs v1
    have v2 := Bug06InitPlacement.no_veneers $hpl bug06InitiateAtom.id $o2; sym_steps to $o2
    (apply reaches_clean_ctx $ctx; (case h => infer_instance))
    sym_call (coins4_step_ctx_ok $dqTape ((MachineRegs.sp $rb0 - 7408#64) + 0x1600#64) $np1 $tape1 $k2 (Bug06InitPlacement.coins $hpl) (Bug06InitCtx.coins $hctx))
    have cs := ‹CalleeSavedPreserved _ _›; replace $hsimd := simdCsEq_of_cs $hsimd cs; clear cs v2
    have v3 := Bug06InitPlacement.no_veneers $hpl bug06InitiateAtom.id $o3; sym_steps to $o3
    (apply reaches_clean_ctx $ctx; (case h => infer_instance))
    sym_call (coins4_step_ctx_ok $dqTape ((MachineRegs.sp $rb0 - 7408#64) + 0x1600#64) $np1 $tape1 $k3 (Bug06InitPlacement.coins $hpl) (Bug06InitCtx.coins $hctx))
    have cs := ‹CalleeSavedPreserved _ _›; replace $hsimd := simdCsEq_of_cs $hsimd cs; clear cs v3))

set_option maxHeartbeats 400000 in
private theorem bug06_coins_0_to_3 {rb0 rb : MachineRegs} {rem : Nat} {dqTape : Dfrac}
    {Keep : SepProp} {post : BitVec 64 → SepProp} (np1 : BitVec 64) (tape1 : List (BitVec 8))
    (hpl : Bug06InitPlacement pl) (hctx : Bug06InitCtx pl ctx)
    (_hsp0 : rb0.sp.toNat % 16 = 0) (_hf_le : 7408 ≤ rb0.sp.toNat) (_hrem : 80 ≤ rem)
    (hsp : rb.sp = rb0.sp - 7408#64) (hsimd : SimdCsEq rb0 rb)
    (hk : ∀ r4 : MachineRegs, let spF := rb0.sp - 7408#64
      r4.sp = spF → CoinsFrameEq rb r4 → SimdCsEq rb0 r4 →
      Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0xb7c#64)
        (ctx ∗ regsOwn r4 ∗ StackBelow spF rem ∗ ptsToU32 (spF + 0x68#64) .full (drawWord tape1 0) ∗
          ptsToU32 (spF + 0x60#64) .full (drawWord tape1 1) ∗
          ptsToU32 (spF + 0x5c#64) .full (drawWord tape1 2) ∗
          ptsToU32 (spF + 0x1600#64) .full (drawWord tape1 3) ∗
          CoinsState pl dqTape (npAfter np1 tape1 4) (tape1.drop (4 * 4)) ∗ Keep) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0xb14#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x68#64) 4 ∗
        ptsToUninit (spF + 0x5c#64) 8 ∗ ptsToUninit (spF + 0x1600#64) 4 ∗
        CoinsState pl dqTape np1 tape1 ∗ Keep) post := by
  have _ := hctx.initiate
  have h1600_4 : ((rb0.sp - 7408#64) + 0x1600#64).toNat + 4 ≤ 2 ^ 64 := by bv_omega
  have _ := h1600_4; intro spF
  have h5c_sp : ptsToUninit (spF + 0x5c#64) 8 =
      (ptsToUninit (spF + 0x5c#64) 4 ∗ ptsToUninit (spF + 0x60#64) 4) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
      uninit_seg (spF + 0x5c#64) [4, 4]
  sep_rw [Entails.of_eq h5c_sp]
  have hc0 : CoinsState pl dqTape np1 tape1 =
      CoinsState pl dqTape (npAfter np1 tape1 0) (tape1.drop (4 * 0)) := by
    dsimp only [npAfter]; simp
  rw [hc0, regs_eq_of_fields rb { rb with sp := spF } (hsp := hsp)]; dsimp only [spF]; clear hc0 h5c_sp
  bug06_coins4_quad ctx, hpl, hctx, dqTape, rb0, np1, tape1, hsimd, 0xb24, 0, 0xb40, 1, 0xb5c, 2, 0xb78, 3
  sym_bind_regs rOut; exact Reaches.mono_pre (by sep_perm) (hk rOut rfl ⟨rfl, rfl, rfl, rfl⟩ hsimd)

local macro "prove_bug06_coins_mid" ctx:ident "," hpl:ident "," hctx:ident "," dqTape:ident ","
    rb0:ident "," rb:ident "," np1:ident "," tape1:ident "," hsp:ident "," hsimd:ident "," hk:ident ","
    slotOff:term "," o0:num "," k0:num "," o1:num "," k1:num "," o2:num "," k2:num "," o3:num "," k3:num : tactic =>
  `(tactic| (
    have _ := Bug06InitCtx.initiate $hctx
    have h1600_4 : ((MachineRegs.sp $rb0 - 7408#64) + 0x1600#64).toNat + 4 ≤ 2 ^ 64 := by bv_omega
    have _ := h1600_4; intro spF
    have hsp16 : ptsToUninit (spF + $slotOff) 16 =
        (ptsToUninit (spF + $slotOff) 4 ∗ ptsToUninit (spF + ($slotOff + 4#64)) 4 ∗
          ptsToUninit (spF + ($slotOff + 8#64)) 4 ∗ ptsToUninit (spF + ($slotOff + 12#64)) 4) := by
      simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
        uninit_seg (spF + $slotOff) [4, 4, 4, 4]
    sep_rw [Entails.of_eq hsp16]
    rw [regs_eq_of_fields $rb { $rb with sp := spF } (hsp := $hsp)]; dsimp only [spF]; clear hsp16
    bug06_coins4_quad $ctx, $hpl, $hctx, $dqTape, $rb0, $np1, $tape1, $hsimd, $o0, $k0, $o1, $k1, $o2, $k2, $o3, $k3
    sym_bind_regs rOut
    exact Reaches.mono_pre (by sep_perm) ($hk rOut rfl ⟨rfl, rfl, rfl, rfl⟩ $hsimd)))

set_option maxHeartbeats 400000 in
private theorem bug06_coins_4_to_7 {rb0 rb : MachineRegs} {rem : Nat} {dqTape : Dfrac}
    {Keep : SepProp} {post : BitVec 64 → SepProp} (np1 : BitVec 64) (tape1 : List (BitVec 8))
    (hpl : Bug06InitPlacement pl) (hctx : Bug06InitCtx pl ctx)
    (_hsp0 : rb0.sp.toNat % 16 = 0) (_hf_le : 7408 ≤ rb0.sp.toNat) (_hrem : 80 ≤ rem)
    (hsp : rb.sp = rb0.sp - 7408#64) (hsimd : SimdCsEq rb0 rb)
    (hk : ∀ r8 : MachineRegs, let spF := rb0.sp - 7408#64; r8.sp = spF → CoinsFrameEq rb r8 → SimdCsEq rb0 r8 →
      Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0xbec#64)
        (ctx ∗ regsOwn r8 ∗ StackBelow spF rem ∗ ptsToU32 (spF + 0x58#64) .full (drawWord tape1 3) ∗
          ptsToU32 (spF + 0x54#64) .full (drawWord tape1 4) ∗ ptsToU32 (spF + 0x50#64) .full (drawWord tape1 5) ∗
          ptsToU32 (spF + 0x4c#64) .full (drawWord tape1 6) ∗ ptsToU32 (spF + 0x1600#64) .full (drawWord tape1 7) ∗
          CoinsState pl dqTape (npAfter np1 tape1 8) (tape1.drop (4 * 8)) ∗ Keep) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0xb7c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x4c#64) 16 ∗
        ptsToU32 (spF + 0x1600#64) .full (drawWord tape1 3) ∗
        CoinsState pl dqTape (npAfter np1 tape1 4) (tape1.drop (4 * 4)) ∗ Keep) post := by
  prove_bug06_coins_mid ctx, hpl, hctx, dqTape, rb0, rb, np1, tape1, hsp, hsimd, hk, 0x4c#64, 0xb94, 4, 0xbb0, 5, 0xbcc, 6, 0xbe8, 7

set_option maxHeartbeats 400000 in
private theorem bug06_coins_8_to_11 {rb0 rb : MachineRegs} {rem : Nat} {dqTape : Dfrac}
    {Keep : SepProp} {post : BitVec 64 → SepProp} (np1 : BitVec 64) (tape1 : List (BitVec 8))
    (hpl : Bug06InitPlacement pl) (hctx : Bug06InitCtx pl ctx)
    (_hsp0 : rb0.sp.toNat % 16 = 0) (_hf_le : 7408 ≤ rb0.sp.toNat) (_hrem : 80 ≤ rem)
    (hsp : rb.sp = rb0.sp - 7408#64) (hsimd : SimdCsEq rb0 rb)
    (hk : ∀ r12 : MachineRegs, let spF := rb0.sp - 7408#64; r12.sp = spF → CoinsFrameEq rb r12 → SimdCsEq rb0 r12 →
      Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0xc5c#64)
        (ctx ∗ regsOwn r12 ∗ StackBelow spF rem ∗ ptsToU32 (spF + 0x48#64) .full (drawWord tape1 7) ∗
          ptsToU32 (spF + 0x44#64) .full (drawWord tape1 8) ∗ ptsToU32 (spF + 0x40#64) .full (drawWord tape1 9) ∗
          ptsToU32 (spF + 0x3c#64) .full (drawWord tape1 10) ∗ ptsToU32 (spF + 0x1600#64) .full (drawWord tape1 11) ∗
          CoinsState pl dqTape (npAfter np1 tape1 12) (tape1.drop (4 * 12)) ∗ Keep) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0xbec#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x3c#64) 16 ∗
        ptsToU32 (spF + 0x1600#64) .full (drawWord tape1 7) ∗
        CoinsState pl dqTape (npAfter np1 tape1 8) (tape1.drop (4 * 8)) ∗ Keep) post := by
  prove_bug06_coins_mid ctx, hpl, hctx, dqTape, rb0, rb, np1, tape1, hsp, hsimd, hk, 0x3c#64, 0xc04, 8, 0xc20, 9, 0xc3c, 10, 0xc58, 11

set_option maxHeartbeats 400000 in
private theorem bug06_coins_12_to_15 {rb0 rb : MachineRegs} {rem : Nat} {dqTape : Dfrac}
    {Keep : SepProp} {post : BitVec 64 → SepProp} (np1 : BitVec 64) (tape1 : List (BitVec 8))
    (hpl : Bug06InitPlacement pl) (hctx : Bug06InitCtx pl ctx)
    (_hsp0 : rb0.sp.toNat % 16 = 0) (_hf_le : 7408 ≤ rb0.sp.toNat) (_hrem : 80 ≤ rem)
    (hsp : rb.sp = rb0.sp - 7408#64) (hsimd : SimdCsEq rb0 rb)
    (hk : ∀ r16 : MachineRegs, let spF := rb0.sp - 7408#64; r16.sp = spF → CoinsFrameEq rb r16 → SimdCsEq rb0 r16 →
      Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0xccc#64)
        (ctx ∗ regsOwn r16 ∗ StackBelow spF rem ∗ ptsToU32 (spF + 0x38#64) .full (drawWord tape1 11) ∗
          ptsToU32 (spF + 0x34#64) .full (drawWord tape1 12) ∗ ptsToU32 (spF + 0x30#64) .full (drawWord tape1 13) ∗
          ptsToU32 (spF + 0x2c#64) .full (drawWord tape1 14) ∗ ptsToU32 (spF + 0x1600#64) .full (drawWord tape1 15) ∗
          CoinsState pl dqTape (npAfter np1 tape1 16) (tape1.drop (4 * 16)) ∗ Keep) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0xc5c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x2c#64) 16 ∗
        ptsToU32 (spF + 0x1600#64) .full (drawWord tape1 11) ∗
        CoinsState pl dqTape (npAfter np1 tape1 12) (tape1.drop (4 * 12)) ∗ Keep) post := by
  prove_bug06_coins_mid ctx, hpl, hctx, dqTape, rb0, rb, np1, tape1, hsp, hsimd, hk, 0x2c#64, 0xc74, 12, 0xc90, 13, 0xcac, 14, 0xcc8, 15

set_option maxHeartbeats 400000 in
private theorem bug06_coins_16_to_19 {rb0 rb : MachineRegs} {rem : Nat} {dqTape : Dfrac}
    {Keep : SepProp} {post : BitVec 64 → SepProp} (np1 : BitVec 64) (tape1 : List (BitVec 8))
    (hpl : Bug06InitPlacement pl) (hctx : Bug06InitCtx pl ctx)
    (_hsp0 : rb0.sp.toNat % 16 = 0) (_hf_le : 7408 ≤ rb0.sp.toNat) (_hrem : 80 ≤ rem)
    (hsp : rb.sp = rb0.sp - 7408#64) (hsimd : SimdCsEq rb0 rb)
    (hk : ∀ r20 : MachineRegs, let spF := rb0.sp - 7408#64; r20.sp = spF → CoinsFrameEq rb r20 → SimdCsEq rb0 r20 →
      Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0xd3c#64)
        (ctx ∗ regsOwn r20 ∗ StackBelow spF rem ∗ ptsToU32 (spF + 0x28#64) .full (drawWord tape1 15) ∗
          ptsToU32 (spF + 0x24#64) .full (drawWord tape1 16) ∗ ptsToU32 (spF + 0x20#64) .full (drawWord tape1 17) ∗
          ptsToU32 (spF + 0x1c#64) .full (drawWord tape1 18) ∗ ptsToU32 (spF + 0x1600#64) .full (drawWord tape1 19) ∗
          CoinsState pl dqTape (npAfter np1 tape1 20) (tape1.drop (4 * 20)) ∗ Keep) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0xccc#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x1c#64) 16 ∗
        ptsToU32 (spF + 0x1600#64) .full (drawWord tape1 15) ∗
        CoinsState pl dqTape (npAfter np1 tape1 16) (tape1.drop (4 * 16)) ∗ Keep) post := by
  prove_bug06_coins_mid ctx, hpl, hctx, dqTape, rb0, rb, np1, tape1, hsp, hsimd, hk, 0x1c#64, 0xce4, 16, 0xd00, 17, 0xd1c, 18, 0xd38, 19

set_option maxHeartbeats 400000 in
private theorem bug06_coins_20_to_23 {rb0 rb : MachineRegs} {rem : Nat} {dqTape : Dfrac}
    {Keep : SepProp} {post : BitVec 64 → SepProp} (np1 : BitVec 64) (tape1 : List (BitVec 8))
    (hpl : Bug06InitPlacement pl) (hctx : Bug06InitCtx pl ctx)
    (_hsp0 : rb0.sp.toNat % 16 = 0) (_hf_le : 7408 ≤ rb0.sp.toNat) (_hrem : 80 ≤ rem)
    (hsp : rb.sp = rb0.sp - 7408#64) (hsimd : SimdCsEq rb0 rb)
    (hk : ∀ r24 : MachineRegs, let spF := rb0.sp - 7408#64; r24.sp = spF → CoinsFrameEq rb r24 → SimdCsEq rb0 r24 →
      Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0xdac#64)
        (ctx ∗ regsOwn r24 ∗ StackBelow spF rem ∗ ptsToU32 (spF + 0x18#64) .full (drawWord tape1 19) ∗
          ptsToU32 (spF + 0x14#64) .full (drawWord tape1 20) ∗ ptsToU32 (spF + 0x10#64) .full (drawWord tape1 21) ∗
          ptsToU32 (spF + 0x0c#64) .full (drawWord tape1 22) ∗ ptsToU32 (spF + 0x1600#64) .full (drawWord tape1 23) ∗
          CoinsState pl dqTape (npAfter np1 tape1 24) (tape1.drop (4 * 24)) ∗ Keep) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0xd3c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x0c#64) 16 ∗
        ptsToU32 (spF + 0x1600#64) .full (drawWord tape1 19) ∗
        CoinsState pl dqTape (npAfter np1 tape1 20) (tape1.drop (4 * 20)) ∗ Keep) post := by
  prove_bug06_coins_mid ctx, hpl, hctx, dqTape, rb0, rb, np1, tape1, hsp, hsimd, hk, 0x0c#64, 0xd54, 20, 0xd70, 21, 0xd8c, 22, 0xda8, 23

set_option maxHeartbeats 400000 in
private theorem bug06_coins_24_to_27 {rb0 rb : MachineRegs} {rem : Nat} {dqTape : Dfrac}
    {Keep : SepProp} {post : BitVec 64 → SepProp}
    (sretPtr np1 : BitVec 64) (tape1 : List (BitVec 8))
    (hpl : Bug06InitPlacement pl) (hctx : Bug06InitCtx pl ctx)
    (_hsp0 : rb0.sp.toNat % 16 = 0) (_hf_le : 7408 ≤ rb0.sp.toNat) (_hrem : 80 ≤ rem)
    (hsp : rb.sp = rb0.sp - 7408#64) (hx19 : rb.x19 = sretPtr)
    (hx20 : rb.x20 = (rb0.sp - 7408#64) + 0x348#64) (hx21 : rb.x21 = (rb0.sp - 7408#64) + 0x388#64)
    (hx29 : rb.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 rb)
    (hk : ∀ r28 : MachineRegs, let spF := rb0.sp - 7408#64
      r28.sp = spF → r28.x19 = sretPtr → r28.x20 = spF + 0x348#64 → r28.x21 = spF + 0x388#64 →
      r28.x22 = (drawWord tape1 25).zeroExtend 64 → r28.x25 = (drawWord tape1 24).zeroExtend 64 →
      r28.x26 = (drawWord tape1 26).zeroExtend 64 → r28.x29 = spF + 0x1c90#64 → SimdCsEq rb0 r28 →
      Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0xe10#64)
        (ctx ∗ regsOwn r28 ∗ StackBelow spF rem ∗ ptsToU32 (spF + 0x08#64) .full (drawWord tape1 23) ∗
          ptsToU32 (spF + 0x1600#64) .full (drawWord tape1 27) ∗
          CoinsState pl dqTape (npAfter np1 tape1 28) (tape1.drop (4 * 28)) ∗ Keep) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0xdac#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x08#64) 4 ∗
        ptsToU32 (spF + 0x1600#64) .full (drawWord tape1 23) ∗
        CoinsState pl dqTape (npAfter np1 tape1 24) (tape1.drop (4 * 24)) ∗ Keep) post := by
  have _ := hctx.initiate
  have h1600_4 : ((rb0.sp - 7408#64) + 0x1600#64).toNat + 4 ≤ 2 ^ 64 := by bv_omega
  have _ := h1600_4; intro spF
  rw [regs_eq_of_fields rb
    ({ rb with
        sp := spF, x19 := sretPtr, x20 := spF + 0x348#64, x21 := spF + 0x388#64,
        x29 := spF + 0x1c90#64 })
    (h19 := hx19) (h20 := hx20) (h21 := hx21) (h29 := hx29) (hsp := hsp)]; dsimp only [spF]
  bug06_coins4_quad ctx, hpl, hctx, dqTape, rb0, np1, tape1, hsimd, 0xdc4, 24, 0xddc, 25, 0xdf4, 26, 0xe0c, 27
  sym_bind_regs rOut; exact Reaches.mono_pre (by sep_perm) (hk rOut rfl rfl rfl rfl rfl rfl rfl rfl hsimd)

set_option maxHeartbeats 400000 in
private theorem bug06_coins_28_to_31 {rb0 rb : MachineRegs} {rem : Nat} {dqTape : Dfrac}
    {Keep : SepProp} {post : BitVec 64 → SepProp}
    (sretPtr np1 : BitVec 64) (tape1 : List (BitVec 8))
    (hpl : Bug06InitPlacement pl) (hctx : Bug06InitCtx pl ctx)
    (_hsp0 : rb0.sp.toNat % 16 = 0) (_hf_le : 7408 ≤ rb0.sp.toNat) (_hrem : 80 ≤ rem)
    (hsp : rb.sp = rb0.sp - 7408#64) (hx19 : rb.x19 = sretPtr)
    (hx20 : rb.x20 = (rb0.sp - 7408#64) + 0x348#64) (hx21 : rb.x21 = (rb0.sp - 7408#64) + 0x388#64)
    (hx22 : rb.x22 = (drawWord tape1 25).zeroExtend 64) (hx25 : rb.x25 = (drawWord tape1 24).zeroExtend 64)
    (hx26 : rb.x26 = (drawWord tape1 26).zeroExtend 64) (hx29 : rb.x29 = (rb0.sp - 7408#64) + 0x1c90#64)
    (hsimd : SimdCsEq rb0 rb)
    (hk : ∀ r32 : MachineRegs, let spF := rb0.sp - 7408#64
      r32.sp = spF → r32.x19 = sretPtr → r32.x20 = spF + 0x348#64 → r32.x21 = spF + 0x388#64 →
      r32.x22 = (drawWord tape1 25).zeroExtend 64 → r32.x23 = (drawWord tape1 27).zeroExtend 64 →
      r32.x24 = (drawWord tape1 30).zeroExtend 64 → r32.x25 = (drawWord tape1 24).zeroExtend 64 →
      r32.x26 = (drawWord tape1 26).zeroExtend 64 → r32.x27 = (drawWord tape1 28).zeroExtend 64 →
      r32.x28 = (drawWord tape1 29).zeroExtend 64 → r32.x29 = spF + 0x1c90#64 → SimdCsEq rb0 r32 →
      Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0xe70#64)
        (ctx ∗ regsOwn r32 ∗ StackBelow spF rem ∗
          ptsToU32 (spF + 0x1600#64) .full (drawWord tape1 31) ∗
          CoinsState pl dqTape (npAfter np1 tape1 32) (tape1.drop (4 * 32)) ∗ Keep) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0xe10#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗
        ptsToU32 (spF + 0x1600#64) .full (drawWord tape1 27) ∗
        CoinsState pl dqTape (npAfter np1 tape1 28) (tape1.drop (4 * 28)) ∗ Keep) post := by
  have _ := hctx.initiate
  have h1600_4 : ((rb0.sp - 7408#64) + 0x1600#64).toNat + 4 ≤ 2 ^ 64 := by bv_omega
  have _ := h1600_4; intro spF
  rw [regs_eq_of_fields rb
    ({ rb with
        sp := spF, x19 := sretPtr, x20 := spF + 0x348#64, x21 := spF + 0x388#64,
        x22 := (drawWord tape1 25).zeroExtend 64, x25 := (drawWord tape1 24).zeroExtend 64,
        x26 := (drawWord tape1 26).zeroExtend 64, x29 := spF + 0x1c90#64 })
    (h19 := hx19) (h20 := hx20) (h21 := hx21) (h22 := hx22) (h25 := hx25) (h26 := hx26)
    (h29 := hx29) (hsp := hsp)]; dsimp only [spF]
  bug06_coins4_quad ctx, hpl, hctx, dqTape, rb0, np1, tape1, hsimd, 0xe24, 28, 0xe3c, 29, 0xe54, 30, 0xe6c, 31
  sym_bind_regs rOut
  exact Reaches.mono_pre (by sep_perm) (hk rOut rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hsimd)

set_option maxHeartbeats 400000 in
private theorem bug06_pack_part_a {rb0 r32 : MachineRegs} {rem : Nat} {Keep : SepProp}
    {post : BitVec 64 → SepProp} (sretPtr : BitVec 64) (tape1 : List (BitVec 8))
    (hctx : Bug06InitCtx pl ctx) (_hsp0 : rb0.sp.toNat % 16 = 0) (_hf_le : 7408 ≤ rb0.sp.toNat)
    (hsp : r32.sp = rb0.sp - 7408#64) (hx19 : r32.x19 = sretPtr)
    (hx20 : r32.x20 = (rb0.sp - 7408#64) + 0x348#64) (hx21 : r32.x21 = (rb0.sp - 7408#64) + 0x388#64)
    (hx22 : r32.x22 = (drawWord tape1 25).zeroExtend 64) (hx23 : r32.x23 = (drawWord tape1 27).zeroExtend 64)
    (hx24 : r32.x24 = (drawWord tape1 30).zeroExtend 64) (hx25 : r32.x25 = (drawWord tape1 24).zeroExtend 64)
    (hx26 : r32.x26 = (drawWord tape1 26).zeroExtend 64) (hx27 : r32.x27 = (drawWord tape1 28).zeroExtend 64)
    (hx28 : r32.x28 = (drawWord tape1 29).zeroExtend 64) (hx29 : r32.x29 = (rb0.sp - 7408#64) + 0x1c90#64)
    (hsimd : SimdCsEq rb0 r32)
    (hk : ∀ rMid : MachineRegs, let spF := rb0.sp - 7408#64
      rMid.sp = spF → rMid.x0 = spF + 0x9c0#64 → rMid.x1 = spF + 0xfe0#64 →
      rMid.x19 = sretPtr → rMid.x20 = spF + 0x348#64 → rMid.x21 = spF + 0x388#64 →
      rMid.x29 = spF + 0x1c90#64 → SimdCsEq rb0 rMid →
      Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0xed8#64)
        (ctx ∗ regsOwn rMid ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x3c#64) 40 ∗
          ptsToUninit (spF + 0x68#64) 4 ∗
          ptsToU8 (spF + 0xfe0#64) .full ((drawWord tape1 0).truncate 8) ∗
          ptsToU8 (spF + 0xfe1#64) .full ((drawWord tape1 1).truncate 8) ∗
          ptsToU8 (spF + 0xfe2#64) .full ((drawWord tape1 2).truncate 8) ∗
          ptsToU8 (spF + 0xfe3#64) .full ((drawWord tape1 3).truncate 8) ∗
          ptsToU8 (spF + 0xfe4#64) .full ((drawWord tape1 4).truncate 8) ∗
          ptsToU8 (spF + 0xfe5#64) .full ((drawWord tape1 5).truncate 8) ∗
          ptsToU8 (spF + 0xfe6#64) .full ((drawWord tape1 6).truncate 8) ∗
          ptsToU8 (spF + 0xfe7#64) .full ((drawWord tape1 7).truncate 8) ∗
          ptsToU8 (spF + 0xfe8#64) .full ((drawWord tape1 8).truncate 8) ∗
          ptsToU8 (spF + 0xfe9#64) .full ((drawWord tape1 9).truncate 8) ∗
          ptsToU8 (spF + 0xfea#64) .full ((drawWord tape1 10).truncate 8) ∗
          ptsToU8 (spF + 0xff8#64) .full ((drawWord tape1 24).truncate 8) ∗
          ptsToU8 (spF + 0xff9#64) .full ((drawWord tape1 25).truncate 8) ∗
          ptsToU8 (spF + 0xffa#64) .full ((drawWord tape1 26).truncate 8) ∗
          ptsToU8 (spF + 0xffb#64) .full ((drawWord tape1 27).truncate 8) ∗
          ptsToU8 (spF + 0xffc#64) .full ((drawWord tape1 28).truncate 8) ∗
          ptsToU8 (spF + 0xffd#64) .full ((drawWord tape1 29).truncate 8) ∗
          ptsToU8 (spF + 0xffe#64) .full ((drawWord tape1 30).truncate 8) ∗ Keep) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0xe70#64)
      (ctx ∗ regsOwn r32 ∗ StackBelow spF rem ∗ ptsToU32 (spF + 0x68#64) .full (drawWord tape1 0) ∗
        ptsToU32 (spF + 0x60#64) .full (drawWord tape1 1) ∗ ptsToU32 (spF + 0x5c#64) .full (drawWord tape1 2) ∗
        ptsToU32 (spF + 0x58#64) .full (drawWord tape1 3) ∗ ptsToU32 (spF + 0x54#64) .full (drawWord tape1 4) ∗
        ptsToU32 (spF + 0x50#64) .full (drawWord tape1 5) ∗ ptsToU32 (spF + 0x4c#64) .full (drawWord tape1 6) ∗
        ptsToU32 (spF + 0x48#64) .full (drawWord tape1 7) ∗ ptsToU32 (spF + 0x44#64) .full (drawWord tape1 8) ∗
        ptsToU32 (spF + 0x40#64) .full (drawWord tape1 9) ∗ ptsToU32 (spF + 0x3c#64) .full (drawWord tape1 10) ∗
        ptsToUninit (spF + 0xfe0#64) 11 ∗ ptsToUninit (spF + 0xff8#64) 7 ∗ Keep) post := by
  have _ := hctx.initiate; intro spF
  have hu11 : ptsToUninit (spF + 0xfe0#64) 11 =
      (ptsToUninit (spF + 0xfe0#64) 1 ∗ ptsToUninit (spF + 0xfe1#64) 1 ∗ ptsToUninit (spF + 0xfe2#64) 1 ∗
        ptsToUninit (spF + 0xfe3#64) 1 ∗ ptsToUninit (spF + 0xfe4#64) 1 ∗ ptsToUninit (spF + 0xfe5#64) 1 ∗
        ptsToUninit (spF + 0xfe6#64) 1 ∗ ptsToUninit (spF + 0xfe7#64) 1 ∗ ptsToUninit (spF + 0xfe8#64) 1 ∗
        ptsToUninit (spF + 0xfe9#64) 1 ∗ ptsToUninit (spF + 0xfea#64) 1) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
      uninit_seg (spF + 0xfe0#64) [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  have hu7 : ptsToUninit (spF + 0xff8#64) 7 =
      (ptsToUninit (spF + 0xff8#64) 1 ∗ ptsToUninit (spF + 0xff9#64) 1 ∗ ptsToUninit (spF + 0xffa#64) 1 ∗
        ptsToUninit (spF + 0xffb#64) 1 ∗ ptsToUninit (spF + 0xffc#64) 1 ∗ ptsToUninit (spF + 0xffd#64) 1 ∗
        ptsToUninit (spF + 0xffe#64) 1) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
      uninit_seg (spF + 0xff8#64) [1, 1, 1, 1, 1, 1, 1]
  have hp5 : (ptsToU32 (spF + 0x3c#64) .full (drawWord tape1 10) ∗ ptsToU32 (spF + 0x40#64) .full (drawWord tape1 9) ∗
      ptsToU32 (spF + 0x44#64) .full (drawWord tape1 8) ∗ ptsToU32 (spF + 0x48#64) .full (drawWord tape1 7) ∗
      ptsToU32 (spF + 0x4c#64) .full (drawWord tape1 6) ∗ ptsToU32 (spF + 0x50#64) .full (drawWord tape1 5) ∗
      ptsToU32 (spF + 0x54#64) .full (drawWord tape1 4) ∗ ptsToU32 (spF + 0x58#64) .full (drawWord tape1 3) ∗
      ptsToU32 (spF + 0x5c#64) .full (drawWord tape1 2) ∗ ptsToU32 (spF + 0x60#64) .full (drawWord tape1 1)) ⊢
      ptsTo (spF + 0x3c#64) .full (leBytes32 (drawWord tape1 10) ++ leBytes32 (drawWord tape1 9)) ∗
      ptsTo (spF + 0x44#64) .full (leBytes32 (drawWord tape1 8) ++ leBytes32 (drawWord tape1 7)) ∗
      ptsTo (spF + 0x4c#64) .full (leBytes32 (drawWord tape1 6) ++ leBytes32 (drawWord tape1 5)) ∗
      ptsTo (spF + 0x54#64) .full (leBytes32 (drawWord tape1 4) ++ leBytes32 (drawWord tape1 3)) ∗
      ptsTo (spF + 0x5c#64) .full (leBytes32 (drawWord tape1 2) ++ leBytes32 (drawWord tape1 1)) := by
    simp only [← ptsToU32_pair_eq, BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  sep_rw [Entails.of_eq hu11]; sep_rw [Entails.of_eq hu7]
  refine reaches_apply_sub hp5 (by sep_frame; exact Entails.rfl) ?_
  rw [regs_eq_of_fields r32
    ({ r32 with
        sp := spF, x19 := sretPtr, x20 := spF + 0x348#64, x21 := spF + 0x388#64,
        x22 := (drawWord tape1 25).zeroExtend 64, x23 := (drawWord tape1 27).zeroExtend 64,
        x24 := (drawWord tape1 30).zeroExtend 64, x25 := (drawWord tape1 24).zeroExtend 64,
        x26 := (drawWord tape1 26).zeroExtend 64, x27 := (drawWord tape1 28).zeroExtend 64,
        x28 := (drawWord tape1 29).zeroExtend 64, x29 := spF + 0x1c90#64 })
    (h19 := hx19) (h20 := hx20) (h21 := hx21) (h22 := hx22) (h23 := hx23) (h24 := hx24)
    (h25 := hx25) (h26 := hx26) (h27 := hx27) (h28 := hx28) (h29 := hx29) (hsp := hsp)]
  dsimp only [spF]; clear hu11 hu7 hp5; sym_steps to 0xed8; sym_bind_regs rMid; dsimp only [ptsToU32]
  refine reaches_forget_ptsTo_len (bs := leBytes32 (drawWord tape1 10) ++ leBytes32 (drawWord tape1 9))
      ((rb0.sp - 7408#64) + 0x3c#64) 8 rfl (by sep_frame; exact Entails.rfl)
    (reaches_forget_ptsTo_len (bs := leBytes32 (drawWord tape1 8) ++ leBytes32 (drawWord tape1 7))
        ((rb0.sp - 7408#64) + 0x44#64) 8 rfl (by sep_frame; exact Entails.rfl)
      (reaches_forget_ptsTo_len (bs := leBytes32 (drawWord tape1 6) ++ leBytes32 (drawWord tape1 5))
          ((rb0.sp - 7408#64) + 0x4c#64) 8 rfl (by sep_frame; exact Entails.rfl)
        (reaches_forget_ptsTo_len (bs := leBytes32 (drawWord tape1 4) ++ leBytes32 (drawWord tape1 3))
            ((rb0.sp - 7408#64) + 0x54#64) 8 rfl (by sep_frame; exact Entails.rfl)
          (reaches_forget_ptsTo_len (bs := leBytes32 (drawWord tape1 2) ++ leBytes32 (drawWord tape1 1))
              ((rb0.sp - 7408#64) + 0x5c#64) 8 rfl (by sep_frame; exact Entails.rfl)
            (reaches_forget_ptsTo_len (bs := leBytes32 (drawWord tape1 0))
                ((rb0.sp - 7408#64) + 0x68#64) 4 rfl (by sep_frame; exact Entails.rfl) ?_)))))
  have hm3c := uninit_seg ((rb0.sp - 7408#64) + 0x3c#64) [8, 8, 8, 8, 8] (N := 40)
  exact Reaches.mono_pre
    (by rw [hm3c]; dsimp only [UninitSegments]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
    (hk rMid rfl rfl rfl rfl rfl rfl rfl (simdCsEq_v8_15 hsimd))

set_option maxHeartbeats 400000 in
private theorem bug06_pack_part_b {rb0 rMid : MachineRegs} {rem : Nat} {Keep : SepProp}
    {post : BitVec 64 → SepProp} (sretPtr : BitVec 64) (tape1 : List (BitVec 8))
    (hctx : Bug06InitCtx pl ctx) (_hsp0 : rb0.sp.toNat % 16 = 0) (_hf_le : 7408 ≤ rb0.sp.toNat)
    (hsp : rMid.sp = rb0.sp - 7408#64) (hx0 : rMid.x0 = (rb0.sp - 7408#64) + 0x9c0#64)
    (hx1 : rMid.x1 = (rb0.sp - 7408#64) + 0xfe0#64) (hx19 : rMid.x19 = sretPtr)
    (hx20 : rMid.x20 = (rb0.sp - 7408#64) + 0x348#64) (hx21 : rMid.x21 = (rb0.sp - 7408#64) + 0x388#64)
    (hx29 : rMid.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 rMid)
    (hk : ∀ rFac : MachineRegs, let spF := rb0.sp - 7408#64
      rFac.sp = spF → rFac.x0 = spF + 0x9c0#64 → rFac.x1 = spF + 0xfe0#64 →
      rFac.x8 = spF + 0x1600#64 → rFac.x19 = sretPtr → rFac.x20 = spF + 0x348#64 →
      rFac.x21 = spF + 0x388#64 → rFac.x29 = spF + 0x1c90#64 → SimdCsEq rb0 rFac →
      Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0xf38#64)
        (ctx ∗ regsOwn rFac ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x08#64) 52 ∗
          ptsToUninit (spF + 0x1600#64) 4 ∗
          ptsToU8 (spF + 0xfeb#64) .full ((drawWord tape1 11).truncate 8) ∗
          ptsToU8 (spF + 0xfec#64) .full ((drawWord tape1 12).truncate 8) ∗
          ptsToU8 (spF + 0xfed#64) .full ((drawWord tape1 13).truncate 8) ∗
          ptsToU8 (spF + 0xfee#64) .full ((drawWord tape1 14).truncate 8) ∗
          ptsToU8 (spF + 0xfef#64) .full ((drawWord tape1 15).truncate 8) ∗
          ptsToU8 (spF + 0xff0#64) .full ((drawWord tape1 16).truncate 8) ∗
          ptsToU8 (spF + 0xff1#64) .full ((drawWord tape1 17).truncate 8) ∗
          ptsToU8 (spF + 0xff2#64) .full ((drawWord tape1 18).truncate 8) ∗
          ptsToU8 (spF + 0xff3#64) .full ((drawWord tape1 19).truncate 8) ∗
          ptsToU8 (spF + 0xff4#64) .full ((drawWord tape1 20).truncate 8) ∗
          ptsToU8 (spF + 0xff5#64) .full ((drawWord tape1 21).truncate 8) ∗
          ptsToU8 (spF + 0xff6#64) .full ((drawWord tape1 22).truncate 8) ∗
          ptsToU8 (spF + 0xff7#64) .full ((drawWord tape1 23).truncate 8) ∗
          ptsToU8 (spF + 0xfff#64) .full ((drawWord tape1 31).truncate 8) ∗ Keep) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0xed8#64)
      (ctx ∗ regsOwn rMid ∗ StackBelow spF rem ∗
        ptsToU32 (spF + 0x38#64) .full (drawWord tape1 11) ∗ ptsToU32 (spF + 0x34#64) .full (drawWord tape1 12) ∗
        ptsToU32 (spF + 0x30#64) .full (drawWord tape1 13) ∗ ptsToU32 (spF + 0x2c#64) .full (drawWord tape1 14) ∗
        ptsToU32 (spF + 0x28#64) .full (drawWord tape1 15) ∗ ptsToU32 (spF + 0x24#64) .full (drawWord tape1 16) ∗
        ptsToU32 (spF + 0x20#64) .full (drawWord tape1 17) ∗ ptsToU32 (spF + 0x1c#64) .full (drawWord tape1 18) ∗
        ptsToU32 (spF + 0x18#64) .full (drawWord tape1 19) ∗ ptsToU32 (spF + 0x14#64) .full (drawWord tape1 20) ∗
        ptsToU32 (spF + 0x10#64) .full (drawWord tape1 21) ∗ ptsToU32 (spF + 0x0c#64) .full (drawWord tape1 22) ∗
        ptsToU32 (spF + 0x08#64) .full (drawWord tape1 23) ∗ ptsToU32 (spF + 0x1600#64) .full (drawWord tape1 31) ∗
        ptsToUninit (spF + 0xfeb#64) 13 ∗ ptsToUninit (spF + 0xfff#64) 1 ∗ Keep) post := by
  have _ := hctx.initiate; intro spF
  have hu13 : ptsToUninit (spF + 0xfeb#64) 13 =
      (ptsToUninit (spF + 0xfeb#64) 1 ∗ ptsToUninit (spF + 0xfec#64) 1 ∗ ptsToUninit (spF + 0xfed#64) 1 ∗
        ptsToUninit (spF + 0xfee#64) 1 ∗ ptsToUninit (spF + 0xfef#64) 1 ∗ ptsToUninit (spF + 0xff0#64) 1 ∗
        ptsToUninit (spF + 0xff1#64) 1 ∗ ptsToUninit (spF + 0xff2#64) 1 ∗ ptsToUninit (spF + 0xff3#64) 1 ∗
        ptsToUninit (spF + 0xff4#64) 1 ∗ ptsToUninit (spF + 0xff5#64) 1 ∗ ptsToUninit (spF + 0xff6#64) 1 ∗
        ptsToUninit (spF + 0xff7#64) 1) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
      uninit_seg (spF + 0xfeb#64) [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  have hp6 : (ptsToU32 (spF + 0x0c#64) .full (drawWord tape1 22) ∗ ptsToU32 (spF + 0x10#64) .full (drawWord tape1 21) ∗
      ptsToU32 (spF + 0x14#64) .full (drawWord tape1 20) ∗ ptsToU32 (spF + 0x18#64) .full (drawWord tape1 19) ∗
      ptsToU32 (spF + 0x1c#64) .full (drawWord tape1 18) ∗ ptsToU32 (spF + 0x20#64) .full (drawWord tape1 17) ∗
      ptsToU32 (spF + 0x24#64) .full (drawWord tape1 16) ∗ ptsToU32 (spF + 0x28#64) .full (drawWord tape1 15) ∗
      ptsToU32 (spF + 0x2c#64) .full (drawWord tape1 14) ∗ ptsToU32 (spF + 0x30#64) .full (drawWord tape1 13) ∗
      ptsToU32 (spF + 0x34#64) .full (drawWord tape1 12) ∗ ptsToU32 (spF + 0x38#64) .full (drawWord tape1 11)) ⊢
      ptsTo (spF + 0x0c#64) .full (leBytes32 (drawWord tape1 22) ++ leBytes32 (drawWord tape1 21)) ∗
      ptsTo (spF + 0x14#64) .full (leBytes32 (drawWord tape1 20) ++ leBytes32 (drawWord tape1 19)) ∗
      ptsTo (spF + 0x1c#64) .full (leBytes32 (drawWord tape1 18) ++ leBytes32 (drawWord tape1 17)) ∗
      ptsTo (spF + 0x24#64) .full (leBytes32 (drawWord tape1 16) ++ leBytes32 (drawWord tape1 15)) ∗
      ptsTo (spF + 0x2c#64) .full (leBytes32 (drawWord tape1 14) ++ leBytes32 (drawWord tape1 13)) ∗
      ptsTo (spF + 0x34#64) .full (leBytes32 (drawWord tape1 12) ++ leBytes32 (drawWord tape1 11)) := by
    simp only [← ptsToU32_pair_eq, BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  sep_rw [Entails.of_eq hu13]; refine reaches_apply_sub hp6 (by sep_frame; exact Entails.rfl) ?_
  rw [regs_eq_of_fields rMid
    ({ rMid with
        sp := spF, x0 := spF + 0x9c0#64, x1 := spF + 0xfe0#64, x19 := sretPtr,
        x20 := spF + 0x348#64, x21 := spF + 0x388#64, x29 := spF + 0x1c90#64 })
    (h0 := hx0) (h1 := hx1) (h19 := hx19) (h20 := hx20) (h21 := hx21) (h29 := hx29) (hsp := hsp)]
  dsimp only [spF]; clear hu13 hp6; sym_steps to 0xf38; sym_bind_regs rFac; dsimp only [ptsToU32]
  refine reaches_forget_ptsTo_len (bs := leBytes32 (drawWord tape1 23)) ((rb0.sp - 7408#64) + 0x08#64) 4 rfl (by sep_frame; exact Entails.rfl)
    (reaches_forget_ptsTo_len (bs := leBytes32 (drawWord tape1 22) ++ leBytes32 (drawWord tape1 21)) ((rb0.sp - 7408#64) + 0x0c#64) 8 rfl (by sep_frame; exact Entails.rfl)
      (reaches_forget_ptsTo_len (bs := leBytes32 (drawWord tape1 20) ++ leBytes32 (drawWord tape1 19)) ((rb0.sp - 7408#64) + 0x14#64) 8 rfl (by sep_frame; exact Entails.rfl)
        (reaches_forget_ptsTo_len (bs := leBytes32 (drawWord tape1 18) ++ leBytes32 (drawWord tape1 17)) ((rb0.sp - 7408#64) + 0x1c#64) 8 rfl (by sep_frame; exact Entails.rfl)
          (reaches_forget_ptsTo_len (bs := leBytes32 (drawWord tape1 16) ++ leBytes32 (drawWord tape1 15)) ((rb0.sp - 7408#64) + 0x24#64) 8 rfl (by sep_frame; exact Entails.rfl)
            (reaches_forget_ptsTo_len (bs := leBytes32 (drawWord tape1 14) ++ leBytes32 (drawWord tape1 13)) ((rb0.sp - 7408#64) + 0x2c#64) 8 rfl (by sep_frame; exact Entails.rfl)
              (reaches_forget_ptsTo_len (bs := leBytes32 (drawWord tape1 12) ++ leBytes32 (drawWord tape1 11)) ((rb0.sp - 7408#64) + 0x34#64) 8 rfl (by sep_frame; exact Entails.rfl)
                (reaches_forget_ptsTo_len (bs := leBytes32 (drawWord tape1 31)) ((rb0.sp - 7408#64) + 0x1600#64) 4 rfl (by sep_frame; exact Entails.rfl) ?_)))))))
  have hm08 := uninit_seg ((rb0.sp - 7408#64) + 0x08#64) [4, 8, 8, 8, 8, 8, 8] (N := 52)
  exact Reaches.mono_pre
    (by rw [hm08]; dsimp only [UninitSegments]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
    (hk rFac rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_v8_15 hsimd))

set_option maxHeartbeats 400000 in
private theorem bug06_coins_all_b14_to_f38 {rb0 rb : MachineRegs} {rem : Nat} {dqTape : Dfrac}
    {Keep : SepProp} {post : BitVec 64 → SepProp}
    (sretPtr np1 : BitVec 64) (tape1 : List (BitVec 8))
    (hpl : Bug06InitPlacement pl) (hctx : Bug06InitCtx pl ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat) (hrem : 80 ≤ rem)
    (hsp : rb.sp = rb0.sp - 7408#64) (hx19 : rb.x19 = sretPtr)
    (hx20 : rb.x20 = (rb0.sp - 7408#64) + 0x348#64) (hx21 : rb.x21 = (rb0.sp - 7408#64) + 0x388#64)
    (hx29 : rb.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 rb)
    (hk : ∀ rFac : MachineRegs, let spF := rb0.sp - 7408#64
      rFac.sp = spF → rFac.x0 = spF + 0x9c0#64 → rFac.x1 = spF + 0xfe0#64 →
      rFac.x8 = spF + 0x1600#64 → rFac.x19 = sretPtr → rFac.x20 = spF + 0x348#64 →
      rFac.x21 = spF + 0x388#64 → rFac.x29 = spF + 0x1c90#64 → SimdCsEq rb0 rFac →
      Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0xf38#64)
        (ctx ∗ regsOwn rFac ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x08#64) 0x5c ∗
          ptsToUninit (spF + 0x68#64) 4 ∗ ptsTo (spF + 0xfe0#64) .full (initKemCoins tape1) ∗
          ptsToUninit (spF + 0x1600#64) 4 ∗
          CoinsState pl dqTape (np1 + BitVec.ofNat 64 (min tape1.length 128)) (tape1.drop 128) ∗ Keep) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0xb14#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x08#64) 0x5c ∗
        ptsToUninit (spF + 0x68#64) 4 ∗ ptsToUninit (spF + 0xfe0#64) 32 ∗
        ptsToUninit (spF + 0x1600#64) 4 ∗ CoinsState pl dqTape np1 tape1 ∗ Keep) post := by
  intro spF
  have h08_sp : ptsToUninit (spF + 0x08#64) 0x5c =
      (ptsToUninit (spF + 0x08#64) 4 ∗ ptsToUninit (spF + 0x0c#64) 16 ∗ ptsToUninit (spF + 0x1c#64) 16 ∗
        ptsToUninit (spF + 0x2c#64) 16 ∗ ptsToUninit (spF + 0x3c#64) 16 ∗ ptsToUninit (spF + 0x4c#64) 16 ∗
        ptsToUninit (spF + 0x5c#64) 8) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
      uninit_seg (spF + 0x08#64) [4, 16, 16, 16, 16, 16, 8]
  have hfe0_4 : ptsToUninit (spF + 0xfe0#64) 32 =
      (ptsToUninit (spF + 0xfe0#64) 11 ∗ ptsToUninit (spF + 0xfeb#64) 13 ∗
        ptsToUninit (spF + 0xff8#64) 7 ∗ ptsToUninit (spF + 0xfff#64) 1) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
      uninit_seg (spF + 0xfe0#64) [11, 13, 7, 1]
  sep_rw [Entails.of_eq h08_sp]; sep_rw [Entails.of_eq hfe0_4]; clear h08_sp hfe0_4
  let Ufe := ptsToUninit (spF + 0xfe0#64) 11 ∗ ptsToUninit (spF + 0xfeb#64) 13 ∗
    ptsToUninit (spF + 0xff8#64) 7 ∗ ptsToUninit (spF + 0xfff#64) 1
  let B0a := ptsToU32 (spF + 0x68#64) .full (drawWord tape1 0) ∗
    ptsToU32 (spF + 0x60#64) .full (drawWord tape1 1) ∗ ptsToU32 (spF + 0x5c#64) .full (drawWord tape1 2)
  let B0b := ptsToU32 (spF + 0x58#64) .full (drawWord tape1 3) ∗ ptsToU32 (spF + 0x54#64) .full (drawWord tape1 4) ∗
    ptsToU32 (spF + 0x50#64) .full (drawWord tape1 5) ∗ ptsToU32 (spF + 0x4c#64) .full (drawWord tape1 6)
  let B8a := ptsToU32 (spF + 0x48#64) .full (drawWord tape1 7) ∗ ptsToU32 (spF + 0x44#64) .full (drawWord tape1 8) ∗
    ptsToU32 (spF + 0x40#64) .full (drawWord tape1 9) ∗ ptsToU32 (spF + 0x3c#64) .full (drawWord tape1 10)
  let B8b := ptsToU32 (spF + 0x38#64) .full (drawWord tape1 11) ∗ ptsToU32 (spF + 0x34#64) .full (drawWord tape1 12) ∗
    ptsToU32 (spF + 0x30#64) .full (drawWord tape1 13) ∗ ptsToU32 (spF + 0x2c#64) .full (drawWord tape1 14)
  let B16a := ptsToU32 (spF + 0x28#64) .full (drawWord tape1 15) ∗ ptsToU32 (spF + 0x24#64) .full (drawWord tape1 16) ∗
    ptsToU32 (spF + 0x20#64) .full (drawWord tape1 17) ∗ ptsToU32 (spF + 0x1c#64) .full (drawWord tape1 18)
  let B16b := ptsToU32 (spF + 0x18#64) .full (drawWord tape1 19) ∗ ptsToU32 (spF + 0x14#64) .full (drawWord tape1 20) ∗
    ptsToU32 (spF + 0x10#64) .full (drawWord tape1 21) ∗ ptsToU32 (spF + 0x0c#64) .full (drawWord tape1 22)
  let OutA :=
    ptsToU8 (spF + 0xfe0#64) .full ((drawWord tape1 0).truncate 8) ∗
    ptsToU8 (spF + 0xfe1#64) .full ((drawWord tape1 1).truncate 8) ∗
    ptsToU8 (spF + 0xfe2#64) .full ((drawWord tape1 2).truncate 8) ∗
    ptsToU8 (spF + 0xfe3#64) .full ((drawWord tape1 3).truncate 8) ∗
    ptsToU8 (spF + 0xfe4#64) .full ((drawWord tape1 4).truncate 8) ∗
    ptsToU8 (spF + 0xfe5#64) .full ((drawWord tape1 5).truncate 8) ∗
    ptsToU8 (spF + 0xfe6#64) .full ((drawWord tape1 6).truncate 8) ∗
    ptsToU8 (spF + 0xfe7#64) .full ((drawWord tape1 7).truncate 8) ∗
    ptsToU8 (spF + 0xfe8#64) .full ((drawWord tape1 8).truncate 8) ∗
    ptsToU8 (spF + 0xfe9#64) .full ((drawWord tape1 9).truncate 8) ∗
    ptsToU8 (spF + 0xfea#64) .full ((drawWord tape1 10).truncate 8) ∗
    ptsToU8 (spF + 0xff8#64) .full ((drawWord tape1 24).truncate 8) ∗
    ptsToU8 (spF + 0xff9#64) .full ((drawWord tape1 25).truncate 8) ∗
    ptsToU8 (spF + 0xffa#64) .full ((drawWord tape1 26).truncate 8) ∗
    ptsToU8 (spF + 0xffb#64) .full ((drawWord tape1 27).truncate 8) ∗
    ptsToU8 (spF + 0xffc#64) .full ((drawWord tape1 28).truncate 8) ∗
    ptsToU8 (spF + 0xffd#64) .full ((drawWord tape1 29).truncate 8) ∗
    ptsToU8 (spF + 0xffe#64) .full ((drawWord tape1 30).truncate 8)
  refine Reaches.mono_pre (by dsimp only [spF, Ufe]; sep_perm)
    (bug06_coins_0_to_3 (rb0 := rb0) (rb := rb) (rem := rem) (dqTape := dqTape)
      (Keep := ptsToUninit (spF + 0x08#64) 4 ∗ ptsToUninit (spF + 0x0c#64) 16 ∗ ptsToUninit (spF + 0x1c#64) 16 ∗
        ptsToUninit (spF + 0x2c#64) 16 ∗ ptsToUninit (spF + 0x3c#64) 16 ∗ ptsToUninit (spF + 0x4c#64) 16 ∗ Ufe ∗ Keep)
      np1 tape1 hpl hctx hsp0 hf_le hrem hsp hsimd fun r4 hsp4 cs4 simd4 => ?_)
  refine Reaches.mono_pre (by dsimp only [spF, B0a]; sep_perm)
    (bug06_coins_4_to_7 (rb0 := rb0) (rb := r4) (rem := rem) (dqTape := dqTape)
      (Keep := B0a ∗ ptsToUninit (spF + 0x08#64) 4 ∗ ptsToUninit (spF + 0x0c#64) 16 ∗ ptsToUninit (spF + 0x1c#64) 16 ∗
        ptsToUninit (spF + 0x2c#64) 16 ∗ ptsToUninit (spF + 0x3c#64) 16 ∗ Ufe ∗ Keep)
      np1 tape1 hpl hctx hsp0 hf_le hrem hsp4 simd4 fun r8 hsp8 cs8 simd8 => ?_)
  replace cs8 := coinsFrameEq_trans cs4 cs8
  refine Reaches.mono_pre (by dsimp only [spF, B0a, B0b]; sep_perm)
    (bug06_coins_8_to_11 (rb0 := rb0) (rb := r8) (rem := rem) (dqTape := dqTape)
      (Keep := B0a ∗ B0b ∗ ptsToUninit (spF + 0x08#64) 4 ∗ ptsToUninit (spF + 0x0c#64) 16 ∗ ptsToUninit (spF + 0x1c#64) 16 ∗
        ptsToUninit (spF + 0x2c#64) 16 ∗ Ufe ∗ Keep)
      np1 tape1 hpl hctx hsp0 hf_le hrem hsp8 simd8 fun r12 hsp12 cs12 simd12 => ?_)
  replace cs12 := coinsFrameEq_trans cs8 cs12
  refine Reaches.mono_pre (by dsimp only [spF, B0a, B0b, B8a]; sep_perm)
    (bug06_coins_12_to_15 (rb0 := rb0) (rb := r12) (rem := rem) (dqTape := dqTape)
      (Keep := B0a ∗ B0b ∗ B8a ∗ ptsToUninit (spF + 0x08#64) 4 ∗ ptsToUninit (spF + 0x0c#64) 16 ∗
        ptsToUninit (spF + 0x1c#64) 16 ∗ Ufe ∗ Keep)
      np1 tape1 hpl hctx hsp0 hf_le hrem hsp12 simd12 fun r16 hsp16 cs16 simd16 => ?_)
  replace cs16 := coinsFrameEq_trans cs12 cs16
  refine Reaches.mono_pre (by dsimp only [spF, B0a, B0b, B8a, B8b]; sep_perm)
    (bug06_coins_16_to_19 (rb0 := rb0) (rb := r16) (rem := rem) (dqTape := dqTape)
      (Keep := B0a ∗ B0b ∗ B8a ∗ B8b ∗ ptsToUninit (spF + 0x08#64) 4 ∗ ptsToUninit (spF + 0x0c#64) 16 ∗ Ufe ∗ Keep)
      np1 tape1 hpl hctx hsp0 hf_le hrem hsp16 simd16 fun r20 hsp20 cs20 simd20 => ?_)
  replace cs20 := coinsFrameEq_trans cs16 cs20
  refine Reaches.mono_pre (by dsimp only [spF, B0a, B0b, B8a, B8b, B16a]; sep_perm)
    (bug06_coins_20_to_23 (rb0 := rb0) (rb := r20) (rem := rem) (dqTape := dqTape)
      (Keep := B0a ∗ B0b ∗ B8a ∗ B8b ∗ B16a ∗ ptsToUninit (spF + 0x08#64) 4 ∗ Ufe ∗ Keep)
      np1 tape1 hpl hctx hsp0 hf_le hrem hsp20 simd20 fun r24 hsp24 cs24 simd24 => ?_)
  replace cs24 := coinsFrameEq_trans cs20 cs24
  refine Reaches.mono_pre (by dsimp only [spF, B0a, B0b, B8a, B8b, B16a, B16b]; sep_perm)
    (bug06_coins_24_to_27 (rb0 := rb0) (rb := r24) (rem := rem) (dqTape := dqTape)
      (Keep := B0a ∗ B0b ∗ B8a ∗ B8b ∗ B16a ∗ B16b ∗ Ufe ∗ Keep)
      sretPtr np1 tape1 hpl hctx hsp0 hf_le hrem hsp24 (cs24.1.trans hx19) (cs24.2.1.trans hx20)
      (cs24.2.2.1.trans hx21) (cs24.2.2.2.trans hx29) simd24
      fun r28 hsp28 h19_28 h20_28 h21_28 h22_28 h25_28 h26_28 h29_28 simd28 => ?_)
  refine Reaches.mono_pre (by dsimp only [spF]; sep_perm)
    (bug06_coins_28_to_31 (rb0 := rb0) (rb := r28) (rem := rem) (dqTape := dqTape)
      (Keep := ptsToU32 (spF + 0x08#64) .full (drawWord tape1 23) ∗ B0a ∗ B0b ∗ B8a ∗ B8b ∗ B16a ∗ B16b ∗ Ufe ∗ Keep)
      sretPtr np1 tape1 hpl hctx hsp0 hf_le hrem hsp28 h19_28 h20_28 h21_28 h22_28 h25_28 h26_28 h29_28 simd28
      fun r32 hsp32 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 simd32 => ?_)
  let CS32 := CoinsState pl dqTape (np1 + BitVec.ofNat 64 (min tape1.length 128)) (tape1.drop 128)
  refine Reaches.mono_pre (by dsimp only [spF, B0a, B0b, B8a, Ufe, CS32]; sep_perm)
    (bug06_pack_part_a (rb0 := rb0) (r32 := r32) (rem := rem)
      (Keep := ptsToU32 (spF + 0x08#64) .full (drawWord tape1 23) ∗ B8b ∗ B16a ∗ B16b ∗
        ptsToU32 (spF + 0x1600#64) .full (drawWord tape1 31) ∗ ptsToUninit (spF + 0xfeb#64) 13 ∗
        ptsToUninit (spF + 0xfff#64) 1 ∗ CS32 ∗ Keep)
      sretPtr tape1 hctx hsp0 hf_le hsp32 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 simd32
      fun rMid hspM h0M h1M h19M h20M h21M h29M simdM => ?_)
  refine Reaches.mono_pre (by dsimp only [spF, B8b, B16a, B16b, OutA]; sep_perm)
    (bug06_pack_part_b (rb0 := rb0) (rMid := rMid) (rem := rem)
      (Keep := ptsToUninit (spF + 0x3c#64) 40 ∗ ptsToUninit (spF + 0x68#64) 4 ∗ OutA ∗ CS32 ∗ Keep)
      sretPtr tape1 hctx hsp0 hf_le hspM h0M h1M h19M h20M h21M h29M simdM
      fun rFac hspF h0 h1 h8 h19F h20F h21F h29F simdF => ?_)
  dsimp only [OutA, CS32]
  have hjoin32 := join_kem_coins_32 (spF + 0xfe0#64) tape1
  refine reaches_apply_sub (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using hjoin32)
    (by sep_frame; exact Entails.rfl) ?_
  have hm_all := uninit_seg (spF + 0x08#64) [52, 40] (N := 0x5c)
  exact Reaches.mono_pre
    (by rw [hm_all]; dsimp only [UninitSegments]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
    (hk rFac hspF h0 h1 h8 h19F h20F h21F h29F simdF)

private theorem reaches_reset_tail_994 {pc : BitVec 64} {P R : SepProp} {post : BitVec 64 → SepProp}
    (spF ctBuf secBuf : BitVec 64) {kpkRaw ctBs ssBs : List (BitVec 8)}
    (hkpk_len : kpkRaw.length = 1568) (hct_len : ctBs.length = 1568)
    (hperm : P ⊢ (ptsToUninit (spF + 0x994#64) 0x2c ∗ ptsTo (spF + 0x9c0#64) .full kpkRaw ∗
      ptsTo (spF + 0xfe0#64) .full ctBs ∗ ptsToU64 (spF + 0x1600#64) .full ctBuf ∗
      ptsToU64 (spF + 0x1608#64) .full 1568#64 ∗ ptsToUninit (spF + 0x1610#64) 1552 ∗
      ptsToU128 (spF + 0x1c20#64) .full (word128OfBytesLE ssBs 0) ∗
      ptsToU128 (spF + 0x1c30#64) .full (word128OfBytesLE (ssBs.drop 16) 0) ∗
      ptsTo (spF + 0x1c40#64) .full
        (leBytes128 (word128OfBytesLE ssBs 0) ++ leBytes128 (word128OfBytesLE (ssBs.drop 16) 0)) ∗
      ptsTo (spF + 0x1c60#64) .full (leBytes64 192#64 ++ leBytes64 secBuf) ∗
      ptsToU64 (spF + 0x1c70#64) .full 128#64 ∗ ptsToUninit (spF + 0x1c78#64) 0x18) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit (spF + 0x994#64) 0x12fc ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; dsimp only [ptsToU64, ptsToU128]
  refine reaches_forget_ptsTo_len (bs := kpkRaw) (spF + 0x9c0#64) 1568 hkpk_len (by sep_frame; exact Entails.rfl)
    (reaches_forget_ptsTo_len (bs := ctBs) (spF + 0xfe0#64) 1568 hct_len (by sep_frame; exact Entails.rfl)
      (reaches_forget_ptsTo_len (bs := leBytes64 ctBuf) (spF + 0x1600#64) 8 rfl (by sep_frame; exact Entails.rfl)
        (reaches_forget_ptsTo_len (bs := leBytes64 1568#64) (spF + 0x1608#64) 8 rfl (by sep_frame; exact Entails.rfl)
          (reaches_forget_ptsTo_len (bs := leBytes128 (word128OfBytesLE ssBs 0)) (spF + 0x1c20#64) 16 rfl (by sep_frame; exact Entails.rfl)
            (reaches_forget_ptsTo_len (bs := leBytes128 (word128OfBytesLE (ssBs.drop 16) 0)) (spF + 0x1c30#64) 16 rfl (by sep_frame; exact Entails.rfl)
              (reaches_forget_ptsTo_len (bs := leBytes128 (word128OfBytesLE ssBs 0) ++ leBytes128 (word128OfBytesLE (ssBs.drop 16) 0))
                  (spF + 0x1c40#64) 32 rfl (by sep_frame; exact Entails.rfl)
                (reaches_forget_ptsTo_len (bs := leBytes64 192#64 ++ leBytes64 secBuf) (spF + 0x1c60#64) 16 rfl (by sep_frame; exact Entails.rfl)
                  (reaches_forget_ptsTo_len (bs := leBytes64 128#64) (spF + 0x1c70#64) 8 rfl (by sep_frame; exact Entails.rfl) ?_))))))))
  have hm994 := uninit_seg (spF + 0x994#64) [0x2c, 1568, 1568, 8, 8, 1552, 16, 16, 32, 16, 8, 0x18] (N := 0x12fc)
  exact Reaches.mono_pre
    (by rw [hm994]; dsimp only [UninitSegments]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm) hk

set_option maxHeartbeats 400000 in
private theorem bug06_derive_1000_to_1028 {Rest : SepProp} {rb0 rD0 : MachineRegs}
    {rem paS saS : Nat} {post : BitVec 64 → SepProp}
    (sretPtr ctPtr ctLen ctBuf secBuf : BitVec 64)
    (kpkRaw ctBs ssBs dh1 dh2 dh3 : List (BitVec 8))
    (hpl : Bug06InitPlacement pl) (hctx : Bug06InitCtx pl ctx) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 128 + m.freeStackNeed + pops.callStack ≤ rem)
    (hkpk_len : kpkRaw.length = 1568) (hct_len : ctBs.length = 1568) (hss_len : ssBs.length = 32)
    (hsec_len : (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3).length = 128)
    (hsec_ne : secBuf ≠ 0#64) (hsec_bnd : secBuf.toNat + 192 ≤ 2 ^ 64)
    (hsp : rD0.sp = rb0.sp - 7408#64) (hx19 : rD0.x19 = sretPtr)
    (hx20 : rD0.x20 = (rb0.sp - 7408#64) + 0x348#64) (hx21 : rD0.x21 = (rb0.sp - 7408#64) + 0x388#64)
    (hx25 : rD0.x25 = secBuf) (hx27 : rD0.x27 = 192#64) (hx28 : rD0.x28 = 128#64)
    (hx29 : rD0.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 rD0)
    (hok : ∀ rEnd : MachineRegs, let spF := rb0.sp - 7408#64
      let (rk, ck, pqrKey) := pops.deriveKeys (initBuildSecrets dh1 dh2 dh3 none ssBs)
      rEnd.sp = spF → rEnd.x19 = sretPtr → rEnd.x20 = spF + 0x348#64 →
      rEnd.x21 = spF + 0x388#64 → rEnd.x29 = spF + 0x1c90#64 → SimdCsEq rb0 rEnd →
      Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0x1028#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow spF rem ∗ ptsToUninit spF 0x60 ∗
          ptsToU64 (spF + 0x60#64) .full ctPtr ∗ ptsToU64 (spF + 0x68#64) .full ctLen ∗
          HandshakeKeysAt (spF + 0x930#64) .full rk ck pqrKey ∗
          ptsToUninit (spF + 0x994#64) 0x12fc ∗ m.Heap paS saS ∗ Rest) post) :
    let spF := rb0.sp - 7408#64
    let secPrefix := List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3
    Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0x1000#64)
      (ctx ∗ regsOwn rD0 ∗ StackBelow spF rem ∗ ptsToUninit spF 8 ∗ ptsToUninit (spF + 0x08#64) 0x58 ∗
        ptsTo (spF + 0x60#64) .full (leBytes64 ctPtr ++ leBytes64 ctLen) ∗
        ptsToUninit (spF + 0x930#64) 100 ∗ ptsToUninit (spF + 0x994#64) 0x2c ∗
        ptsTo (spF + 0x9c0#64) .full kpkRaw ∗ ptsTo (spF + 0xfe0#64) .full ctBs ∗
        ptsToU64 (spF + 0x1600#64) .full ctBuf ∗ ptsToU64 (spF + 0x1608#64) .full 1568#64 ∗
        ptsToUninit (spF + 0x1610#64) 1552 ∗
        ptsToU128 (spF + 0x1c20#64) .full (word128OfBytesLE ssBs 0) ∗
        ptsToU128 (spF + 0x1c30#64) .full (word128OfBytesLE (ssBs.drop 16) 0) ∗
        ptsTo (spF + 0x1c40#64) .full
          (leBytes128 (word128OfBytesLE ssBs 0) ++ leBytes128 (word128OfBytesLE (ssBs.drop 16) 0)) ∗
        ptsTo (spF + 0x1c60#64) .full (leBytes64 192#64 ++ leBytes64 secBuf) ∗
        ptsToU64 (spF + 0x1c70#64) .full 128#64 ∗ ptsToUninit (spF + 0x1c78#64) 0x18 ∗
        ptsTo secBuf .full secPrefix ∗
        ptsTo (secBuf + 128#64) .full
          (leBytes128 (word128OfBytesLE ssBs 0) ++ leBytes128 (word128OfBytesLE (ssBs.drop 16) 0)) ∗
        ptsToUninit (secBuf + 160#64) 32 ∗ m.Block secBuf 192 ∗ m.Heap paS saS ∗ Rest) post := by
  have _ := hctx.initiate
  have _ := hpl.no_veneers bug06InitiateAtom.id 0x1010
  have _ := hpl.no_veneers bug06InitiateAtom.id 0x1024
  have _ := hsp0; have _ := hf_le; have _ := hrem; have _ := hsec_ne; have _ := hsec_bnd
  intro spF secPrefix
  have hsec_join : (ptsTo secBuf .full secPrefix ∗ ptsTo (secBuf + 128#64) .full
      (leBytes128 (word128OfBytesLE ssBs 0) ++ leBytes128 (word128OfBytesLE (ssBs.drop 16) 0))) =
      ptsTo secBuf .full (initBuildSecrets dh1 dh2 dh3 none ssBs) := by
    rw [← ptsToU128_pair_eq, ← split32_qpair _ .full _ hss_len]
    have ha := (ptsTo_append (addr := secBuf) (dq := .full) (bs1 := secPrefix) (bs2 := ssBs)
      (by rw [hsec_len, hss_len]; decide)).symm
    rw [show BitVec.ofNat 64 secPrefix.length = 128#64 by rw [hsec_len]] at ha
    simpa only [initBuildSecrets, Option.getD_none, List.append_nil] using ha
  sep_rw [Entails.of_eq hsec_join]
  have hsecrets_len : (initBuildSecrets dh1 dh2 dh3 none ssBs).length = 160 := by
    change (secPrefix ++ [] ++ ssBs).length = 160
    rw [List.append_nil, List.length_append, hsec_len, hss_len]
  rw [regs_eq_of_fields rD0
    ({ rD0 with
        sp := spF, x19 := sretPtr, x20 := spF + 0x348#64, x21 := spF + 0x388#64,
        x25 := secBuf, x27 := 192#64, x28 := 128#64, x29 := spF + 0x1c90#64 })
    (h19 := hx19) (h20 := hx20) (h21 := hx21) (h25 := hx25) (h27 := hx27)
    (h28 := hx28) (h29 := hx29) (hsp := hsp)]; dsimp only [spF]
  sym_steps to 0x1010; sym_bind_regs rDer
  rw [regs_eq_of_fields rDer
    { rDer with x1 := BitVec.ofNat 64 (initBuildSecrets dh1 dh2 dh3 none ssBs).length }
    (h1 := by dsimp only [rDer]; rw [hsecrets_len])]
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (hproto.handshake_keys_derive_ok ((rb0.sp - 7408#64) + 0x930#64) secBuf .full
    (initBuildSecrets dh1 dh2 dh3 none ssBs) paS saS)
  have hcsD := ‹CalleeSavedPreserved _ _›
  refine reaches_forget_ptsTo_len (bs := initBuildSecrets dh1 dh2 dh3 none ssBs) secBuf 160
      hsecrets_len (by sep_frame; exact Entails.rfl)
    (reaches_merge_uninit secBuf 160 32 (by decide) (by sep_frame; exact Entails.rfl) ?_)
  (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x1024
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (dealloc_no_refund_in_rt_ctx m secBuf 192 paS saS hpl.runtime hs.runtimeCtx hm)
  have hcsF3 := ‹CalleeSavedPreserved _ _›; sym_bind_regs rEnd
  refine reaches_reset_tail_994 (rb0.sp - 7408#64) ctBuf secBuf hkpk_len hct_len
      (by sep_frame; exact Entails.rfl)
    (reaches_merge_uninit (rb0.sp - 7408#64) 8 0x58 (by decide) (by sep_frame; exact Entails.rfl) ?_)
  simp only [Nat.reduceAdd, ← ptsToU64_pair_eq ((rb0.sp - 7408#64) + 0x60#64), BitVec.add_assoc, BitVec.reduceAdd]
  exact Reaches.mono_pre (by sep_perm)
    (hok rEnd rfl rfl rfl rfl rfl (simdCsEq_of_cs (simdCsEq_v8_15 (simdCsEq_of_cs (simdCsEq_v8_15 hsimd) hcsD)) hcsF3))

set_option maxHeartbeats 400000 in
private theorem bug06_post_serialize_fb8_to_1028 {Rest : SepProp} {rb0 rSer : MachineRegs}
    {rem paS saS : Nat} {post : BitVec 64 → SepProp}
    (sretPtr ctPtr ctLen ctBuf ssBuf secBuf : BitVec 64)
    (kpkRaw ctBs ssBs dh1 dh2 dh3 : List (BitVec 8))
    (hpl : Bug06InitPlacement pl) (hctx : Bug06InitCtx pl ctx) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 128 + m.freeStackNeed + pops.callStack ≤ rem)
    (hkpk_len : kpkRaw.length = 1568) (hct_len : ctBs.length = 1568) (hss_len : ssBs.length = 32)
    (hsec_len : (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3).length = 128)
    (hsec_ne : secBuf ≠ 0#64) (hsec_bnd : secBuf.toNat + 192 ≤ 2 ^ 64)
    (hct_ne : ctBuf ≠ 0#64) (hss_ne : ssBuf ≠ 0#64) (hss_bnd : ssBuf.toNat + 32 ≤ 2 ^ 64)
    (hsp : rSer.sp = rb0.sp - 7408#64) (hx0 : rSer.x0 = ctPtr) (hx1 : rSer.x1 = ctLen)
    (hx19 : rSer.x19 = sretPtr) (hx20 : rSer.x20 = (rb0.sp - 7408#64) + 0x348#64)
    (hx21 : rSer.x21 = (rb0.sp - 7408#64) + 0x388#64) (hx25 : rSer.x25 = ctBuf)
    (hx26 : rSer.x26 = ssBuf) (hx29 : rSer.x29 = (rb0.sp - 7408#64) + 0x1c90#64)
    (hsimd : SimdCsEq rb0 rSer)
    (hok : ∀ rEnd : MachineRegs, let spF := rb0.sp - 7408#64
      let (rk, ck, pqrKey) := pops.deriveKeys (initBuildSecrets dh1 dh2 dh3 none ssBs)
      rEnd.sp = spF → rEnd.x19 = sretPtr → rEnd.x20 = spF + 0x348#64 →
      rEnd.x21 = spF + 0x388#64 → rEnd.x29 = spF + 0x1c90#64 → SimdCsEq rb0 rEnd →
      Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0x1028#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow spF rem ∗ ptsToUninit spF 0x60 ∗
          ptsToU64 (spF + 0x60#64) .full ctPtr ∗ ptsToU64 (spF + 0x68#64) .full ctLen ∗
          HandshakeKeysAt (spF + 0x930#64) .full rk ck pqrKey ∗
          ptsToUninit (spF + 0x994#64) 0x12fc ∗ m.Heap paS saS ∗ Rest) post) :
    let spF := rb0.sp - 7408#64
    let secPrefix := List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3
    Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0xfb8#64)
      (ctx ∗ regsOwn rSer ∗ StackBelow spF rem ∗ ptsToUninit spF 8 ∗ ptsToUninit (spF + 0x08#64) 0x58 ∗
        ptsToUninit (spF + 0x60#64) 8 ∗ ptsToUninit (spF + 0x68#64) 8 ∗
        ptsToUninit (spF + 0x930#64) 100 ∗ ptsToUninit (spF + 0x994#64) 0x2c ∗
        ptsTo (spF + 0x9c0#64) .full kpkRaw ∗ ptsTo (spF + 0xfe0#64) .full ctBs ∗
        ptsToU64 (spF + 0x1600#64) .full ctBuf ∗ ptsToU64 (spF + 0x1608#64) .full 1568#64 ∗
        ptsToUninit (spF + 0x1610#64) 1552 ∗
        ptsToU128 (spF + 0x1c20#64) .full (word128OfBytesLE ssBs 0) ∗
        ptsToU128 (spF + 0x1c30#64) .full (word128OfBytesLE (ssBs.drop 16) 0) ∗
        ptsTo (spF + 0x1c40#64) .full
          (leBytes128 (word128OfBytesLE ssBs 0) ++ leBytes128 (word128OfBytesLE (ssBs.drop 16) 0)) ∗
        ptsTo (spF + 0x1c60#64) .full (leBytes64 192#64 ++ leBytes64 secBuf) ∗
        ptsToU64 (spF + 0x1c70#64) .full 128#64 ∗ ptsToUninit (spF + 0x1c78#64) 0x18 ∗
        ptsToUninit ctBuf 1568 ∗ m.Block ctBuf 1568 ∗
        ptsTo ssBuf .full
          (leBytes128 (word128OfBytesLE ssBs 0) ++ leBytes128 (word128OfBytesLE (ssBs.drop 16) 0)) ∗
        m.Block ssBuf 32 ∗ ptsTo secBuf .full secPrefix ∗ ptsToUninit (secBuf + 128#64) 64 ∗
        m.Block secBuf 192 ∗ m.Heap paS saS ∗ Rest) post := by
  have _ := hctx.initiate
  have _ := hpl.no_veneers bug06InitiateAtom.id 0xfc8
  have _ := hpl.no_veneers bug06InitiateAtom.id 0xffc
  have _ := hsp0; have _ := hf_le; have _ := hrem; have _ := hct_ne; have _ := hss_ne; have _ := hss_bnd
  intro spF secPrefix
  rw [regs_eq_of_fields rSer
    ({ rSer with
        sp := spF, x0 := ctPtr, x1 := ctLen, x19 := sretPtr, x20 := spF + 0x348#64,
        x21 := spF + 0x388#64, x25 := ctBuf, x26 := ssBuf, x29 := spF + 0x1c90#64 })
    (h0 := hx0) (h1 := hx1) (h19 := hx19) (h20 := hx20) (h21 := hx21) (h25 := hx25)
    (h26 := hx26) (h29 := hx29) (hsp := hsp)]; dsimp only [spF]
  refine reaches_merge_uninit ((rb0.sp - 7408#64) + 0x60#64) 8 8 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  simp only [Nat.reduceAdd]; sym_steps to 0xfc8
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (dealloc_no_refund_in_rt_ctx m ctBuf 1568 paS saS hpl.runtime hs.runtimeCtx hm)
  have hcsF1 := ‹CalleeSavedPreserved _ _›
  have hsec_uninit : ptsToUninit (secBuf + 128#64) 64 =
      (ptsToUninit (secBuf + 128#64) 32 ∗ ptsToUninit (secBuf + 160#64) 32) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
      uninit_seg (secBuf + 128#64) [32, 32]
  sep_rw [Entails.of_eq hsec_uninit]
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_steps to 0xffc
  sep_rw [Entails.of_eq (show ptsTo ssBuf .full
      (leBytes128 (word128OfBytesLE ssBs 0) ++ leBytes128 (word128OfBytesLE (ssBs.drop 16) 0)) =
      ptsTo ssBuf .full ssBs by rw [← ptsToU128_pair_eq, ← split32_qpair ssBuf .full ssBs hss_len])]
  refine reaches_forget_ptsTo_len (bs := ssBs) ssBuf 32 hss_len (by sep_frame; exact Entails.rfl) ?_
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (dealloc_no_refund_in_rt_ctx m ssBuf 32 paS saS hpl.runtime hs.runtimeCtx hm)
  have hcsF2 := ‹CalleeSavedPreserved _ _›; sym_bind_regs rD0
  exact Reaches.mono_pre (by sep_perm)
    (bug06_derive_1000_to_1028 (rb0 := rb0) (rD0 := rD0) (rem := rem) (paS := paS) (saS := saS) (Rest := Rest)
      sretPtr ctPtr ctLen ctBuf secBuf kpkRaw ctBs ssBs dh1 dh2 dh3
      hpl hctx hm hproto hs hsp0 hf_le hrem hkpk_len hct_len hss_len hsec_len hsec_ne hsec_bnd
      rfl rfl rfl rfl rfl rfl rfl rfl
      (simdCsEq_of_cs (simdCsEq_v8_15 (simdCsEq_of_cs (simdCsEq_v8_15 hsimd) hcsF1)) hcsF2) hok)

set_option maxHeartbeats 400000 in
private theorem bug06_encaps_f7c_to_fb8 {KeepFf0 : SepProp} {rb0 rSs : MachineRegs}
    {rem pa3a sa3a : Nat} {post : BitVec 64 → SepProp}
    (sretPtr ssBuf : BitVec 64) (ctBs : List (BitVec 8))
    (hpl : Bug06InitPlacement pl) (hctx : Bug06InitCtx pl ctx) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 128 + m.mallocStackNeed + m.freeStackNeed + pops.callStack ≤ rem)
    (hct_len : ctBs.length = 1568) (hpa3a : 415744 ≤ pa3a) (hsa3a : 64 ≤ sa3a)
    (hsp : rSs.sp = rb0.sp - 7408#64) (hx19 : rSs.x19 = sretPtr)
    (hx20 : rSs.x20 = (rb0.sp - 7408#64) + 0x348#64) (hx21 : rSs.x21 = (rb0.sp - 7408#64) + 0x388#64)
    (hx26 : rSs.x26 = ssBuf) (hx29 : rSs.x29 = (rb0.sp - 7408#64) + 0x1c90#64)
    (hsimd : SimdCsEq rb0 rSs)
    (hokFf0 : ∀ (ctPtr ctLen ctBuf : BitVec 64) paS saS (rSer : MachineRegs),
      let spF := rb0.sp - 7408#64
      ctBuf ≠ 0#64 → pa3a - 415744 ≤ paS → sa3a - 64 ≤ saS → rSer.sp = spF →
      rSer.x0 = ctPtr → rSer.x1 = ctLen → rSer.x19 = sretPtr →
      rSer.x20 = spF + 0x348#64 → rSer.x21 = spF + 0x388#64 → rSer.x25 = ctBuf →
      rSer.x26 = ssBuf → rSer.x29 = spF + 0x1c90#64 → SimdCsEq rb0 rSer →
      Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0xfb8#64)
        (ctx ∗ regsOwn rSer ∗ StackBelow spF rem ∗ ptsTo (spF + 0xfe0#64) .full ctBs ∗
          ptsToU64 (spF + 0x1600#64) .full ctBuf ∗ ptsToU64 (spF + 0x1608#64) .full 1568#64 ∗
          ptsToUninit (spF + 0x1610#64) 1552 ∗ BoxSliceRegsOwn m.Block ctPtr ctLen (8#8 :: ctBs) ∗
          ptsToUninit ctBuf 1568 ∗ m.Block ctBuf 1568 ∗ m.Heap paS saS ∗ KeepFf0) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0xf7c#64)
      (ctx ∗ regsOwn rSs ∗ StackBelow spF rem ∗ ptsTo (spF + 0xfe0#64) .full ctBs ∗
        ptsTo (spF + 0x1600#64) .full ctBs ∗ m.Heap pa3a sa3a ∗ KeepFf0) post := by
  have _ := hctx.initiate
  have _ := hpl.no_veneers bug06InitiateAtom.id 0xf7c
  have _ := hpl.no_veneers bug06InitiateAtom.id 0xf88
  have _ := hpl.no_veneers bug06InitiateAtom.id 0xfa0
  have _ := hpl.no_veneers bug06InitiateAtom.id 0xfb4
  have _ := hsp0; have _ := hf_le; have _ := hrem
  have h2_eq : 2 * 207872 = 415744 := by clear * -; omega
  obtain ⟨C, hC_mc, hC2, hpa3a_C⟩ :
      ∃ C, (∀ req, req ≤ 1600 → mallocPhysCost req ≤ C) ∧
        (∀ x y, x - 415744 ≤ y ↔ x - 2 * C ≤ y) ∧ 2 * C ≤ pa3a :=
    ⟨207872, fun _ => mallocPhysCost_le_of_le_1600, fun _ _ => by rw [h2_eq], by rw [h2_eq]; exact hpa3a⟩
  clear h2_eq hpa3a; intro spF; dsimp only [spF]
  rw [regs_eq_of_fields rSs
    ({ rSs with
        sp := rb0.sp - 7408#64, x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x348#64,
        x21 := (rb0.sp - 7408#64) + 0x388#64, x26 := ssBuf, x29 := (rb0.sp - 7408#64) + 0x1c90#64 })
    (h19 := hx19) (h20 := hx20) (h21 := hx21) (h26 := hx26) (h29 := hx29) (hsp := hsp)]
  sym_call (rust_no_alloc_shim_in_runtime_ctx hpl.runtime hs.runtimeCtx)
  have hcsS2 := ‹CalleeSavedPreserved _ _›
  sym_steps to 0xf88; sym_bind_regs rReq2
  rw [regs_eq_of_fields rReq2 { rReq2 with x0 := 1568#64, x1 := 1#64 } (h0 := rfl) (h1 := rfl)]
  have hpa_1568 : mallocPhysCost 1568 ≤ pa3a := Nat.le_trans (hC_mc 1568 (by decide)) (by omega)
  have hsa_1568 : mallocSlotsCost 1568 ≤ sa3a := Nat.le_trans (mallocSlotsCost_le_32 1568) (by clear hpa_1568; omega)
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (rust_alloc_in_runtime_ctx m pa3a sa3a hpl.runtime hs.runtimeCtx hm)
  have _ : True := by have _ := hpa_1568; have _ := hsa_1568; trivial
  have hcsA2 := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨hct_ne, _, _, hct_bnd0⟩
  have hct_bnd : _ + 1568 ≤ 2 ^ 64 := Nat.add_le_add_right hct_bnd0 1568
  have hpa3b_ge : pa3a - C ≤ pa3a - mallocPhysCost 1568 := Nat.sub_le_sub_left (hC_mc 1568 (by decide)) pa3a
  have hsa3b_ge : sa3a - 32 ≤ sa3a - mallocSlotsCost 1568 := Nat.sub_le_sub_left (mallocSlotsCost_le_32 1568) sa3a
  generalize hpa3b_eq : pa3a - mallocPhysCost 1568 = pa3b at hpa3b_ge ⊢
  generalize hsa3b_eq : sa3a - mallocSlotsCost 1568 = sa3b at hsa3b_ge ⊢
  clear hpa_1568 hsa_1568 hpa3b_eq hsa3b_eq
  (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_branch hz2
  · exact False.elim (hct_ne (beq_iff_eq.mp hz2))
  · sym_steps to 0xfa0; sym_bind_regs rMc2
    have hmc2_ne : rMc2.x0 ≠ 0#64 := hct_ne
    have hdst_mc2 : rMc2.x0.toNat + (BitVec.ofNat 64 ctBs.length).toNat ≤ 2 ^ 64 := by rw [hct_len]; exact hct_bnd
    have hsrc_mc2 : rMc2.x1.toNat + (BitVec.ofNat 64 ctBs.length).toNat ≤ 2 ^ 64 := by
      dsimp only [rMc2]; simp [hct_len]; bv_omega
    have hlen_mc2 : ctBs.length = (BitVec.ofNat 64 ctBs.length).toNat := by simp [hct_len]
    rw [regs_eq_of_fields rMc2 { rMc2 with x2 := BitVec.ofNat 64 ctBs.length }
      (h2 := by dsimp only [rMc2]; simp [hct_len])]
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (memcpy_uninit_ctx_ok .full ctBs hpl.sym_memcpy hctx.memcpy)
    have hcsMc2 := ‹CalleeSavedPreserved _ _›
    refine reaches_forget_ptsTo_len (bs := ctBs) ((rb0.sp - 7408#64) + 0x1600#64) 1568 hct_len
      (by sep_frame; exact Entails.rfl) ?_
    have h1600_hdr : ptsToUninit ((rb0.sp - 7408#64) + 0x1600#64) 1568 =
        (ptsToUninit ((rb0.sp - 7408#64) + 0x1600#64) 8 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1608#64) 8 ∗
          ptsToUninit ((rb0.sp - 7408#64) + 0x1610#64) 1552) := by
      simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
        uninit_seg ((rb0.sp - 7408#64) + 0x1600#64) [8, 8, 1552]
    sep_rw [Entails.of_eq h1600_hdr]
    (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0xfb4
    have hser_pa : mallocPhysCost 1569 ≤ pa3b := Nat.le_trans (hC_mc 1569 (by decide)) (by omega)
    have hser_sa : mallocSlotsCost 1569 ≤ sa3b := Nat.le_trans (mallocSlotsCost_le_32 1569) (by clear hser_pa; omega)
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (kem_ct_serialize_borrowed_ok hproto ((rb0.sp - 7408#64) + 0x1600#64) rMc2.x0 hct_len pa3b sa3b)
    (have _ : True := by have _ := hser_pa; have _ := hser_sa; trivial); clear hser_pa hser_sa
    have hcsSer := ‹CalleeSavedPreserved _ _›; sym_bind_regs rSer
    have hpa3c_ge : pa3b - C ≤ pa3b - mallocPhysCost 1569 := Nat.sub_le_sub_left (hC_mc 1569 (by decide)) pa3b
    have hsa3c_ge : sa3b - 32 ≤ sa3b - mallocSlotsCost 1569 := Nat.sub_le_sub_left (mallocSlotsCost_le_32 1569) sa3b
    generalize hpa3c_eq : pa3b - mallocPhysCost 1569 = pa3c at hpa3c_ge ⊢
    generalize hsa3c_eq : sa3b - mallocSlotsCost 1569 = sa3c at hsa3c_ge ⊢
    clear hpa3c_eq hsa3c_eq
    refine reaches_forget_ptsTo_len (bs := ctBs) rMc2.x0 1568 hct_len (by sep_frame; exact Entails.rfl) ?_
    exact Reaches.mono_pre (by sep_perm)
      (hokFf0 rSer.x0 rSer.x1 rMc2.x0 pa3c sa3c rSer hmc2_ne (hC2 _ _ |>.mpr (by omega)) (by omega)
        rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (simdCsEq_of_cs (simdCsEq_v8_15 (simdCsEq_of_cs (simdCsEq_v8_15 (simdCsEq_of_cs (simdCsEq_v8_15
          (simdCsEq_of_cs hsimd hcsS2)) hcsA2)) hcsMc2)) hcsSer))

set_option maxHeartbeats 400000 in
private theorem bug06_encaps_f38_to_fb8 {KeepEnc : SepProp} {rb0 rFac : MachineRegs}
    {rem pa3 sa3 : Nat} {post : BitVec 64 → SepProp}
    (sretPtr : BitVec 64) (kpkRaw tape1 : List (BitVec 8))
    (hpl : Bug06InitPlacement pl) (hctx : Bug06InitCtx pl ctx) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 128 + m.mallocStackNeed + m.freeStackNeed + pops.callStack ≤ rem)
    (hkpk_len : kpkRaw.length = 1568)
    (henc_ok : pops.allowSampleNttExcuse ∨ Kyber1024EncapsTerminates kpkRaw)
    (hpa3 : 623616 ≤ pa3) (hsa3 : 96 ≤ sa3)
    (hF_sp : rFac.sp = rb0.sp - 7408#64) (hF_0 : rFac.x0 = (rb0.sp - 7408#64) + 0x9c0#64)
    (hF_1 : rFac.x1 = (rb0.sp - 7408#64) + 0xfe0#64) (hF_8 : rFac.x8 = (rb0.sp - 7408#64) + 0x1600#64)
    (hF_19 : rFac.x19 = sretPtr) (hF_20 : rFac.x20 = (rb0.sp - 7408#64) + 0x348#64)
    (hF_21 : rFac.x21 = (rb0.sp - 7408#64) + 0x388#64) (hF_29 : rFac.x29 = (rb0.sp - 7408#64) + 0x1c90#64)
    (hF_simd : SimdCsEq rb0 rFac)
    (hokEnc : ∀ (ctPtr ctLen ctBuf ssBuf : BitVec 64) paS saS (rSer : MachineRegs),
      let spF := rb0.sp - 7408#64
      let (ctBs, ssBs) := pops.kyberEncaps kpkRaw (initKemCoins tape1)
      Kyber1024EncapsTerminates kpkRaw → ctBs.length = 1568 → ssBs.length = 32 →
      ctBuf ≠ 0#64 → ssBuf ≠ 0#64 → ssBuf.toNat + 32 ≤ 2 ^ 64 →
      pa3 - 623616 ≤ paS → sa3 - 96 ≤ saS → rSer.sp = spF → rSer.x0 = ctPtr → rSer.x1 = ctLen →
      rSer.x19 = sretPtr → rSer.x20 = spF + 0x348#64 → rSer.x21 = spF + 0x388#64 →
      rSer.x25 = ctBuf → rSer.x26 = ssBuf → rSer.x29 = spF + 0x1c90#64 → SimdCsEq rb0 rSer →
      Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0xfb8#64)
        (ctx ∗ regsOwn rSer ∗ StackBelow spF rem ∗ ptsTo (spF + 0x9c0#64) .full kpkRaw ∗
          ptsTo (spF + 0xfe0#64) .full ctBs ∗ ptsToU64 (spF + 0x1600#64) .full ctBuf ∗
          ptsToU64 (spF + 0x1608#64) .full 1568#64 ∗ ptsToUninit (spF + 0x1610#64) 1552 ∗
          ptsToU128 (spF + 0x1c20#64) .full (word128OfBytesLE ssBs 0) ∗
          ptsToU128 (spF + 0x1c30#64) .full (word128OfBytesLE (ssBs.drop 16) 0) ∗
          ptsTo (spF + 0x1c40#64) .full
            (leBytes128 (word128OfBytesLE ssBs 0) ++ leBytes128 (word128OfBytesLE (ssBs.drop 16) 0)) ∗
          BoxSliceRegsOwn m.Block ctPtr ctLen (8#8 :: ctBs) ∗
          ptsToUninit ctBuf 1568 ∗ m.Block ctBuf 1568 ∗
          ptsTo ssBuf .full
            (leBytes128 (word128OfBytesLE ssBs 0) ++ leBytes128 (word128OfBytesLE (ssBs.drop 16) 0)) ∗
          m.Block ssBuf 32 ∗ m.Heap paS saS ∗ KeepEnc) post)
    (hmlkem : pops.allowMlKem := by trivial) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0xf38#64)
      (ctx ∗ regsOwn rFac ∗ StackBelow spF rem ∗ ptsTo (spF + 0x9c0#64) .full kpkRaw ∗
        ptsTo (spF + 0xfe0#64) .full (initKemCoins tape1) ∗
        ptsToUninit (spF + 0x1000#64) 0x600 ∗ ptsToUninit (spF + 0x1600#64) 4 ∗
        ptsToUninit (spF + 0x1604#64) 1596 ∗ ptsToUninit (spF + 0x1c40#64) 32 ∗
        m.Heap pa3 sa3 ∗ KeepEnc) post := by
  have _ := hctx.initiate
  have _ := hpl.no_veneers bug06InitiateAtom.id 0xf38
  have _ := hpl.no_veneers bug06InitiateAtom.id 0xf4c
  have _ := hpl.no_veneers bug06InitiateAtom.id 0xf5c
  have _ := hpl.no_veneers bug06InitiateAtom.id 0xf68
  have _ := hsp0; have _ := hf_le; have _ := hrem
  have h3_eq : 3 * 207872 = 623616 := by clear * -; omega
  have h2_eq : 2 * 207872 = 415744 := by clear * -; omega
  obtain ⟨C, hC_mc, hC1_207, hC2_le, hpa3_C⟩ :
      ∃ C, (∀ req, req ≤ 1600 → mallocPhysCost req ≤ C) ∧ (∀ x y, x - C ≤ y → x - 207872 ≤ y) ∧
        (∀ y, 2 * C ≤ y → 415744 ≤ y) ∧ 3 * C ≤ pa3 :=
    ⟨207872, fun _ => mallocPhysCost_le_of_le_1600, fun _ _ h => h,
      fun _ h => by rwa [← h2_eq], by rw [h3_eq]; exact hpa3⟩
  clear h3_eq h2_eq hpa3; intro spF; dsimp only [spF]
  refine reaches_merge_uninit ((rb0.sp - 7408#64) + 0x1600#64) 4 1596 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  simp only [Nat.reduceAdd]
  rw [regs_eq_of_fields rFac
    ({ rFac with
        sp := rb0.sp - 7408#64, x0 := (rb0.sp - 7408#64) + 0x9c0#64,
        x1 := (rb0.sp - 7408#64) + 0xfe0#64, x8 := (rb0.sp - 7408#64) + 0x1600#64,
        x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x348#64,
        x21 := (rb0.sp - 7408#64) + 0x388#64, x29 := (rb0.sp - 7408#64) + 0x1c90#64 })
    (h0 := hF_0) (h1 := hF_1) (h8 := hF_8) (h19 := hF_19) (h20 := hF_20)
    (h21 := hF_21) (h29 := hF_29) (hsp := hF_sp)]
  by_cases hterm : Kyber1024EncapsTerminates kpkRaw
  · (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (hproto.kyber_encaps_ok hmlkem ((rb0.sp - 7408#64) + 0x1600#64)
      ((rb0.sp - 7408#64) + 0x9c0#64) ((rb0.sp - 7408#64) + 0xfe0#64) .full .full kpkRaw (initKemCoins tape1))
    have hcsE := ‹CalleeSavedPreserved _ _›
    let ctBs := (pops.kyberEncaps kpkRaw (initKemCoins tape1)).1
    let ssBs := (pops.kyberEncaps kpkRaw (initKemCoins tape1)).2
    obtain ⟨hct_len0, hss_len0⟩ := hproto.encaps_len kpkRaw (initKemCoins tape1) hkpk_len (initKemCoins_length tape1)
    have hct_len : ctBs.length = 1568 := hct_len0
    have hss_len : ssBs.length = 32 := hss_len0
    clear hct_len0 hss_len0
    have h1600_sp : ptsTo ((rb0.sp - 7408#64) + 0x1600#64) .full (ctBs ++ ssBs) =
        (ptsTo ((rb0.sp - 7408#64) + 0x1600#64) .full ctBs ∗ ptsTo ((rb0.sp - 7408#64) + 0x1c20#64) .full ssBs) := by
      have ha := ptsTo_append (addr := (rb0.sp - 7408#64) + 0x1600#64) (dq := .full)
        (bs1 := ctBs) (bs2 := ssBs) (by simp [hct_len, hss_len])
      rw [show BitVec.ofNat 64 ctBs.length = 0x620#64 by simp [hct_len],
        show ((rb0.sp - 7408#64) + 0x1600#64) + 0x620#64 = (rb0.sp - 7408#64) + 0x1c20#64 by bv_omega] at ha
      exact ha
    sep_rw [Entails.of_eq h1600_sp]
    refine reaches_forget_ptsTo_len (bs := initKemCoins tape1) ((rb0.sp - 7408#64) + 0xfe0#64) 32
        (initKemCoins_length tape1) (by sep_frame; exact Entails.rfl)
      (reaches_merge_uninit ((rb0.sp - 7408#64) + 0xfe0#64) 32 0x600 (by decide)
        (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_)
    simp only [Nat.reduceAdd]; (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_steps to 0xf4c; sym_bind_regs rMcCt
    have hdst_mc1 : rMcCt.x0.toNat + (BitVec.ofNat 64 ctBs.length).toNat ≤ 2 ^ 64 := by
      dsimp only [rMcCt]; simp [hct_len]; bv_omega
    have hsrc_mc1 : rMcCt.x1.toNat + (BitVec.ofNat 64 ctBs.length).toNat ≤ 2 ^ 64 := by
      dsimp only [rMcCt]; simp [hct_len]; bv_omega
    have hlen_mc1 : ctBs.length = (BitVec.ofNat 64 ctBs.length).toNat := by simp [hct_len]
    rw [regs_eq_of_fields rMcCt { rMcCt with x2 := BitVec.ofNat 64 ctBs.length }
      (h2 := by dsimp only [rMcCt]; simp [hct_len])]
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (memcpy_uninit_ctx_ok .full ctBs hpl.sym_memcpy hctx.memcpy)
    have hcsMc1 := ‹CalleeSavedPreserved _ _›
    have hsp_ss := split32_qpair ((rb0.sp - 7408#64) + 0x1c20#64) .full ssBs hss_len
    sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using hsp_ss)]
    (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0xf5c
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (rust_no_alloc_shim_in_runtime_ctx hpl.runtime hs.runtimeCtx)
    have hcsS1 := ‹CalleeSavedPreserved _ _›
    sym_steps to 0xf68; sym_bind_regs rReq1
    rw [regs_eq_of_fields rReq1 { rReq1 with x0 := 32#64, x1 := 1#64 } (h0 := rfl) (h1 := rfl)]
    have hpa_32 : mallocPhysCost 32 ≤ pa3 := Nat.le_trans (hC_mc 32 (by decide)) (by omega)
    have hsa_32 : mallocSlotsCost 32 ≤ sa3 := Nat.le_trans (mallocSlotsCost_le_32 32) (by clear hpa_32; omega)
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (rust_alloc_in_runtime_ctx m pa3 sa3 hpl.runtime hs.runtimeCtx hm)
    have _ : True := by have _ := hpa_32; have _ := hsa_32; trivial
    have hcsA1 := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨hss_ne, _, _, hss_bnd0⟩
    have hss_bnd : _ + 32 ≤ 2 ^ 64 := Nat.add_le_add_right hss_bnd0 32
    have hpa3a_ge : pa3 - C ≤ pa3 - mallocPhysCost 32 := Nat.sub_le_sub_left (hC_mc 32 (by decide)) pa3
    have hsa3a_ge : sa3 - 32 ≤ sa3 - mallocSlotsCost 32 := Nat.sub_le_sub_left (mallocSlotsCost_le_32 32) sa3
    generalize hpa3a_eq : pa3 - mallocPhysCost 32 = pa3a at hpa3a_ge ⊢
    generalize hsa3a_eq : sa3 - mallocSlotsCost 32 = sa3a at hsa3a_ge ⊢
    clear hpa_32 hsa_32 hpa3a_eq hsa3a_eq
    (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_branch hz1
    · exact False.elim (hss_ne (beq_iff_eq.mp hz1))
    · sym_steps to 0xf7c; sym_bind_regs rSs
      have hsimd_ss : SimdCsEq rb0 rSs :=
        simdCsEq_v8_15 (simdCsEq_of_cs (simdCsEq_v8_15 (simdCsEq_of_cs (simdCsEq_v8_15
          (simdCsEq_of_cs (simdCsEq_v8_15 (simdCsEq_of_cs (simdCsEq_v8_15 hF_simd) hcsE)) hcsMc1)) hcsS1)) hcsA1)
      have hpa3a_207 : pa3 - 207872 ≤ pa3a := hC1_207 _ _ hpa3a_ge
      exact Reaches.mono_pre (by sep_perm)
        (bug06_encaps_f7c_to_fb8 (rb0 := rb0) (rSs := rSs) (rem := rem) (pa3a := pa3a) (sa3a := sa3a)
          (KeepFf0 := ptsTo ((rb0.sp - 7408#64) + 0x9c0#64) .full kpkRaw ∗
            ptsToU128 ((rb0.sp - 7408#64) + 0x1c20#64) .full (word128OfBytesLE ssBs 0) ∗
            ptsToU128 ((rb0.sp - 7408#64) + 0x1c30#64) .full (word128OfBytesLE (ssBs.drop 16) 0) ∗
            ptsTo ((rb0.sp - 7408#64) + 0x1c40#64) .full
              (leBytes128 (word128OfBytesLE ssBs 0) ++ leBytes128 (word128OfBytesLE (ssBs.drop 16) 0)) ∗
            ptsTo rSs.x26 .full
              (leBytes128 (word128OfBytesLE ssBs 0) ++ leBytes128 (word128OfBytesLE (ssBs.drop 16) 0)) ∗
            m.Block rSs.x26 32 ∗ KeepEnc)
          sretPtr rSs.x26 ctBs hpl hctx hm hproto hs hsp0 hf_le hrem hct_len
          (hC2_le _ (by clear hpa3a_207; omega)) (by clear hpa3a_207; omega)
          rfl rfl rfl rfl rfl rfl hsimd_ss
          fun ctPtr ctLen ctBuf paS saS rSer hct_ne hpaS hsaS hS_sp hS_0 hS_1 hS_19 hS_20 hS_21 hS_25 hS_26 hS_29 hS_simd =>
            Reaches.mono_pre (by sep_perm)
              (hokEnc ctPtr ctLen ctBuf rSs.x26 paS saS rSer hterm hct_len hss_len hct_ne hss_ne hss_bnd
                (Nat.le_trans (by rw [show 623616 = 207872 + 415744 from rfl, ← Nat.sub_sub]; exact Nat.sub_le_sub_right hpa3a_207 415744) hpaS)
                (Nat.le_trans (by rw [show (96 : Nat) = 32 + 64 from rfl, ← Nat.sub_sub]; exact Nat.sub_le_sub_right hsa3a_ge 64) hsaS)
                hS_sp hS_0 hS_1 hS_19 hS_20 hS_21 hS_25 hS_26 hS_29 hS_simd))
  · have hexc : pops.allowSampleNttExcuse := henc_ok.resolve_right hterm
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (hproto.kyber_encaps_stuck_ok hexc ((rb0.sp - 7408#64) + 0x1600#64)
      ((rb0.sp - 7408#64) + 0x9c0#64) ((rb0.sp - 7408#64) + 0xfe0#64) .full .full kpkRaw (initKemCoins tape1))
    exact reaches_contradict_false (by sep_cancel)

set_option maxHeartbeats 400000 in
private theorem bug06_step3_af4_to_1028 {Keep : SepProp} {rb0 r7 : MachineRegs}
    {rem pa3 sa3 : Nat} {dqTape : Dfrac} {post : BitVec 64 → SepProp}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr secBuf np1 : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair)
    (bundle : PreKeyBundleData) (selfS : Bool) (tape1 dh1 dh2 dh3 : List (BitVec 8))
    (hpl : Bug06InitPlacement pl) (hctx : Bug06InitCtx pl ctx) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 128 + m.mallocStackNeed + m.freeStackNeed + pops.callStack ≤ rem)
    (hkpk_len : bundle.kyberPreKeyPublicRaw.length = 1568)
    (henc_ok : pops.allowSampleNttExcuse ∨ Kyber1024EncapsTerminates bundle.kyberPreKeyPublicRaw)
    (hsec_len : (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3).length = 128)
    (hsec_ne : secBuf ≠ 0#64) (hsec_bnd : secBuf.toNat + 192 ≤ 2 ^ 64)
    (hpa3 : 623616 ≤ pa3) (hsa3 : 96 ≤ sa3)
    (hsp : r7.sp = rb0.sp - 7408#64) (hx19 : r7.x19 = sretPtr)
    (hx20 : r7.x20 = (rb0.sp - 7408#64) + 0x348#64) (hx21 : r7.x21 = (rb0.sp - 7408#64) + 0x388#64)
    (hx22 : r7.x22 = (rb0.sp - 7408#64) + 0x408#64) (hx23 : r7.x23 = (rb0.sp - 7408#64) + 0x80#64)
    (hx29 : r7.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 r7)
    (hok : ∀ (ctPtr ctLen : BitVec 64) pa4 sa4 (r8 : MachineRegs),
      let spF := rb0.sp - 7408#64
      let (ctBs, ssBs) := pops.kyberEncaps bundle.kyberPreKeyPublicRaw (initKemCoins tape1)
      let (rk, ck, pqrKey) := pops.deriveKeys (initBuildSecrets dh1 dh2 dh3 none ssBs)
      let np2 := np1 + BitVec.ofNat 64 (min tape1.length 128)
      let tape2 := tape1.drop 128
      Kyber1024EncapsTerminates bundle.kyberPreKeyPublicRaw →
      ctBs.length = 1568 → ssBs.length = 32 →
      pa3 - 623616 ≤ pa4 → sa3 - 96 ≤ sa4 →
      r8.sp = spF → r8.x19 = sretPtr → r8.x20 = spF + 0x348#64 →
      r8.x21 = spF + 0x388#64 → r8.x29 = spF + 0x1c90#64 → SimdCsEq rb0 r8 →
      Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0x1028#64)
        (ctx ∗ regsOwn r8 ∗ StackBelow spF rem ∗ ptsToUninit spF 0x60 ∗
          ptsToU64 (spF + 0x60#64) .full ctPtr ∗ ptsToU64 (spF + 0x68#64) .full ctLen ∗
          ptsToU64 (spF + 0x70#64) .full (spF + 0x408#64) ∗
          ptsToU64 (spF + 0x78#64) .full (spF + 0x3c8#64) ∗
          BoxSliceRegsOwn m.Block ctPtr ctLen (8#8 :: ctBs) ∗
          InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
          SessionRecordRawOwn m.Block (spF + 0x128#64) .full [] none ∗
          InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
          InitiateWakerSlotsAt (pl.atomAddr bug06WakerVtAtom.id) (spF + 0x5d8#64) ∗
          ptsToUninit (spF + 0x5f0#64) 0x340 ∗
          HandshakeKeysAt (spF + 0x930#64) .full rk ck pqrKey ∗
          ptsToUninit (spF + 0x994#64) 0x12fc ∗ SavedRegs96 (spF + 0x1c90#64) rb0 ∗
          CoinsState pl dqTape np2 tape2 ∗ m.Heap pa4 sa4 ∗ Keep) post)
    (hmlkem : pops.allowMlKem := by trivial) :
    let spF := rb0.sp - 7408#64
    let secPrefix := List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3
    Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0xaf4#64)
      (ctx ∗ regsOwn r7 ∗ StackBelow spF rem ∗
        ptsToUninit spF 0x78 ∗ ptsToU64 (spF + 0x78#64) .full (spF + 0x3c8#64) ∗
        InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        SessionRecordRawOwn m.Block (spF + 0x128#64) .full [] none ∗
        InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
        InitiateWakerSlotsAt (pl.atomAddr bug06WakerVtAtom.id) (spF + 0x5d8#64) ∗
        ptsToUninit (spF + 0x5f0#64) 0x1670 ∗
        ptsTo (spF + 0x1c60#64) .full (leBytes64 192#64 ++ leBytes64 secBuf) ∗
        ptsToU64 (spF + 0x1c70#64) .full 128#64 ∗
        ptsToUninit (spF + 0x1c78#64) 0x18 ∗ SavedRegs96 (spF + 0x1c90#64) rb0 ∗
        ptsTo secBuf .full secPrefix ∗ ptsToUninit (secBuf + 128#64) 64 ∗
        m.Block secBuf 192 ∗ CoinsState pl dqTape np1 tape1 ∗ m.Heap pa3 sa3 ∗ Keep) post := by
  have _ := hctx.initiate
  have _ := hpl.no_veneers bug06InitiateAtom.id 0xb10
  have _ := hx23; intro spF secPrefix
  have h00_sp : ptsToUninit spF 0x78 =
      (ptsToUninit spF 8 ∗ ptsToUninit (spF + 0x08#64) 0x5c ∗ ptsToUninit (spF + 0x64#64) 4 ∗
        ptsToUninit (spF + 0x68#64) 4 ∗ ptsToUninit (spF + 0x6c#64) 4 ∗ ptsToUninit (spF + 0x70#64) 8) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
      uninit_seg spF [8, 0x5c, 4, 4, 4, 8]
  have h5f0_sp : ptsToUninit (spF + 0x5f0#64) 0x1670 =
      (ptsToUninit (spF + 0x5f0#64) 0x340 ∗ ptsToUninit (spF + 0x930#64) 100 ∗
        ptsToUninit (spF + 0x994#64) 0x2c ∗ ptsToUninit (spF + 0x9c0#64) 1568 ∗
        ptsToUninit (spF + 0xfe0#64) 32 ∗ ptsToUninit (spF + 0x1000#64) 0x600 ∗
        ptsToUninit (spF + 0x1600#64) 4 ∗ ptsToUninit (spF + 0x1604#64) 1596 ∗
        ptsToUninit (spF + 0x1c40#64) 32) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
      uninit_seg (spF + 0x5f0#64) [0x340, 100, 0x2c, 1568, 32, 0x600, 4, 1596, 32]
  sep_rw [Entails.of_eq h00_sp]; sep_rw [Entails.of_eq h5f0_sp]
  refine reaches_apply_sub (params75c_kpk_lens m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨hkpk_ne, hkpk_bnd⟩; have _ := hkpk_ne
  rw [regs_eq_of_fields r7
    ({ r7 with
        sp := spF, x19 := sretPtr, x20 := spF + 0x348#64, x21 := spF + 0x388#64,
        x22 := spF + 0x408#64, x29 := spF + 0x1c90#64 })
    (h19 := hx19) (h20 := hx20) (h21 := hx21) (h22 := hx22) (h29 := hx29) (hsp := hsp)]; dsimp only [spF]
  sym_steps to 0xb10; sym_bind_regs rMc
  have hdst_mc0 : rMc.x0.toNat + (BitVec.ofNat 64 bundle.kyberPreKeyPublicRaw.length).toNat ≤ 2 ^ 64 := by
    dsimp only [rMc]; simp [hkpk_len]; bv_omega
  have hsrc_mc0 : rMc.x1.toNat + (BitVec.ofNat 64 bundle.kyberPreKeyPublicRaw.length).toNat ≤ 2 ^ 64 := by
    dsimp only [rMc]; simp [hkpk_len]; omega
  have hlen_mc0 : bundle.kyberPreKeyPublicRaw.length =
      (BitVec.ofNat 64 bundle.kyberPreKeyPublicRaw.length).toNat := by simp [hkpk_len]
  rw [regs_eq_of_fields rMc { rMc with x2 := BitVec.ofNat 64 bundle.kyberPreKeyPublicRaw.length }
    (h2 := by dsimp only [rMc]; simp [hkpk_len])]
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (memcpy_uninit_ctx_ok .full bundle.kyberPreKeyPublicRaw hpl.sym_memcpy hctx.memcpy)
  have hcsM := ‹CalleeSavedPreserved _ _›; sym_bind_regs rB14
  refine reaches_apply_sub (sepImp_mp_swap
      (ptsToU64 ((rb0.sp - 7408#64) + 0x428#64) .full kpkClonePtr ∗
        ptsToU64 ((rb0.sp - 7408#64) + 0x430#64) .full 1568#64 ∗
        ptsTo kpkClonePtr .full bundle.kyberPreKeyPublicRaw)
      (InitiateParams75c m (rb0.sp - 7408#64) kpkClonePtr ourIk ourIdSk baseKp bundle selfS))
    (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre (by dsimp only [spF, ptsToU64]; sep_perm)
    (bug06_coins_all_b14_to_f38 (rb0 := rb0) (rb := rB14) (rem := rem) (dqTape := dqTape)
      (Keep := ptsToUninit spF 8 ∗ ptsToUninit (spF + 0x64#64) 4 ∗ ptsToUninit (spF + 0x6c#64) 4 ∗
        ptsToU64 (spF + 0x70#64) .full (spF + 0x408#64) ∗ ptsToU64 (spF + 0x78#64) .full (spF + 0x3c8#64) ∗
        InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        SessionRecordRawOwn m.Block (spF + 0x128#64) .full [] none ∗
        InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
        InitiateWakerSlotsAt (pl.atomAddr bug06WakerVtAtom.id) (spF + 0x5d8#64) ∗
        ptsToUninit (spF + 0x5f0#64) 0x340 ∗ ptsToUninit (spF + 0x930#64) 100 ∗
        ptsToUninit (spF + 0x994#64) 0x2c ∗ ptsTo (spF + 0x9c0#64) .full bundle.kyberPreKeyPublicRaw ∗
        ptsToUninit (spF + 0x1000#64) 0x600 ∗ ptsToUninit (spF + 0x1604#64) 1596 ∗
        ptsToUninit (spF + 0x1c40#64) 32 ∗
        ptsTo (spF + 0x1c60#64) .full (leBytes64 192#64 ++ leBytes64 secBuf) ∗
        ptsToU64 (spF + 0x1c70#64) .full 128#64 ∗ ptsToUninit (spF + 0x1c78#64) 0x18 ∗
        SavedRegs96 (spF + 0x1c90#64) rb0 ∗ ptsTo secBuf .full secPrefix ∗
        ptsToUninit (secBuf + 128#64) 64 ∗ m.Block secBuf 192 ∗ m.Heap pa3 sa3 ∗ Keep)
      sretPtr np1 tape1 hpl hctx hsp0 hf_le (by omega) rfl rfl rfl rfl rfl
      (simdCsEq_of_cs (simdCsEq_v8_15 hsimd) hcsM)
      fun rFac hF_sp hF_0 hF_1 hF_8 hF_19 hF_20 hF_21 hF_29 hF_simd => ?_)
  have h60_eq : (ptsToUninit (spF + 0x08#64) 0x58 ∗ ptsToUninit (spF + 0x60#64) 8 ∗ ptsToUninit (spF + 0x68#64) 8) =
      (ptsToUninit (spF + 0x08#64) 0x5c ∗ ptsToUninit (spF + 0x64#64) 4 ∗
        ptsToUninit (spF + 0x68#64) 4 ∗ ptsToUninit (spF + 0x6c#64) 4) := by
    have a := uninit_seg (spF + 0x08#64) [0x58, 8, 8] (N := 0x68)
    have b := uninit_seg (spF + 0x08#64) [0x5c, 4, 4, 4] (N := 0x68)
    dsimp only [UninitSegments] at a b; simp only [BitVec.add_assoc, BitVec.reduceAdd] at a b
    exact a.symm.trans b
  refine reaches_apply_sub (Entails.of_eq h60_eq.symm) (by dsimp only [spF]; sep_frame; exact Entails.rfl) ?_
  let KeepShared := ptsToU64 (spF + 0x70#64) .full (spF + 0x408#64) ∗
    ptsToU64 (spF + 0x78#64) .full (spF + 0x3c8#64) ∗
    InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
    SessionRecordRawOwn m.Block (spF + 0x128#64) .full [] none ∗
    InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
    InitiateWakerSlotsAt (pl.atomAddr bug06WakerVtAtom.id) (spF + 0x5d8#64) ∗
    ptsToUninit (spF + 0x5f0#64) 0x340 ∗ SavedRegs96 (spF + 0x1c90#64) rb0 ∗
    CoinsState pl dqTape (np1 + BitVec.ofNat 64 (min tape1.length 128)) (tape1.drop 128) ∗ Keep
  refine Reaches.mono_pre (by dsimp only [spF, KeepShared]; sep_perm)
    (bug06_encaps_f38_to_fb8 (rb0 := rb0) (rFac := rFac) (rem := rem) (pa3 := pa3) (sa3 := sa3)
      (KeepEnc := ptsToUninit spF 8 ∗ ptsToUninit (spF + 0x08#64) 0x58 ∗ ptsToUninit (spF + 0x60#64) 8 ∗
        ptsToUninit (spF + 0x68#64) 8 ∗ ptsToUninit (spF + 0x930#64) 100 ∗ ptsToUninit (spF + 0x994#64) 0x2c ∗
        ptsTo (spF + 0x1c60#64) .full (leBytes64 192#64 ++ leBytes64 secBuf) ∗
        ptsToU64 (spF + 0x1c70#64) .full 128#64 ∗ ptsToUninit (spF + 0x1c78#64) 0x18 ∗
        ptsTo secBuf .full secPrefix ∗ ptsToUninit (secBuf + 128#64) 64 ∗ m.Block secBuf 192 ∗ KeepShared)
      sretPtr bundle.kyberPreKeyPublicRaw tape1 hpl hctx hm hproto hs hsp0 hf_le hrem hkpk_len henc_ok
      hpa3 hsa3 hF_sp hF_0 hF_1 hF_8 hF_19 hF_20 hF_21 hF_29 hF_simd
      (fun ctPtr ctLen ctBuf ssBuf paS saS rSer hterm hct_len hss_len hct_ne hss_ne hss_bnd hpaS hsaS
          hS_sp hS_0 hS_1 hS_19 hS_20 hS_21 hS_25 hS_26 hS_29 hS_simd => ?_)
      hmlkem)
  let ctBs := (pops.kyberEncaps bundle.kyberPreKeyPublicRaw (initKemCoins tape1)).1
  let ssBs := (pops.kyberEncaps bundle.kyberPreKeyPublicRaw (initKemCoins tape1)).2
  exact Reaches.mono_pre (by dsimp only [spF, KeepShared]; sep_perm)
    (bug06_post_serialize_fb8_to_1028 (rb0 := rb0) (rSer := rSer) (rem := rem) (paS := paS) (saS := saS)
      (Rest := BoxSliceRegsOwn m.Block ctPtr ctLen (8#8 :: ctBs) ∗ KeepShared)
      sretPtr ctPtr ctLen ctBuf ssBuf secBuf bundle.kyberPreKeyPublicRaw ctBs ssBs dh1 dh2 dh3
      hpl hctx hm hproto hs hsp0 hf_le (by omega) hkpk_len hct_len hss_len hsec_len hsec_ne hsec_bnd
      hct_ne hss_ne hss_bnd hS_sp hS_0 hS_1 hS_19 hS_20 hS_21 hS_25 hS_26 hS_29 hS_simd
      fun rEnd hspE h19E h20E h21E h29E hsimdE =>
        Reaches.mono_pre (by dsimp only [spF, KeepShared]; sep_perm)
          (hok ctPtr ctLen paS saS rEnd hterm hct_len hss_len hpaS hsaS hspE h19E h20E h21E h29E hsimdE))

/-! ## 3. Step 4 (`0x1028..0x1274`): `sendKp`, `RootKey::create_chain`, & `spqr::initial_state` -/

set_option maxHeartbeats 400000 in
private theorem bug06_rearrange_keys_1028_to_10a0 {Rest : SepProp} {rb0 r8 : MachineRegs}
    {rem : Nat} {post : BitVec 64 → SepProp}
    (sretPtr np2 : BitVec 64) {dqTape : Dfrac} (rk pqrKey tape2 : List (BitVec 8)) (ck : ChainKey)
    (hpl : Bug06InitPlacement pl) (hctx : Bug06InitCtx pl ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat) (hrem : 80 ≤ rem)
    (hsp : r8.sp = rb0.sp - 7408#64) (hx19 : r8.x19 = sretPtr)
    (hx20 : r8.x20 = (rb0.sp - 7408#64) + 0x348#64) (hx21 : r8.x21 = (rb0.sp - 7408#64) + 0x388#64)
    (hx29 : r8.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 r8)
    (hk : ∀ rA : MachineRegs, let spF := rb0.sp - 7408#64
      let np3 := np2 + BitVec.ofNat 64 (min tape2.length 32); let tape3 := tape2.drop 32
      rk.length = 32 → pqrKey.length = 32 → rA.sp = spF → rA.x19 = sretPtr →
      rA.x20 = spF + 0x348#64 → rA.x21 = spF + 0x388#64 → rA.x25 = spF + 0x8b0#64 →
      rA.x29 = spF + 0x1c90#64 → SimdCsEq rb0 rA →
      Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0x10a0#64)
        (ctx ∗ regsOwn rA ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x5f0#64) 0x2c0 ∗
          ptsTo (spF + 0x8b0#64) .full rk ∗ ChainKeyAt (spF + 0x8d0#64) .full ck ∗
          ptsToUninit (spF + 0x8f4#64) 0x0c ∗ ptsTo (spF + 0x900#64) .full pqrKey ∗
          ptsToUninit (spF + 0x920#64) 0xce0 ∗ ptsTo (spF + 0x1600#64) .full (coinsDraw tape2 32).1 ∗
          ptsToUninit (spF + 0x1620#64) 0x670 ∗ CoinsState pl dqTape np3 tape3 ∗ Rest) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0x1028#64)
      (ctx ∗ regsOwn r8 ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x5f0#64) 0x340 ∗
        HandshakeKeysAt (spF + 0x930#64) .full rk ck pqrKey ∗
        ptsToUninit (spF + 0x994#64) 0x12fc ∗ CoinsState pl dqTape np2 tape2 ∗ Rest) post := by
  have _ := hctx.initiate
  have _ := hpl.no_veneers bug06InitiateAtom.id 0x109c
  have _ := hrem; intro spF
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have _ := hspF_al; dsimp only [HandshakeKeysAt, ChainKeyAt]; sym_open_inv as ⟨_, hrk32, hpqr32⟩
  have hck32 : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have h5f0_sp : ptsToUninit (spF + 0x5f0#64) 0x340 =
      (ptsToUninit (spF + 0x5f0#64) 0x2a0 ∗ ptsToUninit (spF + 0x890#64) 16 ∗ ptsToUninit (spF + 0x8a0#64) 8 ∗
        ptsToUninit (spF + 0x8a8#64) 8 ∗ ptsToUninit (spF + 0x8b0#64) 8 ∗ ptsToUninit (spF + 0x8b8#64) 16 ∗
        ptsToUninit (spF + 0x8c8#64) 8 ∗ ptsToUninit (spF + 0x8d0#64) 16 ∗ ptsToUninit (spF + 0x8e0#64) 16 ∗
        ptsToUninit (spF + 0x8f0#64) 4 ∗ ptsToUninit (spF + 0x8f4#64) 0x0c ∗ ptsToUninit (spF + 0x900#64) 8 ∗
        ptsToUninit (spF + 0x908#64) 16 ∗ ptsToUninit (spF + 0x918#64) 8 ∗ ptsToUninit (spF + 0x920#64) 0x10) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
      uninit_seg (spF + 0x5f0#64) [0x2a0, 16, 8, 8, 8, 16, 8, 16, 16, 4, 0x0c, 8, 16, 8, 0x10]
  have h994_sp : ptsToUninit (spF + 0x994#64) 0x12fc =
      (ptsToUninit (spF + 0x994#64) 0xc6c ∗ ptsToUninit (spF + 0x1600#64) 16 ∗
        ptsToUninit (spF + 0x1610#64) 16 ∗ ptsToUninit (spF + 0x1620#64) 0x670) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
      uninit_seg (spF + 0x994#64) [0xc6c, 16, 16, 0x670]
  sep_rw [Entails.of_eq h5f0_sp]; sep_rw [Entails.of_eq h994_sp]
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using split32_8_16_8 (spF + 0x930#64) hrk32)]
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using split32_8_16_8 (spF + 0x950#64) hpqr32)]
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using split32_qpair (spF + 0x970#64) .full _ hck32)]
  rw [regs_eq_of_fields r8
    ({ r8 with
        sp := spF, x19 := sretPtr, x20 := spF + 0x348#64, x21 := spF + 0x388#64,
        x29 := spF + 0x1c90#64 })
    (h19 := hx19) (h20 := hx20) (h21 := hx21) (h29 := hx29) (hsp := hsp)]
  dsimp only [spF]; sym_steps to 0x109c
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split32_8_16_8 ((rb0.sp - 7408#64) + 0x8b0#64) hrk32).symm)]
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split32_8_16_8 ((rb0.sp - 7408#64) + 0x900#64) hpqr32).symm)]
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split32_qpair ((rb0.sp - 7408#64) + 0x8d0#64) .full _ hck32).symm)]
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split32_8_16_8 ((rb0.sp - 7408#64) + 0x930#64) hrk32).symm)]
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split32_8_16_8 ((rb0.sp - 7408#64) + 0x950#64) hpqr32).symm)]
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split32_qpair ((rb0.sp - 7408#64) + 0x970#64) .full _ hck32).symm)]
  have hfold_ck : (ptsTo ((rb0.sp - 7408#64) + 0x8d0#64) .full (keyToBytes32 ck.key) ∗
      ptsToU32 ((rb0.sp - 7408#64) + 0x8f0#64) .full ck.index) ⊢
      ChainKeyAt ((rb0.sp - 7408#64) + 0x8d0#64) .full ck := by
    dsimp only [ChainKeyAt]; rw [pure_eq_emp (by bv_omega), emp_sepConj]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  refine reaches_apply_sub hfold_ck (by sep_frame; exact Entails.rfl)
    (reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x890#64) 16 rfl (by sep_frame; exact Entails.rfl)
      (reaches_forget_u64 ((rb0.sp - 7408#64) + 0x8a0#64) _ (by sep_frame; exact Entails.rfl)
        (reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x930#64) 32 hrk32 (by sep_frame; exact Entails.rfl)
          (reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x950#64) 32 hpqr32 (by sep_frame; exact Entails.rfl)
            (reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x970#64) 32 hck32 (by sep_frame; exact Entails.rfl)
              (reaches_forget_u32 ((rb0.sp - 7408#64) + 0x990#64) _ (by sep_frame; exact Entails.rfl)
                (reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x1600#64) 16 rfl (by sep_frame; exact Entails.rfl)
                  (reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x1610#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_))))))))
  have hm_all : ptsToUninit ((rb0.sp - 7408#64) + 0x5f0#64) 0x2a0 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x890#64) 16 ∗
      ptsToUninit ((rb0.sp - 7408#64) + 0x8a0#64) 8 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x8a8#64) 8 ∗
      ptsToUninit ((rb0.sp - 7408#64) + 0x920#64) 0x10 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x930#64) 32 ∗
      ptsToUninit ((rb0.sp - 7408#64) + 0x950#64) 32 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x970#64) 32 ∗
      ptsToUninit ((rb0.sp - 7408#64) + 0x990#64) 4 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x994#64) 0xc6c ∗
      ptsToUninit ((rb0.sp - 7408#64) + 0x1600#64) 16 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1610#64) 16 ⊢
      ptsToUninit ((rb0.sp - 7408#64) + 0x5f0#64) 0x2c0 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x920#64) 0xce0 ∗
      ptsToUninit ((rb0.sp - 7408#64) + 0x1600#64) 32 := by
    rw [uninit_seg ((rb0.sp - 7408#64) + 0x5f0#64) [0x2a0, 16, 8, 8] (N := 0x2c0),
      uninit_seg ((rb0.sp - 7408#64) + 0x920#64) [0x10, 32, 32, 32, 4, 0xc6c] (N := 0xce0),
      uninit_seg ((rb0.sp - 7408#64) + 0x1600#64) [16, 16] (N := 32)]
    dsimp only [UninitSegments]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  refine reaches_apply_sub hm_all (by sep_frame; exact Entails.rfl) ?_
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (coins_fill_uninit_drop_ctx_ok dqTape ((rb0.sp - 7408#64) + 0x1600#64) np2 32 tape2 hpl.coins hctx.coins)
  have hcsC := ‹CalleeSavedPreserved _ _›; sym_bind_regs rA; rw [drop_min_length_eq tape2 32]
  exact Reaches.mono_pre (by sep_perm)
    (hk rA hrk32 hpqr32 rfl rfl rfl rfl rfl rfl (simdCsEq_of_cs (simdCsEq_v8_15 hsimd) hcsC))

set_option maxHeartbeats 400000 in
private theorem bug06_sendkp_derive_10a0_to_10e8 {Frame : SepProp} {rb0 rA : MachineRegs}
    {rem : Nat} {post : BitVec 64 → SepProp} (sretPtr : BitVec 64) (tape2 : List (BitVec 8))
    (hpl : Bug06InitPlacement pl) (hctx : Bug06InitCtx pl ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat) (hrem : pops.callStack ≤ rem)
    (hsp : rA.sp = rb0.sp - 7408#64) (hx19 : rA.x19 = sretPtr)
    (hx20 : rA.x20 = (rb0.sp - 7408#64) + 0x348#64) (hx21 : rA.x21 = (rb0.sp - 7408#64) + 0x388#64)
    (hx25 : rA.x25 = (rb0.sp - 7408#64) + 0x8b0#64) (hx29 : rA.x29 = (rb0.sp - 7408#64) + 0x1c90#64)
    (hsimd : SimdCsEq rb0 rA)
    (hk : ∀ rM : MachineRegs, rM.sp = rb0.sp - 7408#64 → rM.x19 = sretPtr →
      rM.x20 = (rb0.sp - 7408#64) + 0x348#64 → rM.x21 = (rb0.sp - 7408#64) + 0x388#64 →
      rM.x22 = (rb0.sp - 7408#64) + 0xfe0#64 → rM.x23 = (rb0.sp - 7408#64) + 0x9c0#64 →
      rM.x25 = (rb0.sp - 7408#64) + 0x8b0#64 → rM.x26 = (rb0.sp - 7408#64) + 0x1600#64 →
      rM.x29 = (rb0.sp - 7408#64) + 0x1c90#64 → SimdCsEq rb0 rM →
      Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0x10e8#64)
        (ctx ∗ regsOwn rM ∗ StackBelow (rb0.sp - 7408#64) rem ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x920#64) 0xa0 ∗
          PublicKeyAt ((rb0.sp - 7408#64) + 0x9c0#64) .full
            (initKeyPairFromRaw32 (coinsDraw tape2 32).1 (coinsDraw_fst_length tape2 32)).publicKey ∗
          ptsToUninit ((rb0.sp - 7408#64) + 0x9e0#64) 16 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x9f0#64) 16 ∗
          ptsToUninit ((rb0.sp - 7408#64) + 0xa00#64) 0x5e0 ∗
          ptsTo ((rb0.sp - 7408#64) + 0xfe0#64) .full (clampScalarBytes (coinsDraw tape2 32).1) ∗
          ptsToUninit ((rb0.sp - 7408#64) + 0x1000#64) 0x600 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1600#64) 32 ∗ Frame) post) :
    Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0x10a0#64)
      (ctx ∗ regsOwn rA ∗ StackBelow (rb0.sp - 7408#64) rem ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x920#64) 0xce0 ∗
        ptsTo ((rb0.sp - 7408#64) + 0x1600#64) .full (coinsDraw tape2 32).1 ∗ Frame) post := by
  let spF := rb0.sp - 7408#64
  have hspF_al : spF.toNat % 16 = 0 := by clear hk hproto hctx hpl hsp hx19 hx20 hx21 hx25 hx29 hsimd; dsimp only [spF]; bv_omega
  have h9c0_64 : (spF + 0x9c0#64).toNat + 64 ≤ 2 ^ 64 := by clear hk hproto hctx hpl hsp hx19 hx20 hx21 hx25 hx29 hsimd; dsimp only [spF]; bv_omega
  have _ := hctx.initiate; have _ := hpl.no_veneers bug06InitiateAtom.id 0x10e4
  have _ := hrem; have _ := hspF_al
  have h32 : (coinsDraw tape2 32).1.length = 32 := coinsDraw_fst_length tape2 32
  obtain ⟨b0, mid30, b31, hl30, hsplit32, hcl_eq⟩ := clampScalarBytes_split32 h32
  have hsplit_3 : ∀ (x0 x31 : BitVec 8), ptsTo (spF + 0x1600#64) .full ([x0] ++ mid30 ++ [x31]) =
      (ptsToU8 (spF + 0x1600#64) .full x0 ∗ ptsTo (spF + 0x1601#64) .full mid30 ∗
        ptsToU8 (spF + 0x161f#64) .full x31) := fun x0 x31 => by
    dsimp only [ptsToU8]
    have a1 := ptsTo_append (addr := spF + 0x1600#64) (dq := .full) (bs1 := [x0]) (bs2 := mid30 ++ [x31]) (by simp [hl30])
    have a2 := ptsTo_append (addr := spF + 0x1601#64) (dq := .full) (bs1 := mid30) (bs2 := [x31]) (by simp [hl30])
    rw [show BitVec.ofNat 64 ([x0] : List (BitVec 8)).length = 1#64 from rfl,
      show (spF + 0x1600#64) + 1#64 = spF + 0x1601#64 by clear hk hproto hctx hpl; dsimp only [spF]; bv_omega] at a1
    rw [show BitVec.ofNat 64 mid30.length = 30#64 by simp [hl30],
      show (spF + 0x1601#64) + 30#64 = spF + 0x161f#64 by clear hk hproto hctx hpl; dsimp only [spF]; bv_omega] at a2
    rw [List.append_assoc, a1, a2]
  have h1600_sp : ptsTo (spF + 0x1600#64) .full (coinsDraw tape2 32).1 =
      (ptsToU8 (spF + 0x1600#64) .full b0 ∗ ptsTo (spF + 0x1601#64) .full mid30 ∗
        ptsToU8 (spF + 0x161f#64) .full b31) := by rw [hsplit32]; exact hsplit_3 b0 b31
  have h920_sp : ptsToUninit (spF + 0x920#64) 0xce0 =
      (ptsToUninit (spF + 0x920#64) 0xa0 ∗ ptsToUninit (spF + 0x9c0#64) 32 ∗ ptsToUninit (spF + 0x9e0#64) 16 ∗
        ptsToUninit (spF + 0x9f0#64) 16 ∗ ptsToUninit (spF + 0xa00#64) 0x5e0 ∗ ptsToUninit (spF + 0xfe0#64) 16 ∗
        ptsToUninit (spF + 0xff0#64) 16 ∗ ptsToUninit (spF + 0x1000#64) 0x600) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
      uninit_seg (spF + 0x920#64) [0xa0, 32, 16, 16, 0x5e0, 16, 16, 0x600]
  dsimp only [spF] at h1600_sp h920_sp h9c0_64 hsplit_3
  sep_rw [Entails.of_eq h1600_sp]; sep_rw [Entails.of_eq h920_sp]
  rw [regs_eq_of_fields rA
    ({ rA with
        sp := rb0.sp - 7408#64, x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x348#64,
        x21 := (rb0.sp - 7408#64) + 0x388#64, x25 := (rb0.sp - 7408#64) + 0x8b0#64,
        x29 := (rb0.sp - 7408#64) + 0x1c90#64 })
    (h19 := hx19) (h20 := hx20) (h21 := hx21) (h25 := hx25) (h29 := hx29) (hsp := hsp)]
  sym_steps to 0x10d4
  have hjoin_cl : ∀ (v0 v31 : BitVec 8), v0 = b0 &&& 0xf8#8 → v31 = (b31 &&& 0x7f#8) ||| 0x40#8 →
      (ptsToU8 ((rb0.sp - 7408#64) + 0x1600#64) .full v0 ∗ ptsTo ((rb0.sp - 7408#64) + 0x1601#64) .full mid30 ∗
        ptsToU8 ((rb0.sp - 7408#64) + 0x161f#64) .full v31) ⊢
      ptsTo ((rb0.sp - 7408#64) + 0x1600#64) .full (clampScalarBytes (coinsDraw tape2 32).1) := by
    rintro _ _ rfl rfl; rw [hcl_eq]; exact Entails.of_eq (hsplit_3 _ _).symm
  refine Reaches.mono_pre (Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_mono_left _ (hjoin_cl _ _
    (by ext i hi; simp only [BitVec.truncate_eq_setWidth, BitVec.getElem_setWidth, BitVec.getElem_and]; match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp)
    (by ext i hi; simp only [BitVec.truncate_eq_setWidth, BitVec.getElem_setWidth, BitVec.getElem_or, BitVec.getElem_and]; match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp)))) ?_
  have hcl32 : (clampScalarBytes (coinsDraw tape2 32).1).length = 32 := by rw [hcl_eq]; simp [hl30]
  sep_rw [Entails.of_eq (split32_qpair ((rb0.sp - 7408#64) + 0x1600#64) .full _ hcl32)]; sym_steps to 0x10e4
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split32_qpair ((rb0.sp - 7408#64) + 0xfe0#64) .full _ hcl32).symm)]
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split32_qpair ((rb0.sp - 7408#64) + 0x1600#64) .full _ hcl32).symm)]
  refine reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x1600#64) 32 hcl32 (by sep_frame; exact Entails.rfl) ?_
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (hproto.private_key_derive_pub_ok ((rb0.sp - 7408#64) + 0x9c0#64) ((rb0.sp - 7408#64) + 0xfe0#64) .full
    (clampScalarBytes (coinsDraw tape2 32).1))
  have hcsD := ‹CalleeSavedPreserved _ _›; sym_bind_regs rM
  have hfold_pub : ptsTo ((rb0.sp - 7408#64) + 0x9c0#64) .full
        (CryptoGames.RFC7748.x25519Pubkey (clampScalarBytes (coinsDraw tape2 32).1)) ⊢
      PublicKeyAt ((rb0.sp - 7408#64) + 0x9c0#64) .full (initKeyPairFromRaw32 (coinsDraw tape2 32).1 h32).publicKey := by
    have hp1 : (initKeyPairFromRaw32 (coinsDraw tape2 32).1 h32).publicKey.bytes.toList =
        CryptoGames.RFC7748.x25519Pubkey (clampScalarBytes (coinsDraw tape2 32).1) :=
      congrArg CryptoGames.RFC7748.x25519Pubkey (clampScalar_toList_eq h32)
    dsimp only [PublicKeyAt]; rw [hp1, pure_eq_emp (by omega), emp_sepConj]; exact Entails.rfl
  refine reaches_apply_sub hfold_pub (by sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre (by sep_perm)
    (hk rM rfl rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_of_cs (simdCsEq_v8_15 hsimd) hcsD))

set_option maxHeartbeats 400000 in
private theorem bug06_sendkp_drop_chain_10e8_to_1118 {Rest : SepProp} {rb0 rM : MachineRegs}
    {rem pa4 sa4 : Nat} {post : BitVec 64 → SepProp}
    (sretPtr : BitVec 64) (rk tape2 : List (BitVec 8)) (theirRk : PublicKey)
    (hpl : Bug06InitPlacement pl) (hctx : Bug06InitCtx pl ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat) (hrem : pops.callStack ≤ rem)
    (hrk32 : rk.length = 32) (hpa : pops.callPhys ≤ pa4) (hsa : pops.callSlots ≤ sa4)
    (hspM : rM.sp = rb0.sp - 7408#64) (h19M : rM.x19 = sretPtr)
    (h20M : rM.x20 = (rb0.sp - 7408#64) + 0x348#64) (h21M : rM.x21 = (rb0.sp - 7408#64) + 0x388#64)
    (h22M : rM.x22 = (rb0.sp - 7408#64) + 0xfe0#64) (h23M : rM.x23 = (rb0.sp - 7408#64) + 0x9c0#64)
    (h25M : rM.x25 = (rb0.sp - 7408#64) + 0x8b0#64) (h26M : rM.x26 = (rb0.sp - 7408#64) + 0x1600#64)
    (h29M : rM.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimdM : SimdCsEq rb0 rM)
    (hk : ∀ pa5 sa5 (rB : MachineRegs), let spF := rb0.sp - 7408#64
      let sendKp := initKeyPairFromRaw32 (coinsDraw tape2 32).1 (coinsDraw_fst_length tape2 32)
      pa4 - pops.callPhys ≤ pa5 → sa4 - pops.callSlots ≤ sa5 → rB.sp = spF → rB.x19 = sretPtr →
      rB.x20 = spF + 0x348#64 → rB.x21 = spF + 0x388#64 → rB.x22 = spF + 0xfe0#64 →
      rB.x23 = spF + 0x9c0#64 → rB.x25 = spF + 0x8b0#64 → rB.x26 = spF + 0x1600#64 →
      rB.x29 = spF + 0x1c90#64 → SimdCsEq rb0 rB →
      Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0x1118#64)
        (ctx ∗ regsOwn rB ∗ StackBelow spF rem ∗ ptsToU64 (spF + 0x70#64) .full (spF + 0x408#64) ∗
          PublicKeyAt (spF + 0x408#64) .full theirRk ∗ ptsToUninit (spF + 0x8b0#64) 32 ∗
          ptsToUninit (spF + 0x920#64) 0xa0 ∗ KeyPairAt (spF + 0x9c0#64) .full sendKp ∗
          ptsToUninit (spF + 0xa00#64) 0xc00 ∗
          CreateChainResultOwn m.Block (spF + 0x1600#64) .full (pops.createChainEval rk theirRk sendKp.privateKey) ∗
          ptsToUninit (spF + 0x1648#64) 0x648 ∗ m.Heap pa5 sa5 ∗ Rest) post) :
    Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0x10e8#64)
      (ctx ∗ regsOwn rM ∗ StackBelow (rb0.sp - 7408#64) rem ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x920#64) 0xa0 ∗
        PublicKeyAt ((rb0.sp - 7408#64) + 0x9c0#64) .full
          (initKeyPairFromRaw32 (coinsDraw tape2 32).1 (coinsDraw_fst_length tape2 32)).publicKey ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x9e0#64) 16 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x9f0#64) 16 ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0xa00#64) 0x5e0 ∗
        ptsTo ((rb0.sp - 7408#64) + 0xfe0#64) .full (clampScalarBytes (coinsDraw tape2 32).1) ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x1000#64) 0x600 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1600#64) 32 ∗
        (ptsToU64 ((rb0.sp - 7408#64) + 0x70#64) .full ((rb0.sp - 7408#64) + 0x408#64) ∗
          PublicKeyAt ((rb0.sp - 7408#64) + 0x408#64) .full theirRk ∗
          ptsTo ((rb0.sp - 7408#64) + 0x8b0#64) .full rk ∗
          ptsToUninit ((rb0.sp - 7408#64) + 0x1620#64) 0x670 ∗ m.Heap pa4 sa4 ∗ Rest)) post := by
  have hbnds : (rb0.sp - 7408#64).toNat % 16 = 0 ∧ ((rb0.sp - 7408#64) + 0x9c0#64).toNat + 64 ≤ 2 ^ 64 ∧
      ((rb0.sp - 7408#64) + 0x9e0#64).toNat + 32 ≤ 2 ^ 64 ∧ (rb0.sp - 7408#64) + 0x8b0#64 ≠ 0#64 := by
    clear hk hproto hctx hpl hspM h19M h20M h21M h22M h23M h25M h26M h29M hsimdM
    exact ⟨by bv_omega, by bv_omega, by bv_omega, by bv_omega⟩
  rcases hbnds with ⟨hspF_al, h9c0_64, h9e0_32, h8b0_ne⟩
  have _ := hctx.initiate
  have _ := hpl.no_veneers bug06InitiateAtom.id 0x10fc
  have _ := hpl.no_veneers bug06InitiateAtom.id 0x1114
  have _ := hrem; have _ := hpa; have _ := hsa; have _ := hspF_al; have _ := h8b0_ne
  have h32 : (coinsDraw tape2 32).1.length = 32 := coinsDraw_fst_length tape2 32
  obtain ⟨_, mid30, _, hl30, _, hcl_eq⟩ := clampScalarBytes_split32 h32
  have hcl32 : (clampScalarBytes (coinsDraw tape2 32).1).length = 32 := by rw [hcl_eq]; simp [hl30]
  rw [regs_eq_of_fields rM
    ({ rM with
        sp := rb0.sp - 7408#64, x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x348#64,
        x21 := (rb0.sp - 7408#64) + 0x388#64, x22 := (rb0.sp - 7408#64) + 0xfe0#64,
        x23 := (rb0.sp - 7408#64) + 0x9c0#64, x25 := (rb0.sp - 7408#64) + 0x8b0#64,
        x26 := (rb0.sp - 7408#64) + 0x1600#64, x29 := (rb0.sp - 7408#64) + 0x1c90#64 })
    (h19 := h19M) (h20 := h20M) (h21 := h21M) (h22 := h22M) (h23 := h23M)
    (h25 := h25M) (h26 := h26M) (h29 := h29M) (hsp := hspM)]
  sep_rw [Entails.of_eq (split32_qpair ((rb0.sp - 7408#64) + 0xfe0#64) .full _ hcl32)]
  (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x10fc
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split32_qpair ((rb0.sp - 7408#64) + 0x9e0#64) .full _ hcl32).symm)]
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split32_qpair ((rb0.sp - 7408#64) + 0xfe0#64) .full _ hcl32).symm)]
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (hproto.x25519_static_drop_ok ((rb0.sp - 7408#64) + 0xfe0#64) (clampScalarBytes (coinsDraw tape2 32).1))
  have hcsX := ‹CalleeSavedPreserved _ _›
  have hfold_priv : ptsTo ((rb0.sp - 7408#64) + 0x9e0#64) .full (clampScalarBytes (coinsDraw tape2 32).1) ⊢
      PrivateKeyAt ((rb0.sp - 7408#64) + 0x9e0#64) .full (initKeyPairFromRaw32 (coinsDraw tape2 32).1 h32).privateKey := by
    have hp2 : (initKeyPairFromRaw32 (coinsDraw tape2 32).1 h32).privateKey.bytes.toList =
        clampScalarBytes (coinsDraw tape2 32).1 := clampScalar_toList_eq h32
    dsimp only [PrivateKeyAt]; rw [hp2, pure_eq_emp h9e0_32, emp_sepConj]; exact Entails.rfl
  refine reaches_apply_sub hfold_priv (by sep_frame; exact Entails.rfl) ?_
  have h1600_72 : (ptsToUninit ((rb0.sp - 7408#64) + 0x1600#64) 32 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1620#64) 0x670) =
      (ptsToUninit ((rb0.sp - 7408#64) + 0x1600#64) 72 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1648#64) 0x648) := by
    have h1 := uninit_seg ((rb0.sp - 7408#64) + 0x1600#64) [32, 0x670] (N := 0x690)
    have h2 := uninit_seg ((rb0.sp - 7408#64) + 0x1600#64) [72, 0x648] (N := 0x690)
    dsimp only [UninitSegments] at h1 h2; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2
    rw [← h1, h2]
  sep_rw [Entails.of_eq h1600_72]; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_steps to 0x1114; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (hproto.root_key_create_chain_ok ((rb0.sp - 7408#64) + 0x1600#64) ((rb0.sp - 7408#64) + 0x8b0#64)
    ((rb0.sp - 7408#64) + 0x408#64) ((rb0.sp - 7408#64) + 0x9e0#64) .full .full .full rk theirRk
    (initKeyPairFromRaw32 (coinsDraw tape2 32).1 h32).privateKey pa4 sa4)
  have hcsC := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨pa5, sa5, hpa5, hsa5⟩; sym_bind_regs rB
  refine reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x8b0#64) 32 hrk32 (by sep_frame; exact Entails.rfl) ?_
  have hm_a00 := uninit_seg ((rb0.sp - 7408#64) + 0xa00#64) [0x5e0, 32, 0x600] (N := 0xc00)
  have hfold_kp2 : (PublicKeyAt ((rb0.sp - 7408#64) + 0x9c0#64) .full (initKeyPairFromRaw32 (coinsDraw tape2 32).1 h32).publicKey ∗
      PrivateKeyAt ((rb0.sp - 7408#64) + 0x9e0#64) .full (initKeyPairFromRaw32 (coinsDraw tape2 32).1 h32).privateKey) ⊢
      KeyPairAt ((rb0.sp - 7408#64) + 0x9c0#64) .full (initKeyPairFromRaw32 (coinsDraw tape2 32).1 h32) := by
    dsimp only [KeyPairAt]; rw [pure_eq_emp h9c0_64, emp_sepConj]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  refine reaches_apply_sub hfold_kp2 (by sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre
    (by rw [hm_a00]; dsimp only [UninitSegments]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
    (hk pa5 sa5 rB hpa5 hsa5 rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (simdCsEq_of_cs (simdCsEq_v8_15 (simdCsEq_of_cs (simdCsEq_v8_15 hsimdM) hcsX)) hcsC))

set_option maxHeartbeats 400000 in
private theorem bug06_spqr_init_11ac_to_11f0 {Rest : SepProp} {rb0 rAfterCp : MachineRegs}
    {rem pa5 sa5 : Nat} {post : BitVec 64 → SepProp}
    (sretPtr : BitVec 64) (pqrKey padSpqr : List (BitVec 8)) (selfS : Bool)
    (hpl : Bug06InitPlacement pl) (hctx : Bug06InitCtx pl ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat) (hrem : pops.callStack ≤ rem)
    (hpqr32 : pqrKey.length = 32) (hpadSpqr : padSpqr.length = 4)
    (hpa5 : pops.callPhys ≤ pa5) (hsa5 : pops.callSlots ≤ sa5)
    (hsp : rAfterCp.sp = rb0.sp - 7408#64)
    (hx0 : rAfterCp.x0 = if selfS then 0xffffffff#64 else 25000#64) (hx1 : rAfterCp.x1 = 2000#64)
    (hx19 : rAfterCp.x19 = sretPtr) (hx20 : rAfterCp.x20 = (rb0.sp - 7408#64) + 0x348#64)
    (hx21 : rAfterCp.x21 = (rb0.sp - 7408#64) + 0x388#64) (hx22 : rAfterCp.x22 = (rb0.sp - 7408#64) + 0xfe0#64)
    (hx24 : rAfterCp.x24 = (rb0.sp - 7408#64) + 0x1c40#64) (hx29 : rAfterCp.x29 = (rb0.sp - 7408#64) + 0x1c90#64)
    (hsimd : SimdCsEq rb0 rAfterCp)
    (hk : ∀ pa6 sa6 (rS : MachineRegs), pa5 - pops.callPhys ≤ pa6 → sa5 - pops.callSlots ≤ sa6 →
      rS.sp = rb0.sp - 7408#64 → rS.x19 = sretPtr → rS.x20 = (rb0.sp - 7408#64) + 0x348#64 →
      rS.x21 = (rb0.sp - 7408#64) + 0x388#64 → rS.x22 = (rb0.sp - 7408#64) + 0xfe0#64 →
      rS.x23 = (rb0.sp - 7408#64) + 0x1600#64 → rS.x24 = (rb0.sp - 7408#64) + 0x1c40#64 →
      rS.x29 = (rb0.sp - 7408#64) + 0x1c90#64 → SimdCsEq rb0 rS →
      Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0x11f0#64)
        (ctx ∗ regsOwn rS ∗ StackBelow (rb0.sp - 7408#64) rem ∗
          SpqrByteVecResultOwn m.Block ((rb0.sp - 7408#64) + 0xfe0#64) .full
            (spqrInitialStateRes F K (initSpqrParams pqrKey selfS)) ∗
          SpqrParamsOwn ((rb0.sp - 7408#64) + 0x1600#64) ((rb0.sp - 7408#64) + 0x900#64) .full .full
            (initSpqrParams pqrKey selfS) ∗ m.Heap pa6 sa6 ∗ Rest) post) :
    Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0x11ac#64)
      (ctx ∗ regsOwn rAfterCp ∗ StackBelow (rb0.sp - 7408#64) rem ∗
        ptsTo ((rb0.sp - 7408#64) + 0x900#64) .full pqrKey ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0xfe0#64) 32 ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x1600#64) 8 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1608#64) 8 ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x1610#64) 4 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1614#64) 4 ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x1618#64) 8 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1620#64) 4 ∗
        ptsTo ((rb0.sp - 7408#64) + 0x1624#64) .full padSpqr ∗ m.Heap pa5 sa5 ∗ Rest) post := by
  have hbnds : (rb0.sp - 7408#64).toNat % 16 = 0 ∧
      ((rb0.sp - 7408#64) + 0x1600#64).toNat + 0x28 ≤ 2 ^ 64 ∧
      (rb0.sp - 7408#64) + 0x900#64 ≠ 0#64 ∧ ((rb0.sp - 7408#64) + 0x900#64).toNat + 32 ≤ 2 ^ 64 ∧
      (rb0.sp - 7408#64) + 0x1600#64 ≠ 0#64 ∧ ((rb0.sp - 7408#64) + 0x1600#64).toNat % 8 = 0 ∧
      (rb0.sp - 7408#64) + 0xfe0#64 ≠ 0#64 ∧ ((rb0.sp - 7408#64) + 0xfe0#64).toNat % 8 = 0 ∧
      ((rb0.sp - 7408#64) + 0xfe0#64).toNat + 32 ≤ 2 ^ 64 := by
    clear hk hproto hctx hpl hsp hx0 hx1 hx19 hx20 hx21 hx22 hx24 hx29 hsimd
    exact ⟨by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega,
      by bv_omega, by bv_omega, by bv_omega, by bv_omega⟩
  rcases hbnds with ⟨hspF_al, h1600_40, h900_ne, h900_32, h1600_ne, h1600_al, hfe0_ne, hfe0_al, hfe0_32⟩
  have hauth_lt : (initSpqrParams pqrKey selfS).authKey.length ≤ 1024 := by simp [initSpqrParams, hpqr32]
  have _ := hctx.initiate; have _ := hpl.no_veneers bug06InitiateAtom.id 0x11ec
  have _ := h1600_ne; have _ := h1600_al; have _ := hfe0_ne; have _ := hfe0_al
  have _ := hfe0_32; have _ := hauth_lt; have _ := hrem; have _ := hpa5; have _ := hsa5; have _ := hspF_al
  refine reaches_pers_extract (bug06_cst8_off48_u64 hctx) ?_
  rw [regs_eq_of_fields rAfterCp
    ({ rAfterCp with
        sp := rb0.sp - 7408#64, x0 := if selfS then 0xffffffff#64 else 25000#64, x1 := 2000#64,
        x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x348#64, x21 := (rb0.sp - 7408#64) + 0x388#64,
        x22 := (rb0.sp - 7408#64) + 0xfe0#64, x24 := (rb0.sp - 7408#64) + 0x1c40#64,
        x29 := (rb0.sp - 7408#64) + 0x1c90#64 })
    (h0 := hx0) (h1 := hx1) (h19 := hx19) (h20 := hx20) (h21 := hx21) (h22 := hx22)
    (h24 := hx24) (h29 := hx29) (hsp := hsp)]
  sym_steps to 0x11ec
  rw [show BitVec.truncate 32 (if selfS then 0xffffffff#64 else 25000#64) =
    if selfS then 0xffffffff#32 else 25000#32 by cases selfS <;> rfl]
  have hfold_spqr := fold_spqrParamsOwn ((rb0.sp - 7408#64) + 0x1600#64)
    ((rb0.sp - 7408#64) + 0x900#64) selfS h1600_40 hpadSpqr h900_ne hpqr32 h900_32
  refine reaches_apply_sub (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using hfold_spqr)
    (by sep_frame; exact Entails.rfl) ?_
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (hproto.spqr_initial_state_ok ((rb0.sp - 7408#64) + 0x1600#64) ((rb0.sp - 7408#64) + 0x900#64)
    ((rb0.sp - 7408#64) + 0xfe0#64) .full .full (initSpqrParams pqrKey selfS) emp pa5 sa5)
  have hcsIs := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨pa6, sa6, hpa6, hsa6⟩; sym_bind_regs rS
  exact Reaches.mono_pre (by sep_perm)
    (hk pa6 sa6 rS hpa6 hsa6 rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_of_cs (simdCsEq_v8_15 hsimd) hcsIs))

set_option maxHeartbeats 400000 in
private theorem bug06_post_spqr_ok_11f0_to_1274 {Rest : SepProp} {rb0 rS : MachineRegs}
    {rem : Nat} {post : BitVec 64 → SepProp}
    (sretPtr : BitVec 64) (hctx : Bug06InitCtx pl ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0) (_hf_le : 7408 ≤ rb0.sp.toNat)
    (hsp : rS.sp = rb0.sp - 7408#64) (hx19 : rS.x19 = sretPtr)
    (hx20 : rS.x20 = (rb0.sp - 7408#64) + 0x348#64) (hx21 : rS.x21 = (rb0.sp - 7408#64) + 0x388#64)
    (hx24 : rS.x24 = (rb0.sp - 7408#64) + 0x1c40#64) (hx29 : rS.x29 = (rb0.sp - 7408#64) + 0x1c90#64)
    (hsimd : SimdCsEq rb0 rS)
    (hk : ∀ r9 : MachineRegs, r9.sp = rb0.sp - 7408#64 → r9.x19 = sretPtr →
      r9.x20 = (rb0.sp - 7408#64) + 0x348#64 → r9.x21 = (rb0.sp - 7408#64) + 0x388#64 →
      r9.x24 = (rb0.sp - 7408#64) + 0x1c40#64 → r9.x29 = (rb0.sp - 7408#64) + 0x1c90#64 →
      SimdCsEq rb0 r9 →
      Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0x1274#64)
        (ctx ∗ regsOwn r9 ∗ StackBelow (rb0.sp - 7408#64) rem ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x8f4#64) 0x2c ∗
          ptsToU64 ((rb0.sp - 7408#64) + 0xfe0#64) .full 0#64 ∗
          ptsToUninit ((rb0.sp - 7408#64) + 0x1000#64) 0xc40 ∗ Rest) post) :
    Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0x11f0#64)
      (ctx ∗ regsOwn rS ∗ StackBelow (rb0.sp - 7408#64) rem ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x8f4#64) 0x0c ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x900#64) 32 ∗ ptsToU64 ((rb0.sp - 7408#64) + 0xfe0#64) .full 0#64 ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x1000#64) 0x600 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1600#64) 0x28 ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x1628#64) 0x618 ∗ Rest) post := by
  have hspF_al : (rb0.sp - 7408#64).toNat % 16 = 0 := by clear hk hctx hsp hx19 hx20 hx21 hx24 hx29 hsimd; bv_omega
  have _ := hctx.initiate; have _ := hspF_al
  have hm8f4 := uninit_seg ((rb0.sp - 7408#64) + 0x8f4#64) [0x0c, 32] (N := 0x2c)
  have hm1000 := uninit_seg ((rb0.sp - 7408#64) + 0x1000#64) [0x600, 0x28, 0x618] (N := 0xc40)
  dsimp only [UninitSegments] at hm8f4 hm1000; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm8f4 hm1000
  sep_rw [Entails.of_eq hm8f4.symm]; sep_rw [Entails.of_eq hm1000.symm]
  rw [regs_eq_of_fields rS
    ({ rS with
        sp := rb0.sp - 7408#64, x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x348#64,
        x21 := (rb0.sp - 7408#64) + 0x388#64, x24 := (rb0.sp - 7408#64) + 0x1c40#64,
        x29 := (rb0.sp - 7408#64) + 0x1c90#64 })
    (h19 := hx19) (h20 := hx20) (h21 := hx21) (h24 := hx24) (h29 := hx29) (hsp := hsp)]
  sym_steps to 0x1274; sym_bind_regs r9
  exact Reaches.mono_pre (by sep_perm) (hk r9 rfl rfl rfl rfl rfl rfl (simdCsEq_v8_15 hsimd))

set_option maxHeartbeats 400000 in
private theorem bug06_step4_1028_to_1274 {Frame : SepProp} {rb0 r8 : MachineRegs}
    {rem pa4 sa4 : Nat} {dqTape : Dfrac} {post : BitVec 64 → SepProp}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr ctPtr ctLen np2 : BitVec 64)
    (ctBs rk pqrKey tape2 sendRk pqState : List (BitVec 8))
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair)
    (bundle : PreKeyBundleData) (selfS : Bool) (ck sendCk : ChainKey)
    (hpl : Bug06InitPlacement pl) (hctx : Bug06InitCtx pl ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 128 + m.freeStackNeed + pops.callStack ≤ rem)
    (hcc : pops.createChainEval rk bundle.signedPreKeyPublic
      (initKeyPairFromRaw32 (coinsDraw tape2 32).1 (coinsDraw_fst_length tape2 32)).privateKey = .ok (sendRk, sendCk))
    (hspqr : spqrInitialStateRes F K (initSpqrParams pqrKey selfS) = .ok pqState)
    (hpa4 : 2 * pops.callPhys ≤ pa4) (hsa4 : 2 * pops.callSlots ≤ sa4)
    (hsp : r8.sp = rb0.sp - 7408#64) (hx19 : r8.x19 = sretPtr)
    (hx20 : r8.x20 = (rb0.sp - 7408#64) + 0x348#64) (hx21 : r8.x21 = (rb0.sp - 7408#64) + 0x388#64)
    (hx29 : r8.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 r8)
    (hok : ∀ pa6 sa6 (r9 : MachineRegs), let spF := rb0.sp - 7408#64
      let sendKp := initKeyPairFromRaw32 (coinsDraw tape2 32).1 (coinsDraw_fst_length tape2 32)
      let np3 := np2 + BitVec.ofNat 64 (min tape2.length 32); let tape3 := tape2.drop 32
      sendRk.length = 32 → pa4 - 2 * pops.callPhys ≤ pa6 → sa4 - 2 * pops.callSlots ≤ sa6 →
      r9.sp = spF → r9.x19 = sretPtr → r9.x20 = spF + 0x348#64 → r9.x21 = spF + 0x388#64 →
      r9.x24 = spF + 0x1c40#64 → r9.x29 = spF + 0x1c90#64 → SimdCsEq rb0 r9 →
      Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0x1274#64)
        (ctx ∗ regsOwn r9 ∗ StackBelow spF rem ∗ ptsToUninit spF 0x60 ∗
          ptsToU64 (spF + 0x60#64) .full ctPtr ∗ ptsToU64 (spF + 0x68#64) .full ctLen ∗
          ptsToU64 (spF + 0x70#64) .full (spF + 0x408#64) ∗ ptsToU64 (spF + 0x78#64) .full (spF + 0x3c8#64) ∗
          BoxSliceRegsOwn m.Block ctPtr ctLen (8#8 :: ctBs) ∗
          InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
          SessionRecordRawOwn m.Block (spF + 0x128#64) .full [] none ∗
          InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
          InitiateWakerSlotsAt (pl.atomAddr bug06WakerVtAtom.id) (spF + 0x5d8#64) ∗
          ptsToUninit (spF + 0x5f0#64) 0x2e0 ∗ ChainKeyAt (spF + 0x8d0#64) .full ck ∗
          ptsToUninit (spF + 0x8f4#64) 0x2c ∗ ChainKeyAt (spF + 0x920#64) .full sendCk ∗
          ptsToUninit (spF + 0x944#64) 0x7c ∗ KeyPairAt (spF + 0x9c0#64) .full sendKp ∗
          ptsToUninit (spF + 0xa00#64) 0x5e0 ∗ ptsToU64 (spF + 0xfe0#64) .full 0#64 ∗
          RustVecU8Own m.Block (spF + 0xfe8#64) .full pqState ∗ ptsToUninit (spF + 0x1000#64) 0xc40 ∗
          ptsTo (spF + 0x1c40#64) .full sendRk ∗ ptsToUninit (spF + 0x1c60#64) 0x30 ∗
          SavedRegs96 (spF + 0x1c90#64) rb0 ∗ CoinsState pl dqTape np3 tape3 ∗ m.Heap pa6 sa6 ∗ Frame) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0x1028#64)
      (ctx ∗ regsOwn r8 ∗ StackBelow spF rem ∗ ptsToUninit spF 0x60 ∗
        ptsToU64 (spF + 0x60#64) .full ctPtr ∗ ptsToU64 (spF + 0x68#64) .full ctLen ∗
        ptsToU64 (spF + 0x70#64) .full (spF + 0x408#64) ∗ ptsToU64 (spF + 0x78#64) .full (spF + 0x3c8#64) ∗
        BoxSliceRegsOwn m.Block ctPtr ctLen (8#8 :: ctBs) ∗
        InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        SessionRecordRawOwn m.Block (spF + 0x128#64) .full [] none ∗
        InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
        InitiateWakerSlotsAt (pl.atomAddr bug06WakerVtAtom.id) (spF + 0x5d8#64) ∗
        ptsToUninit (spF + 0x5f0#64) 0x340 ∗ HandshakeKeysAt (spF + 0x930#64) .full rk ck pqrKey ∗
        ptsToUninit (spF + 0x994#64) 0x12fc ∗ SavedRegs96 (spF + 0x1c90#64) rb0 ∗
        CoinsState pl dqTape np2 tape2 ∗ m.Heap pa4 sa4 ∗ Frame) post := by
  have _ := hctx.initiate; have _ := hpl.no_veneers bug06InitiateAtom.id 0x11a8; intro spF
  have hspF_al : spF.toNat % 16 = 0 := by clear hok hproto hctx hpl; dsimp only [spF]; bv_omega
  have h920_36 : (spF + 0x920#64).toNat + 36 ≤ 2 ^ 64 := by clear hok hproto hctx hpl; dsimp only [spF]; bv_omega
  have _ := hspF_al
  refine Reaches.mono_pre (by dsimp only [spF]; sep_perm)
    (bug06_rearrange_keys_1028_to_10a0 (rb0 := rb0) (r8 := r8) (rem := rem) (dqTape := dqTape)
      (Rest := ptsToUninit spF 0x60 ∗ ptsToU64 (spF + 0x60#64) .full ctPtr ∗
        ptsToU64 (spF + 0x68#64) .full ctLen ∗ ptsToU64 (spF + 0x70#64) .full (spF + 0x408#64) ∗
        ptsToU64 (spF + 0x78#64) .full (spF + 0x3c8#64) ∗ BoxSliceRegsOwn m.Block ctPtr ctLen (8#8 :: ctBs) ∗
        InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        SessionRecordRawOwn m.Block (spF + 0x128#64) .full [] none ∗
        InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
        InitiateWakerSlotsAt (pl.atomAddr bug06WakerVtAtom.id) (spF + 0x5d8#64) ∗
        SavedRegs96 (spF + 0x1c90#64) rb0 ∗ m.Heap pa4 sa4 ∗ Frame)
      sretPtr np2 rk pqrKey tape2 ck hpl hctx hsp0 hf_le (by omega) hsp hx19 hx20 hx21 hx29 hsimd
      fun rA hrk32 hpqr32 hspA h19A h20A h21A h25A h29A hsimdA => ?_)
  refine reaches_apply_sub (params75c_spk408_selfS_lens m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS)
    (by dsimp only [spF]; sep_frame; exact Entails.rfl) ?_
  let RestSend := ptsToUninit spF 0x60 ∗ ptsToU64 (spF + 0x60#64) .full ctPtr ∗
    ptsToU64 (spF + 0x68#64) .full ctLen ∗ ptsToU64 (spF + 0x78#64) .full (spF + 0x3c8#64) ∗
    BoxSliceRegsOwn m.Block ctPtr ctLen (8#8 :: ctBs) ∗
    InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
    SessionRecordRawOwn m.Block (spF + 0x128#64) .full [] none ∗
    ptsToU8 (spF + 0x459#64) .full (if selfS then 1#8 else 0#8) ∗
    ((PublicKeyAt (spF + 0x408#64) .full bundle.signedPreKeyPublic ∗
        ptsToU8 (spF + 0x459#64) .full (if selfS then 1#8 else 0#8)) -∗
      InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS) ∗
    InitiateWakerSlotsAt (pl.atomAddr bug06WakerVtAtom.id) (spF + 0x5d8#64) ∗
    ptsToUninit (spF + 0x5f0#64) 0x2c0 ∗ ChainKeyAt (spF + 0x8d0#64) .full ck ∗
    ptsToUninit (spF + 0x8f4#64) 0x0c ∗ ptsTo (spF + 0x900#64) .full pqrKey ∗
    SavedRegs96 (spF + 0x1c90#64) rb0 ∗
    CoinsState pl dqTape (np2 + BitVec.ofNat 64 (min tape2.length 32)) (tape2.drop 32) ∗ Frame
  refine reaches_mono_pre'
    (bug06_sendkp_derive_10a0_to_10e8 (rb0 := rb0) (rA := rA) (rem := rem)
      (Frame := ptsToU64 (spF + 0x70#64) .full (spF + 0x408#64) ∗
        PublicKeyAt (spF + 0x408#64) .full bundle.signedPreKeyPublic ∗
        ptsTo (spF + 0x8b0#64) .full rk ∗ ptsToUninit (spF + 0x1620#64) 0x670 ∗ m.Heap pa4 sa4 ∗ RestSend)
      sretPtr tape2 hpl hctx hproto hsp0 hf_le (by omega) hspA h19A h20A h21A h25A h29A hsimdA
      fun rM hspM h19M h20M h21M h22M h23M h25M h26M h29M hsimdM =>
        bug06_sendkp_drop_chain_10e8_to_1118 (rb0 := rb0) (rM := rM) (rem := rem) (pa4 := pa4) (sa4 := sa4)
          (Rest := RestSend) sretPtr rk tape2 bundle.signedPreKeyPublic hpl hctx hproto hsp0 hf_le
          (by omega) hrk32 (by omega) (by omega) hspM h19M h20M h21M h22M h23M h25M h26M h29M hsimdM
          fun pa5 sa5 rB hpa5 hsa5 hspB h19B h20B h21B h22B h23B h25B h26B h29B hsimdB => ?_)
    (by dsimp only [spF, RestSend]; sep_perm)
  dsimp only [RestSend]
  rw [hcc]; dsimp only [CreateChainResultOwn]; sym_open_inv as ⟨_, hsrk32⟩
  obtain ⟨w0, w28, ck0, x20, q4, ck4, qTail, hsrc_cc, hdst_srk, hdst_sck⟩ :=
    split_createChain_ok (spF + 0x1600#64) (spF + 0x1c40#64) (spF + 0x920#64) sendCk hsrk32 h920_36
  refine reaches_apply_sub hsrc_cc (by dsimp only [spF]; sep_frame; exact Entails.rfl) ?_
  have hsp_cc : (ptsToUninit ((rb0.sp - 7408#64) + 0x5f0#64) 0x2c0 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x8b0#64) 32 ∗
      ptsToUninit ((rb0.sp - 7408#64) + 0x920#64) 0xa0 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0xa00#64) 0xc00 ∗
      ptsToUninit ((rb0.sp - 7408#64) + 0x1648#64) 0x648) ⊢
      ptsToUninit ((rb0.sp - 7408#64) + 0x5f0#64) 0x2e0 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x920#64) 4 ∗
      ptsToUninit ((rb0.sp - 7408#64) + 0x924#64) 16 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x934#64) 16 ∗
      ptsToUninit ((rb0.sp - 7408#64) + 0x944#64) 0x7c ∗ ptsToUninit ((rb0.sp - 7408#64) + 0xa00#64) 0x5e0 ∗
      ptsToUninit ((rb0.sp - 7408#64) + 0xfe0#64) 32 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1000#64) 0x600 ∗
      ptsToUninit ((rb0.sp - 7408#64) + 0x1648#64) 0x5f8 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1c40#64) 4 ∗
      ptsToUninit ((rb0.sp - 7408#64) + 0x1c44#64) 16 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1c54#64) 8 ∗
      ptsToUninit ((rb0.sp - 7408#64) + 0x1c5c#64) 4 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1c60#64) 0x30 := by
    have s1 := uninit_seg ((rb0.sp - 7408#64) + 0x5f0#64) [0x2c0, 32] (N := 0x2e0)
    have s2 := uninit_seg ((rb0.sp - 7408#64) + 0x920#64) [4, 16, 16, 0x7c] (N := 0xa0)
    have s3 := uninit_seg ((rb0.sp - 7408#64) + 0xa00#64) [0x5e0, 32, 0x600] (N := 0xc00)
    have s4 := uninit_seg ((rb0.sp - 7408#64) + 0x1648#64) [0x5f8, 4, 16, 8, 4, 0x30] (N := 0x648)
    rw [s1, s2, s3, s4]; dsimp only [UninitSegments]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  refine reaches_apply_sub hsp_cc (by sep_frame; exact Entails.rfl) ?_
  rw [regs_eq_of_fields rB
    ({ rB with
        sp := spF, x19 := sretPtr, x20 := spF + 0x348#64, x21 := spF + 0x388#64,
        x22 := spF + 0xfe0#64, x25 := spF + 0x8b0#64, x26 := spF + 0x1600#64,
        x29 := spF + 0x1c90#64 })
    (h19 := h19B) (h20 := h20B) (h21 := h21B) (h22 := h22B) (h25 := h25B) (h26 := h26B)
    (h29 := h29B) (hsp := hspB)]
  dsimp only [spF]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x11a8; sym_bind_regs rCp
  rw [pack64_lo32 w28 ck0, pack64_hi32 w28 ck0]; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hdst_srk hdst_sck
  refine reaches_apply_sub hdst_srk (by sep_frame; exact Entails.rfl)
    (reaches_apply_sub hdst_sck (by sep_frame; exact Entails.rfl)
      (reaches_apply_sub (sepImp_mp_swap
          (PublicKeyAt ((rb0.sp - 7408#64) + 0x408#64) .full bundle.signedPreKeyPublic ∗
            ptsToU8 ((rb0.sp - 7408#64) + 0x459#64) .full (if selfS then 1#8 else 0#8))
          (InitiateParams75c m (rb0.sp - 7408#64) kpkClonePtr ourIk ourIdSk baseKp bundle selfS))
        (by sep_frame; exact Entails.rfl)
        (reaches_forget_u32 ((rb0.sp - 7408#64) + 0x1600#64) _ (by sep_frame; exact Entails.rfl)
          (reaches_forget_u32 ((rb0.sp - 7408#64) + 0x1604#64) _ (by sep_frame; exact Entails.rfl)
            (reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x1608#64) 16 rfl (by dsimp only [AtomSep.ptsToU128]; sep_frame; exact Entails.rfl)
              (reaches_forget_u64 ((rb0.sp - 7408#64) + 0x1618#64) _ (by sep_frame; exact Entails.rfl)
                (reaches_forget_u64 ((rb0.sp - 7408#64) + 0x1620#64) _ (by sep_frame; exact Entails.rfl)
                  (reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x1628#64) 16 rfl (by sep_frame; exact Entails.rfl)
                    (reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x1638#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_)))))))))
  have hm1600 : (ptsToUninit ((rb0.sp - 7408#64) + 0x1600#64) 4 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1604#64) 4 ∗
      ptsToUninit ((rb0.sp - 7408#64) + 0x1608#64) 16 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1618#64) 8 ∗
      ptsToUninit ((rb0.sp - 7408#64) + 0x1620#64) 8 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1628#64) 16 ∗
      ptsToUninit ((rb0.sp - 7408#64) + 0x1638#64) 16 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1648#64) 0x5f8) =
      (ptsToUninit ((rb0.sp - 7408#64) + 0x1600#64) 8 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1608#64) 8 ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x1610#64) 4 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1614#64) 4 ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x1618#64) 8 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1620#64) 4 ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x1624#64) 4 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1628#64) 0x618) := by
    have a := uninit_seg ((rb0.sp - 7408#64) + 0x1600#64) [4, 4, 16, 8, 8, 16, 16, 0x5f8] (N := 0x640)
    have b := uninit_seg ((rb0.sp - 7408#64) + 0x1600#64) [8, 8, 4, 4, 8, 4, 4, 0x618] (N := 0x640)
    dsimp only [UninitSegments] at a b; simp only [BitVec.add_assoc, BitVec.reduceAdd] at a b; exact a.symm.trans b
  refine reaches_apply_sub (Entails.of_eq hm1600) (by sep_frame; exact Entails.rfl)
    (reaches_materialize_uninit ((rb0.sp - 7408#64) + 0x1624#64) 4 (by sep_frame; exact Entails.rfl) fun padSpqr hpadSpqr => ?_)
  have hx0_cp : (BitVec.zeroExtend 32 (if selfS = true then 1#8 else 0#8) != 0#32) = selfS := by cases selfS <;> decide
  have _ := hx0_cp; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (hproto.spqr_chain_params_ok selfS); have hcsCp := ‹CalleeSavedPreserved _ _›
  sym_open_inv as ⟨hx0_ret, hx1_ret⟩; sym_bind_regs rAfterCp
  refine Reaches.mono_pre (by sep_perm)
    (bug06_spqr_init_11ac_to_11f0 (rb0 := rb0) (rAfterCp := rAfterCp) (rem := rem) (pa5 := pa5) (sa5 := sa5)
      (Rest := ptsToUninit (rb0.sp - 7408#64) 0x60 ∗
        ptsToU64 ((rb0.sp - 7408#64) + 0x60#64) .full ctPtr ∗ ptsToU64 ((rb0.sp - 7408#64) + 0x68#64) .full ctLen ∗
        ptsToU64 ((rb0.sp - 7408#64) + 0x70#64) .full ((rb0.sp - 7408#64) + 0x408#64) ∗
        ptsToU64 ((rb0.sp - 7408#64) + 0x78#64) .full ((rb0.sp - 7408#64) + 0x3c8#64) ∗
        BoxSliceRegsOwn m.Block ctPtr ctLen (8#8 :: ctBs) ∗
        InitiateLocals pl (rb0.sp - 7408#64) remotePtr localPtr sessPtr idPtr bundlePtr ∗
        SessionRecordRawOwn m.Block ((rb0.sp - 7408#64) + 0x128#64) .full [] none ∗
        InitiateParams75c m (rb0.sp - 7408#64) kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
        InitiateWakerSlotsAt (pl.atomAddr bug06WakerVtAtom.id) ((rb0.sp - 7408#64) + 0x5d8#64) ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x5f0#64) 0x2e0 ∗ ChainKeyAt ((rb0.sp - 7408#64) + 0x8d0#64) .full ck ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x8f4#64) 0x0c ∗ ChainKeyAt ((rb0.sp - 7408#64) + 0x920#64) .full sendCk ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x944#64) 0x7c ∗
        KeyPairAt ((rb0.sp - 7408#64) + 0x9c0#64) .full (initKeyPairFromRaw32 (coinsDraw tape2 32).1 (coinsDraw_fst_length tape2 32)) ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0xa00#64) 0x5e0 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1000#64) 0x600 ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x1628#64) 0x618 ∗ ptsTo ((rb0.sp - 7408#64) + 0x1c40#64) .full sendRk ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x1c60#64) 0x30 ∗ SavedRegs96 ((rb0.sp - 7408#64) + 0x1c90#64) rb0 ∗
        CoinsState pl dqTape (np2 + BitVec.ofNat 64 (min tape2.length 32)) (tape2.drop 32) ∗ Frame)
      sretPtr pqrKey padSpqr selfS hpl hctx hproto hsp0 hf_le (by omega) hpqr32 hpadSpqr (by omega) (by omega)
      rfl hx0_ret hx1_ret rfl rfl rfl rfl
      (by change rCp.x24 = _; dsimp only [rCp]; rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl) rfl
      (simdCsEq_of_cs (simdCsEq_v8_15 hsimdB) hcsCp)
      fun pa6 sa6 rS hpa6 hsa6 hspS h19S h20S h21S _ _ h24S h29S hsimdS => ?_)
  refine reaches_forget_spqrParams (p := (rb0.sp - 7408#64) + 0x1600#64)
      (authPtr := (rb0.sp - 7408#64) + 0x900#64) selfS hpqr32 (by sep_frame; exact Entails.rfl) ?_
  rw [hspqr]; dsimp only [SpqrByteVecResultOwn]; sym_open_inv as ⟨_⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  exact Reaches.mono_pre (by sep_perm)
    (bug06_post_spqr_ok_11f0_to_1274 (rb0 := rb0) (rS := rS) (rem := rem)
      (Rest := ptsToUninit (rb0.sp - 7408#64) 0x60 ∗
        ptsToU64 ((rb0.sp - 7408#64) + 0x60#64) .full ctPtr ∗ ptsToU64 ((rb0.sp - 7408#64) + 0x68#64) .full ctLen ∗
        ptsToU64 ((rb0.sp - 7408#64) + 0x70#64) .full ((rb0.sp - 7408#64) + 0x408#64) ∗
        ptsToU64 ((rb0.sp - 7408#64) + 0x78#64) .full ((rb0.sp - 7408#64) + 0x3c8#64) ∗
        BoxSliceRegsOwn m.Block ctPtr ctLen (8#8 :: ctBs) ∗
        InitiateLocals pl (rb0.sp - 7408#64) remotePtr localPtr sessPtr idPtr bundlePtr ∗
        SessionRecordRawOwn m.Block ((rb0.sp - 7408#64) + 0x128#64) .full [] none ∗
        InitiateParams75c m (rb0.sp - 7408#64) kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
        InitiateWakerSlotsAt (pl.atomAddr bug06WakerVtAtom.id) ((rb0.sp - 7408#64) + 0x5d8#64) ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x5f0#64) 0x2e0 ∗ ChainKeyAt ((rb0.sp - 7408#64) + 0x8d0#64) .full ck ∗
        ChainKeyAt ((rb0.sp - 7408#64) + 0x920#64) .full sendCk ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x944#64) 0x7c ∗
        KeyPairAt ((rb0.sp - 7408#64) + 0x9c0#64) .full (initKeyPairFromRaw32 (coinsDraw tape2 32).1 (coinsDraw_fst_length tape2 32)) ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0xa00#64) 0x5e0 ∗
        RustVecU8Own m.Block ((rb0.sp - 7408#64) + 0xfe8#64) .full pqState ∗
        ptsTo ((rb0.sp - 7408#64) + 0x1c40#64) .full sendRk ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1c60#64) 0x30 ∗
        SavedRegs96 ((rb0.sp - 7408#64) + 0x1c90#64) rb0 ∗
        CoinsState pl dqTape (np2 + BitVec.ofNat 64 (min tape2.length 32)) (tape2.drop 32) ∗ m.Heap pa6 sa6 ∗ Frame)
      sretPtr hctx hsp0 hf_le hspS h19S h20S h21S h24S h29S hsimdS
      fun r9 hsp9 h19_9 h20_9 h21_9 h24_9 h29_9 hsimd9 =>
        Reaches.mono_pre (by sep_perm)
          (hok pa6 sa6 r9 hsrk32 (by omega) (by omega) hsp9 h19_9 h20_9 h21_9 h24_9 h29_9 hsimd9))

/-! ## 4. Step 5 (`0x1274..0x1438`): Build `SessionState`, Relocate, Skip `log!`, Set Unack -/

set_option maxHeartbeats 400000 in
private theorem bug06_build_12c8_to_12f0 {Keep : SepProp} {rb0 rM : MachineRegs}
    {rem pa6b sa6b : Nat} {post : BitVec 64 → SepProp}
    (sretPtr ctPtr ctLen : BitVec 64) (ctBs sendRk pqState : List (BitVec 8))
    (ourIk : IdentityKey) (basePub : PublicKey) (sendKp : KeyPair) (bundle : PreKeyBundleData)
    (ck sendCk : ChainKey) (hpl : Bug06InitPlacement pl) (hctx : Bug06InitCtx pl ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 48 + m.freeStackNeed + pops.callStack ≤ rem) (hsrk32 : sendRk.length = 32)
    (hpa6b : pops.callPhys ≤ pa6b) (hsa6b : pops.callSlots ≤ sa6b)
    (hsp : rM.sp = rb0.sp - 7408#64) (hx19 : rM.x19 = sretPtr)
    (hx22 : rM.x22 = (rb0.sp - 7408#64) + 0x1600#64) (hx29 : rM.x29 = (rb0.sp - 7408#64) + 0x1c90#64)
    (hsimd : SimdCsEq rb0 rM)
    (hok : ∀ pa7 sa7 (r10 : MachineRegs), let spF := rb0.sp - 7408#64
      pa6b - pops.callPhys ≤ pa7 → sa6b - pops.callSlots ≤ sa7 → r10.sp = spF → r10.x19 = sretPtr →
      r10.x22 = spF + 0x1600#64 → r10.x29 = spF + 0x1c90#64 → SimdCsEq rb0 r10 →
      Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0x12f0#64)
        (ctx ∗ regsOwn r10 ∗ StackBelow spF rem ∗ ptsToUninit spF 0x80 ∗ ptsToUninit (spF + 0x5f0#64) 0x1010 ∗
          SessionStructureOwn m.Block (spF + 0x1600#64) .full (bug06Sd3 ourIk bundle basePub sendKp sendRk ck sendCk pqState ctBs) ∗
          ptsToUninit (spF + 0x1758#64) 0x538 ∗ m.Heap pa7 sa7 ∗ Keep) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0x12c8#64)
      (ctx ∗ regsOwn rM ∗ StackBelow spF rem ∗ ptsToUninit spF 0x60 ∗
        ptsToU64 (spF + 0x60#64) .full ctPtr ∗ ptsToU64 (spF + 0x68#64) .full ctLen ∗
        ptsToU64 (spF + 0x70#64) .full (spF + 0x408#64) ∗ ptsToU64 (spF + 0x78#64) .full (spF + 0x3c8#64) ∗
        BoxSliceRegsOwn m.Block ctPtr ctLen (8#8 :: ctBs) ∗ ptsToUninit (spF + 0x5f0#64) 0x2e0 ∗
        ChainKeyAt (spF + 0x8d0#64) .full ck ∗ ptsToUninit (spF + 0x8f4#64) 0x2c ∗
        ChainKeyAt (spF + 0x920#64) .full sendCk ∗ ptsToUninit (spF + 0x944#64) 0x7c ∗
        KeyPairAt (spF + 0x9c0#64) .full sendKp ∗ ptsToUninit (spF + 0xa00#64) 0x5e0 ∗
        SessionStructureOwn m.Block (spF + 0xfe0#64) .full
          { protoSessionNew 4#8 ourIk bundle.identityKey sendRk basePub pqState with
            receiverChains := [{ senderRatchetKey := bundle.signedPreKeyPublic.serialize
                                 senderRatchetKeyPrivate := [], messageKeys := []
                                 chainKey := some (.ofChainKey ck) }] } ∗
        ptsToUninit (spF + 0x1138#64) 0x4c8 ∗ ptsToUninit (spF + 0x1600#64) 344 ∗
        ptsToUninit (spF + 0x1758#64) 0x4e8 ∗ ptsTo (spF + 0x1c40#64) .full sendRk ∗
        ptsToUninit (spF + 0x1c60#64) 24 ∗ ptsToUninit (spF + 0x1c78#64) 24 ∗ m.Heap pa6b sa6b ∗ Keep) post := by
  have _ := hctx.initiate
  have _ := hpl.no_veneers bug06InitiateAtom.id 0x12dc
  have _ := hpl.no_veneers bug06InitiateAtom.id 0x12ec
  have ⟨_, _, _, _, _, h1600_al, h1600_344, _, _, _⟩ := frame_bounds hsp0 hf_le
  have _ := hsp0; have _ := hf_le; have _ := hrem; have _ := hpa6b; have _ := hsa6b
  have _ := h1600_al; have _ := h1600_344; dsimp only
  rw [regs_eq_of_fields rM
    ({ rM with
        sp := rb0.sp - 7408#64, x19 := sretPtr, x22 := (rb0.sp - 7408#64) + 0x1600#64,
        x29 := (rb0.sp - 7408#64) + 0x1c90#64 })
    (h19 := hx19) (h22 := hx22) (h29 := hx29) (hsp := hsp)]
  sym_steps to 0x12dc
  sym_call (hproto.session_state_with_send_ok ((rb0.sp - 7408#64) + 0x1600#64) ((rb0.sp - 7408#64) + 0xfe0#64)
    ((rb0.sp - 7408#64) + 0x9c0#64) ((rb0.sp - 7408#64) + 0x920#64) .full .full
    { protoSessionNew 4#8 ourIk bundle.identityKey sendRk basePub pqState with
      receiverChains := [{ senderRatchetKey := bundle.signedPreKeyPublic.serialize
                           senderRatchetKeyPrivate := [], messageKeys := []
                           chainKey := some (.ofChainKey ck) }] } sendKp sendCk pa6b sa6b)
  have hcs3 := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨pa7, sa7, hpa7, hsa7⟩
  have h60_pair : (ptsToU64 ((rb0.sp - 7408#64) + 0x60#64) .full ctPtr ∗
      ptsToU64 ((rb0.sp - 7408#64) + 0x68#64) .full ctLen) =
      ptsTo ((rb0.sp - 7408#64) + 0x60#64) .full (leBytes64 ctPtr ++ leBytes64 ctLen) := by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using ptsToU64_pair_eq ((rb0.sp - 7408#64) + 0x60#64) ctPtr ctLen
  sep_rw [Entails.of_eq h60_pair]; sym_steps to 0x12ec
  sym_call (hproto.session_state_set_kyber_ct_ok ((rb0.sp - 7408#64) + 0x1600#64)
    { (protoSessionNew 4#8 ourIk bundle.identityKey sendRk basePub pqState) with
      receiverChains := [{ senderRatchetKey := bundle.signedPreKeyPublic.serialize
                           senderRatchetKeyPrivate := [], messageKeys := []
                           chainKey := some (.ofChainKey ck) }]
      senderChain := some { senderRatchetKey := sendKp.publicKey.serialize
                            senderRatchetKeyPrivate := sendKp.privateKey.bytes.toList
                            messageKeys := [], chainKey := some (.ofChainKey sendCk) } }
    (8#8 :: ctBs) pa7 sa7)
  have hcs4 := ‹CalleeSavedPreserved _ _›; sym_bind_regs r10
  refine reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x60#64) 16 rfl (by sep_frame; exact Entails.rfl)
    (reaches_forget_u64 ((rb0.sp - 7408#64) + 0x70#64) _ (by sep_frame; exact Entails.rfl)
      (reaches_forget_u64 ((rb0.sp - 7408#64) + 0x78#64) _ (by sep_frame; exact Entails.rfl)
        (reaches_forget_chainKey ((rb0.sp - 7408#64) + 0x8d0#64) ck (by sep_frame; exact Entails.rfl)
          (reaches_forget_chainKey ((rb0.sp - 7408#64) + 0x920#64) sendCk (by sep_frame; exact Entails.rfl)
            (reaches_forget_keyPair ((rb0.sp - 7408#64) + 0x9c0#64) sendKp (by sep_frame; exact Entails.rfl)
              (reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x1c40#64) 32 hsrk32 (by sep_frame; exact Entails.rfl) ?_))))))
  have hm_top := uninit_seg (rb0.sp - 7408#64) [0x60, 16, 8, 8] (N := 0x80)
  have hm_mid := uninit_seg ((rb0.sp - 7408#64) + 0x5f0#64) [0x2e0, 36, 0x2c, 36, 0x7c, 64, 0x5e0, 344, 0x4c8] (N := 0x1010)
  have hm_bot := uninit_seg ((rb0.sp - 7408#64) + 0x1758#64) [0x4e8, 32, 24, 24] (N := 0x538)
  exact Reaches.mono_pre
    (by rw [hm_top, hm_mid, hm_bot]; dsimp only [UninitSegments, protoSessionNew, bug06Sd3]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
    (hok pa7 sa7 r10 hpa7 hsa7 rfl rfl rfl rfl (simdCsEq_of_cs (simdCsEq_of_cs hsimd hcs3) hcs4))

set_option maxHeartbeats 400000 in
private theorem bug06_build_state_1274_to_12f0 {Keep : SepProp} {rb0 r9 : MachineRegs}
    {rem pa6 sa6 : Nat} {post : BitVec 64 → SepProp}
    (sretPtr ctPtr ctLen : BitVec 64) (ctBs sendRk pqState : List (BitVec 8))
    (ourIk : IdentityKey) (basePub : PublicKey) (sendKp : KeyPair) (bundle : PreKeyBundleData)
    (ck sendCk : ChainKey) (hpl : Bug06InitPlacement pl) (hctx : Bug06InitCtx pl ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 48 + m.freeStackNeed + pops.callStack ≤ rem) (hsrk32 : sendRk.length = 32)
    (hpa6 : 3 * pops.callPhys ≤ pa6) (hsa6 : 3 * pops.callSlots ≤ sa6)
    (hsp : r9.sp = rb0.sp - 7408#64) (hx19 : r9.x19 = sretPtr)
    (hx20 : r9.x20 = (rb0.sp - 7408#64) + 0x348#64) (hx21 : r9.x21 = (rb0.sp - 7408#64) + 0x388#64)
    (hx24 : r9.x24 = (rb0.sp - 7408#64) + 0x1c40#64) (hx29 : r9.x29 = (rb0.sp - 7408#64) + 0x1c90#64)
    (hsimd : SimdCsEq rb0 r9)
    (hok : ∀ pa7 sa7 (r10 : MachineRegs), let spF := rb0.sp - 7408#64
      pa6 - 3 * pops.callPhys ≤ pa7 → sa6 - 3 * pops.callSlots ≤ sa7 → r10.sp = spF → r10.x19 = sretPtr →
      r10.x22 = spF + 0x1600#64 → r10.x29 = spF + 0x1c90#64 → SimdCsEq rb0 r10 →
      Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0x12f0#64)
        (ctx ∗ regsOwn r10 ∗ StackBelow spF rem ∗ ptsToUninit spF 0x80 ∗
          IdentityKeyAt (spF + 0x348#64) .full ourIk ∗ PublicKeyAt (spF + 0x388#64) .full basePub ∗
          IdentityKeyAt (spF + 0x3c8#64) .full bundle.identityKey ∗
          PublicKeyAt (spF + 0x408#64) .full bundle.signedPreKeyPublic ∗ ptsToUninit (spF + 0x5f0#64) 0x1010 ∗
          SessionStructureOwn m.Block (spF + 0x1600#64) .full (bug06Sd3 ourIk bundle basePub sendKp sendRk ck sendCk pqState ctBs) ∗
          ptsToUninit (spF + 0x1758#64) 0x538 ∗ m.Heap pa7 sa7 ∗ Keep) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0x1274#64)
      (ctx ∗ regsOwn r9 ∗ StackBelow spF rem ∗ ptsToUninit spF 0x60 ∗
        ptsToU64 (spF + 0x60#64) .full ctPtr ∗ ptsToU64 (spF + 0x68#64) .full ctLen ∗
        ptsToU64 (spF + 0x70#64) .full (spF + 0x408#64) ∗ ptsToU64 (spF + 0x78#64) .full (spF + 0x3c8#64) ∗
        BoxSliceRegsOwn m.Block ctPtr ctLen (8#8 :: ctBs) ∗ IdentityKeyAt (spF + 0x348#64) .full ourIk ∗
        PublicKeyAt (spF + 0x388#64) .full basePub ∗ IdentityKeyAt (spF + 0x3c8#64) .full bundle.identityKey ∗
        PublicKeyAt (spF + 0x408#64) .full bundle.signedPreKeyPublic ∗ ptsToUninit (spF + 0x5f0#64) 0x2e0 ∗
        ChainKeyAt (spF + 0x8d0#64) .full ck ∗ ptsToUninit (spF + 0x8f4#64) 0x2c ∗
        ChainKeyAt (spF + 0x920#64) .full sendCk ∗ ptsToUninit (spF + 0x944#64) 0x7c ∗
        KeyPairAt (spF + 0x9c0#64) .full sendKp ∗ ptsToUninit (spF + 0xa00#64) 0x5e0 ∗
        ptsToU64 (spF + 0xfe0#64) .full 0#64 ∗ RustVecU8Own m.Block (spF + 0xfe8#64) .full pqState ∗
        ptsToUninit (spF + 0x1000#64) 0xc40 ∗ ptsTo (spF + 0x1c40#64) .full sendRk ∗
        ptsToUninit (spF + 0x1c60#64) 0x30 ∗ m.Heap pa6 sa6 ∗ Keep) post := by
  have _ := hctx.initiate
  have _ := hpl.no_veneers bug06InitiateAtom.id 0x12ac
  have _ := hpl.no_veneers bug06InitiateAtom.id 0x12c4
  have ⟨_, _, _, hfe0_al, hfe0_344, h1600_al, h1600_344, _, h1c40_32, h1c60_24⟩ := frame_bounds hsp0 hf_le
  have hc40 : ptsToUninit ((rb0.sp - 7408#64) + 0x1000#64) 0xc40 =
      (ptsToUninit ((rb0.sp - 7408#64) + 0x1000#64) 312 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1138#64) 0x4c8 ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x1600#64) 344 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1758#64) 0x4e8) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
      uninit_seg ((rb0.sp - 7408#64) + 0x1000#64) [312, 0x4c8, 344, 0x4e8]
  have h1c60 : ptsToUninit ((rb0.sp - 7408#64) + 0x1c60#64) 0x30 =
      (ptsToUninit ((rb0.sp - 7408#64) + 0x1c60#64) 8 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1c68#64) 16 ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x1c78#64) 24) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
      uninit_seg ((rb0.sp - 7408#64) + 0x1c60#64) [8, 16, 24]
  have _ := hsp0; have _ := hf_le; have _ := hrem; have _ := h1c40_32
  have _ := h1600_al; have _ := h1600_344; have _ := hfe0_al; have _ := hfe0_344
  dsimp only; sep_rw [Entails.of_eq hc40]; sep_rw [Entails.of_eq h1c60]
  refine reaches_apply_sub (reloc_vecU8 m.Block .full pqState ((rb0.sp - 7408#64) + 0xfe8#64)
    ((rb0.sp - 7408#64) + 0x1c60#64) h1c60_24) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨bsPq, hlPq⟩
  have hsplit24 : ∀ (a : BitVec 64), ptsTo a .full bsPq =
      (ptsToU64 a .full (word64OfBytesLE bsPq 0) ∗ ptsToU128 (a + 8#64) .full (word128OfBytesLE (bsPq.drop 8) 0)) := fun a => by
    rw [split_ptsTo_word64 a (n := 16) hlPq, split_ptsTo_word128 (a + 8#64) (n := 0) (by simp [hlPq]),
      show (bsPq.drop 8).drop 16 = [] by apply List.eq_nil_of_length_eq_zero; simp [hlPq],
      AtomSep.ptsTo_nil, sepConj_emp]
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using hsplit24 ((rb0.sp - 7408#64) + 0xfe8#64))]
  rw [regs_eq_of_fields r9
    ({ r9 with
        sp := rb0.sp - 7408#64, x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x348#64,
        x21 := (rb0.sp - 7408#64) + 0x388#64, x24 := (rb0.sp - 7408#64) + 0x1c40#64,
        x29 := (rb0.sp - 7408#64) + 0x1c90#64 })
    (h19 := hx19) (h20 := hx20) (h21 := hx21) (h24 := hx24) (h29 := hx29) (hsp := hsp)]
  sym_steps to 0x12ac
  have hpq_dst : (ptsTo ((rb0.sp - 7408#64) + 0x1c60#64) .full (leBytes64 (word64OfBytesLE bsPq 0)) ∗
      ptsTo ((rb0.sp - 7408#64) + 0x1c68#64) .full (leBytes128 (word128OfBytesLE (bsPq.drop 8) 0)) ∗
      (ptsTo ((rb0.sp - 7408#64) + 0x1c60#64) .full bsPq -∗
        RustVecU8Own m.Block ((rb0.sp - 7408#64) + 0x1c60#64) .full pqState)) ⊢
      RustVecU8Own m.Block ((rb0.sp - 7408#64) + 0x1c60#64) .full pqState := by
    have hjoin := hsplit24 ((rb0.sp - 7408#64) + 0x1c60#64)
    dsimp only [ptsToU64, ptsToU128] at hjoin; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hjoin
    rw [← sepConj_assoc, ← hjoin]; exact sepImp_mp_swap _ _
  refine reaches_apply_sub hpq_dst (by sep_frame; exact Entails.rfl) ?_
  have _ : pops.callPhys ≤ pa6 := by omega
  have _ : pops.callSlots ≤ sa6 := by omega
  sym_call (hproto.session_state_new_ok ((rb0.sp - 7408#64) + 0x1600#64) ((rb0.sp - 7408#64) + 0x348#64)
    ((rb0.sp - 7408#64) + 0x3c8#64) ((rb0.sp - 7408#64) + 0x1c40#64) ((rb0.sp - 7408#64) + 0x388#64)
    ((rb0.sp - 7408#64) + 0x1c60#64) .full .full .full .full 4#8 ourIk bundle.identityKey sendRk basePub pqState pa6 sa6)
  have hcs1 := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨pa6a, sa6a, hpa6a, hsa6a⟩
  refine reaches_forget_u64 ((rb0.sp - 7408#64) + 0xfe0#64) 0#64 (by sep_frame; exact Entails.rfl)
    (reaches_forget_u64 ((rb0.sp - 7408#64) + 0xfe8#64) _ (by sep_frame; exact Entails.rfl)
      (reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0xff0#64) 16 rfl (by dsimp only [ptsToU128]; sep_frame; exact Entails.rfl) ?_))
  have hfe0_m : ptsToUninit ((rb0.sp - 7408#64) + 0xfe0#64) 8 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0xfe8#64) 8 ∗
      ptsToUninit ((rb0.sp - 7408#64) + 0xff0#64) 16 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1000#64) 312 ⊢
      ptsToUninit ((rb0.sp - 7408#64) + 0xfe0#64) 344 := by
    rw [uninit_seg ((rb0.sp - 7408#64) + 0xfe0#64) [8, 8, 16, 312] (N := 344)]
    dsimp only [UninitSegments]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  refine reaches_apply_sub hfe0_m (by sep_frame; exact Entails.rfl) ?_
  have _ : pops.callPhys ≤ pa6a := by omega
  have _ : pops.callSlots ≤ sa6a := by omega
  have _ : (protoSessionNew 4#8 ourIk bundle.identityKey sendRk basePub pqState).receiverChains.length ≤ 5 := Nat.zero_le 5
  sym_steps to 0x12c4
  sym_call (hproto.session_state_with_recv_ok ((rb0.sp - 7408#64) + 0xfe0#64) ((rb0.sp - 7408#64) + 0x1600#64)
    ((rb0.sp - 7408#64) + 0x408#64) ((rb0.sp - 7408#64) + 0x8d0#64) .full .full
    (protoSessionNew 4#8 ourIk bundle.identityKey sendRk basePub pqState) bundle.signedPreKeyPublic ck pa6a sa6a)
  have hcs2 := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨pa6b, sa6b, hpa6b, hsa6b⟩; sym_bind_regs rM
  refine Reaches.mono_pre
    (by dsimp only [protoSessionNew, List.length_nil, Nat.zero_sub, List.nil_append, List.drop]; sep_frame; exact Entails.rfl)
    (bug06_build_12c8_to_12f0 (rb0 := rb0) (rM := rM) (rem := rem) (pa6b := pa6b) (sa6b := sa6b)
      sretPtr ctPtr ctLen ctBs sendRk pqState ourIk basePub sendKp bundle ck sendCk
      hpl hctx hproto hsp0 hf_le hrem hsrk32 (by omega) (by omega) rfl rfl rfl rfl
      (simdCsEq_of_cs (simdCsEq_of_cs hsimd hcs1) hcs2)
      fun pa7 sa7 r10 hpa7 hsa7 hsp10 h19_10 h22_10 h29_10 hsimd10 =>
        Reaches.mono_pre (by sep_perm) (hok pa7 sa7 r10 (by omega) (by omega) hsp10 h19_10 h22_10 h29_10 hsimd10))

private theorem pack_reloc_sd3 {block : BitVec 64 → Nat → SepProp} (spF : BitVec 64) (w0 : BitVec 64)
    (bs336 : List (BitVec 8)) (hl336 : bs336.length = 336) (sd : ProtoSessionData) :
    (ptsTo (spF + 0x460#64) .full (leBytes64 w0) ∗
      ptsTo (spF + 0x468#64) .full (leBytes64 (word64OfBytesLE (bs336.take 48) 0)) ∗
      ptsTo (spF + 0x470#64) .full (leBytes64 (word64OfBytesLE ((bs336.take 48).drop 8) 0)) ∗
      ptsTo (spF + 0x478#64) .full (leBytes64 (word64OfBytesLE ((bs336.take 48).drop 16) 0)) ∗
      ptsTo (spF + 0x480#64) .full (leBytes64 (word64OfBytesLE ((bs336.take 48).drop 24) 0)) ∗
      ptsTo (spF + 0x488#64) .full (leBytes64 (word64OfBytesLE ((bs336.take 48).drop 32) 0)) ∗
      ptsTo (spF + 0x490#64) .full (leBytes64 (word64OfBytesLE ((bs336.take 48).drop 40) 0)) ∗
      ptsTo (spF + 0x498#64) .full (bs336.drop 48) ∗
      ((ptsToU64 (spF + 0x460#64) .full w0 ∗ ptsTo ((spF + 0x460#64) + 8#64) .full bs336) -∗
        SessionStructureOwn block (spF + 0x460#64) .full sd)) ⊢
    SessionStructureOwn block (spF + 0x460#64) .full sd := by
  have hl48 : (bs336.take 48).length = 48 := by simp [hl336]
  have hb48 := (split_ptsTo_48_6x64 (spF + 0x468#64) hl48).symm
  have hb_all := (ptsTo_append (addr := spF + 0x468#64) (dq := .full)
    (bs1 := bs336.take 48) (bs2 := bs336.drop 48) (by simp [hl336])).symm
  rw [List.take_append_drop 48 bs336, show BitVec.ofNat 64 (bs336.take 48).length = 48#64 by simp [hl48]] at hb_all
  dsimp only [ptsToU64] at hb48 ⊢; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hb48 hb_all ⊢
  have hhead : (ptsTo (spF + 0x460#64) .full (leBytes64 w0) ∗
      ptsTo (spF + 0x468#64) .full (leBytes64 (word64OfBytesLE (bs336.take 48) 0)) ∗
      ptsTo (spF + 0x470#64) .full (leBytes64 (word64OfBytesLE ((bs336.take 48).drop 8) 0)) ∗
      ptsTo (spF + 0x478#64) .full (leBytes64 (word64OfBytesLE ((bs336.take 48).drop 16) 0)) ∗
      ptsTo (spF + 0x480#64) .full (leBytes64 (word64OfBytesLE ((bs336.take 48).drop 24) 0)) ∗
      ptsTo (spF + 0x488#64) .full (leBytes64 (word64OfBytesLE ((bs336.take 48).drop 32) 0)) ∗
      ptsTo (spF + 0x490#64) .full (leBytes64 (word64OfBytesLE ((bs336.take 48).drop 40) 0)) ∗
      ptsTo (spF + 0x498#64) .full (bs336.drop 48)) ⊢
      (ptsTo (spF + 0x460#64) .full (leBytes64 w0) ∗ ptsTo (spF + 0x468#64) .full bs336) := by
    rw [← hb_all, ← hb48]; simp only [sepConj_assoc]; exact Entails.rfl
  exact Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hhead) (sepImp_mp_swap _ _))

private theorem reaches_forget_reloc_scratch {pc : BitVec 64} {P R : SepProp} (spF : BitVec 64)
    {w0 v1 v2 v3 v4 v5 v6 : BitVec 64} {bs288 : List (BitVec 8)} (hl288 : bs288.length = 288)
    {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (ptsToUninit (spF + 0x5f0#64) 0x180 ∗ ptsTo (spF + 0x770#64) .full bs288 ∗
      ptsToUninit (spF + 0x890#64) 0xd70 ∗ ptsToU64 (spF + 0x1600#64) .full w0 ∗
      ptsToU64 (spF + 0x1608#64) .full v1 ∗ ptsToU64 (spF + 0x1610#64) .full v2 ∗
      ptsToU64 (spF + 0x1618#64) .full v3 ∗ ptsToU64 (spF + 0x1620#64) .full v4 ∗
      ptsToU64 (spF + 0x1628#64) .full v5 ∗ ptsToU64 (spF + 0x1630#64) .full v6 ∗
      ptsTo (spF + 0x1638#64) .full bs288 ∗ ptsToUninit (spF + 0x1758#64) 0x538) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗ R) post) :
    Reaches onExit pc P post := by
  have hm_5f0 := uninit_seg (spF + 0x5f0#64) [0x180, 288, 0xd70, 8, 8, 8, 8, 8, 8, 8, 288, 0x538] (N := 0x16a0)
  refine Reaches.mono_pre hperm (reaches_forget_ptsTo_len (spF + 0x770#64) 288 hl288 (by sep_frame; exact Entails.rfl)
    (reaches_forget_u64 (spF + 0x1600#64) w0 (by sep_frame; exact Entails.rfl)
      (reaches_forget_u64 (spF + 0x1608#64) v1 (by sep_frame; exact Entails.rfl)
        (reaches_forget_u64 (spF + 0x1610#64) v2 (by sep_frame; exact Entails.rfl)
          (reaches_forget_u64 (spF + 0x1618#64) v3 (by sep_frame; exact Entails.rfl)
            (reaches_forget_u64 (spF + 0x1620#64) v4 (by sep_frame; exact Entails.rfl)
              (reaches_forget_u64 (spF + 0x1628#64) v5 (by sep_frame; exact Entails.rfl)
                (reaches_forget_u64 (spF + 0x1630#64) v6 (by sep_frame; exact Entails.rfl)
                  (reaches_forget_ptsTo_len (spF + 0x1638#64) 288 hl288 (by sep_frame; exact Entails.rfl) ?_)))))))))
  exact Reaches.mono_pre
    (by rw [hm_5f0]; dsimp only [UninitSegments]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm) hk

set_option maxHeartbeats 400000 in
private theorem bug06_logskip_1338_to_1404 {Keep : SepProp} {rb0 rK : MachineRegs} {rem : Nat}
    {post : BitVec 64 → SepProp} (sretPtr w0 : BitVec 64) (bs336 : List (BitVec 8))
    (hl336 : bs336.length = 336) (sd : ProtoSessionData)
    (hctx : Bug06InitCtx pl ctx) (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hsp : rK.sp = rb0.sp - 7408#64) (hx19 : rK.x19 = sretPtr) (hx20 : rK.x20 = w0)
    (hx21 : rK.x21 = word64OfBytesLE ((bs336.take 48).drop 40) 0)
    (hx22 : rK.x22 = (rb0.sp - 7408#64) + 0x80#64)
    (hx24 : rK.x24 = word64OfBytesLE ((bs336.take 48).drop 32) 0)
    (hx25 : rK.x25 = word64OfBytesLE ((bs336.take 48).drop 16) 0)
    (hx26 : rK.x26 = word64OfBytesLE (bs336.take 48) 0)
    (hx27 : rK.x27 = word64OfBytesLE ((bs336.take 48).drop 8) 0)
    (hx28 : rK.x28 = word64OfBytesLE ((bs336.take 48).drop 24) 0)
    (hx29 : rK.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 rK)
    (hok : ∀ rM : MachineRegs, let spF := rb0.sp - 7408#64
      rM.sp = spF → rM.x19 = sretPtr → rM.x20 = spF + 0x460#64 → rM.x22 = spF + 0x80#64 →
      rM.x29 = spF + 0x1c90#64 → SimdCsEq rb0 rM →
      Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0x1404#64)
        (ctx ∗ regsOwn rM ∗ StackBelow spF rem ∗ SessionStructureOwn m.Block (spF + 0x460#64) .full sd ∗
          ptsToUninit (spF + 0x5b8#64) 1 ∗ ptsToU8 (spF + 0x5b9#64) .full 1#8 ∗
          ptsToUninit (spF + 0x5ba#64) 6 ∗ ptsToUninit (spF + 0x5c0#64) 24 ∗
          ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗ Keep) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0x1338#64)
      (ctx ∗ regsOwn rK ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x460#64) 8 ∗
        ptsToUninit (spF + 0x468#64) 8 ∗ ptsToUninit (spF + 0x470#64) 8 ∗ ptsToUninit (spF + 0x478#64) 8 ∗
        ptsToUninit (spF + 0x480#64) 8 ∗ ptsToUninit (spF + 0x488#64) 8 ∗ ptsToUninit (spF + 0x490#64) 8 ∗
        ptsTo (spF + 0x498#64) .full (bs336.drop 48) ∗ ptsToUninit (spF + 0x5b8#64) 1 ∗
        ptsToUninit (spF + 0x5b9#64) 1 ∗ ptsToUninit (spF + 0x5ba#64) 6 ∗ ptsToUninit (spF + 0x5c0#64) 24 ∗
        ptsToUninit (spF + 0x5f0#64) 0x180 ∗ ptsTo (spF + 0x770#64) .full (bs336.drop 48) ∗
        ptsToUninit (spF + 0x890#64) 0xd70 ∗ ptsToU64 (spF + 0x1600#64) .full w0 ∗
        ptsToU64 (spF + 0x1608#64) .full (word64OfBytesLE (bs336.take 48) 0) ∗
        ptsToU64 (spF + 0x1610#64) .full (word64OfBytesLE ((bs336.take 48).drop 8) 0) ∗
        ptsToU64 (spF + 0x1618#64) .full (word64OfBytesLE ((bs336.take 48).drop 16) 0) ∗
        ptsToU64 (spF + 0x1620#64) .full (word64OfBytesLE ((bs336.take 48).drop 24) 0) ∗
        ptsToU64 (spF + 0x1628#64) .full (word64OfBytesLE ((bs336.take 48).drop 32) 0) ∗
        ptsToU64 (spF + 0x1630#64) .full (word64OfBytesLE ((bs336.take 48).drop 40) 0) ∗
        ptsTo (spF + 0x1638#64) .full (bs336.drop 48) ∗ ptsToUninit (spF + 0x1758#64) 0x538 ∗
        ((ptsToU64 (spF + 0x460#64) .full w0 ∗ ptsTo ((spF + 0x460#64) + 8#64) .full bs336) -∗
          SessionStructureOwn m.Block (spF + 0x460#64) .full sd) ∗ Keep) post := by
  have _ := hctx.initiate; have hl288 : (bs336.drop 48).length = 288 := by simp [hl336]
  have _ := hsp0; have _ := hf_le; dsimp only
  rw [regs_eq_of_fields rK
    ({ rK with
        sp := rb0.sp - 7408#64, x19 := sretPtr, x20 := w0,
        x21 := word64OfBytesLE ((bs336.take 48).drop 40) 0, x22 := (rb0.sp - 7408#64) + 0x80#64,
        x24 := word64OfBytesLE ((bs336.take 48).drop 32) 0, x25 := word64OfBytesLE ((bs336.take 48).drop 16) 0,
        x26 := word64OfBytesLE (bs336.take 48) 0, x27 := word64OfBytesLE ((bs336.take 48).drop 8) 0,
        x28 := word64OfBytesLE ((bs336.take 48).drop 24) 0, x29 := (rb0.sp - 7408#64) + 0x1c90#64 })
    (h19 := hx19) (h20 := hx20) (h21 := hx21) (h22 := hx22) (h24 := hx24)
    (h25 := hx25) (h26 := hx26) (h27 := hx27) (h28 := hx28) (h29 := hx29) (hsp := hsp)]
  refine reaches_pers_extract hproto.maxLogOff ?_; dsimp only [MaxLogOffCtx]
  refine reaches_ptsTo_lt_pow64 (ptr := pl.symAddr maxLogLevelFilterSym) (bs := leBytes64 0#64)
    (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) fun hlog_va => ?_
  dsimp only [maxLogLevelFilterSym] at hlog_va ⊢; sym_steps to 0x1404
  (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_bind_regs rM
  refine reaches_apply_sub (pack_reloc_sd3 (rb0.sp - 7408#64) w0 bs336 hl336 sd) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_reloc_scratch (rb0.sp - 7408#64) hl288 (by sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre (by dsimp only [ptsToU8]; sep_perm) (hok rM rfl rfl rfl rfl rfl hsimd)

set_option maxHeartbeats 400000 in
set_option maxRecDepth 2000 in
private theorem bug06_reloc_12f0_to_1404 {Keep : SepProp} {rb0 r10 : MachineRegs} {rem : Nat}
    {post : BitVec 64 → SepProp} (sretPtr : BitVec 64) (sd : ProtoSessionData)
    (hpl : Bug06InitPlacement pl) (hctx : Bug06InitCtx pl ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat) (hrem : 0 ≤ rem)
    (hsp : r10.sp = rb0.sp - 7408#64) (hx19 : r10.x19 = sretPtr)
    (hx22 : r10.x22 = (rb0.sp - 7408#64) + 0x1600#64) (hx29 : r10.x29 = (rb0.sp - 7408#64) + 0x1c90#64)
    (hsimd : SimdCsEq rb0 r10)
    (hok : ∀ rM : MachineRegs, let spF := rb0.sp - 7408#64
      rM.sp = spF → rM.x19 = sretPtr → rM.x20 = spF + 0x460#64 → rM.x22 = spF + 0x80#64 →
      rM.x29 = spF + 0x1c90#64 → SimdCsEq rb0 rM →
      Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0x1404#64)
        (ctx ∗ regsOwn rM ∗ StackBelow spF rem ∗ SessionStructureOwn m.Block (spF + 0x460#64) .full sd ∗
          ptsToUninit (spF + 0x5b8#64) 1 ∗ ptsToU8 (spF + 0x5b9#64) .full 1#8 ∗
          ptsToUninit (spF + 0x5ba#64) 6 ∗ ptsToUninit (spF + 0x5c0#64) 24 ∗
          ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗ Keep) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0x12f0#64)
      (ctx ∗ regsOwn r10 ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x460#64) 0x178 ∗
        ptsToUninit (spF + 0x5f0#64) 0x1010 ∗ SessionStructureOwn m.Block (spF + 0x1600#64) .full sd ∗
        ptsToUninit (spF + 0x1758#64) 0x538 ∗ Keep) post := by
  have _ := hctx.initiate
  have _ := hpl.no_veneers bug06InitiateAtom.id 0x1318
  have _ := hpl.no_veneers bug06InitiateAtom.id 0x1334
  have h5f0_sp : ptsToUninit ((rb0.sp - 7408#64) + 0x5f0#64) 0x1010 =
      (ptsToUninit ((rb0.sp - 7408#64) + 0x5f0#64) 0x180 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x770#64) 288 ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x890#64) 0xd70) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
      uninit_seg ((rb0.sp - 7408#64) + 0x5f0#64) [0x180, 288, 0xd70]
  have h460_sp : ptsToUninit ((rb0.sp - 7408#64) + 0x460#64) 0x178 =
      (ptsToUninit ((rb0.sp - 7408#64) + 0x460#64) 8 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x468#64) 8 ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x470#64) 8 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x478#64) 8 ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x480#64) 8 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x488#64) 8 ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x490#64) 8 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x498#64) 288 ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x5b8#64) 1 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x5b9#64) 1 ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x5ba#64) 6 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x5c0#64) 24) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
      uninit_seg ((rb0.sp - 7408#64) + 0x460#64) [8, 8, 8, 8, 8, 8, 8, 288, 1, 1, 6, 24]
  have h460_344 : ((rb0.sp - 7408#64) + 0x460#64).toNat + (8 + 336) ≤ 2 ^ 64 := by bv_omega
  have _ := hsp0; have _ := hf_le; have _ := hrem; dsimp only
  refine reaches_apply_sub (relocHead_sessionStructure m.Block sd ((rb0.sp - 7408#64) + 0x1600#64)
    ((rb0.sp - 7408#64) + 0x460#64) h460_344) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨w0, bs336, hw0, hl336⟩
  have hl48 : (bs336.take 48).length = 48 := by simp [hl336]
  have hbs336_sp : ptsTo ((rb0.sp - 7408#64) + 0x1608#64) .full bs336 =
      (ptsTo ((rb0.sp - 7408#64) + 0x1608#64) .full (bs336.take 48) ∗
        ptsTo ((rb0.sp - 7408#64) + 0x1638#64) .full (bs336.drop 48)) := by
    have ha := ptsTo_append (addr := (rb0.sp - 7408#64) + 0x1608#64) (dq := .full)
      (bs1 := bs336.take 48) (bs2 := bs336.drop 48) (by simp [hl336])
    rw [List.take_append_drop 48 bs336, show BitVec.ofNat 64 (bs336.take 48).length = 48#64 by simp [hl48]] at ha
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using ha
  sep_rw [Entails.of_eq hbs336_sp]
  sep_rw [Entails.of_eq (split_ptsTo_48_6x64 ((rb0.sp - 7408#64) + 0x1608#64) hl48)]
  sep_rw [Entails.of_eq h5f0_sp]; sep_rw [Entails.of_eq h460_sp]
  rw [regs_eq_of_fields r10
    ({ r10 with
        sp := rb0.sp - 7408#64, x19 := sretPtr, x22 := (rb0.sp - 7408#64) + 0x1600#64,
        x29 := (rb0.sp - 7408#64) + 0x1c90#64 })
    (h19 := hx19) (h22 := hx22) (h29 := hx29) (hsp := hsp)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x1318
  sym_call (memcpy_uninit_ctx_ok .full (bs336.drop 48) hpl.sym_memcpy hctx.memcpy)
  have hcsM1 := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨_⟩
  sym_steps to 0x1320; sym_branch hcmn1
  · exact False.elim (neg1_add1_ne_zero_iff hw0.1 (beq_iff_eq.mp hcmn1))
  sym_steps to 0x1334
  sym_call (memcpy_uninit_ctx_ok .full (bs336.drop 48) hpl.sym_memcpy hctx.memcpy)
  have hcsM2 := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨_⟩; sym_bind_regs rK
  exact Reaches.mono_pre (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
    (bug06_logskip_1338_to_1404 (rb0 := rb0) (rK := rK) (rem := rem) sretPtr w0 bs336 hl336 sd
      hctx hproto hsp0 hf_le rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (simdCsEq_of_cs (simdCsEq_of_cs hsimd hcsM1) hcsM2) hok)

set_option maxHeartbeats 400000 in
private theorem bug06_unack_1404_to_1438 {Keep : SepProp} {rb0 rM : MachineRegs}
    {rem pa7 sa7 : Nat} {dqB : Dfrac} {post : BitVec 64 → SepProp}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr : BitVec 64)
    (ctBs sendRk pqState : List (BitVec 8)) (ourIk : IdentityKey) (basePub : PublicKey)
    (sendKp : KeyPair) (bundle : PreKeyBundleData) (ck sendCk : ChainKey)
    (hpl : Bug06InitPlacement pl) (hctx : Bug06InitCtx pl ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat) (hrem : pops.callStack ≤ rem)
    (hpa7 : pops.callPhys ≤ pa7) (hsa7 : pops.callSlots ≤ sa7)
    (hsp : rM.sp = rb0.sp - 7408#64) (hx19 : rM.x19 = sretPtr)
    (hx20 : rM.x20 = (rb0.sp - 7408#64) + 0x460#64) (hx22 : rM.x22 = (rb0.sp - 7408#64) + 0x80#64)
    (hx29 : rM.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 rM)
    (hok : ∀ pa8 sa8 (r11 : MachineRegs), let spF := rb0.sp - 7408#64
      pa7 - pops.callPhys ≤ pa8 → sa7 - pops.callSlots ≤ sa8 → r11.sp = spF → r11.x19 = sretPtr →
      r11.x20 = spF + 0x460#64 → r11.x22 = spF + 0x80#64 → r11.x29 = spF + 0x1c90#64 → SimdCsEq rb0 r11 →
      Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0x1438#64)
        (ctx ∗ regsOwn r11 ∗ StackBelow spF rem ∗ InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
          OptPreKeyIdAt (spF + 0x300#64) .full bundle.preKeyId ∗ PublicKeyAt (spF + 0x298#64) .full basePub ∗
          SessionStructureOwn m.Block (spF + 0x460#64) .full
            (initPreRegSessionState ourIk bundle basePub sendKp sendRk ck sendCk pqState ctBs) ∗
          PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ m.Heap pa8 sa8 ∗ Keep) post)
    (hunack : pops.allowSetUnack := by trivial) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0x1404#64)
      (ctx ∗ regsOwn rM ∗ StackBelow spF rem ∗ InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        OptPreKeyIdAt (spF + 0x300#64) .full bundle.preKeyId ∗ PublicKeyAt (spF + 0x298#64) .full basePub ∗
        SessionStructureOwn m.Block (spF + 0x460#64) .full
          (bug06Sd3 ourIk bundle basePub sendKp sendRk ck sendCk pqState ctBs) ∗
        PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ m.Heap pa7 sa7 ∗ Keep) post := by
  have _ := hctx.initiate
  have _ := hpl.no_veneers bug06InitiateAtom.id 0x1424
  have _ := hpl.no_veneers bug06InitiateAtom.id 0x1434
  have _ := hsp0; have _ := hf_le; have _ := hrem; have _ := hpa7; have _ := hsa7; dsimp only
  rw [regs_eq_of_fields rM
    ({ rM with
        sp := rb0.sp - 7408#64, x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x460#64,
        x22 := (rb0.sp - 7408#64) + 0x80#64, x29 := (rb0.sp - 7408#64) + 0x1c90#64 })
    (h19 := hx19) (h20 := hx20) (h22 := hx22) (h29 := hx29) (hsp := hsp)]
  refine reaches_apply_sub (optPreKeyIdAt_as_u32_pair ((rb0.sp - 7408#64) + 0x300#64) .full bundle.preKeyId)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨wNone⟩
  refine reaches_apply_sub (preKeyBundleOwn_ids_reg_ik_lens m.Block bundlePtr dqB bundle)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨hbnd_bundle⟩; have _ := hbnd_bundle; dsimp only [InitiateLocals]; sym_steps to 0x1424
  have _ : (0#64 : BitVec 64).toNat < 2 ^ 63 := by decide
  have _ : (0#32 : BitVec 32).toNat < 1000000000 := by decide
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  cases hpk : bundle.preKeyId
  on_goal 1 =>
    let curOpk : Option (BitVec 32) := none
    sym_call (hproto.session_state_set_unack_prekey_ok hunack ((rb0.sp - 7408#64) + 0x460#64) ((rb0.sp - 7408#64) + 0x298#64) .full
      (bug06Sd3 ourIk bundle basePub sendKp sendRk ck sendCk pqState ctBs) none bundle.signedPreKeyId basePub 0#64 0#32 pa7 sa7 rfl)
  on_goal 2 =>
    rename_i opkId; let curOpk : Option (BitVec 32) := some opkId
    sym_call (hproto.session_state_set_unack_prekey_ok hunack ((rb0.sp - 7408#64) + 0x460#64) ((rb0.sp - 7408#64) + 0x298#64) .full
      (bug06Sd3 ourIk bundle basePub sendKp sendRk ck sendCk pqState ctBs) (some opkId) bundle.signedPreKeyId basePub 0#64 0#32 pa7 sa7 rfl)
  all_goals
    have hcsUp := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨pa8, sa8, hpa8, hsa8⟩
    have h100_sp := ptsToU64_pair_eq ((rb0.sp - 7408#64) + 0x100#64) bundlePtr 0#64
    sep_rw [Entails.of_eq h100_sp.symm]; sym_steps to 0x1434
    sym_call (hproto.session_state_set_unack_kyber_ok hunack ((rb0.sp - 7408#64) + 0x460#64)
      { (bug06Sd3 ourIk bundle basePub sendKp sendRk ck sendCk pqState ctBs) with
        pendingPreKey := some { baseKey := basePub.serialize, preKeyId := curOpk
                                timestamp := 0#64, signedPreKeyId := bundle.signedPreKeyId } }
      { ciphertext := 8#8 :: ctBs, preKeyId := 0xffffffff#32 } bundle.kyberPreKeyId)
    have hcsUk := ‹CalleeSavedPreserved _ _›; sym_bind_regs r11; sep_rw [Entails.of_eq h100_sp]
    refine reaches_apply_sub (sepImp_mp_swap
        (ptsToU32 ((rb0.sp - 7408#64) + 0x300#64) .full (match curOpk with | none => 0#32 | some _ => 1#32) ∗
          ptsToU32 (((rb0.sp - 7408#64) + 0x300#64) + 4#64) .full (match curOpk with | none => wNone | some id => id))
        (OptPreKeyIdAt ((rb0.sp - 7408#64) + 0x300#64) .full curOpk))
      (by dsimp only [curOpk]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_apply_sub (sepImp_mp_swap
        (ptsToU32 (bundlePtr + 0x38#64) dqB bundle.signedPreKeyId ∗
          ptsToU32 (bundlePtr + 0x68#64) dqB bundle.kyberPreKeyId ∗
          IdentityKeyAt (bundlePtr + 0x78#64) dqB bundle.identityKey ∗
          ptsToU32 (bundlePtr + 0x98#64) dqB bundle.registrationId)
        (PreKeyBundleOwn m.Block bundlePtr dqB bundle)) (by sep_frame; exact Entails.rfl) ?_
    exact Reaches.mono_pre
      (by dsimp only [InitiateLocals, bug06Sd3, initPreRegSessionState, initBuildSessionState, curOpk]; rw [hpk]; sep_perm)
      (hok pa8 sa8 r11 hpa8 hsa8 rfl rfl rfl rfl rfl (simdCsEq_of_cs (simdCsEq_of_cs hsimd hcsUp) hcsUk))

set_option maxHeartbeats 400000 in
private theorem bug06_step5_1274_to_1438 {Keep : SepProp} {rb0 r9 : MachineRegs}
    {rem pa6 sa6 : Nat} {dqB : Dfrac} {post : BitVec 64 → SepProp}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr ctPtr ctLen : BitVec 64)
    (ctBs sendRk pqState : List (BitVec 8)) (ourIk : IdentityKey) (ourIdSk : PrivateKey)
    (baseKp sendKp : KeyPair) (bundle : PreKeyBundleData) (selfS : Bool) (ck sendCk : ChainKey)
    (hpl : Bug06InitPlacement pl) (hctx : Bug06InitCtx pl ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 48 + m.freeStackNeed + pops.callStack ≤ rem) (hsrk32 : sendRk.length = 32)
    (hpa6 : 4 * pops.callPhys ≤ pa6) (hsa6 : 4 * pops.callSlots ≤ sa6)
    (hsp : r9.sp = rb0.sp - 7408#64) (hx19 : r9.x19 = sretPtr)
    (hx20 : r9.x20 = (rb0.sp - 7408#64) + 0x348#64) (hx21 : r9.x21 = (rb0.sp - 7408#64) + 0x388#64)
    (hx24 : r9.x24 = (rb0.sp - 7408#64) + 0x1c40#64) (hx29 : r9.x29 = (rb0.sp - 7408#64) + 0x1c90#64)
    (hsimd : SimdCsEq rb0 r9)
    (hok : ∀ pa8 sa8 (r11 : MachineRegs), let spF := rb0.sp - 7408#64
      pa6 - 4 * pops.callPhys ≤ pa8 → sa6 - 4 * pops.callSlots ≤ sa8 → r11.sp = spF → r11.x19 = sretPtr →
      r11.x20 = spF + 0x460#64 → r11.x22 = spF + 0x80#64 → r11.x29 = spF + 0x1c90#64 → SimdCsEq rb0 r11 →
      Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0x1438#64)
        (ctx ∗ regsOwn r11 ∗ StackBelow spF rem ∗ ptsToUninit spF 0x80 ∗
          InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
          InitiateParams45a m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
          SessionStructureOwn m.Block (spF + 0x460#64) .full
            (initPreRegSessionState ourIk bundle baseKp.publicKey sendKp sendRk ck sendCk pqState ctBs) ∗
          ptsToUninit (spF + 0x5b8#64) 1 ∗ ptsToU8 (spF + 0x5b9#64) .full 1#8 ∗
          ptsToUninit (spF + 0x5ba#64) 6 ∗ ptsToUninit (spF + 0x5c0#64) 24 ∗
          ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗ PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
          m.Heap pa8 sa8 ∗ Keep) post)
    (hunack : pops.allowSetUnack := by trivial) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0x1274#64)
      (ctx ∗ regsOwn r9 ∗ StackBelow spF rem ∗ ptsToUninit spF 0x60 ∗
        ptsToU64 (spF + 0x60#64) .full ctPtr ∗ ptsToU64 (spF + 0x68#64) .full ctLen ∗
        ptsToU64 (spF + 0x70#64) .full (spF + 0x408#64) ∗ ptsToU64 (spF + 0x78#64) .full (spF + 0x3c8#64) ∗
        BoxSliceRegsOwn m.Block ctPtr ctLen (8#8 :: ctBs) ∗
        InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
        ptsToUninit (spF + 0x5f0#64) 0x2e0 ∗ ChainKeyAt (spF + 0x8d0#64) .full ck ∗
        ptsToUninit (spF + 0x8f4#64) 0x2c ∗ ChainKeyAt (spF + 0x920#64) .full sendCk ∗
        ptsToUninit (spF + 0x944#64) 0x7c ∗ KeyPairAt (spF + 0x9c0#64) .full sendKp ∗
        ptsToUninit (spF + 0xa00#64) 0x5e0 ∗ ptsToU64 (spF + 0xfe0#64) .full 0#64 ∗
        RustVecU8Own m.Block (spF + 0xfe8#64) .full pqState ∗ ptsToUninit (spF + 0x1000#64) 0xc40 ∗
        ptsTo (spF + 0x1c40#64) .full sendRk ∗ ptsToUninit (spF + 0x1c60#64) 0x30 ∗
        PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ m.Heap pa6 sa6 ∗ Keep) post := by
  dsimp only
  refine reaches_apply_sub (params75c_build_keys_lens m (rb0.sp - 7408#64) kpkClonePtr ourIk ourIdSk baseKp bundle selfS)
    (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (bug06_build_state_1274_to_12f0 (rb0 := rb0) (r9 := r9) (rem := rem) (pa6 := pa6) (sa6 := sa6)
      sretPtr ctPtr ctLen ctBs sendRk pqState ourIk baseKp.publicKey sendKp bundle ck sendCk
      hpl hctx hproto hsp0 hf_le hrem hsrk32 (by omega) (by omega) hsp hx19 hx20 hx21 hx24 hx29 hsimd
      fun pa7 sa7 r10 hpa7 hsa7 hsp10 h19_10 h22_10 h29_10 hsimd10 => ?_)
  refine reaches_apply_sub (sepImp_mp_swap
      (IdentityKeyAt ((rb0.sp - 7408#64) + 0x348#64) .full ourIk ∗
        PublicKeyAt ((rb0.sp - 7408#64) + 0x388#64) .full baseKp.publicKey ∗
        IdentityKeyAt ((rb0.sp - 7408#64) + 0x3c8#64) .full bundle.identityKey ∗
        PublicKeyAt ((rb0.sp - 7408#64) + 0x408#64) .full bundle.signedPreKeyPublic)
      (InitiateParams75c m (rb0.sp - 7408#64) kpkClonePtr ourIk ourIdSk baseKp bundle selfS))
    (by sep_frame; exact Entails.rfl) ?_
  sep_rw [Entails.of_eq (initiateParams75c_to_45a m (rb0.sp - 7408#64) kpkClonePtr ourIk ourIdSk baseKp bundle selfS)]
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (bug06_reloc_12f0_to_1404 (rb0 := rb0) (r10 := r10) (rem := rem) sretPtr
      (bug06Sd3 ourIk bundle baseKp.publicKey sendKp sendRk ck sendCk pqState ctBs)
      hpl hctx hproto hsp0 hf_le (by omega) hsp10 h19_10 h22_10 h29_10 hsimd10
      fun rM hspM h19M h20M h22M h29M hsimdM => ?_)
  refine reaches_apply_sub (params45a_unack_lens m (rb0.sp - 7408#64) kpkClonePtr ourIk ourIdSk baseKp bundle selfS)
    (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (bug06_unack_1404_to_1438 (rb0 := rb0) (rM := rM) (rem := rem) (pa7 := pa7) (sa7 := sa7) (dqB := dqB)
      sretPtr remotePtr localPtr sessPtr idPtr bundlePtr ctBs sendRk pqState ourIk baseKp.publicKey
      sendKp bundle ck sendCk hpl hctx hproto hsp0 hf_le (by omega) (by omega) (by omega)
      hspM h19M h20M h22M h29M hsimdM (fun pa8 sa8 r11 hpa8 hsa8 hsp11 h19_11 h20_11 h22_11 h29_11 hsimd11 => ?_)
      hunack)
  refine reaches_apply_sub (sepImp_mp_swap
      (OptPreKeyIdAt ((rb0.sp - 7408#64) + 0x300#64) .full bundle.preKeyId ∗
        PublicKeyAt ((rb0.sp - 7408#64) + 0x298#64) .full baseKp.publicKey)
      (InitiateParams45a m (rb0.sp - 7408#64) kpkClonePtr ourIk ourIdSk baseKp bundle selfS))
    (by sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre (by sep_perm)
    (hok pa8 sa8 r11 (by omega) (by omega) hsp11 h19_11 h20_11 h22_11 h29_11 hsimd11)

/-! ## 5. Step 6 (`0x1438..ret`): `get_local_reg`, `save_identity`, `store_session`, & Ok Epilogue -/

set_option maxHeartbeats 400000 in
private theorem bug06_get_local_reg_1438_to_15bc {Keep : SepProp} {rb0 r11 : MachineRegs}
    {rem pa8 sa8 : Nat} {dqIdOwn dqFs : Dfrac} {entries : FsPath → Option FsEntry}
    {chIdOwn : DirChanges} {post : BitVec 64 → SepProp}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr : BitVec 64)
    (localRegId : BitVec 32)
    (hpl : Bug06InitPlacement pl) (hctx : Bug06InitCtx pl ctx) (hm : ctx ⊢ m.Ctx)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 128 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem)
    (hv_reg : DirValidRead entries [] chIdOwn regIdFileBytes)
    (hreg : evalGetLocalRegId entries chIdOwn = some localRegId)
    (hpa8 : 132224 + sops.pollPhys ≤ pa8) (hsa8 : 32 + sops.pollSlots ≤ sa8)
    (hsp : r11.sp = rb0.sp - 7408#64) (hx19 : r11.x19 = sretPtr)
    (hx20 : r11.x20 = (rb0.sp - 7408#64) + 0x460#64) (hx29 : r11.x29 = (rb0.sp - 7408#64) + 0x1c90#64)
    (hsimd : SimdCsEq rb0 r11)
    (hok : ∀ pa9 sa9 (r12 : MachineRegs), let spF := rb0.sp - 7408#64
      pa8 - (132224 + sops.pollPhys) ≤ pa9 → sa8 - (32 + sops.pollSlots) ≤ sa9 →
      r12.sp = spF → r12.x19 = sretPtr → r12.x20 = spF + 0x460#64 →
      r12.x27.truncate 32 = localRegId → r12.x29 = spF + 0x1c90#64 → SimdCsEq rb0 r12 →
      Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0x15bc#64)
        (ctx ∗ regsOwn r12 ∗ StackBelow spF rem ∗ InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
          ptsToU64 (spF + 0x5c0#64) .full (spF + 0x460#64) ∗ ptsToUninit (spF + 0x5c8#64) 16 ∗
          InitiateWakerSlotsAt (pl.atomAddr bug06WakerVtAtom.id) (spF + 0x5d8#64) ∗
          ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗ DirOwn m.Block idPtr 1#64 0 dqIdOwn chIdOwn ∗
          openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa9 sa9 ∗ Keep) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0x1438#64)
      (ctx ∗ regsOwn r11 ∗ StackBelow spF rem ∗ InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        ptsToUninit (spF + 0x5c0#64) 24 ∗
        InitiateWakerSlotsAt (pl.atomAddr bug06WakerVtAtom.id) (spF + 0x5d8#64) ∗
        ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗ DirOwn m.Block idPtr 1#64 0 dqIdOwn chIdOwn ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa8 sa8 ∗ Keep) post := by
  have _ := hctx.initiate; have _ := hpl.no_veneers bug06InitiateAtom.id 0x15b0
  have ⟨hspF_al, _, _, _, _, h1600_al, _, h1600_48, _, _⟩ := frame_bounds hsp0 hf_le
  have h5c0 : ptsToUninit ((rb0.sp - 7408#64) + 0x5c0#64) 24 =
      (ptsToUninit ((rb0.sp - 7408#64) + 0x5c0#64) 8 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x5c8#64) 8 ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x5d0#64) 8) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
      uninit_seg ((rb0.sp - 7408#64) + 0x5c0#64) [8, 8, 8]
  have h5f0 : ptsToUninit ((rb0.sp - 7408#64) + 0x5f0#64) 0x16a0 =
      (ptsToUninit ((rb0.sp - 7408#64) + 0x5f0#64) 0x1010 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1600#64) 48 ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x1630#64) 0x660) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
      uninit_seg ((rb0.sp - 7408#64) + 0x5f0#64) [0x1010, 48, 0x660]
  dsimp only
  have hm16p : mallocPhysCost 16 = 131840 := by decide
  have hm16s : mallocSlotsCost 16 = 32 := by decide
  have hpa16 : mallocPhysCost 16 ≤ pa8 := by omega
  have hsa16 : mallocSlotsCost 16 ≤ sa8 := by omega
  refine reaches_pers_extract (vt_slot_get_local_reg_ok hctx.storesVt) ?_; sym_open_inv
  sep_rw [Entails.of_eq h5c0]; sep_rw [Entails.of_eq h5f0]
  rw [regs_eq_of_fields r11
    ({ r11 with
        sp := rb0.sp - 7408#64, x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x460#64,
        x29 := (rb0.sp - 7408#64) + 0x1c90#64 })
    (h19 := hx19) (h20 := hx20) (h29 := hx29) (hsp := hsp)]
  dsimp only [InitiateLocals, InitiateWakerSlotsAt]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps to 0x1444; sym_step; sym_bind_regs rCall1
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  refine reaches_blr_call (rb := rCall1) (cap := rem) (nextPc := pl.atomAddr bug06InitiateAtom.id + 0x1448#64)
    (hs.get_local_reg_ok idPtr pa8 sa8) hspF_al rfl (by dsimp [getLocalRegistrationIdSpec, boxed16SelfTraitSpec]; omega)
    (by dsimp only [getLocalRegistrationIdSpec, boxed16SelfTraitSpec]
        rw [show rCall1.sp = rb0.sp - 7408#64 from rfl, pure_eq_emp ⟨rfl, hpa16, hsa16⟩, emp_sepConj]
        sep_frame; exact Entails.rfl)
    fun r1 hcs1 => ?_
  rw [show rCall1.sp = rb0.sp - 7408#64 from rfl]
  dsimp only [getLocalRegistrationIdSpec, boxed16SelfTraitSpec]; sym_open_inv as ⟨hvt1⟩
  refine reaches_pers_extract hs.vt_get_local_reg ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  rw [regs_eq_of_fields r1
    ({ r1 with
        sp := rb0.sp - 7408#64, x1 := pl.atomAddr getLocalRegistrationIdFutVtAtom.id,
        x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x460#64, x29 := (rb0.sp - 7408#64) + 0x1c90#64 })
    (h1 := hvt1) (h19 := hcs1.x19_eq) (h20 := hcs1.x20_eq) (h29 := hcs1.x29_eq) (hsp := hcs1.sp_eq)]
  sym_steps to 0x1460; sym_step; sym_bind_regs rCall2
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  refine reaches_blr_call (rb := rCall2) (cap := rem) (nextPc := pl.atomAddr bug06InitiateAtom.id + 0x1464#64)
    (hs.poll_get_local_reg_ok ((rb0.sp - 7408#64) + 0x1600#64) r1.x0 idPtr dqIdOwn dqFs entries chIdOwn
      (pa8 - mallocPhysCost 16) (sa8 - mallocSlotsCost 16))
    hspF_al rfl (by dsimp [getLocalRegistrationIdPollSpec]; omega)
    (by dsimp only [getLocalRegistrationIdPollSpec]
        rw [show rCall2.sp = rb0.sp - 7408#64 from rfl,
          pure_eq_emp ⟨rfl, rfl, h1600_al, h1600_48, hv_reg, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl)
    fun r2 hcs2 => ?_
  rw [show rCall2.sp = rb0.sp - 7408#64 from rfl]
  dsimp only [getLocalRegistrationIdPollSpec]; sym_open_inv as ⟨pa9, sa9, hpa9, hsa9⟩
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  refine reaches_pers_extract hs.vt_get_local_reg ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  rw [hreg]; dsimp only [PollReadyU32ResultOwn]; sym_open_inv as ⟨tail36, _, hl36⟩
  let bs40 := leBytes32 localRegId ++ tail36
  have hl40 : bs40.length = 40 := by simp [bs40, hl36, show (leBytes32 localRegId).length = 4 from rfl]
  have h1608_40 : (ptsToU32 (((rb0.sp - 7408#64) + 0x1600#64) + 8#64) .full localRegId ∗
      ptsTo (((rb0.sp - 7408#64) + 0x1600#64) + 12#64) .full tail36) =
      ptsTo ((rb0.sp - 7408#64) + 0x1608#64) .full bs40 := by
    have ha := (ptsTo_append (addr := (rb0.sp - 7408#64) + 0x1608#64) (dq := .full)
      (bs1 := leBytes32 localRegId) (bs2 := tail36)
      (by simp only [hl36, show (leBytes32 localRegId).length = 4 from rfl]; bv_omega)).symm
    dsimp only [ptsToU32, bs40]
    simpa only [show (leBytes32 localRegId).length = 4 from rfl, BitVec.add_assoc, BitVec.reduceAdd] using ha
  sep_rw [Entails.of_eq h1608_40]; sep_rw [Entails.of_eq (split_ptsTo_1608 (rb0.sp - 7408#64) hl40)]
  rw [regs_eq_of_fields r2
    ({ r2 with
        sp := rb0.sp - 7408#64, x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x460#64,
        x29 := (rb0.sp - 7408#64) + 0x1c90#64 })
    (h19 := hcs2.x19_eq) (h20 := hcs2.x20_eq) (h29 := hcs2.x29_eq) (hsp := hcs2.sp_eq)]
  dsimp only [resultOkNeg2Word, ptsToU64]; sym_steps to 0x1594; sym_bind_regs rD0
  refine bug06_opt_drop_1594 (rb := rD0) (rem := rem) hctx hs.fut_drop_noop_ok hspF_al rfl
    (by rw [show rD0.sp = rb0.sp - 7408#64 from rfl]; sep_frame; exact Entails.rfl) fun rD1 hcsD1 => ?_
  rw [show rD0.sp = rb0.sp - 7408#64 from rfl]
  rw [regs_eq_of_fields rD1
    ({ rD1 with
        sp := rb0.sp - 7408#64, x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x460#64,
        x22 := pl.atomAddr getLocalRegistrationIdFutVtAtom.id, x23 := r1.x0,
        x26 := 0xfffffffffffffffe#64, x27 := word64OfBytesLE bs40 0,
        x29 := (rb0.sp - 7408#64) + 0x1c90#64 })
    (h19 := hcsD1.x19_eq) (h20 := hcsD1.x20_eq) (h22 := hcsD1.x22_eq) (h23 := hcsD1.x23_eq)
    (h26 := hcsD1.x26_eq) (h27 := hcsD1.x27_eq) (h29 := hcsD1.x29_eq) (hsp := hcsD1.sp_eq)]
  refine reaches_forget_boxed16Self r1.x0 idPtr 1#8 (by sep_frame; exact Entails.rfl) fun hne_fut => ?_
  have _ := hne_fut; sym_steps to 0x15b0
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (dealloc_no_refund_in_rt_ctx m r1.x0 16 pa9 sa9 hpl.runtime hs.runtimeCtx hm)
  have hcsF := ‹CalleeSavedPreserved _ _›
  (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x15bc; sym_bind_regs r12
  refine reaches_forget_u64 ((rb0.sp - 7408#64) + 0x5c8#64) r1.x0 (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl)
    (reaches_forget_u64 ((rb0.sp - 7408#64) + 0x5d0#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl)
      (reaches_merge_uninit ((rb0.sp - 7408#64) + 0x5c8#64) 8 8 (by decide)
        (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
        (reaches_reset_5f0_poll48 (rb0.sp - 7408#64) hl40
          (by dsimp only [resultOkNeg2Word, ptsToU64]; sep_frame; exact Entails.rfl) ?_)))
  exact Reaches.mono_pre
    (by dsimp only [InitiateLocals, InitiateWakerSlotsAt, ptsToU64]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
    (hok pa9 sa9 r12 (by omega) (by omega) rfl rfl rfl (word64_truncate32_leBytes32_append localRegId (by omega)) rfl
      (simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs hsimd hcs1) hcs2) hcsD1) hcsF))

set_option maxHeartbeats 400000 in
private theorem bug06_save_id_15bc_to_16bc {Keep : SepProp} {rb0 r12 : MachineRegs}
    {rem pa9 sa9 : Nat} {dqR dqB dqFs : Dfrac} {entries : FsPath → Option FsEntry}
    {rName : List (BitVec 8)} {rDev : BitVec 8} {chIdPeers : DirChanges}
    {post : BitVec 64 → SepProp}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr : BitVec 64)
    (ctBs sendRk pqState : List (BitVec 8)) (ourIk : IdentityKey) (basePub : PublicKey)
    (sendKp : KeyPair) (bundle : PreKeyBundleData) (ck sendCk : ChainKey) (localRegId : BitVec 32)
    (hpl : Bug06InitPlacement pl) (hctx : Bug06InitCtx pl ctx) (hm : ctx ⊢ m.Ctx)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 48 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem)
    (hid_80 : idPtr.toNat + 80 ≤ 2 ^ 64) (hrn_len : rName.length ≤ 8180)
    (hpeers_cap : chIdPeers.length ≤ 64)
    (hv_peers : DirValidRead entries identitiesDirBytes chIdPeers rName)
    (hpeer : evalPeerIdentity entries chIdPeers rName = some none)
    (hpa9 : 132608 + sops.pollPhys ≤ pa9) (hsa9 : 32 + sops.pollSlots ≤ sa9)
    (hsp : r12.sp = rb0.sp - 7408#64) (hx19 : r12.x19 = sretPtr)
    (hx20 : r12.x20 = (rb0.sp - 7408#64) + 0x460#64) (hx27 : r12.x27.truncate 32 = localRegId)
    (hx29 : r12.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 r12)
    (hok : ∀ pa10 sa10 (r13 : MachineRegs), let spF := rb0.sp - 7408#64
      pa9 - (132608 + sops.pollPhys) ≤ pa10 → sa9 - (32 + sops.pollSlots) ≤ sa10 →
      r13.sp = spF → r13.x19 = sretPtr → r13.x20 = spF + 0x460#64 →
      r13.x29 = spF + 0x1c90#64 → SimdCsEq rb0 r13 →
      Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0x16bc#64)
        (ctx ∗ regsOwn r13 ∗ StackBelow spF rem ∗ InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
          SessionStructureOwn m.Block (spF + 0x460#64) .full
            (initBuildSessionState ourIk bundle basePub sendKp sendRk ck sendCk pqState ctBs localRegId) ∗
          ptsToU8 (spF + 0x5b9#64) .full 1#8 ∗ ptsToUninit (spF + 0x5c0#64) 24 ∗
          InitiateWakerSlotsAt (pl.atomAddr bug06WakerVtAtom.id) (spF + 0x5d8#64) ∗
          ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗
          DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full
            (dirUpsert chIdPeers rName bundle.identityKey.publicKey.serialize) ∗
          PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ openatCap ∗ fsEntries dqFs entries ∗
          m.Heap pa10 sa10 ∗ Keep) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0x15bc#64)
      (ctx ∗ regsOwn r12 ∗ StackBelow spF rem ∗ InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        SessionStructureOwn m.Block (spF + 0x460#64) .full
          (initPreRegSessionState ourIk bundle basePub sendKp sendRk ck sendCk pqState ctBs) ∗
        ptsToU8 (spF + 0x5b9#64) .full 1#8 ∗ ptsToU64 (spF + 0x5c0#64) .full (spF + 0x460#64) ∗
        ptsToUninit (spF + 0x5c8#64) 16 ∗
        InitiateWakerSlotsAt (pl.atomAddr bug06WakerVtAtom.id) (spF + 0x5d8#64) ∗
        ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ openatCap ∗ fsEntries dqFs entries ∗
        m.Heap pa9 sa9 ∗ Keep) post := by
  have _ := hctx.initiate; have _ := hpl.no_veneers bug06InitiateAtom.id 0x16b0
  have ⟨hspF_al, _, _, _, _, h1600_al, _, h1600_48, _, _⟩ := frame_bounds hsp0 hf_le
  have h5c8 : ptsToUninit ((rb0.sp - 7408#64) + 0x5c8#64) 16 =
      (ptsToUninit ((rb0.sp - 7408#64) + 0x5c8#64) 8 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x5d0#64) 8) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
      uninit_seg ((rb0.sp - 7408#64) + 0x5c8#64) [8, 8]
  have h5f0 : ptsToUninit ((rb0.sp - 7408#64) + 0x5f0#64) 0x16a0 =
      (ptsToUninit ((rb0.sp - 7408#64) + 0x5f0#64) 0x1010 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1600#64) 48 ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x1630#64) 0x660) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
      uninit_seg ((rb0.sp - 7408#64) + 0x5f0#64) [0x1010, 48, 0x660]
  dsimp only
  have hm32p : mallocPhysCost 32 = 132608 := by decide
  have hm32s : mallocSlotsCost 32 = 32 := by decide
  have hpa32 : mallocPhysCost 32 ≤ pa9 := by omega
  have hsa32 : mallocSlotsCost 32 ≤ sa9 := by omega
  refine reaches_pers_extract (vt_slot_save_identity_ok hctx.storesVt) ?_; sym_open_inv
  have hset_regs := sessionStructure_set_regs_lens m.Block ((rb0.sp - 7408#64) + 0x460#64)
    (initPreRegSessionState ourIk bundle basePub sendKp sendRk ck sendCk pqState ctBs)
    bundle.registrationId localRegId
  refine reaches_apply_sub (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using hset_regs)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨h460_bnd⟩; have _ := h460_bnd
  refine reaches_apply_sub (preKeyBundleOwn_ids_reg_ik_lens m.Block bundlePtr dqB bundle)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨hbnd_bundle⟩; have _ := hbnd_bundle
  refine reaches_apply_sub (cliAddressOwn_as_ref m.Block remotePtr dqR rName rDev)
    (by sep_frame; exact Entails.rfl) ?_
  sep_rw [Entails.of_eq h5c8]; sep_rw [Entails.of_eq h5f0]
  dsimp only [InitiateLocals, InitiateWakerSlotsAt]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hslots := save_id_slots_eq pl (rb0.sp - 7408#64) remotePtr localPtr idPtr bundlePtr
  refine reaches_apply_sub (Entails.of_eq hslots) (by sep_frame; exact Entails.rfl) ?_
  rw [regs_eq_of_fields r12
    ({ r12 with
        sp := rb0.sp - 7408#64, x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x460#64,
        x29 := (rb0.sp - 7408#64) + 0x1c90#64 })
    (h19 := hx19) (h20 := hx20) (h29 := hx29) (hsp := hsp)]
  sym_steps to 0x15e0; sym_step; sym_bind_regs rCall1
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  refine reaches_blr_call (rb := rCall1) (cap := rem) (nextPc := pl.atomAddr bug06InitiateAtom.id + 0x15e4#64)
    (hs.save_identity_ok idPtr remotePtr (bundlePtr + 0x78#64) pa9 sa9) hspF_al rfl
    (by dsimp [saveIdentitySpec, boxed32Ptr3TraitSpec]; omega)
    (by dsimp only [saveIdentitySpec, boxed32Ptr3TraitSpec]
        rw [show rCall1.sp = rb0.sp - 7408#64 from rfl, pure_eq_emp ⟨rfl, rfl, rfl, hpa32, hsa32⟩, emp_sepConj]
        sep_frame; exact Entails.rfl)
    fun r1 hcs1 => ?_
  rw [show rCall1.sp = rb0.sp - 7408#64 from rfl]
  dsimp only [saveIdentitySpec, boxed32Ptr3TraitSpec]; sym_open_inv as ⟨hvt1⟩
  refine reaches_pers_extract hs.vt_save_identity ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  have hpack_sd : (ptsTo ((rb0.sp - 7408#64) + 0x5b0#64) .full (leBytes32 bundle.registrationId) ∗
      ptsTo ((rb0.sp - 7408#64) + 0x5b4#64) .full (leBytes32 (r12.x27.truncate 32)) ∗
      ((ptsToU32 ((rb0.sp - 7408#64) + 0x5b0#64) .full bundle.registrationId ∗
          ptsToU32 ((rb0.sp - 7408#64) + 0x5b4#64) .full localRegId) -∗
        SessionStructureOwn m.Block ((rb0.sp - 7408#64) + 0x460#64) .full
          (initBuildSessionState ourIk bundle basePub sendKp sendRk ck sendCk pqState ctBs localRegId))) ⊢
      SessionStructureOwn m.Block ((rb0.sp - 7408#64) + 0x460#64) .full
        (initBuildSessionState ourIk bundle basePub sendKp sendRk ck sendCk pqState ctBs localRegId) := by
    rw [hx27]; dsimp only [ptsToU32]
    exact Entails.trans (by rw [← sepConj_assoc]; exact Entails.rfl) (sepImp_mp_swap _ _)
  refine reaches_apply_sub hpack_sd (by dsimp only [initPreRegSessionState]; sep_frame; exact Entails.rfl) ?_
  rw [regs_eq_of_fields r1
    ({ r1 with
        sp := rb0.sp - 7408#64, x1 := pl.atomAddr saveIdentityFutVtAtom.id,
        x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x460#64, x29 := (rb0.sp - 7408#64) + 0x1c90#64 })
    (h1 := hvt1) (h19 := hcs1.x19_eq) (h20 := hcs1.x20_eq) (h29 := hcs1.x29_eq) (hsp := hcs1.sp_eq)]
  refine reaches_forget_u64 ((rb0.sp - 7408#64) + 0x5c0#64) _ (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x15fc; sym_step; sym_bind_regs rCall2
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  refine reaches_blr_call (rb := rCall2) (cap := rem) (nextPc := pl.atomAddr bug06InitiateAtom.id + 0x1600#64)
    (hs.poll_save_identity_ok ((rb0.sp - 7408#64) + 0x1600#64) r1.x0 idPtr remotePtr (bundlePtr + 0x78#64)
      dqR dqB dqFs entries chIdPeers rName rDev bundle.identityKey (pa9 - mallocPhysCost 32) (sa9 - mallocSlotsCost 32))
    hspF_al rfl (by dsimp [saveIdentityPollSpec]; omega)
    (by dsimp only [saveIdentityPollSpec]
        rw [show rCall2.sp = rb0.sp - 7408#64 from rfl,
          pure_eq_emp ⟨rfl, rfl, h1600_al, h1600_48, hid_80, hrn_len, hpeers_cap, hv_peers, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl)
    fun r2 hcs2 => ?_
  rw [show rCall2.sp = rb0.sp - 7408#64 from rfl]
  dsimp only [saveIdentityPollSpec]; rw [hpeer]; dsimp only; sym_open_inv as ⟨pa10, sa10, hpa10, hsa10⟩
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  refine reaches_apply_sub (Entails.of_eq hslots.symm) (by sep_frame; exact Entails.rfl)
    (reaches_apply_sub (sepImp_mp_swap (CliAddressRef m.Block remotePtr dqR rName rDev)
        (CliAddressOwn m.Block remotePtr dqR rName rDev)) (by sep_frame; exact Entails.rfl)
      (reaches_apply_sub (sepImp_mp_swap
          (ptsToU32 (bundlePtr + 0x38#64) dqB bundle.signedPreKeyId ∗
            ptsToU32 (bundlePtr + 0x68#64) dqB bundle.kyberPreKeyId ∗
            IdentityKeyAt (bundlePtr + 0x78#64) dqB bundle.identityKey ∗
            ptsToU32 (bundlePtr + 0x98#64) dqB bundle.registrationId)
          (PreKeyBundleOwn m.Block bundlePtr dqB bundle)) (by sep_frame; exact Entails.rfl) ?_))
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  refine reaches_pers_extract hs.vt_save_identity ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  dsimp only [PollReadyBoolResultOwn]; sym_open_inv as ⟨tail39, _, hl39⟩
  let bs40 := [0#8] ++ tail39
  have hl40 : bs40.length = 40 := by simp [bs40, hl39]
  have h1608_40 : (ptsToU8 (((rb0.sp - 7408#64) + 0x1600#64) + 8#64) .full 0#8 ∗
      ptsTo (((rb0.sp - 7408#64) + 0x1600#64) + 9#64) .full tail39) =
      ptsTo ((rb0.sp - 7408#64) + 0x1608#64) .full bs40 := by
    have ha := (ptsTo_append (addr := (rb0.sp - 7408#64) + 0x1608#64) (dq := .full)
      (bs1 := [0#8]) (bs2 := tail39) (by simp only [List.length_singleton, hl39]; bv_omega)).symm
    dsimp only [ptsToU8, bs40]
    simpa only [List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd] using ha
  sep_rw [Entails.of_eq h1608_40]; sep_rw [Entails.of_eq (split_ptsTo_1608 (rb0.sp - 7408#64) hl40)]
  rw [regs_eq_of_fields r2
    ({ r2 with
        sp := rb0.sp - 7408#64, x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x460#64,
        x29 := (rb0.sp - 7408#64) + 0x1c90#64 })
    (h19 := hcs2.x19_eq) (h20 := hcs2.x20_eq) (h29 := hcs2.x29_eq) (hsp := hcs2.sp_eq)]
  dsimp only [resultOkNeg2Word, ptsToU64]; sym_steps to 0x1694; sym_bind_regs rD0
  refine bug06_opt_drop_1694 (rb := rD0) (rem := rem) hctx hs.fut_drop_noop_ok hspF_al rfl
    (by rw [show rD0.sp = rb0.sp - 7408#64 from rfl]; sep_frame; exact Entails.rfl) fun rD1 hcsD1 => ?_
  rw [show rD0.sp = rb0.sp - 7408#64 from rfl]
  rw [regs_eq_of_fields rD1
    ({ rD1 with
        sp := rb0.sp - 7408#64, x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x460#64,
        x22 := pl.atomAddr saveIdentityFutVtAtom.id, x23 := r1.x0,
        x26 := 0xfffffffffffffffe#64, x29 := (rb0.sp - 7408#64) + 0x1c90#64 })
    (h19 := hcsD1.x19_eq) (h20 := hcsD1.x20_eq) (h22 := hcsD1.x22_eq) (h23 := hcsD1.x23_eq)
    (h26 := hcsD1.x26_eq) (h29 := hcsD1.x29_eq) (hsp := hcsD1.sp_eq)]
  refine reaches_forget_boxed32Ptr3 r1.x0 idPtr remotePtr (bundlePtr + 0x78#64) 1#8
    (by sep_frame; exact Entails.rfl) fun hne_fut => ?_
  have _ := hne_fut; sym_steps to 0x16b0
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (dealloc_no_refund_in_rt_ctx m r1.x0 32 pa10 sa10 hpl.runtime hs.runtimeCtx hm)
  have hcsF := ‹CalleeSavedPreserved _ _›
  (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x16bc; sym_bind_regs r13
  refine reaches_reset_5c0_2x8 (rb0.sp - 7408#64) (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl)
    (reaches_reset_5f0_poll48 (rb0.sp - 7408#64) hl40
      (by dsimp only [resultOkNeg2Word, ptsToU64]; sep_frame; exact Entails.rfl) ?_)
  exact Reaches.mono_pre
    (by dsimp only [InitiateLocals, InitiateWakerSlotsAt, ptsToU64]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
    (hok pa10 sa10 r13 (by omega) (by omega) rfl rfl rfl rfl
      (simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs hsimd hcs1) hcs2) hcsD1) hcsF))

set_option maxHeartbeats 400000 in
private theorem bug06_ok_1798_to_ret {Frame Out : SepProp} {rb0 rb : MachineRegs} {rem pa sa : Nat}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair)
    (bundle : PreKeyBundleData) (selfS : Bool) (newSd : ProtoSessionData)
    (hpl : Bug06InitPlacement pl) (hctx : Bug06InitCtx pl ctx) (hm : ctx ⊢ m.Ctx)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 128 + m.freeStackNeed ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hkpk_len : bundle.kyberPreKeyPublicRaw.length = 1568)
    (hsp : rb.sp = rb0.sp - 7408#64) (hx19 : rb.x19 = sretPtr) (hsimd : SimdCsEq rb0 rb)
    (hwand : PollReadyUnitResultOwn m.Block sretPtr true ∗ m.Heap pa sa ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0x1798#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x80 ∗
        InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        SessionRecordRawOwn m.Block (spF + 0x128#64) .full [] (some newSd) ∗
        InitiateParams45a m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
        ptsToUninit (spF + 0x460#64) 344 ∗ ptsToUninit (spF + 0x5b8#64) 1 ∗
        ptsToU8 (spF + 0x5b9#64) .full 0#8 ∗ ptsToUninit (spF + 0x5ba#64) 6 ∗
        ptsToUninit (spF + 0x5c0#64) 24 ∗
        InitiateWakerSlotsAt (pl.atomAddr bug06WakerVtAtom.id) (spF + 0x5d8#64) ∗
        ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗ SavedRegs96 (spF + 0x1c90#64) rb0 ∗
        m.Heap pa sa ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out) := by
  have _ := hctx.initiate
  have _ := hpl.no_veneers bug06InitiateAtom.id 0x17ac
  have _ := hpl.no_veneers bug06InitiateAtom.id 0x17c4
  have _ := hpl.no_veneers bug06InitiateAtom.id 0x1850
  dsimp only
  dsimp only [InitiateParams45a]; sym_open_inv as ⟨hkpk_ne, hkpk_bnd⟩; have _ := hkpk_ne; have _ := hkpk_bnd
  refine reaches_forget_ptsTo_len kpkClonePtr 1568 hkpk_len (by sep_frame; exact Entails.rfl) ?_
  rw [regs_eq_of_fields rb { rb with sp := rb0.sp - 7408#64, x19 := sretPtr } (h19 := hx19) (hsp := hsp)]
  sym_steps to 0x17ac
  sym_call (dealloc_no_refund_in_rt_ctx m kpkClonePtr 1568 pa sa hpl.runtime hs.runtimeCtx hm)
  have hcsKpk := ‹CalleeSavedPreserved _ _›
  refine reaches_forget_u8 ((rb0.sp - 7408#64) + 0x5b9#64) 0#8 (by dsimp only [ptsToU8]; sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (Entails.of_eq (merge_460_slots (rb0.sp - 7408#64)).symm) (by sep_frame; exact Entails.rfl) ?_
  have hm_45a : ptsToUninit ((rb0.sp - 7408#64) + 0x45a#64) 0x17e =
      (ptsToUninit ((rb0.sp - 7408#64) + 0x45a#64) 6 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x460#64) 0x178) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
      uninit_seg ((rb0.sp - 7408#64) + 0x45a#64) [6, 0x178]
  refine reaches_apply_sub (Entails.of_eq hm_45a.symm) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_paramsStack_298 (rb0.sp - 7408#64) kpkClonePtr ourIk ourIdSk baseKp bundle selfS
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [SessionRecordRawOwn, OptSessionStructureOwn]; sym_open_inv as ⟨_⟩
  rw [show ((rb0.sp - 7408#64) + 0x128#64) + 0x18#64 = (rb0.sp - 7408#64) + 0x140#64 by bv_omega]
  refine reaches_apply_sub (sessionStructure_peek_cap (block := m.Block) ((rb0.sp - 7408#64) + 0x140#64) newSd)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨ssCap, ssRest, hss63⟩
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_steps to 0x17b8; sym_branch heq1
  · exact False.elim (ss_cap_ne_neg1 hss63 (beq_iff_eq.mp heq1))
  · have hss_back : ptsToU64 ((rb0.sp - 7408#64) + 0x140#64) .full (BitVec.ofNat 64 ssCap) ∗ ssRest ∗
        (ptsToU64 ((rb0.sp - 7408#64) + 0x140#64) .full (BitVec.ofNat 64 ssCap) ∗ ssRest -∗
          SessionStructureOwn m.Block ((rb0.sp - 7408#64) + 0x140#64) .full newSd) ⊢
        SessionStructureOwn m.Block ((rb0.sp - 7408#64) + 0x140#64) .full newSd := by
      rw [← sepConj_assoc]; exact sepImp_mp_swap _ _
    refine reaches_apply_sub hss_back (by sep_frame; exact Entails.rfl) ?_
    (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x17c4
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (bug06_drop_glue_ss_ok m ((rb0.sp - 7408#64) + 0x140#64) newSd pa sa hpl hctx hs hm)
    have hcsS := ‹CalleeSavedPreserved _ _›
    dsimp only [RustVecVecU8Own]; simp only [↓reduceIte, List.length_nil, Nat.mul_zero, Nat.sub_zero,
      RustVecU8SliceOwn, emp_sepConj, BitVec.add_zero]
    sym_open_inv as ⟨pCap, pBuf, _, _, hp63, _, hpNe, _, hpBnd⟩
    have hp16 : (ptsToU64 (((rb0.sp - 7408#64) + 0x128#64) + 8#64) .full pBuf ∗
        ptsToU64 (((rb0.sp - 7408#64) + 0x128#64) + 16#64) .full 0#64) =
        ptsTo ((rb0.sp - 7408#64) + 0x130#64) .full (leBytes64 pBuf ++ leBytes64 0#64) := by
      simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
        ptsToU64_pair_eq ((rb0.sp - 7408#64) + 0x130#64) pBuf 0#64
    sep_rw [Entails.of_eq hp16]
    (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x183c
    have hfin258 : ∀ (rE : MachineRegs) (c0 : BitVec 64),
        rE.sp = rb0.sp - 7408#64 → rE.x19 = sretPtr → rE.x26 = resultOkNeg2Word → SimdCsEq rb0 rE →
        Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0x258#64)
          (ctx ∗ regsOwn rE ∗ StackBelow (rb0.sp - 7408#64) rem ∗ ptsToUninit sretPtr 48 ∗
            ptsToUninit (rb0.sp - 7408#64) 0x80 ∗
            InitiateLocals pl (rb0.sp - 7408#64) remotePtr localPtr sessPtr idPtr bundlePtr ∗
            ptsToU64 ((rb0.sp - 7408#64) + 0x128#64) .full c0 ∗
            ptsTo ((rb0.sp - 7408#64) + 0x130#64) .full (leBytes64 pBuf ++ leBytes64 0#64) ∗
            ptsToUninit ((rb0.sp - 7408#64) + 0x140#64) 344 ∗
            ptsToUninit ((rb0.sp - 7408#64) + 0x298#64) 0x340 ∗
            InitiateWakerSlotsAt (pl.atomAddr bug06WakerVtAtom.id) ((rb0.sp - 7408#64) + 0x5d8#64) ∗
            ptsToUninit ((rb0.sp - 7408#64) + 0x5f0#64) 0x16a0 ∗
            SavedRegs96 ((rb0.sp - 7408#64) + 0x1c90#64) rb0 ∗ m.Heap pa sa ∗ Frame)
          (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
            ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out) :=
      fun rE c0 hspE h19E h26E hsimdE => by
        sep_rw [Entails.of_eq hp16.symm]
        refine reaches_forget_vecHdr24 ((rb0.sp - 7408#64) + 0x128#64) c0 pBuf 0#64
          (by sep_frame; exact Entails.rfl) ?_
        have hm128 := uninit_seg ((rb0.sp - 7408#64) + 0x128#64) [24, 344, 0x340] (N := 0x4b0)
        refine Reaches.mono_pre
          (by rw [hm128]; dsimp only [UninitSegments]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
          (bug06_epilogue_258 (rb := rE) (remotePtr := remotePtr) (localPtr := localPtr)
            (sessPtr := sessPtr) (idPtr := idPtr) (bundlePtr := bundlePtr) (Frame := m.Heap pa sa ∗ Frame)
            hctx hsp0 hf_le hsret_al hsret_48 hspE h19E hsimdE ?_)
        rw [h26E]
        have hunit : ptsToU64 sretPtr .full resultOkNeg2Word ∗
            ptsTo (sretPtr + 8#64) .full
              (leBytes64 rE.x27 ++ leBytes64 rE.x25 ++ leBytes64 rE.x28 ++ leBytes64 rE.x24 ++ leBytes64 rE.x21) ⊢
            PollReadyUnitResultOwn m.Block sretPtr true := by
          dsimp only [PollReadyUnitResultOwn]; simp only [↓reduceIte]
          refine Entails.trans ?_ (sepExists_intro _
            (leBytes64 rE.x27 ++ leBytes64 rE.x25 ++ leBytes64 rE.x28 ++ leBytes64 rE.x24 ++ leBytes64 rE.x21))
          rw [pure_eq_emp ⟨hsret_48, by simp⟩, emp_sepConj]; exact Entails.rfl
        exact Entails.trans (sepConj_mono_left _ hunit) hwand
    sym_branch hc0
    · have hp0 : pCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mp hc0)
      subst hp0; simp only [↓reduceIte, emp_sepConj]; sym_steps to 0x258; sym_bind_regs rE
      exact Reaches.mono_pre (by sep_perm)
        (hfin258 rE 0#64 rfl rfl rfl (simdCsEq_upd (simdCsEq_of_cs (simdCsEq_of_cs hsimd hcsKpk) hcsS) rfl))
    · have hp_ne : pCap ≠ 0 := fun h0 => by subst h0; simp at hc0
      simp only [hp_ne, ↓reduceIte]; have _ := hpNe
      sym_steps to 0x1850; sym_bind_regs rPreF
      rw [regs_eq_of_fields rPreF { rPreF with x1 := BitVec.ofNat 64 (24 * pCap) } (h1 := mul24_bv_eq pCap)]
      (apply reaches_clean_ctx ctx; (case h => infer_instance))
      sym_call (dealloc_no_refund_in_rt_ctx m pBuf (24 * pCap) pa sa hpl.runtime hs.runtimeCtx hm)
      have hcsF := ‹CalleeSavedPreserved _ _›
      (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x258; sym_bind_regs rE
      exact Reaches.mono_pre (by sep_perm)
        (hfin258 rE (BitVec.ofNat 64 pCap) rfl rfl rfl
          (simdCsEq_upd (simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs hsimd hcsKpk) hcsS) hcsF) rfl))

set_option maxHeartbeats 400000 in
private theorem bug06_promote_store_16bc_to_ret {Frame Out : SepProp} {rb0 r13 : MachineRegs}
    {rem pa10 sa10 : Nat} {dqR : Dfrac} {rName : List (BitVec 8)} {rDev : BitVec 8}
    {chSess : DirChanges}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair)
    (bundle : PreKeyBundleData) (selfS : Bool) (newSd : ProtoSessionData) (serBs : List (BitVec 8))
    (hpl : Bug06InitPlacement pl) (hctx : Bug06InitCtx pl ctx) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 128 + m.mallocStackNeed + m.freeStackNeed + pops.callStack + sops.pollStack ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hkpk_len : bundle.kyberPreKeyPublicRaw.length = 1568) (hrn_len : rName.length ≤ 8180)
    (hprom : pops.promotePrev [] none = []) (hsess_cap : chSess.length ≤ 64)
    (hsess_ser : sops.sessSerBounded [] (some newSd))
    (hsess_enc : sops.sessEnc [] (some newSd) = some serBs)
    (hpa10 : 132608 + pops.callPhys + sops.sessPollPhys ≤ pa10)
    (hsa10 : 32 + pops.callSlots + sops.sessPollSlots ≤ sa10)
    (hsp : r13.sp = rb0.sp - 7408#64) (hx19 : r13.x19 = sretPtr)
    (hx20 : r13.x20 = (rb0.sp - 7408#64) + 0x460#64) (hx29 : r13.x29 = (rb0.sp - 7408#64) + 0x1c90#64)
    (hsimd : SimdCsEq rb0 r13)
    (hok : ∀ pa' sa',
      pa10 - (132608 + pops.callPhys + sops.sessPollPhys) ≤ pa' →
      sa10 - (32 + pops.callSlots + sops.sessPollSlots) ≤ sa' →
      PollReadyUnitResultOwn m.Block sretPtr true ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full
          (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗
        m.Heap pa' sa' ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0x16bc#64)
      (ctx ∗ regsOwn r13 ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x80 ∗
        InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        SessionRecordRawOwn m.Block (spF + 0x128#64) .full [] none ∗
        InitiateParams45a m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
        SessionStructureOwn m.Block (spF + 0x460#64) .full newSd ∗
        ptsToUninit (spF + 0x5b8#64) 1 ∗ ptsToU8 (spF + 0x5b9#64) .full 1#8 ∗
        ptsToUninit (spF + 0x5ba#64) 6 ∗ ptsToUninit (spF + 0x5c0#64) 24 ∗
        InitiateWakerSlotsAt (pl.atomAddr bug06WakerVtAtom.id) (spF + 0x5d8#64) ∗
        ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗ SavedRegs96 (spF + 0x1c90#64) rb0 ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗ m.Heap pa10 sa10 ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out) := by
  have _ := hctx.initiate
  have _ := hpl.no_veneers bug06InitiateAtom.id 0x16d0
  have _ := hpl.no_veneers bug06InitiateAtom.id 0x16e4
  have _ := hpl.no_veneers bug06InitiateAtom.id 0x178c
  have ⟨hspF_al, h128_ne, h128_al, _, _, h1600_al, h1600_344, h1600_48, _, _⟩ := frame_bounds hsp0 hf_le
  have _ := h128_ne; have _ := h128_al; have _ := hproto.archiveCurrBounded_none
  have h5f0 : ptsToUninit ((rb0.sp - 7408#64) + 0x5f0#64) 0x16a0 =
      (ptsToUninit ((rb0.sp - 7408#64) + 0x5f0#64) 0x1010 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1600#64) 344 ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x1758#64) 0x538) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
      uninit_seg ((rb0.sp - 7408#64) + 0x5f0#64) [0x1010, 344, 0x538]
  have h1600_sp : ptsToUninit ((rb0.sp - 7408#64) + 0x1600#64) 344 =
      (ptsToUninit ((rb0.sp - 7408#64) + 0x1600#64) 48 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1630#64) 296) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
      uninit_seg ((rb0.sp - 7408#64) + 0x1600#64) [48, 296]
  have h5c0 : ptsToUninit ((rb0.sp - 7408#64) + 0x5c0#64) 24 =
      (ptsToUninit ((rb0.sp - 7408#64) + 0x5c0#64) 8 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x5c8#64) 8 ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x5d0#64) 8) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
      uninit_seg ((rb0.sp - 7408#64) + 0x5c0#64) [8, 8, 8]
  dsimp only
  refine reaches_apply_sub (reloc_sessionStructure m.Block .full newSd ((rb0.sp - 7408#64) + 0x460#64)
    ((rb0.sp - 7408#64) + 0x1600#64) h1600_344) (by sep_rw [Entails.of_eq h5f0]; sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨bs344, hl344⟩
  rw [regs_eq_of_fields r13
    ({ r13 with
        sp := rb0.sp - 7408#64, x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x460#64,
        x29 := (rb0.sp - 7408#64) + 0x1c90#64 })
    (h19 := hx19) (h20 := hx20) (h29 := hx29) (hsp := hsp)]
  sym_steps to 0x16d0; sym_call (memcpy_uninit_ctx_ok .full bs344 hpl.sym_memcpy hctx.memcpy)
  have hcsM := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨_⟩
  refine reaches_apply_sub (sepImp_mp_swap (ptsTo ((rb0.sp - 7408#64) + 0x1600#64) .full bs344)
      (SessionStructureOwn m.Block ((rb0.sp - 7408#64) + 0x1600#64) .full newSd)) (by sep_frame; exact Entails.rfl)
    (reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x460#64) 344 hl344 (by sep_frame; exact Entails.rfl) ?_)
  sym_steps to 0x16e4; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (hproto.session_record_promote_state_ok ((rb0.sp - 7408#64) + 0x128#64)
    ((rb0.sp - 7408#64) + 0x1600#64) [] none newSd pa10 sa10)
  have hcsP := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨pa11, sa11, hpa11, hsa11⟩
  rw [hprom]
  sep_rw [Entails.of_eq h1600_sp]
  refine reaches_merge_uninit ((rb0.sp - 7408#64) + 0x1630#64) 296 0x538 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  refine reaches_pers_extract (vt_slot_store_session_ok hctx.storesVt) ?_; sym_open_inv
  refine reaches_apply_sub (cliAddressOwn_as_ref m.Block remotePtr dqR rName rDev)
    (by sep_frame; exact Entails.rfl) ?_
  sep_rw [Entails.of_eq h5c0]
  dsimp only [InitiateLocals, InitiateWakerSlotsAt]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hd0 := ptsToU64_pair_eq ((rb0.sp - 7408#64) + 0xd0#64) remotePtr localPtr
  sep_rw [Entails.of_eq hd0.symm]
  have hm32p : mallocPhysCost 32 = 132608 := by decide
  have hm32s : mallocSlotsCost 32 = 32 := by decide
  have hpa32 : mallocPhysCost 32 ≤ pa11 := by omega
  have hsa32 : mallocSlotsCost 32 ≤ sa11 := by omega
  sym_steps to 0x16f8; sym_step; sym_bind_regs rCall1
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  refine reaches_blr_call (rb := rCall1) (cap := rem) (nextPc := pl.atomAddr bug06InitiateAtom.id + 0x16fc#64)
    (hs.store_session_ok sessPtr remotePtr ((rb0.sp - 7408#64) + 0x128#64) pa11 sa11) hspF_al rfl
    (by dsimp [storeSessionSpec, boxed32Ptr3TraitSpec]; omega)
    (by dsimp only [storeSessionSpec, boxed32Ptr3TraitSpec]
        have hx2_128 : rCall1.x2 = (rb0.sp - 7408#64) + 0x128#64 := by dsimp only
        rw [show rCall1.sp = rb0.sp - 7408#64 from rfl, pure_eq_emp ⟨rfl, rfl, hx2_128, hpa32, hsa32⟩, emp_sepConj]
        sep_frame; exact Entails.rfl)
    fun r1 hcs1 => ?_
  rw [show rCall1.sp = rb0.sp - 7408#64 from rfl]
  dsimp only [storeSessionSpec, boxed32Ptr3TraitSpec]; sym_open_inv as ⟨hvt1⟩
  refine reaches_pers_extract hs.vt_store_session ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  rw [regs_eq_of_fields r1
    ({ r1 with
        sp := rb0.sp - 7408#64, x1 := pl.atomAddr storeSessionFutVtAtom.id,
        x19 := sretPtr, x29 := (rb0.sp - 7408#64) + 0x1c90#64 })
    (h1 := hvt1) (h19 := hcs1.x19_eq) (h29 := hcs1.x29_eq) (hsp := hcs1.sp_eq)]
  sym_steps to 0x1714; sym_step; sym_bind_regs rCall2
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  refine reaches_blr_call (rb := rCall2) (cap := rem) (nextPc := pl.atomAddr bug06InitiateAtom.id + 0x1718#64)
    (hs.poll_store_session_ok ((rb0.sp - 7408#64) + 0x1600#64) r1.x0 sessPtr remotePtr
      ((rb0.sp - 7408#64) + 0x128#64) dqR .full chSess rName rDev [] (some newSd)
      (pa11 - mallocPhysCost 32) (sa11 - mallocSlotsCost 32))
    hspF_al rfl (by dsimp [storeSessionPollSpec]; omega)
    (by dsimp only [storeSessionPollSpec]
        rw [show rCall2.sp = rb0.sp - 7408#64 from rfl,
          pure_eq_emp ⟨rfl, rfl, h1600_al, h1600_48, hrn_len, hsess_cap, hsess_ser, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl)
    fun r2 hcs2 => ?_
  rw [show rCall2.sp = rb0.sp - 7408#64 from rfl]
  dsimp only [storeSessionPollSpec]; rw [hsess_enc]; sym_open_inv as ⟨pa12, sa12, hpa12, hsa12⟩
  sep_rw [Entails.of_eq hd0]
  refine reaches_apply_sub (sepImp_mp_swap (CliAddressRef m.Block remotePtr dqR rName rDev)
      (CliAddressOwn m.Block remotePtr dqR rName rDev)) (by sep_frame; exact Entails.rfl) ?_
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  refine reaches_pers_extract hs.vt_store_session ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  dsimp only [PollReadyUnitResultOwn]; simp only [↓reduceIte]; sym_open_inv as ⟨tail40, _, hl40⟩
  sep_rw [Entails.of_eq (split_ptsTo_1600_plus_8 (rb0.sp - 7408#64) hl40)]
  rw [regs_eq_of_fields r2
    ({ r2 with sp := rb0.sp - 7408#64, x19 := sretPtr, x29 := (rb0.sp - 7408#64) + 0x1c90#64 })
    (h19 := hcs2.x19_eq) (h29 := hcs2.x29_eq) (hsp := hcs2.sp_eq)]
  dsimp only [resultOkNeg2Word, ptsToU64]; sym_steps to 0x1770; sym_bind_regs rD0
  refine bug06_opt_drop_1770 (rb := rD0) (rem := rem) hctx hs.fut_drop_noop_ok hspF_al rfl
    (by rw [show rD0.sp = rb0.sp - 7408#64 from rfl]; sep_frame; exact Entails.rfl) fun rD1 hcsD1 => ?_
  rw [show rD0.sp = rb0.sp - 7408#64 from rfl]
  rw [regs_eq_of_fields rD1
    ({ rD1 with
        sp := rb0.sp - 7408#64, x19 := sretPtr, x22 := pl.atomAddr storeSessionFutVtAtom.id,
        x23 := r1.x0, x26 := 0xfffffffffffffffe#64, x29 := (rb0.sp - 7408#64) + 0x1c90#64 })
    (h19 := hcsD1.x19_eq) (h22 := hcsD1.x22_eq) (h23 := hcsD1.x23_eq)
    (h26 := hcsD1.x26_eq) (h29 := hcsD1.x29_eq) (hsp := hcsD1.sp_eq)]
  refine reaches_forget_boxed32Ptr3 r1.x0 sessPtr remotePtr ((rb0.sp - 7408#64) + 0x128#64) 1#8
    (by sep_frame; exact Entails.rfl) fun hne_fut => ?_
  have _ := hne_fut; sym_steps to 0x178c
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (dealloc_no_refund_in_rt_ctx m r1.x0 32 pa12 sa12 hpl.runtime hs.runtimeCtx hm)
  have hcsF := ‹CalleeSavedPreserved _ _›
  (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x1798; sym_bind_regs rOk
  refine reaches_reset_5c0_2x8 (rb0.sp - 7408#64) (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl)
    (reaches_reset_5f0_poll48 (rb0.sp - 7408#64) hl40
      (by dsimp only [resultOkNeg2Word, ptsToU64]; sep_frame; exact Entails.rfl) ?_)
  exact Reaches.mono_pre
    (by dsimp only [InitiateLocals, InitiateWakerSlotsAt, ptsToU8, ptsToU64]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
    (bug06_ok_1798_to_ret (rb0 := rb0) (rb := rOk) (rem := rem) (pa := pa12) (sa := sa12)
      (Frame := CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full
          (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗ Frame)
      sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr ourIk ourIdSk baseKp bundle selfS newSd
      hpl hctx hm hs hsp0 hf_le (by omega) hsret_al hsret_48 hkpk_len rfl rfl
      (simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs hsimd hcsM) hcsP) hcs1) hcs2) hcsD1) hcsF)
      (Entails.trans (by sep_perm) (hok pa12 sa12 (by omega) (by omega))))

set_option maxHeartbeats 400000 in
private theorem bug06_step6_1438_to_ret {Frame Out : SepProp} {rb0 r11 : MachineRegs}
    {rem pa8 sa8 : Nat} {dqR dqB dqIdOwn dqFs : Dfrac} {entries : FsPath → Option FsEntry}
    {rName : List (BitVec 8)} {rDev : BitVec 8} {chIdOwn chIdPeers chSess : DirChanges}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr : BitVec 64)
    (ctBs sendRk pqState serBs : List (BitVec 8))
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp sendKp : KeyPair)
    (bundle : PreKeyBundleData) (selfS : Bool) (ck sendCk : ChainKey) (localRegId : BitVec 32)
    (hpl : Bug06InitPlacement pl) (hctx : Bug06InitCtx pl ctx) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 128 + m.mallocStackNeed + m.freeStackNeed + pops.callStack + sops.pollStack ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hid_80 : idPtr.toNat + 80 ≤ 2 ^ 64) (hrn_len : rName.length ≤ 8180)
    (hkpk_len : bundle.kyberPreKeyPublicRaw.length = 1568)
    (hv_reg : DirValidRead entries [] chIdOwn regIdFileBytes)
    (hv_peers : DirValidRead entries identitiesDirBytes chIdPeers rName)
    (hreg : evalGetLocalRegId entries chIdOwn = some localRegId)
    (hpeer : evalPeerIdentity entries chIdPeers rName = some none)
    (hprom : pops.promotePrev [] none = [])
    (hpeers_cap : chIdPeers.length ≤ 64) (hsess_cap : chSess.length ≤ 64)
    (hsess_ser : sops.sessSerBounded []
      (some (initBuildSessionState ourIk bundle baseKp.publicKey sendKp sendRk ck sendCk pqState ctBs localRegId)))
    (hsess_enc : sops.sessEnc []
      (some (initBuildSessionState ourIk bundle baseKp.publicKey sendKp sendRk ck sendCk pqState ctBs localRegId)) = some serBs)
    (hpa8 : 400000 + pops.callPhys + 2 * sops.pollPhys + sops.sessPollPhys ≤ pa8)
    (hsa8 : 96 + pops.callSlots + 2 * sops.pollSlots + sops.sessPollSlots ≤ sa8)
    (hsp : r11.sp = rb0.sp - 7408#64) (hx19 : r11.x19 = sretPtr)
    (hx20 : r11.x20 = (rb0.sp - 7408#64) + 0x460#64) (hx29 : r11.x29 = (rb0.sp - 7408#64) + 0x1c90#64)
    (hsimd : SimdCsEq rb0 r11)
    (hok : ∀ pa' sa',
      pa8 - (400000 + pops.callPhys + 2 * sops.pollPhys + sops.sessPollPhys) ≤ pa' →
      sa8 - (96 + pops.callSlots + 2 * sops.pollSlots + sops.sessPollSlots) ≤ sa' →
      PollReadyUnitResultOwn m.Block sretPtr true ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        DirOwn m.Block idPtr 1#64 0 dqIdOwn chIdOwn ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full
          (dirUpsert chIdPeers rName bundle.identityKey.publicKey.serialize) ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full
          (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗
        PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ openatCap ∗ fsEntries dqFs entries ∗
        m.Heap pa' sa' ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr bug06InitiateAtom.id + 0x1438#64)
      (ctx ∗ regsOwn r11 ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x80 ∗
        InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        SessionRecordRawOwn m.Block (spF + 0x128#64) .full [] none ∗
        InitiateParams45a m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
        SessionStructureOwn m.Block (spF + 0x460#64) .full
          (initPreRegSessionState ourIk bundle baseKp.publicKey sendKp sendRk ck sendCk pqState ctBs) ∗
        ptsToUninit (spF + 0x5b8#64) 1 ∗ ptsToU8 (spF + 0x5b9#64) .full 1#8 ∗
        ptsToUninit (spF + 0x5ba#64) 6 ∗ ptsToUninit (spF + 0x5c0#64) 24 ∗
        InitiateWakerSlotsAt (pl.atomAddr bug06WakerVtAtom.id) (spF + 0x5d8#64) ∗
        ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗ SavedRegs96 (spF + 0x1c90#64) rb0 ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗ DirOwn m.Block idPtr 1#64 0 dqIdOwn chIdOwn ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ openatCap ∗ fsEntries dqFs entries ∗
        m.Heap pa8 sa8 ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out) := by
  dsimp only
  refine Reaches.mono_pre (by sep_perm)
    (bug06_get_local_reg_1438_to_15bc (rb0 := rb0) (r11 := r11) (rem := rem) (pa8 := pa8) (sa8 := sa8)
      (dqIdOwn := dqIdOwn) (dqFs := dqFs) (entries := entries) (chIdOwn := chIdOwn)
      (Keep := ptsToUninit sretPtr 48 ∗ ptsToUninit (rb0.sp - 7408#64) 0x80 ∗
        SessionRecordRawOwn m.Block ((rb0.sp - 7408#64) + 0x128#64) .full [] none ∗
        InitiateParams45a m (rb0.sp - 7408#64) kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
        SessionStructureOwn m.Block ((rb0.sp - 7408#64) + 0x460#64) .full
          (initPreRegSessionState ourIk bundle baseKp.publicKey sendKp sendRk ck sendCk pqState ctBs) ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x5b8#64) 1 ∗ ptsToU8 ((rb0.sp - 7408#64) + 0x5b9#64) .full 1#8 ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x5ba#64) 6 ∗ SavedRegs96 ((rb0.sp - 7408#64) + 0x1c90#64) rb0 ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ Frame)
      sretPtr remotePtr localPtr sessPtr idPtr bundlePtr localRegId hpl hctx hm hs hsp0 hf_le (by omega)
      hv_reg hreg (by omega) (by omega) hsp hx19 hx20 hx29 hsimd
      fun pa9 sa9 r12 hpa9 hsa9 hsp12 h19_12 h20_12 h27_12 h29_12 hsimd12 => ?_)
  refine Reaches.mono_pre (by sep_perm)
    (bug06_save_id_15bc_to_16bc (rb0 := rb0) (r12 := r12) (rem := rem) (pa9 := pa9) (sa9 := sa9)
      (dqR := dqR) (dqB := dqB) (dqFs := dqFs) (entries := entries) (rName := rName) (rDev := rDev)
      (chIdPeers := chIdPeers)
      (Keep := ptsToUninit sretPtr 48 ∗ ptsToUninit (rb0.sp - 7408#64) 0x80 ∗
        SessionRecordRawOwn m.Block ((rb0.sp - 7408#64) + 0x128#64) .full [] none ∗
        InitiateParams45a m (rb0.sp - 7408#64) kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x5b8#64) 1 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x5ba#64) 6 ∗
        SavedRegs96 ((rb0.sp - 7408#64) + 0x1c90#64) rb0 ∗ DirOwn m.Block idPtr 1#64 0 dqIdOwn chIdOwn ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗ Frame)
      sretPtr remotePtr localPtr sessPtr idPtr bundlePtr ctBs sendRk pqState ourIk baseKp.publicKey sendKp
      bundle ck sendCk localRegId hpl hctx hm hs hsp0 hf_le (by omega) hid_80 hrn_len hpeers_cap hv_peers hpeer
      (by omega) (by omega) hsp12 h19_12 h20_12 h27_12 h29_12 hsimd12
      fun pa10 sa10 r13 hpa10 hsa10 hsp13 h19_13 h20_13 h29_13 hsimd13 => ?_)
  exact Reaches.mono_pre (by sep_perm)
    (bug06_promote_store_16bc_to_ret (rb0 := rb0) (r13 := r13) (rem := rem) (pa10 := pa10) (sa10 := sa10)
      (dqR := dqR) (rName := rName) (rDev := rDev) (chSess := chSess)
      (Frame := DirOwn m.Block idPtr 1#64 0 dqIdOwn chIdOwn ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full
          (dirUpsert chIdPeers rName bundle.identityKey.publicKey.serialize) ∗
        PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ openatCap ∗ fsEntries dqFs entries ∗ Frame)
      sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr ourIk ourIdSk baseKp bundle selfS
      (initBuildSessionState ourIk bundle baseKp.publicKey sendKp sendRk ck sendCk pqState ctBs localRegId) serBs
      hpl hctx hm hproto hs hsp0 hf_le (by omega) hsret_al hsret_48 hkpk_len hrn_len hprom hsess_cap
      hsess_ser hsess_enc (by omega) (by omega) hsp13 h19_13 h20_13 h29_13 hsimd13
      fun pa' sa' hpa' hsa' => Entails.trans (by sep_perm) (hok pa' sa' (by omega) (by omega)))

private theorem reaches_pull_pre_pure {pc : BitVec 64} {A B C : SepProp} {P : Prop} {Rest : SepProp}
    {post : BitVec 64 → SepProp} (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ Rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ (⌜P⌝ ∗ Rest)) post := by
  refine Reaches.mono_pre (by sep_perm : A ∗ B ∗ C ∗ (⌜P⌝ ∗ Rest) ⊢ ⌜P⌝ ∗ (A ∗ B ∗ C ∗ Rest)) ?_
  exact Reaches.pure_left hk

private theorem mk_ok_out (m : MallocngIface onExit pl) (hops : CliHrmModelOps) (abortEnv : SepProp)
    (rb0 : MachineRegs) (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr : BitVec 64)
    (dqR dqL dqB dqFs dqTape dqSp : Dfrac) (entries : FsPath → Option FsEntry)
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSess : DirChanges) (bundle : PreKeyBundleData) (tape : List (BitVec 8))
    (physAvail slotsAvail pa' sa' : Nat)
    (chIdOwn' chIdPeers' chSess' : DirChanges) (np' : BitVec 64) (tp' : List (BitVec 8))
    (heval_ok : hops.initEval entries rName rDev lName lDev chIdOwn chIdPeers chSess bundle tape =
      .ok (chIdOwn', chIdPeers', chSess'))
    (hpa : physAvail - hops.initPhys ≤ pa') (hsa : slotsAvail - hops.initSlots ≤ sa') :
    PollReadyUnitResultOwn m.Block sretPtr true ∗ ptsToU32 rb0.sp dqSp 0#32 ∗
      CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
      DirOwn m.Block idPtr 1#64 0 .full chIdOwn' ∗
      DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers' ∗
      DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess' ∗
      PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ CoinsState pl dqTape np' tp' ∗
      openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa' sa' ⊢
    (handshakeInitiateSpec m hops abortEnv sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr
      dqR dqL dqB dqFs dqTape dqSp entries rName rDev lName lDev chIdOwn chIdPeers chSess
      bundle tape physAvail slotsAvail).post rb0 rb0 := by
  dsimp only [handshakeInitiateSpec]; rw [heval_ok]; dsimp only
  refine Entails.trans ?_ (sepExists_intro _ pa'); refine Entails.trans ?_ (sepExists_intro _ sa')
  refine Entails.trans ?_ (sepExists_intro _ np'); refine Entails.trans ?_ (sepExists_intro _ tp')
  rw [pure_eq_emp ⟨hpa, hsa⟩, emp_sepConj]; exact Entails.rfl

end Private

/-! ## 6. Top-Level `bug06_handshake_initiate_ok` (`0x000..ret`) -/

set_option maxHeartbeats 400000 in
/-- End-to-end AAPCS64 `handshakeInitiateSpec` contract for Bug06's mutated
`libsignal_cli_handshake::initiate` on `bug06InitDom` (no Kyber signature check). -/
theorem bug06_handshake_initiate_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {abortP : SepProp}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (hops : CliHrmModelOps) (abortEnv : SepProp)
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr : BitVec 64)
    (dqR dqL dqB dqFs dqTape dqSp : Dfrac) (entries : FsPath → Option FsEntry)
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSess : DirChanges) (bundle : PreKeyBundleData) (tape : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl : Bug06InitPlacement pl) (hctx : Bug06InitCtx pl ctx) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortP)
    (hdom : hops.initDom = bug06InitDom F K pops sops := by rfl)
    (heval : hops.initEval = bug06InitEval F K pops sops := by rfl)
    (hphys : handshakeInitPhys pops sops ≤ hops.initPhys := by omega)
    (hslots : handshakeInitSlots pops sops ≤ hops.initSlots := by omega)
    (hstack : handshakeInitStack m.mallocStackNeed m.freeStackNeed pops sops ≤ hops.hrmStack := by omega)
    (hmlkem : pops.allowMlKem := by trivial)
    (hunack : pops.allowSetUnack := by trivial) :
    AbiCallOk onExit (pl.symAddr handshakeInitiateSym) ctx
      (handshakeInitiateSpec m hops abortEnv sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr
        dqR dqL dqB dqFs dqTape dqSp entries rName rDev lName lDev chIdOwn chIdPeers chSess bundle tape physAvail slotsAvail) := by
  rw [hpl.sym_initiate]; apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  have hstack_cap : 12000 + m.mallocStackNeed + m.freeStackNeed + pops.callStack + sops.pollStack ≤ hops.hrmStack := by
    simpa only [handshakeInitStack] using hstack
  let rem : Nat := hops.hrmStack - 7408
  have hcap_eq : hops.hrmStack = rem + 7408 := by dsimp only [rem]; omega
  let Out : SepProp :=
    (handshakeInitiateSpec m hops abortEnv sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr
      dqR dqL dqB dqFs dqTape dqSp entries rName rDev lName lDev chIdOwn chIdPeers chSess bundle tape physAvail slotsAvail).post rb0 rb0
  change Reaches onExit (pl.atomAddr bug06InitiateAtom.id)
    (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp hops.hrmStack ∗
      (handshakeInitiateSpec m hops abortEnv sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr
        dqR dqL dqB dqFs dqTape dqSp entries rName rDev lName lDev chIdOwn chIdPeers chSess bundle tape physAvail slotsAvail).pre rb0)
    (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp hops.hrmStack ∗ Out)
  rw [hcap_eq]; dsimp only [handshakeInitiateSpec]
  have hno_panic : (hops.initEval entries rName rDev lName lDev chIdOwn chIdPeers chSess bundle tape).isPanic = false := by
    rw [heval]; exact bug06InitEval_isPanic_false F K pops sops entries rName rDev lName lDev chIdOwn chIdPeers chSess bundle tape
  rw [hno_panic]; simp only [Bool.false_eq_true, ↓reduceIte, sepConj_emp]
  refine reaches_pull_pre_pure fun hpure => ?_
  rcases hpure with ⟨hx8, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7,
    _, hsret_al, hsret_48, _, _, _, _, _, _, _, _, hid_80, _, _,
    hdom_in, hpa_in, hsa_in⟩
  rw [hdom] at hdom_in
  rcases hdom_in with
    ⟨hrn_len, _, hspk_sig, hkpk_len, hopk_none, hv_idkp, hv_reg, hv_peers, hv_sess,
      hpeers_cap, hsess_cap, hsdb, hpeer_none, hspk_ok, hsess_none, hprom, henc_ok,
      ourIk, ourIdSk, sendRk, sendCk, pqState, localRegId, serBs,
      hidkp, hreg, hdh1, hdh2, hdh3, hcc, hspqr, hsess_ser, hsess_enc⟩
  have hpa_tot : handshakeInitPhys pops sops ≤ physAvail := Nat.le_trans hphys hpa_in
  have hsa_tot : handshakeInitSlots pops sops ≤ slotsAvail := Nat.le_trans hslots hsa_in
  -- Step 0 (`0x000..0x340`): prechecks (is_trusted_identity, SPK sig, load_session = none).
  refine reaches_mono_pre'
    (bug06_prechecks_000_to_340 (abortPre := abortP)
      (dqR := dqR) (dqB := dqB) (dqFs := dqFs) (dqSp := dqSp)
      (Keep := CliAddressOwn m.Block localPtr dqL lName lDev ∗
        DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗ CoinsState pl dqTape nextPtr tape)
      (Out := Out) (rb0 := rb0) (rem := rem) (pa0 := physAvail) (sa0 := slotsAvail)
      sretPtr remotePtr localPtr sessPtr idPtr bundlePtr
      hpl hctx hm hproto hs hsp0 (by dsimp only [rem]; omega)
      hx8 hx0 hx1 hx2 hx3 hx4 hx5 hx6 hx7 hid_80 hrn_len hspk_sig hv_peers hv_sess hsdb
      hpeer_none hspk_ok hsess_none
      (Nat.le_trans (by unfold handshakeInitPhys; omega) hpa_tot)
      (Nat.le_trans (by unfold handshakeInitSlots; omega) hsa_tot)
      fun pa1 sa1 r1 hf_le hcpa1 hcsa1 hsp1 hx0_1 hx1_1 hx19_1 hx21_1 hx23_1 hx29_1 hsimd1 => ?_)
    (by sep_perm)
  -- Step 1 (`0x340..0x6e8`): baseKp, get_identity_key_pair, clone kpk, is_same_account.
  refine reaches_mono_pre'
    (bug06_step1_340_to_6e8 (abortPre := abortP)
      (dqR := dqR) (dqL := dqL) (dqB := dqB) (dqOwn := .full) (dqFs := dqFs) (dqTape := dqTape)
      (rName := rName) (lName := lName) (rDev := rDev) (lDev := lDev)
      (Keep := ptsToUninit sretPtr 48 ∗ SessionRecordRawOwn m.Block ((rb0.sp - 7408#64) + 0x128#64) .full [] none ∗
        InitiateWakerSlotsAt (pl.atomAddr bug06WakerVtAtom.id) ((rb0.sp - 7408#64) + 0x5d8#64) ∗
        SavedRegs96 ((rb0.sp - 7408#64) + 0x1c90#64) rb0 ∗ ptsToU32 rb0.sp dqSp 0#32 ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess)
      (rb0 := rb0) (r1 := r1) (rem := rem) (pa1 := pa1) (sa1 := sa1)
      sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr bundle tape ourIk ourIdSk
      hpl hctx hm hproto hs hsp0 hf_le (by dsimp only [rem]; omega) hkpk_len hopk_none hv_idkp hidkp
      (le_sub_of_le rfl (Nat.le_trans (by unfold handshakeInitPhys; omega) hpa_tot) hcpa1)
      (le_sub_of_le rfl (Nat.le_trans (by unfold handshakeInitSlots; omega) hsa_tot) hcsa1)
      hsp1 hx0_1 hx1_1 hx19_1 hx21_1 hx23_1 hx29_1 hsimd1
      fun kpkClonePtr pa2 sa2 r5 hpa2 hsa2 hsp5 hx19_5 hx20_5 hx21_5 hx22_5 hx23_5 hx24_5 hx29_5 hsimd5 => ?_)
    (by sep_perm)
  have hcpa2 := sub_step rfl hcpa1 hpa2
  have hcsa2 := sub_step rfl hcsa1 hsa2
  let baseKp := initKeyPairFromRaw32 (coinsDraw tape 32).1 (coinsDraw_fst_length tape 32)
  let np1 := nextPtr + BitVec.ofNat 64 (min tape.length 32)
  let tape1 := tape.drop 32
  let selfS := isSameAccountBool ourIk lName bundle.identityKey rName
  -- Step 2 (`0x6e8..0xaf4`): secBuf (192 B) + dh1..dh3 (opk = none).
  refine reaches_mono_pre'
    (bug06_step2_6e8_to_af4 (abortPre := abortP)
      (Frame := ptsToUninit sretPtr 48 ∗ SessionRecordRawOwn m.Block ((rb0.sp - 7408#64) + 0x128#64) .full [] none ∗
        InitiateWakerSlotsAt (pl.atomAddr bug06WakerVtAtom.id) ((rb0.sp - 7408#64) + 0x5d8#64) ∗
        SavedRegs96 ((rb0.sp - 7408#64) + 0x1c90#64) rb0 ∗ ptsToU32 rb0.sp dqSp 0#32 ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
        DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ CoinsState pl dqTape np1 tape1 ∗
        openatCap ∗ fsEntries dqFs entries)
      (rb0 := rb0) (r5 := r5) (rem := rem) (pa2 := pa2) (sa2 := sa2)
      sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr ourIk ourIdSk baseKp bundle selfS
      hpl hctx hm hproto hs hsp0 hf_le (by dsimp only [rem]; omega) hopk_none hdh1 hdh2 hdh3
      (le_sub_of_le rfl (Nat.le_trans (by unfold handshakeInitPhys; omega) hpa_tot) hcpa2)
      (le_sub_of_le rfl (Nat.le_trans (by unfold handshakeInitSlots; omega) hsa_tot) hcsa2)
      hsp5 hx19_5 hx20_5 hx21_5 hx22_5 hx23_5 hx24_5 hx29_5 hsimd5
      fun secBuf pa3 sa3 r7 hsec_ne hsec_bnd hpa3 hsa3 hsp7 hx19_7 hx20_7 hx21_7 hx22_7 hx23_7 hx29_7 hsimd7 => ?_)
    (by sep_perm)
  have hcpa3 := sub_step rfl hcpa2 hpa3
  have hcsa3 := sub_step rfl hcsa2 hsa3
  let dh1 := (x25519Ref ourIdSk.bytes bundle.signedPreKeyPublic.bytes).toList
  let dh2 := (x25519Ref baseKp.privateKey.bytes bundle.identityKey.publicKey.bytes).toList
  let dh3 := (x25519Ref baseKp.privateKey.bytes bundle.signedPreKeyPublic.bytes).toList
  have hsec_len : (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3).length = 128 := by simp [dh1, dh2, dh3]
  -- Step 3 (`0xaf4..0x1028`): 32 coins_fill(4) draws, ML-KEM encaps, HandshakeKeys::derive.
  refine reaches_mono_pre'
    (bug06_step3_af4_to_1028 (abortPre := abortP) (dqTape := dqTape)
      (Keep := ptsToUninit sretPtr 48 ∗ ptsToU32 rb0.sp dqSp 0#32 ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
        DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ openatCap ∗ fsEntries dqFs entries)
      (rb0 := rb0) (r7 := r7) (rem := rem) (pa3 := pa3) (sa3 := sa3)
      sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr secBuf np1
      ourIk ourIdSk baseKp bundle selfS tape1 dh1 dh2 dh3
      hpl hctx hm hproto hs hsp0 hf_le (by dsimp only [rem]; omega) hkpk_len henc_ok hsec_len hsec_ne hsec_bnd
      (le_sub_of_le rfl (Nat.le_trans (by unfold handshakeInitPhys; omega) hpa_tot) hcpa3)
      (le_sub_of_le rfl (Nat.le_trans (by unfold handshakeInitSlots; omega) hsa_tot) hcsa3)
      hsp7 hx19_7 hx20_7 hx21_7 hx22_7 hx23_7 hx29_7 hsimd7
      (fun ctPtr ctLen pa4 sa4 r8 _ _ _ hpa4 hsa4 hsp8 hx19_8 hx20_8 hx21_8 hx29_8 hsimd8 => ?_)
      hmlkem)
    (by sep_perm)
  have hcpa4 := sub_step rfl hcpa3 hpa4
  have hcsa4 := sub_step rfl hcsa3 hsa4
  let ctBs := (pops.kyberEncaps bundle.kyberPreKeyPublicRaw (initKemCoins tape1)).1
  let ssBs := (pops.kyberEncaps bundle.kyberPreKeyPublicRaw (initKemCoins tape1)).2
  let rk := (pops.deriveKeys (initBuildSecrets dh1 dh2 dh3 none ssBs)).1
  let ck := (pops.deriveKeys (initBuildSecrets dh1 dh2 dh3 none ssBs)).2.1
  let pqrKey := (pops.deriveKeys (initBuildSecrets dh1 dh2 dh3 none ssBs)).2.2
  let np2 := np1 + BitVec.ofNat 64 (min tape1.length 128)
  let tape2 := tape1.drop 128
  -- Step 4 (`0x1028..0x1274`): sendKp, RootKey::create_chain, spqr::initial_state.
  refine reaches_mono_pre'
    (bug06_step4_1028_to_1274 (dqTape := dqTape)
      (Frame := ptsToUninit sretPtr 48 ∗ ptsToU32 rb0.sp dqSp 0#32 ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
        DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ openatCap ∗ fsEntries dqFs entries)
      (rb0 := rb0) (r8 := r8) (rem := rem) (pa4 := pa4) (sa4 := sa4)
      sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr ctPtr ctLen np2
      ctBs rk pqrKey tape2 sendRk pqState ourIk ourIdSk baseKp bundle selfS ck sendCk
      hpl hctx hproto hsp0 hf_le (by dsimp only [rem]; omega) hcc hspqr
      (le_sub_of_le rfl (Nat.le_trans (by unfold handshakeInitPhys; omega) hpa_tot) hcpa4)
      (le_sub_of_le rfl (Nat.le_trans (by unfold handshakeInitSlots; omega) hsa_tot) hcsa4)
      hsp8 hx19_8 hx20_8 hx21_8 hx29_8 hsimd8
      fun pa6 sa6 r9 hsrk32 hpa6 hsa6 hsp9 hx19_9 hx20_9 hx21_9 hx24_9 hx29_9 hsimd9 => ?_)
    (by sep_perm)
  have hcpa6 := sub_step rfl hcpa4 hpa6
  have hcsa6 := sub_step rfl hcsa4 hsa6
  let sendKp := initKeyPairFromRaw32 (coinsDraw tape2 32).1 (coinsDraw_fst_length tape2 32)
  let np3 := np2 + BitVec.ofNat 64 (min tape2.length 32)
  let tape3 := tape2.drop 32
  -- Step 5 (`0x1274..0x1438`): assemble SessionStructure at spF + 0x460.
  refine reaches_mono_pre'
    (bug06_step5_1274_to_1438 (dqB := dqB)
      (Keep := ptsToUninit sretPtr 48 ∗ SessionRecordRawOwn m.Block ((rb0.sp - 7408#64) + 0x128#64) .full [] none ∗
        InitiateWakerSlotsAt (pl.atomAddr bug06WakerVtAtom.id) ((rb0.sp - 7408#64) + 0x5d8#64) ∗
        SavedRegs96 ((rb0.sp - 7408#64) + 0x1c90#64) rb0 ∗ ptsToU32 rb0.sp dqSp 0#32 ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
        DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        CoinsState pl dqTape np3 tape3 ∗ openatCap ∗ fsEntries dqFs entries)
      (rb0 := rb0) (r9 := r9) (rem := rem) (pa6 := pa6) (sa6 := sa6)
      sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr ctPtr ctLen
      ctBs sendRk pqState ourIk ourIdSk baseKp sendKp bundle selfS ck sendCk
      hpl hctx hproto hsp0 hf_le (by dsimp only [rem]; omega) hsrk32
      (le_sub_of_le rfl (Nat.le_trans (by unfold handshakeInitPhys; omega) hpa_tot) hcpa6)
      (le_sub_of_le rfl (Nat.le_trans (by unfold handshakeInitSlots; omega) hsa_tot) hcsa6)
      hsp9 hx19_9 hx20_9 hx21_9 hx24_9 hx29_9 hsimd9
      (fun pa8 sa8 r11 hpa8 hsa8 hsp11 hx19_11 hx20_11 _ hx29_11 hsimd11 => ?_)
      hunack)
    (by sep_perm)
  have hcpa8 := sub_step rfl hcpa6 hpa8
  have hcsa8 := sub_step rfl hcsa6 hsa8
  -- Step 6 (`0x1438..ret`): get_local_reg, save_identity, promote_state, store_session, epilogue.
  exact reaches_mono_pre'
    (bug06_step6_1438_to_ret (abortPre := abortP)
      (dqR := dqR) (dqB := dqB) (dqIdOwn := .full) (dqFs := dqFs) (rDev := rDev)
      (Frame := ptsToU32 rb0.sp dqSp 0#32 ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
        CoinsState pl dqTape np3 tape3)
      (Out := Out) (rb0 := rb0) (r11 := r11) (rem := rem) (pa8 := pa8) (sa8 := sa8)
      sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr ctBs sendRk pqState serBs
      ourIk ourIdSk baseKp sendKp bundle selfS ck sendCk localRegId
      hpl hctx hm hproto hs hsp0 hf_le (by dsimp only [rem]; omega) hsret_al hsret_48 hid_80 hrn_len
      hkpk_len hv_reg hv_peers hreg hpeer_none hprom hpeers_cap hsess_cap hsess_ser hsess_enc
      (le_sub_of_le rfl (Nat.le_trans (by unfold handshakeInitPhys; omega) hpa_tot) hcpa8)
      (le_sub_of_le rfl (Nat.le_trans (by unfold handshakeInitSlots; omega) hsa_tot) hcsa8)
      hsp11 hx19_11 hx20_11 hx29_11 hsimd11
      fun pa' sa' hpa' hsa' => by
        have hev : hops.initEval entries rName rDev lName lDev chIdOwn chIdPeers chSess bundle tape =
            .ok (chIdOwn, dirUpsert chIdPeers rName bundle.identityKey.publicKey.serialize,
              dirUpsert chSess (addressTextBytes rName rDev) serBs) := by
          rw [heval]; unfold bug06InitEval
          rw [hpeer_none]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [hspk_ok]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [hsess_none]; dsimp only
          rw [hidkp]; dsimp only
          change (if (dh1 == List.replicate 32 0#8) = true then _ else _) = _
          rw [hdh1]; simp only [Bool.false_eq_true, ↓reduceIte]
          change (if (dh2 == List.replicate 32 0#8) = true then _ else _) = _
          rw [hdh2]; simp only [Bool.false_eq_true, ↓reduceIte]
          change (if (dh3 == List.replicate 32 0#8) = true then _ else _) = _
          rw [hdh3]; simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hopk_none]; dsimp only
          rw [show (bundle.kyberPreKeyPublicRaw.length != 1568) = false by rw [hkpk_len]; rfl]
          simp only [Bool.false_eq_true, ↓reduceIte]
          change match pops.createChainEval rk bundle.signedPreKeyPublic sendKp.privateKey with | _ => _ = _
          rw [hcc]; dsimp only
          change match spqrInitialStateRes F K (initSpqrParams pqrKey selfS) with | _ => _ = _
          rw [hspqr]; dsimp only
          rw [hreg]; dsimp only
          rw [hprom, hsess_enc]
        exact Entails.trans (by sep_perm)
          (mk_ok_out m hops abortEnv rb0 sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr
            dqR dqL dqB dqFs dqTape dqSp entries rName rDev lName lDev chIdOwn chIdPeers chSess
            bundle tape physAvail slotsAvail pa' sa' chIdOwn
            (dirUpsert chIdPeers rName bundle.identityKey.publicKey.serialize)
            (dirUpsert chSess (addressTextBytes rName rDev) serBs) np3 tape3 hev
            (sub_mono_l (Nat.le_trans (by unfold handshakeInitPhys; omega) hphys) (sub_step rfl hcpa8 hpa'))
            (sub_mono_l (Nat.le_trans (by unfold handshakeInitSlots; omega) hslots) (sub_step rfl hcsa8 hsa'))))
    (by sep_perm)

end BugInjection.Proofs.Computational.NatTail.Bug06Initiate2
