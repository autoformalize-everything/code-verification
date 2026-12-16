/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.HandshakeInitiate2b -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Common.AtomSepHoareBase
import LibsignalBinary.Proofs.Runtime.Spec
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.Placement
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol2
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
import LibsignalBinary.Proofs.Cli.HandshakeDrops3
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3

/-!
# `libsignal_cli_handshake::initiate` Step 4 (`+0x12e8..+0x18bc`) (`Cli.HandshakeInitiate2b4`)

Proves the entire final stage of `libsignal_cli_handshake::initiate` (`+0x12e8..+0x18bc`):
- `SessionState::new` -> `with_receiver_chain` -> `with_sender_chain` -> `set_kyber_ciphertext`,
  `344`-byte `SessionStructureOwn` relocation to `spF + 0x460`, `log!` skip, and
  `set_unacknowledged_pre_key_message` / `set_unacknowledged_kyber_pre_key_id` (`+0x12e8..+0x14ac`),
- `get_local_registration_id` poll (`+0x14ac..+0x1630`), registration-ID stores and `save_identity`
  poll (`+0x1630..+0x1730`), `SessionRecord::promote_state` and `store_session` poll
  (`+0x1730..+0x180c`), and shared error (`+0x184c`) and success (`+0x180c..+0x18bc`) epilogues,
in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeInitiate2b4

open Arm64
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved AbiCallOk
  CodeAtomLoaded StackBelow Reaches ReachesAt emp regsOwn ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128
  ptsToUninit fdCredit fsEntries emp_sepConj sepConj_emp sepConj_assoc sepConj_mono_left
  sepConj_mono_right sepExists_intro sepExists_elim pure_sepConj_elim_left sepImp_intro
  ptsTo_append ptsToUninit_add)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (ShaCompress PublicKey PrivateKey KeyPair IdentityKey ChainKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Generated.Cli (cst8Atom lanon_003f00a79e91920624d59726495b7b90_51Atom)
open LibsignalBinary.Proofs.Common.AtomSepHoareBase (UninitSegments listNatSum ptsToUninit_eq_segments)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (maxLogLevelFilterSym)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord resultOkNeg2Word RustVecU8Own
  RustVecVecU8Own RustVecU8SliceOwn PublicKeyAt KeyPairAt IdentityKeyAt IdentityKeyPairAt ChainKeyAt
  ProtoSessionData SessionStructureOwn OptSessionStructureOwn SessionRecordRawOwn
  SignalProtocolErrorAnyOwn)
open LibsignalBinary.Proofs.Protocol.DropGlue (dropGlueSessionStructureSpec_frameX16
  dropGlueSessionStructureSpec_frameX30)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (addressTextBytes CliAddressRef CliAddressOwn
  OptPreKeyIdAt OptPublicKeyAt PreKeyBundleData PreKeyBundleOwn PollReadyUnitResultOwn DirOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (BoxSliceRegsOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol2 (protoSessionNew sessionStateNewSpec_frameX16
  sessionStateNewSpec_frameX30 sessionStateWithReceiverChainSpec_frameX16
  sessionStateWithReceiverChainSpec_frameX30 sessionStateWithSenderChainSpec_frameX16
  sessionStateWithSenderChainSpec_frameX30 sessionStateSetUnackPreKeyMsgSpec_frameX16
  sessionStateSetUnackPreKeyMsgSpec_frameX30 setUnackKyberPreKeyIdSpec_frameX16
  setUnackKyberPreKeyIdSpec_frameX30 setKyberCiphertextSpec_frameX16 setKyberCiphertextSpec_frameX30
  sessionRecordPromoteStateSpec_frameX16 sessionRecordPromoteStateSpec_frameX30)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (BoxedFuture16SelfOwn BoxedFuture32Ptr3Own
  identityStoreVtAtom getLocalRegistrationIdFutVtAtom saveIdentityFutVtAtom storeSessionFutVtAtom
  DynFutureVtableLoaded noopRetSpec dirUpsert DirValidRead regIdFileBytes identitiesDirBytes
  evalGetLocalRegId evalPeerIdentity PollReadyU32ResultOwn PollReadyBoolResultOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (boxed16SelfTraitSpec boxed32Ptr3TraitSpec
  getLocalRegistrationIdSpec getLocalRegistrationIdPollSpec saveIdentitySpec saveIdentityPollSpec
  storeSessionSpec storeSessionPollSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps CliExtStoresSpqr)
open LibsignalBinary.Proofs.Cli.HandshakeBase (handshakeInitiateAtom
  hrm_memcpy_uninit_ok)
open LibsignalBinary.Proofs.Cli.HandshakeDrops3 (handshake_drop_glue_session_structure_hrm_ok)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (SimdCsEq simdCsEq_upd simdCsEq_step pure_eq_emp
  ptsToU64_pair_eq ofNat64_eq_zero_iff reloc_vecU8 reloc_sessionStructure)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (freeBlockNoRefundSpec_frameX16
  freeBlockNoRefundSpec_frameX30 dealloc_no_refund_in_hrm_ctx reaches_bind_framed
  reaches_forget_vecHdr24 reaches_forget_vec_data reaches_merge_uninit ofNat64_sub_one)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (SavedRegs96 split_ptsTo_word64 split_ptsTo_word128
  reaches_ptsTo_lt_pow64 reaches_blr_call relocHead_sessionStructure relocHead_speAny)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (reaches_forget_ptsTo_len reaches_forget_u64
  reaches_forget_u8 reaches_forget_boxed32Ptr3)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (readSlice_zero_leBytes128_pair
  word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16 reaches_apply_sub
  sessionStructure_peek_cap)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate0 (CliHandshakeInitLoadedCtx hsInit_ctx_hrm
  hsInit_ctx_code initBuildSessionState reaches_forget_boxed16Self
  InitiateLocals InitiateWakerSlots initiate_epilogue_350 mul24_bv_eq ss_cap_ne_neg1)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate1 (regs_eq_of_fields simdCsEq_of_cs
  reaches_pers_extract reaches_clean_ctx cliAddressOwn_as_ref neg1_add1_ne_zero_iff
  neg2_add2_ne_zero_iff neg3_add3_ne_zero_iff sepImp_mp_swap split_ptsTo_40_5x64 split_ptsTo_48_6x64
  pack_leBytes64_5 reaches_forget_poll48_5x64)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate2b (InitiateParams75c reaches_forget_keyPair
  reaches_forget_paramsStack_298 initiate_err_12d4 vt_slot_get_local_reg vt_slot_save_identity
  vt_slot_store_session)

attribute [local simp]
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dropGlueSessionStructureSpec_frameX16 dropGlueSessionStructureSpec_frameX30
  sessionStateNewSpec_frameX16 sessionStateNewSpec_frameX30
  sessionStateWithReceiverChainSpec_frameX16 sessionStateWithReceiverChainSpec_frameX30
  sessionStateWithSenderChainSpec_frameX16 sessionStateWithSenderChainSpec_frameX30
  sessionStateSetUnackPreKeyMsgSpec_frameX16 sessionStateSetUnackPreKeyMsgSpec_frameX30
  setUnackKyberPreKeyIdSpec_frameX16 setUnackKyberPreKeyIdSpec_frameX30
  setKyberCiphertextSpec_frameX16 setKyberCiphertextSpec_frameX30
  sessionRecordPromoteStateSpec_frameX16 sessionRecordPromoteStateSpec_frameX30
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16

@[local simp] private theorem readSlice_zero_leBytes64_pair (a b : BitVec 64) :
    AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := rfl
@[local simp] private theorem word64OfBytesLE_leBytes64_pair_0 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 0 = a := by simp
@[local simp] private theorem word64OfBytesLE_leBytes64_pair_8 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 8 = b := by simp
@[local simp] private theorem truncate8_zeroExtend64 (b : BitVec 8) : BitVec.truncate 8 (BitVec.zeroExtend 64 b) = b := by bv_omega
@[local simp] private theorem truncate32_zeroExtend64 (w : BitVec 32) : BitVec.truncate 32 (BitVec.zeroExtend 64 w) = w := by bv_omega
@[local simp] private theorem trunc32_0 : BitVec.truncate 32 0#64 = 0#32 := rfl
@[local simp] private theorem trunc32_1 : BitVec.truncate 32 1#64 = 1#32 := rfl
@[local simp] private theorem add_1c90_sub_50 (a : BitVec 64) : (a + 0x1c90#64) - 0x50#64 = a + 0x1c40#64 := by bv_omega
@[local simp] private theorem add_1c90_sub_30 (a : BitVec 64) : (a + 0x1c90#64) - 0x30#64 = a + 0x1c60#64 := by bv_omega

/-! ## 1. Public State Predicates & Pure Helpers -/

/-- Prefix of `InitiateParams75c` covering `spF + 0x298 .. spF + 0x460` (`456` B) plus `kpkClonePtr`,
leaving `spF + 0x460 .. spF + 0x5d8` (`376` B) carved for `SessionStructureOwn` and poll slots. -/
@[expose] def InitiateParams45a {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (spF kpkClonePtr : BitVec 64) (ourIk : IdentityKey)
    (ourIdSk : PrivateKey) (baseKp : KeyPair) (bundle : PreKeyBundleData) (selfSession : Bool) : SepProp :=
  ⌜kpkClonePtr ≠ 0#64 ∧ kpkClonePtr.toNat + 1568 ≤ 2 ^ 64⌝ ∗
  KeyPairAt (spF + 0x298#64) .full baseKp ∗ ptsToUninit (spF + 0x2d8#64) 0x28 ∗
  OptPreKeyIdAt (spF + 0x300#64) .full bundle.preKeyId ∗ ptsToUninit (spF + 0x308#64) 0x40 ∗
  IdentityKeyPairAt (spF + 0x348#64) .full ourIk ourIdSk ∗ KeyPairAt (spF + 0x388#64) .full baseKp ∗
  IdentityKeyAt (spF + 0x3c8#64) .full bundle.identityKey ∗ PublicKeyAt (spF + 0x3e8#64) .full bundle.signedPreKeyPublic ∗
  PublicKeyAt (spF + 0x408#64) .full bundle.signedPreKeyPublic ∗ ptsToU64 (spF + 0x428#64) .full kpkClonePtr ∗
  ptsToU64 (spF + 0x430#64) .full 1568#64 ∗ OptPublicKeyAt (spF + 0x438#64) .full bundle.preKeyPublic ∗
  ptsToU8 (spF + 0x459#64) .full (if selfSession then 1#8 else 0#8) ∗ ptsToUninit (spF + 0x45a#64) 6 ∗
  ptsTo kpkClonePtr .full bundle.kyberPreKeyPublicRaw ∗ m.Block kpkClonePtr 1568

/-- `ProtoSessionData` held at `spF + 0x460` right at `+0x14ac` (prior to storing registration IDs). -/
@[expose] def initPreRegSessionState (ourIk : IdentityKey) (bundle : PreKeyBundleData)
    (basePub : PublicKey) (sendKp : KeyPair) (sendRk : List (BitVec 8))
    (recvCk sendCk : ChainKey) (pqState kyberCtRaw : List (BitVec 8)) : ProtoSessionData :=
  { initBuildSessionState ourIk bundle basePub sendKp sendRk recvCk sendCk pqState kyberCtRaw 0#32 with
    remoteRegistrationId := 0#32 }

private abbrev initSd3 (ourIk : IdentityKey) (bundle : PreKeyBundleData) (basePub : PublicKey)
    (sendKp : KeyPair) (sendRk : List (BitVec 8)) (ck sendCk : ChainKey) (pqState ctBs : List (BitVec 8)) : ProtoSessionData :=
  { localIdentityPublic := ourIk.serialize, remoteIdentityPublic := bundle.identityKey.serialize
    rootKey := sendRk, aliceBaseKey := basePub.serialize, pqRatchetState := pqState
    receiverChains := [{ senderRatchetKey := bundle.signedPreKeyPublic.serialize, senderRatchetKeyPrivate := [],
                         messageKeys := [], chainKey := some (.ofChainKey ck) }]
    senderChain := some { senderRatchetKey := sendKp.publicKey.serialize,
                          senderRatchetKeyPrivate := sendKp.privateKey.bytes.toList,
                          messageKeys := [], chainKey := some (.ofChainKey sendCk) }
    pendingPreKey := none, pendingKyberPreKey := some { ciphertext := 8#8 :: ctBs, preKeyId := 0xffffffff#32 }
    sessionVersion := 4#32, previousCounter := 0#32, remoteRegistrationId := 0#32, localRegistrationId := 0#32 }

private theorem uninit_seg (a : BitVec 64) (ns : List Nat) {N : Nat}
    (hsum : listNatSum ns = N := by decide) (hb : listNatSum ns ≤ 2 ^ 64 := by decide) :
    ptsToUninit a N = UninitSegments a ns := hsum ▸ ptsToUninit_eq_segments ns a hb

private theorem cs_rfl (r : MachineRegs) : CalleeSavedPreserved r r :=
  { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl,
    x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
    d8_eq := rfl, d9_eq := rfl, d10_eq := rfl, d11_eq := rfl, d12_eq := rfl, d13_eq := rfl,
    d14_eq := rfl, d15_eq := rfl }

private theorem simd_copy {r0 r1 : MachineRegs} (h : SimdCsEq r0 r1) : SimdCsEq r0 r1 := h

private theorem frame_bounds {sp0 : BitVec 64} (hsp0 : sp0.toNat % 16 = 0) (hf_le : 7408 ≤ sp0.toNat) :
    let spF := sp0 - 7408#64
    spF.toNat % 16 = 0 ∧ (spF + 0x128#64) ≠ 0#64 ∧ (spF + 0x128#64).toNat % 8 = 0 ∧
    (spF + 0xfe0#64).toNat % 8 = 0 ∧ (spF + 0xfe0#64).toNat + 344 ≤ 2 ^ 64 ∧
    (spF + 0x1600#64).toNat % 8 = 0 ∧ (spF + 0x1600#64).toNat + 344 ≤ 2 ^ 64 ∧
    (spF + 0x1600#64).toNat + 48 ≤ 2 ^ 64 ∧ (spF + 0x1c40#64).toNat + 32 ≤ 2 ^ 64 ∧
    (spF + 0x1c60#64).toNat + 24 ≤ 2 ^ 64 := by
  dsimp only; exact ⟨by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega,
    by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega⟩

private theorem leBytes64_take4_eq_leBytes32 (w : BitVec 64) : (leBytes64 w).take 4 = leBytes32 (w.truncate 32) := by
  unfold leBytes64 leBytes32; simp only [List.take_succ_cons, List.take_zero, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext i hi; simp [BitVec.truncate_eq_setWidth]; omega)

private theorem word64_truncate32_leBytes32_append (id : BitVec 32) {rest : List (BitVec 8)} (hr : 4 ≤ rest.length) :
    (word64OfBytesLE (leBytes32 id ++ rest) 0).truncate 32 = id := by
  have hle := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := leBytes32 id ++ rest) (off := 0) (by simp [show (leBytes32 id).length = 4 from rfl]; omega)
  rw [List.drop_zero] at hle
  have ht4 := congrArg (List.take 4) hle
  have h4 : (leBytes32 id).length = 4 := rfl
  rw [leBytes64_take4_eq_leBytes32, List.take_take, show min 4 8 = 4 from rfl,
    List.take_append_of_le_length (Nat.le_of_eq h4.symm), List.take_of_length_le (Nat.le_of_eq h4)] at ht4
  simpa using congrArg (fun xs => word32OfBytesLE xs 0) ht4

private theorem split_ptsTo_1608 (spF : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 40) :
    ptsTo (spF + 0x1608#64) .full bs =
      (ptsToU64 (spF + 0x1608#64) .full (word64OfBytesLE bs 0) ∗
        ptsToU64 (spF + 0x1610#64) .full (word64OfBytesLE (bs.drop 8) 0) ∗
        ptsToU64 (spF + 0x1618#64) .full (word64OfBytesLE (bs.drop 16) 0) ∗
        ptsToU64 (spF + 0x1620#64) .full (word64OfBytesLE (bs.drop 24) 0) ∗
        ptsToU64 (spF + 0x1628#64) .full (word64OfBytesLE (bs.drop 32) 0)) := by
  simpa only [BitVec.add_assoc, BitVec.reduceAdd] using split_ptsTo_40_5x64 (spF + 0x1608#64) hl

private theorem split_ptsTo_1600_plus_8 (spF : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 40) :
    ptsTo ((spF + 0x1600#64) + 8#64) .full bs =
      (ptsToU64 (spF + 0x1608#64) .full (word64OfBytesLE bs 0) ∗
        ptsToU64 (spF + 0x1610#64) .full (word64OfBytesLE (bs.drop 8) 0) ∗
        ptsToU64 (spF + 0x1618#64) .full (word64OfBytesLE (bs.drop 16) 0) ∗
        ptsToU64 (spF + 0x1620#64) .full (word64OfBytesLE (bs.drop 24) 0) ∗
        ptsToU64 (spF + 0x1628#64) .full (word64OfBytesLE (bs.drop 32) 0)) := by
  rw [show (spF + 0x1600#64) + 8#64 = spF + 0x1608#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd]]
  exact split_ptsTo_1608 spF hl

/-! ## 2. Spatial Lenses, Frame Splits & Cleanup Helpers -/

section Private

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps}
  {sops : CliStoresSpqrOps} {abortP abortPre : SepProp}

private theorem initiateParams75c_to_45a (m : MallocngIface onExit pl) (spF kpkClonePtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair) (bundle : PreKeyBundleData) (selfS : Bool) :
    InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS =
      (InitiateParams45a m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗ ptsToUninit (spF + 0x460#64) 0x178) := by
  dsimp only [InitiateParams75c, InitiateParams45a]
  rw [ptsToUninit_add (addr := spF + 0x45a#64) (m := 6) (n := 0x178) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

private theorem merge_460_slots (spF : BitVec 64) :
    ptsToUninit (spF + 0x460#64) 0x178 =
      (ptsToUninit (spF + 0x460#64) 344 ∗ ptsToUninit (spF + 0x5b8#64) 1 ∗
        ptsToUninit (spF + 0x5b9#64) 1 ∗ ptsToUninit (spF + 0x5ba#64) 6 ∗ ptsToUninit (spF + 0x5c0#64) 24) := by
  simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
    uninit_seg (spF + 0x460#64) [344, 1, 1, 6, 24]

private theorem reaches_forget_chainKey {pc : BitVec 64} {P R : SepProp} (p : BitVec 64) (ck : ChainKey)
    {post : BitVec 64 → SepProp} (hperm : P ⊢ ChainKeyAt p .full ck ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 36 ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; dsimp only [ChainKeyAt]; simp only [sepConj_assoc]; refine Reaches.pure_left fun _ => ?_
  have hk32 : (keyToBytes32 ck.key).length = 32 := by rw [CryptoGames.HMAC.keyToBytes32.eq_1]; simp
  refine reaches_forget_ptsTo_len p 32 hk32 (by sep_frame; exact Entails.rfl)
    (reaches_forget_ptsTo_len (p + 0x20#64) 4 rfl (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl)
      (reaches_merge_uninit p 32 4 (by decide) (by sep_frame) hk))

private theorem params75c_build_keys_lens (m : MallocngIface onExit pl) (spF kpkClonePtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair) (bundle : PreKeyBundleData) (selfS : Bool) :
    InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ⊢
      (IdentityKeyAt (spF + 0x348#64) .full ourIk ∗ PublicKeyAt (spF + 0x388#64) .full baseKp.publicKey ∗
        IdentityKeyAt (spF + 0x3c8#64) .full bundle.identityKey ∗ PublicKeyAt (spF + 0x408#64) .full bundle.signedPreKeyPublic) ∗
      ((IdentityKeyAt (spF + 0x348#64) .full ourIk ∗ PublicKeyAt (spF + 0x388#64) .full baseKp.publicKey ∗
          IdentityKeyAt (spF + 0x3c8#64) .full bundle.identityKey ∗ PublicKeyAt (spF + 0x408#64) .full bundle.signedPreKeyPublic) -∗
        InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS) := by
  dsimp only [InitiateParams75c, IdentityKeyPairAt]
  refine Entails.trans ?_ (sepConj_mono_right _ (sepImp_intro (P :=
    ⌜kpkClonePtr ≠ 0#64 ∧ kpkClonePtr.toNat + 1568 ≤ 2 ^ 64⌝ ∗ KeyPairAt (spF + 0x298#64) .full baseKp ∗
    ptsToUninit (spF + 0x2d8#64) 0x28 ∗ OptPreKeyIdAt (spF + 0x300#64) .full bundle.preKeyId ∗ ptsToUninit (spF + 0x308#64) 0x40 ∗
    ⌜(spF + 0x348#64).toNat + 64 ≤ 2 ^ 64⌝ ∗ LibsignalBinary.Proofs.Protocol.DefsLayout.PrivateKeyAt ((spF + 0x348#64) + 32#64) .full ourIdSk ∗
    ⌜(spF + 0x388#64).toNat + 64 ≤ 2 ^ 64⌝ ∗ LibsignalBinary.Proofs.Protocol.DefsLayout.PrivateKeyAt ((spF + 0x388#64) + 32#64) .full baseKp.privateKey ∗
    PublicKeyAt (spF + 0x3e8#64) .full bundle.signedPreKeyPublic ∗ ptsToU64 (spF + 0x428#64) .full kpkClonePtr ∗
    ptsToU64 (spF + 0x430#64) .full 1568#64 ∗ OptPublicKeyAt (spF + 0x438#64) .full bundle.preKeyPublic ∗
    ptsToU8 (spF + 0x459#64) .full (if selfS then 1#8 else 0#8) ∗ ptsToUninit (spF + 0x45a#64) 0x17e ∗
    ptsTo kpkClonePtr .full bundle.kyberPreKeyPublicRaw ∗ m.Block kpkClonePtr 1568) ?_)) <;>
  · dsimp only [KeyPairAt]; sep_perm

private theorem params45a_unack_lens (m : MallocngIface onExit pl) (spF kpkClonePtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair) (bundle : PreKeyBundleData) (selfS : Bool) :
    InitiateParams45a m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ⊢
      (OptPreKeyIdAt (spF + 0x300#64) .full bundle.preKeyId ∗ PublicKeyAt (spF + 0x298#64) .full baseKp.publicKey) ∗
      ((OptPreKeyIdAt (spF + 0x300#64) .full bundle.preKeyId ∗ PublicKeyAt (spF + 0x298#64) .full baseKp.publicKey) -∗
        InitiateParams45a m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS) := by
  dsimp only [InitiateParams45a]
  refine Entails.trans ?_ (sepConj_mono_right _ (sepImp_intro (P :=
    ⌜kpkClonePtr ≠ 0#64 ∧ kpkClonePtr.toNat + 1568 ≤ 2 ^ 64⌝ ∗
    ⌜(spF + 0x298#64).toNat + 64 ≤ 2 ^ 64⌝ ∗ LibsignalBinary.Proofs.Protocol.DefsLayout.PrivateKeyAt ((spF + 0x298#64) + 32#64) .full baseKp.privateKey ∗
    ptsToUninit (spF + 0x2d8#64) 0x28 ∗ ptsToUninit (spF + 0x308#64) 0x40 ∗
    IdentityKeyPairAt (spF + 0x348#64) .full ourIk ourIdSk ∗ KeyPairAt (spF + 0x388#64) .full baseKp ∗
    IdentityKeyAt (spF + 0x3c8#64) .full bundle.identityKey ∗ PublicKeyAt (spF + 0x3e8#64) .full bundle.signedPreKeyPublic ∗
    PublicKeyAt (spF + 0x408#64) .full bundle.signedPreKeyPublic ∗ ptsToU64 (spF + 0x428#64) .full kpkClonePtr ∗
    ptsToU64 (spF + 0x430#64) .full 1568#64 ∗ OptPublicKeyAt (spF + 0x438#64) .full bundle.preKeyPublic ∗
    ptsToU8 (spF + 0x459#64) .full (if selfS then 1#8 else 0#8) ∗ ptsToUninit (spF + 0x45a#64) 6 ∗
    ptsTo kpkClonePtr .full bundle.kyberPreKeyPublicRaw ∗ m.Block kpkClonePtr 1568) ?_)) <;>
  · dsimp only [KeyPairAt]; sep_perm

private theorem optPreKeyIdAt_as_u32_pair (ptr : BitVec 64) (dq : Dfrac) (opt : Option (BitVec 32)) :
    OptPreKeyIdAt ptr dq opt ⊢ ∃ₛ wNone : BitVec 32,
      ptsToU32 ptr dq (match opt with | none => 0#32 | some _ => 1#32) ∗
      ptsToU32 (ptr + 4#64) dq (match opt with | none => wNone | some id => id) ∗
      ((ptsToU32 ptr dq (match opt with | none => 0#32 | some _ => 1#32) ∗
          ptsToU32 (ptr + 4#64) dq (match opt with | none => wNone | some id => id)) -∗
        OptPreKeyIdAt ptr dq opt) := by
  cases opt with
  | none =>
    dsimp only [OptPreKeyIdAt]; refine sepExists_elim fun tail4 => pure_sepConj_elim_left fun ⟨hbnd, hl4⟩ => ?_
    have hw4 : leBytes32 (word32OfBytesLE tail4 0) = tail4 := by
      simpa only [List.drop_zero, List.take_of_length_le (Nat.le_of_eq hl4)] using
        AtomSep.Pure.leBytes32_word32OfBytesLE (xs := tail4) (off := 0) (by omega)
    refine Entails.trans ?_ (sepExists_intro _ (word32OfBytesLE tail4 0))
    dsimp only [ptsToU32]; rw [hw4, ← sepConj_assoc]
    refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) (sepConj_mono_right _ (sepImp_intro ?_))
    rw [emp_sepConj]; refine Entails.trans ?_ (sepExists_intro _ tail4)
    rw [pure_eq_emp ⟨hbnd, hl4⟩, emp_sepConj]; exact Entails.rfl
  | some id =>
    dsimp only [OptPreKeyIdAt]; refine pure_sepConj_elim_left fun hbnd => ?_
    refine Entails.trans ?_ (sepExists_intro _ 0#32); rw [← sepConj_assoc]
    refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) (sepConj_mono_right _ (sepImp_intro ?_))
    rw [emp_sepConj, pure_eq_emp hbnd, emp_sepConj]; exact Entails.rfl

private theorem preKeyBundleOwn_ids_reg_ik_lens (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (b : PreKeyBundleData) :
    PreKeyBundleOwn block ptr dq b ⊢
      ⌜ptr.toNat + 192 ≤ 2 ^ 64⌝ ∗
      (ptsToU32 (ptr + 0x38#64) dq b.signedPreKeyId ∗ ptsToU32 (ptr + 0x68#64) dq b.kyberPreKeyId ∗
        IdentityKeyAt (ptr + 0x78#64) dq b.identityKey ∗ ptsToU32 (ptr + 0x98#64) dq b.registrationId) ∗
      ((ptsToU32 (ptr + 0x38#64) dq b.signedPreKeyId ∗ ptsToU32 (ptr + 0x68#64) dq b.kyberPreKeyId ∗
          IdentityKeyAt (ptr + 0x78#64) dq b.identityKey ∗ ptsToU32 (ptr + 0x98#64) dq b.registrationId) -∗
        PreKeyBundleOwn block ptr dq b) := by
  unfold PreKeyBundleOwn
  refine sepExists_elim fun p1 => sepExists_elim fun p2 => sepExists_elim fun p3 => pure_sepConj_elim_left fun ⟨hbnd, hl1, hl2, hl3⟩ => ?_
  rw [pure_eq_emp hbnd, emp_sepConj]
  let Borrow := ptsToU32 (ptr + 0x38#64) dq b.signedPreKeyId ∗ ptsToU32 (ptr + 0x68#64) dq b.kyberPreKeyId ∗
    IdentityKeyAt (ptr + 0x78#64) dq b.identityKey ∗ ptsToU32 (ptr + 0x98#64) dq b.registrationId
  refine Entails.trans (by dsimp only [Borrow]; sep_frame; exact Entails.rfl : _ ⊢ Borrow ∗ _)
    (sepConj_mono_right Borrow (sepImp_intro ?_))
  refine Entails.trans ?_ (sepExists_intro _ p1); refine Entails.trans ?_ (sepExists_intro _ p2)
  refine Entails.trans ?_ (sepExists_intro _ p3); rw [pure_eq_emp ⟨hbnd, hl1, hl2, hl3⟩, emp_sepConj]; sep_perm

private theorem sessionStructure_set_regs_460_lens (block : BitVec 64 → Nat → SepProp)
    (spF : BitVec 64) (sd : ProtoSessionData) (remReg locReg : BitVec 32) :
    SessionStructureOwn block (spF + 0x460#64) .full sd ⊢
      ⌜(spF + 0x460#64).toNat + 344 ≤ 2 ^ 64⌝ ∗
      (ptsToU32 (spF + 0x5b0#64) .full sd.remoteRegistrationId ∗ ptsToU32 (spF + 0x5b4#64) .full sd.localRegistrationId) ∗
      ((ptsToU32 (spF + 0x5b0#64) .full remReg ∗ ptsToU32 (spF + 0x5b4#64) .full locReg) -∗
        SessionStructureOwn block (spF + 0x460#64) .full { sd with remoteRegistrationId := remReg, localRegistrationId := locReg }) := by
  dsimp only [SessionStructureOwn]; refine pure_sepConj_elim_left fun hbnd => ?_
  rw [pure_eq_emp hbnd, emp_sepConj, show (spF + 0x460#64) + 0x150#64 = spF + 0x5b0#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd],
    show (spF + 0x460#64) + 0x154#64 = spF + 0x5b4#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd]]
  let Borrow := ptsToU32 (spF + 0x5b0#64) .full sd.remoteRegistrationId ∗ ptsToU32 (spF + 0x5b4#64) .full sd.localRegistrationId
  refine Entails.trans (by dsimp only [Borrow]; sep_frame; exact Entails.rfl : _ ⊢ Borrow ∗ _)
    (sepConj_mono_right Borrow (sepImp_intro ?_)); rw [emp_sepConj]; sep_perm

private theorem save_id_slots_eq (pl : LinkPlacement) (spF remotePtr localPtr idPtr bundlePtr : BitVec 64) :
    (ptsTo (spF + 0xd0#64) .full (leBytes64 remotePtr ++ leBytes64 localPtr) ∗
      ptsTo (spF + 0xf0#64) .full (leBytes64 idPtr ++ leBytes64 (pl.atomAddr identityStoreVtAtom.id)) ∗
      ptsTo (spF + 0x100#64) .full (leBytes64 bundlePtr ++ leBytes64 0#64) ∗
      ptsTo (spF + 0x118#64) .full (leBytes64 (spF + 0x1c7f#64) ++ leBytes64 (bundlePtr + 0x78#64))) =
    (ptsToU64 (spF + 0xd0#64) .full remotePtr ∗ ptsToU64 (spF + 0xd8#64) .full localPtr ∗
      ptsToU64 (spF + 0xf0#64) .full idPtr ∗
      ptsTo (spF + 0xf8#64) .full (leBytes64 (pl.atomAddr identityStoreVtAtom.id) ++ leBytes64 bundlePtr) ∗
      ptsToU64 (spF + 0x108#64) .full 0#64 ∗ ptsToU64 (spF + 0x118#64) .full (spF + 0x1c7f#64) ∗
      ptsToU64 (spF + 0x120#64) .full (bundlePtr + 0x78#64)) := by
  rw [← ptsToU64_pair_eq (spF + 0xd0#64), ← ptsToU64_pair_eq (spF + 0xf0#64), ← ptsToU64_pair_eq (spF + 0x100#64),
    ← ptsToU64_pair_eq (spF + 0x118#64), ← ptsToU64_pair_eq (spF + 0xf8#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

private theorem pack_spe_err_wand {TailF Out : SepProp} (sretPtr wSpe : BitVec 64) {bs40 : List (BitVec 8)}
    (hl40 : bs40.length = 40) {pa sa : Nat}
    (herr_out : PollReadyUnitResultOwn m.Block sretPtr false ∗ m.Heap pa sa ∗ TailF ⊢ Out) :
    (ptsToU64 sretPtr .full wSpe ∗
      ptsTo (sretPtr + 8#64) .full (leBytes64 (word64OfBytesLE bs40 0) ++ leBytes64 (word64OfBytesLE (bs40.drop 8) 0) ++
        leBytes64 (word64OfBytesLE (bs40.drop 16) 0) ++ leBytes64 (word64OfBytesLE (bs40.drop 24) 0) ++
        leBytes64 (word64OfBytesLE (bs40.drop 32) 0))) ∗ m.Heap pa sa ∗
      (((ptsToU64 sretPtr .full wSpe ∗ ptsTo (sretPtr + 8#64) .full bs40) -∗ SignalProtocolErrorAnyOwn m.Block sretPtr .full) ∗ TailF) ⊢ Out := by
  rw [pack_leBytes64_5 hl40]
  refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left (m.Heap pa sa ∗ TailF)
    (sepImp_mp_swap (ptsToU64 sretPtr .full wSpe ∗ ptsTo (sretPtr + 8#64) .full bs40) (SignalProtocolErrorAnyOwn m.Block sretPtr .full))) ?_)
  refine Entails.trans ?_ herr_out
  dsimp only [PollReadyUnitResultOwn]; simp only [Bool.false_eq_true, ↓reduceIte]; sep_perm

local macro "opt_drop_proof" rb:ident "," dropFn:ident "," rem:ident "," Frame:ident ","
    hctx:ident "," hdrop:ident "," hsp:ident "," hx8:ident "," hpre:ident "," hcont:ident "," nextOff:term : tactic =>
  `(tactic| (
    have hcode := hsInit_ctx_code $hctx; have _ := hcode; refine Reaches.mono_pre $hpre ?_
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
        (nextPc := pl.atomAddr handshakeInitiateAtom.id + $nextOff) $hdrop $hsp rfl (Nat.zero_le $rem)
        (by dsimp only [noopRetSpec]; rw [show rC.sp = MachineRegs.sp $rb from rfl, emp_sepConj]; sep_perm)
        fun rb' hcs => Reaches.mono_pre (by dsimp only [noopRetSpec]; rw [show rC.sp = MachineRegs.sp $rb from rfl, emp_sepConj]; sep_perm)
          ($hcont rb' (CalleeSavedPreserved.trans hcsC hcs)) }))

private theorem reaches_opt_drop_1608 {P Frame : SepProp} {rb : MachineRegs} {dropFn : BitVec 64} {rem : Nat}
    {post : BitVec 64 → SepProp} (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) (hdrop : AbiCallOk onExit dropFn ctx noopRetSpec)
    (hsp : rb.sp.toNat % 16 = 0) (hx8 : rb.x8 = dropFn) (hpre : P ⊢ ctx ∗ regsOwn rb ∗ StackBelow rb.sp rem ∗ Frame)
    (hcont : ∀ rb', CalleeSavedPreserved rb rb' → Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x1614#64) (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp rem ∗ Frame) post) :
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x1608#64) P post := by
  opt_drop_proof rb, dropFn, rem, Frame, hctx, hdrop, hsp, hx8, hpre, hcont, 0x1614#64

private theorem reaches_opt_drop_1708 {P Frame : SepProp} {rb : MachineRegs} {dropFn : BitVec 64} {rem : Nat}
    {post : BitVec 64 → SepProp} (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) (hdrop : AbiCallOk onExit dropFn ctx noopRetSpec)
    (hsp : rb.sp.toNat % 16 = 0) (hx8 : rb.x8 = dropFn) (hpre : P ⊢ ctx ∗ regsOwn rb ∗ StackBelow rb.sp rem ∗ Frame)
    (hcont : ∀ rb', CalleeSavedPreserved rb rb' → Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x1714#64) (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp rem ∗ Frame) post) :
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x1708#64) P post := by
  opt_drop_proof rb, dropFn, rem, Frame, hctx, hdrop, hsp, hx8, hpre, hcont, 0x1714#64

private theorem reaches_opt_drop_17e4 {P Frame : SepProp} {rb : MachineRegs} {dropFn : BitVec 64} {rem : Nat}
    {post : BitVec 64 → SepProp} (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) (hdrop : AbiCallOk onExit dropFn ctx noopRetSpec)
    (hsp : rb.sp.toNat % 16 = 0) (hx8 : rb.x8 = dropFn) (hpre : P ⊢ ctx ∗ regsOwn rb ∗ StackBelow rb.sp rem ∗ Frame)
    (hcont : ∀ rb', CalleeSavedPreserved rb rb' → Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x17f0#64) (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp rem ∗ Frame) post) :
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x17e4#64) P post := by
  opt_drop_proof rb, dropFn, rem, Frame, hctx, hdrop, hsp, hx8, hpre, hcont, 0x17f0#64

private theorem reaches_reset_5c0_2x8 {pc : BitVec 64} {P R : SepProp} (spF : BitVec 64) {v0 v1 : BitVec 64}
    {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (ptsToU64 (spF + 0x5c0#64) .full v0 ∗ ptsToU64 (spF + 0x5c8#64) .full v1 ∗ ptsToUninit (spF + 0x5d0#64) 8) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit (spF + 0x5c0#64) 24 ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm (reaches_forget_u64 (spF + 0x5c0#64) v0 (by sep_frame; exact Entails.rfl)
    (reaches_forget_u64 (spF + 0x5c8#64) v1 (by sep_frame; exact Entails.rfl) ?_))
  have hm := uninit_seg (spF + 0x5c0#64) [8, 8, 8] (N := 24)
  exact Reaches.mono_pre (by rw [hm]; dsimp only [UninitSegments]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm) hk

private theorem reaches_reset_5c0_3x8 {pc : BitVec 64} {P R : SepProp} (spF : BitVec 64) {v0 v1 v2 : BitVec 64}
    {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (ptsToU64 (spF + 0x5c0#64) .full v0 ∗ ptsToU64 (spF + 0x5c8#64) .full v1 ∗ ptsToU64 (spF + 0x5d0#64) .full v2) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit (spF + 0x5c0#64) 24 ∗ R) post) : Reaches onExit pc P post :=
  Reaches.mono_pre hperm (reaches_forget_u64 (spF + 0x5d0#64) v2 (by sep_frame; exact Entails.rfl)
    (reaches_reset_5c0_2x8 spF (by sep_frame) hk))

private theorem reaches_reset_5f0_poll48 {pc : BitVec 64} {P R : SepProp} (spF : BitVec 64) {w0 : BitVec 64}
    {bs : List (BitVec 8)} (hl40 : bs.length = 40) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (ptsToUninit (spF + 0x5f0#64) 0x1010 ∗
      (ptsToU64 (spF + 0x1600#64) .full w0 ∗ ptsToU64 (spF + 0x1608#64) .full (word64OfBytesLE bs 0) ∗
        ptsToU64 (spF + 0x1610#64) .full (word64OfBytesLE (bs.drop 8) 0) ∗ ptsToU64 (spF + 0x1618#64) .full (word64OfBytesLE (bs.drop 16) 0) ∗
        ptsToU64 (spF + 0x1620#64) .full (word64OfBytesLE (bs.drop 24) 0) ∗ ptsToU64 (spF + 0x1628#64) .full (word64OfBytesLE (bs.drop 32) 0)) ∗
      ptsToUninit (spF + 0x1630#64) 0x660) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm (reaches_forget_poll48_5x64 (spF + 0x1600#64) hl40
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_)
  have hm := uninit_seg (spF + 0x5f0#64) [0x1010, 48, 0x660] (N := 0x16a0)
  exact Reaches.mono_pre (by rw [hm]; dsimp only [UninitSegments]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm) hk

/-! ## 3. Sub-Step 4a (`+0x12e8..+0x14ac`): Build Initial `SessionState`, Relocate, Skip `log!`, Set Unack -/

set_option maxHeartbeats 400000 in
private theorem initiate_build_133c_to_1364 {Keep : SepProp} {rb0 rM : MachineRegs} {rem pa6b sa6b : Nat}
    {post : BitVec 64 → SepProp} (sretPtr ctPtr ctLen : BitVec 64) (ctBs sendRk pqState : List (BitVec 8))
    (ourIk : IdentityKey) (basePub : PublicKey) (sendKp : KeyPair) (bundle : PreKeyBundleData)
    (ck sendCk : ChainKey) (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 48 + m.freeStackNeed + pops.callStack ≤ rem) (hsrk32 : sendRk.length = 32)
    (hpa6b : pops.callPhys ≤ pa6b) (hsa6b : pops.callSlots ≤ sa6b)
    (hsp : rM.sp = rb0.sp - 7408#64) (hx19 : rM.x19 = sretPtr) (hx22 : rM.x22 = (rb0.sp - 7408#64) + 0x1600#64)
    (hx29 : rM.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 rM)
    (hok : ∀ pa7 sa7 (r10 : MachineRegs), let spF := rb0.sp - 7408#64
      pa6b - pops.callPhys ≤ pa7 → sa6b - pops.callSlots ≤ sa7 → r10.sp = spF → r10.x19 = sretPtr →
      r10.x22 = spF + 0x1600#64 → r10.x29 = spF + 0x1c90#64 → SimdCsEq rb0 r10 →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x1364#64)
        (ctx ∗ regsOwn r10 ∗ StackBelow spF rem ∗ ptsToUninit spF 0x80 ∗ ptsToUninit (spF + 0x5f0#64) 0x1010 ∗
          SessionStructureOwn m.Block (spF + 0x1600#64) .full (initSd3 ourIk bundle basePub sendKp sendRk ck sendCk pqState ctBs) ∗
          ptsToUninit (spF + 0x1758#64) 0x538 ∗ m.Heap pa7 sa7 ∗ Keep) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x133c#64)
      (ctx ∗ regsOwn rM ∗ StackBelow spF rem ∗ ptsToUninit spF 0x60 ∗
        ptsToU64 (spF + 0x60#64) .full ctPtr ∗ ptsToU64 (spF + 0x68#64) .full ctLen ∗
        ptsToU64 (spF + 0x70#64) .full (spF + 0x408#64) ∗ ptsToU64 (spF + 0x78#64) .full (spF + 0x3c8#64) ∗
        BoxSliceRegsOwn m.Block ctPtr ctLen (8#8 :: ctBs) ∗ ptsToUninit (spF + 0x5f0#64) 0x2e0 ∗
        ChainKeyAt (spF + 0x8d0#64) .full ck ∗ ptsToUninit (spF + 0x8f4#64) 0x2c ∗
        ChainKeyAt (spF + 0x920#64) .full sendCk ∗ ptsToUninit (spF + 0x944#64) 0x7c ∗
        KeyPairAt (spF + 0x9c0#64) .full sendKp ∗ ptsToUninit (spF + 0xa00#64) 0x5e0 ∗
        SessionStructureOwn m.Block (spF + 0xfe0#64) .full
          { protoSessionNew 4#8 ourIk bundle.identityKey sendRk basePub pqState with
            receiverChains := [{ senderRatchetKey := bundle.signedPreKeyPublic.serialize, senderRatchetKeyPrivate := [],
                                 messageKeys := [], chainKey := some (.ofChainKey ck) }] } ∗
        ptsToUninit (spF + 0x1138#64) 0x4c8 ∗ ptsToUninit (spF + 0x1600#64) 344 ∗ ptsToUninit (spF + 0x1758#64) 0x4e8 ∗
        ptsTo (spF + 0x1c40#64) .full sendRk ∗ ptsToUninit (spF + 0x1c60#64) 24 ∗ ptsToUninit (spF + 0x1c78#64) 24 ∗
        m.Heap pa6b sa6b ∗ Keep) post := by
  have hcode := hsInit_ctx_code hctx; have hv3 := hpl.no_veneers handshakeInitiateAtom.id 0x1350
  have hv4 := hpl.no_veneers handshakeInitiateAtom.id 0x1360
  have ⟨_, _, _, _, _, h1600_al, h1600_344, _, _, _⟩ := frame_bounds hsp0 hf_le
  have _ := hcode; have _ := hsp0; have _ := hf_le; have _ := hrem
  have _ := hpa6b; have _ := hsa6b; have _ := hv3; have _ := hv4; have _ := h1600_al; have _ := h1600_344; dsimp only
  rw [regs_eq_of_fields rM { rM with
      sp := rb0.sp - 7408#64, x19 := sretPtr, x22 := (rb0.sp - 7408#64) + 0x1600#64,
      x29 := (rb0.sp - 7408#64) + 0x1c90#64 } (h19 := hx19) (h22 := hx22) (h29 := hx29) (hsp := hsp)]
  sym_steps to 0x1350
  sym_call (hproto.session_state_with_send_ok ((rb0.sp - 7408#64) + 0x1600#64) ((rb0.sp - 7408#64) + 0xfe0#64)
    ((rb0.sp - 7408#64) + 0x9c0#64) ((rb0.sp - 7408#64) + 0x920#64) .full .full
    { protoSessionNew 4#8 ourIk bundle.identityKey sendRk basePub pqState with
      receiverChains := [{ senderRatchetKey := bundle.signedPreKeyPublic.serialize, senderRatchetKeyPrivate := [],
                           messageKeys := [], chainKey := some (.ofChainKey ck) }] } sendKp sendCk pa6b sa6b)
  have hcs3 := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨pa7, sa7, hpa7, hsa7⟩
  have h60_pair : (ptsToU64 ((rb0.sp - 7408#64) + 0x60#64) .full ctPtr ∗ ptsToU64 ((rb0.sp - 7408#64) + 0x68#64) .full ctLen) =
      ptsTo ((rb0.sp - 7408#64) + 0x60#64) .full (leBytes64 ctPtr ++ leBytes64 ctLen) := by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using ptsToU64_pair_eq ((rb0.sp - 7408#64) + 0x60#64) ctPtr ctLen
  sep_rw [Entails.of_eq h60_pair]; sym_steps to 0x1360
  sym_call (hproto.session_state_set_kyber_ct_ok ((rb0.sp - 7408#64) + 0x1600#64)
    { (protoSessionNew 4#8 ourIk bundle.identityKey sendRk basePub pqState) with
      receiverChains := [{ senderRatchetKey := bundle.signedPreKeyPublic.serialize, senderRatchetKeyPrivate := [],
                           messageKeys := [], chainKey := some (.ofChainKey ck) }]
      senderChain := some { senderRatchetKey := sendKp.publicKey.serialize,
                            senderRatchetKeyPrivate := sendKp.privateKey.bytes.toList,
                            messageKeys := [], chainKey := some (.ofChainKey sendCk) } } (8#8 :: ctBs) pa7 sa7)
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
  exact Reaches.mono_pre (by rw [hm_top, hm_mid, hm_bot]; dsimp only [UninitSegments, protoSessionNew, initSd3]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
    (hok pa7 sa7 r10 hpa7 hsa7 rfl rfl rfl rfl (simdCsEq_of_cs (simdCsEq_of_cs hsimd hcs3) hcs4))

set_option maxHeartbeats 400000 in
private theorem initiate_build_state_12e8_to_1364 {Keep : SepProp} {rb0 r9 : MachineRegs} {rem pa6 sa6 : Nat}
    {post : BitVec 64 → SepProp} (sretPtr ctPtr ctLen : BitVec 64) (ctBs sendRk pqState : List (BitVec 8))
    (ourIk : IdentityKey) (basePub : PublicKey) (sendKp : KeyPair) (bundle : PreKeyBundleData)
    (ck sendCk : ChainKey) (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 48 + m.freeStackNeed + pops.callStack ≤ rem) (hsrk32 : sendRk.length = 32)
    (hpa6 : 3 * pops.callPhys ≤ pa6) (hsa6 : 3 * pops.callSlots ≤ sa6)
    (hsp : r9.sp = rb0.sp - 7408#64) (hx19 : r9.x19 = sretPtr)
    (hx20 : r9.x20 = (rb0.sp - 7408#64) + 0x348#64) (hx21 : r9.x21 = (rb0.sp - 7408#64) + 0x388#64)
    (hx24 : r9.x24 = (rb0.sp - 7408#64) + 0x1c40#64) (hx29 : r9.x29 = (rb0.sp - 7408#64) + 0x1c90#64)
    (hsimd : SimdCsEq rb0 r9)
    (hok : ∀ pa7 sa7 (r10 : MachineRegs), let spF := rb0.sp - 7408#64
      pa6 - 3 * pops.callPhys ≤ pa7 → sa6 - 3 * pops.callSlots ≤ sa7 → r10.sp = spF → r10.x19 = sretPtr →
      r10.x22 = spF + 0x1600#64 → r10.x29 = spF + 0x1c90#64 → SimdCsEq rb0 r10 →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x1364#64)
        (ctx ∗ regsOwn r10 ∗ StackBelow spF rem ∗ ptsToUninit spF 0x80 ∗
          IdentityKeyAt (spF + 0x348#64) .full ourIk ∗ PublicKeyAt (spF + 0x388#64) .full basePub ∗
          IdentityKeyAt (spF + 0x3c8#64) .full bundle.identityKey ∗
          PublicKeyAt (spF + 0x408#64) .full bundle.signedPreKeyPublic ∗ ptsToUninit (spF + 0x5f0#64) 0x1010 ∗
          SessionStructureOwn m.Block (spF + 0x1600#64) .full (initSd3 ourIk bundle basePub sendKp sendRk ck sendCk pqState ctBs) ∗
          ptsToUninit (spF + 0x1758#64) 0x538 ∗ m.Heap pa7 sa7 ∗ Keep) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x12e8#64)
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
  have hcode := hsInit_ctx_code hctx; have hv1 := hpl.no_veneers handshakeInitiateAtom.id 0x1320
  have hv2 := hpl.no_veneers handshakeInitiateAtom.id 0x1338
  have ⟨_, _, _, hfe0_al, hfe0_344, h1600_al, h1600_344, _, h1c40_32, h1c60_24⟩ := frame_bounds hsp0 hf_le
  have hc40 : ptsToUninit ((rb0.sp - 7408#64) + 0x1000#64) 0xc40 =
      (ptsToUninit ((rb0.sp - 7408#64) + 0x1000#64) 312 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1138#64) 0x4c8 ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x1600#64) 344 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1758#64) 0x4e8) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using uninit_seg ((rb0.sp - 7408#64) + 0x1000#64) [312, 0x4c8, 344, 0x4e8]
  have h1c60 : ptsToUninit ((rb0.sp - 7408#64) + 0x1c60#64) 0x30 =
      (ptsToUninit ((rb0.sp - 7408#64) + 0x1c60#64) 8 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1c68#64) 16 ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x1c78#64) 24) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using uninit_seg ((rb0.sp - 7408#64) + 0x1c60#64) [8, 16, 24]
  have _ := hcode; have _ := hsp0; have _ := hf_le; have _ := hrem; have _ := hv1; have _ := hv2
  have _ := h1c40_32; have _ := h1600_al; have _ := h1600_344; have _ := hfe0_al; have _ := hfe0_344
  dsimp only; sep_rw [Entails.of_eq hc40]; sep_rw [Entails.of_eq h1c60]
  refine reaches_apply_sub (reloc_vecU8 m.Block .full pqState ((rb0.sp - 7408#64) + 0xfe8#64)
    ((rb0.sp - 7408#64) + 0x1c60#64) h1c60_24) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨bsPq, hlPq⟩
  have hsplit24 : ∀ (a : BitVec 64), ptsTo a .full bsPq =
      (ptsToU64 a .full (word64OfBytesLE bsPq 0) ∗ ptsToU128 (a + 8#64) .full (word128OfBytesLE (bsPq.drop 8) 0)) := fun a => by
    rw [split_ptsTo_word64 a (n := 16) hlPq, split_ptsTo_word128 (a + 8#64) (n := 0) (by simp [hlPq]),
      show (bsPq.drop 8).drop 16 = [] by apply List.eq_nil_of_length_eq_zero; simp [hlPq], AtomSep.ptsTo_nil, sepConj_emp]
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using hsplit24 ((rb0.sp - 7408#64) + 0xfe8#64))]
  rw [regs_eq_of_fields r9
    { r9 with
        sp := rb0.sp - 7408#64, x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x348#64,
        x21 := (rb0.sp - 7408#64) + 0x388#64, x24 := (rb0.sp - 7408#64) + 0x1c40#64,
        x29 := (rb0.sp - 7408#64) + 0x1c90#64 } (h19 := hx19) (h20 := hx20) (h21 := hx21) (h24 := hx24) (h29 := hx29) (hsp := hsp)]
  sym_steps to 0x1320
  have hpq_dst : (ptsTo ((rb0.sp - 7408#64) + 0x1c60#64) .full (leBytes64 (word64OfBytesLE bsPq 0)) ∗
      ptsTo ((rb0.sp - 7408#64) + 0x1c68#64) .full (leBytes128 (word128OfBytesLE (bsPq.drop 8) 0)) ∗
      (ptsTo ((rb0.sp - 7408#64) + 0x1c60#64) .full bsPq -∗ RustVecU8Own m.Block ((rb0.sp - 7408#64) + 0x1c60#64) .full pqState)) ⊢
      RustVecU8Own m.Block ((rb0.sp - 7408#64) + 0x1c60#64) .full pqState := by
    have hjoin := hsplit24 ((rb0.sp - 7408#64) + 0x1c60#64)
    dsimp only [ptsToU64, ptsToU128] at hjoin; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hjoin
    rw [← sepConj_assoc, ← hjoin]; exact sepImp_mp_swap _ _
  refine reaches_apply_sub hpq_dst (by sep_frame; exact Entails.rfl) ?_
  have hpa_c1 : pops.callPhys ≤ pa6 := by omega
  have hsa_c1 : pops.callSlots ≤ sa6 := by omega
  have _ := hpa_c1; have _ := hsa_c1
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
  have hpa_c2 : pops.callPhys ≤ pa6a := by omega
  have hsa_c2 : pops.callSlots ≤ sa6a := by omega
  have hrc_len : (protoSessionNew 4#8 ourIk bundle.identityKey sendRk basePub pqState).receiverChains.length ≤ 5 := Nat.zero_le 5
  have _ := hpa_c2; have _ := hsa_c2; have _ := hrc_len; sym_steps to 0x1338
  sym_call (hproto.session_state_with_recv_ok ((rb0.sp - 7408#64) + 0xfe0#64) ((rb0.sp - 7408#64) + 0x1600#64)
    ((rb0.sp - 7408#64) + 0x408#64) ((rb0.sp - 7408#64) + 0x8d0#64) .full .full
    (protoSessionNew 4#8 ourIk bundle.identityKey sendRk basePub pqState) bundle.signedPreKeyPublic ck pa6a sa6a)
  have hcs2 := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨pa6b, sa6b, hpa6b, hsa6b⟩; sym_bind_regs rM
  refine Reaches.mono_pre (by dsimp only [protoSessionNew, List.length_nil, Nat.zero_sub, List.nil_append, List.drop]; sep_frame; exact Entails.rfl)
    (initiate_build_133c_to_1364 (rb0 := rb0) (rM := rM) (rem := rem) (pa6b := pa6b) (sa6b := sa6b)
      sretPtr ctPtr ctLen ctBs sendRk pqState ourIk basePub sendKp bundle ck sendCk
      hpl hctx hproto hsp0 hf_le hrem hsrk32 (by omega) (by omega) rfl rfl rfl rfl
      (simdCsEq_of_cs (simdCsEq_of_cs hsimd hcs1) hcs2)
      fun pa7 sa7 r10 hpa7 hsa7 hsp10 h19_10 h22_10 h29_10 hsimd10 =>
        Reaches.mono_pre (by sep_perm) (hok pa7 sa7 r10 (by omega) (by omega) hsp10 h19_10 h22_10 h29_10 hsimd10))

private theorem pack_reloc_sd3 {block : BitVec 64 → Nat → SepProp} (spF : BitVec 64) (w0 : BitVec 64)
    (bs336 : List (BitVec 8)) (hl336 : bs336.length = 336) (sd : ProtoSessionData) :
    (ptsTo (spF + 0x460#64) .full (leBytes64 w0) ∗ ptsTo (spF + 0x468#64) .full (leBytes64 (word64OfBytesLE (bs336.take 48) 0)) ∗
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
  have hb_all := (ptsTo_append (addr := spF + 0x468#64) (dq := .full) (bs1 := bs336.take 48) (bs2 := bs336.drop 48) (by simp [hl336])).symm
  rw [List.take_append_drop 48 bs336, show BitVec.ofNat 64 (bs336.take 48).length = 48#64 by simp [hl48]] at hb_all
  dsimp only [ptsToU64] at hb48 ⊢; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hb48 hb_all ⊢
  have hhead : (ptsTo (spF + 0x460#64) .full (leBytes64 w0) ∗ ptsTo (spF + 0x468#64) .full (leBytes64 (word64OfBytesLE (bs336.take 48) 0)) ∗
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
    (hk : Reaches onExit pc (ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗ R) post) : Reaches onExit pc P post := by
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
  exact Reaches.mono_pre (by rw [hm_5f0]; dsimp only [UninitSegments]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm) hk

set_option maxHeartbeats 400000 in
private theorem initiate_logskip_13ac_to_1478 {Keep : SepProp} {rb0 rK : MachineRegs} {rem : Nat}
    {post : BitVec 64 → SepProp} (sretPtr w0 : BitVec 64) (bs336 : List (BitVec 8)) (hl336 : bs336.length = 336)
    (sd : ProtoSessionData) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hsp : rK.sp = rb0.sp - 7408#64) (hx19 : rK.x19 = sretPtr) (hx20 : rK.x20 = w0)
    (hx21 : rK.x21 = word64OfBytesLE ((bs336.take 48).drop 40) 0) (hx22 : rK.x22 = (rb0.sp - 7408#64) + 0x80#64)
    (hx24 : rK.x24 = word64OfBytesLE ((bs336.take 48).drop 32) 0) (hx25 : rK.x25 = word64OfBytesLE ((bs336.take 48).drop 16) 0)
    (hx26 : rK.x26 = word64OfBytesLE (bs336.take 48) 0) (hx27 : rK.x27 = word64OfBytesLE ((bs336.take 48).drop 8) 0)
    (hx28 : rK.x28 = word64OfBytesLE ((bs336.take 48).drop 24) 0) (hx29 : rK.x29 = (rb0.sp - 7408#64) + 0x1c90#64)
    (hsimd : SimdCsEq rb0 rK)
    (hok : ∀ (rM : MachineRegs), let spF := rb0.sp - 7408#64
      rM.sp = spF → rM.x19 = sretPtr → rM.x20 = spF + 0x460#64 → rM.x22 = spF + 0x80#64 → rM.x29 = spF + 0x1c90#64 → SimdCsEq rb0 rM →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x1478#64)
        (ctx ∗ regsOwn rM ∗ StackBelow spF rem ∗ SessionStructureOwn m.Block (spF + 0x460#64) .full sd ∗
          ptsToUninit (spF + 0x5b8#64) 1 ∗ ptsToU8 (spF + 0x5b9#64) .full 1#8 ∗ ptsToUninit (spF + 0x5ba#64) 6 ∗
          ptsToUninit (spF + 0x5c0#64) 24 ∗ ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗ Keep) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x13ac#64)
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
  have hcode := hsInit_ctx_code hctx; have hl288 : (bs336.drop 48).length = 288 := by simp [hl336]
  have _ := hcode; have _ := hsp0; have _ := hf_le; dsimp only
  rw [regs_eq_of_fields rK
    { rK with
        sp := rb0.sp - 7408#64, x19 := sretPtr, x20 := w0, x21 := word64OfBytesLE ((bs336.take 48).drop 40) 0,
        x22 := (rb0.sp - 7408#64) + 0x80#64, x24 := word64OfBytesLE ((bs336.take 48).drop 32) 0,
        x25 := word64OfBytesLE ((bs336.take 48).drop 16) 0, x26 := word64OfBytesLE (bs336.take 48) 0,
        x27 := word64OfBytesLE ((bs336.take 48).drop 8) 0, x28 := word64OfBytesLE ((bs336.take 48).drop 24) 0,
        x29 := (rb0.sp - 7408#64) + 0x1c90#64 }
    (h19 := hx19) (h20 := hx20) (h21 := hx21) (h22 := hx22) (h24 := hx24)
    (h25 := hx25) (h26 := hx26) (h27 := hx27) (h28 := hx28) (h29 := hx29) (hsp := hsp)]
  refine reaches_pers_extract hproto.maxLogOff ?_; dsimp only [MaxLogOffCtx]
  refine reaches_ptsTo_lt_pow64 (ptr := pl.symAddr maxLogLevelFilterSym) (bs := leBytes64 0#64)
    (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) fun hlog_va => ?_
  dsimp only [maxLogLevelFilterSym] at hlog_va ⊢; sym_steps to 0x1478
  (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_bind_regs rM
  refine reaches_apply_sub (pack_reloc_sd3 (rb0.sp - 7408#64) w0 bs336 hl336 sd) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_reloc_scratch (rb0.sp - 7408#64) hl288 (by sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre (by dsimp only [ptsToU8]; sep_perm) (hok rM rfl rfl rfl rfl rfl hsimd)

set_option maxHeartbeats 400000 in
set_option maxRecDepth 2000 in
private theorem initiate_reloc_1364_to_1478 {Keep : SepProp} {rb0 r10 : MachineRegs} {rem : Nat}
    {post : BitVec 64 → SepProp} (sretPtr : BitVec 64) (sd : ProtoSessionData)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat) (hrem : 0 ≤ rem)
    (hsp : r10.sp = rb0.sp - 7408#64) (hx19 : r10.x19 = sretPtr) (hx22 : r10.x22 = (rb0.sp - 7408#64) + 0x1600#64)
    (hx29 : r10.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 r10)
    (hok : ∀ (rM : MachineRegs), let spF := rb0.sp - 7408#64
      rM.sp = spF → rM.x19 = sretPtr → rM.x20 = spF + 0x460#64 → rM.x22 = spF + 0x80#64 → rM.x29 = spF + 0x1c90#64 → SimdCsEq rb0 rM →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x1478#64)
        (ctx ∗ regsOwn rM ∗ StackBelow spF rem ∗ SessionStructureOwn m.Block (spF + 0x460#64) .full sd ∗
          ptsToUninit (spF + 0x5b8#64) 1 ∗ ptsToU8 (spF + 0x5b9#64) .full 1#8 ∗ ptsToUninit (spF + 0x5ba#64) 6 ∗
          ptsToUninit (spF + 0x5c0#64) 24 ∗ ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗ Keep) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x1364#64)
      (ctx ∗ regsOwn r10 ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x460#64) 0x178 ∗
        ptsToUninit (spF + 0x5f0#64) 0x1010 ∗ SessionStructureOwn m.Block (spF + 0x1600#64) .full sd ∗
        ptsToUninit (spF + 0x1758#64) 0x538 ∗ Keep) post := by
  have hcode := hsInit_ctx_code hctx; have hv_m1 := hpl.no_veneers handshakeInitiateAtom.id 0x138c
  have hv_m2 := hpl.no_veneers handshakeInitiateAtom.id 0x13a8
  have h5f0_sp : ptsToUninit ((rb0.sp - 7408#64) + 0x5f0#64) 0x1010 =
      (ptsToUninit ((rb0.sp - 7408#64) + 0x5f0#64) 0x180 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x770#64) 288 ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x890#64) 0xd70) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using uninit_seg ((rb0.sp - 7408#64) + 0x5f0#64) [0x180, 288, 0xd70]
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
  have _ := hcode; have _ := hsp0; have _ := hf_le; have _ := hrem; have _ := hv_m1; have _ := hv_m2; dsimp only
  refine reaches_apply_sub (relocHead_sessionStructure m.Block sd ((rb0.sp - 7408#64) + 0x1600#64)
    ((rb0.sp - 7408#64) + 0x460#64) h460_344) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨w0, bs336, hw0, hl336⟩
  have hl48 : (bs336.take 48).length = 48 := by simp [hl336]
  have hbs336_sp : ptsTo ((rb0.sp - 7408#64) + 0x1608#64) .full bs336 =
      (ptsTo ((rb0.sp - 7408#64) + 0x1608#64) .full (bs336.take 48) ∗ ptsTo ((rb0.sp - 7408#64) + 0x1638#64) .full (bs336.drop 48)) := by
    have ha := ptsTo_append (addr := (rb0.sp - 7408#64) + 0x1608#64) (dq := .full) (bs1 := bs336.take 48) (bs2 := bs336.drop 48) (by simp [hl336])
    rw [List.take_append_drop 48 bs336, show BitVec.ofNat 64 (bs336.take 48).length = 48#64 by simp [hl48]] at ha
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using ha
  sep_rw [Entails.of_eq hbs336_sp]; sep_rw [Entails.of_eq (split_ptsTo_48_6x64 ((rb0.sp - 7408#64) + 0x1608#64) hl48)]
  sep_rw [Entails.of_eq h5f0_sp]; sep_rw [Entails.of_eq h460_sp]
  rw [regs_eq_of_fields r10 { r10 with
      sp := rb0.sp - 7408#64, x19 := sretPtr, x22 := (rb0.sp - 7408#64) + 0x1600#64,
      x29 := (rb0.sp - 7408#64) + 0x1c90#64 } (h19 := hx19) (h22 := hx22) (h29 := hx29) (hsp := hsp)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x138c
  sym_call (hrm_memcpy_uninit_ok .full (bs336.drop 48) hpl (hsInit_ctx_hrm hctx)); have hcsM1 := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨_⟩
  sym_steps to 0x1394; sym_branch hcmn1
  · exact False.elim (neg1_add1_ne_zero_iff hw0.1 (beq_iff_eq.mp hcmn1))
  sym_steps to 0x13a8
  sym_call (hrm_memcpy_uninit_ok .full (bs336.drop 48) hpl (hsInit_ctx_hrm hctx)); have hcsM2 := ‹CalleeSavedPreserved _ _›
  sym_open_inv as ⟨_⟩; sym_bind_regs rK
  exact Reaches.mono_pre (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
    (initiate_logskip_13ac_to_1478 (rb0 := rb0) (rK := rK) (rem := rem) sretPtr w0 bs336 hl336 sd hctx hproto hsp0 hf_le
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_of_cs (simdCsEq_of_cs hsimd hcsM1) hcsM2) hok)

set_option maxHeartbeats 400000 in
private theorem initiate_unack_1478_to_14ac {Keep : SepProp} {rb0 rM : MachineRegs} {rem pa7 sa7 : Nat}
    {dqB : Dfrac} {post : BitVec 64 → SepProp} (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr : BitVec 64)
    (ctBs sendRk pqState : List (BitVec 8)) (ourIk : IdentityKey) (basePub : PublicKey)
    (sendKp : KeyPair) (bundle : PreKeyBundleData) (ck sendCk : ChainKey)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hunack : pops.allowSetUnack)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat) (hrem : pops.callStack ≤ rem)
    (hpa7 : pops.callPhys ≤ pa7) (hsa7 : pops.callSlots ≤ sa7)
    (hsp : rM.sp = rb0.sp - 7408#64) (hx19 : rM.x19 = sretPtr)
    (hx20 : rM.x20 = (rb0.sp - 7408#64) + 0x460#64) (hx22 : rM.x22 = (rb0.sp - 7408#64) + 0x80#64)
    (hx29 : rM.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 rM)
    (hok : ∀ pa8 sa8 (r11 : MachineRegs), let spF := rb0.sp - 7408#64
      pa7 - pops.callPhys ≤ pa8 → sa7 - pops.callSlots ≤ sa8 → r11.sp = spF → r11.x19 = sretPtr →
      r11.x20 = spF + 0x460#64 → r11.x22 = spF + 0x80#64 → r11.x29 = spF + 0x1c90#64 → SimdCsEq rb0 r11 →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x14ac#64)
        (ctx ∗ regsOwn r11 ∗ StackBelow spF rem ∗ InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
          OptPreKeyIdAt (spF + 0x300#64) .full bundle.preKeyId ∗ PublicKeyAt (spF + 0x298#64) .full basePub ∗
          SessionStructureOwn m.Block (spF + 0x460#64) .full (initPreRegSessionState ourIk bundle basePub sendKp sendRk ck sendCk pqState ctBs) ∗
          PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ m.Heap pa8 sa8 ∗ Keep) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x1478#64)
      (ctx ∗ regsOwn rM ∗ StackBelow spF rem ∗ InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        OptPreKeyIdAt (spF + 0x300#64) .full bundle.preKeyId ∗ PublicKeyAt (spF + 0x298#64) .full basePub ∗
        SessionStructureOwn m.Block (spF + 0x460#64) .full (initSd3 ourIk bundle basePub sendKp sendRk ck sendCk pqState ctBs) ∗
        PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ m.Heap pa7 sa7 ∗ Keep) post := by
  have hcode := hsInit_ctx_code hctx; have hv_up := hpl.no_veneers handshakeInitiateAtom.id 0x1498
  have hv_uk := hpl.no_veneers handshakeInitiateAtom.id 0x14a8
  have _ := hcode; have _ := hsp0; have _ := hf_le; have _ := hrem; have _ := hpa7; have _ := hsa7; have _ := hv_up; have _ := hv_uk; dsimp only
  rw [regs_eq_of_fields rM { rM with
      sp := rb0.sp - 7408#64, x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x460#64,
      x22 := (rb0.sp - 7408#64) + 0x80#64, x29 := (rb0.sp - 7408#64) + 0x1c90#64 } (h19 := hx19) (h20 := hx20) (h22 := hx22) (h29 := hx29) (hsp := hsp)]
  refine reaches_apply_sub (optPreKeyIdAt_as_u32_pair ((rb0.sp - 7408#64) + 0x300#64) .full bundle.preKeyId) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨wNone⟩
  refine reaches_apply_sub (preKeyBundleOwn_ids_reg_ik_lens m.Block bundlePtr dqB bundle) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨hbnd_bundle⟩; have _ := hbnd_bundle; dsimp only [InitiateLocals]; sym_steps to 0x1498
  have htv_sec : (0#64 : BitVec 64).toNat < 2 ^ 63 := by decide
  have htv_nsec : (0#32 : BitVec 32).toNat < 1000000000 := by decide
  have _ := htv_sec; have _ := htv_nsec
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  cases hpk : bundle.preKeyId
  on_goal 1 =>
    let curOpk : Option (BitVec 32) := none
    sym_call (hproto.session_state_set_unack_prekey_ok hunack ((rb0.sp - 7408#64) + 0x460#64) ((rb0.sp - 7408#64) + 0x298#64) .full
      (initSd3 ourIk bundle basePub sendKp sendRk ck sendCk pqState ctBs) none bundle.signedPreKeyId basePub 0#64 0#32 pa7 sa7 rfl)
  on_goal 2 =>
    rename_i opkId; let curOpk : Option (BitVec 32) := some opkId
    sym_call (hproto.session_state_set_unack_prekey_ok hunack ((rb0.sp - 7408#64) + 0x460#64) ((rb0.sp - 7408#64) + 0x298#64) .full
      (initSd3 ourIk bundle basePub sendKp sendRk ck sendCk pqState ctBs) (some opkId) bundle.signedPreKeyId basePub 0#64 0#32 pa7 sa7 rfl)
  all_goals
    have hcsUp := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨pa8, sa8, hpa8, hsa8⟩
    have h100_sp := ptsToU64_pair_eq ((rb0.sp - 7408#64) + 0x100#64) bundlePtr 0#64
    sep_rw [Entails.of_eq h100_sp.symm]; sym_steps to 0x14a8
    sym_call (hproto.session_state_set_unack_kyber_ok hunack ((rb0.sp - 7408#64) + 0x460#64)
      { (initSd3 ourIk bundle basePub sendKp sendRk ck sendCk pqState ctBs) with
        pendingPreKey := some { baseKey := basePub.serialize, preKeyId := curOpk,
                                timestamp := 0#64, signedPreKeyId := bundle.signedPreKeyId } }
      { ciphertext := 8#8 :: ctBs, preKeyId := 0xffffffff#32 } bundle.kyberPreKeyId)
    have hcsUk := ‹CalleeSavedPreserved _ _›; sym_bind_regs r11; sep_rw [Entails.of_eq h100_sp]
    refine reaches_apply_sub (sepImp_mp_swap
        (ptsToU32 ((rb0.sp - 7408#64) + 0x300#64) .full (match curOpk with | none => 0#32 | some _ => 1#32) ∗
          ptsToU32 (((rb0.sp - 7408#64) + 0x300#64) + 4#64) .full (match curOpk with | none => wNone | some id => id))
        (OptPreKeyIdAt ((rb0.sp - 7408#64) + 0x300#64) .full curOpk))
      (by dsimp only [curOpk]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_apply_sub (sepImp_mp_swap
        (ptsToU32 (bundlePtr + 0x38#64) dqB bundle.signedPreKeyId ∗ ptsToU32 (bundlePtr + 0x68#64) dqB bundle.kyberPreKeyId ∗
          IdentityKeyAt (bundlePtr + 0x78#64) dqB bundle.identityKey ∗ ptsToU32 (bundlePtr + 0x98#64) dqB bundle.registrationId)
        (PreKeyBundleOwn m.Block bundlePtr dqB bundle)) (by sep_frame; exact Entails.rfl) ?_
    exact Reaches.mono_pre
      (by dsimp only [InitiateLocals, initSd3, initPreRegSessionState, initBuildSessionState, curOpk]; rw [hpk]; sep_perm)
      (hok pa8 sa8 r11 hpa8 hsa8 rfl rfl rfl rfl rfl (simdCsEq_of_cs (simdCsEq_of_cs hsimd hcsUp) hcsUk))

/-! ## 4. Shared Error (`+0x184c`) & Success (`+0x180c..+0x18bc`) Epilogues -/

private theorem initiate_err_12d4_of_45a {Frame Out : SepProp} {rb0 r1 : MachineRegs} {rem pa sa : Nat}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair) (bundle : PreKeyBundleData) (selfS : Bool)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) (bFlag : BitVec 8)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat) (hrem : 128 + m.freeStackNeed ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hkpk_len : bundle.kyberPreKeyPublicRaw.length = 1568)
    (hsp : r1.sp = rb0.sp - 7408#64) (hx19 : r1.x19 = sretPtr)
    (hx26_ne3 : r1.x26 ≠ (-3#64 : BitVec 64)) (hsimd : SimdCsEq rb0 r1)
    (hwand : (ptsToU64 sretPtr .full r1.x26 ∗ ptsTo (sretPtr + 8#64) .full
      (leBytes64 r1.x27 ++ leBytes64 r1.x25 ++ leBytes64 r1.x28 ++ leBytes64 r1.x24 ++ leBytes64 r1.x21)) ∗
      m.Heap pa sa ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x12d4#64)
      (ctx ∗ regsOwn r1 ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x80 ∗
        InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗
        InitiateParams45a m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
        ptsToUninit (spF + 0x460#64) 344 ∗ ptsToUninit (spF + 0x5b8#64) 1 ∗ ptsToU8 (spF + 0x5b9#64) .full bFlag ∗
        ptsToUninit (spF + 0x5ba#64) 6 ∗ ptsToUninit (spF + 0x5c0#64) 24 ∗
        InitiateWakerSlots pl spF ∗ ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗
        SavedRegs96 (spF + 0x1c90#64) rb0 ∗ m.Heap pa sa ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out) := by
  dsimp only
  refine reaches_forget_u8 ((rb0.sp - 7408#64) + 0x5b9#64) bFlag (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (Entails.of_eq (merge_460_slots (rb0.sp - 7408#64)).symm) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (Entails.of_eq (initiateParams75c_to_45a m (rb0.sp - 7408#64) kpkClonePtr ourIk ourIdSk baseKp bundle selfS).symm)
    (by sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre (by sep_perm)
    (initiate_err_12d4 (rb := r1) (Frame := Frame) sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr
      ourIk ourIdSk baseKp bundle selfS prev curr hpl hctx hm hs hsp0 hf_le hrem hsret_al hsret_48 hkpk_len
      hsp hx19 hx26_ne3 hsimd hwand)

set_option maxHeartbeats 400000 in
private theorem initiate_err_184c_live {Frame Out : SepProp} {rb0 rb : MachineRegs} {rem pa sa : Nat}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair) (bundle : PreKeyBundleData) (selfS : Bool)
    (sd : ProtoSessionData) (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat) (hrem : 128 + m.freeStackNeed ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hkpk_len : bundle.kyberPreKeyPublicRaw.length = 1568)
    (hsp : rb.sp = rb0.sp - 7408#64) (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = (rb0.sp - 7408#64) + 0x460#64)
    (hx26_ne3 : rb.x26 ≠ (-3#64 : BitVec 64)) (hsimd : SimdCsEq rb0 rb)
    (hwand : (ptsToU64 sretPtr .full rb.x26 ∗ ptsTo (sretPtr + 8#64) .full
      (leBytes64 rb.x27 ++ leBytes64 rb.x25 ++ leBytes64 rb.x28 ++ leBytes64 rb.x24 ++ leBytes64 rb.x21)) ∗
      m.Heap pa sa ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x184c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x80 ∗
        InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗
        InitiateParams45a m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
        SessionStructureOwn m.Block (spF + 0x460#64) .full sd ∗
        ptsToUninit (spF + 0x5b8#64) 1 ∗ ptsToU8 (spF + 0x5b9#64) .full 1#8 ∗
        ptsToUninit (spF + 0x5ba#64) 6 ∗ ptsToUninit (spF + 0x5c0#64) 24 ∗
        InitiateWakerSlots pl spF ∗ ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗
        SavedRegs96 (spF + 0x1c90#64) rb0 ∗ m.Heap pa sa ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out) := by
  have hcode := hsInit_ctx_code hctx; have hv_d := hpl.no_veneers handshakeInitiateAtom.id 0x1858
  have _ := hcode; have _ := hv_d; dsimp only
  rw [regs_eq_of_fields rb { rb with sp := rb0.sp - 7408#64, x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x460#64 } (h19 := hx19) (h20 := hx20) (hsp := hsp)]
  sym_steps to 0x1858
  sym_call (handshake_drop_glue_session_structure_hrm_ok m ((rb0.sp - 7408#64) + 0x460#64) sd pa sa hpl (hsInit_ctx_hrm hctx) hs.runtimeCtx hm)
  have hcsD := ‹CalleeSavedPreserved _ _›; sym_steps to 0x12d4; sym_bind_regs r1
  exact Reaches.mono_pre (by sep_perm)
    (initiate_err_12d4_of_45a (r1 := r1) (Frame := Frame) sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr
      ourIk ourIdSk baseKp bundle selfS prev curr 1#8 hpl hctx hm hs hsp0 hf_le hrem hsret_al hsret_48 hkpk_len
      rfl rfl hx26_ne3 (simdCsEq_of_cs hsimd hcsD) hwand)

set_option maxHeartbeats 400000 in
private theorem initiate_err_184c_dropped {Frame Out : SepProp} {rb0 rb : MachineRegs} {rem pa sa : Nat}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair) (bundle : PreKeyBundleData) (selfS : Bool)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat) (hrem : 128 + m.freeStackNeed ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hkpk_len : bundle.kyberPreKeyPublicRaw.length = 1568)
    (hsp : rb.sp = rb0.sp - 7408#64) (hx19 : rb.x19 = sretPtr)
    (hx26_ne3 : rb.x26 ≠ (-3#64 : BitVec 64)) (hsimd : SimdCsEq rb0 rb)
    (hwand : (ptsToU64 sretPtr .full rb.x26 ∗ ptsTo (sretPtr + 8#64) .full
      (leBytes64 rb.x27 ++ leBytes64 rb.x25 ++ leBytes64 rb.x28 ++ leBytes64 rb.x24 ++ leBytes64 rb.x21)) ∗
      m.Heap pa sa ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x184c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x80 ∗
        InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗
        InitiateParams45a m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
        ptsToUninit (spF + 0x460#64) 344 ∗ ptsToUninit (spF + 0x5b8#64) 1 ∗ ptsToU8 (spF + 0x5b9#64) .full 0#8 ∗
        ptsToUninit (spF + 0x5ba#64) 6 ∗ ptsToUninit (spF + 0x5c0#64) 24 ∗
        InitiateWakerSlots pl spF ∗ ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗
        SavedRegs96 (spF + 0x1c90#64) rb0 ∗ m.Heap pa sa ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out) := by
  have hcode := hsInit_ctx_code hctx; have _ := hcode; dsimp only
  rw [regs_eq_of_fields rb { rb with sp := rb0.sp - 7408#64, x19 := sretPtr } (h19 := hx19) (hsp := hsp)]
  sym_steps to 0x12d4; sym_bind_regs r1
  exact Reaches.mono_pre (by sep_perm)
    (initiate_err_12d4_of_45a (r1 := r1) (Frame := Frame) sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr
      ourIk ourIdSk baseKp bundle selfS prev curr 0#8 hpl hctx hm hs hsp0 hf_le hrem hsret_al hsret_48 hkpk_len
      rfl rfl hx26_ne3 (simdCsEq_upd hsimd rfl) hwand)

private theorem hs_drop_one_elem_ok {rb0 rb : MachineRegs} {rem pa sa : Nat} {spF elemPtr : BitVec 64} {v : List (BitVec 8)}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hspF : spF.toNat % 16 = 0) (hrem : m.freeStackNeed ≤ rem) (helem : elemPtr.toNat + 24 ≤ 2 ^ 64)
    (hsp : rb.sp = spF) (hx22 : rb.x22 = elemPtr + 8#64) (hsimd : SimdCsEq rb0 rb) :
    ReachesAt onExit (pl.atomAddr handshakeInitiateAtom.id + 0x186c#64) (pl.atomAddr handshakeInitiateAtom.id + 0x1860#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ RustVecU8Own m.Block elemPtr .full v ∗ m.Heap pa sa)
      (∃ₛ r : MachineRegs,
        ⌜r.sp = spF ∧ r.x19 = rb.x19 ∧ r.x20 = rb.x20 ∧ r.x21 = rb.x21 ∧ r.x22 = elemPtr + 8#64 ∧ r.x23 = rb.x23 ∧
          r.x24 = rb.x24 ∧ r.x25 = rb.x25 ∧ r.x26 = rb.x26 ∧ r.x27 = rb.x27 ∧ r.x28 = rb.x28 ∧ r.x29 = rb.x29 ∧ SimdCsEq rb0 r⌝ ∗
        regsOwn r ∗ StackBelow spF rem ∗ ptsToUninit elemPtr 24 ∗ m.Heap pa sa) := by
  have hcode := hsInit_ctx_code hctx; have hven := hpl.no_veneers handshakeInitiateAtom.id 0x187c
  have _ := hcode; have _ := hspF; have _ := hrem; have _ := helem; have _ := hven; unfold ReachesAt
  rw [regs_eq_of_fields rb { rb with sp := spF, x22 := elemPtr + 8#64 } (h22 := hx22) (hsp := hsp)]
  dsimp only [RustVecU8Own]; sym_open_inv as ⟨eCap, eBuf, _, heLe, he63, heNe, heBnd⟩; have _ := heBnd
  sym_steps to 0x1870; sym_branch he0
  · have hc0 : eCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp he0; subst hc0; simp only [↓reduceIte]
    refine reaches_forget_vecHdr24 elemPtr _ _ _ (by sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rOut; sym_pack_post [rOut]
  · have hc_ne : eCap ≠ 0 := fun h0 => by subst h0; simp at he0
    simp only [hc_ne, ↓reduceIte]; have _ := heNe
    refine reaches_forget_vec_data eBuf eCap v heLe (by omega) (by sep_frame; exact Entails.rfl) ?_
    sym_steps to 0x187c; sym_call (dealloc_no_refund_in_hrm_ctx m eBuf eCap pa sa hpl hrt hm)
    have hcs := ‹CalleeSavedPreserved _ _›; sym_steps to 0x1860
    refine reaches_forget_vecHdr24 elemPtr _ _ _ (by sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rOut; sym_pack_post [rOut]; exact simdCsEq_upd (simdCsEq_step (simdCsEq_upd hsimd rfl) hcs) rfl

private theorem hs_drop_prev_elems_ok {rb0 : MachineRegs} {rem pa sa : Nat} (spF : BitVec 64)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hspF : spF.toNat % 16 = 0) (hrem : m.freeStackNeed ≤ rem) :
    ∀ (rest : List (List (BitVec 8))) (v : List (BitVec 8)) (elemPtr : BitVec 64) (rb : MachineRegs),
      elemPtr.toNat + 24 * (rest.length + 1) ≤ 2 ^ 64 → rest.length + 1 < 2 ^ 63 →
      rb.sp = spF → rb.x22 = elemPtr + 8#64 → rb.x21 = BitVec.ofNat 64 (rest.length + 1) → SimdCsEq rb0 rb →
      ReachesAt onExit (pl.atomAddr handshakeInitiateAtom.id + 0x186c#64) (pl.atomAddr handshakeInitiateAtom.id + 0x189c#64)
        (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ RustVecU8SliceOwn m.Block elemPtr .full (v :: rest) ∗ m.Heap pa sa)
        (∃ₛ r : MachineRegs,
          ⌜r.sp = spF ∧ r.x19 = rb.x19 ∧ r.x20 = rb.x20 ∧ r.x23 = rb.x23 ∧ r.x24 = rb.x24 ∧ r.x25 = rb.x25 ∧
            r.x26 = rb.x26 ∧ r.x27 = rb.x27 ∧ r.x28 = rb.x28 ∧ r.x29 = rb.x29 ∧ SimdCsEq rb0 r⌝ ∗
          regsOwn r ∗ StackBelow spF rem ∗ ptsToUninit elemPtr (24 * (rest.length + 1)) ∗ m.Heap pa sa)
  | [], v, elemPtr, rb, hbnd, _, hsp, hx22, hx21, hsimd => by
    have hcode := hsInit_ctx_code hctx; have _ := hcode; unfold ReachesAt; dsimp only [RustVecU8SliceOwn]
    simp only [List.length_nil, Nat.zero_add, Nat.mul_one, sepConj_emp] at hbnd hx21 ⊢
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl) (hs_drop_one_elem_ok hpl hctx hrt hm hspF hrem hbnd hsp hx22 hsimd) ?_
    sym_open_inv as ⟨r1, hsp1, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, hsimd1⟩
    rw [regs_eq_of_fields r1 { r1 with sp := spF, x21 := 1#64, x22 := elemPtr + 8#64 } (h21 := h21.trans hx21) (h22 := h22) (hsp := hsp1)]
    sym_steps to 0x189c; sym_bind_regs rOut; have hsimdOut : SimdCsEq rb0 rOut := simdCsEq_upd hsimd1 rfl; sym_pack_post [rOut]
  | v2 :: rest2, v, elemPtr, rb, hbnd, hlt, hsp, hx22, hx21, hsimd => by
    have hcode := hsInit_ctx_code hctx; have _ := hcode; unfold ReachesAt; dsimp only [RustVecU8SliceOwn]
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
      (hs_drop_one_elem_ok hpl hctx hrt hm hspF hrem (by simp only [List.length_cons] at hbnd; omega) hsp hx22 hsimd) ?_
    sym_open_inv as ⟨r1, hsp1, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, hsimd1⟩
    rw [regs_eq_of_fields r1 { r1 with sp := spF, x21 := BitVec.ofNat 64 ((v2 :: rest2).length + 1), x22 := elemPtr + 8#64 }
      (h21 := h21.trans hx21) (h22 := h22) (hsp := hsp1)]
    sym_steps to 0x1868; sym_branch hbeq
    · exfalso; have heq := congrArg BitVec.toNat (beq_iff_eq.mp hbeq)
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp only [List.length_cons] at hlt; omega : rest2.length + 1 + 1 < 2 ^ 64)] at heq
      change rest2.length + 1 + 1 = 1 at heq; omega
    · sym_bind_regs rMid
      have hbnd_rest : (elemPtr + 24#64).toNat + 24 * (rest2.length + 1) ≤ 2 ^ 64 := by
        simp only [List.length_cons] at hbnd; bv_omega
      refine reaches_bind_framed (by dsimp only [RustVecU8SliceOwn]; sep_frame; exact Entails.rfl)
        (hs_drop_prev_elems_ok spF hpl hctx hrt hm hspF hrem rest2 v2 (elemPtr + 24#64) rMid
          hbnd_rest (by simp only [List.length_cons] at hlt; omega) rfl (by dsimp only [rMid]; bv_omega)
          (by dsimp only [rMid]; exact ofNat64_sub_one (n := rest2.length + 1 + 1) (by omega) (by simp only [List.length_cons] at hlt; omega))
          (simdCsEq_upd hsimd1 rfl)) ?_
      sym_open_inv as ⟨r2, hsp2, h19_2, h20_2, h23_2, h24_2, h25_2, h26_2, h27_2, h28_2, h29_2, hsimd2⟩
      refine reaches_merge_uninit elemPtr 24 (24 * (rest2.length + 1)) (by simp only [List.length_cons] at hbnd; omega) (by sep_frame; exact Entails.rfl) ?_
      rw [show 24 + 24 * (rest2.length + 1) = 24 * ((v2 :: rest2).length + 1) by simp only [List.length_cons]; omega]
      have h19' := h19_2.trans h19; have h20' := h20_2.trans h20; have h23' := h23_2.trans h23
      have h24' := h24_2.trans h24; have h25' := h25_2.trans h25; have h26' := h26_2.trans h26
      have h27' := h27_2.trans h27; have h28' := h28_2.trans h28; have h29' := h29_2.trans h29
      sym_pack_post [r2]

set_option maxHeartbeats 400000 in
private theorem ok_1824_curr {rb0 rb : MachineRegs} {rem pa sa : Nat} (sretPtr : BitVec 64) (curr : Option ProtoSessionData)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat) (hrem : 128 + m.freeStackNeed ≤ rem)
    (hsp : rb.sp = rb0.sp - 7408#64) (hx19 : rb.x19 = sretPtr) (hsimd : SimdCsEq rb0 rb) :
    let spF := rb0.sp - 7408#64
    ReachesAt onExit (pl.atomAddr handshakeInitiateAtom.id + 0x1824#64) (pl.atomAddr handshakeInitiateAtom.id + 0x183c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ OptSessionStructureOwn m.Block (spF + 0x140#64) .full curr ∗ m.Heap pa sa)
      (∃ₛ r1 : MachineRegs, ⌜r1.sp = spF ∧ r1.x19 = sretPtr ∧ SimdCsEq rb0 r1⌝ ∗
        regsOwn r1 ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x140#64) 344 ∗ m.Heap pa sa) := by
  have hcode := hsInit_ctx_code hctx; have hv_ss := hpl.no_veneers handshakeInitiateAtom.id 0x1838
  have _ := hcode; have _ := hv_ss; have _ := hsp0; have _ := hf_le; have _ := hrem; dsimp only; unfold ReachesAt
  rw [regs_eq_of_fields rb { rb with sp := rb0.sp - 7408#64, x19 := sretPtr } (h19 := hx19) (hsp := hsp)]
  cases curr with
  | none =>
    dsimp only [OptSessionStructureOwn]; sym_open_inv as ⟨tail336, _, hl336⟩; sym_steps to 0x183c
    refine reaches_forget_u64 ((rb0.sp - 7408#64) + 0x140#64) vecNoneNicheWord (by sep_frame; exact Entails.rfl)
      (reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x148#64) 336 hl336 (by sep_frame; exact Entails.rfl)
        (reaches_merge_uninit ((rb0.sp - 7408#64) + 0x140#64) 8 336 (by decide)
          (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_))
    sym_bind_regs r1; sym_pack_post [r1]
  | some sd =>
    dsimp only [OptSessionStructureOwn]
    refine reaches_apply_sub (sessionStructure_peek_cap (block := m.Block) ((rb0.sp - 7408#64) + 0x140#64) sd) (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨ssCap, ssRest, hss63⟩; sym_steps to 0x182c; sym_branch heq1
    · exact False.elim (ss_cap_ne_neg1 hss63 (beq_iff_eq.mp heq1))
    · have hss_back : ptsToU64 ((rb0.sp - 7408#64) + 0x140#64) .full (BitVec.ofNat 64 ssCap) ∗ ssRest ∗
          (ptsToU64 ((rb0.sp - 7408#64) + 0x140#64) .full (BitVec.ofNat 64 ssCap) ∗ ssRest -∗
            SessionStructureOwn m.Block ((rb0.sp - 7408#64) + 0x140#64) .full sd) ⊢
          SessionStructureOwn m.Block ((rb0.sp - 7408#64) + 0x140#64) .full sd := by
        rw [← sepConj_assoc]; exact sepImp_mp_swap _ _
      refine reaches_apply_sub hss_back (by sep_frame; exact Entails.rfl) ?_
      sym_steps to 0x1838
      sym_call (handshake_drop_glue_session_structure_hrm_ok m ((rb0.sp - 7408#64) + 0x140#64) sd pa sa hpl (hsInit_ctx_hrm hctx) hrt hm)
      have hcsS := ‹CalleeSavedPreserved _ _›; sym_bind_regs r1; sym_pack_post [r1]; exact simdCsEq_of_cs hsimd hcsS

set_option maxHeartbeats 400000 in
private theorem ok_183c_prev {rb0 r1 : MachineRegs} {rem pa sa pCap : Nat} (sretPtr pBuf : BitVec 64)
    (prev : List (List (BitVec 8))) (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 128 + m.freeStackNeed ≤ rem) (hpLe : prev.length ≤ pCap) (hp63 : pCap < 2 ^ 63) (hpBnd : pBuf.toNat + 24 * pCap ≤ 2 ^ 64)
    (hsp1 : r1.sp = rb0.sp - 7408#64) (h19_1 : r1.x19 = sretPtr) (hsimd1 : SimdCsEq rb0 r1) :
    let spF := rb0.sp - 7408#64
    ReachesAt onExit (pl.atomAddr handshakeInitiateAtom.id + 0x183c#64) (pl.atomAddr handshakeInitiateAtom.id + 0x189c#64)
      (ctx ∗ regsOwn r1 ∗ StackBelow spF rem ∗ ptsToU64 ((spF + 0x128#64) + 8#64) .full pBuf ∗
        ptsToU64 ((spF + 0x128#64) + 16#64) .full (BitVec.ofNat 64 prev.length) ∗
        (if pCap = 0 then emp else RustVecU8SliceOwn m.Block pBuf .full prev ∗
          (ptsToUninit (pBuf + BitVec.ofNat 64 (24 * prev.length)) (24 * (pCap - prev.length)) ∗ m.Block pBuf (24 * pCap))) ∗ m.Heap pa sa)
      (∃ₛ r2 : MachineRegs, ⌜r2.sp = spF ∧ r2.x19 = sretPtr ∧ r2.x20 = pBuf ∧ SimdCsEq rb0 r2⌝ ∗
        regsOwn r2 ∗ StackBelow spF rem ∗ ptsToU64 ((spF + 0x128#64) + 8#64) .full pBuf ∗
        ptsToU64 ((spF + 0x128#64) + 16#64) .full (BitVec.ofNat 64 prev.length) ∗
        (if pCap = 0 then emp else ptsToUninit pBuf (24 * pCap) ∗ m.Block pBuf (24 * pCap)) ∗ m.Heap pa sa) := by
  have hcode := hsInit_ctx_code hctx; have _ := hcode; have _ := hsp0; have _ := hf_le; dsimp only
  have hspF_al : (rb0.sp - 7408#64).toNat % 16 = 0 := by bv_omega
  unfold ReachesAt; rw [regs_eq_of_fields r1 { r1 with sp := rb0.sp - 7408#64, x19 := sretPtr } (h19 := h19_1) (hsp := hsp1)]
  have hp16 : (ptsToU64 (((rb0.sp - 7408#64) + 0x128#64) + 8#64) .full pBuf ∗
      ptsToU64 (((rb0.sp - 7408#64) + 0x128#64) + 16#64) .full (BitVec.ofNat 64 prev.length)) =
      ptsTo ((rb0.sp - 7408#64) + 0x130#64) .full (leBytes64 pBuf ++ leBytes64 (BitVec.ofNat 64 prev.length)) := by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using ptsToU64_pair_eq ((rb0.sp - 7408#64) + 0x130#64) pBuf (BitVec.ofNat 64 prev.length)
  sep_rw [Entails.of_eq hp16]
  cases prev with
  | nil =>
    simp only [List.length_nil, Nat.mul_zero, Nat.sub_zero, RustVecU8SliceOwn, emp_sepConj, BitVec.add_zero]
    sym_steps to 0x189c; sep_rw [Entails.of_eq hp16.symm]; sym_bind_regs r2; sym_pack_post [r2]
  | cons v0 rest =>
    have hne0 : pCap ≠ 0 := by simp only [List.length_cons] at hpLe; omega
    simp only [hne0, ↓reduceIte]
    have hlen_ne : BitVec.ofNat 64 (v0 :: rest).length ≠ 0#64 := fun heq => by
      have ht := congrArg BitVec.toNat heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; simp at ht
    sym_steps to 0x1840; sym_branch hz
    · exact False.elim (hlen_ne (beq_iff_eq.mp hz))
    · sym_steps to 0x186c; sym_bind_regs rLoop
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
        (hs_drop_prev_elems_ok (rb0 := rb0) (pa := pa) (sa := sa) (rb0.sp - 7408#64) hpl hctx hrt hm hspF_al (by omega)
          rest v0 pBuf rLoop (by simp only [List.length_cons] at hpLe; omega) (by simp only [List.length_cons] at hpLe; omega)
          rfl rfl (by dsimp only [rLoop, List.length_cons]) (simdCsEq_upd hsimd1 rfl)) ?_
      sym_open_inv as ⟨r2, hsp2, h19_2, h20_2, _, _, _, _, _, _, _, hsimd2⟩
      refine reaches_merge_uninit pBuf (24 * (rest.length + 1)) (24 * (pCap - (v0 :: rest).length))
        (by simp only [List.length_cons] at hpLe ⊢; omega) (by simp only [List.length_cons]; sep_frame; exact Entails.rfl) ?_
      rw [show 24 * (rest.length + 1) + 24 * (pCap - (v0 :: rest).length) = 24 * pCap by simp only [List.length_cons] at hpLe ⊢; omega]
      sep_rw [Entails.of_eq hp16.symm]; sym_pack_post [r2]

set_option maxHeartbeats 400000 in
private theorem initiate_ok_180c_to_ret {Frame Out : SepProp} {rb0 rb : MachineRegs} {rem pa sa : Nat}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair) (bundle : PreKeyBundleData) (selfS : Bool)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat) (hrem : 128 + m.freeStackNeed ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hkpk_len : bundle.kyberPreKeyPublicRaw.length = 1568)
    (hsp : rb.sp = rb0.sp - 7408#64) (hx19 : rb.x19 = sretPtr) (hsimd : SimdCsEq rb0 rb)
    (hwand : PollReadyUnitResultOwn m.Block sretPtr true ∗ m.Heap pa sa ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x180c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x80 ∗
        InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗
        InitiateParams45a m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
        ptsToUninit (spF + 0x460#64) 344 ∗ ptsToUninit (spF + 0x5b8#64) 1 ∗ ptsToU8 (spF + 0x5b9#64) .full 0#8 ∗
        ptsToUninit (spF + 0x5ba#64) 6 ∗ ptsToUninit (spF + 0x5c0#64) 24 ∗
        InitiateWakerSlots pl spF ∗ ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗
        SavedRegs96 (spF + 0x1c90#64) rb0 ∗ m.Heap pa sa ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out) := by
  have hcode := hsInit_ctx_code hctx; have hv_kpk := hpl.no_veneers handshakeInitiateAtom.id 0x1820
  have hv_df := hpl.no_veneers handshakeInitiateAtom.id 0x18b4
  have _ := hcode; have _ := hv_kpk; have _ := hv_df; dsimp only
  dsimp only [InitiateParams45a]; sym_open_inv as ⟨hkpk_ne, hkpk_bnd⟩; have _ := hkpk_ne; have _ := hkpk_bnd
  refine reaches_forget_ptsTo_len kpkClonePtr 1568 hkpk_len (by sep_frame; exact Entails.rfl) ?_
  rw [regs_eq_of_fields rb { rb with sp := rb0.sp - 7408#64, x19 := sretPtr } (h19 := hx19) (hsp := hsp)]
  sym_steps to 0x1820; sym_call (dealloc_no_refund_in_hrm_ctx m kpkClonePtr 1568 pa sa hpl hs.runtimeCtx hm)
  have hcsKpk := ‹CalleeSavedPreserved _ _›
  refine reaches_forget_u8 ((rb0.sp - 7408#64) + 0x5b9#64) 0#8 (by dsimp only [ptsToU8]; sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (Entails.of_eq (merge_460_slots (rb0.sp - 7408#64)).symm) (by sep_frame; exact Entails.rfl) ?_
  have hm_45a : ptsToUninit ((rb0.sp - 7408#64) + 0x45a#64) 0x17e =
      (ptsToUninit ((rb0.sp - 7408#64) + 0x45a#64) 6 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x460#64) 0x178) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using uninit_seg ((rb0.sp - 7408#64) + 0x45a#64) [6, 0x178]
  refine reaches_apply_sub (Entails.of_eq hm_45a.symm) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_paramsStack_298 (rb0.sp - 7408#64) kpkClonePtr ourIk ourIdSk baseKp bundle selfS (by sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rK; dsimp only [SessionRecordRawOwn]; sym_open_inv as ⟨_⟩
  rw [show ((rb0.sp - 7408#64) + 0x128#64) + 0x18#64 = (rb0.sp - 7408#64) + 0x140#64 by bv_omega]
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (ok_1824_curr (rb0 := rb0) (rb := rK) (rem := rem) (pa := pa) (sa := sa) sretPtr curr
      hpl hctx hs.runtimeCtx hm hsp0 hf_le hrem rfl rfl (simdCsEq_of_cs hsimd hcsKpk)) ?_
  sym_open_inv as ⟨r1, hsp1, h19_1, hsimd1⟩
  dsimp only [RustVecVecU8Own]; simp only [↓reduceIte]; sym_open_inv as ⟨pCap, pBuf, _, hpLe, hp63, _, hpNe, _, hpBnd⟩
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (ok_183c_prev (rb0 := rb0) (r1 := r1) (rem := rem) (pa := pa) (sa := sa) (pCap := pCap)
      sretPtr pBuf prev hpl hctx hs.runtimeCtx hm hsp0 hf_le hrem hpLe hp63 hpBnd hsp1 h19_1 hsimd1) ?_
  sym_open_inv as ⟨r2, hsp2, h19_2, h20_2, hsimd2⟩
  rw [regs_eq_of_fields r2 { r2 with sp := rb0.sp - 7408#64, x19 := sretPtr, x20 := pBuf } (h19 := h19_2) (h20 := h20_2) (hsp := hsp2)]
  have hfin350 : ∀ (rE : MachineRegs) (c0 p0 l0 : BitVec 64),
      rE.sp = rb0.sp - 7408#64 → rE.x19 = sretPtr → rE.x26 = resultOkNeg2Word → SimdCsEq rb0 rE →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x350#64)
        (ctx ∗ regsOwn rE ∗ StackBelow (rb0.sp - 7408#64) rem ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit (rb0.sp - 7408#64) 0x80 ∗
          InitiateLocals pl (rb0.sp - 7408#64) remotePtr localPtr sessPtr idPtr bundlePtr ∗
          ptsToU64 ((rb0.sp - 7408#64) + 0x128#64) .full c0 ∗ ptsToU64 (((rb0.sp - 7408#64) + 0x128#64) + 8#64) .full p0 ∗
          ptsToU64 (((rb0.sp - 7408#64) + 0x128#64) + 16#64) .full l0 ∗
          ptsToUninit ((rb0.sp - 7408#64) + 0x140#64) 344 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x298#64) 0x340 ∗
          InitiateWakerSlots pl (rb0.sp - 7408#64) ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x5f0#64) 0x16a0 ∗
          SavedRegs96 ((rb0.sp - 7408#64) + 0x1c90#64) rb0 ∗ m.Heap pa sa ∗ Frame)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out) :=
    fun rE c0 p0 l0 hspE h19E h26E hsimdE => by
      refine reaches_forget_vecHdr24 ((rb0.sp - 7408#64) + 0x128#64) c0 p0 l0 (by sep_frame; exact Entails.rfl) ?_
      have hm128 := uninit_seg ((rb0.sp - 7408#64) + 0x128#64) [24, 344, 0x340] (N := 0x4b0)
      refine Reaches.mono_pre (by rw [hm128]; dsimp only [UninitSegments]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
        (initiate_epilogue_350 (rb := rE) (remotePtr := remotePtr) (localPtr := localPtr)
          (sessPtr := sessPtr) (idPtr := idPtr) (bundlePtr := bundlePtr) (Frame := m.Heap pa sa ∗ Frame)
          hctx hsp0 hf_le hsret_al hsret_48 hspE h19E hsimdE ?_)
      rw [h26E]
      have hunit : ptsToU64 sretPtr .full resultOkNeg2Word ∗
          ptsTo (sretPtr + 8#64) .full (leBytes64 rE.x27 ++ leBytes64 rE.x25 ++ leBytes64 rE.x28 ++ leBytes64 rE.x24 ++ leBytes64 rE.x21) ⊢
          PollReadyUnitResultOwn m.Block sretPtr true := by
        dsimp only [PollReadyUnitResultOwn]; simp only [↓reduceIte]
        refine Entails.trans ?_ (sepExists_intro _ (leBytes64 rE.x27 ++ leBytes64 rE.x25 ++ leBytes64 rE.x28 ++ leBytes64 rE.x24 ++ leBytes64 rE.x21))
        rw [pure_eq_emp ⟨hsret_48, by simp⟩, emp_sepConj]; exact Entails.rfl
      exact Entails.trans (sepConj_mono_left _ hunit) hwand
  sym_steps to 0x18a0; sym_branch hc0
  · have hp0 : pCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mp hc0)
    subst hp0; simp only [↓reduceIte, emp_sepConj]; sym_steps to 0x350; sym_bind_regs rE
    exact Reaches.mono_pre (by sep_perm) (hfin350 rE 0#64 pBuf (BitVec.ofNat 64 prev.length) rfl rfl rfl (simdCsEq_upd hsimd2 rfl))
  · have hp_ne : pCap ≠ 0 := fun h0 => by subst h0; simp at hc0
    simp only [hp_ne, ↓reduceIte]; have _ := hpNe
    sym_steps to 0x18b4; sym_bind_regs rPreF
    rw [regs_eq_of_fields rPreF { rPreF with x1 := BitVec.ofNat 64 (24 * pCap) } (h1 := mul24_bv_eq pCap)]
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (dealloc_no_refund_in_hrm_ctx m pBuf (24 * pCap) pa sa hpl hs.runtimeCtx hm)
    have hcsF := ‹CalleeSavedPreserved _ _›
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_steps to 0x350; sym_bind_regs rE
    exact Reaches.mono_pre (by sep_perm) (hfin350 rE (BitVec.ofNat 64 pCap) pBuf (BitVec.ofNat 64 prev.length) rfl rfl rfl (simdCsEq_upd (simdCsEq_of_cs hsimd2 hcsF) rfl))

/-! ## 5. Sub-Step 4-1 (`+0x14ac..+0x1630`): `get_local_registration_id` Poll -/

set_option maxHeartbeats 400000 in
private theorem initiate_get_local_reg_none_14d8 {TailF Out : SepProp} {rb0 r2 : MachineRegs} {rem pa9 sa9 : Nat}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr futPtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair) (bundle : PreKeyBundleData) (selfS : Bool)
    (sd : ProtoSessionData) (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat) (hrem : 128 + m.mallocStackNeed + m.freeStackNeed ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hkpk_len : bundle.kyberPreKeyPublicRaw.length = 1568)
    (hsp : r2.sp = rb0.sp - 7408#64) (hx19 : r2.x19 = sretPtr)
    (hx20 : r2.x20 = (rb0.sp - 7408#64) + 0x460#64) (hx29 : r2.x29 = (rb0.sp - 7408#64) + 0x1c90#64)
    (hsimd2 : SimdCsEq rb0 r2) (herr_out : PollReadyUnitResultOwn m.Block sretPtr false ∗ m.Heap pa9 sa9 ∗ TailF ⊢ Out) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x14d8#64)
      (ctx ∗ regsOwn r2 ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x80 ∗
        InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗
        InitiateParams45a m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
        SessionStructureOwn m.Block (spF + 0x460#64) .full sd ∗
        ptsToUninit (spF + 0x5b8#64) 1 ∗ ptsToU8 (spF + 0x5b9#64) .full 1#8 ∗ ptsToUninit (spF + 0x5ba#64) 6 ∗
        ptsToU64 (spF + 0x5c0#64) .full (spF + 0x460#64) ∗ ptsToU64 (spF + 0x5c8#64) .full futPtr ∗
        ptsToU64 (spF + 0x5d0#64) .full (pl.atomAddr getLocalRegistrationIdFutVtAtom.id) ∗
        InitiateWakerSlots pl spF ∗ ptsToUninit (spF + 0x5f0#64) 0x1010 ∗
        SignalProtocolErrorAnyOwn m.Block (spF + 0x1600#64) .full ∗ ptsToUninit (spF + 0x1630#64) 0x660 ∗
        BoxedFuture16SelfOwn m.Block futPtr idPtr 1#8 ∗ SavedRegs96 (spF + 0x1c90#64) rb0 ∗ m.Heap pa9 sa9 ∗ TailF)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out) := by
  have hcode := hsInit_ctx_code hctx; have hv_d := hpl.no_veneers handshakeInitiateAtom.id 0x1624
  have hspF_al := (frame_bounds hsp0 hf_le).1; have _ := hcode; have _ := hv_d; dsimp only
  refine reaches_pers_extract hs.vt_get_local_reg ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  rw [regs_eq_of_fields r2 { r2 with
      sp := rb0.sp - 7408#64, x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x460#64,
      x29 := (rb0.sp - 7408#64) + 0x1c90#64 } (h19 := hx19) (h20 := hx20) (h29 := hx29) (hsp := hsp)]
  refine reaches_apply_sub (relocHead_speAny m.Block ((rb0.sp - 7408#64) + 0x1600#64) sretPtr hsret_48) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨wSpe, bs40, hw_nr, hl40⟩; rcases hw_nr with ⟨hw_ne2, hw_ne3⟩
  sep_rw [Entails.of_eq (split_ptsTo_1600_plus_8 (rb0.sp - 7408#64) hl40)]
  dsimp only [ptsToU64]; sym_steps to 0x14e0; sym_branch hne3
  · sym_steps to 0x1608; sym_bind_regs rD0
    refine reaches_opt_drop_1608 (rb := rD0) (rem := rem) hctx hs.fut_drop_noop_ok hspF_al rfl
      (by rw [show rD0.sp = rb0.sp - 7408#64 from rfl]; sep_frame; exact Entails.rfl) fun rD1 hcsD1 => ?_
    rw [show rD0.sp = rb0.sp - 7408#64 from rfl]
    rw [regs_eq_of_fields rD1
      { rD1 with
          sp := rb0.sp - 7408#64, x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x460#64,
          x21 := word64OfBytesLE (bs40.drop 32) 0, x22 := pl.atomAddr getLocalRegistrationIdFutVtAtom.id,
          x23 := futPtr, x24 := word64OfBytesLE (bs40.drop 24) 0, x25 := word64OfBytesLE (bs40.drop 8) 0,
          x26 := wSpe, x27 := word64OfBytesLE bs40 0, x28 := word64OfBytesLE (bs40.drop 16) 0,
          x29 := (rb0.sp - 7408#64) + 0x1c90#64 }
      (h19 := hcsD1.x19_eq) (h20 := hcsD1.x20_eq) (h21 := hcsD1.x21_eq) (h22 := hcsD1.x22_eq)
      (h23 := hcsD1.x23_eq) (h24 := hcsD1.x24_eq) (h25 := hcsD1.x25_eq) (h26 := hcsD1.x26_eq)
      (h27 := hcsD1.x27_eq) (h28 := hcsD1.x28_eq) (h29 := hcsD1.x29_eq) (hsp := hcsD1.sp_eq)]
    refine reaches_forget_boxed16Self futPtr idPtr 1#8 (by sep_frame; exact Entails.rfl) fun hne_fut => ?_
    have _ := hne_fut; sym_steps to 0x1624
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (dealloc_no_refund_in_hrm_ctx m futPtr 16 pa9 sa9 hpl hs.runtimeCtx hm)
    have hcsF := ‹CalleeSavedPreserved _ _›
    (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x162c; sym_branch hne2
    · sym_bind_regs rE
      refine reaches_reset_5c0_3x8 (rb0.sp - 7408#64) (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl)
        (reaches_reset_5f0_poll48 (rb0.sp - 7408#64) hl40 (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_)
      exact Reaches.mono_pre (by sep_perm)
        (initiate_err_184c_live (rb0 := rb0) (rb := rE) (rem := rem) (pa := pa9) (sa := sa9)
          (Frame := ((ptsToU64 sretPtr .full wSpe ∗ ptsTo (sretPtr + 8#64) .full bs40) -∗ SignalProtocolErrorAnyOwn m.Block sretPtr .full) ∗ TailF)
          sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr ourIk ourIdSk baseKp bundle selfS sd prev curr
          hpl hctx hm hs hsp0 hf_le (by omega) hsret_al hsret_48 hkpk_len rfl rfl rfl hw_ne3
          (simdCsEq_of_cs (simdCsEq_of_cs hsimd2 hcsD1) hcsF) (pack_spe_err_wand sretPtr wSpe hl40 herr_out))
    · exact False.elim (neg2_add2_ne_zero_iff hw_ne2 (bne_eq_false_iff_eq.mp hne2))
  · exact False.elim (neg3_add3_ne_zero_iff hw_ne3 (bne_eq_false_iff_eq.mp hne3))

set_option maxHeartbeats 400000 in
private theorem initiate_get_local_reg_some_14d8 {P Keep : SepProp} {rb0 r2 : MachineRegs} {rem pa9 sa9 : Nat}
    {post : BitVec 64 → SepProp} (sretPtr idPtr futPtr : BitVec 64) (localRegId : BitVec 32)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat) (hrem : m.freeStackNeed ≤ rem)
    (hsp : r2.sp = rb0.sp - 7408#64) (hx19 : r2.x19 = sretPtr)
    (hx20 : r2.x20 = (rb0.sp - 7408#64) + 0x460#64) (hx29 : r2.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd2 : SimdCsEq rb0 r2)
    (hpre : P ⊢ let spF := rb0.sp - 7408#64
      ctx ∗ regsOwn r2 ∗ StackBelow spF rem ∗ ptsToU64 (spF + 0x5c0#64) .full (spF + 0x460#64) ∗
        ptsToU64 (spF + 0x5c8#64) .full futPtr ∗ ptsToU64 (spF + 0x5d0#64) .full (pl.atomAddr getLocalRegistrationIdFutVtAtom.id) ∗
        ptsToUninit (spF + 0x5f0#64) 0x1010 ∗ PollReadyU32ResultOwn m.Block (spF + 0x1600#64) (some localRegId) ∗
        ptsToUninit (spF + 0x1630#64) 0x660 ∗ BoxedFuture16SelfOwn m.Block futPtr idPtr 1#8 ∗ m.Heap pa9 sa9 ∗ Keep)
    (hok : ∀ (r12 : MachineRegs), let spF := rb0.sp - 7408#64
      r12.sp = spF → r12.x19 = sretPtr → r12.x20 = spF + 0x460#64 → r12.x27.truncate 32 = localRegId →
      r12.x29 = spF + 0x1c90#64 → SimdCsEq rb0 r12 →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x1630#64)
        (ctx ∗ regsOwn r12 ∗ StackBelow spF rem ∗ ptsToU64 (spF + 0x5c0#64) .full (spF + 0x460#64) ∗
          ptsToUninit (spF + 0x5c8#64) 16 ∗ ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗ m.Heap pa9 sa9 ∗ Keep) post) :
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x14d8#64) P post := by
  have hcode := hsInit_ctx_code hctx; have hv_d := hpl.no_veneers handshakeInitiateAtom.id 0x1624
  have hspF_al := (frame_bounds hsp0 hf_le).1; have _ := hcode; have _ := hv_d; have _ := hrem
  dsimp only at hpre; refine Reaches.mono_pre hpre ?_
  refine reaches_pers_extract hs.vt_get_local_reg ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  dsimp only [PollReadyU32ResultOwn]; sym_open_inv as ⟨tail36, _, hl36⟩
  let bs40 := leBytes32 localRegId ++ tail36
  have hl40 : bs40.length = 40 := by simp [bs40, hl36, show (leBytes32 localRegId).length = 4 from rfl]
  have h1608_40 : (ptsToU32 (((rb0.sp - 7408#64) + 0x1600#64) + 8#64) .full localRegId ∗
      ptsTo (((rb0.sp - 7408#64) + 0x1600#64) + 12#64) .full tail36) = ptsTo ((rb0.sp - 7408#64) + 0x1608#64) .full bs40 := by
    have ha := (ptsTo_append (addr := (rb0.sp - 7408#64) + 0x1608#64) (dq := .full) (bs1 := leBytes32 localRegId) (bs2 := tail36)
      (by simp only [hl36, show (leBytes32 localRegId).length = 4 from rfl]; bv_omega)).symm
    dsimp only [ptsToU32, bs40]; simpa only [show (leBytes32 localRegId).length = 4 from rfl, BitVec.add_assoc, BitVec.reduceAdd] using ha
  sep_rw [Entails.of_eq h1608_40]; sep_rw [Entails.of_eq (split_ptsTo_1608 (rb0.sp - 7408#64) hl40)]
  rw [regs_eq_of_fields r2 { r2 with
      sp := rb0.sp - 7408#64, x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x460#64,
      x29 := (rb0.sp - 7408#64) + 0x1c90#64 } (h19 := hx19) (h20 := hx20) (h29 := hx29) (hsp := hsp)]
  dsimp only [resultOkNeg2Word, ptsToU64]; sym_steps to 0x1608; sym_bind_regs rD0
  refine reaches_opt_drop_1608 (rb := rD0) (rem := rem) hctx hs.fut_drop_noop_ok hspF_al rfl
    (by rw [show rD0.sp = rb0.sp - 7408#64 from rfl]; sep_frame; exact Entails.rfl) fun rD1 hcsD1 => ?_
  rw [show rD0.sp = rb0.sp - 7408#64 from rfl]
  rw [regs_eq_of_fields rD1 { rD1 with
      sp := rb0.sp - 7408#64, x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x460#64,
      x22 := pl.atomAddr getLocalRegistrationIdFutVtAtom.id, x23 := futPtr, x26 := 0xfffffffffffffffe#64,
      x27 := word64OfBytesLE bs40 0, x29 := (rb0.sp - 7408#64) + 0x1c90#64 }
    (h19 := hcsD1.x19_eq) (h20 := hcsD1.x20_eq) (h22 := hcsD1.x22_eq) (h23 := hcsD1.x23_eq)
    (h26 := hcsD1.x26_eq) (h27 := hcsD1.x27_eq) (h29 := hcsD1.x29_eq) (hsp := hcsD1.sp_eq)]
  refine reaches_forget_boxed16Self futPtr idPtr 1#8 (by sep_frame; exact Entails.rfl) fun hne_fut => ?_
  have _ := hne_fut; sym_steps to 0x1624
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (dealloc_no_refund_in_hrm_ctx m futPtr 16 pa9 sa9 hpl hs.runtimeCtx hm)
  have hcsF := ‹CalleeSavedPreserved _ _›
  (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x1630; sym_bind_regs r12
  refine reaches_forget_u64 ((rb0.sp - 7408#64) + 0x5c8#64) futPtr (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl)
    (reaches_forget_u64 ((rb0.sp - 7408#64) + 0x5d0#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl)
      (reaches_merge_uninit ((rb0.sp - 7408#64) + 0x5c8#64) 8 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
        (reaches_reset_5f0_poll48 (rb0.sp - 7408#64) hl40 (by dsimp only [resultOkNeg2Word, ptsToU64]; sep_frame; exact Entails.rfl) ?_)))
  exact Reaches.mono_pre (by dsimp only [ptsToU64]; sep_perm)
    (hok r12 rfl rfl rfl (word64_truncate32_leBytes32_append localRegId (by omega)) rfl (simdCsEq_of_cs (simdCsEq_of_cs hsimd2 hcsD1) hcsF))

set_option maxHeartbeats 400000 in
private theorem initiate_get_local_reg_14ac_to_1630 {Frame Out : SepProp} {rb0 r11 : MachineRegs} {rem pa8 sa8 : Nat}
    {dqIdOwn dqFs : Dfrac} {entries : FsPath → Option FsEntry} {chIdOwn : DirChanges}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair) (bundle : PreKeyBundleData) (selfS : Bool)
    (sd : ProtoSessionData) (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 128 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hkpk_len : bundle.kyberPreKeyPublicRaw.length = 1568) (hv_reg : DirValidRead entries [] chIdOwn regIdFileBytes)
    (hpa8 : 132224 + sops.pollPhys ≤ pa8) (hsa8 : 32 + sops.pollSlots ≤ sa8)
    (hsp : r11.sp = rb0.sp - 7408#64) (hx19 : r11.x19 = sretPtr)
    (hx20 : r11.x20 = (rb0.sp - 7408#64) + 0x460#64) (hx29 : r11.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 r11)
    (herr : evalGetLocalRegId entries chIdOwn = none → ∀ pa' sa',
      pa8 - (132224 + sops.pollPhys) ≤ pa' → sa8 - (32 + sops.pollSlots) ≤ sa' →
      PollReadyUnitResultOwn m.Block sretPtr false ∗ DirOwn m.Block idPtr 1#64 0 dqIdOwn chIdOwn ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa' sa' ∗ Frame ⊢ Out)
    (hok : ∀ (localRegId : BitVec 32) pa9 sa9 (r12 : MachineRegs), let spF := rb0.sp - 7408#64
      evalGetLocalRegId entries chIdOwn = some localRegId →
      pa8 - (132224 + sops.pollPhys) ≤ pa9 → sa8 - (32 + sops.pollSlots) ≤ sa9 →
      r12.sp = spF → r12.x19 = sretPtr → r12.x20 = spF + 0x460#64 → r12.x27.truncate 32 = localRegId →
      r12.x29 = spF + 0x1c90#64 → SimdCsEq rb0 r12 →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x1630#64)
        (ctx ∗ regsOwn r12 ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x80 ∗
          InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
          SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗
          InitiateParams45a m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
          SessionStructureOwn m.Block (spF + 0x460#64) .full sd ∗
          ptsToUninit (spF + 0x5b8#64) 1 ∗ ptsToU8 (spF + 0x5b9#64) .full 1#8 ∗ ptsToUninit (spF + 0x5ba#64) 6 ∗
          ptsToU64 (spF + 0x5c0#64) .full (spF + 0x460#64) ∗ ptsToUninit (spF + 0x5c8#64) 16 ∗
          InitiateWakerSlots pl spF ∗ ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗ SavedRegs96 (spF + 0x1c90#64) rb0 ∗
          DirOwn m.Block idPtr 1#64 0 dqIdOwn chIdOwn ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa9 sa9 ∗ Frame)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out)) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x14ac#64)
      (ctx ∗ regsOwn r11 ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x80 ∗
        InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗
        InitiateParams45a m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
        SessionStructureOwn m.Block (spF + 0x460#64) .full sd ∗
        ptsToUninit (spF + 0x5b8#64) 1 ∗ ptsToU8 (spF + 0x5b9#64) .full 1#8 ∗ ptsToUninit (spF + 0x5ba#64) 6 ∗
        ptsToUninit (spF + 0x5c0#64) 24 ∗ InitiateWakerSlots pl spF ∗ ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗
        SavedRegs96 (spF + 0x1c90#64) rb0 ∗ DirOwn m.Block idPtr 1#64 0 dqIdOwn chIdOwn ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa8 sa8 ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out) := by
  have hcode := hsInit_ctx_code hctx
  have ⟨hspF_al, _, _, _, _, h1600_al, _, h1600_48, _, _⟩ := frame_bounds hsp0 hf_le
  have h5c0 : ptsToUninit ((rb0.sp - 7408#64) + 0x5c0#64) 24 =
      (ptsToUninit ((rb0.sp - 7408#64) + 0x5c0#64) 8 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x5c8#64) 8 ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x5d0#64) 8) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using uninit_seg ((rb0.sp - 7408#64) + 0x5c0#64) [8, 8, 8]
  have h5f0 : ptsToUninit ((rb0.sp - 7408#64) + 0x5f0#64) 0x16a0 =
      (ptsToUninit ((rb0.sp - 7408#64) + 0x5f0#64) 0x1010 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1600#64) 48 ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x1630#64) 0x660) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using uninit_seg ((rb0.sp - 7408#64) + 0x5f0#64) [0x1010, 48, 0x660]
  have _ := hcode; dsimp only
  have hm16p : mallocPhysCost 16 = 131840 := by decide
  have hm16s : mallocSlotsCost 16 = 32 := by decide
  have hpa16 : mallocPhysCost 16 ≤ pa8 := by omega
  have hsa16 : mallocSlotsCost 16 ≤ sa8 := by omega
  refine reaches_pers_extract (vt_slot_get_local_reg hctx) ?_; sym_open_inv
  sep_rw [Entails.of_eq h5c0]; sep_rw [Entails.of_eq h5f0]
  rw [regs_eq_of_fields r11 { r11 with
      sp := rb0.sp - 7408#64, x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x460#64,
      x29 := (rb0.sp - 7408#64) + 0x1c90#64 } (h19 := hx19) (h20 := hx20) (h29 := hx29) (hsp := hsp)]
  dsimp only [InitiateLocals]; sym_steps to 0x14b8; sym_step; sym_bind_regs rCall1
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  refine reaches_blr_call (rb := rCall1) (cap := rem) (nextPc := pl.atomAddr handshakeInitiateAtom.id + 0x14bc#64)
    (hs.get_local_reg_ok idPtr pa8 sa8) hspF_al rfl (by dsimp [getLocalRegistrationIdSpec, boxed16SelfTraitSpec]; omega)
    (by dsimp only [getLocalRegistrationIdSpec, boxed16SelfTraitSpec]
        rw [show rCall1.sp = rb0.sp - 7408#64 from rfl, pure_eq_emp ⟨rfl, hpa16, hsa16⟩, emp_sepConj]; sep_frame; exact Entails.rfl)
    fun r1 hcs1 => ?_
  rw [show rCall1.sp = rb0.sp - 7408#64 from rfl]
  dsimp only [getLocalRegistrationIdSpec, boxed16SelfTraitSpec]; sym_open_inv as ⟨hvt1⟩
  refine reaches_pers_extract hs.vt_get_local_reg ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  rw [regs_eq_of_fields r1 { r1 with
      sp := rb0.sp - 7408#64, x1 := pl.atomAddr getLocalRegistrationIdFutVtAtom.id,
      x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x460#64, x29 := (rb0.sp - 7408#64) + 0x1c90#64 }
    (h1 := hvt1) (h19 := hcs1.x19_eq) (h20 := hcs1.x20_eq) (h29 := hcs1.x29_eq) (hsp := hcs1.sp_eq)]
  sym_steps to 0x14d4; sym_step; sym_bind_regs rCall2
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  refine reaches_blr_call (rb := rCall2) (cap := rem) (nextPc := pl.atomAddr handshakeInitiateAtom.id + 0x14d8#64)
    (hs.poll_get_local_reg_ok ((rb0.sp - 7408#64) + 0x1600#64) r1.x0 idPtr dqIdOwn dqFs entries chIdOwn
      (pa8 - mallocPhysCost 16) (sa8 - mallocSlotsCost 16))
    hspF_al rfl (by dsimp [getLocalRegistrationIdPollSpec]; omega)
    (by dsimp only [getLocalRegistrationIdPollSpec]
        rw [show rCall2.sp = rb0.sp - 7408#64 from rfl,
          pure_eq_emp ⟨rfl, rfl, h1600_al, h1600_48, hv_reg, by omega, by omega⟩, emp_sepConj]; sep_frame; exact Entails.rfl)
    fun r2 hcs2 => ?_
  rw [show rCall2.sp = rb0.sp - 7408#64 from rfl]
  dsimp only [getLocalRegistrationIdPollSpec]; sym_open_inv as ⟨pa9, sa9, hpa9, hsa9⟩
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  have hsimd2 : SimdCsEq rb0 r2 := simdCsEq_of_cs (simdCsEq_of_cs hsimd hcs1) hcs2
  cases hreg : evalGetLocalRegId entries chIdOwn with
  | none =>
    dsimp only [PollReadyU32ResultOwn]
    exact Reaches.mono_pre (by dsimp only [InitiateLocals, ptsToU64]; sep_perm)
      (initiate_get_local_reg_none_14d8 (rb0 := rb0) (r2 := r2) (rem := rem) (pa9 := pa9) (sa9 := sa9)
        (TailF := DirOwn m.Block idPtr 1#64 0 dqIdOwn chIdOwn ∗ openatCap ∗ fsEntries dqFs entries ∗ Frame)
        sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr r1.x0 ourIk ourIdSk baseKp bundle selfS sd prev curr
        hpl hctx hm hs hsp0 hf_le (by omega) hsret_al hsret_48 hkpk_len hcs2.sp_eq hcs2.x19_eq hcs2.x20_eq hcs2.x29_eq hsimd2
        (Entails.trans (by sep_perm) (herr hreg pa9 sa9 (by omega) (by omega))))
  | some localRegId =>
    exact initiate_get_local_reg_some_14d8 (rb0 := rb0) (r2 := r2) (rem := rem) (pa9 := pa9) (sa9 := sa9)
      sretPtr idPtr r1.x0 localRegId hpl hctx hm hs hsp0 hf_le (by omega) hcs2.sp_eq hcs2.x19_eq hcs2.x20_eq hcs2.x29_eq hsimd2
      (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl)
      fun r12 hsp12 h19_12 h20_12 h27_12 h29_12 hsimd12 => Reaches.mono_pre (by dsimp only [InitiateLocals]; sep_perm)
        (hok localRegId pa9 sa9 r12 hreg (by omega) (by omega) hsp12 h19_12 h20_12 h27_12 h29_12 hsimd12)

/-! ## 6. Sub-Step 4-2 (`+0x1630..+0x1730`): Registration-ID Stores & `save_identity` Poll -/

set_option maxHeartbeats 400000 in
private theorem initiate_save_id_finish_1674_to_1730 {P Rest : SepProp} {rb0 r2 : MachineRegs} {rem pa10 sa10 : Nat}
    {bChanged : Bool} {post : BitVec 64 → SepProp} (sretPtr remotePtr idPtr bundlePtr futPtr : BitVec 64)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat) (hrem : m.freeStackNeed ≤ rem)
    (hsp : r2.sp = rb0.sp - 7408#64) (hx19 : r2.x19 = sretPtr)
    (hx20 : r2.x20 = (rb0.sp - 7408#64) + 0x460#64) (hx29 : r2.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd2 : SimdCsEq rb0 r2)
    (hpre : P ⊢ let spF := rb0.sp - 7408#64
      ctx ∗ regsOwn r2 ∗ StackBelow spF rem ∗ ptsToU64 (spF + 0x5c0#64) .full futPtr ∗
        ptsToU64 (spF + 0x5c8#64) .full (pl.atomAddr saveIdentityFutVtAtom.id) ∗ ptsToUninit (spF + 0x5d0#64) 8 ∗
        ptsToUninit (spF + 0x5f0#64) 0x1010 ∗ PollReadyBoolResultOwn m.Block (spF + 0x1600#64) (some bChanged) ∗
        ptsToUninit (spF + 0x1630#64) 0x660 ∗
        BoxedFuture32Ptr3Own m.Block futPtr idPtr remotePtr (bundlePtr + 0x78#64) 1#8 ∗ m.Heap pa10 sa10 ∗ Rest)
    (hok : ∀ (r13 : MachineRegs), let spF := rb0.sp - 7408#64
      r13.sp = spF → r13.x19 = sretPtr → r13.x20 = spF + 0x460#64 → r13.x29 = spF + 0x1c90#64 → SimdCsEq rb0 r13 →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x1730#64)
        (ctx ∗ regsOwn r13 ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x5c0#64) 24 ∗
          ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗ m.Heap pa10 sa10 ∗ Rest) post) :
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x1674#64) P post := by
  have hcode := hsInit_ctx_code hctx; have hv_d := hpl.no_veneers handshakeInitiateAtom.id 0x1724
  have hspF_al := (frame_bounds hsp0 hf_le).1; have _ := hcode; have _ := hv_d; have _ := hrem
  dsimp only at hpre; refine Reaches.mono_pre hpre ?_
  refine reaches_pers_extract hs.vt_save_identity ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  dsimp only [PollReadyBoolResultOwn]; sym_open_inv as ⟨tail39, _, hl39⟩
  let bFlag : BitVec 8 := if bChanged then 1#8 else 0#8
  let bs40 := [bFlag] ++ tail39
  have hl40 : bs40.length = 40 := by simp [bs40, hl39]
  have h1608_40 : (ptsToU8 (((rb0.sp - 7408#64) + 0x1600#64) + 8#64) .full bFlag ∗
      ptsTo (((rb0.sp - 7408#64) + 0x1600#64) + 9#64) .full tail39) = ptsTo ((rb0.sp - 7408#64) + 0x1608#64) .full bs40 := by
    have ha := (ptsTo_append (addr := (rb0.sp - 7408#64) + 0x1608#64) (dq := .full) (bs1 := [bFlag]) (bs2 := tail39) (by simp only [List.length_singleton, hl39]; bv_omega)).symm
    dsimp only [ptsToU8, bs40]; simpa only [List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd] using ha
  sep_rw [Entails.of_eq h1608_40]; sep_rw [Entails.of_eq (split_ptsTo_1608 (rb0.sp - 7408#64) hl40)]
  rw [regs_eq_of_fields r2 { r2 with
      sp := rb0.sp - 7408#64, x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x460#64,
      x29 := (rb0.sp - 7408#64) + 0x1c90#64 } (h19 := hx19) (h20 := hx20) (h29 := hx29) (hsp := hsp)]
  dsimp only [resultOkNeg2Word, ptsToU64]; sym_steps to 0x1708; sym_bind_regs rD0
  refine reaches_opt_drop_1708 (rb := rD0) (rem := rem) hctx hs.fut_drop_noop_ok hspF_al rfl
    (by rw [show rD0.sp = rb0.sp - 7408#64 from rfl]; sep_frame; exact Entails.rfl) fun rD1 hcsD1 => ?_
  rw [show rD0.sp = rb0.sp - 7408#64 from rfl]
  rw [regs_eq_of_fields rD1 { rD1 with
      sp := rb0.sp - 7408#64, x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x460#64,
      x22 := pl.atomAddr saveIdentityFutVtAtom.id, x23 := futPtr, x26 := 0xfffffffffffffffe#64, x29 := (rb0.sp - 7408#64) + 0x1c90#64 }
    (h19 := hcsD1.x19_eq) (h20 := hcsD1.x20_eq) (h22 := hcsD1.x22_eq) (h23 := hcsD1.x23_eq)
    (h26 := hcsD1.x26_eq) (h29 := hcsD1.x29_eq) (hsp := hcsD1.sp_eq)]
  refine reaches_forget_boxed32Ptr3 futPtr idPtr remotePtr (bundlePtr + 0x78#64) 1#8 (by sep_frame; exact Entails.rfl) fun hne_fut => ?_
  have _ := hne_fut; sym_steps to 0x1724
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (dealloc_no_refund_in_hrm_ctx m futPtr 32 pa10 sa10 hpl hs.runtimeCtx hm)
  have hcsF := ‹CalleeSavedPreserved _ _›
  (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x1730; sym_bind_regs r13
  refine reaches_reset_5c0_2x8 (rb0.sp - 7408#64) (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl)
    (reaches_reset_5f0_poll48 (rb0.sp - 7408#64) hl40 (by dsimp only [resultOkNeg2Word, ptsToU64]; sep_frame; exact Entails.rfl) ?_)
  exact Reaches.mono_pre (by sep_perm) (hok r13 rfl rfl rfl rfl (simdCsEq_of_cs (simdCsEq_of_cs hsimd2 hcsD1) hcsF))

set_option maxHeartbeats 400000 in
private theorem initiate_save_id_1630_to_1730 {Keep : SepProp} {rb0 r12 : MachineRegs} {rem pa9 sa9 : Nat}
    {dqR dqB dqFs : Dfrac} {entries : FsPath → Option FsEntry} {rName : List (BitVec 8)} {rDev : BitVec 8}
    {chIdPeers : DirChanges} {peerOpt : Option IdentityKey} {post : BitVec 64 → SepProp}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr : BitVec 64)
    (ctBs sendRk pqState : List (BitVec 8)) (ourIk : IdentityKey) (basePub : PublicKey) (sendKp : KeyPair)
    (bundle : PreKeyBundleData) (ck sendCk : ChainKey) (localRegId : BitVec 32)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 48 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem)
    (hid_80 : idPtr.toNat + 80 ≤ 2 ^ 64) (hrn_len : rName.length ≤ 8180) (hpeers_cap : chIdPeers.length ≤ 64)
    (hv_peers : DirValidRead entries identitiesDirBytes chIdPeers rName) (hpeer : evalPeerIdentity entries chIdPeers rName = some peerOpt)
    (hpa9 : 132608 + sops.pollPhys ≤ pa9) (hsa9 : 32 + sops.pollSlots ≤ sa9)
    (hsp : r12.sp = rb0.sp - 7408#64) (hx19 : r12.x19 = sretPtr)
    (hx20 : r12.x20 = (rb0.sp - 7408#64) + 0x460#64) (hx27 : r12.x27.truncate 32 = localRegId)
    (hx29 : r12.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 r12)
    (hok : ∀ pa10 sa10 (r13 : MachineRegs), let spF := rb0.sp - 7408#64
      pa9 - (132608 + sops.pollPhys) ≤ pa10 → sa9 - (32 + sops.pollSlots) ≤ sa10 →
      r13.sp = spF → r13.x19 = sretPtr → r13.x20 = spF + 0x460#64 → r13.x29 = spF + 0x1c90#64 → SimdCsEq rb0 r13 →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x1730#64)
        (ctx ∗ regsOwn r13 ∗ StackBelow spF rem ∗ InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
          SessionStructureOwn m.Block (spF + 0x460#64) .full (initBuildSessionState ourIk bundle basePub sendKp sendRk ck sendCk pqState ctBs localRegId) ∗
          ptsToU8 (spF + 0x5b9#64) .full 1#8 ∗ ptsToUninit (spF + 0x5c0#64) 24 ∗
          InitiateWakerSlots pl spF ∗ ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗
          CliAddressOwn m.Block remotePtr dqR rName rDev ∗
          DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full
            (dirUpsert chIdPeers rName bundle.identityKey.publicKey.serialize) ∗
          PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa10 sa10 ∗ Keep) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x1630#64)
      (ctx ∗ regsOwn r12 ∗ StackBelow spF rem ∗ InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        SessionStructureOwn m.Block (spF + 0x460#64) .full (initPreRegSessionState ourIk bundle basePub sendKp sendRk ck sendCk pqState ctBs) ∗
        ptsToU8 (spF + 0x5b9#64) .full 1#8 ∗ ptsToU64 (spF + 0x5c0#64) .full (spF + 0x460#64) ∗ ptsToUninit (spF + 0x5c8#64) 16 ∗
        InitiateWakerSlots pl spF ∗ ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa9 sa9 ∗ Keep) post := by
  have hcode := hsInit_ctx_code hctx
  have ⟨hspF_al, _, _, _, _, h1600_al, _, h1600_48, _, _⟩ := frame_bounds hsp0 hf_le
  have h5c8 : ptsToUninit ((rb0.sp - 7408#64) + 0x5c8#64) 16 =
      (ptsToUninit ((rb0.sp - 7408#64) + 0x5c8#64) 8 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x5d0#64) 8) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using uninit_seg ((rb0.sp - 7408#64) + 0x5c8#64) [8, 8]
  have h5f0 : ptsToUninit ((rb0.sp - 7408#64) + 0x5f0#64) 0x16a0 =
      (ptsToUninit ((rb0.sp - 7408#64) + 0x5f0#64) 0x1010 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1600#64) 48 ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x1630#64) 0x660) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using uninit_seg ((rb0.sp - 7408#64) + 0x5f0#64) [0x1010, 48, 0x660]
  have _ := hcode; dsimp only
  have hm32p : mallocPhysCost 32 = 132608 := by decide
  have hm32s : mallocSlotsCost 32 = 32 := by decide
  have hpa32 : mallocPhysCost 32 ≤ pa9 := by omega
  have hsa32 : mallocSlotsCost 32 ≤ sa9 := by omega
  refine reaches_pers_extract (vt_slot_save_identity hctx) ?_; sym_open_inv
  refine reaches_apply_sub (sessionStructure_set_regs_460_lens m.Block (rb0.sp - 7408#64)
    (initPreRegSessionState ourIk bundle basePub sendKp sendRk ck sendCk pqState ctBs) bundle.registrationId localRegId) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨h460_bnd⟩; have _ := h460_bnd
  refine reaches_apply_sub (preKeyBundleOwn_ids_reg_ik_lens m.Block bundlePtr dqB bundle) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨hbnd_bundle⟩; have _ := hbnd_bundle
  refine reaches_apply_sub (cliAddressOwn_as_ref m.Block remotePtr dqR rName rDev) (by sep_frame; exact Entails.rfl) ?_
  sep_rw [Entails.of_eq h5c8]; sep_rw [Entails.of_eq h5f0]; dsimp only [InitiateLocals]
  have hslots := save_id_slots_eq pl (rb0.sp - 7408#64) remotePtr localPtr idPtr bundlePtr
  refine reaches_apply_sub (Entails.of_eq hslots) (by sep_frame; exact Entails.rfl) ?_
  rw [regs_eq_of_fields r12 { r12 with
      sp := rb0.sp - 7408#64, x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x460#64,
      x29 := (rb0.sp - 7408#64) + 0x1c90#64 } (h19 := hx19) (h20 := hx20) (h29 := hx29) (hsp := hsp)]
  sym_steps to 0x1654; sym_step; sym_bind_regs rCall1
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  refine reaches_blr_call (rb := rCall1) (cap := rem) (nextPc := pl.atomAddr handshakeInitiateAtom.id + 0x1658#64)
    (hs.save_identity_ok idPtr remotePtr (bundlePtr + 0x78#64) pa9 sa9) hspF_al rfl (by dsimp [saveIdentitySpec, boxed32Ptr3TraitSpec]; omega)
    (by dsimp only [saveIdentitySpec, boxed32Ptr3TraitSpec]
        rw [show rCall1.sp = rb0.sp - 7408#64 from rfl, pure_eq_emp ⟨rfl, rfl, rfl, hpa32, hsa32⟩, emp_sepConj]; sep_frame; exact Entails.rfl)
    fun r1 hcs1 => ?_
  rw [show rCall1.sp = rb0.sp - 7408#64 from rfl]
  dsimp only [saveIdentitySpec, boxed32Ptr3TraitSpec]; sym_open_inv as ⟨hvt1⟩
  refine reaches_pers_extract hs.vt_save_identity ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  have hpack_sd : (ptsTo ((rb0.sp - 7408#64) + 0x5b0#64) .full (leBytes32 bundle.registrationId) ∗
      ptsTo ((rb0.sp - 7408#64) + 0x5b4#64) .full (leBytes32 (r12.x27.truncate 32)) ∗
      ((ptsToU32 ((rb0.sp - 7408#64) + 0x5b0#64) .full bundle.registrationId ∗ ptsToU32 ((rb0.sp - 7408#64) + 0x5b4#64) .full localRegId) -∗
        SessionStructureOwn m.Block ((rb0.sp - 7408#64) + 0x460#64) .full (initBuildSessionState ourIk bundle basePub sendKp sendRk ck sendCk pqState ctBs localRegId))) ⊢
      SessionStructureOwn m.Block ((rb0.sp - 7408#64) + 0x460#64) .full (initBuildSessionState ourIk bundle basePub sendKp sendRk ck sendCk pqState ctBs localRegId) := by
    rw [hx27]; dsimp only [ptsToU32]; exact Entails.trans (by rw [← sepConj_assoc]; exact Entails.rfl) (sepImp_mp_swap _ _)
  refine reaches_apply_sub hpack_sd (by dsimp only [initPreRegSessionState]; sep_frame; exact Entails.rfl) ?_
  rw [regs_eq_of_fields r1 { r1 with
      sp := rb0.sp - 7408#64, x1 := pl.atomAddr saveIdentityFutVtAtom.id,
      x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x460#64, x29 := (rb0.sp - 7408#64) + 0x1c90#64 }
    (h1 := hvt1) (h19 := hcs1.x19_eq) (h20 := hcs1.x20_eq) (h29 := hcs1.x29_eq) (hsp := hcs1.sp_eq)]
  refine reaches_forget_u64 ((rb0.sp - 7408#64) + 0x5c0#64) _ (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x1670; sym_step; sym_bind_regs rCall2
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  refine reaches_blr_call (rb := rCall2) (cap := rem) (nextPc := pl.atomAddr handshakeInitiateAtom.id + 0x1674#64)
    (hs.poll_save_identity_ok ((rb0.sp - 7408#64) + 0x1600#64) r1.x0 idPtr remotePtr (bundlePtr + 0x78#64)
      dqR dqB dqFs entries chIdPeers rName rDev bundle.identityKey (pa9 - mallocPhysCost 32) (sa9 - mallocSlotsCost 32))
    hspF_al rfl (by dsimp [saveIdentityPollSpec]; omega)
    (by dsimp only [saveIdentityPollSpec]
        rw [show rCall2.sp = rb0.sp - 7408#64 from rfl,
          pure_eq_emp ⟨rfl, rfl, h1600_al, h1600_48, hid_80, hrn_len, hpeers_cap, hv_peers, by omega, by omega⟩, emp_sepConj]; sep_frame; exact Entails.rfl)
    fun r2 hcs2 => ?_
  rw [show rCall2.sp = rb0.sp - 7408#64 from rfl]
  dsimp only [saveIdentityPollSpec]; rw [hpeer]; dsimp only; sym_open_inv as ⟨pa10, sa10, hpa10, hsa10⟩
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  refine reaches_apply_sub (Entails.of_eq hslots.symm) (by sep_frame; exact Entails.rfl)
    (reaches_apply_sub (sepImp_mp_swap (CliAddressRef m.Block remotePtr dqR rName rDev) (CliAddressOwn m.Block remotePtr dqR rName rDev)) (by sep_frame; exact Entails.rfl)
      (reaches_apply_sub (sepImp_mp_swap (ptsToU32 (bundlePtr + 0x38#64) dqB bundle.signedPreKeyId ∗ ptsToU32 (bundlePtr + 0x68#64) dqB bundle.kyberPreKeyId ∗
          IdentityKeyAt (bundlePtr + 0x78#64) dqB bundle.identityKey ∗ ptsToU32 (bundlePtr + 0x98#64) dqB bundle.registrationId)
        (PreKeyBundleOwn m.Block bundlePtr dqB bundle)) (by sep_frame; exact Entails.rfl) ?_))
  exact initiate_save_id_finish_1674_to_1730 (rb0 := rb0) (r2 := r2) (rem := rem) (pa10 := pa10) (sa10 := sa10)
    sretPtr remotePtr idPtr bundlePtr r1.x0 hpl hctx hm hs hsp0 hf_le (by omega)
    hcs2.sp_eq hcs2.x19_eq hcs2.x20_eq hcs2.x29_eq (simdCsEq_of_cs (simdCsEq_of_cs hsimd hcs1) hcs2)
    (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl)
    fun r13 hsp13 h19_13 h20_13 h29_13 hsimd13 => Reaches.mono_pre (by dsimp only [InitiateLocals]; sep_perm)
      (hok pa10 sa10 r13 (by omega) (by omega) hsp13 h19_13 h20_13 h29_13 hsimd13)

/-! ## 7. Sub-Step 4-3 (`+0x1730..+0x18bc`): `promote_state` + `store_session` Poll & Cleanup -/

set_option maxHeartbeats 400000 in
private theorem initiate_store_none_178c {TailF Out : SepProp} {rb0 r2 : MachineRegs} {rem pa12 sa12 : Nat}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr futPtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair) (bundle : PreKeyBundleData) (selfS : Bool)
    (prev' : List (List (BitVec 8))) (curr' : Option ProtoSessionData)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat) (hrem : 128 + m.mallocStackNeed + m.freeStackNeed ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hkpk_len : bundle.kyberPreKeyPublicRaw.length = 1568)
    (hsp : r2.sp = rb0.sp - 7408#64) (hx19 : r2.x19 = sretPtr) (hx29 : r2.x29 = (rb0.sp - 7408#64) + 0x1c90#64)
    (hsimd2 : SimdCsEq rb0 r2) (herr_out : PollReadyUnitResultOwn m.Block sretPtr false ∗ m.Heap pa12 sa12 ∗ TailF ⊢ Out) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x178c#64)
      (ctx ∗ regsOwn r2 ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x80 ∗
        InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev' curr' ∗
        InitiateParams45a m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
        ptsToUninit (spF + 0x460#64) 344 ∗ ptsToUninit (spF + 0x5b8#64) 1 ∗ ptsToU8 (spF + 0x5b9#64) .full 0#8 ∗
        ptsToUninit (spF + 0x5ba#64) 6 ∗ ptsToU64 (spF + 0x5c0#64) .full futPtr ∗
        ptsToU64 (spF + 0x5c8#64) .full (pl.atomAddr storeSessionFutVtAtom.id) ∗ ptsToUninit (spF + 0x5d0#64) 8 ∗
        InitiateWakerSlots pl spF ∗ ptsToUninit (spF + 0x5f0#64) 0x1010 ∗
        SignalProtocolErrorAnyOwn m.Block (spF + 0x1600#64) .full ∗ ptsToUninit (spF + 0x1630#64) 0x660 ∗
        BoxedFuture32Ptr3Own m.Block futPtr sessPtr remotePtr (spF + 0x128#64) 1#8 ∗
        SavedRegs96 (spF + 0x1c90#64) rb0 ∗ m.Heap pa12 sa12 ∗ TailF)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out) := by
  have hcode := hsInit_ctx_code hctx; have hv_d := hpl.no_veneers handshakeInitiateAtom.id 0x1800
  have hspF_al := (frame_bounds hsp0 hf_le).1; have _ := hcode; have _ := hv_d; dsimp only
  refine reaches_pers_extract hs.vt_store_session ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  refine reaches_apply_sub (relocHead_speAny m.Block ((rb0.sp - 7408#64) + 0x1600#64) sretPtr hsret_48) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨wSpe, bs40, hw_nr, hl40⟩; rcases hw_nr with ⟨hw_ne2, hw_ne3⟩
  sep_rw [Entails.of_eq (split_ptsTo_1600_plus_8 (rb0.sp - 7408#64) hl40)]
  rw [regs_eq_of_fields r2 { r2 with sp := rb0.sp - 7408#64, x19 := sretPtr, x29 := (rb0.sp - 7408#64) + 0x1c90#64 } (h19 := hx19) (h29 := hx29) (hsp := hsp)]
  dsimp only [ptsToU64]; sym_steps to 0x1794; sym_branch hne3
  · sym_steps to 0x17e4; sym_bind_regs rD0
    refine reaches_opt_drop_17e4 (rb := rD0) (rem := rem) hctx hs.fut_drop_noop_ok hspF_al rfl
      (by rw [show rD0.sp = rb0.sp - 7408#64 from rfl]; sep_frame; exact Entails.rfl) fun rD1 hcsD1 => ?_
    rw [show rD0.sp = rb0.sp - 7408#64 from rfl]
    rw [regs_eq_of_fields rD1
      { rD1 with
          sp := rb0.sp - 7408#64, x19 := sretPtr,
          x21 := word64OfBytesLE (bs40.drop 32) 0, x22 := pl.atomAddr storeSessionFutVtAtom.id,
          x23 := futPtr, x24 := word64OfBytesLE (bs40.drop 24) 0, x25 := word64OfBytesLE (bs40.drop 8) 0,
          x26 := wSpe, x27 := word64OfBytesLE bs40 0, x28 := word64OfBytesLE (bs40.drop 16) 0,
          x29 := (rb0.sp - 7408#64) + 0x1c90#64 }
      (h19 := hcsD1.x19_eq) (h21 := hcsD1.x21_eq) (h22 := hcsD1.x22_eq) (h23 := hcsD1.x23_eq)
      (h24 := hcsD1.x24_eq) (h25 := hcsD1.x25_eq) (h26 := hcsD1.x26_eq) (h27 := hcsD1.x27_eq)
      (h28 := hcsD1.x28_eq) (h29 := hcsD1.x29_eq) (hsp := hcsD1.sp_eq)]
    refine reaches_forget_boxed32Ptr3 futPtr sessPtr remotePtr ((rb0.sp - 7408#64) + 0x128#64) 1#8 (by sep_frame; exact Entails.rfl) fun hne_fut => ?_
    have _ := hne_fut; sym_steps to 0x1800
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (dealloc_no_refund_in_hrm_ctx m futPtr 32 pa12 sa12 hpl hs.runtimeCtx hm)
    have hcsF := ‹CalleeSavedPreserved _ _›
    (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x1808; sym_branch hne2
    · sym_bind_regs rE
      refine reaches_reset_5c0_2x8 (rb0.sp - 7408#64) (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl)
        (reaches_reset_5f0_poll48 (rb0.sp - 7408#64) hl40 (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_)
      exact Reaches.mono_pre (by sep_perm)
        (initiate_err_184c_dropped (rb0 := rb0) (rb := rE) (rem := rem) (pa := pa12) (sa := sa12)
          (Frame := ((ptsToU64 sretPtr .full wSpe ∗ ptsTo (sretPtr + 8#64) .full bs40) -∗ SignalProtocolErrorAnyOwn m.Block sretPtr .full) ∗ TailF)
          sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr ourIk ourIdSk baseKp bundle selfS prev' curr'
          hpl hctx hm hs hsp0 hf_le (by omega) hsret_al hsret_48 hkpk_len rfl rfl hw_ne3
          (simdCsEq_of_cs (simdCsEq_of_cs hsimd2 hcsD1) hcsF) (pack_spe_err_wand sretPtr wSpe hl40 herr_out))
    · exact False.elim (neg2_add2_ne_zero_iff hw_ne2 (bne_eq_false_iff_eq.mp hne2))
  · exact False.elim (neg3_add3_ne_zero_iff hw_ne3 (bne_eq_false_iff_eq.mp hne3))

set_option maxHeartbeats 400000 in
private theorem initiate_store_some_178c {TailF Out : SepProp} {rb0 r2 : MachineRegs} {rem pa12 sa12 : Nat}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr futPtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair) (bundle : PreKeyBundleData) (selfS : Bool)
    (prev' : List (List (BitVec 8))) (curr' : Option ProtoSessionData)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat) (hrem : 128 + m.mallocStackNeed + m.freeStackNeed ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hkpk_len : bundle.kyberPreKeyPublicRaw.length = 1568)
    (hsp : r2.sp = rb0.sp - 7408#64) (hx19 : r2.x19 = sretPtr) (hx29 : r2.x29 = (rb0.sp - 7408#64) + 0x1c90#64)
    (hsimd2 : SimdCsEq rb0 r2) (hok_out : PollReadyUnitResultOwn m.Block sretPtr true ∗ m.Heap pa12 sa12 ∗ TailF ⊢ Out) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x178c#64)
      (ctx ∗ regsOwn r2 ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x80 ∗
        InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev' curr' ∗
        InitiateParams45a m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
        ptsToUninit (spF + 0x460#64) 344 ∗ ptsToUninit (spF + 0x5b8#64) 1 ∗ ptsToU8 (spF + 0x5b9#64) .full 0#8 ∗
        ptsToUninit (spF + 0x5ba#64) 6 ∗ ptsToU64 (spF + 0x5c0#64) .full futPtr ∗
        ptsToU64 (spF + 0x5c8#64) .full (pl.atomAddr storeSessionFutVtAtom.id) ∗ ptsToUninit (spF + 0x5d0#64) 8 ∗
        InitiateWakerSlots pl spF ∗ ptsToUninit (spF + 0x5f0#64) 0x1010 ∗
        PollReadyUnitResultOwn m.Block (spF + 0x1600#64) true ∗ ptsToUninit (spF + 0x1630#64) 0x660 ∗
        BoxedFuture32Ptr3Own m.Block futPtr sessPtr remotePtr (spF + 0x128#64) 1#8 ∗
        SavedRegs96 (spF + 0x1c90#64) rb0 ∗ m.Heap pa12 sa12 ∗ TailF)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out) := by
  have hcode := hsInit_ctx_code hctx; have hv_d := hpl.no_veneers handshakeInitiateAtom.id 0x1800
  have hspF_al := (frame_bounds hsp0 hf_le).1; have _ := hcode; have _ := hv_d; dsimp only
  refine reaches_pers_extract hs.vt_store_session ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  dsimp only [PollReadyUnitResultOwn]; simp only [↓reduceIte]; sym_open_inv as ⟨tail40, _, hl40⟩
  sep_rw [Entails.of_eq (split_ptsTo_1600_plus_8 (rb0.sp - 7408#64) hl40)]
  rw [regs_eq_of_fields r2 { r2 with sp := rb0.sp - 7408#64, x19 := sretPtr, x29 := (rb0.sp - 7408#64) + 0x1c90#64 } (h19 := hx19) (h29 := hx29) (hsp := hsp)]
  dsimp only [resultOkNeg2Word, ptsToU64]; sym_steps to 0x17e4; sym_bind_regs rD0
  refine reaches_opt_drop_17e4 (rb := rD0) (rem := rem) hctx hs.fut_drop_noop_ok hspF_al rfl
    (by rw [show rD0.sp = rb0.sp - 7408#64 from rfl]; sep_frame; exact Entails.rfl) fun rD1 hcsD1 => ?_
  rw [show rD0.sp = rb0.sp - 7408#64 from rfl]
  rw [regs_eq_of_fields rD1 { rD1 with
      sp := rb0.sp - 7408#64, x19 := sretPtr,
      x22 := pl.atomAddr storeSessionFutVtAtom.id, x23 := futPtr, x26 := 0xfffffffffffffffe#64, x29 := (rb0.sp - 7408#64) + 0x1c90#64 }
    (h19 := hcsD1.x19_eq) (h22 := hcsD1.x22_eq) (h23 := hcsD1.x23_eq) (h26 := hcsD1.x26_eq) (h29 := hcsD1.x29_eq) (hsp := hcsD1.sp_eq)]
  refine reaches_forget_boxed32Ptr3 futPtr sessPtr remotePtr ((rb0.sp - 7408#64) + 0x128#64) 1#8 (by sep_frame; exact Entails.rfl) fun hne_fut => ?_
  have _ := hne_fut; sym_steps to 0x1800
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (dealloc_no_refund_in_hrm_ctx m futPtr 32 pa12 sa12 hpl hs.runtimeCtx hm)
  have hcsF := ‹CalleeSavedPreserved _ _›
  (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x180c; sym_bind_regs rOk
  refine reaches_reset_5c0_2x8 (rb0.sp - 7408#64) (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl)
    (reaches_reset_5f0_poll48 (rb0.sp - 7408#64) hl40 (by dsimp only [resultOkNeg2Word, ptsToU64]; sep_frame; exact Entails.rfl) ?_)
  exact Reaches.mono_pre (by sep_perm)
    (initiate_ok_180c_to_ret (rb0 := rb0) (rb := rOk) (rem := rem) (pa := pa12) (sa := sa12) (Frame := TailF)
      sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr ourIk ourIdSk baseKp bundle selfS prev' curr'
      hpl hctx hm hs hsp0 hf_le (by omega) hsret_al hsret_48 hkpk_len rfl rfl
      (simdCsEq_of_cs (simdCsEq_of_cs hsimd2 hcsD1) hcsF) hok_out)

set_option maxHeartbeats 400000 in
private theorem initiate_promote_1730_to_175c {P Keep : SepProp} {rb0 r13 : MachineRegs} {rem pa10 sa10 : Nat}
    {post : BitVec 64 → SepProp} (sretPtr : BitVec 64) (newSd : ProtoSessionData)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat) (hrem : 128 + pops.callStack ≤ rem)
    (hacb : pops.archiveCurrBounded curr) (hpa10 : pops.callPhys ≤ pa10) (hsa10 : pops.callSlots ≤ sa10)
    (hsp : r13.sp = rb0.sp - 7408#64) (hx19 : r13.x19 = sretPtr)
    (hx20 : r13.x20 = (rb0.sp - 7408#64) + 0x460#64) (hx29 : r13.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 r13)
    (hpre : P ⊢ let spF := rb0.sp - 7408#64
      ctx ∗ regsOwn r13 ∗ StackBelow spF rem ∗ SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗
        SessionStructureOwn m.Block (spF + 0x460#64) .full newSd ∗ ptsToU8 (spF + 0x5b9#64) .full 1#8 ∗
        ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗ m.Heap pa10 sa10 ∗ Keep)
    (hok : ∀ pa11 sa11 (rP : MachineRegs), let spF := rb0.sp - 7408#64
      pa10 - pops.callPhys ≤ pa11 → sa10 - pops.callSlots ≤ sa11 → rP.sp = spF → rP.x19 = sretPtr →
      rP.x21 = spF + 0x80#64 → rP.x29 = spF + 0x1c90#64 → SimdCsEq rb0 rP →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x175c#64)
        (ctx ∗ regsOwn rP ∗ StackBelow spF rem ∗
          SessionRecordRawOwn m.Block (spF + 0x128#64) .full (pops.promotePrev prev curr) (some newSd) ∗
          ptsToUninit (spF + 0x460#64) 344 ∗ ptsToU8 (spF + 0x5b9#64) .full 0#8 ∗
          ptsToUninit (spF + 0x5f0#64) 0x1010 ∗ ptsToUninit (spF + 0x1600#64) 48 ∗
          ptsToUninit (spF + 0x1630#64) 0x660 ∗ m.Heap pa11 sa11 ∗ Keep) post) :
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x1730#64) P post := by
  have hcode := hsInit_ctx_code hctx; have hv_m := hpl.no_veneers handshakeInitiateAtom.id 0x1744
  have hv_p := hpl.no_veneers handshakeInitiateAtom.id 0x1758
  have ⟨hspF_al, h128_ne, h128_al, _, _, _, h1600_344, _, _, _⟩ := frame_bounds hsp0 hf_le
  have h5f0 : ptsToUninit ((rb0.sp - 7408#64) + 0x5f0#64) 0x16a0 =
      (ptsToUninit ((rb0.sp - 7408#64) + 0x5f0#64) 0x1010 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1600#64) 344 ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x1758#64) 0x538) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using uninit_seg ((rb0.sp - 7408#64) + 0x5f0#64) [0x1010, 344, 0x538]
  have h1600_sp : ptsToUninit ((rb0.sp - 7408#64) + 0x1600#64) 344 =
      (ptsToUninit ((rb0.sp - 7408#64) + 0x1600#64) 48 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1630#64) 296) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using uninit_seg ((rb0.sp - 7408#64) + 0x1600#64) [48, 296]
  have _ := hcode; have _ := hv_m; have _ := hv_p; have _ := hspF_al; have _ := h128_ne; have _ := h128_al
  have _ := hacb; have _ := hrem; have _ := hpa10; have _ := hsa10
  dsimp only at hpre; refine Reaches.mono_pre hpre ?_
  refine reaches_apply_sub (reloc_sessionStructure m.Block .full newSd ((rb0.sp - 7408#64) + 0x460#64)
    ((rb0.sp - 7408#64) + 0x1600#64) h1600_344) (by sep_rw [Entails.of_eq h5f0]; sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨bs344, hl344⟩
  rw [regs_eq_of_fields r13 { r13 with
      sp := rb0.sp - 7408#64, x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x460#64,
      x29 := (rb0.sp - 7408#64) + 0x1c90#64 } (h19 := hx19) (h20 := hx20) (h29 := hx29) (hsp := hsp)]
  sym_steps to 0x1744; sym_call (hrm_memcpy_uninit_ok .full bs344 hpl (hsInit_ctx_hrm hctx))
  have hcsM := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨_⟩
  refine reaches_apply_sub (sepImp_mp_swap (ptsTo ((rb0.sp - 7408#64) + 0x1600#64) .full bs344)
      (SessionStructureOwn m.Block ((rb0.sp - 7408#64) + 0x1600#64) .full newSd)) (by sep_frame; exact Entails.rfl)
    (reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x460#64) 344 hl344 (by sep_frame; exact Entails.rfl) ?_)
  sym_steps to 0x1758; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (hproto.session_record_promote_state_ok ((rb0.sp - 7408#64) + 0x128#64) ((rb0.sp - 7408#64) + 0x1600#64) prev curr newSd pa10 sa10)
  have hcsP := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨pa11, sa11, hpa11, hsa11⟩
  sep_rw [Entails.of_eq h1600_sp]
  refine reaches_merge_uninit ((rb0.sp - 7408#64) + 0x1630#64) 296 0x538 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_bind_regs rP
  exact Reaches.mono_pre (by dsimp only [ptsToU8]; sep_perm)
    (hok pa11 sa11 rP hpa11 hsa11 rfl rfl rfl rfl (simdCsEq_of_cs (simdCsEq_of_cs hsimd hcsM) hcsP))

set_option maxHeartbeats 400000 in
private theorem initiate_promote_store_1730_to_ret {Frame Out : SepProp} {rb0 r13 : MachineRegs} {rem pa10 sa10 : Nat}
    {dqR : Dfrac} {rName : List (BitVec 8)} {rDev : BitVec 8} {chSess : DirChanges}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair) (bundle : PreKeyBundleData) (selfS : Bool)
    (newSd : ProtoSessionData) (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP) (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 128 + m.mallocStackNeed + m.freeStackNeed + pops.callStack + sops.pollStack ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hkpk_len : bundle.kyberPreKeyPublicRaw.length = 1568) (hrn_len : rName.length ≤ 8180)
    (hacb : pops.archiveCurrBounded curr) (hsess_cap : chSess.length ≤ 64)
    (hsess_ser : sops.sessSerBounded (pops.promotePrev prev curr) (some newSd))
    (hpa10 : 132608 + pops.callPhys + sops.sessPollPhys ≤ pa10) (hsa10 : 32 + pops.callSlots + sops.sessPollSlots ≤ sa10)
    (hsp : r13.sp = rb0.sp - 7408#64) (hx19 : r13.x19 = sretPtr)
    (hx20 : r13.x20 = (rb0.sp - 7408#64) + 0x460#64) (hx29 : r13.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 r13)
    (herr : sops.sessEnc (pops.promotePrev prev curr) (some newSd) = none → ∀ pa' sa',
      pa10 - (132608 + pops.callPhys + sops.sessPollPhys) ≤ pa' → sa10 - (32 + pops.callSlots + sops.sessPollSlots) ≤ sa' →
      PollReadyUnitResultOwn m.Block sretPtr false ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗ m.Heap pa' sa' ∗ Frame ⊢ Out)
    (hok : ∀ (serBs : List (BitVec 8)) pa' sa', sops.sessEnc (pops.promotePrev prev curr) (some newSd) = some serBs →
      pa10 - (132608 + pops.callPhys + sops.sessPollPhys) ≤ pa' → sa10 - (32 + pops.callSlots + sops.sessPollSlots) ≤ sa' →
      PollReadyUnitResultOwn m.Block sretPtr true ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗
        m.Heap pa' sa' ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x1730#64)
      (ctx ∗ regsOwn r13 ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x80 ∗
        InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗
        InitiateParams45a m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
        SessionStructureOwn m.Block (spF + 0x460#64) .full newSd ∗
        ptsToUninit (spF + 0x5b8#64) 1 ∗ ptsToU8 (spF + 0x5b9#64) .full 1#8 ∗
        ptsToUninit (spF + 0x5ba#64) 6 ∗ ptsToUninit (spF + 0x5c0#64) 24 ∗
        InitiateWakerSlots pl spF ∗ ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗ SavedRegs96 (spF + 0x1c90#64) rb0 ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗ m.Heap pa10 sa10 ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out) := by
  dsimp only
  refine initiate_promote_1730_to_175c (rb0 := rb0) (r13 := r13) (rem := rem) (pa10 := pa10) (sa10 := sa10)
    sretPtr newSd prev curr hpl hctx hproto hsp0 hf_le (by omega) hacb (by omega) (by omega)
    hsp hx19 hx20 hx29 hsimd (by dsimp only; sep_frame; exact Entails.rfl)
    fun pa11 sa11 rP hpa11 hsa11 hspP h19P h21P h29P hsimdP => ?_
  have hcode := hsInit_ctx_code hctx
  have ⟨hspF_al, _, _, _, _, h1600_al, _, h1600_48, _, _⟩ := frame_bounds hsp0 hf_le
  have h5c0 : ptsToUninit ((rb0.sp - 7408#64) + 0x5c0#64) 24 =
      (ptsToUninit ((rb0.sp - 7408#64) + 0x5c0#64) 8 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x5c8#64) 8 ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x5d0#64) 8) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using uninit_seg ((rb0.sp - 7408#64) + 0x5c0#64) [8, 8, 8]
  have _ := hcode
  refine reaches_pers_extract (vt_slot_store_session hctx) ?_; sym_open_inv
  refine reaches_apply_sub (cliAddressOwn_as_ref m.Block remotePtr dqR rName rDev) (by sep_frame; exact Entails.rfl) ?_
  sep_rw [Entails.of_eq h5c0]; dsimp only [InitiateLocals]
  have hd0 := ptsToU64_pair_eq ((rb0.sp - 7408#64) + 0xd0#64) remotePtr localPtr
  sep_rw [Entails.of_eq hd0.symm]
  rw [regs_eq_of_fields rP { rP with
      sp := rb0.sp - 7408#64, x19 := sretPtr, x21 := (rb0.sp - 7408#64) + 0x80#64,
      x29 := (rb0.sp - 7408#64) + 0x1c90#64 } (h19 := h19P) (h21 := h21P) (h29 := h29P) (hsp := hspP)]
  have hm32p : mallocPhysCost 32 = 132608 := by decide
  have hm32s : mallocSlotsCost 32 = 32 := by decide
  have hpa32 : mallocPhysCost 32 ≤ pa11 := by omega
  have hsa32 : mallocSlotsCost 32 ≤ sa11 := by omega
  sym_steps to 0x176c; sym_step; sym_bind_regs rCall1
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  refine reaches_blr_call (rb := rCall1) (cap := rem) (nextPc := pl.atomAddr handshakeInitiateAtom.id + 0x1770#64)
    (hs.store_session_ok sessPtr remotePtr ((rb0.sp - 7408#64) + 0x128#64) pa11 sa11) hspF_al rfl
    (by dsimp [storeSessionSpec, boxed32Ptr3TraitSpec]; omega)
    (by dsimp only [storeSessionSpec, boxed32Ptr3TraitSpec]
        have hx2_128 : rCall1.x2 = (rb0.sp - 7408#64) + 0x128#64 := by dsimp only
        rw [show rCall1.sp = rb0.sp - 7408#64 from rfl, pure_eq_emp ⟨rfl, rfl, hx2_128, hpa32, hsa32⟩, emp_sepConj]; sep_frame; exact Entails.rfl)
    fun r1 hcs1 => ?_
  rw [show rCall1.sp = rb0.sp - 7408#64 from rfl]
  dsimp only [storeSessionSpec, boxed32Ptr3TraitSpec]; sym_open_inv as ⟨hvt1⟩
  refine reaches_pers_extract hs.vt_store_session ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  rw [regs_eq_of_fields r1 { r1 with
      sp := rb0.sp - 7408#64, x1 := pl.atomAddr storeSessionFutVtAtom.id,
      x19 := sretPtr, x29 := (rb0.sp - 7408#64) + 0x1c90#64 } (h1 := hvt1) (h19 := hcs1.x19_eq) (h29 := hcs1.x29_eq) (hsp := hcs1.sp_eq)]
  sym_steps to 0x1788; sym_step; sym_bind_regs rCall2
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  refine reaches_blr_call (rb := rCall2) (cap := rem) (nextPc := pl.atomAddr handshakeInitiateAtom.id + 0x178c#64)
    (hs.poll_store_session_ok ((rb0.sp - 7408#64) + 0x1600#64) r1.x0 sessPtr remotePtr ((rb0.sp - 7408#64) + 0x128#64)
      dqR .full chSess rName rDev (pops.promotePrev prev curr) (some newSd) (pa11 - mallocPhysCost 32) (sa11 - mallocSlotsCost 32))
    hspF_al rfl (by dsimp [storeSessionPollSpec]; omega)
    (by dsimp only [storeSessionPollSpec]
        rw [show rCall2.sp = rb0.sp - 7408#64 from rfl,
          pure_eq_emp ⟨rfl, rfl, h1600_al, h1600_48, hrn_len, hsess_cap, hsess_ser, by omega, by omega⟩, emp_sepConj]; sep_frame; exact Entails.rfl)
    fun r2 hcs2 => ?_
  rw [show rCall2.sp = rb0.sp - 7408#64 from rfl]
  dsimp only [storeSessionPollSpec]; sym_open_inv as ⟨pa12, sa12, hpa12, hsa12⟩
  sep_rw [Entails.of_eq hd0]
  refine reaches_apply_sub (sepImp_mp_swap (CliAddressRef m.Block remotePtr dqR rName rDev) (CliAddressOwn m.Block remotePtr dqR rName rDev)) (by sep_frame; exact Entails.rfl) ?_
  have hsimd2 : SimdCsEq rb0 r2 := simdCsEq_of_cs (simdCsEq_of_cs hsimdP hcs1) hcs2
  cases hsess : sops.sessEnc (pops.promotePrev prev curr) (some newSd) with
  | none =>
    dsimp only [PollReadyUnitResultOwn]; simp only [Bool.false_eq_true, ↓reduceIte]
    exact Reaches.mono_pre (by dsimp only [InitiateLocals, ptsToU8, ptsToU64]; sep_perm)
      (initiate_store_none_178c (rb0 := rb0) (r2 := r2) (rem := rem) (pa12 := pa12) (sa12 := sa12)
        (TailF := CliAddressOwn m.Block remotePtr dqR rName rDev ∗ DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗ Frame)
        sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr r1.x0 ourIk ourIdSk baseKp bundle selfS
        (pops.promotePrev prev curr) (some newSd) hpl hctx hm hs hsp0 hf_le (by omega) hsret_al hsret_48 hkpk_len
        hcs2.sp_eq hcs2.x19_eq hcs2.x29_eq hsimd2 (Entails.trans (by sep_perm) (herr hsess pa12 sa12 (by omega) (by omega))))
  | some serBs =>
    exact Reaches.mono_pre (by dsimp only [InitiateLocals, ptsToU8, ptsToU64]; sep_perm)
      (initiate_store_some_178c (rb0 := rb0) (r2 := r2) (rem := rem) (pa12 := pa12) (sa12 := sa12)
        (TailF := CliAddressOwn m.Block remotePtr dqR rName rDev ∗ DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗ Frame)
        sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr r1.x0 ourIk ourIdSk baseKp bundle selfS
        (pops.promotePrev prev curr) (some newSd) hpl hctx hm hs hsp0 hf_le (by omega) hsret_al hsret_48 hkpk_len
        hcs2.sp_eq hcs2.x19_eq hcs2.x29_eq hsimd2 (Entails.trans (by sep_perm) (hok serBs pa12 sa12 hsess (by omega) (by omega))))

end Private

/-! ## 8. Public Stage Theorems (`+0x12e8..+0x14ac` and `+0x14ac..+0x18bc`) -/

set_option maxHeartbeats 400000 in
theorem initiate_step_12e8_to_14ac {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortP Keep : SepProp} {rb0 r9 : MachineRegs} {rem pa6 sa6 : Nat}
    {dqB : Dfrac} {post : BitVec 64 → SepProp}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr ctPtr ctLen : BitVec 64)
    (ctBs sendRk pqState : List (BitVec 8)) (ourIk : IdentityKey) (ourIdSk : PrivateKey)
    (baseKp sendKp : KeyPair) (bundle : PreKeyBundleData) (selfS : Bool) (ck sendCk : ChainKey)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hunack : pops.allowSetUnack)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 48 + m.freeStackNeed + pops.callStack ≤ rem) (hsrk32 : sendRk.length = 32)
    (hpa6 : 4 * pops.callPhys ≤ pa6) (hsa6 : 4 * pops.callSlots ≤ sa6)
    (hsp : r9.sp = rb0.sp - 7408#64) (hx19 : r9.x19 = sretPtr)
    (hx20 : r9.x20 = (rb0.sp - 7408#64) + 0x348#64) (hx21 : r9.x21 = (rb0.sp - 7408#64) + 0x388#64)
    (hx24 : r9.x24 = (rb0.sp - 7408#64) + 0x1c40#64) (hx29 : r9.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 r9)
    (hok : ∀ pa8 sa8 (r11 : MachineRegs), let spF := rb0.sp - 7408#64
      pa6 - 4 * pops.callPhys ≤ pa8 → sa6 - 4 * pops.callSlots ≤ sa8 → r11.sp = spF → r11.x19 = sretPtr →
      r11.x20 = spF + 0x460#64 → r11.x22 = spF + 0x80#64 → r11.x29 = spF + 0x1c90#64 → SimdCsEq rb0 r11 →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x14ac#64)
        (ctx ∗ regsOwn r11 ∗ StackBelow spF rem ∗ ptsToUninit spF 0x80 ∗
          InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
          InitiateParams45a m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
          SessionStructureOwn m.Block (spF + 0x460#64) .full
            (initPreRegSessionState ourIk bundle baseKp.publicKey sendKp sendRk ck sendCk pqState ctBs) ∗
          ptsToUninit (spF + 0x5b8#64) 1 ∗ ptsToU8 (spF + 0x5b9#64) .full 1#8 ∗ ptsToUninit (spF + 0x5ba#64) 6 ∗
          ptsToUninit (spF + 0x5c0#64) 24 ∗ ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗
          PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ m.Heap pa8 sa8 ∗ Keep) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x12e8#64)
      (ctx ∗ regsOwn r9 ∗ StackBelow spF rem ∗ ptsToUninit spF 0x60 ∗
        ptsToU64 (spF + 0x60#64) .full ctPtr ∗ ptsToU64 (spF + 0x68#64) .full ctLen ∗
        ptsToU64 (spF + 0x70#64) .full (spF + 0x408#64) ∗ ptsToU64 (spF + 0x78#64) .full (spF + 0x3c8#64) ∗
        BoxSliceRegsOwn m.Block ctPtr ctLen (8#8 :: ctBs) ∗ InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗ ptsToUninit (spF + 0x5f0#64) 0x2e0 ∗
        ChainKeyAt (spF + 0x8d0#64) .full ck ∗ ptsToUninit (spF + 0x8f4#64) 0x2c ∗
        ChainKeyAt (spF + 0x920#64) .full sendCk ∗ ptsToUninit (spF + 0x944#64) 0x7c ∗
        KeyPairAt (spF + 0x9c0#64) .full sendKp ∗ ptsToUninit (spF + 0xa00#64) 0x5e0 ∗
        ptsToU64 (spF + 0xfe0#64) .full 0#64 ∗ RustVecU8Own m.Block (spF + 0xfe8#64) .full pqState ∗
        ptsToUninit (spF + 0x1000#64) 0xc40 ∗ ptsTo (spF + 0x1c40#64) .full sendRk ∗
        ptsToUninit (spF + 0x1c60#64) 0x30 ∗ PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ m.Heap pa6 sa6 ∗ Keep) post := by
  dsimp only
  refine reaches_apply_sub (params75c_build_keys_lens m (rb0.sp - 7408#64) kpkClonePtr ourIk ourIdSk baseKp bundle selfS) (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (initiate_build_state_12e8_to_1364 (rb0 := rb0) (r9 := r9) (rem := rem) (pa6 := pa6) (sa6 := sa6)
      sretPtr ctPtr ctLen ctBs sendRk pqState ourIk baseKp.publicKey sendKp bundle ck sendCk
      hpl hctx hproto hsp0 hf_le hrem hsrk32 (by omega) (by omega) hsp hx19 hx20 hx21 hx24 hx29 hsimd
      fun pa7 sa7 r10 hpa7 hsa7 hsp10 h19_10 h22_10 h29_10 hsimd10 => ?_)
  refine reaches_apply_sub (sepImp_mp_swap
      (IdentityKeyAt ((rb0.sp - 7408#64) + 0x348#64) .full ourIk ∗ PublicKeyAt ((rb0.sp - 7408#64) + 0x388#64) .full baseKp.publicKey ∗
        IdentityKeyAt ((rb0.sp - 7408#64) + 0x3c8#64) .full bundle.identityKey ∗ PublicKeyAt ((rb0.sp - 7408#64) + 0x408#64) .full bundle.signedPreKeyPublic)
      (InitiateParams75c m (rb0.sp - 7408#64) kpkClonePtr ourIk ourIdSk baseKp bundle selfS)) (by sep_frame; exact Entails.rfl) ?_
  sep_rw [Entails.of_eq (initiateParams75c_to_45a m (rb0.sp - 7408#64) kpkClonePtr ourIk ourIdSk baseKp bundle selfS)]
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (initiate_reloc_1364_to_1478 (rb0 := rb0) (r10 := r10) (rem := rem) sretPtr
      (initSd3 ourIk bundle baseKp.publicKey sendKp sendRk ck sendCk pqState ctBs)
      hpl hctx hproto hsp0 hf_le (by omega) hsp10 h19_10 h22_10 h29_10 hsimd10 fun rM hspM h19M h20M h22M h29M hsimdM => ?_)
  refine reaches_apply_sub (params45a_unack_lens m (rb0.sp - 7408#64) kpkClonePtr ourIk ourIdSk baseKp bundle selfS) (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (initiate_unack_1478_to_14ac (rb0 := rb0) (rM := rM) (rem := rem) (pa7 := pa7) (sa7 := sa7) (dqB := dqB)
      sretPtr remotePtr localPtr sessPtr idPtr bundlePtr ctBs sendRk pqState ourIk baseKp.publicKey sendKp bundle ck sendCk
      hpl hctx hproto hunack hsp0 hf_le (by omega) (by omega) (by omega) hspM h19M h20M h22M h29M hsimdM
      fun pa8 sa8 r11 hpa8 hsa8 hsp11 h19_11 h20_11 h22_11 h29_11 hsimd11 => ?_)
  refine reaches_apply_sub (sepImp_mp_swap
      (OptPreKeyIdAt ((rb0.sp - 7408#64) + 0x300#64) .full bundle.preKeyId ∗ PublicKeyAt ((rb0.sp - 7408#64) + 0x298#64) .full baseKp.publicKey)
      (InitiateParams45a m (rb0.sp - 7408#64) kpkClonePtr ourIk ourIdSk baseKp bundle selfS)) (by sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre (by sep_perm) (hok pa8 sa8 r11 (by omega) (by omega) hsp11 h19_11 h20_11 h22_11 h29_11 hsimd11)

set_option maxHeartbeats 400000 in
theorem initiate_step_14ac_to_ret {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP abortPre Frame Out : SepProp} {rb0 r11 : MachineRegs} {rem pa8 sa8 : Nat}
    {dqR dqB dqIdOwn dqFs : Dfrac} {entries : FsPath → Option FsEntry}
    {rName : List (BitVec 8)} {rDev : BitVec 8}
    {chIdOwn chIdPeers chSess : DirChanges} {peerOpt : Option IdentityKey}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr : BitVec 64)
    (ctBs sendRk pqState : List (BitVec 8))
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp sendKp : KeyPair)
    (bundle : PreKeyBundleData) (selfS : Bool) (ck sendCk : ChainKey)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 128 + m.mallocStackNeed + m.freeStackNeed + pops.callStack + sops.pollStack ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hid_80 : idPtr.toNat + 80 ≤ 2 ^ 64) (hrn_len : rName.length ≤ 8180)
    (hkpk_len : bundle.kyberPreKeyPublicRaw.length = 1568)
    (hv_reg : DirValidRead entries [] chIdOwn regIdFileBytes)
    (hv_peers : DirValidRead entries identitiesDirBytes chIdPeers rName)
    (hacb : pops.archiveCurrBounded curr)
    (hpeers_cap : chIdPeers.length ≤ 64)
    (hsess_cap : chSess.length ≤ 64)
    (hsess_ser : ∀ localRegId, evalGetLocalRegId entries chIdOwn = some localRegId →
      sops.sessSerBounded (pops.promotePrev prev curr)
        (some (initBuildSessionState ourIk bundle baseKp.publicKey sendKp sendRk ck sendCk pqState ctBs localRegId)))
    (hpeer : evalPeerIdentity entries chIdPeers rName = some peerOpt)
    (hpa8 : 400000 + pops.callPhys + 2 * sops.pollPhys + sops.sessPollPhys ≤ pa8)
    (hsa8 : 96 + pops.callSlots + 2 * sops.pollSlots + sops.sessPollSlots ≤ sa8)
    (hsp : r11.sp = rb0.sp - 7408#64) (hx19 : r11.x19 = sretPtr)
    (hx20 : r11.x20 = (rb0.sp - 7408#64) + 0x460#64)
    (hx29 : r11.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 r11)
    (herr :
      (evalGetLocalRegId entries chIdOwn = none ∨
        ∃ localRegId, evalGetLocalRegId entries chIdOwn = some localRegId ∧
          sops.sessEnc (pops.promotePrev prev curr)
            (some (initBuildSessionState ourIk bundle baseKp.publicKey sendKp sendRk ck sendCk pqState ctBs localRegId)) = none) →
      ∀ (chIdPeersErr : DirChanges) pa' sa',
      pa8 - (400000 + pops.callPhys + 2 * sops.pollPhys + sops.sessPollPhys) ≤ pa' →
      sa8 - (96 + pops.callSlots + 2 * sops.pollSlots + sops.sessPollSlots) ≤ sa' →
      PollReadyUnitResultOwn m.Block sretPtr false ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        DirOwn m.Block idPtr 1#64 0 dqIdOwn chIdOwn ∗
        DirOwn m.Block (idPtr + 40#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeersErr ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa' sa' ∗ Frame ⊢ Out)
    (hok : ∀ (localRegId : BitVec 32) (serBs : List (BitVec 8)) pa' sa',
      let newSd := initBuildSessionState ourIk bundle baseKp.publicKey sendKp sendRk ck sendCk pqState ctBs localRegId
      evalGetLocalRegId entries chIdOwn = some localRegId →
      sops.sessEnc (pops.promotePrev prev curr) (some newSd) = some serBs →
      pa8 - (400000 + pops.callPhys + 2 * sops.pollPhys + sops.sessPollPhys) ≤ pa' →
      sa8 - (96 + pops.callSlots + 2 * sops.pollSlots + sops.sessPollSlots) ≤ sa' →
      PollReadyUnitResultOwn m.Block sretPtr true ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        DirOwn m.Block idPtr 1#64 0 dqIdOwn chIdOwn ∗
        DirOwn m.Block (idPtr + 40#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full
          (dirUpsert chIdPeers rName bundle.identityKey.publicKey.serialize) ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full
          (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗
        PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa' sa' ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x14ac#64)
      (ctx ∗ regsOwn r11 ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x80 ∗
        InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗
        InitiateParams45a m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
        SessionStructureOwn m.Block (spF + 0x460#64) .full
          (initPreRegSessionState ourIk bundle baseKp.publicKey sendKp sendRk ck sendCk pqState ctBs) ∗
        ptsToUninit (spF + 0x5b8#64) 1 ∗ ptsToU8 (spF + 0x5b9#64) .full 1#8 ∗
        ptsToUninit (spF + 0x5ba#64) 6 ∗ ptsToUninit (spF + 0x5c0#64) 24 ∗
        InitiateWakerSlots pl spF ∗ ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗
        SavedRegs96 (spF + 0x1c90#64) rb0 ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        DirOwn m.Block idPtr 1#64 0 dqIdOwn chIdOwn ∗
        DirOwn m.Block (idPtr + 40#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa8 sa8 ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out) := by
  dsimp only
  refine Reaches.mono_pre (by sep_perm)
    (initiate_get_local_reg_14ac_to_1630 (rb0 := rb0) (r11 := r11) (rem := rem) (pa8 := pa8) (sa8 := sa8)
      (dqIdOwn := dqIdOwn) (dqFs := dqFs) (entries := entries) (chIdOwn := chIdOwn)
      (Frame := CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ Frame)
      sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr ourIk ourIdSk baseKp bundle selfS
      (initPreRegSessionState ourIk bundle baseKp.publicKey sendKp sendRk ck sendCk pqState ctBs)
      prev curr hpl hctx hm hs hsp0 hf_le (by omega) hsret_al hsret_48 hkpk_len hv_reg
      (by omega) (by omega) hsp hx19 hx20 hx29 hsimd
      (fun hreg pa' sa' hpa' hsa' => Entails.trans (by sep_perm) (herr (Or.inl hreg) chIdPeers pa' sa' (by omega) (by omega)))
      fun localRegId pa9 sa9 r12 hreg hpa9 hsa9 hsp12 h19_12 h20_12 h27_12 h29_12 hsimd12 => ?_)
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (initiate_save_id_1630_to_1730 (rb0 := rb0) (r12 := r12) (rem := rem) (pa9 := pa9) (sa9 := sa9)
      (dqR := dqR) (dqB := dqB) (dqFs := dqFs) (entries := entries) (rName := rName) (rDev := rDev)
      (chIdPeers := chIdPeers) (peerOpt := peerOpt)
      sretPtr remotePtr localPtr sessPtr idPtr bundlePtr ctBs sendRk pqState
      ourIk baseKp.publicKey sendKp bundle ck sendCk localRegId
      hpl hctx hm hs hsp0 hf_le (by omega) hid_80 hrn_len hpeers_cap hv_peers hpeer
      (by omega) (by omega) hsp12 h19_12 h20_12 h27_12 h29_12 hsimd12
      fun pa10 sa10 r13 hpa10 hsa10 hsp13 h19_13 h20_13 h29_13 hsimd13 => ?_)
  exact Reaches.mono_pre (by sep_perm)
    (initiate_promote_store_1730_to_ret (rb0 := rb0) (r13 := r13) (rem := rem) (pa10 := pa10) (sa10 := sa10)
      (dqR := dqR) (rName := rName) (rDev := rDev) (chSess := chSess)
      (Frame := DirOwn m.Block idPtr 1#64 0 dqIdOwn chIdOwn ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full
          (dirUpsert chIdPeers rName bundle.identityKey.publicKey.serialize) ∗
        PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ openatCap ∗ fsEntries dqFs entries ∗ Frame)
      sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr ourIk ourIdSk baseKp bundle selfS
      (initBuildSessionState ourIk bundle baseKp.publicKey sendKp sendRk ck sendCk pqState ctBs localRegId)
      prev curr hpl hctx hm hproto hs hsp0 hf_le hrem hsret_al hsret_48 hkpk_len hrn_len
      hacb hsess_cap (hsess_ser localRegId hreg) (by omega) (by omega) hsp13 h19_13 h20_13 h29_13 hsimd13
      (fun hsess pa' sa' hpa' hsa' => Entails.trans (by sep_perm)
        (herr (Or.inr ⟨localRegId, hreg, hsess⟩) (dirUpsert chIdPeers rName bundle.identityKey.publicKey.serialize) pa' sa' (by omega) (by omega)))
      (fun serBs pa' sa' hsess hpa' hsa' => Entails.trans (by sep_perm)
        (hok localRegId serBs pa' sa' hreg hsess (by omega) (by omega))))

end LibsignalBinary.Proofs.Cli.HandshakeInitiate2b4
