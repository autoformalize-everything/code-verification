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
public import BugInjection.Proofs.Computational.NatTail.Bug34Initiate1a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Common.RflKernel
import LibsignalBinary.Proofs.Common.AtomSepHoareBase
import LibsignalBinary.Proofs.Protocol.Placement
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Cli.AutoCliTransfer
import LibsignalBinary.Proofs.Cli.Coins
import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol2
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
import BugInjection.Proofs.Computational.NatTail.Bug34Initiate1b
import BugInjection.Proofs.Computational.NatTail.Bug34Initiate2a

/-!
# Natural/Bug34 Mutated `libsignal_cli_handshake::initiate` Steps 5–6 & Top-Level Contract

Proves Steps 5 and 6 (`0x12e4..ret`: `SessionState::new` passing `sendKp.publicKey` as
`aliceBaseKey`, relocate, skip `log!`, `set_unack`, `get_local_reg`, `save_identity`,
`promote_state`, `store_session`, epilogue) and assembles `bug34_handshake_initiate_ok`
for `Natural/Bug34` (`natural-34-initiator-session-ratchet-key-as-base-key`).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 200000

public section

namespace BugInjection.Proofs.Computational.NatTail.Bug34Initiate2b

open Arm64
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved AbiCallOk
  StackBelow Reaches regsOwn ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128
  ptsToUninit fdCredit fsEntries emp_sepConj sepConj_emp sepConj_assoc
  sepConj_mono_left sepExists_intro ptsTo_append
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open CryptoGames.RFC7748 (x25519Ref)
open CryptoGames.LibsignalSession (
  ShaCompress PublicKey PrivateKey KeyPair IdentityKey ChainKey
)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open scoped LibsignalBinary.Proofs.Common.RflKernel
open LibsignalBinary.Generated.Cli (cst8Atom lanon_003f00a79e91920624d59726495b7b90_51Atom)
open LibsignalBinary.Proofs.Common.AtomSepHoareBase (UninitSegments)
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
  PollReadyUnitResultOwn DirOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (BoxSliceRegsOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (isSameAccountBool)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol2 (
  protoSessionNew sessionStateNewSpec_frameX16 sessionStateNewSpec_frameX30
  sessionStateWithReceiverChainSpec_frameX16 sessionStateWithReceiverChainSpec_frameX30
  sessionStateWithSenderChainSpec_frameX16 sessionStateWithSenderChainSpec_frameX30
  sessionStateSetUnackPreKeyMsgSpec_frameX16 sessionStateSetUnackPreKeyMsgSpec_frameX30
  setUnackKyberPreKeyIdSpec_frameX16 setUnackKyberPreKeyIdSpec_frameX30
  setKyberCiphertextSpec_frameX16 setKyberCiphertextSpec_frameX30
  sessionRecordPromoteStateSpec_frameX16 sessionRecordPromoteStateSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  getLocalRegistrationIdFutVtAtom saveIdentityFutVtAtom storeSessionFutVtAtom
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
  SimdCsEq simdCsEq_upd pure_eq_emp ptsToU64_pair_eq ofNat64_eq_zero_iff
  reloc_vecU8 reloc_sessionStructure
)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_in_rt_ctx reaches_forget_vecHdr24 reaches_merge_uninit
)
open LibsignalBinary.Proofs.Cli.RatchetDrop3 (drop_glue_session_structure_code_ok)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (
  SavedRegs96 split_ptsTo_word64 split_ptsTo_word128
  reaches_ptsTo_lt_pow64 reaches_blr_call relocHead_sessionStructure
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (
  reaches_forget_ptsTo_len reaches_forget_u64 reaches_forget_u8 reaches_forget_boxed32Ptr3
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (
  reaches_apply_sub sessionStructure_peek_cap
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate0 (
  initKeyPairFromRaw32 initKemCoins initBuildSecrets initBuildSessionState
  handshakeInitPhys handshakeInitSlots handshakeInitStack
  reaches_forget_boxed16Self InitiateLocals mul24_bv_eq ss_cap_ne_neg1
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate1 (
  regs_eq_of_fields simdCsEq_of_cs reaches_pers_extract reaches_clean_ctx
  cliAddressOwn_as_ref neg1_add1_ne_zero_iff sepImp_mp_swap split_ptsTo_40_5x64
  split_ptsTo_48_6x64 reaches_forget_poll48_5x64
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate2b (
  InitiateParams75c reaches_forget_keyPair reaches_forget_paramsStack_298
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate2b2 (reaches_mono_pre' sub_step le_sub_of_le)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate2b4 (InitiateParams45a initPreRegSessionState)
open BugInjection.Proofs.Computational.NatTail.InitiateHelpers (
  InitiateWakerSlotsAt memcpy_uninit_ctx_ok
  vt_slot_get_local_reg_ok vt_slot_save_identity_ok vt_slot_store_session_ok
  uninit_seg reaches_forget_chainKey initiateParams75c_to_45a merge_460_slots
  params75c_build_keys_lens params45a_unack_lens optPreKeyIdAt_as_u32_pair
  preKeyBundleOwn_ids_reg_ik_lens sessionStructure_set_regs_lens save_id_slots_eq
)
open BugInjection.Proofs.Computational.NatTail.Bug34Initiate1a (
  bug34InitiateAtom bug34WakerVtAtom bug34DropGlueSsAtom bug34DropGlueChainAtom
  Bug34InitPlacement Bug34InitCtx bug34BuildSessionState bug34InitDom bug34InitEval
  bug34_epilogue_350 bug34_prechecks_000_to_3b4
)
open BugInjection.Proofs.Computational.NatTail.Bug34Initiate1b (
  bug34_step1_3b4_to_754 bug34_step2_754_to_b60
)
open BugInjection.Proofs.Computational.NatTail.Bug34Initiate2a (
  bug34_step3_b60_to_1098 bug34_step4_1098_to_12e4
)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  dropGlueSessionStructureSpec_frameX16 dropGlueSessionStructureSpec_frameX30
  sessionStateNewSpec_frameX16 sessionStateNewSpec_frameX30
  sessionStateWithReceiverChainSpec_frameX16 sessionStateWithReceiverChainSpec_frameX30
  sessionStateWithSenderChainSpec_frameX16 sessionStateWithSenderChainSpec_frameX30
  sessionStateSetUnackPreKeyMsgSpec_frameX16 sessionStateSetUnackPreKeyMsgSpec_frameX30
  setUnackKyberPreKeyIdSpec_frameX16 setUnackKyberPreKeyIdSpec_frameX30
  setKyberCiphertextSpec_frameX16 setKyberCiphertextSpec_frameX30
  sessionRecordPromoteStateSpec_frameX16 sessionRecordPromoteStateSpec_frameX30

@[local simp] private theorem readSlice_leBytes64_pair (a b : BitVec 64) :
    AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := rfl
@[local simp] private theorem word64_leBytes64_pair_0 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 0 = a := by simp
@[local simp] private theorem word64_leBytes64_pair_8 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 8 = b := by simp
@[local simp] private theorem readSlice_leBytes64_pair_8 (a b : BitVec 64) :
    AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 8 8 = leBytes64 b := rfl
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

private def bug34DropSsRemap : PlRemap :=
  { atoms := [
      (dropSessionStructureAtom.id, .atom bug34DropGlueSsAtom.id 0),
      (dropChainAtom.id, .atom bug34DropGlueChainAtom.id 0)
    ] }

private theorem bug34_dropSs_twin_ok :
    checkTwinCodeAtom bug34DropSsRemap bug34DropGlueSsAtom dropSessionStructureAtom = true := by
  rfl_kernel

private theorem bug34_dropChain_twin_ok :
    checkTwinCodeAtom bug34DropSsRemap bug34DropGlueChainAtom dropChainAtom = true := by
  rfl_kernel

private theorem bug34_drop_glue_ss_ok
    (m : MallocngIface onExit pl) (selfPtr : BitVec 64) (sd : ProtoSessionData) (pa sa : Nat)
    (hpl : Bug34InitPlacement pl) (hctx : Bug34InitCtx pl ctx)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr bug34DropGlueSsAtom.id) ctx
      (dropGlueSessionStructureSpec m.Heap m.Block selfPtr sd pa sa m.freeStackNeed) := by
  have hok := drop_glue_session_structure_code_ok (bug34DropSsRemap.liftMallocng m) selfPtr sd pa sa
    ⟨bug34DropSsRemap.apply_no_veneers hpl.no_veneers,
     fun ptr req pa' sa' => dealloc_no_refund_in_rt_ctx m ptr req pa' sa' hpl.runtime hs.runtimeCtx hm⟩
    (ctx_codeAtomLoaded_of_checkTwin hctx.dropSs bug34_dropSs_twin_ok)
    (ctx_codeAtomLoaded_of_checkTwin hctx.dropChain bug34_dropChain_twin_ok)
  have hok' := abiCallOk_of_twin_entry (m := bug34DropSsRemap)
    (aSrc := bug34DropGlueSsAtom) (aDst := dropSessionStructureAtom) (by decide) hok
  exact AbiCallOk.conseq
    (spec := LibsignalBinary.Proofs.Cli.RatchetDrop3.dropGlueSessionStructureSpec
      m.Heap m.Block selfPtr sd pa sa m.freeStackNeed)
    (by dsimp [LibsignalBinary.Proofs.Cli.RatchetDrop3.dropGlueSessionStructureSpec,
      dropGlueSessionStructureSpec]; omega)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hok'

private theorem stackBelow_spF_eq (sp0 : BitVec 64) (rem : Nat) :
    StackBelow (sp0 - 7392#64) rem = StackBelow ((sp0 - 7408#64) + 0x10#64) rem := by
  rw [show sp0 - 7392#64 = (sp0 - 7408#64) + 0x10#64 by bv_omega]

/-- Bug34 pre-`unack` session state: `aliceBaseKey := sendKp.publicKey.serialize`. -/
private abbrev bug34Sd3 (ourIk : IdentityKey) (bundle : PreKeyBundleData)
    (sendKp : KeyPair) (sendRk : List (BitVec 8)) (ck sendCk : ChainKey)
    (pqState ctBs : List (BitVec 8)) : ProtoSessionData :=
  { localIdentityPublic := ourIk.serialize, remoteIdentityPublic := bundle.identityKey.serialize
    rootKey := sendRk, aliceBaseKey := sendKp.publicKey.serialize, pqRatchetState := pqState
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

/-- Bug34 pre-registration session state (`aliceBaseKey := sendKp.publicKey.serialize`,
`pendingPreKey.baseKey := basePub.serialize`). -/
private abbrev bug34PreRegSessionState (ourIk : IdentityKey) (bundle : PreKeyBundleData)
    (basePub : PublicKey) (sendKp : KeyPair) (sendRk : List (BitVec 8)) (ck sendCk : ChainKey)
    (pqState ctBs : List (BitVec 8)) : ProtoSessionData :=
  { initPreRegSessionState ourIk bundle basePub sendKp sendRk ck sendCk pqState ctBs with
      aliceBaseKey := sendKp.publicKey.serialize }

private theorem frame_bounds {sp0 : BitVec 64} (hsp0 : sp0.toNat % 16 = 0)
    (hf_le : 7408 ≤ sp0.toNat) :
    let spB := sp0 - 7408#64
    (spB + 0x10#64).toNat % 16 = 0 ∧ (spB + 0x128#64) ≠ 0#64 ∧ (spB + 0x128#64).toNat % 8 = 0 ∧
    (spB + 0xfe0#64).toNat % 8 = 0 ∧ (spB + 0xfe0#64).toNat + 344 ≤ 2 ^ 64 ∧
    (spB + 0x1600#64).toNat % 8 = 0 ∧ (spB + 0x1600#64).toNat + 344 ≤ 2 ^ 64 ∧
    (spB + 0x1600#64).toNat + 48 ≤ 2 ^ 64 ∧ (spB + 0x1c40#64).toNat + 32 ≤ 2 ^ 64 ∧
    (spB + 0x1c60#64).toNat + 24 ≤ 2 ^ 64 := by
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

private theorem split_ptsTo_1608 (spB : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 40) :
    ptsTo (spB + 0x1608#64) .full bs =
      (ptsToU64 (spB + 0x1608#64) .full (word64OfBytesLE bs 0) ∗
        ptsToU64 (spB + 0x1610#64) .full (word64OfBytesLE (bs.drop 8) 0) ∗
        ptsToU64 (spB + 0x1618#64) .full (word64OfBytesLE (bs.drop 16) 0) ∗
        ptsToU64 (spB + 0x1620#64) .full (word64OfBytesLE (bs.drop 24) 0) ∗
        ptsToU64 (spB + 0x1628#64) .full (word64OfBytesLE (bs.drop 32) 0)) := by
  simpa only [BitVec.add_assoc, BitVec.reduceAdd] using split_ptsTo_40_5x64 (spB + 0x1608#64) hl

private theorem split_ptsTo_1600_plus_8 (spB : BitVec 64) {bs : List (BitVec 8)}
    (hl : bs.length = 40) :
    ptsTo ((spB + 0x1600#64) + 8#64) .full bs =
      (ptsToU64 (spB + 0x1608#64) .full (word64OfBytesLE bs 0) ∗
        ptsToU64 (spB + 0x1610#64) .full (word64OfBytesLE (bs.drop 8) 0) ∗
        ptsToU64 (spB + 0x1618#64) .full (word64OfBytesLE (bs.drop 16) 0) ∗
        ptsToU64 (spB + 0x1620#64) .full (word64OfBytesLE (bs.drop 24) 0) ∗
        ptsToU64 (spB + 0x1628#64) .full (word64OfBytesLE (bs.drop 32) 0)) := by
  rw [show (spB + 0x1600#64) + 8#64 = spB + 0x1608#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd]]
  exact split_ptsTo_1608 spB hl

private theorem reaches_reset_5c0_2x8 {pc : BitVec 64} {P R : SepProp} (spB : BitVec 64)
    {v0 v1 : BitVec 64} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (ptsToU64 (spB + 0x5c0#64) .full v0 ∗ ptsToU64 (spB + 0x5c8#64) .full v1 ∗
      ptsToUninit (spB + 0x5d0#64) 8) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit (spB + 0x5c0#64) 24 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm (reaches_forget_u64 (spB + 0x5c0#64) v0 (by sep_frame; exact Entails.rfl)
    (reaches_forget_u64 (spB + 0x5c8#64) v1 (by sep_frame; exact Entails.rfl) ?_))
  have hm := uninit_seg (spB + 0x5c0#64) [8, 8, 8] (N := 24)
  exact Reaches.mono_pre
    (by rw [hm]; dsimp only [UninitSegments]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm) hk

private theorem reaches_reset_5f0_poll48 {pc : BitVec 64} {P R : SepProp} (spB : BitVec 64)
    {w0 : BitVec 64} {bs : List (BitVec 8)} (hl40 : bs.length = 40) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (ptsToUninit (spB + 0x5f0#64) 0x1010 ∗
      (ptsToU64 (spB + 0x1600#64) .full w0 ∗ ptsToU64 (spB + 0x1608#64) .full (word64OfBytesLE bs 0) ∗
        ptsToU64 (spB + 0x1610#64) .full (word64OfBytesLE (bs.drop 8) 0) ∗
        ptsToU64 (spB + 0x1618#64) .full (word64OfBytesLE (bs.drop 16) 0) ∗
        ptsToU64 (spB + 0x1620#64) .full (word64OfBytesLE (bs.drop 24) 0) ∗
        ptsToU64 (spB + 0x1628#64) .full (word64OfBytesLE (bs.drop 32) 0)) ∗
      ptsToUninit (spB + 0x1630#64) 0x660) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit (spB + 0x5f0#64) 0x16a0 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm (reaches_forget_poll48_5x64 (spB + 0x1600#64) hl40
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_)
  have hm := uninit_seg (spB + 0x5f0#64) [0x1010, 48, 0x660] (N := 0x16a0)
  exact Reaches.mono_pre
    (by rw [hm]; dsimp only [UninitSegments]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm) hk

local macro "bug34_opt_drop_proof" rb:ident "," dropFn:ident "," rem:ident "," Frame:ident ","
    hctx:ident "," hdrop:ident "," hsp:ident "," hx8:ident "," hpre:ident "," hcont:ident "," nextOff:term : tactic =>
  `(tactic| (
    have _ := Bug34InitCtx.initiate $hctx; refine Reaches.mono_pre $hpre ?_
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
        (nextPc := pl.atomAddr bug34InitiateAtom.id + $nextOff) $hdrop $hsp rfl (Nat.zero_le $rem)
        (by dsimp only [noopRetSpec]; rw [show rC.sp = MachineRegs.sp $rb from rfl, emp_sepConj]; sep_perm)
        fun rb' hcs => Reaches.mono_pre
          (by dsimp only [noopRetSpec]; rw [show rC.sp = MachineRegs.sp $rb from rfl, emp_sepConj]; sep_perm)
          ($hcont rb' (CalleeSavedPreserved.trans hcsC hcs)) }))

private theorem bug34_opt_drop_1608 {P Frame : SepProp} {rb : MachineRegs} {dropFn : BitVec 64}
    {rem : Nat} {post : BitVec 64 → SepProp}
    (hctx : Bug34InitCtx pl ctx) (hdrop : AbiCallOk onExit dropFn ctx noopRetSpec)
    (hsp : rb.sp.toNat % 16 = 0) (hx8 : rb.x8 = dropFn)
    (hpre : P ⊢ ctx ∗ regsOwn rb ∗ StackBelow rb.sp rem ∗ Frame)
    (hcont : ∀ rb', CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0x1614#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp rem ∗ Frame) post) :
    Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0x1608#64) P post := by
  bug34_opt_drop_proof rb, dropFn, rem, Frame, hctx, hdrop, hsp, hx8, hpre, hcont, 0x1614#64

private theorem bug34_opt_drop_1708 {P Frame : SepProp} {rb : MachineRegs} {dropFn : BitVec 64}
    {rem : Nat} {post : BitVec 64 → SepProp}
    (hctx : Bug34InitCtx pl ctx) (hdrop : AbiCallOk onExit dropFn ctx noopRetSpec)
    (hsp : rb.sp.toNat % 16 = 0) (hx8 : rb.x8 = dropFn)
    (hpre : P ⊢ ctx ∗ regsOwn rb ∗ StackBelow rb.sp rem ∗ Frame)
    (hcont : ∀ rb', CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0x1714#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp rem ∗ Frame) post) :
    Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0x1708#64) P post := by
  bug34_opt_drop_proof rb, dropFn, rem, Frame, hctx, hdrop, hsp, hx8, hpre, hcont, 0x1714#64

private theorem bug34_opt_drop_17e4 {P Frame : SepProp} {rb : MachineRegs} {dropFn : BitVec 64}
    {rem : Nat} {post : BitVec 64 → SepProp}
    (hctx : Bug34InitCtx pl ctx) (hdrop : AbiCallOk onExit dropFn ctx noopRetSpec)
    (hsp : rb.sp.toNat % 16 = 0) (hx8 : rb.x8 = dropFn)
    (hpre : P ⊢ ctx ∗ regsOwn rb ∗ StackBelow rb.sp rem ∗ Frame)
    (hcont : ∀ rb', CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0x17f0#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp rem ∗ Frame) post) :
    Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0x17e4#64) P post := by
  bug34_opt_drop_proof rb, dropFn, rem, Frame, hctx, hdrop, hsp, hx8, hpre, hcont, 0x17f0#64

/-! ## 2. Step 5 (`0x12e4..0x14ac`): Build `SessionState` (Bug34 `sendKp.publicKey` as Base Key), Relocate, Skip `log!`, Set Unack -/

set_option maxHeartbeats 400000 in
private theorem bug34_build_1338_to_1364 {Keep : SepProp} {rb0 rM : MachineRegs}
    {rem pa6b sa6b : Nat} {post : BitVec 64 → SepProp}
    (sretPtr ctPtr ctLen : BitVec 64) (ctBs sendRk pqState : List (BitVec 8))
    (ourIk : IdentityKey) (sendKp : KeyPair) (bundle : PreKeyBundleData)
    (ck sendCk : ChainKey) (hpl : Bug34InitPlacement pl) (hctx : Bug34InitCtx pl ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 48 + m.freeStackNeed + pops.callStack ≤ rem) (hsrk32 : sendRk.length = 32)
    (hpa6b : pops.callPhys ≤ pa6b) (hsa6b : pops.callSlots ≤ sa6b)
    (hsp : rM.sp = (rb0.sp - 7408#64) + 0x10#64) (hx19 : rM.x19 = sretPtr)
    (hx22 : rM.x22 = (rb0.sp - 7408#64) + 0x1600#64) (hx28 : rM.x28 = ctLen)
    (hx29 : rM.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 rM)
    (hok : ∀ pa7 sa7 (r10 : MachineRegs), let spB := rb0.sp - 7408#64
      pa6b - pops.callPhys ≤ pa7 → sa6b - pops.callSlots ≤ sa7 →
      r10.sp = spB + 0x10#64 → r10.x19 = sretPtr →
      r10.x22 = spB + 0x1600#64 → r10.x29 = spB + 0x1c90#64 → SimdCsEq rb0 r10 →
      Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0x1364#64)
        (ctx ∗ regsOwn r10 ∗ StackBelow (spB + 0x10#64) rem ∗ ptsToUninit (spB + 0x10#64) 0x70 ∗
          ptsToUninit (spB + 0x5f0#64) 0x1010 ∗
          SessionStructureOwn m.Block (spB + 0x1600#64) .full (bug34Sd3 ourIk bundle sendKp sendRk ck sendCk pqState ctBs) ∗
          ptsToUninit (spB + 0x1758#64) 0x538 ∗ m.Heap pa7 sa7 ∗ Keep) post) :
    let spB := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0x1338#64)
      (ctx ∗ regsOwn rM ∗ StackBelow (spB + 0x10#64) rem ∗ ptsToUninit (spB + 0x10#64) 0x60 ∗
        ptsToU64 (spB + 0x70#64) .full ctPtr ∗ ptsToU64 (spB + 0x78#64) .full (spB + 0x408#64) ∗
        BoxSliceRegsOwn m.Block ctPtr ctLen (8#8 :: ctBs) ∗ ptsToUninit (spB + 0x5f0#64) 0x2e0 ∗
        ChainKeyAt (spB + 0x8d0#64) .full ck ∗ ptsToUninit (spB + 0x8f4#64) 0x2c ∗
        ChainKeyAt (spB + 0x920#64) .full sendCk ∗ ptsToUninit (spB + 0x944#64) 0x7c ∗
        KeyPairAt (spB + 0x9c0#64) .full sendKp ∗ ptsToUninit (spB + 0xa00#64) 0x5e0 ∗
        SessionStructureOwn m.Block (spB + 0xfe0#64) .full
          { protoSessionNew 4#8 ourIk bundle.identityKey sendRk sendKp.publicKey pqState with
            receiverChains := [{ senderRatchetKey := bundle.signedPreKeyPublic.serialize
                                 senderRatchetKeyPrivate := [], messageKeys := []
                                 chainKey := some (.ofChainKey ck) }] } ∗
        ptsToUninit (spB + 0x1138#64) 0x4c8 ∗ ptsToUninit (spB + 0x1600#64) 344 ∗
        ptsToUninit (spB + 0x1758#64) 0x4e8 ∗ ptsTo (spB + 0x1c40#64) .full sendRk ∗
        ptsToUninit (spB + 0x1c60#64) 24 ∗ ptsToUninit (spB + 0x1c78#64) 24 ∗ m.Heap pa6b sa6b ∗ Keep) post := by
  have _ := hctx.initiate
  have _ := hpl.no_veneers bug34InitiateAtom.id 0x134c
  have _ := hpl.no_veneers bug34InitiateAtom.id 0x1360
  have ⟨hspF_al, _, _, _, _, h1600_al, h1600_344, _, _, _⟩ := frame_bounds hsp0 hf_le
  have _ := hspF_al; have _ := hrem; have _ := hpa6b; have _ := hsa6b
  have _ := h1600_al; have _ := h1600_344; dsimp only
  rw [regs_eq_of_fields rM
    ({ rM with
        sp := (rb0.sp - 7408#64) + 0x10#64, x19 := sretPtr, x22 := (rb0.sp - 7408#64) + 0x1600#64,
        x28 := ctLen, x29 := (rb0.sp - 7408#64) + 0x1c90#64 })
    (h19 := hx19) (h22 := hx22) (h28 := hx28) (h29 := hx29) (hsp := hsp)]
  sym_steps to 0x134c
  sym_call (hproto.session_state_with_send_ok ((rb0.sp - 7408#64) + 0x1600#64) ((rb0.sp - 7408#64) + 0xfe0#64)
    ((rb0.sp - 7408#64) + 0x9c0#64) ((rb0.sp - 7408#64) + 0x920#64) .full .full
    { protoSessionNew 4#8 ourIk bundle.identityKey sendRk sendKp.publicKey pqState with
      receiverChains := [{ senderRatchetKey := bundle.signedPreKeyPublic.serialize
                           senderRatchetKeyPrivate := [], messageKeys := []
                           chainKey := some (.ofChainKey ck) }] } sendKp sendCk pa6b sa6b)
  have hcs3 := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨pa7, sa7, hpa7, hsa7⟩
  sym_steps to 0x1360
  sym_call (hproto.session_state_set_kyber_ct_ok ((rb0.sp - 7408#64) + 0x1600#64)
    { (protoSessionNew 4#8 ourIk bundle.identityKey sendRk sendKp.publicKey pqState) with
      receiverChains := [{ senderRatchetKey := bundle.signedPreKeyPublic.serialize
                           senderRatchetKeyPrivate := [], messageKeys := []
                           chainKey := some (.ofChainKey ck) }]
      senderChain := some { senderRatchetKey := sendKp.publicKey.serialize
                            senderRatchetKeyPrivate := sendKp.privateKey.bytes.toList
                            messageKeys := [], chainKey := some (.ofChainKey sendCk) } }
    (8#8 :: ctBs) pa7 sa7)
  have hcs4 := ‹CalleeSavedPreserved _ _›; sym_bind_regs r10
  refine reaches_forget_u64 ((rb0.sp - 7408#64) + 0x70#64) _ (by sep_frame; exact Entails.rfl)
    (reaches_forget_u64 ((rb0.sp - 7408#64) + 0x78#64) _ (by sep_frame; exact Entails.rfl)
      (reaches_forget_chainKey ((rb0.sp - 7408#64) + 0x8d0#64) ck (by sep_frame; exact Entails.rfl)
        (reaches_forget_chainKey ((rb0.sp - 7408#64) + 0x920#64) sendCk (by sep_frame; exact Entails.rfl)
          (reaches_forget_keyPair ((rb0.sp - 7408#64) + 0x9c0#64) sendKp (by sep_frame; exact Entails.rfl)
            (reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x1c40#64) 32 hsrk32 (by sep_frame; exact Entails.rfl) ?_)))))
  have hm_top := uninit_seg ((rb0.sp - 7408#64) + 0x10#64) [0x60, 8, 8] (N := 0x70)
  have hm_mid := uninit_seg ((rb0.sp - 7408#64) + 0x5f0#64) [0x2e0, 36, 0x2c, 36, 0x7c, 64, 0x5e0, 344, 0x4c8] (N := 0x1010)
  have hm_bot := uninit_seg ((rb0.sp - 7408#64) + 0x1758#64) [0x4e8, 32, 24, 24] (N := 0x538)
  exact Reaches.mono_pre
    (by rw [hm_top, hm_mid, hm_bot]; dsimp only [UninitSegments, protoSessionNew, bug34Sd3]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
    (hok pa7 sa7 r10 hpa7 hsa7 rfl rfl rfl rfl (simdCsEq_of_cs (simdCsEq_of_cs hsimd hcs3) hcs4))

set_option maxHeartbeats 400000 in
private theorem bug34_build_state_12e4_to_1364 {Keep : SepProp} {rb0 r9 : MachineRegs}
    {rem pa6 sa6 : Nat} {post : BitVec 64 → SepProp}
    (sretPtr ctPtr ctLen : BitVec 64) (ctBs sendRk pqState : List (BitVec 8))
    (ourIk : IdentityKey) (sendKp : KeyPair) (bundle : PreKeyBundleData)
    (ck sendCk : ChainKey) (hpl : Bug34InitPlacement pl) (hctx : Bug34InitCtx pl ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 48 + m.freeStackNeed + pops.callStack ≤ rem) (hsrk32 : sendRk.length = 32)
    (hpa6 : 3 * pops.callPhys ≤ pa6) (hsa6 : 3 * pops.callSlots ≤ sa6)
    (hsp : r9.sp = (rb0.sp - 7408#64) + 0x10#64) (hx19 : r9.x19 = sretPtr)
    (hx20 : r9.x20 = (rb0.sp - 7408#64) + 0x348#64) (hx21 : r9.x21 = (rb0.sp - 7408#64) + 0x3c8#64)
    (hx23 : r9.x23 = (rb0.sp - 7408#64) + 0x1c40#64) (hx28 : r9.x28 = ctLen)
    (hx29 : r9.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 r9)
    (hok : ∀ pa7 sa7 (r10 : MachineRegs), let spB := rb0.sp - 7408#64
      pa6 - 3 * pops.callPhys ≤ pa7 → sa6 - 3 * pops.callSlots ≤ sa7 →
      r10.sp = spB + 0x10#64 → r10.x19 = sretPtr →
      r10.x22 = spB + 0x1600#64 → r10.x29 = spB + 0x1c90#64 → SimdCsEq rb0 r10 →
      Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0x1364#64)
        (ctx ∗ regsOwn r10 ∗ StackBelow (spB + 0x10#64) rem ∗ ptsToUninit (spB + 0x10#64) 0x70 ∗
          IdentityKeyAt (spB + 0x348#64) .full ourIk ∗
          IdentityKeyAt (spB + 0x3c8#64) .full bundle.identityKey ∗
          PublicKeyAt (spB + 0x408#64) .full bundle.signedPreKeyPublic ∗ ptsToUninit (spB + 0x5f0#64) 0x1010 ∗
          SessionStructureOwn m.Block (spB + 0x1600#64) .full (bug34Sd3 ourIk bundle sendKp sendRk ck sendCk pqState ctBs) ∗
          ptsToUninit (spB + 0x1758#64) 0x538 ∗ m.Heap pa7 sa7 ∗ Keep) post) :
    let spB := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0x12e4#64)
      (ctx ∗ regsOwn r9 ∗ StackBelow (spB + 0x10#64) rem ∗ ptsToUninit (spB + 0x10#64) 0x60 ∗
        ptsToU64 (spB + 0x70#64) .full ctPtr ∗ ptsToU64 (spB + 0x78#64) .full (spB + 0x408#64) ∗
        BoxSliceRegsOwn m.Block ctPtr ctLen (8#8 :: ctBs) ∗ IdentityKeyAt (spB + 0x348#64) .full ourIk ∗
        IdentityKeyAt (spB + 0x3c8#64) .full bundle.identityKey ∗
        PublicKeyAt (spB + 0x408#64) .full bundle.signedPreKeyPublic ∗ ptsToUninit (spB + 0x5f0#64) 0x2e0 ∗
        ChainKeyAt (spB + 0x8d0#64) .full ck ∗ ptsToUninit (spB + 0x8f4#64) 0x2c ∗
        ChainKeyAt (spB + 0x920#64) .full sendCk ∗ ptsToUninit (spB + 0x944#64) 0x7c ∗
        KeyPairAt (spB + 0x9c0#64) .full sendKp ∗ ptsToUninit (spB + 0xa00#64) 0x5e0 ∗
        ptsToU64 (spB + 0xfe0#64) .full 0#64 ∗ RustVecU8Own m.Block (spB + 0xfe8#64) .full pqState ∗
        ptsToUninit (spB + 0x1000#64) 0xc40 ∗ ptsTo (spB + 0x1c40#64) .full sendRk ∗
        ptsToUninit (spB + 0x1c60#64) 0x30 ∗ m.Heap pa6 sa6 ∗ Keep) post := by
  have _ := hctx.initiate
  have _ := hpl.no_veneers bug34InitiateAtom.id 0x131c
  have _ := hpl.no_veneers bug34InitiateAtom.id 0x1334
  have ⟨hspF_al, _, _, hfe0_al, hfe0_344, h1600_al, h1600_344, _, h1c40_32, h1c60_24⟩ := frame_bounds hsp0 hf_le
  have h9c0_64 : ((rb0.sp - 7408#64) + 0x9c0#64).toNat + 64 ≤ 2 ^ 64 := by bv_omega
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
  have _ := hspF_al; have _ := hrem; have _ := h1c40_32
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
        sp := (rb0.sp - 7408#64) + 0x10#64, x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x348#64,
        x21 := (rb0.sp - 7408#64) + 0x3c8#64, x23 := (rb0.sp - 7408#64) + 0x1c40#64,
        x28 := ctLen, x29 := (rb0.sp - 7408#64) + 0x1c90#64 })
    (h19 := hx19) (h20 := hx20) (h21 := hx21) (h23 := hx23) (h28 := hx28) (h29 := hx29) (hsp := hsp)]
  sym_steps to 0x131c
  have hpq_dst : (ptsTo ((rb0.sp - 7408#64) + 0x1c60#64) .full (leBytes64 (word64OfBytesLE bsPq 0)) ∗
      ptsTo ((rb0.sp - 7408#64) + 0x1c68#64) .full (leBytes128 (word128OfBytesLE (bsPq.drop 8) 0)) ∗
      (ptsTo ((rb0.sp - 7408#64) + 0x1c60#64) .full bsPq -∗
        RustVecU8Own m.Block ((rb0.sp - 7408#64) + 0x1c60#64) .full pqState)) ⊢
      RustVecU8Own m.Block ((rb0.sp - 7408#64) + 0x1c60#64) .full pqState := by
    have hjoin := hsplit24 ((rb0.sp - 7408#64) + 0x1c60#64)
    dsimp only [ptsToU64, ptsToU128] at hjoin; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hjoin
    rw [← sepConj_assoc, ← hjoin]; exact sepImp_mp_swap _ _
  refine reaches_apply_sub hpq_dst (by sep_frame; exact Entails.rfl) ?_
  have hunf_kp : KeyPairAt ((rb0.sp - 7408#64) + 0x9c0#64) .full sendKp =
      (PublicKeyAt ((rb0.sp - 7408#64) + 0x9c0#64) .full sendKp.publicKey ∗
        PrivateKeyAt ((rb0.sp - 7408#64) + 0x9e0#64) .full sendKp.privateKey) := by
    dsimp only [KeyPairAt]; rw [pure_eq_emp h9c0_64, emp_sepConj]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [Entails.of_eq hunf_kp]
  have _ : pops.callPhys ≤ pa6 := by omega
  have _ : pops.callSlots ≤ sa6 := by omega
  sym_call (hproto.session_state_new_ok ((rb0.sp - 7408#64) + 0x1600#64) ((rb0.sp - 7408#64) + 0x348#64)
    ((rb0.sp - 7408#64) + 0x3c8#64) ((rb0.sp - 7408#64) + 0x1c40#64) ((rb0.sp - 7408#64) + 0x9c0#64)
    ((rb0.sp - 7408#64) + 0x1c60#64) .full .full .full .full 4#8 ourIk bundle.identityKey sendRk
    sendKp.publicKey pqState pa6 sa6)
  have hcs1 := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨pa6a, sa6a, hpa6a, hsa6a⟩
  sep_rw [Entails.of_eq hunf_kp.symm]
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
  have _ : (protoSessionNew 4#8 ourIk bundle.identityKey sendRk sendKp.publicKey pqState).receiverChains.length ≤ 5 := Nat.zero_le 5
  sym_steps to 0x1334
  sym_call (hproto.session_state_with_recv_ok ((rb0.sp - 7408#64) + 0xfe0#64) ((rb0.sp - 7408#64) + 0x1600#64)
    ((rb0.sp - 7408#64) + 0x408#64) ((rb0.sp - 7408#64) + 0x8d0#64) .full .full
    (protoSessionNew 4#8 ourIk bundle.identityKey sendRk sendKp.publicKey pqState) bundle.signedPreKeyPublic ck pa6a sa6a)
  have hcs2 := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨pa6b, sa6b, hpa6b, hsa6b⟩; sym_bind_regs rM
  refine Reaches.mono_pre
    (by dsimp only [protoSessionNew, List.length_nil, Nat.zero_sub, List.nil_append, List.drop]; sep_frame; exact Entails.rfl)
    (bug34_build_1338_to_1364 (rb0 := rb0) (rM := rM) (rem := rem) (pa6b := pa6b) (sa6b := sa6b)
      sretPtr ctPtr ctLen ctBs sendRk pqState ourIk sendKp bundle ck sendCk
      hpl hctx hproto hsp0 hf_le hrem hsrk32 (by omega) (by omega) rfl rfl rfl rfl rfl
      (simdCsEq_of_cs (simdCsEq_of_cs hsimd hcs1) hcs2)
      fun pa7 sa7 r10 hpa7 hsa7 hsp10 h19_10 h22_10 h29_10 hsimd10 =>
        Reaches.mono_pre (by sep_perm) (hok pa7 sa7 r10 (by omega) (by omega) hsp10 h19_10 h22_10 h29_10 hsimd10))

private theorem pack_reloc_sd3 {block : BitVec 64 → Nat → SepProp} (spB : BitVec 64) (w0 : BitVec 64)
    (bs336 : List (BitVec 8)) (hl336 : bs336.length = 336) (sd : ProtoSessionData) :
    (ptsTo (spB + 0x460#64) .full (leBytes64 w0) ∗
      ptsTo (spB + 0x468#64) .full (leBytes64 (word64OfBytesLE (bs336.take 48) 0)) ∗
      ptsTo (spB + 0x470#64) .full (leBytes64 (word64OfBytesLE ((bs336.take 48).drop 8) 0)) ∗
      ptsTo (spB + 0x478#64) .full (leBytes64 (word64OfBytesLE ((bs336.take 48).drop 16) 0)) ∗
      ptsTo (spB + 0x480#64) .full (leBytes64 (word64OfBytesLE ((bs336.take 48).drop 24) 0)) ∗
      ptsTo (spB + 0x488#64) .full (leBytes64 (word64OfBytesLE ((bs336.take 48).drop 32) 0)) ∗
      ptsTo (spB + 0x490#64) .full (leBytes64 (word64OfBytesLE ((bs336.take 48).drop 40) 0)) ∗
      ptsTo (spB + 0x498#64) .full (bs336.drop 48) ∗
      ((ptsToU64 (spB + 0x460#64) .full w0 ∗ ptsTo ((spB + 0x460#64) + 8#64) .full bs336) -∗
        SessionStructureOwn block (spB + 0x460#64) .full sd)) ⊢
    SessionStructureOwn block (spB + 0x460#64) .full sd := by
  have hl48 : (bs336.take 48).length = 48 := by simp [hl336]
  have hb48 := (split_ptsTo_48_6x64 (spB + 0x468#64) hl48).symm
  have hb_all := (ptsTo_append (addr := spB + 0x468#64) (dq := .full)
    (bs1 := bs336.take 48) (bs2 := bs336.drop 48) (by simp [hl336])).symm
  rw [List.take_append_drop 48 bs336, show BitVec.ofNat 64 (bs336.take 48).length = 48#64 by simp [hl48]] at hb_all
  dsimp only [ptsToU64] at hb48 ⊢; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hb48 hb_all ⊢
  have hhead : (ptsTo (spB + 0x460#64) .full (leBytes64 w0) ∗
      ptsTo (spB + 0x468#64) .full (leBytes64 (word64OfBytesLE (bs336.take 48) 0)) ∗
      ptsTo (spB + 0x470#64) .full (leBytes64 (word64OfBytesLE ((bs336.take 48).drop 8) 0)) ∗
      ptsTo (spB + 0x478#64) .full (leBytes64 (word64OfBytesLE ((bs336.take 48).drop 16) 0)) ∗
      ptsTo (spB + 0x480#64) .full (leBytes64 (word64OfBytesLE ((bs336.take 48).drop 24) 0)) ∗
      ptsTo (spB + 0x488#64) .full (leBytes64 (word64OfBytesLE ((bs336.take 48).drop 32) 0)) ∗
      ptsTo (spB + 0x490#64) .full (leBytes64 (word64OfBytesLE ((bs336.take 48).drop 40) 0)) ∗
      ptsTo (spB + 0x498#64) .full (bs336.drop 48)) ⊢
      (ptsTo (spB + 0x460#64) .full (leBytes64 w0) ∗ ptsTo (spB + 0x468#64) .full bs336) := by
    rw [← hb_all, ← hb48]; simp only [sepConj_assoc]; exact Entails.rfl
  exact Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hhead) (sepImp_mp_swap _ _))

private theorem reaches_forget_reloc_scratch {pc : BitVec 64} {P R : SepProp} (spB : BitVec 64)
    {w0 v1 v2 v3 v4 v5 v6 : BitVec 64} {bs288 : List (BitVec 8)} (hl288 : bs288.length = 288)
    {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (ptsToUninit (spB + 0x5f0#64) 0x180 ∗ ptsTo (spB + 0x770#64) .full bs288 ∗
      ptsToUninit (spB + 0x890#64) 0xd70 ∗ ptsToU64 (spB + 0x1600#64) .full w0 ∗
      ptsToU64 (spB + 0x1608#64) .full v1 ∗ ptsToU64 (spB + 0x1610#64) .full v2 ∗
      ptsToU64 (spB + 0x1618#64) .full v3 ∗ ptsToU64 (spB + 0x1620#64) .full v4 ∗
      ptsToU64 (spB + 0x1628#64) .full v5 ∗ ptsToU64 (spB + 0x1630#64) .full v6 ∗
      ptsTo (spB + 0x1638#64) .full bs288 ∗ ptsToUninit (spB + 0x1758#64) 0x538) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit (spB + 0x5f0#64) 0x16a0 ∗ R) post) :
    Reaches onExit pc P post := by
  have hm_5f0 := uninit_seg (spB + 0x5f0#64) [0x180, 288, 0xd70, 8, 8, 8, 8, 8, 8, 8, 288, 0x538] (N := 0x16a0)
  refine Reaches.mono_pre hperm (reaches_forget_ptsTo_len (spB + 0x770#64) 288 hl288 (by sep_frame; exact Entails.rfl)
    (reaches_forget_u64 (spB + 0x1600#64) w0 (by sep_frame; exact Entails.rfl)
      (reaches_forget_u64 (spB + 0x1608#64) v1 (by sep_frame; exact Entails.rfl)
        (reaches_forget_u64 (spB + 0x1610#64) v2 (by sep_frame; exact Entails.rfl)
          (reaches_forget_u64 (spB + 0x1618#64) v3 (by sep_frame; exact Entails.rfl)
            (reaches_forget_u64 (spB + 0x1620#64) v4 (by sep_frame; exact Entails.rfl)
              (reaches_forget_u64 (spB + 0x1628#64) v5 (by sep_frame; exact Entails.rfl)
                (reaches_forget_u64 (spB + 0x1630#64) v6 (by sep_frame; exact Entails.rfl)
                  (reaches_forget_ptsTo_len (spB + 0x1638#64) 288 hl288 (by sep_frame; exact Entails.rfl) ?_)))))))))
  exact Reaches.mono_pre
    (by rw [hm_5f0]; dsimp only [UninitSegments]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm) hk

set_option maxHeartbeats 400000 in
private theorem bug34_logskip_13ac_to_1478 {Keep : SepProp} {rb0 rK : MachineRegs} {rem : Nat}
    {post : BitVec 64 → SepProp} (sretPtr w0 : BitVec 64) (bs336 : List (BitVec 8))
    (hl336 : bs336.length = 336) (sd : ProtoSessionData)
    (hctx : Bug34InitCtx pl ctx) (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hsp : rK.sp = (rb0.sp - 7408#64) + 0x10#64) (hx19 : rK.x19 = sretPtr) (hx20 : rK.x20 = w0)
    (hx21 : rK.x21 = word64OfBytesLE ((bs336.take 48).drop 24) 0)
    (hx22 : rK.x22 = (rb0.sp - 7408#64) + 0x80#64)
    (hx23 : rK.x23 = word64OfBytesLE ((bs336.take 48).drop 32) 0)
    (hx24 : rK.x24 = word64OfBytesLE ((bs336.take 48).drop 40) 0)
    (hx25 : rK.x25 = word64OfBytesLE (bs336.take 48) 0)
    (hx26 : rK.x26 = word64OfBytesLE ((bs336.take 48).drop 8) 0)
    (hx27 : rK.x27 = word64OfBytesLE ((bs336.take 48).drop 16) 0)
    (hx29 : rK.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 rK)
    (hok : ∀ rM : MachineRegs, let spB := rb0.sp - 7408#64
      rM.sp = spB + 0x10#64 → rM.x19 = sretPtr → rM.x20 = spB + 0x460#64 → rM.x22 = spB + 0x80#64 →
      rM.x29 = spB + 0x1c90#64 → SimdCsEq rb0 rM →
      Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0x1478#64)
        (ctx ∗ regsOwn rM ∗ StackBelow (spB + 0x10#64) rem ∗ SessionStructureOwn m.Block (spB + 0x460#64) .full sd ∗
          ptsToUninit (spB + 0x5b8#64) 1 ∗ ptsToU8 (spB + 0x5b9#64) .full 1#8 ∗
          ptsToUninit (spB + 0x5ba#64) 6 ∗ ptsToUninit (spB + 0x5c0#64) 24 ∗
          ptsToUninit (spB + 0x5f0#64) 0x16a0 ∗ Keep) post) :
    let spB := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0x13ac#64)
      (ctx ∗ regsOwn rK ∗ StackBelow (spB + 0x10#64) rem ∗ ptsToUninit (spB + 0x460#64) 8 ∗
        ptsToUninit (spB + 0x468#64) 8 ∗ ptsToUninit (spB + 0x470#64) 8 ∗ ptsToUninit (spB + 0x478#64) 8 ∗
        ptsToUninit (spB + 0x480#64) 8 ∗ ptsToUninit (spB + 0x488#64) 8 ∗ ptsToUninit (spB + 0x490#64) 8 ∗
        ptsTo (spB + 0x498#64) .full (bs336.drop 48) ∗ ptsToUninit (spB + 0x5b8#64) 1 ∗
        ptsToUninit (spB + 0x5b9#64) 1 ∗ ptsToUninit (spB + 0x5ba#64) 6 ∗ ptsToUninit (spB + 0x5c0#64) 24 ∗
        ptsToUninit (spB + 0x5f0#64) 0x180 ∗ ptsTo (spB + 0x770#64) .full (bs336.drop 48) ∗
        ptsToUninit (spB + 0x890#64) 0xd70 ∗ ptsToU64 (spB + 0x1600#64) .full w0 ∗
        ptsToU64 (spB + 0x1608#64) .full (word64OfBytesLE (bs336.take 48) 0) ∗
        ptsToU64 (spB + 0x1610#64) .full (word64OfBytesLE ((bs336.take 48).drop 8) 0) ∗
        ptsToU64 (spB + 0x1618#64) .full (word64OfBytesLE ((bs336.take 48).drop 16) 0) ∗
        ptsToU64 (spB + 0x1620#64) .full (word64OfBytesLE ((bs336.take 48).drop 24) 0) ∗
        ptsToU64 (spB + 0x1628#64) .full (word64OfBytesLE ((bs336.take 48).drop 32) 0) ∗
        ptsToU64 (spB + 0x1630#64) .full (word64OfBytesLE ((bs336.take 48).drop 40) 0) ∗
        ptsTo (spB + 0x1638#64) .full (bs336.drop 48) ∗ ptsToUninit (spB + 0x1758#64) 0x538 ∗
        ((ptsToU64 (spB + 0x460#64) .full w0 ∗ ptsTo ((spB + 0x460#64) + 8#64) .full bs336) -∗
          SessionStructureOwn m.Block (spB + 0x460#64) .full sd) ∗ Keep) post := by
  have _ := hctx.initiate; have hl288 : (bs336.drop 48).length = 288 := by simp [hl336]
  have _ := hsp0; have _ := hf_le; dsimp only
  rw [regs_eq_of_fields rK
    ({ rK with
        sp := (rb0.sp - 7408#64) + 0x10#64, x19 := sretPtr, x20 := w0,
        x21 := word64OfBytesLE ((bs336.take 48).drop 24) 0, x22 := (rb0.sp - 7408#64) + 0x80#64,
        x23 := word64OfBytesLE ((bs336.take 48).drop 32) 0, x24 := word64OfBytesLE ((bs336.take 48).drop 40) 0,
        x25 := word64OfBytesLE (bs336.take 48) 0, x26 := word64OfBytesLE ((bs336.take 48).drop 8) 0,
        x27 := word64OfBytesLE ((bs336.take 48).drop 16) 0, x29 := (rb0.sp - 7408#64) + 0x1c90#64 })
    (h19 := hx19) (h20 := hx20) (h21 := hx21) (h22 := hx22) (h23 := hx23)
    (h24 := hx24) (h25 := hx25) (h26 := hx26) (h27 := hx27) (h29 := hx29) (hsp := hsp)]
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
private theorem bug34_reloc_1364_to_1478 {Keep : SepProp} {rb0 r10 : MachineRegs} {rem : Nat}
    {post : BitVec 64 → SepProp} (sretPtr : BitVec 64) (sd : ProtoSessionData)
    (hpl : Bug34InitPlacement pl) (hctx : Bug34InitCtx pl ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat) (hrem : 0 ≤ rem)
    (hsp : r10.sp = (rb0.sp - 7408#64) + 0x10#64) (hx19 : r10.x19 = sretPtr)
    (hx22 : r10.x22 = (rb0.sp - 7408#64) + 0x1600#64) (hx29 : r10.x29 = (rb0.sp - 7408#64) + 0x1c90#64)
    (hsimd : SimdCsEq rb0 r10)
    (hok : ∀ rM : MachineRegs, let spB := rb0.sp - 7408#64
      rM.sp = spB + 0x10#64 → rM.x19 = sretPtr → rM.x20 = spB + 0x460#64 → rM.x22 = spB + 0x80#64 →
      rM.x29 = spB + 0x1c90#64 → SimdCsEq rb0 rM →
      Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0x1478#64)
        (ctx ∗ regsOwn rM ∗ StackBelow (spB + 0x10#64) rem ∗ SessionStructureOwn m.Block (spB + 0x460#64) .full sd ∗
          ptsToUninit (spB + 0x5b8#64) 1 ∗ ptsToU8 (spB + 0x5b9#64) .full 1#8 ∗
          ptsToUninit (spB + 0x5ba#64) 6 ∗ ptsToUninit (spB + 0x5c0#64) 24 ∗
          ptsToUninit (spB + 0x5f0#64) 0x16a0 ∗ Keep) post) :
    let spB := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0x1364#64)
      (ctx ∗ regsOwn r10 ∗ StackBelow (spB + 0x10#64) rem ∗ ptsToUninit (spB + 0x460#64) 0x178 ∗
        ptsToUninit (spB + 0x5f0#64) 0x1010 ∗ SessionStructureOwn m.Block (spB + 0x1600#64) .full sd ∗
        ptsToUninit (spB + 0x1758#64) 0x538 ∗ Keep) post := by
  have _ := hctx.initiate
  have _ := hpl.no_veneers bug34InitiateAtom.id 0x138c
  have _ := hpl.no_veneers bug34InitiateAtom.id 0x13a8
  have hspF_al : ((rb0.sp - 7408#64) + 0x10#64).toNat % 16 = 0 := by bv_omega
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
  have _ := hspF_al; have _ := hrem; dsimp only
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
        sp := (rb0.sp - 7408#64) + 0x10#64, x19 := sretPtr, x22 := (rb0.sp - 7408#64) + 0x1600#64,
        x29 := (rb0.sp - 7408#64) + 0x1c90#64 })
    (h19 := hx19) (h22 := hx22) (h29 := hx29) (hsp := hsp)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x138c
  sym_call (memcpy_uninit_ctx_ok .full (bs336.drop 48) hpl.sym_memcpy hctx.memcpy)
  have hcsM1 := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨_⟩
  sym_steps to 0x1394; sym_branch hcmn1
  · exact False.elim (neg1_add1_ne_zero_iff hw0.1 (beq_iff_eq.mp hcmn1))
  sym_steps to 0x13a8
  sym_call (memcpy_uninit_ctx_ok .full (bs336.drop 48) hpl.sym_memcpy hctx.memcpy)
  have hcsM2 := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨_⟩; sym_bind_regs rK
  exact Reaches.mono_pre (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
    (bug34_logskip_13ac_to_1478 (rb0 := rb0) (rK := rK) (rem := rem) sretPtr w0 bs336 hl336 sd
      hctx hproto hsp0 hf_le rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (simdCsEq_of_cs (simdCsEq_of_cs hsimd hcsM1) hcsM2) hok)

set_option maxHeartbeats 400000 in
private theorem bug34_unack_1478_to_14ac {Keep : SepProp} {rb0 rM : MachineRegs}
    {rem pa7 sa7 : Nat} {dqB : Dfrac} {post : BitVec 64 → SepProp}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr : BitVec 64)
    (ctBs sendRk pqState : List (BitVec 8)) (ourIk : IdentityKey) (basePub : PublicKey)
    (sendKp : KeyPair) (bundle : PreKeyBundleData) (ck sendCk : ChainKey)
    (hpl : Bug34InitPlacement pl) (hctx : Bug34InitCtx pl ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hsp0 : rb0.sp.toNat % 16 = 0) (_hf_le : 7408 ≤ rb0.sp.toNat) (hrem : pops.callStack ≤ rem)
    (hpa7 : pops.callPhys ≤ pa7) (hsa7 : pops.callSlots ≤ sa7)
    (hsp : rM.sp = (rb0.sp - 7408#64) + 0x10#64) (hx19 : rM.x19 = sretPtr)
    (hx20 : rM.x20 = (rb0.sp - 7408#64) + 0x460#64) (hx22 : rM.x22 = (rb0.sp - 7408#64) + 0x80#64)
    (hx29 : rM.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 rM)
    (hok : ∀ pa8 sa8 (r11 : MachineRegs), let spB := rb0.sp - 7408#64
      pa7 - pops.callPhys ≤ pa8 → sa7 - pops.callSlots ≤ sa8 →
      r11.sp = spB + 0x10#64 → r11.x19 = sretPtr →
      r11.x20 = spB + 0x460#64 → r11.x22 = spB + 0x80#64 → r11.x29 = spB + 0x1c90#64 → SimdCsEq rb0 r11 →
      Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0x14ac#64)
        (ctx ∗ regsOwn r11 ∗ StackBelow (spB + 0x10#64) rem ∗
          InitiateLocals pl spB remotePtr localPtr sessPtr idPtr bundlePtr ∗
          OptPreKeyIdAt (spB + 0x300#64) .full bundle.preKeyId ∗ PublicKeyAt (spB + 0x298#64) .full basePub ∗
          SessionStructureOwn m.Block (spB + 0x460#64) .full
            (bug34PreRegSessionState ourIk bundle basePub sendKp sendRk ck sendCk pqState ctBs) ∗
          PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ m.Heap pa8 sa8 ∗ Keep) post)
    (hunack : pops.allowSetUnack := by trivial) :
    let spB := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0x1478#64)
      (ctx ∗ regsOwn rM ∗ StackBelow (spB + 0x10#64) rem ∗
        InitiateLocals pl spB remotePtr localPtr sessPtr idPtr bundlePtr ∗
        OptPreKeyIdAt (spB + 0x300#64) .full bundle.preKeyId ∗ PublicKeyAt (spB + 0x298#64) .full basePub ∗
        SessionStructureOwn m.Block (spB + 0x460#64) .full
          (bug34Sd3 ourIk bundle sendKp sendRk ck sendCk pqState ctBs) ∗
        PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ m.Heap pa7 sa7 ∗ Keep) post := by
  have _ := hctx.initiate
  have _ := hpl.no_veneers bug34InitiateAtom.id 0x1498
  have _ := hpl.no_veneers bug34InitiateAtom.id 0x14a8
  have hspF_al : ((rb0.sp - 7408#64) + 0x10#64).toNat % 16 = 0 := by bv_omega
  have _ := hspF_al; have _ := hrem; have _ := hpa7; have _ := hsa7; dsimp only
  rw [regs_eq_of_fields rM
    ({ rM with
        sp := (rb0.sp - 7408#64) + 0x10#64, x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x460#64,
        x22 := (rb0.sp - 7408#64) + 0x80#64, x29 := (rb0.sp - 7408#64) + 0x1c90#64 })
    (h19 := hx19) (h20 := hx20) (h22 := hx22) (h29 := hx29) (hsp := hsp)]
  refine reaches_apply_sub (optPreKeyIdAt_as_u32_pair ((rb0.sp - 7408#64) + 0x300#64) .full bundle.preKeyId)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨wNone⟩
  refine reaches_apply_sub (preKeyBundleOwn_ids_reg_ik_lens m.Block bundlePtr dqB bundle)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨hbnd_bundle⟩; have _ := hbnd_bundle; dsimp only [InitiateLocals]; sym_steps to 0x1498
  have _ : (0#64 : BitVec 64).toNat < 2 ^ 63 := by decide
  have _ : (0#32 : BitVec 32).toNat < 1000000000 := by decide
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  cases hpk : bundle.preKeyId
  on_goal 1 =>
    let curOpk : Option (BitVec 32) := none
    sym_call (hproto.session_state_set_unack_prekey_ok hunack ((rb0.sp - 7408#64) + 0x460#64) ((rb0.sp - 7408#64) + 0x298#64) .full
      (bug34Sd3 ourIk bundle sendKp sendRk ck sendCk pqState ctBs) none bundle.signedPreKeyId basePub 0#64 0#32 pa7 sa7 rfl)
  on_goal 2 =>
    rename_i opkId; let curOpk : Option (BitVec 32) := some opkId
    sym_call (hproto.session_state_set_unack_prekey_ok hunack ((rb0.sp - 7408#64) + 0x460#64) ((rb0.sp - 7408#64) + 0x298#64) .full
      (bug34Sd3 ourIk bundle sendKp sendRk ck sendCk pqState ctBs) (some opkId) bundle.signedPreKeyId basePub 0#64 0#32 pa7 sa7 rfl)
  all_goals
    have hcsUp := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨pa8, sa8, hpa8, hsa8⟩
    have h100_sp := ptsToU64_pair_eq ((rb0.sp - 7408#64) + 0x100#64) bundlePtr 0#64
    sep_rw [Entails.of_eq h100_sp.symm]; sym_steps to 0x14a8
    sym_call (hproto.session_state_set_unack_kyber_ok hunack ((rb0.sp - 7408#64) + 0x460#64)
      { (bug34Sd3 ourIk bundle sendKp sendRk ck sendCk pqState ctBs) with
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
      (by dsimp only [InitiateLocals, bug34Sd3, bug34PreRegSessionState, initPreRegSessionState, initBuildSessionState, curOpk]; rw [hpk]; sep_perm)
      (hok pa8 sa8 r11 hpa8 hsa8 rfl rfl rfl rfl rfl (simdCsEq_of_cs (simdCsEq_of_cs hsimd hcsUp) hcsUk))

private lemma sp_sub_7392_eq (s : BitVec 64) : s - 7392#64 = (s - 7408#64) + 0x10#64 := by bv_omega
private lemma le_3mul_of_4mul {a d : Nat} (h : 4 * d ≤ a) : 3 * d ≤ a := by omega
private lemma le_1_of_sub_4mul {a b d : Nat} (h1 : 4 * d ≤ a) (h2 : a - 3 * d ≤ b) : d ≤ b := by omega
private lemma le_sub_4mul {a b c d : Nat} (h1 : a - 3 * d ≤ b) (h2 : b - d ≤ c) : a - 4 * d ≤ c := by omega
private lemma le_callStack_of_rem {a b rem : Nat} (h : 48 + a + b ≤ rem) : b ≤ rem := by omega

/-- Step 5 (`0x12e4..0x14ac`): assemble Bug34's `SessionStructure` (`aliceBaseKey := sendKp.publicKey`). -/
private theorem bug34_step5_12e4_to_14ac {Keep : SepProp} {rb0 r9 : MachineRegs}
    {rem pa6 sa6 : Nat} {dqB : Dfrac} {post : BitVec 64 → SepProp}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr ctPtr ctLen : BitVec 64)
    (ctBs sendRk pqState : List (BitVec 8)) (ourIk : IdentityKey) (ourIdSk : PrivateKey)
    (baseKp sendKp : KeyPair) (bundle : PreKeyBundleData) (selfS : Bool) (ck sendCk : ChainKey)
    (hpl : Bug34InitPlacement pl) (hctx : Bug34InitCtx pl ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 48 + m.freeStackNeed + pops.callStack ≤ rem) (hsrk32 : sendRk.length = 32)
    (hpa6 : 4 * pops.callPhys ≤ pa6) (hsa6 : 4 * pops.callSlots ≤ sa6)
    (hsp : r9.sp = rb0.sp - 7392#64) (hx19 : r9.x19 = sretPtr)
    (hx20 : r9.x20 = (rb0.sp - 7408#64) + 0x348#64) (hx21 : r9.x21 = (rb0.sp - 7408#64) + 0x3c8#64)
    (hx23 : r9.x23 = (rb0.sp - 7408#64) + 0x1c40#64) (hx28 : r9.x28 = ctLen)
    (hx29 : r9.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 r9)
    (hok : ∀ pa8 sa8 (r11 : MachineRegs), let spB := rb0.sp - 7408#64
      pa6 - 4 * pops.callPhys ≤ pa8 → sa6 - 4 * pops.callSlots ≤ sa8 →
      r11.sp = rb0.sp - 7392#64 → r11.x19 = sretPtr →
      r11.x20 = spB + 0x460#64 → r11.x22 = spB + 0x80#64 → r11.x29 = spB + 0x1c90#64 → SimdCsEq rb0 r11 →
      Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0x14ac#64)
        (ctx ∗ regsOwn r11 ∗ StackBelow (rb0.sp - 7392#64) rem ∗ ptsToUninit (spB + 0x10#64) 0x70 ∗
          InitiateLocals pl spB remotePtr localPtr sessPtr idPtr bundlePtr ∗
          InitiateParams45a m spB kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
          SessionStructureOwn m.Block (spB + 0x460#64) .full
            (bug34PreRegSessionState ourIk bundle baseKp.publicKey sendKp sendRk ck sendCk pqState ctBs) ∗
          ptsToUninit (spB + 0x5b8#64) 1 ∗ ptsToU8 (spB + 0x5b9#64) .full 1#8 ∗
          ptsToUninit (spB + 0x5ba#64) 6 ∗ ptsToUninit (spB + 0x5c0#64) 24 ∗
          ptsToUninit (spB + 0x5f0#64) 0x16a0 ∗ PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
          m.Heap pa8 sa8 ∗ Keep) post)
    (hunack : pops.allowSetUnack := by trivial) :
    let spB := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0x12e4#64)
      (ctx ∗ regsOwn r9 ∗ StackBelow (rb0.sp - 7392#64) rem ∗ ptsToUninit (spB + 0x10#64) 0x60 ∗
        ptsToU64 (spB + 0x70#64) .full ctPtr ∗ ptsToU64 (spB + 0x78#64) .full (spB + 0x408#64) ∗
        BoxSliceRegsOwn m.Block ctPtr ctLen (8#8 :: ctBs) ∗
        InitiateLocals pl spB remotePtr localPtr sessPtr idPtr bundlePtr ∗
        InitiateParams75c m spB kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
        ptsToUninit (spB + 0x5f0#64) 0x2e0 ∗ ChainKeyAt (spB + 0x8d0#64) .full ck ∗
        ptsToUninit (spB + 0x8f4#64) 0x2c ∗ ChainKeyAt (spB + 0x920#64) .full sendCk ∗
        ptsToUninit (spB + 0x944#64) 0x7c ∗ KeyPairAt (spB + 0x9c0#64) .full sendKp ∗
        ptsToUninit (spB + 0xa00#64) 0x5e0 ∗ ptsToU64 (spB + 0xfe0#64) .full 0#64 ∗
        RustVecU8Own m.Block (spB + 0xfe8#64) .full pqState ∗ ptsToUninit (spB + 0x1000#64) 0xc40 ∗
        ptsTo (spB + 0x1c40#64) .full sendRk ∗ ptsToUninit (spB + 0x1c60#64) 0x30 ∗
        PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ m.Heap pa6 sa6 ∗ Keep) post := by
  dsimp only
  rw [stackBelow_spF_eq rb0.sp rem]
  refine reaches_apply_sub (params75c_build_keys_lens m (rb0.sp - 7408#64) kpkClonePtr ourIk ourIdSk baseKp bundle selfS)
    (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (bug34_build_state_12e4_to_1364 (rb0 := rb0) (r9 := r9) (rem := rem) (pa6 := pa6) (sa6 := sa6)
      sretPtr ctPtr ctLen ctBs sendRk pqState ourIk sendKp bundle ck sendCk
      hpl hctx hproto hsp0 hf_le hrem hsrk32 (le_3mul_of_4mul hpa6) (le_3mul_of_4mul hsa6)
      (hsp.trans (sp_sub_7392_eq rb0.sp)) hx19 hx20 hx21 hx23 hx28 hx29 hsimd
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
    (bug34_reloc_1364_to_1478 (rb0 := rb0) (r10 := r10) (rem := rem) sretPtr
      (bug34Sd3 ourIk bundle sendKp sendRk ck sendCk pqState ctBs)
      hpl hctx hproto hsp0 hf_le (Nat.zero_le rem) hsp10 h19_10 h22_10 h29_10 hsimd10
      fun rM hspM h19M h20M h22M h29M hsimdM => ?_)
  refine reaches_apply_sub (params45a_unack_lens m (rb0.sp - 7408#64) kpkClonePtr ourIk ourIdSk baseKp bundle selfS)
    (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (bug34_unack_1478_to_14ac (rb0 := rb0) (rM := rM) (rem := rem) (pa7 := pa7) (sa7 := sa7) (dqB := dqB)
      sretPtr remotePtr localPtr sessPtr idPtr bundlePtr ctBs sendRk pqState ourIk baseKp.publicKey
      sendKp bundle ck sendCk hpl hctx hproto hsp0 hf_le (le_callStack_of_rem hrem)
      (le_1_of_sub_4mul hpa6 hpa7) (le_1_of_sub_4mul hsa6 hsa7)
      hspM h19M h20M h22M h29M hsimdM (fun pa8 sa8 r11 hpa8 hsa8 hsp11 h19_11 h20_11 h22_11 h29_11 hsimd11 => ?_)
      hunack)
  refine reaches_apply_sub (sepImp_mp_swap
      (OptPreKeyIdAt ((rb0.sp - 7408#64) + 0x300#64) .full bundle.preKeyId ∗
        PublicKeyAt ((rb0.sp - 7408#64) + 0x298#64) .full baseKp.publicKey)
      (InitiateParams45a m (rb0.sp - 7408#64) kpkClonePtr ourIk ourIdSk baseKp bundle selfS))
    (by sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre (by rw [stackBelow_spF_eq rb0.sp rem]; sep_perm)
    (hok pa8 sa8 r11 (le_sub_4mul hpa7 hpa8) (le_sub_4mul hsa7 hsa8)
      (hsp11.trans (sp_sub_7392_eq rb0.sp).symm) h19_11 h20_11 h22_11 h29_11 hsimd11)

/-! ## 3. Step 6 (`0x14ac..ret`): `get_local_reg`, `save_identity`, `store_session`, & Ok Epilogue -/

set_option maxHeartbeats 400000 in
private theorem bug34_get_local_reg_14ac_to_1630 {Keep : SepProp} {rb0 r11 : MachineRegs}
    {rem pa8 sa8 : Nat} {dqIdOwn dqFs : Dfrac} {entries : FsPath → Option FsEntry}
    {chIdOwn : DirChanges} {post : BitVec 64 → SepProp}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr : BitVec 64)
    (localRegId : BitVec 32)
    (hpl : Bug34InitPlacement pl) (hctx : Bug34InitCtx pl ctx) (hm : ctx ⊢ m.Ctx)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 128 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem)
    (hv_reg : DirValidRead entries [] chIdOwn regIdFileBytes)
    (hreg : evalGetLocalRegId entries chIdOwn = some localRegId)
    (hpa8 : 132224 + sops.pollPhys ≤ pa8) (hsa8 : 32 + sops.pollSlots ≤ sa8)
    (hsp : r11.sp = (rb0.sp - 7408#64) + 0x10#64) (hx19 : r11.x19 = sretPtr)
    (hx20 : r11.x20 = (rb0.sp - 7408#64) + 0x460#64) (hx29 : r11.x29 = (rb0.sp - 7408#64) + 0x1c90#64)
    (hsimd : SimdCsEq rb0 r11)
    (hok : ∀ pa9 sa9 (r12 : MachineRegs), let spB := rb0.sp - 7408#64
      pa8 - (132224 + sops.pollPhys) ≤ pa9 → sa8 - (32 + sops.pollSlots) ≤ sa9 →
      r12.sp = spB + 0x10#64 → r12.x19 = sretPtr → r12.x20 = spB + 0x460#64 →
      r12.x26.truncate 32 = localRegId → r12.x29 = spB + 0x1c90#64 → SimdCsEq rb0 r12 →
      Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0x1630#64)
        (ctx ∗ regsOwn r12 ∗ StackBelow (spB + 0x10#64) rem ∗
          InitiateLocals pl spB remotePtr localPtr sessPtr idPtr bundlePtr ∗
          ptsToU64 (spB + 0x5c0#64) .full (spB + 0x460#64) ∗ ptsToUninit (spB + 0x5c8#64) 16 ∗
          InitiateWakerSlotsAt (pl.atomAddr bug34WakerVtAtom.id) (spB + 0x5d8#64) ∗
          ptsToUninit (spB + 0x5f0#64) 0x16a0 ∗ DirOwn m.Block idPtr 1#64 0 dqIdOwn chIdOwn ∗
          openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa9 sa9 ∗ Keep) post) :
    let spB := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0x14ac#64)
      (ctx ∗ regsOwn r11 ∗ StackBelow (spB + 0x10#64) rem ∗
        InitiateLocals pl spB remotePtr localPtr sessPtr idPtr bundlePtr ∗
        ptsToUninit (spB + 0x5c0#64) 24 ∗
        InitiateWakerSlotsAt (pl.atomAddr bug34WakerVtAtom.id) (spB + 0x5d8#64) ∗
        ptsToUninit (spB + 0x5f0#64) 0x16a0 ∗ DirOwn m.Block idPtr 1#64 0 dqIdOwn chIdOwn ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa8 sa8 ∗ Keep) post := by
  have _ := hctx.initiate; have _ := hpl.no_veneers bug34InitiateAtom.id 0x1624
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
        sp := (rb0.sp - 7408#64) + 0x10#64, x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x460#64,
        x29 := (rb0.sp - 7408#64) + 0x1c90#64 })
    (h19 := hx19) (h20 := hx20) (h29 := hx29) (hsp := hsp)]
  dsimp only [InitiateLocals, InitiateWakerSlotsAt]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps to 0x14b8; sym_step; sym_bind_regs rCall1
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  refine reaches_blr_call (rb := rCall1) (cap := rem) (nextPc := pl.atomAddr bug34InitiateAtom.id + 0x14bc#64)
    (hs.get_local_reg_ok idPtr pa8 sa8) hspF_al rfl (by dsimp [getLocalRegistrationIdSpec, boxed16SelfTraitSpec]; omega)
    (by dsimp only [getLocalRegistrationIdSpec, boxed16SelfTraitSpec]
        rw [show rCall1.sp = (rb0.sp - 7408#64) + 0x10#64 from rfl, pure_eq_emp ⟨rfl, hpa16, hsa16⟩, emp_sepConj]
        sep_frame; exact Entails.rfl)
    fun r1 hcs1 => ?_
  rw [show rCall1.sp = (rb0.sp - 7408#64) + 0x10#64 from rfl]
  dsimp only [getLocalRegistrationIdSpec, boxed16SelfTraitSpec]; sym_open_inv as ⟨hvt1⟩
  refine reaches_pers_extract hs.vt_get_local_reg ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  rw [regs_eq_of_fields r1
    ({ r1 with
        sp := (rb0.sp - 7408#64) + 0x10#64, x1 := pl.atomAddr getLocalRegistrationIdFutVtAtom.id,
        x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x460#64, x29 := (rb0.sp - 7408#64) + 0x1c90#64 })
    (h1 := hvt1) (h19 := hcs1.x19_eq) (h20 := hcs1.x20_eq) (h29 := hcs1.x29_eq) (hsp := hcs1.sp_eq)]
  sym_steps to 0x14d4; sym_step; sym_bind_regs rCall2
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  refine reaches_blr_call (rb := rCall2) (cap := rem) (nextPc := pl.atomAddr bug34InitiateAtom.id + 0x14d8#64)
    (hs.poll_get_local_reg_ok ((rb0.sp - 7408#64) + 0x1600#64) r1.x0 idPtr dqIdOwn dqFs entries chIdOwn
      (pa8 - mallocPhysCost 16) (sa8 - mallocSlotsCost 16))
    hspF_al rfl (by dsimp [getLocalRegistrationIdPollSpec]; omega)
    (by dsimp only [getLocalRegistrationIdPollSpec]
        rw [show rCall2.sp = (rb0.sp - 7408#64) + 0x10#64 from rfl,
          pure_eq_emp ⟨rfl, rfl, h1600_al, h1600_48, hv_reg, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl)
    fun r2 hcs2 => ?_
  rw [show rCall2.sp = (rb0.sp - 7408#64) + 0x10#64 from rfl]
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
        sp := (rb0.sp - 7408#64) + 0x10#64, x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x460#64,
        x29 := (rb0.sp - 7408#64) + 0x1c90#64 })
    (h19 := hcs2.x19_eq) (h20 := hcs2.x20_eq) (h29 := hcs2.x29_eq) (hsp := hcs2.sp_eq)]
  dsimp only [resultOkNeg2Word, ptsToU64]; sym_steps to 0x1608; sym_bind_regs rD0
  refine bug34_opt_drop_1608 (rb := rD0) (rem := rem) hctx hs.fut_drop_noop_ok hspF_al rfl
    (by rw [show rD0.sp = (rb0.sp - 7408#64) + 0x10#64 from rfl]; sep_frame; exact Entails.rfl) fun rD1 hcsD1 => ?_
  rw [show rD0.sp = (rb0.sp - 7408#64) + 0x10#64 from rfl]
  rw [regs_eq_of_fields rD1
    ({ rD1 with
        sp := (rb0.sp - 7408#64) + 0x10#64, x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x460#64,
        x22 := pl.atomAddr getLocalRegistrationIdFutVtAtom.id,
        x25 := 0xfffffffffffffffe#64, x26 := word64OfBytesLE bs40 0,
        x28 := r1.x0, x29 := (rb0.sp - 7408#64) + 0x1c90#64 })
    (h19 := hcsD1.x19_eq) (h20 := hcsD1.x20_eq) (h22 := hcsD1.x22_eq) (h25 := hcsD1.x25_eq)
    (h26 := hcsD1.x26_eq) (h28 := hcsD1.x28_eq) (h29 := hcsD1.x29_eq) (hsp := hcsD1.sp_eq)]
  refine reaches_forget_boxed16Self r1.x0 idPtr 1#8 (by sep_frame; exact Entails.rfl) fun hne_fut => ?_
  have _ := hne_fut; sym_steps to 0x1624
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (dealloc_no_refund_in_rt_ctx m r1.x0 16 pa9 sa9 hpl.runtime hs.runtimeCtx hm)
  have hcsF := ‹CalleeSavedPreserved _ _›
  (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x1630; sym_bind_regs r12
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
private theorem bug34_save_id_1630_to_1730 {Keep : SepProp} {rb0 r12 : MachineRegs}
    {rem pa9 sa9 : Nat} {dqR dqB dqFs : Dfrac} {entries : FsPath → Option FsEntry}
    {rName : List (BitVec 8)} {rDev : BitVec 8} {chIdPeers : DirChanges}
    {post : BitVec 64 → SepProp}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr : BitVec 64)
    (ctBs sendRk pqState : List (BitVec 8)) (ourIk : IdentityKey) (basePub : PublicKey)
    (sendKp : KeyPair) (bundle : PreKeyBundleData) (ck sendCk : ChainKey) (localRegId : BitVec 32)
    (hpl : Bug34InitPlacement pl) (hctx : Bug34InitCtx pl ctx) (hm : ctx ⊢ m.Ctx)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 48 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem)
    (hid_80 : idPtr.toNat + 80 ≤ 2 ^ 64) (hrn_len : rName.length ≤ 8180)
    (hpeers_cap : chIdPeers.length ≤ 64)
    (hv_peers : DirValidRead entries identitiesDirBytes chIdPeers rName)
    (hpeer : evalPeerIdentity entries chIdPeers rName = some none)
    (hpa9 : 132608 + sops.pollPhys ≤ pa9) (hsa9 : 32 + sops.pollSlots ≤ sa9)
    (hsp : r12.sp = (rb0.sp - 7408#64) + 0x10#64) (hx19 : r12.x19 = sretPtr)
    (hx20 : r12.x20 = (rb0.sp - 7408#64) + 0x460#64) (hx26 : r12.x26.truncate 32 = localRegId)
    (hx29 : r12.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 r12)
    (hok : ∀ pa10 sa10 (r13 : MachineRegs), let spB := rb0.sp - 7408#64
      pa9 - (132608 + sops.pollPhys) ≤ pa10 → sa9 - (32 + sops.pollSlots) ≤ sa10 →
      r13.sp = spB + 0x10#64 → r13.x19 = sretPtr → r13.x20 = spB + 0x460#64 →
      r13.x29 = spB + 0x1c90#64 → SimdCsEq rb0 r13 →
      Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0x1730#64)
        (ctx ∗ regsOwn r13 ∗ StackBelow (spB + 0x10#64) rem ∗
          InitiateLocals pl spB remotePtr localPtr sessPtr idPtr bundlePtr ∗
          SessionStructureOwn m.Block (spB + 0x460#64) .full
            (bug34BuildSessionState ourIk bundle basePub sendKp sendRk ck sendCk pqState ctBs localRegId) ∗
          ptsToU8 (spB + 0x5b9#64) .full 1#8 ∗ ptsToUninit (spB + 0x5c0#64) 24 ∗
          InitiateWakerSlotsAt (pl.atomAddr bug34WakerVtAtom.id) (spB + 0x5d8#64) ∗
          ptsToUninit (spB + 0x5f0#64) 0x16a0 ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗
          DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full
            (dirUpsert chIdPeers rName bundle.identityKey.publicKey.serialize) ∗
          PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ openatCap ∗ fsEntries dqFs entries ∗
          m.Heap pa10 sa10 ∗ Keep) post) :
    let spB := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0x1630#64)
      (ctx ∗ regsOwn r12 ∗ StackBelow (spB + 0x10#64) rem ∗
        InitiateLocals pl spB remotePtr localPtr sessPtr idPtr bundlePtr ∗
        SessionStructureOwn m.Block (spB + 0x460#64) .full
          (bug34PreRegSessionState ourIk bundle basePub sendKp sendRk ck sendCk pqState ctBs) ∗
        ptsToU8 (spB + 0x5b9#64) .full 1#8 ∗ ptsToU64 (spB + 0x5c0#64) .full (spB + 0x460#64) ∗
        ptsToUninit (spB + 0x5c8#64) 16 ∗
        InitiateWakerSlotsAt (pl.atomAddr bug34WakerVtAtom.id) (spB + 0x5d8#64) ∗
        ptsToUninit (spB + 0x5f0#64) 0x16a0 ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ openatCap ∗ fsEntries dqFs entries ∗
        m.Heap pa9 sa9 ∗ Keep) post := by
  have _ := hctx.initiate; have _ := hpl.no_veneers bug34InitiateAtom.id 0x1724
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
    (bug34PreRegSessionState ourIk bundle basePub sendKp sendRk ck sendCk pqState ctBs)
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
        sp := (rb0.sp - 7408#64) + 0x10#64, x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x460#64,
        x29 := (rb0.sp - 7408#64) + 0x1c90#64 })
    (h19 := hx19) (h20 := hx20) (h29 := hx29) (hsp := hsp)]
  sym_steps to 0x1654; sym_step; sym_bind_regs rCall1
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  refine reaches_blr_call (rb := rCall1) (cap := rem) (nextPc := pl.atomAddr bug34InitiateAtom.id + 0x1658#64)
    (hs.save_identity_ok idPtr remotePtr (bundlePtr + 0x78#64) pa9 sa9) hspF_al rfl
    (by dsimp [saveIdentitySpec, boxed32Ptr3TraitSpec]; omega)
    (by dsimp only [saveIdentitySpec, boxed32Ptr3TraitSpec]
        rw [show rCall1.sp = (rb0.sp - 7408#64) + 0x10#64 from rfl, pure_eq_emp ⟨rfl, rfl, rfl, hpa32, hsa32⟩, emp_sepConj]
        sep_frame; exact Entails.rfl)
    fun r1 hcs1 => ?_
  rw [show rCall1.sp = (rb0.sp - 7408#64) + 0x10#64 from rfl]
  dsimp only [saveIdentitySpec, boxed32Ptr3TraitSpec]; sym_open_inv as ⟨hvt1⟩
  refine reaches_pers_extract hs.vt_save_identity ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  have hpack_sd : (ptsTo ((rb0.sp - 7408#64) + 0x5b0#64) .full (leBytes32 bundle.registrationId) ∗
      ptsTo ((rb0.sp - 7408#64) + 0x5b4#64) .full (leBytes32 (r12.x26.truncate 32)) ∗
      ((ptsToU32 ((rb0.sp - 7408#64) + 0x5b0#64) .full bundle.registrationId ∗
          ptsToU32 ((rb0.sp - 7408#64) + 0x5b4#64) .full localRegId) -∗
        SessionStructureOwn m.Block ((rb0.sp - 7408#64) + 0x460#64) .full
          (bug34BuildSessionState ourIk bundle basePub sendKp sendRk ck sendCk pqState ctBs localRegId))) ⊢
      SessionStructureOwn m.Block ((rb0.sp - 7408#64) + 0x460#64) .full
        (bug34BuildSessionState ourIk bundle basePub sendKp sendRk ck sendCk pqState ctBs localRegId) := by
    rw [hx26]; dsimp only [ptsToU32]
    exact Entails.trans (by rw [← sepConj_assoc]; exact Entails.rfl) (sepImp_mp_swap _ _)
  refine reaches_apply_sub hpack_sd
    (by dsimp only [bug34PreRegSessionState, bug34BuildSessionState, initPreRegSessionState]; sep_frame; exact Entails.rfl) ?_
  rw [regs_eq_of_fields r1
    ({ r1 with
        sp := (rb0.sp - 7408#64) + 0x10#64, x1 := pl.atomAddr saveIdentityFutVtAtom.id,
        x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x460#64, x29 := (rb0.sp - 7408#64) + 0x1c90#64 })
    (h1 := hvt1) (h19 := hcs1.x19_eq) (h20 := hcs1.x20_eq) (h29 := hcs1.x29_eq) (hsp := hcs1.sp_eq)]
  refine reaches_forget_u64 ((rb0.sp - 7408#64) + 0x5c0#64) _ (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x1670; sym_step; sym_bind_regs rCall2
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  refine reaches_blr_call (rb := rCall2) (cap := rem) (nextPc := pl.atomAddr bug34InitiateAtom.id + 0x1674#64)
    (hs.poll_save_identity_ok ((rb0.sp - 7408#64) + 0x1600#64) r1.x0 idPtr remotePtr (bundlePtr + 0x78#64)
      dqR dqB dqFs entries chIdPeers rName rDev bundle.identityKey (pa9 - mallocPhysCost 32) (sa9 - mallocSlotsCost 32))
    hspF_al rfl (by dsimp [saveIdentityPollSpec]; omega)
    (by dsimp only [saveIdentityPollSpec]
        rw [show rCall2.sp = (rb0.sp - 7408#64) + 0x10#64 from rfl,
          pure_eq_emp ⟨rfl, rfl, h1600_al, h1600_48, hid_80, hrn_len, hpeers_cap, hv_peers, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl)
    fun r2 hcs2 => ?_
  rw [show rCall2.sp = (rb0.sp - 7408#64) + 0x10#64 from rfl]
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
        sp := (rb0.sp - 7408#64) + 0x10#64, x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x460#64,
        x29 := (rb0.sp - 7408#64) + 0x1c90#64 })
    (h19 := hcs2.x19_eq) (h20 := hcs2.x20_eq) (h29 := hcs2.x29_eq) (hsp := hcs2.sp_eq)]
  dsimp only [resultOkNeg2Word, ptsToU64]; sym_steps to 0x1708; sym_bind_regs rD0
  refine bug34_opt_drop_1708 (rb := rD0) (rem := rem) hctx hs.fut_drop_noop_ok hspF_al rfl
    (by rw [show rD0.sp = (rb0.sp - 7408#64) + 0x10#64 from rfl]; sep_frame; exact Entails.rfl) fun rD1 hcsD1 => ?_
  rw [show rD0.sp = (rb0.sp - 7408#64) + 0x10#64 from rfl]
  rw [regs_eq_of_fields rD1
    ({ rD1 with
        sp := (rb0.sp - 7408#64) + 0x10#64, x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x460#64,
        x22 := pl.atomAddr saveIdentityFutVtAtom.id, x25 := 0xfffffffffffffffe#64,
        x28 := r1.x0, x29 := (rb0.sp - 7408#64) + 0x1c90#64 })
    (h19 := hcsD1.x19_eq) (h20 := hcsD1.x20_eq) (h22 := hcsD1.x22_eq) (h25 := hcsD1.x25_eq)
    (h28 := hcsD1.x28_eq) (h29 := hcsD1.x29_eq) (hsp := hcsD1.sp_eq)]
  refine reaches_forget_boxed32Ptr3 r1.x0 idPtr remotePtr (bundlePtr + 0x78#64) 1#8
    (by sep_frame; exact Entails.rfl) fun hne_fut => ?_
  have _ := hne_fut; sym_steps to 0x1724
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (dealloc_no_refund_in_rt_ctx m r1.x0 32 pa10 sa10 hpl.runtime hs.runtimeCtx hm)
  have hcsF := ‹CalleeSavedPreserved _ _›
  (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x1730; sym_bind_regs r13
  refine reaches_reset_5c0_2x8 (rb0.sp - 7408#64) (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl)
    (reaches_reset_5f0_poll48 (rb0.sp - 7408#64) hl40
      (by dsimp only [resultOkNeg2Word, ptsToU64]; sep_frame; exact Entails.rfl) ?_)
  exact Reaches.mono_pre
    (by dsimp only [InitiateLocals, InitiateWakerSlotsAt, ptsToU64]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
    (hok pa10 sa10 r13 (by omega) (by omega) rfl rfl rfl rfl
      (simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs hsimd hcs1) hcs2) hcsD1) hcsF))

set_option maxHeartbeats 400000 in
private theorem bug34_ok_180c_to_ret {Frame Out : SepProp} {rb0 rb : MachineRegs} {rem pa sa : Nat}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair)
    (bundle : PreKeyBundleData) (selfS : Bool) (newSd : ProtoSessionData)
    (hpl : Bug34InitPlacement pl) (hctx : Bug34InitCtx pl ctx) (hm : ctx ⊢ m.Ctx)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 128 + m.freeStackNeed ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hkpk_len : bundle.kyberPreKeyPublicRaw.length = 1568)
    (hsp : rb.sp = (rb0.sp - 7408#64) + 0x10#64) (hx19 : rb.x19 = sretPtr) (hsimd : SimdCsEq rb0 rb)
    (hwand : PollReadyUnitResultOwn m.Block sretPtr true ∗ m.Heap pa sa ∗ Frame ⊢ Out) :
    let spB := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0x180c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (spB + 0x10#64) rem ∗ ptsToUninit sretPtr 48 ∗
        ptsToUninit (spB + 0x10#64) 0x70 ∗
        InitiateLocals pl spB remotePtr localPtr sessPtr idPtr bundlePtr ∗
        SessionRecordRawOwn m.Block (spB + 0x128#64) .full [] (some newSd) ∗
        InitiateParams45a m spB kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
        ptsToUninit (spB + 0x460#64) 344 ∗ ptsToUninit (spB + 0x5b8#64) 1 ∗
        ptsToU8 (spB + 0x5b9#64) .full 0#8 ∗ ptsToUninit (spB + 0x5ba#64) 6 ∗
        ptsToUninit (spB + 0x5c0#64) 24 ∗
        InitiateWakerSlotsAt (pl.atomAddr bug34WakerVtAtom.id) (spB + 0x5d8#64) ∗
        ptsToUninit (spB + 0x5f0#64) 0x16a0 ∗ SavedRegs96 (spB + 0x1c90#64) rb0 ∗
        m.Heap pa sa ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7392) ∗ Out) := by
  have _ := hctx.initiate
  have _ := hpl.no_veneers bug34InitiateAtom.id 0x1820
  have _ := hpl.no_veneers bug34InitiateAtom.id 0x1838
  have _ := hpl.no_veneers bug34InitiateAtom.id 0x18b4
  have hspF_al : ((rb0.sp - 7408#64) + 0x10#64).toNat % 16 = 0 := by bv_omega
  have _ := hspF_al; dsimp only
  dsimp only [InitiateParams45a]; sym_open_inv as ⟨hkpk_ne, hkpk_bnd⟩; have _ := hkpk_ne; have _ := hkpk_bnd
  refine reaches_forget_ptsTo_len kpkClonePtr 1568 hkpk_len (by sep_frame; exact Entails.rfl) ?_
  rw [regs_eq_of_fields rb { rb with sp := (rb0.sp - 7408#64) + 0x10#64, x19 := sretPtr } (h19 := hx19) (hsp := hsp)]
  sym_steps to 0x1820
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
  sym_steps to 0x182c; sym_branch heq1
  · exact False.elim (ss_cap_ne_neg1 hss63 (beq_iff_eq.mp heq1))
  · have hss_back : ptsToU64 ((rb0.sp - 7408#64) + 0x140#64) .full (BitVec.ofNat 64 ssCap) ∗ ssRest ∗
        (ptsToU64 ((rb0.sp - 7408#64) + 0x140#64) .full (BitVec.ofNat 64 ssCap) ∗ ssRest -∗
          SessionStructureOwn m.Block ((rb0.sp - 7408#64) + 0x140#64) .full newSd) ⊢
        SessionStructureOwn m.Block ((rb0.sp - 7408#64) + 0x140#64) .full newSd := by
      rw [← sepConj_assoc]; exact sepImp_mp_swap _ _
    refine reaches_apply_sub hss_back (by sep_frame; exact Entails.rfl) ?_
    (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x1838
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (bug34_drop_glue_ss_ok m ((rb0.sp - 7408#64) + 0x140#64) newSd pa sa hpl hctx hs hm)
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
    (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x18a0
    have hfin350 : ∀ (rE : MachineRegs) (c0 : BitVec 64),
        rE.sp = (rb0.sp - 7408#64) + 0x10#64 → rE.x19 = sretPtr → rE.x25 = resultOkNeg2Word → SimdCsEq rb0 rE →
        Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0x350#64)
          (ctx ∗ regsOwn rE ∗ StackBelow ((rb0.sp - 7408#64) + 0x10#64) rem ∗ ptsToUninit sretPtr 48 ∗
            ptsToUninit ((rb0.sp - 7408#64) + 0x10#64) 0x70 ∗
            InitiateLocals pl (rb0.sp - 7408#64) remotePtr localPtr sessPtr idPtr bundlePtr ∗
            ptsToU64 ((rb0.sp - 7408#64) + 0x128#64) .full c0 ∗
            ptsTo ((rb0.sp - 7408#64) + 0x130#64) .full (leBytes64 pBuf ++ leBytes64 0#64) ∗
            ptsToUninit ((rb0.sp - 7408#64) + 0x140#64) 344 ∗
            ptsToUninit ((rb0.sp - 7408#64) + 0x298#64) 0x340 ∗
            InitiateWakerSlotsAt (pl.atomAddr bug34WakerVtAtom.id) ((rb0.sp - 7408#64) + 0x5d8#64) ∗
            ptsToUninit ((rb0.sp - 7408#64) + 0x5f0#64) 0x16a0 ∗
            SavedRegs96 ((rb0.sp - 7408#64) + 0x1c90#64) rb0 ∗ m.Heap pa sa ∗ Frame)
          (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
            ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7392) ∗ Out) :=
      fun rE c0 hspE h19E h25E hsimdE => by
        sep_rw [Entails.of_eq hp16.symm]
        refine reaches_forget_vecHdr24 ((rb0.sp - 7408#64) + 0x128#64) c0 pBuf 0#64
          (by sep_frame; exact Entails.rfl) ?_
        have hm128 := uninit_seg ((rb0.sp - 7408#64) + 0x128#64) [24, 344, 0x340] (N := 0x4b0)
        refine Reaches.mono_pre
          (by rw [hm128, ← stackBelow_spF_eq rb0.sp rem]; dsimp only [UninitSegments]
              simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
          (bug34_epilogue_350 (rb := rE) (Frame := m.Heap pa sa ∗ Frame)
            sretPtr remotePtr localPtr sessPtr idPtr bundlePtr
            hctx hsp0 hf_le hsret_al hsret_48 (hspE.trans (sp_sub_7392_eq rb0.sp).symm) h19E hsimdE ?_)
        rw [h25E]
        have hunit : ptsToU64 sretPtr .full resultOkNeg2Word ∗
            ptsTo (sretPtr + 8#64) .full
              (leBytes64 rE.x26 ++ leBytes64 rE.x27 ++ leBytes64 rE.x21 ++ leBytes64 rE.x23 ++ leBytes64 rE.x24) ⊢
            PollReadyUnitResultOwn m.Block sretPtr true := by
          dsimp only [PollReadyUnitResultOwn]; simp only [↓reduceIte]
          refine Entails.trans ?_ (sepExists_intro _
            (leBytes64 rE.x26 ++ leBytes64 rE.x27 ++ leBytes64 rE.x21 ++ leBytes64 rE.x23 ++ leBytes64 rE.x24))
          rw [pure_eq_emp ⟨hsret_48, by simp⟩, emp_sepConj]; exact Entails.rfl
        exact Entails.trans (by rw [← sepConj_assoc]; exact sepConj_mono_left _ hunit) hwand
    sym_branch hc0
    · have hp0 : pCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mp hc0)
      subst hp0; simp only [↓reduceIte, emp_sepConj]; sym_steps to 0x350; sym_bind_regs rE
      exact Reaches.mono_pre (by sep_perm)
        (hfin350 rE 0#64 rfl rfl rfl (simdCsEq_upd (simdCsEq_of_cs (simdCsEq_of_cs hsimd hcsKpk) hcsS) rfl))
    · have hp_ne : pCap ≠ 0 := fun h0 => by subst h0; simp at hc0
      simp only [hp_ne, ↓reduceIte]; have _ := hpNe
      sym_steps to 0x18b4; sym_bind_regs rPreF
      rw [regs_eq_of_fields rPreF { rPreF with x1 := BitVec.ofNat 64 (24 * pCap) } (h1 := mul24_bv_eq pCap)]
      (apply reaches_clean_ctx ctx; (case h => infer_instance))
      sym_call (dealloc_no_refund_in_rt_ctx m pBuf (24 * pCap) pa sa hpl.runtime hs.runtimeCtx hm)
      have hcsF := ‹CalleeSavedPreserved _ _›
      (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x350; sym_bind_regs rE
      exact Reaches.mono_pre (by sep_perm)
        (hfin350 rE (BitVec.ofNat 64 pCap) rfl rfl rfl
          (simdCsEq_upd (simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs hsimd hcsKpk) hcsS) hcsF) rfl))

set_option maxHeartbeats 400000 in
private theorem bug34_promote_store_1730_to_ret {Frame Out : SepProp} {rb0 r13 : MachineRegs}
    {rem pa10 sa10 : Nat} {dqR : Dfrac} {rName : List (BitVec 8)} {rDev : BitVec 8}
    {chSess : DirChanges}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair)
    (bundle : PreKeyBundleData) (selfS : Bool) (newSd : ProtoSessionData) (serBs : List (BitVec 8))
    (hpl : Bug34InitPlacement pl) (hctx : Bug34InitCtx pl ctx) (hm : ctx ⊢ m.Ctx)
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
    (hsp : r13.sp = (rb0.sp - 7408#64) + 0x10#64) (hx19 : r13.x19 = sretPtr)
    (hx20 : r13.x20 = (rb0.sp - 7408#64) + 0x460#64) (hx29 : r13.x29 = (rb0.sp - 7408#64) + 0x1c90#64)
    (hsimd : SimdCsEq rb0 r13)
    (hok : ∀ pa' sa',
      pa10 - (132608 + pops.callPhys + sops.sessPollPhys) ≤ pa' →
      sa10 - (32 + pops.callSlots + sops.sessPollSlots) ≤ sa' →
      PollReadyUnitResultOwn m.Block sretPtr true ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full
          (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗
        m.Heap pa' sa' ∗ Frame ⊢ Out) :
    let spB := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0x1730#64)
      (ctx ∗ regsOwn r13 ∗ StackBelow (spB + 0x10#64) rem ∗ ptsToUninit sretPtr 48 ∗
        ptsToUninit (spB + 0x10#64) 0x70 ∗
        InitiateLocals pl spB remotePtr localPtr sessPtr idPtr bundlePtr ∗
        SessionRecordRawOwn m.Block (spB + 0x128#64) .full [] none ∗
        InitiateParams45a m spB kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
        SessionStructureOwn m.Block (spB + 0x460#64) .full newSd ∗
        ptsToUninit (spB + 0x5b8#64) 1 ∗ ptsToU8 (spB + 0x5b9#64) .full 1#8 ∗
        ptsToUninit (spB + 0x5ba#64) 6 ∗ ptsToUninit (spB + 0x5c0#64) 24 ∗
        InitiateWakerSlotsAt (pl.atomAddr bug34WakerVtAtom.id) (spB + 0x5d8#64) ∗
        ptsToUninit (spB + 0x5f0#64) 0x16a0 ∗ SavedRegs96 (spB + 0x1c90#64) rb0 ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗ m.Heap pa10 sa10 ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7392) ∗ Out) := by
  have _ := hctx.initiate
  have _ := hpl.no_veneers bug34InitiateAtom.id 0x1744
  have _ := hpl.no_veneers bug34InitiateAtom.id 0x1758
  have _ := hpl.no_veneers bug34InitiateAtom.id 0x1800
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
        sp := (rb0.sp - 7408#64) + 0x10#64, x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x460#64,
        x29 := (rb0.sp - 7408#64) + 0x1c90#64 })
    (h19 := hx19) (h20 := hx20) (h29 := hx29) (hsp := hsp)]
  sym_steps to 0x1744; sym_call (memcpy_uninit_ctx_ok .full bs344 hpl.sym_memcpy hctx.memcpy)
  have hcsM := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨_⟩
  refine reaches_apply_sub (sepImp_mp_swap (ptsTo ((rb0.sp - 7408#64) + 0x1600#64) .full bs344)
      (SessionStructureOwn m.Block ((rb0.sp - 7408#64) + 0x1600#64) .full newSd)) (by sep_frame; exact Entails.rfl)
    (reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x460#64) 344 hl344 (by sep_frame; exact Entails.rfl) ?_)
  sym_steps to 0x1758; (apply reaches_clean_ctx ctx; (case h => infer_instance))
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
  sym_steps to 0x176c; sym_step; sym_bind_regs rCall1
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  refine reaches_blr_call (rb := rCall1) (cap := rem) (nextPc := pl.atomAddr bug34InitiateAtom.id + 0x1770#64)
    (hs.store_session_ok sessPtr remotePtr ((rb0.sp - 7408#64) + 0x128#64) pa11 sa11) hspF_al rfl
    (by dsimp [storeSessionSpec, boxed32Ptr3TraitSpec]; omega)
    (by dsimp only [storeSessionSpec, boxed32Ptr3TraitSpec]
        have hx2_128 : rCall1.x2 = (rb0.sp - 7408#64) + 0x128#64 := by dsimp only
        rw [show rCall1.sp = (rb0.sp - 7408#64) + 0x10#64 from rfl,
          pure_eq_emp ⟨rfl, rfl, hx2_128, hpa32, hsa32⟩, emp_sepConj]
        sep_frame; exact Entails.rfl)
    fun r1 hcs1 => ?_
  rw [show rCall1.sp = (rb0.sp - 7408#64) + 0x10#64 from rfl]
  dsimp only [storeSessionSpec, boxed32Ptr3TraitSpec]; sym_open_inv as ⟨hvt1⟩
  refine reaches_pers_extract hs.vt_store_session ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  rw [regs_eq_of_fields r1
    ({ r1 with
        sp := (rb0.sp - 7408#64) + 0x10#64, x1 := pl.atomAddr storeSessionFutVtAtom.id,
        x19 := sretPtr, x29 := (rb0.sp - 7408#64) + 0x1c90#64 })
    (h1 := hvt1) (h19 := hcs1.x19_eq) (h29 := hcs1.x29_eq) (hsp := hcs1.sp_eq)]
  sym_steps to 0x1788; sym_step; sym_bind_regs rCall2
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  refine reaches_blr_call (rb := rCall2) (cap := rem) (nextPc := pl.atomAddr bug34InitiateAtom.id + 0x178c#64)
    (hs.poll_store_session_ok ((rb0.sp - 7408#64) + 0x1600#64) r1.x0 sessPtr remotePtr
      ((rb0.sp - 7408#64) + 0x128#64) dqR .full chSess rName rDev [] (some newSd)
      (pa11 - mallocPhysCost 32) (sa11 - mallocSlotsCost 32))
    hspF_al rfl (by dsimp [storeSessionPollSpec]; omega)
    (by dsimp only [storeSessionPollSpec]
        rw [show rCall2.sp = (rb0.sp - 7408#64) + 0x10#64 from rfl,
          pure_eq_emp ⟨rfl, rfl, h1600_al, h1600_48, hrn_len, hsess_cap, hsess_ser, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl)
    fun r2 hcs2 => ?_
  rw [show rCall2.sp = (rb0.sp - 7408#64) + 0x10#64 from rfl]
  dsimp only [storeSessionPollSpec]; rw [hsess_enc]; sym_open_inv as ⟨pa12, sa12, hpa12, hsa12⟩
  sep_rw [Entails.of_eq hd0]
  refine reaches_apply_sub (sepImp_mp_swap (CliAddressRef m.Block remotePtr dqR rName rDev)
      (CliAddressOwn m.Block remotePtr dqR rName rDev)) (by sep_frame; exact Entails.rfl) ?_
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  refine reaches_pers_extract hs.vt_store_session ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  dsimp only [PollReadyUnitResultOwn]; simp only [↓reduceIte]; sym_open_inv as ⟨tail40, _, hl40⟩
  sep_rw [Entails.of_eq (split_ptsTo_1600_plus_8 (rb0.sp - 7408#64) hl40)]
  rw [regs_eq_of_fields r2
    ({ r2 with sp := (rb0.sp - 7408#64) + 0x10#64, x19 := sretPtr, x29 := (rb0.sp - 7408#64) + 0x1c90#64 })
    (h19 := hcs2.x19_eq) (h29 := hcs2.x29_eq) (hsp := hcs2.sp_eq)]
  dsimp only [resultOkNeg2Word, ptsToU64]; sym_steps to 0x17e4; sym_bind_regs rD0
  refine bug34_opt_drop_17e4 (rb := rD0) (rem := rem) hctx hs.fut_drop_noop_ok hspF_al rfl
    (by rw [show rD0.sp = (rb0.sp - 7408#64) + 0x10#64 from rfl]; sep_frame; exact Entails.rfl) fun rD1 hcsD1 => ?_
  rw [show rD0.sp = (rb0.sp - 7408#64) + 0x10#64 from rfl]
  rw [regs_eq_of_fields rD1
    ({ rD1 with
        sp := (rb0.sp - 7408#64) + 0x10#64, x19 := sretPtr, x22 := pl.atomAddr storeSessionFutVtAtom.id,
        x25 := 0xfffffffffffffffe#64, x28 := r1.x0, x29 := (rb0.sp - 7408#64) + 0x1c90#64 })
    (h19 := hcsD1.x19_eq) (h22 := hcsD1.x22_eq) (h25 := hcsD1.x25_eq)
    (h28 := hcsD1.x28_eq) (h29 := hcsD1.x29_eq) (hsp := hcsD1.sp_eq)]
  refine reaches_forget_boxed32Ptr3 r1.x0 sessPtr remotePtr ((rb0.sp - 7408#64) + 0x128#64) 1#8
    (by sep_frame; exact Entails.rfl) fun hne_fut => ?_
  have _ := hne_fut; sym_steps to 0x1800
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (dealloc_no_refund_in_rt_ctx m r1.x0 32 pa12 sa12 hpl.runtime hs.runtimeCtx hm)
  have hcsF := ‹CalleeSavedPreserved _ _›
  (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x180c; sym_bind_regs rOk
  refine reaches_reset_5c0_2x8 (rb0.sp - 7408#64) (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl)
    (reaches_reset_5f0_poll48 (rb0.sp - 7408#64) hl40
      (by dsimp only [resultOkNeg2Word, ptsToU64]; sep_frame; exact Entails.rfl) ?_)
  exact Reaches.mono_pre
    (by dsimp only [InitiateLocals, InitiateWakerSlotsAt, ptsToU8, ptsToU64]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
    (bug34_ok_180c_to_ret (rb0 := rb0) (rb := rOk) (rem := rem) (pa := pa12) (sa := sa12)
      (Frame := CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full
          (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗ Frame)
      sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr ourIk ourIdSk baseKp bundle selfS newSd
      hpl hctx hm hs hsp0 hf_le (by omega) hsret_al hsret_48 hkpk_len rfl rfl
      (simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs hsimd hcsM) hcsP) hcs1) hcs2) hcsD1) hcsF)
      (Entails.trans (by sep_perm) (hok pa12 sa12 (by omega) (by omega))))

set_option maxHeartbeats 400000 in
private theorem bug34_step6_14ac_to_ret {Frame Out : SepProp} {rb0 r11 : MachineRegs}
    {rem pa8 sa8 : Nat} {dqR dqB dqIdOwn dqFs : Dfrac} {entries : FsPath → Option FsEntry}
    {rName : List (BitVec 8)} {rDev : BitVec 8} {chIdOwn chIdPeers chSess : DirChanges}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr : BitVec 64)
    (ctBs sendRk pqState serBs : List (BitVec 8))
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp sendKp : KeyPair)
    (bundle : PreKeyBundleData) (selfS : Bool) (ck sendCk : ChainKey) (localRegId : BitVec 32)
    (hpl : Bug34InitPlacement pl) (hctx : Bug34InitCtx pl ctx) (hm : ctx ⊢ m.Ctx)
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
      (some (bug34BuildSessionState ourIk bundle baseKp.publicKey sendKp sendRk ck sendCk pqState ctBs localRegId)))
    (hsess_enc : sops.sessEnc []
      (some (bug34BuildSessionState ourIk bundle baseKp.publicKey sendKp sendRk ck sendCk pqState ctBs localRegId)) = some serBs)
    (hpa8 : 400000 + pops.callPhys + 2 * sops.pollPhys + sops.sessPollPhys ≤ pa8)
    (hsa8 : 96 + pops.callSlots + 2 * sops.pollSlots + sops.sessPollSlots ≤ sa8)
    (hsp : r11.sp = rb0.sp - 7392#64) (hx19 : r11.x19 = sretPtr)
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
    let spB := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0x14ac#64)
      (ctx ∗ regsOwn r11 ∗ StackBelow (rb0.sp - 7392#64) rem ∗ ptsToUninit sretPtr 48 ∗
        ptsToUninit (spB + 0x10#64) 0x70 ∗
        InitiateLocals pl spB remotePtr localPtr sessPtr idPtr bundlePtr ∗
        SessionRecordRawOwn m.Block (spB + 0x128#64) .full [] none ∗
        InitiateParams45a m spB kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
        SessionStructureOwn m.Block (spB + 0x460#64) .full
          (bug34PreRegSessionState ourIk bundle baseKp.publicKey sendKp sendRk ck sendCk pqState ctBs) ∗
        ptsToUninit (spB + 0x5b8#64) 1 ∗ ptsToU8 (spB + 0x5b9#64) .full 1#8 ∗
        ptsToUninit (spB + 0x5ba#64) 6 ∗ ptsToUninit (spB + 0x5c0#64) 24 ∗
        InitiateWakerSlotsAt (pl.atomAddr bug34WakerVtAtom.id) (spB + 0x5d8#64) ∗
        ptsToUninit (spB + 0x5f0#64) 0x16a0 ∗ SavedRegs96 (spB + 0x1c90#64) rb0 ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗ DirOwn m.Block idPtr 1#64 0 dqIdOwn chIdOwn ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ openatCap ∗ fsEntries dqFs entries ∗
        m.Heap pa8 sa8 ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7392) ∗ Out) := by
  dsimp only
  rw [stackBelow_spF_eq rb0.sp rem]
  refine Reaches.mono_pre (by sep_perm)
    (bug34_get_local_reg_14ac_to_1630 (rb0 := rb0) (r11 := r11) (rem := rem) (pa8 := pa8) (sa8 := sa8)
      (dqIdOwn := dqIdOwn) (dqFs := dqFs) (entries := entries) (chIdOwn := chIdOwn)
      (Keep := ptsToUninit sretPtr 48 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x10#64) 0x70 ∗
        SessionRecordRawOwn m.Block ((rb0.sp - 7408#64) + 0x128#64) .full [] none ∗
        InitiateParams45a m (rb0.sp - 7408#64) kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
        SessionStructureOwn m.Block ((rb0.sp - 7408#64) + 0x460#64) .full
          (bug34PreRegSessionState ourIk bundle baseKp.publicKey sendKp sendRk ck sendCk pqState ctBs) ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x5b8#64) 1 ∗ ptsToU8 ((rb0.sp - 7408#64) + 0x5b9#64) .full 1#8 ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x5ba#64) 6 ∗ SavedRegs96 ((rb0.sp - 7408#64) + 0x1c90#64) rb0 ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ Frame)
      sretPtr remotePtr localPtr sessPtr idPtr bundlePtr localRegId hpl hctx hm hs hsp0 hf_le (by omega)
      hv_reg hreg (by omega) (by omega) (by rw [hsp]; bv_omega) hx19 hx20 hx29 hsimd
      fun pa9 sa9 r12 hpa9 hsa9 hsp12 h19_12 h20_12 h26_12 h29_12 hsimd12 => ?_)
  refine Reaches.mono_pre (by sep_perm)
    (bug34_save_id_1630_to_1730 (rb0 := rb0) (r12 := r12) (rem := rem) (pa9 := pa9) (sa9 := sa9)
      (dqR := dqR) (dqB := dqB) (dqFs := dqFs) (entries := entries) (rName := rName) (rDev := rDev)
      (chIdPeers := chIdPeers)
      (Keep := ptsToUninit sretPtr 48 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x10#64) 0x70 ∗
        SessionRecordRawOwn m.Block ((rb0.sp - 7408#64) + 0x128#64) .full [] none ∗
        InitiateParams45a m (rb0.sp - 7408#64) kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x5b8#64) 1 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x5ba#64) 6 ∗
        SavedRegs96 ((rb0.sp - 7408#64) + 0x1c90#64) rb0 ∗ DirOwn m.Block idPtr 1#64 0 dqIdOwn chIdOwn ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗ Frame)
      sretPtr remotePtr localPtr sessPtr idPtr bundlePtr ctBs sendRk pqState ourIk baseKp.publicKey sendKp
      bundle ck sendCk localRegId hpl hctx hm hs hsp0 hf_le (by omega) hid_80 hrn_len hpeers_cap hv_peers hpeer
      (by omega) (by omega) hsp12 h19_12 h20_12 h26_12 h29_12 hsimd12
      fun pa10 sa10 r13 hpa10 hsa10 hsp13 h19_13 h20_13 h29_13 hsimd13 => ?_)
  exact Reaches.mono_pre (by sep_perm)
    (bug34_promote_store_1730_to_ret (rb0 := rb0) (r13 := r13) (rem := rem) (pa10 := pa10) (sa10 := sa10)
      (dqR := dqR) (rName := rName) (rDev := rDev) (chSess := chSess)
      (Frame := DirOwn m.Block idPtr 1#64 0 dqIdOwn chIdOwn ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full
          (dirUpsert chIdPeers rName bundle.identityKey.publicKey.serialize) ∗
        PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ openatCap ∗ fsEntries dqFs entries ∗ Frame)
      sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr ourIk ourIdSk baseKp bundle selfS
      (bug34BuildSessionState ourIk bundle baseKp.publicKey sendKp sendRk ck sendCk pqState ctBs localRegId) serBs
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

private theorem bug34InitEval_isPanic_false
    (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (entries : FsPath → Option FsEntry) (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8) (chIdOwn chIdPeers chSess : DirChanges)
    (bundle : PreKeyBundleData) (tape : List (BitVec 8)) :
    (bug34InitEval F K pops sops entries rName rDev lName lDev
      chIdOwn chIdPeers chSess bundle tape).isPanic = false := by
  dsimp only [bug34InitEval]
  repeat' split
  all_goals rfl

end Private

/-! ## 4. Top-Level `bug34_handshake_initiate_ok` (`0x000..ret`) -/

set_option maxHeartbeats 400000 in
/-- End-to-end AAPCS64 `handshakeInitiateSpec` contract for Bug34's mutated
`libsignal_cli_handshake::initiate` on `bug34InitDom` (`aliceBaseKey := sendKp.publicKey.serialize`). -/
theorem bug34_handshake_initiate_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {abortP : SepProp}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (hops : CliHrmModelOps) (abortEnv : SepProp)
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr : BitVec 64)
    (dqR dqL dqB dqFs dqTape dqSp : Dfrac) (entries : FsPath → Option FsEntry)
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSess : DirChanges) (bundle : PreKeyBundleData) (tape : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl : Bug34InitPlacement pl) (hctx : Bug34InitCtx pl ctx) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortP)
    (hdom : hops.initDom = bug34InitDom F K pops sops := by rfl)
    (heval : hops.initEval = bug34InitEval F K pops sops := by rfl)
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
  let rem : Nat := hops.hrmStack - 7392
  have hcap_eq : hops.hrmStack = rem + 7392 := by dsimp only [rem]; omega
  let Out : SepProp :=
    (handshakeInitiateSpec m hops abortEnv sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr
      dqR dqL dqB dqFs dqTape dqSp entries rName rDev lName lDev chIdOwn chIdPeers chSess bundle tape physAvail slotsAvail).post rb0 rb0
  change Reaches onExit (pl.atomAddr bug34InitiateAtom.id)
    (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp hops.hrmStack ∗
      (handshakeInitiateSpec m hops abortEnv sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr
        dqR dqL dqB dqFs dqTape dqSp entries rName rDev lName lDev chIdOwn chIdPeers chSess bundle tape physAvail slotsAvail).pre rb0)
    (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp hops.hrmStack ∗ Out)
  rw [hcap_eq]; dsimp only [handshakeInitiateSpec]
  have hno_panic : (hops.initEval entries rName rDev lName lDev chIdOwn chIdPeers chSess bundle tape).isPanic = false := by
    rw [heval]; exact bug34InitEval_isPanic_false F K pops sops entries rName rDev lName lDev chIdOwn chIdPeers chSess bundle tape
  rw [hno_panic]; simp only [Bool.false_eq_true, ↓reduceIte, sepConj_emp]
  refine reaches_pull_pre_pure fun hpure => ?_
  rcases hpure with ⟨hx8, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7,
    _, hsret_al, hsret_48, _, _, _, _, _, _, _, _, hid_80, _, _,
    hdom_in, hpa_in, hsa_in⟩
  rw [hdom] at hdom_in
  rcases hdom_in with
    ⟨hrn_len, _, hspk_sig, hkpk_sig, hkpk_len, hopk_none, hv_idkp, hv_reg, hv_peers, hv_sess,
      hpeers_cap, hsess_cap, hsdb, hpeer_none, hspk_ok, hkpk_ok, hsess_none, hprom, henc_ok,
      ourIk, ourIdSk, sendRk, sendCk, pqState, localRegId, serBs,
      hidkp, hreg, hdh1, hdh2, hdh3, hcc, hspqr, hsess_ser, hsess_enc⟩
  have hpa_tot : handshakeInitPhys pops sops ≤ physAvail := Nat.le_trans hphys hpa_in
  have hsa_tot : handshakeInitSlots pops sops ≤ slotsAvail := Nat.le_trans hslots hsa_in
  -- Step 0 (`0x000..0x3b4`): prechecks (is_trusted_identity, SPK & KPK sigs, load_session = none).
  refine reaches_mono_pre'
    (bug34_prechecks_000_to_3b4 (abortPre := abortP)
      (dqR := dqR) (dqB := dqB) (dqFs := dqFs) (dqSp := dqSp)
      (Keep := CliAddressOwn m.Block localPtr dqL lName lDev ∗
        DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗ CoinsState pl dqTape nextPtr tape)
      (Out := Out) (rb0 := rb0) (rem := rem) (pa0 := physAvail) (sa0 := slotsAvail)
      sretPtr remotePtr localPtr sessPtr idPtr bundlePtr
      hpl hctx hm hproto hs hsp0 (by dsimp only [rem]; omega)
      hx8 hx0 hx1 hx2 hx3 hx4 hx5 hx6 hx7 hid_80 hrn_len hspk_sig hkpk_sig hkpk_len
      hv_peers hv_sess hsdb hpeer_none hspk_ok hkpk_ok hsess_none
      (Nat.le_trans (by unfold handshakeInitPhys; omega) hpa_tot)
      (Nat.le_trans (by unfold handshakeInitSlots; omega) hsa_tot)
      fun pa1 sa1 r1 hf_le hcpa1 hcsa1 hsp1 hx0_1 hx1_1 hx19_1 hx21_1 hx28_1 hx29_1 hsimd1 => ?_)
    (by sep_perm)
  -- Step 1 (`0x3b4..0x754`): baseKp, get_identity_key_pair, clone kpk, is_same_account.
  refine reaches_mono_pre'
    (bug34_step1_3b4_to_754 (abortPre := abortP)
      (dqR := dqR) (dqL := dqL) (dqB := dqB) (dqOwn := .full) (dqFs := dqFs) (dqTape := dqTape)
      (rName := rName) (lName := lName) (rDev := rDev) (lDev := lDev)
      (Keep := ptsToUninit sretPtr 48 ∗ SessionRecordRawOwn m.Block ((rb0.sp - 7408#64) + 0x128#64) .full [] none ∗
        InitiateWakerSlotsAt (pl.atomAddr bug34WakerVtAtom.id) ((rb0.sp - 7408#64) + 0x5d8#64) ∗
        SavedRegs96 ((rb0.sp - 7408#64) + 0x1c90#64) rb0 ∗ ptsToU32 rb0.sp dqSp 0#32 ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess)
      (rb0 := rb0) (r1 := r1) (rem := rem) (pa1 := pa1) (sa1 := sa1)
      sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr bundle tape ourIk ourIdSk
      hpl hctx hm hproto hs hsp0 hf_le (by dsimp only [rem]; omega) hkpk_len hopk_none hv_idkp hidkp
      (le_sub_of_le rfl (Nat.le_trans (by unfold handshakeInitPhys; omega) hpa_tot) hcpa1)
      (le_sub_of_le rfl (Nat.le_trans (by unfold handshakeInitSlots; omega) hsa_tot) hcsa1)
      hsp1 hx0_1 hx1_1 hx19_1 hx21_1 hx28_1 hx29_1 hsimd1
      fun kpkClonePtr pa2 sa2 r5 hpa2 hsa2 hsp5 hx19_5 hx20_5 hx21_5 hx22_5 hx23_5 hx29_5 hsimd5 => ?_)
    (by sep_perm)
  have hcpa2 := sub_step rfl hcpa1 hpa2
  have hcsa2 := sub_step rfl hcsa1 hsa2
  let baseKp := initKeyPairFromRaw32 (coinsDraw tape 32).1 (coinsDraw_fst_length tape 32)
  let np1 := nextPtr + BitVec.ofNat 64 (min tape.length 32)
  let tape1 := tape.drop 32
  let selfS := isSameAccountBool ourIk lName bundle.identityKey rName
  -- Step 2 (`0x754..0xb60`): secBuf (192 B) + dh1..dh3 (opk = none).
  refine reaches_mono_pre'
    (bug34_step2_754_to_b60 (abortPre := abortP)
      (Keep := ptsToUninit sretPtr 48 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x10#64) 0x70 ∗
        InitiateLocals pl (rb0.sp - 7408#64) remotePtr localPtr sessPtr idPtr bundlePtr ∗
        SessionRecordRawOwn m.Block ((rb0.sp - 7408#64) + 0x128#64) .full [] none ∗
        InitiateWakerSlotsAt (pl.atomAddr bug34WakerVtAtom.id) ((rb0.sp - 7408#64) + 0x5d8#64) ∗
        SavedRegs96 ((rb0.sp - 7408#64) + 0x1c90#64) rb0 ∗ ptsToU32 rb0.sp dqSp 0#32 ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
        DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ CoinsState pl dqTape np1 tape1 ∗
        openatCap ∗ fsEntries dqFs entries)
      (rb0 := rb0) (r5 := r5) (rem := rem) (pa2 := pa2) (sa2 := sa2)
      sretPtr kpkClonePtr ourIk ourIdSk baseKp bundle selfS
      hpl hctx hm hproto hs hsp0 hf_le (by dsimp only [rem]; omega) hopk_none hdh1 hdh2 hdh3
      (le_sub_of_le rfl (Nat.le_trans (by unfold handshakeInitPhys; omega) hpa_tot) hcpa2)
      (le_sub_of_le rfl (Nat.le_trans (by unfold handshakeInitSlots; omega) hsa_tot) hcsa2)
      hsp5 hx19_5 hx20_5 hx21_5 hx22_5 hx23_5 hx29_5 hsimd5
      fun secBuf pa3 sa3 r7 hsec_ne hsec_bnd hpa3 hsa3 hsp7 hx19_7 hx20_7 hx21_7 hx22_7 hx29_7 hsimd7 => ?_)
    (by sep_perm)
  have hcpa3 := sub_step rfl hcpa2 hpa3
  have hcsa3 := sub_step rfl hcsa2 hsa3
  let dh1 := (x25519Ref ourIdSk.bytes bundle.signedPreKeyPublic.bytes).toList
  let dh2 := (x25519Ref baseKp.privateKey.bytes bundle.identityKey.publicKey.bytes).toList
  let dh3 := (x25519Ref baseKp.privateKey.bytes bundle.signedPreKeyPublic.bytes).toList
  have hsec_len : (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3).length = 128 := by simp [dh1, dh2, dh3]
  -- Step 3 (`0xb60..0x1098`): 32 coins_fill(4) draws, ML-KEM encaps, HandshakeKeys::derive.
  refine reaches_mono_pre'
    (bug34_step3_b60_to_1098 (abortPre := abortP) (dqTape := dqTape)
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
      hsp7 hx19_7 hx20_7 hx21_7 hx22_7 hx29_7 hsimd7
      (fun ctPtr ctLen pa4 sa4 r8 _ _ _ hpa4 hsa4 hsp8 hx19_8 hx20_8 hx21_8 hx28_8 hx29_8 hsimd8 => ?_)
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
  -- Step 4 (`0x1098..0x12e4`): sendKp, RootKey::create_chain, spqr::initial_state.
  refine reaches_mono_pre'
    (bug34_step4_1098_to_12e4 (dqTape := dqTape)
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
      hsp8 hx19_8 hx20_8 hx21_8 hx28_8 hx29_8 hsimd8
      fun pa6 sa6 r9 hsrk32 hpa6 hsa6 hsp9 hx19_9 hx20_9 hx21_9 hx23_9 hx28_9 hx29_9 hsimd9 => ?_)
    (by sep_perm)
  have hcpa6 := sub_step rfl hcpa4 hpa6
  have hcsa6 := sub_step rfl hcsa4 hsa6
  let sendKp := initKeyPairFromRaw32 (coinsDraw tape2 32).1 (coinsDraw_fst_length tape2 32)
  let np3 := np2 + BitVec.ofNat 64 (min tape2.length 32)
  let tape3 := tape2.drop 32
  -- Step 5 (`0x12e4..0x14ac`): assemble SessionStructure at spB + 0x460 (aliceBaseKey := sendKp.publicKey).
  refine reaches_mono_pre'
    (bug34_step5_12e4_to_14ac (dqB := dqB)
      (Keep := ptsToUninit sretPtr 48 ∗ SessionRecordRawOwn m.Block ((rb0.sp - 7408#64) + 0x128#64) .full [] none ∗
        InitiateWakerSlotsAt (pl.atomAddr bug34WakerVtAtom.id) ((rb0.sp - 7408#64) + 0x5d8#64) ∗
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
      hsp9 hx19_9 hx20_9 hx21_9 hx23_9 hx28_9 hx29_9 hsimd9
      (fun pa8 sa8 r11 hpa8 hsa8 hsp11 hx19_11 hx20_11 _ hx29_11 hsimd11 => ?_)
      hunack)
    (by sep_perm)
  have hcpa8 := sub_step rfl hcpa6 hpa8
  have hcsa8 := sub_step rfl hcsa6 hsa8
  -- Step 6 (`0x14ac..ret`): get_local_reg, save_identity, promote_state, store_session, epilogue.
  exact reaches_mono_pre'
    (bug34_step6_14ac_to_ret (abortPre := abortP)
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
        have hcpa' := sub_step rfl hcpa8 hpa'
        have hcsa' := sub_step rfl hcsa8 hsa'
        have hev : hops.initEval entries rName rDev lName lDev chIdOwn chIdPeers chSess bundle tape =
            .ok (chIdOwn, dirUpsert chIdPeers rName bundle.identityKey.publicKey.serialize,
              dirUpsert chSess (addressTextBytes rName rDev) serBs) := by
          rw [heval]; unfold bug34InitEval
          rw [hpeer_none]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [hspk_ok]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [hkpk_ok]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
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
          change match LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.spqrInitialStateRes F K
              (LibsignalBinary.Proofs.Cli.HandshakeInitiate0.initSpqrParams pqrKey selfS) with | _ => _ = _
          rw [hspqr]; dsimp only
          rw [hreg]; dsimp only
          rw [hprom, hsess_enc]
        have hpa_end : physAvail - hops.initPhys ≤ pa' :=
          Nat.le_trans (Nat.sub_le_sub_left hphys physAvail)
            (Nat.le_trans (Nat.sub_le_sub_left (by unfold handshakeInitPhys; omega) physAvail) hcpa')
        have hsa_end : slotsAvail - hops.initSlots ≤ sa' :=
          Nat.le_trans (Nat.sub_le_sub_left hslots slotsAvail)
            (Nat.le_trans (Nat.sub_le_sub_left (by unfold handshakeInitSlots; omega) slotsAvail) hcsa')
        exact Entails.trans (by sep_perm)
          (mk_ok_out m hops abortEnv rb0 sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr
            dqR dqL dqB dqFs dqTape dqSp entries rName rDev lName lDev chIdOwn chIdPeers chSess
            bundle tape physAvail slotsAvail pa' sa'
            chIdOwn (dirUpsert chIdPeers rName bundle.identityKey.publicKey.serialize)
            (dirUpsert chSess (addressTextBytes rName rDev) serBs) np3 tape3 hev hpa_end hsa_end))
    (by sep_perm)

end BugInjection.Proofs.Computational.NatTail.Bug34Initiate2b
