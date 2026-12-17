/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Computational.Bug16.DecryptPrekey1 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.StoresDefs
public import LibsignalBinary.Proofs.Runtime.Defs
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol2
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2e
import LibsignalBinary.Proofs.Cli.MainBridge1

/-!
# `Synthetic/Bug16` `message_decrypt_prekey::{closure#0}` Phase 2 (`+0x36e8 → +0x1784`)

Proves `get_identity_key_pair = Ok`, `IdentityKey::is_same_account`, `RecipientParamsOwn`
assembly, `initialize_bob_session = Ok(bobSd0)`, `get_local_registration_id = Ok`,
`SessionRecord::promote_state`, `drop_glue<process_prekey_impl>`, and **`Bug16`'s inserted
premature `store_session` call** (which commits `dirtyEntries` to `fsEntries .full` via
`bug16_poll_store_session_ok` before message decryption) on `bug16MdpClosureAtom`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048

public section

namespace BugInjection.Proofs.Computational.Bug16.DecryptPrekey2

open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  StackBelow Reaches regsOwn ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  fdCredit fsEntries emp_sepConj sepConj_emp sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim pure_sepConj_elim_left sepImp_intro ptsTo_append
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open CryptoGames.MLKEM (Kyber1024DecapsTerminates)
open CryptoGames.LibsignalSession (ShaCompress PrivateKey IdentityKey KeyPair)
open CryptoGames.LibsignalSessionApi (KyberPayload PreKeySignalMessage)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Generated.Cli (cst8Atom)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord resultOkNeg2Word RustBoxSliceOwn
  PublicKeyAt IdentityKeyAt PrivateKeyAt KeyPairAt KemKeyPairOwn
  ProtoSessionData SessionStructureOwn SessionRecordRawOwn SignalMessageOwn
)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  addressTextBytes CliAddressRef CliAddressOwn OptPreKeyIdAt OptKeyPairAt
  OptKyberPayloadOwn PreKeySignalMessageOwn RecipientParamsOwn DirOwn
)
open LibsignalBinary.Proofs.Cli.StoresDefs (PollReadyUnitResultOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  sessionStoreVtAtom noopRetSpec_frameX16 noopRetSpec_frameX30
  cliAddressOwn_to_protocolAddressOwn protocolAddressOwn_to_cliAddressOwn
  DirValidRead sessionsDirBytes idKeyPairFileBytes regIdFileBytes
  evalGetIdentityKeyPair evalGetLocalRegId
  PollReadyIdentityKeyPairResultOwn PollReadyU32ResultOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (
  boxed16SelfTraitSpec boxed32Ptr3TraitSpec getIdentityKeyPairSpec getIdentityKeyPairPollSpec
  getLocalRegistrationIdSpec getLocalRegistrationIdPollSpec storeSessionSpec
  boxed16SelfTraitSpec_frameX16 boxed16SelfTraitSpec_frameX30
  boxed32Ptr3TraitSpec_frameX16 boxed32Ptr3TraitSpec_frameX30
  getIdentityKeyPairPollSpec_frameX16 getIdentityKeyPairPollSpec_frameX30
  getLocalRegistrationIdPollSpec_frameX16 getLocalRegistrationIdPollSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (SessionStructureResultOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (
  isSameAccountBool identityKeyIsSameAccountSpec_frameX16 identityKeyIsSameAccountSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol2 (
  sessionRecordPromoteStateSpec_frameX16 sessionRecordPromoteStateSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (
  initializeBobSessionSpec_frameX16 initializeBobSessionSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  dropGlueProcessPrekeyImplNoopSpec_frameX16 dropGlueProcessPrekeyImplNoopSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (pure_eq_emp reloc_sessionStructure)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (relocHead_sessionStructure split_ptsTo_word64)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (
  SimdV10To15Eq simdV10To15Eq_step BoxedFutRawOwn boxedFut16Self_to_raw boxedFut32Ptr3_to_raw
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1 (
  MdpFrontArgs MdpArgsBlock regs_eq_of_fields simdV10To15Eq_upd sepImp_mp_swap
  reaches_pers_extract reaches_bupd_sub reaches_with_fut_vt
  leBytes32_word32_exact split_tail40_for_exit
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2b (
  readSlice_7_0_4 readSlice_7_3_4 readSlice_8_1_4 readSlice_8_4_4
  writeSlice_7_0 writeSlice_7_3 leBytes32_word32_4 zext64_trunc32 trunc8_zext64
  orr_wzr_trunc32 obtain_bytes7 rustBoxSlice_ptr_lens
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2e (
  leBytes128_pair32_eq readSlice_0_32 reloc_kemKeyPair reloc_optKeyPair
  split_id_kp_sret_1 split_ptsTo65_qwords4_u8 pksm_lens_bob
  reaches_forget_recipientParams_keep_kem pack_recipientParams
  word128_leBytes128_pair_0 word128_leBytes128_pair_16
)
open BugInjection.Proofs.Computational.Bug16.StoreSession (
  Bug16WritePre bug16WriteEntries
  bug16StoreSessionPhys bug16StoreSessionSlots bug16StoreSessionStackNeed
  bug16StoreSessionPollSpec bug16StoreSessionPollSpec_frameX16 bug16StoreSessionPollSpec_frameX30
)
open BugInjection.Proofs.Computational.Bug16.DecryptPrekey0
open BugInjection.Proofs.Computational.Bug16.Kit
open BugInjection.Proofs.Computational.Bug16.DecryptPrekey1 (
  P1BaseSp P1dBody b16_split_pair b16_join_pair
)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  noopRetSpec_frameX16 noopRetSpec_frameX30
  boxed16SelfTraitSpec_frameX16 boxed16SelfTraitSpec_frameX30
  boxed32Ptr3TraitSpec_frameX16 boxed32Ptr3TraitSpec_frameX30
  getIdentityKeyPairPollSpec_frameX16 getIdentityKeyPairPollSpec_frameX30
  getLocalRegistrationIdPollSpec_frameX16 getLocalRegistrationIdPollSpec_frameX30
  bug16StoreSessionPollSpec_frameX16 bug16StoreSessionPollSpec_frameX30
  identityKeyIsSameAccountSpec_frameX16 identityKeyIsSameAccountSpec_frameX30
  initializeBobSessionSpec_frameX16 initializeBobSessionSpec_frameX30
  sessionRecordPromoteStateSpec_frameX16 sessionRecordPromoteStateSpec_frameX30
  dropGlueProcessPrekeyImplNoopSpec_frameX16 dropGlueProcessPrekeyImplNoopSpec_frameX30
  readSlice_7_0_4 readSlice_7_3_4 readSlice_8_1_4 readSlice_8_4_4
  writeSlice_7_0 writeSlice_7_3 leBytes32_word32_4 zext64_trunc32 trunc8_zext64
  orr_wzr_trunc32 word128_leBytes128_pair_0 word128_leBytes128_pair_16
  b16_readSlice8_pair32 b16_word32_pair32_0 b16_word32_pair32_4

/-! ## 0. Phase-2 State Abbreviations & Small Lenses -/

/-- Active future + stack body at Phase 2a exit / Phase 2b entry (`+0x1244`). -/
abbrev P2aBody (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp)
    (a : MdpFrontArgs) (spF : BitVec 64) (kpkPub kpkSec : List (BitVec 8))
    (bobSd0 : ProtoSessionData) : SepProp :=
  Bug16PpiEnv pl a ∗ ptsToU64 (a.futPtr + 0x498#64) .full (a.ctPtr + 0x90#64) ∗
  ptsToUninit (a.futPtr + 0x4a0#64) 0x61 ∗ ptsToU8 (a.futPtr + 0x501#64) .full 0#8 ∗
  ptsToUninit (a.futPtr + 0x508#64) 0x160 ∗ ptsToUninit (a.futPtr + 0x668#64) 0xc0 ∗
  KemKeyPairOwn block (a.futPtr + 0x728#64) .full kpkPub kpkSec ∗
  ptsToUninit (a.futPtr + 0x748#64) 0xa0 ∗
  ptsToUninit spF 0x80 ∗ ptsToU64 (spF + 0x80#64) .full (a.futPtr + 0x3a8#64) ∗
  ptsToUninit (spF + 0x88#64) 0x18 ∗ ptsToU64 (spF + 0xa0#64) .full a.pollSretPtr ∗
  ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x502#64) ∗
  ptsToU64 (spF + 0xb0#64) .full a.cxPtr ∗ ptsToUninit (spF + 0xb8#64) 0x358 ∗
  SessionStructureOwn block (spF + 0x410#64) .full bobSd0 ∗ ptsToUninit (spF + 0x568#64) 0x738

/-- Active future + stack body at Phase 2b exit / Phase 2c entry (`+0x161c`). -/
abbrev P2bBody (pl : LinkPlacement) (a : MdpFrontArgs) (spF : BitVec 64)
    (spkId : BitVec 32) : SepProp :=
  Bug16PpiEnv pl a ∗ ptsToU64 (a.futPtr + 0x498#64) .full (a.ctPtr + 0x90#64) ∗
  ptsToUninit (a.futPtr + 0x4a0#64) 0x61 ∗ ptsToU8 (a.futPtr + 0x501#64) .full 0#8 ∗
  ptsToUninit (a.futPtr + 0x508#64) 0x2e0 ∗
  ptsToUninit spF 0x80 ∗ ptsToU64 (spF + 0x80#64) .full (a.futPtr + 0x3a8#64) ∗
  ptsToUninit (spF + 0x88#64) 0x18 ∗ ptsToU64 (spF + 0xa0#64) .full a.pollSretPtr ∗
  ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x502#64) ∗
  ptsToU64 (spF + 0xb0#64) .full a.cxPtr ∗ ptsToUninit (spF + 0xb8#64) 8 ∗
  ptsToU64 (spF + 0xc0#64) .full (BitVec.zeroExtend 64 spkId) ∗ ptsToUninit (spF + 0xc8#64) 0xbd8

/-- Future + stack state at Phase 2c exit / Phase 3a entry (`+0x1784`). -/
abbrev P2cState (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp)
    (a : MdpFrontArgs) (spF : BitVec 64) (bobSd1 : ProtoSessionData) : SepProp :=
  MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
  SessionRecordRawOwn block (a.futPtr + 0xe0#64) .full [] (some bobSd1) ∗
  ptsToUninit (a.futPtr + 0x250#64) 0x598 ∗ ptsToUninit spF 0xca0

private theorem b16_sessionStructure_regIds_lens (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (sd : ProtoSessionData) (remReg locReg : BitVec 32) :
    SessionStructureOwn block ptr .full sd ⊢
      ptsToU32 (ptr + 0x150#64) .full sd.remoteRegistrationId ∗
      ptsToU32 (ptr + 0x154#64) .full sd.localRegistrationId ∗
      ((ptsToU32 (ptr + 0x150#64) .full remReg ∗ ptsToU32 (ptr + 0x154#64) .full locReg) -∗
        SessionStructureOwn block ptr .full
          { sd with remoteRegistrationId := remReg, localRegistrationId := locReg }) := by
  unfold SessionStructureOwn
  refine pure_sepConj_elim_left fun hbnd => ?_
  let Rest :=
    LibsignalBinary.Proofs.Protocol.DefsLayout.RustVecU8Own block ptr .full sd.localIdentityPublic ∗
    LibsignalBinary.Proofs.Protocol.DefsLayout.RustVecU8Own block (ptr + 0x18#64) .full sd.remoteIdentityPublic ∗
    LibsignalBinary.Proofs.Protocol.DefsLayout.RustVecU8Own block (ptr + 0x30#64) .full sd.rootKey ∗
    LibsignalBinary.Proofs.Protocol.DefsLayout.VecProtoChainOwn block (ptr + 0x48#64) .full sd.receiverChains ∗
    LibsignalBinary.Proofs.Protocol.DefsLayout.RustVecU8Own block (ptr + 0x60#64) .full sd.aliceBaseKey ∗
    LibsignalBinary.Proofs.Protocol.DefsLayout.RustVecU8Own block (ptr + 0x78#64) .full sd.pqRatchetState ∗
    LibsignalBinary.Proofs.Protocol.DefsLayout.OptProtoChainOwn block (ptr + 0x90#64) .full sd.senderChain ∗
    LibsignalBinary.Proofs.Protocol.DefsLayout.OptPendingPreKeyOwn block (ptr + 0xf8#64) .full sd.pendingPreKey ∗
    LibsignalBinary.Proofs.Protocol.DefsLayout.OptPendingKyberOwn block (ptr + 0x128#64) .full sd.pendingKyberPreKey ∗
    ptsToU32 (ptr + 0x148#64) .full sd.sessionVersion ∗
    ptsToU32 (ptr + 0x14c#64) .full sd.previousCounter
  refine Entails.trans (by dsimp only [Rest]; sep_perm :
      _ ⊢ ptsToU32 (ptr + 0x150#64) .full sd.remoteRegistrationId ∗
        ptsToU32 (ptr + 0x154#64) .full sd.localRegistrationId ∗ Rest)
    (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
  dsimp only [Rest]; rw [pure_eq_emp hbnd, emp_sepConj]; sep_perm

private theorem b16_pksm_pko_lens (block : BitVec 64 → Nat → SepProp) (ctPtr : BitVec 64)
    (dqCt : Dfrac) (pm : PreKeySignalMessage) (kp : KyberPayload)
    (innerAddrs : Option (List (BitVec 8)))
    (hkp : pm.kyberPayload = some kp) (hopk : pm.preKeyId = none) :
    PreKeySignalMessageOwn block ctPtr dqCt pm innerAddrs ⊢
      ∃ₛ (d1 : BitVec 32) (kpCtPtr : BitVec 64),
        ⌜kpCtPtr ≠ 0#64⌝ ∗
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
  unfold PreKeySignalMessageOwn
  refine sepExists_elim fun pad7 => pure_sepConj_elim_left fun ⟨h248, hl7⟩ => ?_
  rw [hkp, hopk]
  refine Entails.trans (by sep_frame; try exact Entails.rfl :
      _ ⊢ OptKyberPayloadOwn block (ctPtr + 0x90#64) dqCt (some kp) ∗
        OptPreKeyIdAt (ctPtr + 0x78#64) dqCt none ∗ _) ?_
  dsimp only [OptKyberPayloadOwn, OptPreKeyIdAt]
  refine b16_sepExists_mul fun pad4 => b16_pure_mul fun ⟨h24, hl4⟩ => ?_
  refine Entails.trans (by sep_perm :
      _ ⊢ (∃ₛ tail4 : List (BitVec 8), ⌜(ctPtr + 0x78#64).toNat + 8 ≤ 2 ^ 64 ∧ tail4.length = 4⌝ ∗
        ptsToU32 (ctPtr + 0x78#64) dqCt 0#32 ∗ ptsTo ((ctPtr + 0x78#64) + 4#64) dqCt tail4) ∗ _) ?_
  refine b16_sepExists_mul fun tail4 => b16_pure_mul fun ⟨h8, htl4⟩ => ?_
  let d1 := word32OfBytesLE tail4 0
  have hd1 : leBytes32 d1 = tail4 := leBytes32_word32_exact htl4
  have hpair8 : (ptsToU32 (ctPtr + 0x78#64) dqCt 0#32 ∗ ptsTo ((ctPtr + 0x78#64) + 4#64) dqCt tail4) =
      ptsTo (ctPtr + 0x78#64) dqCt (leBytes32 0#32 ++ leBytes32 d1) := by
    have hm := (ptsTo_append (addr := ctPtr + 0x78#64) (dq := dqCt)
      (bs1 := leBytes32 0#32) (bs2 := leBytes32 d1) (by simp)).symm
    dsimp only [ptsToU32]; rw [← hd1]; simpa only [show (leBytes32 0#32).length = 4 from rfl] using hm
  sep_rw [rustBoxSlice_ptr_lens block (ctPtr + 0x90#64) dqCt kp.ciphertext]
  refine b16_sepExists_mul fun kpCtPtr => b16_pure_mul fun hne => ?_
  refine Entails.trans ?_ (sepExists_intro _ d1)
  refine Entails.trans ?_ (sepExists_intro _ kpCtPtr)
  rw [pure_eq_emp hne, emp_sepConj, show (ctPtr + 0x90#64) + 16#64 = ctPtr + 0xa0#64 by bv_omega]
  let Rest :=
    SignalMessageOwn block ctPtr dqCt pm.message innerAddrs ∗
    RustBoxSliceOwn block (ctPtr + 0x80#64) dqCt pm.serialized ∗
    (ptsToU64 (ctPtr + 0x90#64) dqCt kpCtPtr -∗ RustBoxSliceOwn block (ctPtr + 0x90#64) dqCt kp.ciphertext) ∗
    ptsTo ((ctPtr + 0x90#64) + 20#64) dqCt pad4 ∗
    PublicKeyAt (ctPtr + 0xa8#64) dqCt pm.baseKey ∗
    IdentityKeyAt (ctPtr + 0xc8#64) dqCt pm.identityKey ∗
    ptsToU8 (ctPtr + 0xf0#64) dqCt pm.messageVersion ∗ ptsTo (ctPtr + 0xf1#64) dqCt pad7
  refine Entails.trans (by rw [← hpair8]; dsimp only [Rest]; sep_perm :
      _ ⊢ ptsTo (ctPtr + 0x78#64) dqCt (leBytes32 0#32 ++ leBytes32 d1) ∗
        ptsToU64 (ctPtr + 0x90#64) dqCt kpCtPtr ∗ ptsToU32 (ctPtr + 0xa0#64) dqCt kp.preKeyId ∗
        ptsToU32 (ctPtr + 0xe8#64) dqCt pm.registrationId ∗
        ptsToU32 (ctPtr + 0xec#64) dqCt pm.signedPreKeyId ∗ Rest) ?_
  iterate 5 (refine sepConj_mono_right _ ?_)
  refine sepImp_intro ?_; rw [← hpair8]; dsimp only [Rest]
  refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToU64 (ctPtr + 0x90#64) dqCt kpCtPtr ∗
        (ptsToU64 (ctPtr + 0x90#64) dqCt kpCtPtr -∗ RustBoxSliceOwn block (ctPtr + 0x90#64) dqCt kp.ciphertext)) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (sepImp_mp_swap _ _)) ?_
  refine Entails.trans ?_ (sepExists_intro _ pad7)
  rw [pure_eq_emp ⟨h248, hl7⟩, emp_sepConj]
  have h1 : (ptsToU32 (ctPtr + 0x78#64) dqCt 0#32 ∗ ptsTo ((ctPtr + 0x78#64) + 4#64) dqCt tail4) ⊢
      OptPreKeyIdAt (ctPtr + 0x78#64) dqCt none :=
    Entails.trans (by rw [pure_eq_emp ⟨h8, htl4⟩, emp_sepConj]; exact Entails.rfl)
      (sepExists_intro _ tail4)
  have h2 : (RustBoxSliceOwn block (ctPtr + 0x90#64) dqCt kp.ciphertext ∗
      ptsToU32 (ctPtr + 0xa0#64) dqCt kp.preKeyId ∗ ptsTo ((ctPtr + 0x90#64) + 20#64) dqCt pad4) ⊢
      ∃ₛ pad4' : List (BitVec 8),
        ⌜(ctPtr + 0x90#64).toNat + 24 ≤ 2 ^ 64 ∧ pad4'.length = 4⌝ ∗
        RustBoxSliceOwn block (ctPtr + 0x90#64) dqCt kp.ciphertext ∗
        ptsToU32 (ctPtr + 0xa0#64) dqCt kp.preKeyId ∗ ptsTo ((ctPtr + 0x90#64) + 20#64) dqCt pad4' :=
    Entails.trans (by rw [pure_eq_emp ⟨h24, hl4⟩, emp_sepConj]; exact Entails.rfl)
      (sepExists_intro _ pad4)
  refine Entails.trans (by sep_perm) (sepConj_mono Entails.rfl (sepConj_mono h1
    (sepConj_mono Entails.rfl (sepConj_mono h2 Entails.rfl))))

private theorem leBytes128_readSlice16_pair {bs : List (BitVec 8)} (h : bs.length = 32) :
    leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 0 16) 0) ++
      leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 16 16) 0) = bs := by
  rw [LibsignalBinary.Proofs.Cli.RatchetEncrypt1.leBytes128_word128_exact (by simp [AtomSep.Pure.readSlice, h]),
    LibsignalBinary.Proofs.Cli.RatchetEncrypt1.leBytes128_word128_exact (by simp [AtomSep.Pure.readSlice, h])]
  simp [AtomSep.Pure.readSlice, List.take_of_length_le, h]

private theorem b16_writeSlice7_reconstruct (u0 u1 u2 u3 u4 u5 u6 a0 a1 a2 a3 a4 a5 a6 : BitVec 8) :
    AtomSep.Pure.writeSlice
      (AtomSep.Pure.writeSlice [u0, u1, u2, u3, u4, u5, u6] 0
        (leBytes32 (word32OfBytesLE (AtomSep.Pure.readSlice [a0, a1, a2, a3, a4, a5, a6] 0 4) 0)))
      3 (leBytes32 (word32OfBytesLE [a3, a4, a5, a6] 0)) =
    [a0, a1, a2, a3, a4, a5, a6] := by
  have h1 : AtomSep.Pure.readSlice [a0, a1, a2, a3, a4, a5, a6] 0 4 = [a0, a1, a2, a3] := rfl
  rw [h1, leBytes32_word32_exact (xs := [a0, a1, a2, a3]) rfl,
    leBytes32_word32_exact (xs := [a3, a4, a5, a6]) rfl]; rfl

section Phase2

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
variable {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
variable {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
variable {abortPre Frame : SepProp} {post : BitVec 64 → SepProp}

/-! ## 1. Bob Staging & `initialize_bob_session` Helper (`+0x10bc → +0x1244`) -/

private theorem b16_stage_and_bob_10bc_ok
    (d : Bug16MdpDeps pl ctx m F K pops sops abortPre) (a : MdpFrontArgs)
    {rb0 rS : MachineRegs} {rem paI saI : Nat} {dqCt dqL dqR : Dfrac}
    {lName rName : List (BitVec 8)} {lDev rDev : BitVec 8}
    {pm : PreKeySignalMessage} {kp : KyberPayload} {innerAddrs : Option (List (BitVec 8))}
    {ourIk : IdentityKey} {ourIdSk : PrivateKey} {ourSpkKp : KeyPair}
    {kpkPub kpkSec : List (BitVec 8)} {bobSd0 : ProtoSessionData}
    {a0 a1 a2 a3 a4 a5 a6 a63 : BitVec 8} {skHead7 : List (BitVec 8)}
    {wMid0 wMid1 wMid2 wMid3 wMid4 wMid5 w55 : BitVec 64}
    (ha : Bug16MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3344 ≤ rb0.sp.toNat)
    (hrem : 1184 + pops.callStack ≤ rem) (hpaI : pops.callPhys ≤ paI) (hsaI : pops.callSlots ≤ saI)
    (hkp : pm.kyberPayload = some kp)
    (hallowMlKem : pops.allowMlKem) (hdecTerm : Kyber1024DecapsTerminates kpkSec)
    (hbobPre : pops.bobPre ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kp.ciphertext none)
    (hbobOk : pops.bobEval ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kpkPub kpkSec
      kp.ciphertext none (isSameAccountBool ourIk lName pm.identityKey rName) ourSpkKp = .ok bobSd0)
    (hfold1 : (ptsTo (a.futPtr + 0x7a8#64) .full [a0, a1, a2, a3, a4, a5, a6] ∗
        ptsToU64 ((a.futPtr + 0x7a8#64) + 7#64) .full wMid0 ∗
        ptsToU64 ((a.futPtr + 0x7a8#64) + 15#64) .full wMid1 ∗
        ptsToU64 ((a.futPtr + 0x7a8#64) + 23#64) .full wMid2 ∗
        ptsToU64 ((a.futPtr + 0x7a8#64) + 31#64) .full wMid3) ⊢
      ptsTo (a.futPtr + 0x7a8#64) .full ourIk.publicKey.bytes.toList ∗
      ptsTo ((a.futPtr + 0x7a8#64) + 32#64) .full skHead7)
    (hfold2 : (ptsTo ((a.futPtr + 0x7a8#64) + 32#64) .full skHead7 ∗
        ptsToU64 ((a.futPtr + 0x7a8#64) + 39#64) .full wMid4 ∗
        ptsToU64 ((a.futPtr + 0x7a8#64) + 47#64) .full wMid5 ∗
        ptsToU64 ((a.futPtr + 0x7a8#64) + 55#64) .full w55 ∗
        ptsToU8 ((a.futPtr + 0x7a8#64) + 63#64) .full a63) ⊢
      ptsTo ((a.futPtr + 0x7a8#64) + 32#64) .full ourIdSk.bytes.toList)
    (hcore : B16CoreRegs rb0 rS a)
    (hx22 : rS.x22 = wMid1) (hx24 : rS.x24 = wMid4)
    (hx25 : rS.x25 = (rb0.sp - 0xd10#64) + 0x3a0#64) (hx26 : rS.x26 = a.futPtr + 0x3a0#64)
    (hx27 : rS.x27 = a.cxPtr)
    (hk : ∀ pa5 sa5 (r5 : MachineRegs),
      paI - pops.callPhys ≤ pa5 → saI - pops.callSlots ≤ sa5 →
      B16CoreRegs rb0 r5 a →
      r5.x25 = (rb0.sp - 0xd10#64) + 0x3a0#64 → r5.x26 = a.futPtr + 0x3a0#64 →
      Reaches onExit (pl.atomAddr bug16MdpClosureAtom.id + 0x1244#64)
        (ctx ∗ regsOwn r5 ∗ StackBelow (rb0.sp - 0xd10#64) rem ∗
          KeyPairAt (a.futPtr + 0x3a8#64) .full ourSpkKp ∗
          ptsToUninit (a.futPtr + 0x3e8#64) 0x20 ∗
          P2aBody pl m.Block a (rb0.sp - 0xd10#64) kpkPub kpkSec bobSd0 ∗
          CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
          CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          m.Heap pa5 sa5 ∗ Frame) post) :
    Reaches onExit (pl.atomAddr bug16MdpClosureAtom.id + 0x10bc#64)
      (ctx ∗ regsOwn rS ∗ StackBelow (rb0.sp - 0xd10#64) rem ∗
        Bug16PpiEnv pl a ∗ KeyPairAt (a.futPtr + 0x3a8#64) .full ourSpkKp ∗
        KemKeyPairOwn m.Block (a.futPtr + 0x3e8#64) .full kpkPub kpkSec ∗
        ptsToU64 (a.futPtr + 0x498#64) .full (a.ctPtr + 0x90#64) ∗
        ptsToUninit (a.futPtr + 0x4a0#64) 0x20 ∗ ptsToU8 (a.futPtr + 0x4c0#64) .full 0#8 ∗
        ptsToUninit (a.futPtr + 0x4c1#64) 0x40 ∗ ptsToU8 (a.futPtr + 0x501#64) .full 1#8 ∗
        ptsToUninit (a.futPtr + 0x508#64) 0x2e0 ∗
        ptsToUninit (rb0.sp - 0xd10#64) 0x78 ∗
        ptsTo ((rb0.sp - 0xd10#64) + 0x78#64) .full (leBytes64 wMid0 ++ leBytes64 (a.futPtr + 0x3a8#64)) ∗
        ptsToUninit ((rb0.sp - 0xd10#64) + 0x88#64) 0x10 ∗
        ptsToU64 ((rb0.sp - 0xd10#64) + 0x98#64) .full wMid2 ∗
        ptsToU64 ((rb0.sp - 0xd10#64) + 0xa0#64) .full a.pollSretPtr ∗
        ptsToU64 ((rb0.sp - 0xd10#64) + 0xa8#64) .full (a.futPtr + 0x502#64) ∗
        ptsToU64 ((rb0.sp - 0xd10#64) + 0xb0#64) .full a.cxPtr ∗
        ptsToU64 ((rb0.sp - 0xd10#64) + 0xb8#64) .full wMid5 ∗
        ptsToU64 ((rb0.sp - 0xd10#64) + 0xc0#64) .full wMid3 ∗
        ptsToUninit ((rb0.sp - 0xd10#64) + 0xc8#64) 0x330 ∗
        ptsTo ((rb0.sp - 0xd10#64) + 0x3f8#64) .full [a0, a1, a2, a3, a4, a5, a6] ∗
        ptsToUninit ((rb0.sp - 0xd10#64) + 0x3ff#64) 0x821 ∗
        ptsToU64 ((rb0.sp - 0xd10#64) + 0xc20#64) .full w55 ∗
        ptsToU8 ((rb0.sp - 0xd10#64) + 0xc28#64) .full a63 ∗
        ptsToUninit ((rb0.sp - 0xd10#64) + 0xc29#64) 0x77 ∗
        CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        m.Heap paI saI ∗ Frame) post := by
  let spF := rb0.sp - 0xd10#64
  rcases hcore with ⟨hsp, hx19, hx20, hx29, hsimdS⟩
  have hfut_lt : a.futPtr.toNat + 0x7e8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hsp_lt : spF.toNat + 0xca0 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hct_lt : a.ctPtr.toNat + 248 ≤ 2 ^ 64 := ha.2.2.2.2.2.2.2.2.2.2.2.1
  have h410_al : (spF + 0x410#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h410_344 : (spF + 0x410#64).toNat + 344 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  refine b16_apply (pksm_lens_bob m.Block a.ctPtr dqCt pm kp innerAddrs hkp) (hk := ?_)
  refine b16_mat_uninit (a.futPtr + 0x4c1#64) 64 (hk := fun opkTail64 hopkTail64 => ?_)
  have hopk_pack : (ptsToU8 (a.futPtr + 0x4c0#64) .full 0#8 ∗ ptsTo (a.futPtr + 0x4c1#64) .full opkTail64) ⊢
      OptKeyPairAt (a.futPtr + 0x4c0#64) .full none := by
    unfold OptKeyPairAt; refine Entails.trans ?_ (sepExists_intro _ opkTail64)
    rw [pure_eq_emp ⟨by bv_omega, hopkTail64⟩, emp_sepConj]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  refine b16_apply hopk_pack (hk := ?_)
  refine b16_apply (reloc_kemKeyPair m.Block kpkPub kpkSec (a.futPtr + 0x3e8#64)
      (a.futPtr + 0x728#64) (by bv_omega)) (hk := ?_)
  sym_open_inv as ⟨kemBs, hlKem⟩
  refine b16_apply (reloc_optKeyPair none (a.futPtr + 0x4c0#64)
      (a.futPtr + 0x750#64) (by bv_omega)) (hk := ?_)
  sym_open_inv as ⟨opkBs, hlOpk⟩
  have hopk_sp := split_ptsTo65_qwords4_u8 (a.futPtr + 0x4c0#64) hlOpk
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hopk_sp
  sep_rw [Entails.of_eq hopk_sp]
  have hpb8 := b16_join_pair (spF + 0xb8#64) wMid5 wMid3 (spF + 0xc0#64)
  b16_split_uninit (a.futPtr + 0x508#64), 0x2e0, [0x160, 0x130, 0x10, 7, 8, 8, 8, 8, 8, 8, 8, 1]
  b16_split_uninit (spF + 0x3ff#64), 0x821,
    [0x11, 16, 32, 16, 1, 0x13f, 32, 0x120, 32, 0x120, 16, 16, 0x130, 32, 32, 0x120, 32, 32, 0x120]
  sep_rw [Entails.of_eq hpb8]
  refine b16_mat_uninit (a.futPtr + 0x7a8#64) 7 (hk := fun dst7 hdst7 => ?_)
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, rfl⟩ := obtain_bytes7 hdst7
  dsimp only [Bug16PpiEnv]
  b16_enter d b16Win10bcAtom b16Win10bcAtom_ok 0x10bc [0xf8]
  rw [regs_eq_of_fields rS
    { rS with
      sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x22 := wMid1, x24 := wMid4,
      x25 := spF + 0x3a0#64, x26 := a.futPtr + 0x3a0#64, x27 := a.cxPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hsp) (h19 := hx19) (h20 := hx20) (h22 := hx22) (h24 := hx24)
    (h25 := hx25) (h26 := hx26) (h27 := hx27) (h29 := hx29)]
  sym_steps to 0x64
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hfold1 hfold2 ⊢
  refine b16_apply hfold1 (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x7c
  rw [show BitVec.truncate 8 (BitVec.zeroExtend 64 a63) = a63 by bv_omega]
  refine b16_apply hfold2 (by dsimp only [ptsToU64, ptsToU8]; sep_frame; exact Entails.rfl) ?_
  dsimp only [KeyPairAt, IdentityKeyAt, PublicKeyAt, PrivateKeyAt]
  sym_open_inv as ⟨_, _, _, _, _, _⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hspk_p32 : ourSpkKp.publicKey.bytes.toList.length = 32 := ourSpkKp.publicKey.bytes.2
  have hspk_s32 : ourSpkKp.privateKey.bytes.toList.length = 32 := ourSpkKp.privateKey.bytes.2
  have hik_32 : ourIk.publicKey.bytes.toList.length = 32 := ourIk.publicKey.bytes.2
  have hsk_32 : ourIdSk.bytes.toList.length = 32 := ourIdSk.bytes.2
  have hpmik_32 : pm.identityKey.publicKey.bytes.toList.length = 32 := pm.identityKey.publicKey.bytes.2
  have hpmbk_32 : pm.baseKey.bytes.toList.length = 32 := pm.baseKey.bytes.2
  have _ := hspk_p32; have _ := hspk_s32; have _ := hik_32; have _ := hsk_32
  have _ := hpmik_32; have _ := hpmbk_32; have _ := hlKem
  sym_steps to 0xf8
  have hik_wrap : ptsTo (a.futPtr + 0x7a8#64) .full ourIk.publicKey.bytes.toList ⊢
      IdentityKeyAt (a.futPtr + 0x7a8#64) .full ourIk := by
    unfold IdentityKeyAt PublicKeyAt; rw [pure_eq_emp (by bv_omega), emp_sepConj]; exact Entails.rfl
  have hpmik_wrap : ptsTo (a.ctPtr + 0xc8#64) dqCt pm.identityKey.publicKey.bytes.toList ⊢
      IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey := by
    unfold IdentityKeyAt PublicKeyAt; rw [pure_eq_emp (by bv_omega), emp_sepConj]; exact Entails.rfl
  refine b16_apply hik_wrap (hk := ?_)
  refine b16_apply hpmik_wrap (hk := ?_)
  refine b16_apply (cliAddressOwn_to_protocolAddressOwn m.Block a.localAddrPtr dqL lName lDev) (hk := ?_)
  sym_open_inv as ⟨lDev32, hlDev32⟩
  refine b16_apply (cliAddressOwn_to_protocolAddressOwn m.Block a.remoteAddrPtr dqR rName rDev) (hk := ?_)
  sym_open_inv as ⟨rDev32, hrDev32⟩
  b16_call_simd (liftB16SymOk b16Win10bcAtom 0x10bc
    (d.hp.identity_key_same_account_ok (a.futPtr + 0x7a8#64) a.localAddrPtr (a.ctPtr + 0xc8#64)
      a.remoteAddrPtr .full dqL dqCt dqR ourIk lName lDev32 pm.identityKey rName rDev32)),
    rb0, hsimdS, rSa, hcsSa, hsimdSa
  sym_open_inv as ⟨hsame_x0⟩
  exit_b16_to ctx 0x11b8#64
  refine b16_apply (hlDev32 ▸ protocolAddressOwn_to_cliAddressOwn m.Block a.localAddrPtr dqL lName lDev32) (hk := ?_)
  refine b16_apply (hrDev32 ▸ protocolAddressOwn_to_cliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev32) (hk := ?_)
  have hspk_wrap : (ptsTo (a.futPtr + 0x3a8#64) .full ourSpkKp.publicKey.bytes.toList ∗
      ptsTo (a.futPtr + 0x3c8#64) .full ourSpkKp.privateKey.bytes.toList) ⊢
      KeyPairAt (a.futPtr + 0x3a8#64) .full ourSpkKp := by
    unfold KeyPairAt PublicKeyAt PrivateKeyAt
    simp only [BitVec.add_assoc, BitVec.reduceAdd,
      pure_eq_emp (by bv_omega : (a.futPtr + 936#64).toNat + 64 ≤ 2 ^ 64),
      pure_eq_emp (by bv_omega : (a.futPtr + 936#64).toNat + 32 ≤ 2 ^ 64),
      pure_eq_emp (by bv_omega : (a.futPtr + 968#64).toNat + 32 ≤ 2 ^ 64), emp_sepConj]
    exact Entails.rfl
  have hbk_wrap : ptsTo (a.ctPtr + 0xa8#64) dqCt pm.baseKey.bytes.toList ⊢
      PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey := by
    unfold PublicKeyAt; rw [pure_eq_emp (by bv_omega), emp_sepConj]; exact Entails.rfl
  refine b16_apply hspk_wrap (hk := ?_)
  refine b16_apply hbk_wrap (hk := ?_)
  sep_rw [bupd_pts (a.futPtr + 0x3e8#64) hlKem]
  dsimp only [ptsToU128]
  sep_rw [bupd_pts (a.futPtr + 0x4c0#64) rfl, bupd_pts (a.futPtr + 0x4d0#64) rfl,
    bupd_pts (a.futPtr + 0x4e0#64) rfl, bupd_pts (a.futPtr + 0x4f0#64) rfl,
    bupd_u8 (a.futPtr + 0x500#64)]
  b16_merge_uninit (a.futPtr + 0x4a0#64), 0x61, [0x20, 16, 16, 16, 16, 1]
  have hik_unwrap : IdentityKeyAt (a.futPtr + 0x7a8#64) .full ourIk ⊢
      ptsTo (a.futPtr + 0x7a8#64) .full ourIk.publicKey.bytes.toList := by
    unfold IdentityKeyAt PublicKeyAt; exact pure_sepConj_elim_left fun _ => Entails.rfl
  refine b16_apply hik_unwrap (hk := ?_)
  sep_rw [bupd_pts (a.futPtr + 0x7a8#64) hik_32, bupd_pts (a.futPtr + 0x7c8#64) hsk_32]
  b16_merge_uninit (a.futPtr + 0x798#64), 0x50, [0x10, 32, 32]
  b16_split_uninit (a.futPtr + 0x668#64), 0x130, [32, 32, 32, 32, 32, 32, 32, 8, 16, 16, 16, 16, 1, 1, 6]
  refine b16_mat_uninit (a.futPtr + 0x792#64) 6 (hk := fun pad6 hl6 => ?_)
  b16_enter d b16Win11b8Atom b16Win11b8Atom_ok 0x11b8 [0x88]
  rw [regs_eq_of_fields rSa
    { rSa with
      sp := spF, x0 := if isSameAccountBool ourIk lName pm.identityKey rName then 1#64 else 0#64,
      x19 := a.futPtr, x20 := a.pollSretPtr, x21 := a.ctPtr + 0x90#64,
      x22 := spF + 0x960#64, x23 := a.futPtr + 0x3a8#64, x24 := spF + 0xac0#64,
      x25 := spF + 0x3a0#64, x26 := a.futPtr + 0x3a0#64, x29 := rb0.sp - 0x60#64 }
    (hsp := by simp only [rSa]) (h0 := by simp only [rSa, hsame_x0])
    (h19 := by simp only [rSa]) (h20 := by simp only [rSa])
    (h21 := by simp only [rSa]) (h22 := by simp only [rSa])
    (h23 := by simp only [rSa]) (h24 := by simp only [rSa])
    (h25 := by simp only [rSa]) (h26 := by simp only [rSa]) (h29 := by simp only [rSa])]
  simp only [readSlice_0_32 hik_32, leBytes128_pair32_eq hik_32, leBytes128_pair32_eq hsk_32,
    leBytes128_pair32_eq hspk_p32, leBytes128_pair32_eq hspk_s32,
    leBytes128_pair32_eq hlKem, leBytes128_readSlice16_pair hpmik_32,
    trunc8_zext64, show BitVec.truncate 8 0#64 = 0#8 by decide]
  sym_steps to 0x88
  simp only [leBytes128_pair32_eq hik_32, leBytes128_pair32_eq hsk_32,
    leBytes128_pair32_eq hspk_p32, leBytes128_pair32_eq hspk_s32,
    leBytes128_pair32_eq hlKem, leBytes128_pair32_eq hpmik_32,
    leBytes128_readSlice16_pair hpmbk_32, trunc8_zext64]
  have hopk_dst := (split_ptsTo65_qwords4_u8 (a.futPtr + 0x750#64) hlOpk).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hopk_dst
  dsimp only [ptsToU128, ptsToU8] at hopk_dst
  sep_rw [Entails.of_eq hopk_dst,
    sepImp_mp_swap (ptsTo (a.futPtr + 0x728#64) .full kemBs)
      (KemKeyPairOwn m.Block (a.futPtr + 0x728#64) .full kpkPub kpkSec),
    sepImp_mp_swap (ptsTo (a.futPtr + 0x750#64) .full opkBs)
      (OptKeyPairAt (a.futPtr + 0x750#64) .full none)]
  have hpack_rp := pack_recipientParams m.Block (a.futPtr + 0x10#64) a.ctPtr
    ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kpkPub kpkSec none
    (isSameAccountBool ourIk lName pm.identityKey rName) pad6 (by bv_omega) hl6
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_rp
  refine b16_apply hpack_rp (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  sep_rw [Entails.of_eq (b16_split_pair (spF + 0x78#64) wMid0 (a.futPtr + 0x3a8#64) (spF + 0x80#64)),
    Entails.of_eq hpb8.symm]
  b16_forget [bupd_u64 (spF + 0x78#64), bupd_u64 (spF + 0x98#64),
    bupd_u64 (spF + 0xb8#64), bupd_u64 (spF + 0xc0#64),
    bupd_pts (spF + 0x3f8#64) rfl, bupd_pts (spF + 0x410#64) rfl,
    bupd_raw (spF + 0x420#64), bupd_pts (spF + 0x440#64) rfl,
    bupd_u8 (spF + 0x450#64), bupd_pts (spF + 0x590#64) hlKem,
    bupd_pts (spF + 0x6d0#64) hpmik_32, bupd_pts (spF + 0x810#64) rfl,
    bupd_pts (spF + 0x820#64) rfl, bupd_pts (spF + 0x960#64) hik_32,
    bupd_pts (spF + 0x980#64) hsk_32, bupd_pts (spF + 0xac0#64) hspk_p32,
    bupd_pts (spF + 0xae0#64) hspk_s32, bupd_u64 (spF + 0xc20#64), bupd_u8 (spF + 0xc28#64)]
  b16_merge_uninit spF, 0x80, [0x78, 8]
  b16_merge_uninit (spF + 0x88#64), 0x18, [0x10, 8]
  b16_merge_uninit (spF + 0x3ff#64), 0x821,
    [0x11, 16, 32, 16, 1, 0x13f, 32, 0x120, 32, 0x120, 16, 16, 0x130, 32, 32, 0x120, 32, 32, 0x120]
  b16_merge_uninit (spF + 0xb8#64), 0xbe8, [8, 8, 0x330, 7, 0x821, 8, 1, 0x77]
  b16_split_uninit (spF + 0xb8#64), 0xbe8, [0x358, 344, 0x738]
  have hdec_imp : pops.bobPreDecapsOk ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kp.ciphertext none = true →
      Kyber1024DecapsTerminates kpkSec := fun _ => hdecTerm
  have _ := hdec_imp
  b16_call_simd (liftB16SymOk b16Win11b8Atom 0x11b8
    (d.hp.initialize_bob_session_ok hallowMlKem (spF + 0x410#64) (a.futPtr + 0x668#64)
      (a.ctPtr + 0x90#64) (a.futPtr + 0x3a8#64) .full dqCt .full
      ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kpkPub kpkSec kp.ciphertext none
      (isSameAccountBool ourIk lName pm.identityKey rName) ourSpkKp paI saI)),
    rb0, hsimdSa, r5, hcs5, hsimd5
  sym_open_inv as ⟨pa5, sa5, hpa5, hsa5⟩
  rw [hbobOk]; dsimp only [SessionStructureResultOwn]
  exit_b16_to ctx 0x1244#64
  refine b16_apply (sepImp_mp_swap
      (RustBoxSliceOwn m.Block (a.ctPtr + 0x90#64) dqCt kp.ciphertext ∗
        PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗
        IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey)
      (PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs))
    (by dsimp only [IdentityKeyAt, PublicKeyAt]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_recipientParams_keep_kem m.Block (a.futPtr + 0x668#64) (a.ctPtr + 0x90#64)
    ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kpkPub kpkSec none
    (isSameAccountBool ourIk lName pm.identityKey rName)
    (by sep_frame; exact Entails.rfl) ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  b16_merge_uninit (a.futPtr + 0x748#64), 0xa0, [0x50, 0x50]
  exact Reaches.mono_pre (by dsimp only [P2aBody, Bug16PpiEnv, spF, ptsToU64, ptsToU8, IdentityKeyAt, PublicKeyAt]; sep_perm)
    (hk pa5 sa5 r5 (by omega) (by omega)
      ⟨by simp only [r5, spF], by simp only [r5], by simp only [r5], by simp only [r5], hsimd5⟩
      (by simp only [r5, spF]) (by simp only [r5]))

/-! ## 2. Phase 2a: `get_identity_key_pair = Ok` + `initialize_bob_session = Ok` (`+0x36e8 → +0x1244`) -/

/-- Steps `+0x36e8 → +0x1244`: `get_identity_key_pair = Ok`, calls `IdentityKey::is_same_account`,
stages `RecipientParamsOwn`, and runs `initialize_bob_session = Ok(bobSd0)`. -/
theorem b16_phase2a_id_kp_and_bob_ok
    (d : Bug16MdpDeps pl ctx m F K pops sops abortPre) (a : MdpFrontArgs)
    {rb0 r4 : MachineRegs} {rem pa4 sa4 : Nat} {dqCt dqL dqR dqIdOwn dqFs : Dfrac}
    {entries : FsPath → Option FsEntry} {chIdOwn : DirChanges}
    {lName rName : List (BitVec 8)} {lDev rDev : BitVec 8}
    {pm : PreKeySignalMessage} {kp : KyberPayload} {innerAddrs : Option (List (BitVec 8))}
    {ourIk : IdentityKey} {ourIdSk : PrivateKey} {ourSpkKp : KeyPair}
    {kpkPub kpkSec : List (BitVec 8)} {bobSd0 : ProtoSessionData}
    (ha : Bug16MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3344 ≤ rb0.sp.toNat)
    (hrem : 1184 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack + pops.callStack ≤ rem)
    (hpa4 : mallocPhysCost 16 + sops.keyPollPhys + pops.callPhys ≤ pa4)
    (hsa4 : mallocSlotsCost 16 + sops.keyPollSlots + pops.callSlots ≤ sa4)
    (hv_id : DirValidRead entries [] chIdOwn idKeyPairFileBytes)
    (hid_eval : evalGetIdentityKeyPair entries chIdOwn = some (ourIk, ourIdSk))
    (hkp : pm.kyberPayload = some kp)
    (hallowMlKem : pops.allowMlKem) (hdecTerm : Kyber1024DecapsTerminates kpkSec)
    (hbobPre : pops.bobPre ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kp.ciphertext none)
    (hbobOk : pops.bobEval ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kpkPub kpkSec
      kp.ciphertext none (isSameAccountBool ourIk lName pm.identityKey rName) ourSpkKp = .ok bobSd0)
    (hcore : B16CoreRegs rb0 r4 a)
    (hx8 : r4.x8 = 0#64) (hx23 : r4.x23 = a.futPtr + 0x502#64)
    (hx25 : r4.x25 = (rb0.sp - 0xd10#64) + 0x3a0#64) (hx26 : r4.x26 = a.futPtr + 0x3a0#64)
    (hx27 : r4.x27 = a.cxPtr)
    (hk : ∀ pa5 sa5 (r5 : MachineRegs),
      pa4 - (mallocPhysCost 16 + sops.keyPollPhys + pops.callPhys) ≤ pa5 →
      sa4 - (mallocSlotsCost 16 + sops.keyPollSlots + pops.callSlots) ≤ sa5 →
      B16CoreRegs rb0 r5 a →
      r5.x25 = (rb0.sp - 0xd10#64) + 0x3a0#64 → r5.x26 = a.futPtr + 0x3a0#64 →
      Reaches onExit (pl.atomAddr bug16MdpClosureAtom.id + 0x1244#64)
        (ctx ∗ regsOwn r5 ∗ StackBelow (rb0.sp - 0xd10#64) rem ∗
          KeyPairAt (a.futPtr + 0x3a8#64) .full ourSpkKp ∗
          ptsToUninit (a.futPtr + 0x3e8#64) 0x20 ∗
          ptsToU8 (a.futPtr + 0x502#64) .full 0#8 ∗ ptsToUninit (a.futPtr + 0x503#64) 5 ∗
          P2aBody pl m.Block a (rb0.sp - 0xd10#64) kpkPub kpkSec bobSd0 ∗
          CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
          CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗
          openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa5 sa5 ∗ Frame) post) :
    Reaches onExit (pl.atomAddr bug16MdpClosureAtom.id + 0x36e8#64)
      (ctx ∗ regsOwn r4 ∗ StackBelow (rb0.sp - 0xd10#64) rem ∗
        KeyPairAt (a.futPtr + 0x3a8#64) .full ourSpkKp ∗
        P1dBody pl m.Block a (rb0.sp - 0xd10#64) kpkPub kpkSec ∗
        CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa4 sa4 ∗ Frame) post := by
  let spF := rb0.sp - 0xd10#64
  rcases hcore with ⟨hsp, hx19, hx20, hx29, hsimd4⟩
  have hfut_lt : a.futPtr.toNat + 0x7e8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hsp_lt : spF.toNat + 0xca0 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h410_al : (spF + 0x410#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h410_72 : (spF + 0x410#64).toNat + 72 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hid_80 : a.identityStorePtr.toNat + 80 ≤ 2 ^ 64 := by dsimp only [Bug16MdpArgsValid] at ha; omega
  dsimp only [P1dBody, P1BaseSp]
  b16_split_uninit (a.futPtr + 0x4a0#64), 0x61, [0x20, 1, 0x40]
  b16_split_uninit (a.futPtr + 0x503#64), 0x2e5, [5, 8, 8, 0x2d0]
  b16_split_uninit spF, 0x80, [0x78, 8]
  b16_split_uninit (spF + 0x88#64), 0x18, [0x10, 8]
  b16_split_uninit (spF + 0xb8#64), 0xbe8, [8, 8, 0x330, 7, 0x11, 72, 0x7c8, 8, 1, 0x77]
  -- Window 1: b16Win36e8Atom (+0x36e8..+0x36f0 -> +0x3744)
  b16_enter d b16Win36e8Atom b16Win36e8Atom_ok 0x36e8
  rw [regs_eq_of_fields r4
    { r4 with
      sp := spF, x8 := 0#64, x19 := a.futPtr, x20 := a.pollSretPtr,
      x23 := a.futPtr + 0x502#64, x25 := spF + 0x3a0#64, x26 := a.futPtr + 0x3a0#64,
      x27 := a.cxPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hsp) (h8 := hx8) (h19 := hx19) (h20 := hx20) (h23 := hx23)
    (h25 := hx25) (h26 := hx26) (h27 := hx27) (h29 := hx29)]
  sym_steps; sym_bind_regs r37
  exit_b16_to ctx 0x3744#64
  -- Window 2: b16Win3744Atom (+0x3744..+0x376c -> +0x0778)
  refine reaches_pers_extract d.vt_id_kp (hk := ?_)
  dsimp only [Bug16PpiEnv]
  b16_enter d b16Win3744Atom b16Win3744Atom_ok 0x3744
  sym_steps to 0x18; sym_step; sym_bind_regs rCallId
  have hsimdCI : SimdV10To15Eq rb0 rCallId := simdV10To15Eq_upd hsimd4
  refine b16_blr (rb := rCallId) (cap := rem) (d.get_id_kp_ok a.identityStorePtr pa4 sa4) hspF_al
    (by dsimp [getIdentityKeyPairSpec, boxed16SelfTraitSpec]; omega)
    (by dsimp only [getIdentityKeyPairSpec, boxed16SelfTraitSpec]
        rw [pure_eq_emp ⟨rfl, by omega, by omega⟩, emp_sepConj]; sep_frame; exact Entails.rfl)
    fun rId hcsId => ?_
  dsimp only [getIdentityKeyPairSpec, boxed16SelfTraitSpec]; sym_open_inv as ⟨hvt_id⟩
  have hsimdId : SimdV10To15Eq rb0 rId := simdV10To15Eq_step hsimdCI hcsId
  b16_rw_cs_x1 rCallId hcsId hvt_id
  sym_steps; sym_bind_regs r778
  exit_b16_to ctx 0x0778#64
  -- Window 3: b16Win0778Atom (+0x0778..+0x0794 -> +0x0a58)
  refine reaches_with_fut_vt d.vt_get_id_kp (hk := ?_)
  b16_enter d b16Win0778Atom b16Win0778Atom_ok 0x778
  sym_steps to 0x0c; sym_step; sym_bind_regs rCallIP
  have hsimdCIP : SimdV10To15Eq rb0 rCallIP := simdV10To15Eq_upd hsimdId
  refine b16_blr (rb := rCallIP) (cap := rem)
    (d.poll_get_id_kp_ok (spF + 0x410#64) rId.x0 a.identityStorePtr dqIdOwn dqFs entries chIdOwn
      (pa4 - mallocPhysCost 16) (sa4 - mallocSlotsCost 16))
    hspF_al (by dsimp [getIdentityKeyPairPollSpec]; omega)
    (by dsimp only [getIdentityKeyPairPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h410_al, h410_72, hv_id, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl)
    fun rIP hcsIP => ?_
  dsimp only [getIdentityKeyPairPollSpec]; sym_open_inv as ⟨paI, saI, hpaI, hsaI⟩
  rw [hid_eval]; dsimp only [PollReadyIdentityKeyPairResultOwn]; sym_open_inv as ⟨pad7Id, _, hl7Id⟩
  have hsimdIP : SimdV10To15Eq rb0 rIP := simdV10To15Eq_step hsimdCIP hcsIP
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, skHead7, wMid0, wMid1, wMid2, wMid3, wMid4, wMid5, w55, a63,
      hsp_id, hfold1, hfold2⟩ := split_id_kp_sret_1 (spF + 0x410#64) (a.futPtr + 0x7a8#64) ourIk ourIdSk
  refine b16_apply hsp_id (hk := ?_)
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  b16_rw_cs rCallIP hcsIP
  sym_steps; sym_bind_regs rA58
  exit_b16_to ctx 0x0a58#64
  -- Window 4: b16Win0a58Atom (+0x0a58..+0x0ad0 -> +0x10bc)
  refine reaches_with_fut_vt d.vt_get_id_kp (hk := ?_)
  refine reaches_bupd_sub (boxedFut16Self_to_raw m.Block rId.x0 a.identityStorePtr 1#8)
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [BoxedFutRawOwn]; sym_open_inv as ⟨hif_ne, hif_al, hif_lt⟩
  refine b16_mat_uninit (spF + 0x3f8#64) 7 (hk := fun u7 hu7 => ?_)
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, rfl⟩ := obtain_bytes7 hu7
  sep_rw [bupd_u64 (spF + 0x80#64), bupd_u64 (spF + 0xb0#64)]
  b16_merge_uninit (spF + 0x78#64), 16, [8, 8]
  b16_merge_uninit (spF + 0xb0#64), 16, [8, 8]
  b16_enter d b16Win0a58Atom b16Win0a58Atom_ok 0xa58 [0x70]
  have hsp_c28 : spF + 0xc28#64 = rb0.sp - 0x60#64 - 0x88#64 := by dsimp only [spF]; bv_omega
  have hsp_c20 : spF + 0xc20#64 = rb0.sp - 0x60#64 - 0x90#64 := by dsimp only [spF]; bv_omega
  rw [hsp_c28, hsp_c20]
  sym_steps to 0x54
  b16_drop_fut_and_free ctx d b16Win0a58Atom 0xa58 0x60#64 rPreID spF rem hspF_al
    rb0 hsimdIP rId.x0 16 paI saI rIF hcsIF hsimdIF
  sym_steps; sym_bind_regs r10bc
  exit_b16_to ctx 0x10bc#64
  sep_rw [bupd_u64 (a.futPtr + 0x508#64), bupd_u64 (a.futPtr + 0x510#64),
    bupd_pts (spF + 0x410#64) rfl, bupd_u64 (spF + 0x418#64), bupd_u64 (spF + 0x420#64),
    bupd_u64 (spF + 0x428#64), bupd_u64 (spF + 0x430#64), bupd_u64 (spF + 0x438#64),
    bupd_u64 (spF + 0x440#64), bupd_u64 (spF + 0x448#64), bupd_u8 (spF + 0x450#64),
    bupd_pts (spF + 0x451#64) hl7Id,
    Entails.of_eq (b16_split_pair (spF + 0xb0#64) a.cxPtr wMid5 (spF + 0xb8#64))]
  b16_merge_uninit (a.futPtr + 0x508#64), 0x2e0, [8, 8, 0x2d0]
  b16_merge_uninit (spF + 0x410#64), 72, [8, 8, 8, 8, 8, 8, 8, 8, 1, 7]
  b16_merge_uninit (spF + 0x3ff#64), 0x821, [0x11, 72, 0x7c8]
  rw [← hsp_c28, ← hsp_c20,
    show BitVec.truncate 8 (BitVec.zeroExtend 64 a63) = a63 by bv_omega,
    show BitVec.truncate 8 0#64 = 0#8 by decide, b16_writeSlice7_reconstruct]
  have hr10 : r10bc.sp = spF ∧ r10bc.x19 = a.futPtr ∧ r10bc.x20 = a.pollSretPtr ∧
      r10bc.x22 = wMid1 ∧ r10bc.x24 = wMid4 ∧ r10bc.x25 = spF + 0x3a0#64 ∧
      r10bc.x26 = a.futPtr + 0x3a0#64 ∧ r10bc.x27 = a.cxPtr ∧ r10bc.x29 = rb0.sp - 0x60#64 := by
    dsimp only [r10bc, rIF, rPreID, rA58, rCallIP, r778, rCallId, r37]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact Reaches.mono_pre (by dsimp only [Bug16PpiEnv, spF, ptsToU64, ptsToU8]; sep_frame; exact Entails.rfl)
    (b16_stage_and_bob_10bc_ok m d a ha hsp0 hf_le (by omega) (by omega) (by omega) hkp
      hallowMlKem hdecTerm hbobPre hbobOk hfold1 hfold2
      ⟨hr10.1, hr10.2.1, hr10.2.2.1, hr10.2.2.2.2.2.2.2.2, hsimdIF⟩
      hr10.2.2.2.1 hr10.2.2.2.2.1 hr10.2.2.2.2.2.1 hr10.2.2.2.2.2.2.1 hr10.2.2.2.2.2.2.2.1
      fun pa5 sa5 r5 hpa5 hsa5 hcore5 hx25_5 hx26_5 =>
        Reaches.mono_pre (by sep_perm)
          (hk pa5 sa5 r5 (by omega) (by omega) hcore5 hx25_5 hx26_5))

/-! ## 2. Phase 2b: `get_local_registration_id = Ok` + `promote_state` + Free KEM (`+0x1244 → +0x161c`) -/

/-- Steps `+0x1244 → +0x161c`: relocates `bobSd0` to `a.futPtr + 0x508`, runs
`get_local_registration_id = Ok(localRegId)`, writes `pm.registrationId`/`localRegId`,
promotes `bobSd1` into `SessionRecordRawOwn` (`[]`, `some bobSd1`), and frees `KemKeyPairOwn`. -/
theorem b16_phase2b_bob_and_promote_ok
    (d : Bug16MdpDeps pl ctx m F K pops sops abortPre) (a : MdpFrontArgs)
    {rb0 r5 : MachineRegs} {rem pa5 sa5 : Nat} {dqCt dqIdOwn dqFs : Dfrac}
    {entries : FsPath → Option FsEntry} {chIdOwn : DirChanges}
    {pm : PreKeySignalMessage} {kp : KyberPayload} {innerAddrs : Option (List (BitVec 8))}
    {kpkPub kpkSec : List (BitVec 8)} {bobSd0 : ProtoSessionData} {localRegId : BitVec 32}
    (ha : Bug16MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3344 ≤ rb0.sp.toNat)
    (hrem : 1184 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack + pops.callStack ≤ rem)
    (hpa5 : mallocPhysCost 16 + sops.pollPhys + pops.callPhys ≤ pa5)
    (hsa5 : mallocSlotsCost 16 + sops.pollSlots + pops.callSlots ≤ sa5)
    (hv_reg : DirValidRead entries [] chIdOwn regIdFileBytes)
    (hreg_eval : evalGetLocalRegId entries chIdOwn = some localRegId)
    (hkp : pm.kyberPayload = some kp) (hopk_none : pm.preKeyId = none)
    (hacb : pops.archiveCurrBounded none) (hprom_prev : pops.promotePrev [] none = [])
    (hcore : B16CoreRegs rb0 r5 a)
    (hx25 : r5.x25 = (rb0.sp - 0xd10#64) + 0x3a0#64) (hx26 : r5.x26 = a.futPtr + 0x3a0#64)
    (hk : ∀ pa6 sa6 (r6 : MachineRegs),
      pa5 - (mallocPhysCost 16 + sops.pollPhys + pops.callPhys) ≤ pa6 →
      sa5 - (mallocSlotsCost 16 + sops.pollSlots + pops.callSlots) ≤ sa6 →
      B16CoreRegs rb0 r6 a →
      r6.x10 = 1#64 → r6.x11 = resultOkNeg2Word → r6.x21 = 0#64 → r6.x22 = 0#64 →
      r6.x23 = a.futPtr + 0x502#64 → r6.x24 = 0#64 →
      r6.x25 = (rb0.sp - 0xd10#64) + 0x3a0#64 → r6.x26 = a.futPtr + 0x3a0#64 →
      r6.x28 = BitVec.zeroExtend 64 kp.preKeyId →
      let bobSd1 := { bobSd0 with remoteRegistrationId := pm.registrationId,
                                  localRegistrationId := localRegId }
      Reaches onExit (pl.atomAddr bug16MdpClosureAtom.id + 0x161c#64)
        (ctx ∗ regsOwn r6 ∗ StackBelow (rb0.sp - 0xd10#64) rem ∗
          SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some bobSd1) ∗
          P2bBody pl a (rb0.sp - 0xd10#64) pm.signedPreKeyId ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗
          openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa6 sa6 ∗ Frame) post) :
    Reaches onExit (pl.atomAddr bug16MdpClosureAtom.id + 0x1244#64)
      (ctx ∗ regsOwn r5 ∗ StackBelow (rb0.sp - 0xd10#64) rem ∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] none ∗
        P2aBody pl m.Block a (rb0.sp - 0xd10#64) kpkPub kpkSec bobSd0 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa5 sa5 ∗ Frame) post := by
  let spF := rb0.sp - 0xd10#64
  rcases hcore with ⟨hsp, hx19, hx20, hx29, hsimd5⟩
  have hfut_lt : a.futPtr.toNat + 0x7e8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hsp_lt : spF.toNat + 0xca0 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h410_al : (spF + 0x410#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h410_48 : (spF + 0x410#64).toNat + 48 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  dsimp only [P2aBody]
  refine b16_apply (relocHead_sessionStructure m.Block bobSd0 (spF + 0x410#64)
      (a.futPtr + 0x508#64) (by bv_omega)) (hk := ?_)
  sym_open_inv as ⟨w0, bs336, hw0_ne, hl336⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hw0_n1 : w0 + 1#64 ≠ 0#64 := fun heq => hw0_ne.1 (by dsimp only [vecNoneNicheWord]; bv_omega)
  have h336_sp : ∀ p : BitVec 64, ptsTo p .full bs336 =
      (ptsToU64 p .full (word64OfBytesLE bs336 0) ∗
        ptsToU64 (p + 8#64) .full (word64OfBytesLE (bs336.drop 8) 0) ∗
        ptsToU64 (p + 16#64) .full (word64OfBytesLE (bs336.drop 16) 0) ∗
        ptsToU64 (p + 24#64) .full (word64OfBytesLE (bs336.drop 24) 0) ∗
        ptsToU64 (p + 32#64) .full (word64OfBytesLE (bs336.drop 32) 0) ∗
        ptsToU64 (p + 40#64) .full (word64OfBytesLE (bs336.drop 40) 0) ∗
        ptsTo (p + 48#64) .full (bs336.drop 48)) := fun p => by
    rw [split_ptsTo_word64 p (n := 328) hl336, split_ptsTo_word64 (p + 8#64) (n := 320) (by simp [hl336]),
      split_ptsTo_word64 ((p + 8#64) + 8#64) (n := 312) (by simp [hl336]),
      split_ptsTo_word64 (((p + 8#64) + 8#64) + 8#64) (n := 304) (by simp [hl336]),
      split_ptsTo_word64 ((((p + 8#64) + 8#64) + 8#64) + 8#64) (n := 296) (by simp [hl336]),
      split_ptsTo_word64 (((((p + 8#64) + 8#64) + 8#64) + 8#64) + 8#64) (n := 288) (by simp [hl336])]
    simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
  have hs_sp := h336_sp (spF + 0x418#64); simp only [BitVec.add_assoc, BitVec.reduceAdd] at hs_sp
  have hpa8 := b16_join_pair (spF + 0xa8#64) (a.futPtr + 0x502#64) a.cxPtr (spF + 0xb0#64)
  sep_rw [Entails.of_eq hs_sp]
  b16_split_uninit (a.futPtr + 0x508#64), 0x160, [8, 8, 8, 8, 8, 8, 8, 288, 8]
  b16_split_uninit (a.futPtr + 0x748#64), 0xa0, [0x50, 8, 8, 0x40]
  b16_split_uninit (spF + 0xb8#64), 0x358, [8, 8, 0x348]
  b16_split_uninit (spF + 0x568#64), 0x738, [0x558, 288, 0xc0]
  sep_rw [Entails.of_eq hpa8]
  -- Window 1: b16Win11b8Atom + 0x8c..+0x124 (-> +0x09c8)
  refine reaches_pers_extract d.vt_id_reg (hk := ?_)
  dsimp only [Bug16PpiEnv]
  refine reaches_with_b16Sub b16Win11b8Atom 0x11b8 0x8c d.mdp_code d.no_veneers b16Win11b8Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode11 hven11 => ?_
  have _ := hcode11; have _ := hven11 b16Win11b8Atom.id 0xc4; have _ := hven11 b16Win11b8Atom.id 0xf4
  rw [regs_eq_of_fields r5
    { r5 with
      sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr,
      x25 := spF + 0x3a0#64, x26 := a.futPtr + 0x3a0#64, x29 := rb0.sp - 0x60#64 }
    (hsp := hsp) (h19 := hx19) (h20 := hx20) (h25 := hx25) (h26 := hx26) (h29 := hx29)]
  sym_steps; sym_branch hbrW0
  · exact False.elim (hw0_n1 (by simpa using hbrW0))
  have hmc_len : (bs336.drop 48).length = (BitVec.zeroExtend 64 (BitVec.truncate 32 288#64)).toNat := by simp [hl336]
  have _ := hmc_len
  sym_steps
  b16_call_simd (liftB16SymOk b16Win11b8Atom 0x11b8 (d.memcpy_uninit_ok .full (bs336.drop 48))),
    rb0, hsimd5, rM1, hcsM1, hsimdM1
  sym_steps
  b16_call_simd (liftB16SymOk b16Win11b8Atom 0x11b8 (d.memcpy_uninit_ok .full (bs336.drop 48))),
    rb0, hsimdM1, rM2, hcsM2, hsimdM2
  have hd_jn := (h336_sp (a.futPtr + 0x510#64)).symm; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hd_jn
  sep_rw [Entails.of_eq hd_jn]
  refine b16_apply (sepImp_mp_swap
      (ptsToU64 (a.futPtr + 0x508#64) .full w0 ∗ ptsTo (a.futPtr + 0x510#64) .full bs336)
      (SessionStructureOwn m.Block (a.futPtr + 0x508#64) .full bobSd0))
    (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x10c; sym_step; sym_bind_regs rCallLr
  have hsimdCL : SimdV10To15Eq rb0 rCallLr := simdV10To15Eq_upd hsimdM2
  refine b16_blr (rb := rCallLr) (cap := rem) (d.get_local_reg_ok a.identityStorePtr pa5 sa5) hspF_al
    (by dsimp [getLocalRegistrationIdSpec, boxed16SelfTraitSpec]; omega)
    (by dsimp only [getLocalRegistrationIdSpec, boxed16SelfTraitSpec]
        rw [pure_eq_emp ⟨rfl, by omega, by omega⟩, emp_sepConj]; sep_frame; exact Entails.rfl)
    fun rLr hcsLr => ?_
  dsimp only [getLocalRegistrationIdSpec, boxed16SelfTraitSpec]; sym_open_inv as ⟨hvt_lr⟩
  have hsimdLr : SimdV10To15Eq rb0 rLr := simdV10To15Eq_step hsimdCL hcsLr
  b16_rw_cs_x1 rCallLr hcsLr hvt_lr
  sym_steps; sym_bind_regs r9c8
  exit_b16_to ctx 0x09c8#64
  sep_rw [Entails.of_eq hs_sp.symm, Entails.of_eq hpa8.symm,
    bupd_u64 (spF + 0x410#64), bupd_pts (spF + 0x418#64) hl336, bupd_u64 (spF + 0xb8#64)]
  b16_merge_uninit (spF + 0x410#64), 344, [8, 336]
  b16_forget [bupd_raw (spF + 0xac0#64)]
  simp only [List.length_drop, hl336, Nat.reduceSub]
  b16_merge_uninit (spF + 0x568#64), 0x738, [0x558, 288, 0xc0]
  b16_split_uninit (spF + 0x410#64), 344, [48, 296]
  -- Window 2: b16Win09c8Atom (+0x09c8..+0x09e8 -> +0x0af0)
  refine reaches_with_fut_vt d.vt_get_local_reg (hk := ?_)
  b16_enter d b16Win09c8Atom b16Win09c8Atom_ok 0x9c8
  sym_steps to 0x10; sym_step; sym_bind_regs rCallLP
  have hsimdCLP : SimdV10To15Eq rb0 rCallLP := simdV10To15Eq_upd hsimdLr
  refine b16_blr (rb := rCallLP) (cap := rem)
    (d.poll_get_local_reg_ok (spF + 0x410#64) rLr.x0 a.identityStorePtr dqIdOwn dqFs entries chIdOwn
      (pa5 - mallocPhysCost 16) (sa5 - mallocSlotsCost 16))
    hspF_al (by dsimp [getLocalRegistrationIdPollSpec]; omega)
    (by dsimp only [getLocalRegistrationIdPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h410_al, h410_48, hv_reg, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl)
    fun rLP hcsLP => ?_
  dsimp only [getLocalRegistrationIdPollSpec]; sym_open_inv as ⟨paL, saL, hpaL, hsaL⟩
  rw [hreg_eval]; dsimp only [PollReadyU32ResultOwn]; sym_open_inv as ⟨tail36, _, htl36⟩
  have hsimdLP : SimdV10To15Eq rb0 rLP := simdV10To15Eq_step hsimdCLP hcsLP
  have ht36_sp : ptsTo ((spF + 0x410#64) + 12#64) .full tail36 =
      (ptsToU32 (spF + 0x41c#64) .full (word32OfBytesLE tail36 0) ∗
        ptsToU64 (spF + 0x420#64) .full (word64OfBytesLE (tail36.drop 4) 0) ∗
        ptsToU64 (spF + 0x428#64) .full (word64OfBytesLE (tail36.drop 12) 0) ∗
        ptsToU64 (spF + 0x430#64) .full (word64OfBytesLE (tail36.drop 20) 0) ∗
        ptsToU64 (spF + 0x438#64) .full (word64OfBytesLE (tail36.drop 28) 0)) := by
    rw [show (spF + 0x410#64) + 12#64 = spF + 0x41c#64 by bv_omega,
      LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1.split_ptsTo_word32 (spF + 0x41c#64) (n := 32) htl36,
      show (spF + 0x41c#64) + 4#64 = spF + 0x420#64 by bv_omega,
      split_ptsTo_word64 (spF + 0x420#64) (n := 24) (by simp [htl36]),
      show (spF + 0x420#64) + 8#64 = spF + 0x428#64 by bv_omega, List.drop_drop,
      split_ptsTo_word64 (spF + 0x428#64) (n := 16) (by simp [htl36]),
      show (spF + 0x428#64) + 8#64 = spF + 0x430#64 by bv_omega, List.drop_drop,
      split_ptsTo_word64 (spF + 0x430#64) (n := 8) (by simp [htl36]),
      show (spF + 0x430#64) + 8#64 = spF + 0x438#64 by bv_omega, List.drop_drop,
      split_ptsTo_word64 (spF + 0x438#64) (n := 0) (by simp [htl36]),
      show List.drop 8 (List.drop 28 tail36) = [] by simp [htl36], AtomSep.ptsTo_nil, sepConj_emp]
  sep_rw [Entails.of_eq ht36_sp]
  b16_rw_cs rCallLP hcsLP
  sym_steps; sym_bind_regs rAf0
  exit_b16_to ctx 0x0af0#64
  -- Window 3: b16Win0af0Atom (+0x0af0..+0x0be4 -> +0x161c)
  refine reaches_with_fut_vt d.vt_get_local_reg (hk := ?_)
  refine reaches_bupd_sub (boxedFut16Self_to_raw m.Block rLr.x0 a.identityStorePtr 1#8)
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [BoxedFutRawOwn]; sym_open_inv as ⟨hlf_ne, hlf_al, hlf_lt⟩
  b16_split_uninit spF, 0x80, [0x78, 8]
  sep_rw [bupd_u64 (spF + 0x80#64)]
  b16_merge_uninit (spF + 0x78#64), 16, [8, 8]
  b16_merge_uninit (spF + 0xb8#64), 16, [8, 8]
  b16_enter d b16Win0af0Atom b16Win0af0Atom_ok 0xaf0 [0x4c, 0x80, 0x8c, 0xc0, 0xd4]
  sym_steps to 0x30
  b16_drop_fut_and_free ctx d b16Win0af0Atom 0xaf0 0x3c#64 rPreLD spF rem hspF_al
    rb0 hsimdLP rLr.x0 16 paL saL rLF hcsLF hsimdLF
  sep_rw [Entails.of_eq (b16_split_pair (spF + 0x78#64) resultOkNeg2Word (a.futPtr + 0x3a8#64) (spF + 0x80#64)),
    Entails.of_eq (b16_split_pair (spF + 0xb8#64) (word64OfBytesLE (tail36.drop 28) 0)
      (word64OfBytesLE (tail36.drop 12) 0) (spF + 0xc0#64)),
    bupd_u64 (spF + 0x410#64), bupd_pts (spF + 0x418#64) rfl, bupd_pts (spF + 0x41c#64) rfl,
    bupd_u64 (spF + 0x420#64), bupd_u64 (spF + 0x428#64), bupd_u64 (spF + 0x430#64),
    bupd_u64 (spF + 0x438#64)]
  b16_merge_uninit (spF + 0x410#64), 344, [8, 4, 4, 8, 8, 8, 8, 296]
  refine b16_apply (b16_sessionStructure_regIds_lens m.Block (a.futPtr + 0x508#64)
      bobSd0 pm.registrationId localRegId) (hk := ?_)
  refine b16_apply (b16_pksm_pko_lens m.Block a.ctPtr dqCt pm kp innerAddrs hkp hopk_none) (hk := ?_)
  sym_open_inv as ⟨d1, kpCtPtr, hkpCt_ne⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps to 0x80
  let bobSd1 : ProtoSessionData :=
    { bobSd0 with remoteRegistrationId := pm.registrationId, localRegistrationId := localRegId }
  refine b16_apply (sepImp_mp_swap
      (ptsToU32 (a.futPtr + 0x658#64) .full pm.registrationId ∗
        ptsToU32 (a.futPtr + 0x65c#64) .full localRegId)
      (SessionStructureOwn m.Block (a.futPtr + 0x508#64) .full bobSd1))
    (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl) ?_
  refine b16_apply (reloc_sessionStructure m.Block .full bobSd1 (a.futPtr + 0x508#64)
      (spF + 0x410#64) (by bv_omega)) (hk := ?_)
  sym_open_inv as ⟨sd1Bs, hsd1_len⟩
  have hmc344 : sd1Bs.length = (BitVec.zeroExtend 64 (BitVec.truncate 32 344#64)).toNat := hsd1_len
  have _ := hmc344
  b16_call_simd (liftB16SymOk b16Win0af0Atom 0xaf0 (d.memcpy_uninit_ok .full sd1Bs)),
    rb0, hsimdLF, rM3, hcsM3, hsimdM3
  sep_rw [sepImp_mp_swap (ptsTo (spF + 0x410#64) .full sd1Bs)
    (SessionStructureOwn m.Block (spF + 0x410#64) .full bobSd1)]
  sym_steps
  have hf_e0_ne : a.futPtr + 0xe0#64 ≠ 0#64 := by bv_omega
  have hf_e0_al : (a.futPtr + 0xe0#64).toNat % 8 = 0 := by have := ha.2.2.2.2.1; bv_omega
  have _ := hf_e0_ne; have _ := hf_e0_al
  b16_call_simd (liftB16SymOk b16Win0af0Atom 0xaf0
    (d.hp.session_record_promote_state_ok (a.futPtr + 0xe0#64) (spF + 0x410#64) [] none bobSd1 paL saL)),
    rb0, hsimdM3, rPr, hcsPr, hsimdPr
  sym_open_inv as ⟨pa6, sa6, hpa6, hsa6⟩
  rw [hprom_prev]
  dsimp only [KemKeyPairOwn, RustBoxSliceOwn]
  sym_open_inv as ⟨ekPtr, dkPtr, _, hek_len, hdk_len, _, _, hek_ne, _, _, _, hdk_ne, _⟩
  simp only [hek_len, hdk_len, show ¬(1568 = 0) by decide, show ¬(3168 = 0) by decide,
    ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [bupd_pts ekPtr hek_len, bupd_pts dkPtr hdk_len]
  sym_steps
  b16_call_simd (liftB16SymOk b16Win0af0Atom 0xaf0 (d.dealloc_ok ekPtr 1568 pa6 sa6)),
    rb0, hsimdPr, rFE, hcsFE, hsimdFE
  sym_steps
  b16_call_simd (liftB16SymOk b16Win0af0Atom 0xaf0 (d.dealloc_ok dkPtr 3168 pa6 sa6)),
    rb0, hsimdFE, rFD, hcsFD, hsimdFD
  sym_steps; sym_bind_regs r6
  exit_b16_to ctx 0x161c#64
  sep_rw [sepImp_mp_swap
    (ptsTo (a.ctPtr + 0x78#64) dqCt (leBytes32 0#32 ++ leBytes32 d1) ∗
      ptsToU64 (a.ctPtr + 0x90#64) dqCt kpCtPtr ∗ ptsToU32 (a.ctPtr + 0xa0#64) dqCt kp.preKeyId ∗
      ptsToU32 (a.ctPtr + 0xe8#64) dqCt pm.registrationId ∗
      ptsToU32 (a.ctPtr + 0xec#64) dqCt pm.signedPreKeyId)
    (PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs)]
  sep_rw [bupd_pts (a.futPtr + 0x508#64) hsd1_len, bupd_u64 (a.futPtr + 0x660#64),
    bupd_u64 (a.futPtr + 0x728#64), bupd_u64 (a.futPtr + 0x730#64),
    bupd_u64 (a.futPtr + 0x738#64), bupd_u64 (a.futPtr + 0x740#64),
    bupd_u64 (a.futPtr + 0x798#64), bupd_u64 (a.futPtr + 0x7a0#64),
    bupd_u64 (spF + 0x78#64), bupd_u64 (spF + 0xb8#64)]
  b16_merge_uninit (a.futPtr + 0x508#64), 0x2e0, [344, 8, 0xc0, 8, 8, 8, 8, 0x50, 8, 8, 0x40]
  b16_merge_uninit spF, 0x80, [0x78, 8]
  b16_merge_uninit (spF + 0xc8#64), 0xbd8, [0x348, 344, 0x738]
  have hx10_eq : r6.x10 = 1#64 := by dsimp only [r6]; simp [hkpCt_ne]
  exact Reaches.mono_pre (by dsimp only [P2bBody, Bug16PpiEnv, spF, bobSd1]; sep_perm)
    (hk pa6 sa6 r6 (by omega) (by omega) ⟨rfl, rfl, rfl, rfl, simdV10To15Eq_upd hsimdFD⟩
      hx10_eq rfl rfl rfl rfl rfl rfl rfl rfl)

/-! ## 3. Phase 2c: Drop `process_prekey_impl` + Eager `Bug16` `store_session` (`+0x161c → +0x1784`) -/

/-- Steps `+0x161c → +0x1784`: drops `process_prekey_impl`, packs `pko20`, and executes
**`Bug16`'s inserted premature `store_session`** (`d.bug16_poll_store_session_ok`), which
mutates `DirOwn ... [] ↦ DirOwn ... [(addrTxt, serBytes)]` AND **commits `dirtyEntries`
to `fsEntries .full` before message decryption**! -/
theorem b16_phase2c_drop_ppi_and_store_session_ok
    (d : Bug16MdpDeps pl ctx m F K pops sops abortPre) (a : MdpFrontArgs)
    {rb0 r6 : MachineRegs} {rem pa6 sa6 : Nat} {dqR : Dfrac}
    {entries : FsPath → Option FsEntry} {rName : List (BitVec 8)} {rDev : BitVec 8}
    {bobSd1 : ProtoSessionData} {serBytes : List (BitVec 8)} {kpkId spkId : BitVec 32}
    (ha : Bug16MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3344 ≤ rb0.sp.toNat)
    (hrem : 48 + m.mallocStackNeed + m.freeStackNeed + bug16StoreSessionStackNeed m ≤ rem)
    (hpa6 : mallocPhysCost 32 + bug16StoreSessionPhys sops.sessPollPhys ≤ pa6)
    (hsa6 : mallocSlotsCost 32 + bug16StoreSessionSlots sops.sessPollSlots ≤ sa6)
    (hrn_len : rName.length ≤ 8180)
    (hsess_bnd : sops.sessSerBounded [] (some bobSd1))
    (hsess_enc : sops.sessEnc [] (some bobSd1) = some serBytes)
    (hwrite_pre : Bug16WritePre entries sessionsDirBytes (addressTextBytes rName rDev) serBytes)
    (hcst8_ro : ctx ⊢ ptsTo (pl.atomAddr cst8Atom.id) .discarded sessionsDirBytes)
    (hcst8_bnd : (pl.atomAddr cst8Atom.id).toNat + sessionsDirBytes.length ≤ 2 ^ 64)
    (hcore : B16CoreRegs rb0 r6 a)
    (hx10 : r6.x10 = 1#64) (hx11 : r6.x11 = resultOkNeg2Word)
    (hx21 : r6.x21 = 0#64) (hx22 : r6.x22 = 0#64) (hx23 : r6.x23 = a.futPtr + 0x502#64)
    (hx24 : r6.x24 = 0#64) (hx25 : r6.x25 = (rb0.sp - 0xd10#64) + 0x3a0#64)
    (hx26 : r6.x26 = a.futPtr + 0x3a0#64) (hx28 : r6.x28 = BitVec.zeroExtend 64 kpkId)
    (hk : ∀ pa7 sa7 (r7 : MachineRegs),
      pa6 - (mallocPhysCost 32 + bug16StoreSessionPhys sops.sessPollPhys) ≤ pa7 →
      sa6 - (mallocSlotsCost 32 + bug16StoreSessionSlots sops.sessPollSlots) ≤ sa7 →
      B16CoreRegs rb0 r7 a →
      r7.x25 = (rb0.sp - 0xd10#64) + 0x3a0#64 → r7.x27 = a.cxPtr →
      r7.x28 = (rb0.sp - 0xd10#64) + 0x210#64 →
      let addrTxt := addressTextBytes rName rDev
      let dirtyEntries := bug16WriteEntries entries sessionsDirBytes addrTxt serBytes
      Reaches onExit (pl.atomAddr bug16MdpClosureAtom.id + 0x1784#64)
        (ctx ∗ regsOwn r7 ∗ StackBelow (rb0.sp - 0xd10#64) rem ∗
          P2cState pl m.Block a (rb0.sp - 0xd10#64) bobSd1 ∗
          CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
          DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full [(addrTxt, serBytes)] ∗
          openatCap ∗ fsEntries .full dirtyEntries ∗ m.Heap pa7 sa7 ∗ Frame) post) :
    Reaches onExit (pl.atomAddr bug16MdpClosureAtom.id + 0x161c#64)
      (ctx ∗ regsOwn r6 ∗ StackBelow (rb0.sp - 0xd10#64) rem ∗
        MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some bobSd1) ∗
        ptsToUninit (a.futPtr + 0x250#64) 0x88 ∗
        ptsToUninit (a.futPtr + 0x3a8#64) 0x60 ∗
        ptsToU8 (a.futPtr + 0x502#64) .full 0#8 ∗ ptsToUninit (a.futPtr + 0x503#64) 5 ∗
        P2bBody pl a (rb0.sp - 0xd10#64) spkId ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
        DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full [] ∗
        openatCap ∗ fsEntries .full entries ∗ m.Heap pa6 sa6 ∗ Frame) post := by
  let spF := rb0.sp - 0xd10#64
  rcases hcore with ⟨hsp, hx19, hx20, hx29, hsimd6⟩
  have hfut_lt : a.futPtr.toNat + 0x7e8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hsp_lt : spF.toNat + 0xca0 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h410_48 : (spF + 0x410#64).toNat + 48 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  dsimp only [P2bBody, Bug16PpiEnv, MdpArgsBlock]
  have harg88 := b16_join_pair (a.futPtr + 0x88#64) a.sessionStorePtr
    (pl.atomAddr sessionStoreVtAtom.id) (a.futPtr + 0x90#64)
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  b16_split_uninit (a.futPtr + 0x250#64), 0x88, [8, 8, 8, 4, 4, 8, 8, 8, 8, 0x18, 16, 4, 0x1c]
  b16_split_uninit (a.futPtr + 0x2d8#64), 0x68, [8, 8, 0x58]
  b16_split_uninit (spF + 0xc8#64), 0xbd8, [0x188, 32, 4, 0x19c, 48, 0x860]
  sep_rw [Entails.of_eq harg88]
  refine reaches_pers_extract d.vt_sess_store (hk := ?_)
  refine reaches_pers_extract hcst8_ro (hk := ?_)
  refine reaches_with_fut_vt d.vt_store_session (hk := ?_)
  refine b16_apply (cliAddressOwn_split m.Block a.remoteAddrPtr dqR rName rDev) (hk := ?_)
  sym_open_inv as ⟨pad7R, hpad7R⟩
  -- Window: b16Win161cAtom (+0x161c..+0x1784)
  b16_enter d b16Win161cAtom b16Win161cAtom_ok 0x161c [0x44, 0x15c]
  rw [regs_eq_of_fields r6
    { r6 with
      sp := spF, x10 := 1#64, x11 := resultOkNeg2Word, x19 := a.futPtr, x20 := a.pollSretPtr,
      x21 := 0#64, x22 := 0#64, x23 := a.futPtr + 0x502#64, x24 := 0#64,
      x25 := spF + 0x3a0#64, x26 := a.futPtr + 0x3a0#64, x28 := BitVec.zeroExtend 64 kpkId,
      x29 := rb0.sp - 0x60#64 }
    (hsp := hsp) (h10 := hx10) (h11 := hx11) (h19 := hx19) (h20 := hx20) (h21 := hx21)
    (h22 := hx22) (h23 := hx23) (h24 := hx24) (h25 := hx25) (h26 := hx26) (h28 := hx28) (h29 := hx29)]
  sym_steps
  rw [show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)) = 1#8 by decide]
  b16_call_simd (liftB16AtomOk b16Win161cAtom 0x161c (d.drop_ppi_noop_ok (a.futPtr + 0x3a8#64) .full 1#8)),
    rb0, hsimd6, rDp, hcsDp, hsimdDp
  sym_steps to 0xb8
  refine reaches_join_u64_pair (a.futPtr + 0x258#64) _ _
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  sym_steps to 0xdc; sym_step; sym_bind_regs rCallSt
  have hsimdCSt : SimdV10To15Eq rb0 rCallSt := simdV10To15Eq_upd hsimdDp
  refine b16_blr (rb := rCallSt) (cap := rem)
    (d.store_session_ok a.sessionStorePtr a.remoteAddrPtr (a.futPtr + 0xe0#64) pa6 sa6) hspF_al
    (by dsimp [storeSessionSpec, boxed32Ptr3TraitSpec]; omega)
    (by dsimp only [storeSessionSpec, boxed32Ptr3TraitSpec]
        rw [pure_eq_emp ⟨rfl, rfl, rfl, by omega, by omega⟩, emp_sepConj]; sep_frame; exact Entails.rfl)
    fun rSt hcsSt => ?_
  dsimp only [storeSessionSpec, boxed32Ptr3TraitSpec]; sym_open_inv as ⟨hvt_st⟩
  have hsimdSt : SimdV10To15Eq rb0 rSt := simdV10To15Eq_step hsimdCSt hcsSt
  b16_rw_cs_x1 rCallSt hcsSt hvt_st
  sym_steps to 0xfc; sym_step; sym_bind_regs rCallSP
  have hsimdCSP : SimdV10To15Eq rb0 rCallSP := simdV10To15Eq_upd hsimdSt
  have hfut32_eq : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.BoxedFuture32Ptr3Own =
      LibsignalBinary.Proofs.Cli.StoresDefs.BoxedFuture32Ptr3Own := rfl
  have href_eq : LibsignalBinary.Proofs.Cli.ExtDepsTypes.CliAddressRef =
      LibsignalBinary.Proofs.Cli.ParseDefs.CliAddressRef := rfl
  refine b16_blr (rb := rCallSP) (cap := rem)
    (d.bug16_poll_store_session_ok (spF + 0x410#64) rSt.x0 a.sessionStorePtr
      (pl.atomAddr cst8Atom.id) a.remoteAddrPtr (a.futPtr + 0xe0#64)
      .discarded dqR .full entries sessionsDirBytes rName rDev [] (some bobSd1) serBytes
      (pa6 - mallocPhysCost 32) (sa6 - mallocSlotsCost 32))
    hspF_al (by dsimp [bug16StoreSessionPollSpec]; omega)
    (by dsimp only [bug16StoreSessionPollSpec]
        rw [← LibsignalBinary.Proofs.Cli.MainBridge1.ext_addressTextBytes_eq,
          ← b16_ext_dirOwn_eq, ← href_eq, ← hfut32_eq, show sessionsDirBytes.length = 8 from rfl]
        rw [pure_eq_emp ⟨rfl, rfl, h410_48, hcst8_bnd, hrn_len, hsess_bnd, hsess_enc,
          hwrite_pre, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl)
    fun rSP hcsSP => ?_
  dsimp only [bug16StoreSessionPollSpec]
  rw [← LibsignalBinary.Proofs.Cli.MainBridge1.ext_addressTextBytes_eq,
    ← b16_ext_dirOwn_eq, ← href_eq, ← hfut32_eq, show sessionsDirBytes.length = 8 from rfl]
  have hsimdSP : SimdV10To15Eq rb0 rSP := simdV10To15Eq_step hsimdCSP hcsSP
  simp only [PollReadyUnitResultOwn, ↓reduceIte]; sym_open_inv as ⟨tail40, _, htl40⟩
  have ht40_sp := split_tail40_for_exit ((spF + 0x410#64) + 8#64) htl40
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at ht40_sp
  sep_rw [Entails.of_eq ht40_sp]
  refine reaches_bupd_sub
    (boxedFut32Ptr3_to_raw m.Block rSt.x0 a.sessionStorePtr a.remoteAddrPtr (a.futPtr + 0xe0#64) 1#8)
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [BoxedFutRawOwn]; sym_open_inv as ⟨hsf_ne, hsf_al, hsf_lt⟩
  b16_rw_cs rCallSP hcsSP
  sym_steps to 0x140
  b16_drop_fut_and_free ctx d b16Win161cAtom 0x161c 0x14c#64 rPreSD spF rem hspF_al
    rb0 hsimdSP rSt.x0 32
    (pa6 - mallocPhysCost 32 - bug16StoreSessionPhys sops.sessPollPhys)
    (sa6 - mallocSlotsCost 32 - bug16StoreSessionSlots sops.sessPollSlots)
    rSF hcsSF hsimdSF
  sym_steps; sym_bind_regs r7
  exit_b16_to ctx 0x1784#64
  sep_rw [sepImp_mp_swap
    (CliAddressRef m.Block a.remoteAddrPtr dqR rName rDev ∗ ptsTo (a.remoteAddrPtr + 25#64) dqR pad7R)
    (CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev)]
  sep_rw [Entails.of_eq harg88.symm, Entails.of_eq ht40_sp.symm,
    bupd_u64 (a.futPtr + 0x250#64), bupd_pts (a.futPtr + 0x258#64) rfl,
    bupd_pts (a.futPtr + 0x268#64) rfl, bupd_pts (a.futPtr + 0x26c#64) rfl,
    bupd_u64 (a.futPtr + 0x270#64), bupd_u64 (a.futPtr + 0x278#64),
    bupd_u64 (a.futPtr + 0x280#64), bupd_u64 (a.futPtr + 0x288#64),
    bupd_pts (a.futPtr + 0x2a8#64) rfl, bupd_pts (a.futPtr + 0x2b8#64) rfl,
    bupd_u64 (a.futPtr + 0x2d8#64), bupd_u64 (a.futPtr + 0x2e0#64),
    bupd_u64 (a.futPtr + 0x340#64), bupd_u64 (a.futPtr + 0x398#64),
    bupd_u8 (a.futPtr + 0x3a0#64), bupd_u64 (a.futPtr + 0x408#64),
    bupd_u64 (a.futPtr + 0x410#64), bupd_u64 (a.futPtr + 0x418#64),
    bupd_u64 (a.futPtr + 0x420#64), bupd_u64 (a.futPtr + 0x428#64),
    bupd_u64 (a.futPtr + 0x430#64), bupd_u64 (a.futPtr + 0x478#64),
    bupd_u64 (a.futPtr + 0x480#64), bupd_u64 (a.futPtr + 0x488#64),
    bupd_u64 (a.futPtr + 0x490#64), bupd_u64 (a.futPtr + 0x498#64),
    bupd_u8 (a.futPtr + 0x501#64), bupd_u8 (a.futPtr + 0x502#64)]
  b16_merge_uninit (a.futPtr + 0x250#64), 0x598,
    [8, 16, 4, 4, 8, 8, 8, 8, 0x18, 16, 4, 0x1c, 8, 8, 0x58, 8, 0x50, 8, 1, 7, 0x60, 8, 8, 8, 8, 8, 8, 0x40, 8, 8, 8, 8, 8, 0x61, 1, 1, 5, 0x2e0]
  b16_forget [bupd_u64 (spF + 0x80#64), bupd_u64 (spF + 0xa0#64),
    bupd_u64 (spF + 0xa8#64), bupd_u64 (spF + 0xb0#64), bupd_u64 (spF + 0xc0#64),
    bupd_raw (spF + 0x250#64), bupd_pts (spF + 0x270#64) rfl,
    bupd_u64 (spF + 0x410#64), bupd_pts (spF + 0x418#64) htl40]
  b16_merge_uninit (spF + 0x410#64), 48, [8, 40]
  b16_merge_uninit (spF + 0xc8#64), 0xbd8, [0x188, 32, 4, 0x19c, 48, 0x860]
  b16_merge_uninit spF, 0xca0, [0x80, 8, 0x18, 8, 8, 8, 8, 8, 0xbd8]
  exact Reaches.mono_pre (by dsimp only [P2cState, MdpArgsBlock, spF]; sep_perm)
    (hk (pa6 - mallocPhysCost 32 - bug16StoreSessionPhys sops.sessPollPhys)
      (sa6 - mallocSlotsCost 32 - bug16StoreSessionSlots sops.sessPollSlots) r7
      (by omega) (by omega) ⟨rfl, rfl, rfl, rfl, simdV10To15Eq_upd hsimdSF⟩ rfl rfl rfl)

end Phase2

end BugInjection.Proofs.Computational.Bug16.DecryptPrekey2
