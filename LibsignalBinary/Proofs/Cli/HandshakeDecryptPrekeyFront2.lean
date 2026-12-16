/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2f -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.Spec
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Cli.HrmSpecs
import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol2
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
import LibsignalBinary.Proofs.Cli.HandshakeBase
import LibsignalBinary.Proofs.Cli.HandshakeDrops3
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2a
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2b
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2c
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2d
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2e
/-! # `message_decrypt_prekey` Stage A Part 2 (`Cli.HandshakeDecryptPrekeyFront2`)
Proves `get_local_registration_id` polling, `SessionRecord::promote_state`, and `+0x0830 -> +0x16b4` / `+0x3558`
Stage-A composition in [LibsignalBinary](../../../README.md). -/
set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2
open Arm64
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved AbiCallOk StackBelow Reaches emp regsOwn ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit fdCredit fsEntries emp_sepConj sepConj_emp sepConj_assoc sepConj_mono_right sepConj_elim_right sepExists_elim sepExists_intro sepExists_mono pure_sepConj_elim_left pure_sepConj_intro_left sepImp_intro ptsTo_append)
open AtomSep.ObjLink (CodeAtom CodeAtomLoaded LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.RustStd (rustDeallocSym)
open CryptoGames.MLKEM (Kyber1024DecapsTerminates)
open CryptoGames.LibsignalSession (ShaCompress PublicKey IdentityKey KeyPair)
open CryptoGames.LibsignalSessionApi (KyberPayload PreKeySignalMessage)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Generated.Cli (lanon_003f00a79e91920624d59726495b7b90_46Atom lanon_003f00a79e91920624d59726495b7b90_47Atom lanon_003f00a79e91920624d59726495b7b90_48Atom lanon_003f00a79e91920624d59726495b7b90_49Atom)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Protocol.DefsLayout (resultOkNeg2Word RustBoxSliceOwn PublicKeyAt IdentityKeyAt KeyPairAt KemKeyPairOwn ProtoSessionData SessionStructureOwn SessionRecordRawOwn SignalMessageOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.DropGlue (dropGlueSessionStructureSpec dropGlueSessionStructureSpec_frameX16 dropGlueSessionStructureSpec_frameX30)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (decimalBytes CliAddressOwn OptPreKeyIdAt OptKeyPairAt OptKyberPayloadOwn PreKeySignalMessageOwn PollReadyVecResultOwn DirOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (signedPreKeyStoreVtAtom getIdentityKeyPairFutVtAtom getLocalRegistrationIdFutVtAtom noopRetSpec noopRetSpec_frameX16 noopRetSpec_frameX30 DirValidRead SpkFileBounded signedPreKeysDirBytes oneTimePreKeysDirBytes oneTimeKyberDirBytes lastResortKyberDirBytes idKeyPairFileBytes regIdFileBytes evalPeerIdentity evalGetSignedPreKey evalGetPreKey evalGetKyberPreKey evalGetIdentityKeyPair evalGetLocalRegId PollReadyU32ResultOwn BoxedFuture16SelfOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (getLocalRegistrationIdPollSpec getLocalRegistrationIdPollSpec_frameX16 getLocalRegistrationIdPollSpec_frameX30)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps CliExtStoresSpqr)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (sessionRecordPromoteStateSym decodeIdentityKey curveKeyPairDecode)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (kemKeyPairOpt isSameAccountBool)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol2 (sessionRecordPromoteStateSpec sessionRecordPromoteStateSpec_frameX16 sessionRecordPromoteStateSpec_frameX30)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (checkSubCodeAtom shiftAtomPl shiftAtomAddr)
open LibsignalBinary.Proofs.Cli.HandshakeBase (handshakeDropGlueSessionStructureAtom messageDecryptPrekeyClosureAtom hrm_memcpy_uninit_ok)
open LibsignalBinary.Proofs.Cli.HandshakeDrops3 (handshake_drop_glue_session_structure_hrm_ok)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (pure_eq_emp ptsToU64_pair_eq reloc_sessionStructure reaches_forget_reloc)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 dealloc_no_refund_in_hrm_ctx reaches_merge_uninit)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (reloc_keyPair relocHead_speAny split_ptsTo_word64 reaches_blr_call)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (reaches_forget_ptsTo_len reaches_forget_u64 reaches_forget_u8)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (reaches_apply_sub)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (MdpSavedRegs SimdV10To15Eq simdV10To15Eq_step BoxedFutRawOwn boxedFut16Self_to_raw handshakeProcessPrekeyEval)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1 (MdpFrontArgs MdpFrontArgsValid MdpArgsBlock MdpPpiEnv MdpErr3558Pre regs_eq_of_fields simdV10To15Eq_upd sepImp_mp_swap reaches_bupd_sub reaches_with_fut_vt liftMdpSymOk liftMdpAtomOk reaches_with_mdpSub exit_mdpSub neg2_add2_ne_zero neg3_add3_ne_zero leBytes32_word32_exact split_ptsTo_word32 ptsToU32_pair_u64 split_tail40_words5 split_uninit)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2a (MdpPko20Match MdpStageBEntryPre word32_append_left pair32_word64_bytes pko20_words reaches_forget_u32 mdp_ppi_ok_at_1600 mdp_front_promote_matching)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2b (zext64_trunc32 rustBoxSlice_ptr_lens reaches_step_sub mdp_ppi_get_spk_0ec0)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2c (mdp_ppi_get_kpk_0934)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2d (mdp_ppi_get_opk_0968)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2e (mdp_ppi_err_drop_kem_1574)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2f (mdp_ppi_id_kp_and_bob_0748)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  noopRetSpec_frameX16 noopRetSpec_frameX30
  getLocalRegistrationIdPollSpec_frameX16 getLocalRegistrationIdPollSpec_frameX30
  sessionRecordPromoteStateSpec_frameX16 sessionRecordPromoteStateSpec_frameX30
  dropGlueSessionStructureSpec_frameX16 dropGlueSessionStructureSpec_frameX30
  zext64_trunc32

macro "exit_mdp2_to " c:term:max targetOff:term : tactic =>
  `(tactic| (apply exit_mdpSub $c $targetOff; on_goal 1 => (dsimp only [shiftAtomPl, shiftAtomAddr]; simp only [BEq.rfl, ↓reduceIte, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceAdd]; try rfl)))

/-! ## 1. Sub-Atom Windows (`0x0994`, `0x0ac4`, `0x12b8`) & Lenses -/

@[expose] def mdpWin0994Atom : CodeAtom :=
  { id := { unit := "__mdp_front2", idx := 0x0994 }, align := 4, bytes := [ 0xf9400c29#32, 0x910fc3e8#32, 0xaa1c03e1#32, 0xd63f0120#32, 0xf941fbe8#32, 0xb1000d1f#32, 0x540008c1#32, 0x528000e8#32, 0x14000155#32 ].flatMap leBytes32, relocs := [] }
set_option maxRecDepth 200000 in
theorem mdpWin0994Atom_ok : checkSubCodeAtom messageDecryptPrekeyClosureAtom mdpWin0994Atom 0x994 = true := by decide

@[expose] def mdpWin0ac4Atom : CodeAtom :=
  { id := { unit := "__mdp_front2", idx := 0x0ac4 }, align := 4, bytes := [ 0xf9003be8#32, 0xf94203e8#32, 0xf943ca78#32, 0xf9420fe9#32, 0xb943fbf7#32, 0xb943fff6#32, 0xa908efe8#32, 0xf94207e8#32, 0xf9420bfb#32, 0xa90b57e9#32, 0xf943c675#32, 0xf9006be8#32, 0xf9400308#32, 0xb4000068#32, 0xaa1503e0#32, 0xd63f0100#32, 0xf9400701#32, 0xb4000081#32, 0xf9400b02#32, 0xaa1503e0#32, 0x94000000#32, 0xf9403be8#32, 0xb100091f#32, 0x54003cc1#32, 0xf9432a68#32, 0x910fc3e0#32, 0x9113e261#32, 0x52802b02#32, 0xb9015517#32, 0xf9423668#32, 0xf9424275#32, 0xb940e908#32, 0xb9064a68#32, 0x94000000#32, 0x910fc3e1#32, 0xaa1503e0#32, 0x94000000#32, 0xf9423668#32, 0xf9439261#32, 0xf9404909#32, 0xb940ed15#32, 0xb940a118#32, 0x294f5917#32, 0xf100013f#32, 0x1a9f07e8#32, 0xf90047e8#32, 0xb4000081#32, 0xf9438e60#32, 0x52800022#32, 0x94000000#32, 0xf9439a61#32, 0xf9006bf5#32, 0xb4000081#32, 0xf9439660#32, 0x52800022#32, 0x94000000#32, 0xf94047ea#32, 0xaa1f03fb#32, 0xaa1f03f5#32, 0x3913c67f#32, 0x9280002b#32, 0x14000292#32 ].flatMap leBytes32, relocs := [ { offset := 0x50, kind := .call26, target := .sym rustDeallocSym false, addend := 0 }, { offset := 0x84, kind := .call26, target := .sym "memcpy" false, addend := 0 }, { offset := 0x90, kind := .call26, target := .sym sessionRecordPromoteStateSym false, addend := 0 }, { offset := 0xc4, kind := .call26, target := .sym rustDeallocSym false, addend := 0 }, { offset := 0xdc, kind := .call26, target := .sym rustDeallocSym false, addend := 0 } ] }
set_option maxRecDepth 200000 in
theorem mdpWin0ac4Atom_ok : checkSubCodeAtom messageDecryptPrekeyClosureAtom mdpWin0ac4Atom 0xac4 = true := by decide

@[expose] def mdpWin12b8Atom : CodeAtom :=
  { id := { unit := "__mdp_front2", idx := 0x12b8 }, align := 4, bytes := [ 0x9113e260#32, 0x94000000#32, 0x140000ad#32 ].flatMap leBytes32, relocs := [ { offset := 0x4, kind := .call26, target := .atom handshakeDropGlueSessionStructureAtom.id 0, addend := 0 } ] }
set_option maxRecDepth 200000 in
theorem mdpWin12b8Atom_ok : checkSubCodeAtom messageDecryptPrekeyClosureAtom mdpWin12b8Atom 0x12b8 = true := by decide

@[local simp] private theorem readSlice8_leBytes32_pair (d0 d1 : BitVec 32) :
    AtomSep.Pure.readSlice (leBytes32 d0 ++ leBytes32 d1) 0 8 = leBytes32 d0 ++ leBytes32 d1 := rfl

@[local simp] private theorem word32_leBytes32_pair_0 (d0 d1 : BitVec 32) :
    word32OfBytesLE (leBytes32 d0 ++ leBytes32 d1) 0 = d0 := word32_append_left d0 (leBytes32 d1)

@[local simp] private theorem word32_leBytes32_pair_4 (d0 d1 : BitVec 32) :
    word32OfBytesLE (leBytes32 d0 ++ leBytes32 d1) 4 = d1 := by
  have hd : (leBytes32 d0 ++ leBytes32 d1).drop 4 = leBytes32 d1 := @List.drop_left _ (leBytes32 d0) (leBytes32 d1)
  have h : leBytes32 (word32OfBytesLE (leBytes32 d0 ++ leBytes32 d1) 4) = leBytes32 d1 := by
    rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by simp), hd, List.take_of_length_le (by simp)]
  simpa only [AtomSep.Pure.word32OfBytesLE_leBytes32] using congrArg (fun bs => word32OfBytesLE bs 0) h

private theorem sessionStructure_regIds_lens (block : BitVec 64 → Nat → SepProp)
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

private theorem optPreKeyId_pair_lens (ptr : BitVec 64) (dq : Dfrac) (opt : Option (BitVec 32)) :
    OptPreKeyIdAt ptr dq opt ⊢
      ∃ₛ d0 d1 : BitVec 32,
        ⌜match opt with | none => d0 = 0#32 | some id => d0 = 1#32 ∧ d1 = id⌝ ∗
        ptsTo ptr dq (leBytes32 d0 ++ leBytes32 d1) ∗
        (ptsTo ptr dq (leBytes32 d0 ++ leBytes32 d1) -∗ OptPreKeyIdAt ptr dq opt) := by
  cases opt with
  | none =>
    unfold OptPreKeyIdAt
    refine sepExists_elim fun tail4 => pure_sepConj_elim_left fun ⟨hp8, hl4⟩ => ?_
    let d1 := word32OfBytesLE tail4 0
    have ht : leBytes32 d1 = tail4 := leBytes32_word32_exact hl4
    have hm := (ptsTo_append (addr := ptr) (dq := dq) (bs1 := leBytes32 0#32) (bs2 := leBytes32 d1) (by simp)).symm
    dsimp only [ptsToU32]
    rw [← ht, show ptr + 4#64 = ptr + BitVec.ofNat 64 (leBytes32 0#32).length from rfl, hm]
    refine Entails.trans ?_ (sepExists_intro _ 0#32)
    refine Entails.trans ?_ (sepExists_intro _ d1)
    rw [pure_eq_emp rfl, emp_sepConj]
    refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) (sepConj_mono_right _ (sepImp_intro ?_))
    rw [emp_sepConj, ← hm, ht]
    refine Entails.trans ?_ (sepExists_intro _ tail4)
    rw [pure_eq_emp ⟨hp8, hl4⟩, emp_sepConj]; exact Entails.rfl
  | some id =>
    unfold OptPreKeyIdAt
    refine pure_sepConj_elim_left fun hp8 => ?_
    have hm := (ptsTo_append (addr := ptr) (dq := dq) (bs1 := leBytes32 1#32) (bs2 := leBytes32 id) (by simp)).symm
    dsimp only [ptsToU32]
    rw [show ptr + 4#64 = ptr + BitVec.ofNat 64 (leBytes32 1#32).length from rfl, hm]
    refine Entails.trans ?_ (sepExists_intro _ 1#32)
    refine Entails.trans ?_ (sepExists_intro _ id)
    rw [pure_eq_emp ⟨rfl, rfl⟩, emp_sepConj]
    refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) (sepConj_mono_right _ (sepImp_intro ?_))
    rw [emp_sepConj, ← hm, pure_eq_emp hp8, emp_sepConj]; exact Entails.rfl

private theorem sepExists_mul_elim {α : Type _} {P : α → SepProp} {R Q : SepProp}
    (h : ∀ x, P x ∗ R ⊢ Q) : (∃ₛ x, P x) ∗ R ⊢ Q :=
  Entails.trans (AtomSep.sepConj_mono_left R (sepExists_elim fun x => sepImp_intro (h x))) (AtomSep.sepImp_mp R Q)

private theorem pure_mul_elim {φ : Prop} {P R Q : SepProp} (h : φ → P ∗ R ⊢ Q) : (⌜φ⌝ ∗ P) ∗ R ⊢ Q :=
  Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left h)

private theorem pksm_pko_lens (block : BitVec 64 → Nat → SepProp) (ctPtr : BitVec 64)
    (dqCt : Dfrac) (pm : PreKeySignalMessage) (kp : KyberPayload)
    (innerAddrs : Option (List (BitVec 8))) (hkp : pm.kyberPayload = some kp) :
    PreKeySignalMessageOwn block ctPtr dqCt pm innerAddrs ⊢
      ∃ₛ (d0 d1 : BitVec 32) (kpCtPtr : BitVec 64),
        ⌜kpCtPtr ≠ 0#64 ∧
          (match pm.preKeyId with | none => d0 = 0#32 | some id => d0 = 1#32 ∧ d1 = id)⌝ ∗
        ptsTo (ctPtr + 0x78#64) dqCt (leBytes32 d0 ++ leBytes32 d1) ∗
        ptsToU64 (ctPtr + 0x90#64) dqCt kpCtPtr ∗
        ptsToU32 (ctPtr + 0xa0#64) dqCt kp.preKeyId ∗
        ptsToU32 (ctPtr + 0xe8#64) dqCt pm.registrationId ∗
        ptsToU32 (ctPtr + 0xec#64) dqCt pm.signedPreKeyId ∗
        ((ptsTo (ctPtr + 0x78#64) dqCt (leBytes32 d0 ++ leBytes32 d1) ∗
          ptsToU64 (ctPtr + 0x90#64) dqCt kpCtPtr ∗
          ptsToU32 (ctPtr + 0xa0#64) dqCt kp.preKeyId ∗
          ptsToU32 (ctPtr + 0xe8#64) dqCt pm.registrationId ∗
          ptsToU32 (ctPtr + 0xec#64) dqCt pm.signedPreKeyId) -∗
          PreKeySignalMessageOwn block ctPtr dqCt pm innerAddrs) := by
  unfold PreKeySignalMessageOwn
  refine sepExists_elim fun pad7 => pure_sepConj_elim_left fun ⟨h248, hl7⟩ => ?_
  rw [hkp]
  refine Entails.trans (by sep_frame; try exact Entails.rfl :
    _ ⊢ OptKyberPayloadOwn block (ctPtr + 0x90#64) dqCt (some kp) ∗ _) ?_
  dsimp only [OptKyberPayloadOwn]
  refine sepExists_mul_elim fun pad4 => pure_mul_elim fun ⟨h24, hl4⟩ => ?_
  sep_rw [optPreKeyId_pair_lens (ctPtr + 0x78#64) dqCt pm.preKeyId]
  refine sepExists_mul_elim fun d0 => sepExists_mul_elim fun d1 => pure_mul_elim fun hd01 => ?_
  sep_rw [rustBoxSlice_ptr_lens block (ctPtr + 0x90#64) dqCt kp.ciphertext]
  refine sepExists_mul_elim fun kpCtPtr => pure_mul_elim fun hne => ?_
  refine Entails.trans ?_ (sepExists_intro _ d0)
  refine Entails.trans ?_ (sepExists_intro _ d1)
  refine Entails.trans ?_ (sepExists_intro _ kpCtPtr)
  rw [pure_eq_emp ⟨hne, hd01⟩, emp_sepConj, show (ctPtr + 0x90#64) + 16#64 = ctPtr + 0xa0#64 by bv_omega]
  let Rest :=
    SignalMessageOwn block ctPtr dqCt pm.message innerAddrs ∗
    (ptsTo (ctPtr + 0x78#64) dqCt (leBytes32 d0 ++ leBytes32 d1) -∗ OptPreKeyIdAt (ctPtr + 0x78#64) dqCt pm.preKeyId) ∗
    RustBoxSliceOwn block (ctPtr + 0x80#64) dqCt pm.serialized ∗
    (ptsToU64 (ctPtr + 0x90#64) dqCt kpCtPtr -∗ RustBoxSliceOwn block (ctPtr + 0x90#64) dqCt kp.ciphertext) ∗
    ptsTo ((ctPtr + 0x90#64) + 20#64) dqCt pad4 ∗
    PublicKeyAt (ctPtr + 0xa8#64) dqCt pm.baseKey ∗
    IdentityKeyAt (ctPtr + 0xc8#64) dqCt pm.identityKey ∗
    ptsToU8 (ctPtr + 0xf0#64) dqCt pm.messageVersion ∗
    ptsTo (ctPtr + 0xf1#64) dqCt pad7
  refine Entails.trans (by dsimp only [Rest]; sep_perm :
      _ ⊢ ptsTo (ctPtr + 0x78#64) dqCt (leBytes32 d0 ++ leBytes32 d1) ∗
        ptsToU64 (ctPtr + 0x90#64) dqCt kpCtPtr ∗
        ptsToU32 (ctPtr + 0xa0#64) dqCt kp.preKeyId ∗
        ptsToU32 (ctPtr + 0xe8#64) dqCt pm.registrationId ∗
        ptsToU32 (ctPtr + 0xec#64) dqCt pm.signedPreKeyId ∗ Rest)
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))))))
  dsimp only [Rest]
  have hw1 := sepImp_mp_swap (ptsTo (ctPtr + 0x78#64) dqCt (leBytes32 d0 ++ leBytes32 d1))
    (OptPreKeyIdAt (ctPtr + 0x78#64) dqCt pm.preKeyId)
  have hw2 := sepImp_mp_swap (ptsToU64 (ctPtr + 0x90#64) dqCt kpCtPtr)
    (RustBoxSliceOwn block (ctPtr + 0x90#64) dqCt kp.ciphertext)
  sep_rw [hw1]; sep_rw [hw2]
  refine Entails.trans ?_ (sepExists_intro _ pad7)
  rw [pure_eq_emp ⟨h248, hl7⟩, emp_sepConj]
  have hpk_kp : (ptsToU32 (ctPtr + 0xa0#64) dqCt kp.preKeyId ∗
      ptsTo ((ctPtr + 0x90#64) + 20#64) dqCt pad4 ∗
      RustBoxSliceOwn block (ctPtr + 0x90#64) dqCt kp.ciphertext) ⊢
      ∃ₛ pad4' : List (BitVec 8),
        ⌜(ctPtr + 0x90#64).toNat + 24 ≤ 2 ^ 64 ∧ pad4'.length = 4⌝ ∗
        RustBoxSliceOwn block (ctPtr + 0x90#64) dqCt kp.ciphertext ∗
        ptsToU32 (ctPtr + 0xa0#64) dqCt kp.preKeyId ∗
        ptsTo ((ctPtr + 0x90#64) + 20#64) dqCt pad4' := by
    refine Entails.trans ?_ (sepExists_intro _ pad4)
    rw [pure_eq_emp ⟨h24, hl4⟩, emp_sepConj]; sep_perm
  sep_rw [hpk_kp]; sep_perm


private theorem split_tail36_u32_qwords4 (p : BitVec 64) {tail36 : List (BitVec 8)} (hlen : tail36.length = 36) :
    ptsTo p .full tail36 = (ptsToU32 p .full (word32OfBytesLE tail36 0) ∗ ptsToU64 (p + 4#64) .full (word64OfBytesLE (tail36.drop 4) 0) ∗ ptsToU64 (p + 12#64) .full (word64OfBytesLE (tail36.drop 12) 0) ∗ ptsToU64 (p + 20#64) .full (word64OfBytesLE (tail36.drop 20) 0) ∗ ptsToU64 (p + 28#64) .full (word64OfBytesLE (tail36.drop 28) 0)) := by
  rw [split_ptsTo_word32 p (n := 32) (by omega), split_ptsTo_word64 (p + 4#64) (n := 24) (by simp [hlen]), split_ptsTo_word64 ((p + 4#64) + 8#64) (n := 16) (by simp [hlen]), split_ptsTo_word64 (((p + 4#64) + 8#64) + 8#64) (n := 8) (by simp [hlen]), split_ptsTo_word64 ((((p + 4#64) + 8#64) + 8#64) + 8#64) (n := 0) (by simp [hlen])]
  have hnil : List.drop 8 (List.drop 8 (List.drop 8 (List.drop 8 (List.drop 4 tail36)))) = [] := by simp [hlen]
  rw [hnil, AtomSep.ptsTo_nil, sepConj_emp]; simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]

/-! ## 2. `get_local_registration_id` Poll & `SessionRecord::promote_state` (`+0x0994 -> +0x16b4` / `+0x3558`) -/

set_option maxHeartbeats 400000 in
/-- Updates `bobSd0`'s registration IDs, copies `bobSd` (`344` B) to `spF + 1008`, calls `promote_state`, drops `KemKeyPairOwn`, and bridges `+0x1600 -> +0x16b4` (`+0x0b24 -> +0x16b4`). -/
private theorem mdp_ppi_promote_and_ok_0b24 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs) {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {Frame : SepProp}
    {rb0 rb : MachineRegs} {rem pa sa : Nat} {dqCt : Dfrac} {localRegId : BitVec 32}
    {pm : PreKeySignalMessage} {kp : KyberPayload} {innerAddrs : Option (List (BitVec 8))}
    {ourSpkKp : KeyPair} {kpkPub kpkSec : List (BitVec 8)} {bobSd0 : ProtoSessionData} {curr' : Option ProtoSessionData} {post : BitVec 64 → SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) {abortPre : SepProp} (hp : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (ha : MdpFrontArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
    (hrem : 48 + m.freeStackNeed + pops.callStack ≤ rem) (hpa : pops.callPhys ≤ pa) (hsa : pops.callSlots ≤ sa) (hacb : pops.archiveCurrBounded curr') (hkp : pm.kyberPayload = some kp)
    (hsp : rb.sp = rb0.sp - 0xcf0#64) (hx19 : rb.x19 = a.futPtr) (hx20 : rb.x20 = a.pollSretPtr) (hx23 : rb.x23 = localRegId.zeroExtend 64)
    (hx25 : rb.x25 = a.futPtr + 0x4f2#64) (hx26 : rb.x26 = (rb0.sp - 0xcf0#64) + 0x380#64) (hx28 : rb.x28 = a.cxPtr) (hx29 : rb.x29 = rb0.sp - 0x60#64) (hsimd : SimdV10To15Eq rb0 rb)
    (hok : ∀ paP saP pko20 rOut,
      let bobSd : ProtoSessionData := { bobSd0 with remoteRegistrationId := pm.registrationId, localRegistrationId := localRegId }
      pa - pops.callPhys ≤ paP → sa - pops.callSlots ≤ saP → MdpPko20Match (some (kp.preKeyId, pm.signedPreKeyId)) pm.preKeyId pko20 →
      rOut.sp = rb0.sp - 0xcf0#64 → rOut.x19 = a.futPtr → rOut.x25 = a.pollSretPtr → rOut.x26 = (rb0.sp - 0xcf0#64) + 0x380#64 →
      rOut.x27 = a.remoteAddrPtr → rOut.x28 = a.cxPtr → rOut.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 rOut →
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x16b4#64) (MdpStageBEntryPre m a rb0 rOut rem paP saP dqCt pm innerAddrs (pops.promotePrev [] curr') bobSd pko20 ctx Frame) post) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x0b24#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗ ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗ SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] curr' ∗ ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗ ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗ MdpPpiEnv pl a ∗ KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗ ptsToUninit (a.futPtr + 0x3d8#64) 0x20 ∗ ptsToUninit (a.futPtr + 0x488#64) 0x69 ∗ ptsToU8 (a.futPtr + 0x4f1#64) .full 0#8 ∗ ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗ ptsToUninit (a.futPtr + 0x4f3#64) 5 ∗ SessionStructureOwn m.Block (a.futPtr + 0x4f8#64) .full bobSd0 ∗ ptsToU64 (a.futPtr + 0x650#64) .full (a.futPtr + 0x4f8#64) ∗ ptsToUninit (a.futPtr + 0x658#64) 0xc0 ∗ KemKeyPairOwn m.Block (a.futPtr + 0x718#64) .full kpkPub kpkSec ∗ ptsToUninit (a.futPtr + 0x738#64) 0xa0 ∗ PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗ ptsToUninit spF 0x88 ∗ ptsToUninit (spF + 0x88#64) 8 ∗ ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗ ptsToUninit (spF + 0x98#64) 0x18 ∗ ptsToUninit (spF + 0xb0#64) 8 ∗ ptsToUninit (spF + 0xb8#64) 0x18 ∗ ptsToUninit (spF + 0xd0#64) 8 ∗ ptsToUninit (spF + 0xd8#64) 0xba8 ∗ MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap pa sa ∗ Frame) post := by
  dsimp only [MdpPpiEnv, KemKeyPairOwn, RustBoxSliceOwn]; set spF := rb0.sp - 0xcf0#64
  let bobSd : ProtoSessionData := { bobSd0 with remoteRegistrationId := pm.registrationId, localRegistrationId := localRegId }
  have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1; have hsp_lt : spF.toNat + 0xc80 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h3f0_344 : (spF + 1008#64).toNat + 344 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hfree_rem : m.freeStackNeed ≤ rem := by omega
  have hcall_rem : pops.callStack ≤ rem := by omega
  have hd8_sp : ptsToUninit (spF + 0xd8#64) 0xba8 = (ptsToUninit (spF + 0xd8#64) 0x318 ∗ ptsToUninit (spF + 1008#64) 344 ∗ ptsToUninit (spF + 0x548#64) 0x738) := by
    rw [split_uninit (spF + 0xd8#64) 0x318 0x890 0xba8, show (spF + 0xd8#64) + 0x318#64 = spF + 1008#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd], split_uninit (spF + 1008#64) 344 0x738 0x890, show (spF + 1008#64) + 0x158#64 = spF + 0x548#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd]]
  sep_rw [Entails.of_eq hd8_sp]
  sym_open_inv as ⟨ekPtr, dkPtr, _, hek_len, hdk_len, _, _, hek_ne, _, _, _, hdk_ne, _⟩
  simp only [hek_len, hdk_len, show ¬(1568 = 0) by decide, show ¬(3168 = 0) by decide, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_forget_ptsTo_len ekPtr (bs := kpkPub) 1568 hek_len (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len dkPtr (bs := kpkSec) 3168 hdk_len (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (sessionStructure_regIds_lens m.Block (a.futPtr + 0x4f8#64) bobSd0 pm.registrationId localRegId) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (pksm_pko_lens m.Block a.ctPtr dqCt pm kp innerAddrs hkp) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨d0, d1, kpCtPtr, hne, hd01⟩
  have hpPair := pair32_word64_bytes d0 d1
  have h78_u64 : ptsTo (a.ctPtr + 120#64) dqCt (leBytes32 d0 ++ leBytes32 d1) = ptsToU64 (a.ctPtr + 120#64) dqCt (d0.zeroExtend 64 ||| (d1.zeroExtend 64 <<< 32)) :=
    congrArg (ptsTo (a.ctPtr + 120#64) dqCt) hpPair.2.2.symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_rw [Entails.of_eq h78_u64]
  refine reaches_with_mdpSub mdpWin0ac4Atom 0x0ac4 0x60 hpl hctx mdpWin0ac4Atom_ok rfl (by sep_frame; exact Entails.rfl) fun [_] hcode hven => ?_
  have _ := hcode; have hv84 := hven mdpWin0ac4Atom.id 0x84; have hv90 := hven mdpWin0ac4Atom.id 0x90; have hvc4 := hven mdpWin0ac4Atom.id 0xc4; have hvdc := hven mdpWin0ac4Atom.id 0xdc
  have _ := hv84; have _ := hv90; have _ := hvc4; have _ := hvdc
  rw [regs_eq_of_fields rb { rb with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x23 := localRegId.zeroExtend 64, x25 := a.futPtr + 0x4f2#64, x26 := spF + 0x380#64, x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 } (hsp := hsp) (h19 := hx19) (h20 := hx20) (h23 := hx23) (h25 := hx25) (h26 := hx26) (h28 := hx28) (h29 := hx29)]
  sym_steps
  refine reaches_apply_sub (sepImp_mp_swap (ptsToU32 ((a.futPtr + 0x4f8#64) + 0x150#64) .full pm.registrationId ∗ ptsToU32 ((a.futPtr + 0x4f8#64) + 0x154#64) .full localRegId) (SessionStructureOwn m.Block (a.futPtr + 0x4f8#64) .full bobSd)) (by dsimp only [ptsToU32]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (reloc_sessionStructure m.Block .full bobSd (a.futPtr + 0x4f8#64) (spF + 1008#64) h3f0_344) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨bs344, hl344⟩
  have hmc_len : bs344.length = (BitVec.zeroExtend 64 (BitVec.truncate 32 344#64)).toNat := by simp [hl344]
  have hmc_dst : (spF + 1008#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 344#64)).toNat ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hmc_src : (a.futPtr + 1272#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 344#64)).toNat ≤ 2 ^ 64 := by bv_omega
  sym_call (liftMdpSymOk mdpWin0ac4Atom 0x0ac4 (hrm_memcpy_uninit_ok .full bs344 hpl hctx))
  sym_bind_regs rMc; have hsimdMc : SimdV10To15Eq rb0 rMc := simdV10To15Eq_upd (simdV10To15Eq_step hsimd ‹CalleeSavedPreserved _ _›)
  refine reaches_apply_sub (sepImp_mp_swap (ptsTo (spF + 1008#64) .full bs344) (SessionStructureOwn m.Block (spF + 1008#64) .full bobSd)) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (a.futPtr + 0x4f8#64) (bs := bs344) 344 hl344 (by sep_frame; exact Entails.rfl) ?_
  have hrec_ne : a.futPtr + 0xe0#64 ≠ 0#64 := by bv_omega
  have hrec_al : (a.futPtr + 0xe0#64).toNat % 8 = 0 := by have := ha.2.2.2.2.1; bv_omega
  sym_steps; sym_call (liftMdpSymOk mdpWin0ac4Atom 0x0ac4 (hp.session_record_promote_state_ok (a.futPtr + 0xe0#64) (spF + 1008#64) [] curr' bobSd pa sa))
  sym_bind_regs rPr; have hsimdPr : SimdV10To15Eq rb0 rPr := simdV10To15Eq_upd (simdV10To15Eq_step hsimdMc ‹CalleeSavedPreserved _ _›)
  sym_open_inv as ⟨paP, saP, hpaP, hsaP⟩
  sym_steps; sym_call (liftMdpSymOk mdpWin0ac4Atom 0x0ac4 (dealloc_no_refund_in_hrm_ctx m ekPtr 1568 paP saP hpl hrt_ctx hm))
  sym_bind_regs rF1; have hsimdF1 : SimdV10To15Eq rb0 rF1 := simdV10To15Eq_upd (simdV10To15Eq_step hsimdPr ‹CalleeSavedPreserved _ _›)
  sym_steps; sym_call (liftMdpSymOk mdpWin0ac4Atom 0x0ac4 (dealloc_no_refund_in_hrm_ctx m dkPtr 3168 paP saP hpl hrt_ctx hm))
  sym_bind_regs rF2; have hsimdF2 : SimdV10To15Eq rb0 rF2 := simdV10To15Eq_upd (simdV10To15Eq_step hsimdF1 ‹CalleeSavedPreserved _ _›)
  sym_steps; sym_bind_regs rTo1600; exit_mdp2_to ctx 0x1600#64; sep_rw [Entails.of_eq h78_u64.symm]
  refine reaches_apply_sub (sepImp_mp_swap (ptsTo (a.ctPtr + 0x78#64) dqCt (leBytes32 d0 ++ leBytes32 d1) ∗ ptsToU64 (a.ctPtr + 0x90#64) dqCt kpCtPtr ∗ ptsToU32 (a.ctPtr + 0xa0#64) dqCt kp.preKeyId ∗ ptsToU32 (a.ctPtr + 0xe8#64) dqCt pm.registrationId ∗ ptsToU32 (a.ctPtr + 0xec#64) dqCt pm.signedPreKeyId) (PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs)) (by dsimp only [ptsToU64, ptsToU32]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_reloc (reloc_keyPair .full ourSpkKp) (a.futPtr + 0x398#64) (by bv_omega) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x398#64) 64 0x20 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u8 (a.futPtr + 0x4f1#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x488#64) 0x69 1 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u8 (a.futPtr + 0x4f2#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (a.futPtr + 0x650#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x718#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (a.futPtr + 0x720#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (a.futPtr + 0x728#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (a.futPtr + 0x730#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x4f3#64) 5 344 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x4f3#64) 349 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x4f3#64) 0x165 0xc0 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x4f3#64) 0x225 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x4f3#64) 0x22d 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x4f3#64) 0x235 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x4f3#64) 0x23d 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x4f3#64) 0x245 0xa0 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x88#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit spF 0x88 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  sep_rw [Entails.of_eq hd8_sp.symm]
  have hx10_1 : rTo1600.x10.truncate 32 = 1#32 := by dsimp only [rTo1600, rF2, rF1, rPr]; simp [hne]
  have hd0_eq : rTo1600.x23.truncate 32 = d0 := by dsimp only [rTo1600, rF2, rF1, rPr]; simp [hpPair.2.2]
  have hd1_eq : rTo1600.x22.truncate 32 = d1 := by dsimp only [rTo1600, rF2, rF1, rPr]; simp [hpPair.2.2]
  have hpko_m : MdpPko20Match (some (kp.preKeyId, pm.signedPreKeyId)) pm.preKeyId
      (leBytes32 d0 ++ (leBytes32 d1 ++ (leBytes32 1#32 ++ (leBytes32 kp.preKeyId ++ leBytes32 ((pm.signedPreKeyId.zeroExtend 64).truncate 32))))) := by
    rw [zext64_trunc32]; have hp := pko20_words d0 d1 1#32 kp.preKeyId pm.signedPreKeyId
    refine ⟨hp.1, ?_, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2⟩
    cases hpk : pm.preKeyId <;> simp only [hpk] at hd01
    · rw [hp.2.1, hd01]
    · exact ⟨hp.2.1.trans hd01.1, hp.2.2.1.trans hd01.2⟩
  exact Reaches.mono_pre (by dsimp only [MdpPpiEnv, ptsToU64, spF]; simp only [Nat.reduceAdd]; sep_perm)
    (mdp_ppi_ok_at_1600 (Frame := Frame) (rb := rTo1600) (rem := rem) (pa := paP) (sa := saP) (dqCt := dqCt) (pm := pm) (innerAddrs := innerAddrs) (prevFinal := pops.promotePrev [] curr') (sd := bobSd) (d0 := d0) (d1 := d1) (d2 := 1#32) (d3 := kp.preKeyId) (wD0 := pm.signedPreKeyId.zeroExtend 64) m a hpl hctx ha hsp0 hf_le (by omega) rfl rfl rfl rfl rfl rfl rfl rfl hd0_eq hd1_eq hx10_1 (by simp [rTo1600]) (simdV10To15Eq_upd hsimdF2)
      (fun rOut => hok paP saP _ rOut hpaP hsaP hpko_m))

set_option maxHeartbeats 400000 in
/-- Polls `get_local_registration_id` (`+0x0994`), drops `localRegFut` (`+0x0ac4`), and routes `none -> +0x3558` and `some localRegId -> +0x16b4`. -/
theorem mdp_ppi_local_reg_and_promote_0994 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs) {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortPre Frame : SepProp}
    {rb0 rb : MachineRegs} {rem pa sa : Nat} {localRegFut : BitVec 64} {dqCt dqIdOwn dqFs : Dfrac} {entries : FsPath → Option FsEntry} {chIdOwn : DirChanges}
    {pm : PreKeySignalMessage} {kp : KyberPayload} {innerAddrs : Option (List (BitVec 8))} {ourSpkKp : KeyPair} {kpkPub kpkSec : List (BitVec 8)}
    {bobSd0 : ProtoSessionData} {curr' : Option ProtoSessionData} {post : BitVec 64 → SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hp : CliExtProtocol onExit pl ctx m F K pops abortPre) (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (ha : MdpFrontArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
    (hrem : 128 + m.freeStackNeed + pops.callStack + sops.pollStack ≤ rem) (hpa : pops.callPhys + sops.pollPhys ≤ pa) (hsa : pops.callSlots + sops.pollSlots ≤ sa)
    (hacb : pops.archiveCurrBounded curr') (hkp : pm.kyberPayload = some kp) (hv_reg : DirValidRead entries [] chIdOwn regIdFileBytes)
    (hsp : rb.sp = rb0.sp - 0xcf0#64) (hx0 : rb.x0 = localRegFut) (hx1 : rb.x1 = pl.atomAddr getLocalRegistrationIdFutVtAtom.id)
    (hx19 : rb.x19 = a.futPtr) (hx20 : rb.x20 = a.pollSretPtr) (hx21 : rb.x21 = a.futPtr + 0x390#64) (hx25 : rb.x25 = a.futPtr + 0x4f2#64)
    (hx26 : rb.x26 = (rb0.sp - 0xcf0#64) + 0x380#64) (hx27 : rb.x27 = a.futPtr + 0x398#64) (hx28 : rb.x28 = a.cxPtr) (hx29 : rb.x29 = rb0.sp - 0x60#64) (hsimd : SimdV10To15Eq rb0 rb)
    (hcont_err : evalGetLocalRegId entries chIdOwn = none → ∀ paE saE w0 tail40 rErr, pa - sops.pollPhys ≤ paE → sa - sops.pollSlots ≤ saE → tail40.length = 40 → rErr.sp = rb0.sp - 0xcf0#64 → rErr.x19 = a.futPtr → rErr.x20 = a.pollSretPtr → rErr.x27 = (rb0.sp - 0xcf0#64) + 0x220#64 → rErr.x23 = w0 → rErr.x22.truncate 32 = word32OfBytesLE tail40 0 → SimdV10To15Eq rb0 rErr → Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x3558#64) (MdpErr3558Pre m a rb0 rErr rem paE saE w0 tail40 [] curr' ctx (PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗ DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗ openatCap ∗ fsEntries dqFs entries ∗ Frame)) post)
    (hok : ∀ localRegId paP saP pko20 rOut, evalGetLocalRegId entries chIdOwn = some localRegId → let bobSd : ProtoSessionData := { bobSd0 with remoteRegistrationId := pm.registrationId, localRegistrationId := localRegId }; pa - (pops.callPhys + sops.pollPhys) ≤ paP → sa - (pops.callSlots + sops.pollSlots) ≤ saP → MdpPko20Match (some (kp.preKeyId, pm.signedPreKeyId)) pm.preKeyId pko20 → rOut.sp = rb0.sp - 0xcf0#64 → rOut.x19 = a.futPtr → rOut.x25 = a.pollSretPtr → rOut.x26 = (rb0.sp - 0xcf0#64) + 0x380#64 → rOut.x27 = a.remoteAddrPtr → rOut.x28 = a.cxPtr → rOut.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 rOut → Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x16b4#64) (MdpStageBEntryPre m a rb0 rOut rem paP saP dqCt pm innerAddrs (pops.promotePrev [] curr') bobSd pko20 ctx (DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗ openatCap ∗ fsEntries dqFs entries ∗ Frame)) post) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x0994#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗ ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗ SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] curr' ∗ ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗ ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗ MdpPpiEnv pl a ∗ KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗ ptsToUninit (a.futPtr + 0x3d8#64) 0x20 ∗ ptsToUninit (a.futPtr + 0x488#64) 0x69 ∗ ptsToU8 (a.futPtr + 0x4f1#64) .full 0#8 ∗ ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗ ptsToUninit (a.futPtr + 0x4f3#64) 5 ∗ SessionStructureOwn m.Block (a.futPtr + 0x4f8#64) .full bobSd0 ∗ ptsToU64 (a.futPtr + 0x650#64) .full (a.futPtr + 0x4f8#64) ∗ ptsToUninit (a.futPtr + 0x658#64) 0xc0 ∗ KemKeyPairOwn m.Block (a.futPtr + 0x718#64) .full kpkPub kpkSec ∗ ptsToUninit (a.futPtr + 0x738#64) 0x50 ∗ ptsToU64 (a.futPtr + 0x788#64) .full localRegFut ∗ ptsToU64 (a.futPtr + 0x790#64) .full (pl.atomAddr getLocalRegistrationIdFutVtAtom.id) ∗ ptsToUninit (a.futPtr + 0x798#64) 0x40 ∗ BoxedFuture16SelfOwn m.Block localRegFut a.identityStorePtr 0#8 ∗ PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗ DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗ openatCap ∗ fsEntries dqFs entries ∗ ptsToUninit spF 0x90 ∗ ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗ ptsToUninit (spF + 0x98#64) 0x10 ∗ ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗ ptsToUninit (spF + 0xb0#64) 8 ∗ ptsToU64 (spF + 0xb8#64) .full (a.futPtr + 0x390#64) ∗ ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗ ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗ ptsToUninit (spF + 0xd0#64) 8 ∗ ptsToUninit (spF + 0xd8#64) 0xba8 ∗ MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap pa sa ∗ Frame) post := by
  dsimp only; set spF := rb0.sp - 0xcf0#64
  have hsret_48 : a.pollSretPtr.toNat + 48 ≤ 2 ^ 64 := ha.2.2.1; have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hsp_lt : spF.toNat + 0xc80 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h3f0_al : (spF + 1008#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h3f0_48 : (spF + 1008#64).toNat + 48 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have h4f8_344 : (a.futPtr + 1272#64).toNat + 344 ≤ 2 ^ 64 := by bv_omega
  have hsp_lo : ptsToUninit spF 0x90 = (ptsToUninit spF 0x70 ∗ ptsToUninit (spF + 0x70#64) 8 ∗ ptsToUninit (spF + 0x78#64) 0x10 ∗ ptsToUninit (spF + 0x88#64) 8) := by
    rw [split_uninit spF 0x70 0x20 0x90, split_uninit (spF + 0x70#64) 8 0x18 0x20, show (spF + 0x70#64) + 8#64 = spF + 0x78#64 by bv_omega, split_uninit (spF + 0x78#64) 0x10 8 0x18, show (spF + 0x78#64) + 0x10#64 = spF + 0x88#64 by bv_omega]
  have hd8_sp : ptsToUninit (spF + 0xd8#64) 0xba8 = (ptsToUninit (spF + 0xd8#64) 0x318 ∗ ptsToUninit (spF + 1008#64) 48 ∗ ptsToUninit (spF + 0x420#64) 0x860) := by
    rw [split_uninit (spF + 0xd8#64) 0x318 0x890 0xba8, show (spF + 0xd8#64) + 0x318#64 = spF + 1008#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd], split_uninit (spF + 1008#64) 48 0x860 0x890, show (spF + 1008#64) + 48#64 = spF + 0x420#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd]]
  sep_rw [Entails.of_eq hsp_lo]; sep_rw [Entails.of_eq hd8_sp]
  refine reaches_with_fut_vt hs.vt_get_local_reg (hk := ?_); dsimp only
  refine reaches_with_mdpSub mdpWin0994Atom 0x0994 0 hpl hctx mdpWin0994Atom_ok rfl (by sep_frame; exact Entails.rfl) fun [_] hcode0 _ => ?_
  have _ := hcode0
  rw [regs_eq_of_fields rb { rb with sp := spF, x0 := localRegFut, x1 := pl.atomAddr getLocalRegistrationIdFutVtAtom.id, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := a.futPtr + 0x390#64, x25 := a.futPtr + 0x4f2#64, x26 := spF + 0x380#64, x27 := a.futPtr + 0x398#64, x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 } (hsp := hsp) (h0 := hx0) (h1 := hx1) (h19 := hx19) (h20 := hx20) (h21 := hx21) (h25 := hx25) (h26 := hx26) (h27 := hx27) (h28 := hx28) (h29 := hx29)]
  sym_steps to 0x0c; sym_step; sym_bind_regs rPollL
  have hsimdPL : SimdV10To15Eq rb0 rPollL := simdV10To15Eq_upd hsimd
  refine reaches_blr_call (rb := rPollL) (cap := rem) (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin0994Atom.id 0x0994).atomAddr mdpWin0994Atom.id + 0x10#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _) (hs.poll_get_local_reg_ok (spF + 1008#64) localRegFut a.identityStorePtr dqIdOwn dqFs entries chIdOwn pa sa)) hspF_al rfl (by dsimp [getLocalRegistrationIdPollSpec]; omega)
    (by rw [show rPollL.sp = spF from rfl]; dsimp only [getLocalRegistrationIdPollSpec]; rw [pure_eq_emp ⟨rfl, rfl, h3f0_al, h3f0_48, hv_reg, by omega, by omega⟩, emp_sepConj]; sep_frame; try exact Entails.rfl) fun rL2 hcsL2 => ?_
  rw [show rPollL.sp = spF from rfl]; dsimp only [getLocalRegistrationIdPollSpec]; sym_open_inv as ⟨paL, saL, hpaL, hsaL⟩
  have hsimdL2 : SimdV10To15Eq rb0 rL2 := simdV10To15Eq_step hsimdPL hcsL2
  refine reaches_bupd_sub (boxedFut16Self_to_raw m.Block localRegFut a.identityStorePtr 1#8) (by sep_frame; exact Entails.rfl) ?_
  dsimp only [BoxedFutRawOwn]; sym_open_inv as ⟨hfut_ne, _, _⟩
  rw [regs_eq_of_fields rL2 { rL2 with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := a.futPtr + 0x390#64, x25 := a.futPtr + 0x4f2#64, x26 := spF + 0x380#64, x27 := a.futPtr + 0x398#64, x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 } (hsp := hcsL2.sp_eq) (h19 := hcsL2.x19_eq) (h20 := hcsL2.x20_eq) (h21 := hcsL2.x21_eq) (h25 := hcsL2.x25_eq) (h26 := hcsL2.x26_eq) (h27 := hcsL2.x27_eq) (h28 := hcsL2.x28_eq) (h29 := hcsL2.x29_eq)]
  refine reaches_forget_u64 (spF + 0x90#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x88#64) 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xb8#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xb0#64) 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  cases hlr : evalGetLocalRegId entries chIdOwn with
  | none =>
    dsimp only [PollReadyU32ResultOwn]
    refine reaches_apply_sub (relocHead_speAny m.Block (spF + 1008#64) a.pollSretPtr hsret_48) (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨wSpe, bs40, hwSpe, hl40⟩
    have h40_sp := split_tail40_words5 ((spF + 1008#64) + 8#64) hl40
    have h8_u32 := (ptsToU32_pair_u64 (spF + 1016#64) (word64OfBytesLE bs40 0)).symm
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h40_sp h8_u32
    sep_rw [Entails.of_eq h40_sp]; sep_rw [Entails.of_eq h8_u32]
    sym_steps; sym_branch hbr3; swap
    · exact False.elim (neg3_add3_ne_zero hwSpe.2 (by simpa using hbr3))
    · sym_bind_regs rToAc4; exit_mdp2_to ctx 0x0ac4#64
      refine reaches_with_fut_vt hs.vt_get_local_reg (hk := ?_); dsimp only
      refine reaches_with_mdpSub mdpWin0ac4Atom 0x0ac4 0 hpl hctx mdpWin0ac4Atom_ok rfl (by sep_frame; exact Entails.rfl) fun [_] hcodeA hvenA => ?_
      have _ := hcodeA; have hv50 := hvenA mdpWin0ac4Atom.id 0x50; have _ := hv50
      sym_steps to 0x34; sym_bind_regs rPreD; have hsimdPD : SimdV10To15Eq rb0 rPreD := simdV10To15Eq_upd (simdV10To15Eq_upd hsimdL2)
      refine reaches_step_sub ctx mdpWin0ac4Atom 0x0ac4 rPreD spF rem
        (pcEnd := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin0ac4Atom.id 0x0ac4).atomAddr mdpWin0ac4Atom.id + 0x40#64)
        (by sep_frame; exact Entails.rfl)
        (fun [_] => by
          sym_branch hdz
          · sym_pack_post
          · sym_steps to 0x3c; sym_step; sym_bind_regs rCD
            refine reaches_blr_call (rb := rCD) (cap := rem) (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin0ac4Atom.id 0x0ac4).atomAddr mdpWin0ac4Atom.id + 0x40#64) (AbiCallOk.mono_ctx (sepConj_elim_right _ _) hs.fut_drop_noop_ok) hspF_al rfl (by dsimp [noopRetSpec]; omega) (by rw [show rCD.sp = spF from rfl]; dsimp only [noopRetSpec]; sep_frame; exact Entails.rfl) fun rD1 _ => ?_
            rw [show rCD.sp = spF from rfl]; dsimp only [noopRetSpec]; sym_pack_post)
        fun rD hcsD => ?_
      have hsimdD : SimdV10To15Eq rb0 rD := simdV10To15Eq_step hsimdPD hcsD
      rw [regs_eq_of_fields rD { rD with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := localRegFut, x22 := ((word64OfBytesLE bs40 0 >>> 32).truncate 32).zeroExtend 64, x23 := ((word64OfBytesLE bs40 0).truncate 32).zeroExtend 64, x24 := pl.atomAddr getLocalRegistrationIdFutVtAtom.id, x25 := a.futPtr + 0x4f2#64, x26 := spF + 0x380#64, x27 := word64OfBytesLE (bs40.drop 24) 0, x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 } (hsp := hcsD.sp_eq) (h19 := hcsD.x19_eq) (h20 := hcsD.x20_eq) (h21 := hcsD.x21_eq) (h22 := hcsD.x22_eq) (h23 := hcsD.x23_eq) (h24 := hcsD.x24_eq) (h25 := hcsD.x25_eq) (h26 := hcsD.x26_eq) (h27 := hcsD.x27_eq) (h28 := hcsD.x28_eq) (h29 := hcsD.x29_eq)]
      have hfree_rem : m.freeStackNeed ≤ rem := by omega
      sym_steps; sym_call (liftMdpSymOk mdpWin0ac4Atom 0x0ac4 (dealloc_no_refund_in_hrm_ctx m localRegFut 16 paL saL hpl hrt_ctx hm))
      sym_bind_regs rF; have hcsF := ‹CalleeSavedPreserved _ _›; have hsimdF : SimdV10To15Eq rb0 rF := simdV10To15Eq_upd (simdV10To15Eq_step hsimdD hcsF)
      sym_steps; sym_branch hbr2; swap
      · exact False.elim (neg2_add2_ne_zero hwSpe.1 (by simpa using hbr2))
      · sym_bind_regs rTo12b8; exit_mdp2_to ctx 0x12b8#64
        sep_rw [Entails.of_eq h8_u32.symm]; sep_rw [Entails.of_eq h40_sp.symm]
        sep_rw [Entails.of_eq (ptsToU64_pair_eq (spF + 0x88#64) (word64OfBytesLE (bs40.drop 8) 0) (a.futPtr + 0x398#64)).symm]
        sep_rw [Entails.of_eq (ptsToU64_pair_eq (spF + 0xb0#64) (word64OfBytesLE (bs40.drop 32) 0) (a.futPtr + 0x390#64)).symm]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        refine reaches_with_mdpSub mdpWin12b8Atom 0x12b8 0 hpl hctx mdpWin12b8Atom_ok rfl (by sep_frame; exact Entails.rfl) fun [_] hcode12 hven12 => ?_
        have _ := hcode12; have hv4 := hven12 mdpWin12b8Atom.id 0x4; have _ := hv4
        have hdrop_rem : 128 + m.freeStackNeed ≤ rem := by omega
        sym_steps
        sym_call (liftMdpAtomOk mdpWin12b8Atom 0x12b8 (handshake_drop_glue_session_structure_hrm_ok m (a.futPtr + 1272#64) bobSd0 paL saL hpl hctx hrt_ctx hm))
        sym_bind_regs rDr; have hcsDr := ‹CalleeSavedPreserved _ _›; have hsimdDr : SimdV10To15Eq rb0 rDr := simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd hsimdF) hcsDr)
        sym_steps; sym_bind_regs rTo1574; exit_mdp2_to ctx 0x1574#64
        refine reaches_forget_u64 (spF + 1008#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_ptsTo_len (spF + 1016#64) (bs := bs40) 40 hl40 (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 1008#64) 8 40 (by decide) (by sep_frame; exact Entails.rfl) ?_
        sep_rw [Entails.of_eq hd8_sp.symm]
        refine reaches_forget_u64 (spF + 0xa8#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x98#64) 0x10 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_u64 (spF + 0xb8#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0xc0#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0xc8#64) _ (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit (spF + 0xb8#64) 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xb8#64) 16 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_u8 (a.futPtr + 0x4f2#64) _ (by sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_u64 (a.futPtr + 0x650#64) _ (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit (a.futPtr + 0x4f3#64) 5 344 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x4f3#64) 349 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x4f3#64) 0x165 0xc0 (by decide) (by sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_u64 (a.futPtr + 0x788#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (a.futPtr + 0x790#64) _ (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit (a.futPtr + 0x738#64) 0x50 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x738#64) 0x58 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x738#64) 0x60 0x40 (by decide) (by sep_frame; exact Entails.rfl) ?_
        exact Reaches.mono_pre (by dsimp only [PollReadyVecResultOwn, ptsToU64, spF]; simp only [Nat.reduceAdd]; sep_perm)
          (mdp_ppi_err_drop_kem_1574 (Frame := PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗ DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗ openatCap ∗ fsEntries dqFs entries ∗ Frame) (rb := rTo1574) (rem := rem) (pa := paL) (sa := saL) (w0 := wSpe) (tail40 := bs40) (prev := []) (curr := curr') (ourSpkKp := ourSpkKp) (kpkPub := kpkPub) (kpkSec := kpkSec) m a hpl hctx hrt_ctx hm hlog ha hsp0 hf_le (by omega) hwSpe hl40 rfl rfl rfl rfl rfl (zext64_trunc32 _) (zext64_trunc32 _) rfl (simdV10To15Eq_upd hsimdDr)
            (fun rErr => hcont_err hlr paL saL wSpe bs40 rErr hpaL hsaL hl40))
  | some localRegId =>
    dsimp only [PollReadyU32ResultOwn]; sym_open_inv as ⟨tail36, _, hl36⟩
    have h36_sp := split_tail36_u32_qwords4 ((spF + 1008#64) + 12#64) hl36
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h36_sp; sep_rw [Entails.of_eq h36_sp]
    sym_steps; sym_bind_regs rToAc4; exit_mdp2_to ctx 0x0ac4#64
    refine reaches_with_fut_vt hs.vt_get_local_reg (hk := ?_); dsimp only
    refine reaches_with_mdpSub mdpWin0ac4Atom 0x0ac4 0 hpl hctx mdpWin0ac4Atom_ok rfl (by sep_frame; exact Entails.rfl) fun [_] hcodeA hvenA => ?_
    have _ := hcodeA; have hv50 := hvenA mdpWin0ac4Atom.id 0x50; have _ := hv50
    sym_steps to 0x34; sym_bind_regs rPreD; have hsimdPD : SimdV10To15Eq rb0 rPreD := simdV10To15Eq_upd (simdV10To15Eq_upd hsimdL2)
    refine reaches_step_sub ctx mdpWin0ac4Atom 0x0ac4 rPreD spF rem
      (pcEnd := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin0ac4Atom.id 0x0ac4).atomAddr mdpWin0ac4Atom.id + 0x40#64)
      (by sep_frame; exact Entails.rfl)
      (fun [_] => by
        sym_branch hdz
        · sym_pack_post
        · sym_steps to 0x3c; sym_step; sym_bind_regs rCD
          refine reaches_blr_call (rb := rCD) (cap := rem) (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin0ac4Atom.id 0x0ac4).atomAddr mdpWin0ac4Atom.id + 0x40#64) (AbiCallOk.mono_ctx (sepConj_elim_right _ _) hs.fut_drop_noop_ok) hspF_al rfl (by dsimp [noopRetSpec]; omega) (by rw [show rCD.sp = spF from rfl]; dsimp only [noopRetSpec]; sep_frame; exact Entails.rfl) fun rD1 _ => ?_
          rw [show rCD.sp = spF from rfl]; dsimp only [noopRetSpec]; sym_pack_post)
      fun rD hcsD => ?_
    have hsimdD : SimdV10To15Eq rb0 rD := simdV10To15Eq_step hsimdPD hcsD
    rw [regs_eq_of_fields rD { rD with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := localRegFut, x22 := (word32OfBytesLE tail36 0).zeroExtend 64, x23 := localRegId.zeroExtend 64, x24 := pl.atomAddr getLocalRegistrationIdFutVtAtom.id, x25 := a.futPtr + 0x4f2#64, x26 := spF + 0x380#64, x27 := word64OfBytesLE (tail36.drop 20) 0, x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 } (hsp := hcsD.sp_eq) (h19 := hcsD.x19_eq) (h20 := hcsD.x20_eq) (h21 := hcsD.x21_eq) (h22 := hcsD.x22_eq) (h23 := hcsD.x23_eq) (h24 := hcsD.x24_eq) (h25 := hcsD.x25_eq) (h26 := hcsD.x26_eq) (h27 := hcsD.x27_eq) (h28 := hcsD.x28_eq) (h29 := hcsD.x29_eq)]
    have hfree_rem : m.freeStackNeed ≤ rem := by omega
    sym_steps; sym_call (liftMdpSymOk mdpWin0ac4Atom 0x0ac4 (dealloc_no_refund_in_hrm_ctx m localRegFut 16 paL saL hpl hrt_ctx hm))
    sym_bind_regs rF; have hcsF := ‹CalleeSavedPreserved _ _›; have hsimdF : SimdV10To15Eq rb0 rF := simdV10To15Eq_upd (simdV10To15Eq_step hsimdD hcsF)
    sym_steps to 0x60; sym_bind_regs rTo0b24; exit_mdp2_to ctx 0x0b24#64
    sep_rw [Entails.of_eq h36_sp.symm]
    sep_rw [Entails.of_eq (ptsToU64_pair_eq (spF + 0x88#64) (word64OfBytesLE (tail36.drop 4) 0) (a.futPtr + 0x398#64)).symm]
    sep_rw [Entails.of_eq (ptsToU64_pair_eq (spF + 0xb0#64) (word64OfBytesLE (tail36.drop 28) 0) (a.futPtr + 0x390#64)).symm]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_forget_u64 (spF + 1008#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u32 (spF + 1016#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_ptsTo_len (spF + 1020#64) (bs := tail36) 36 hl36 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 1008#64) 8 4 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 1008#64) 12 36 (by decide) (by sep_frame; exact Entails.rfl) ?_
    sep_rw [Entails.of_eq hd8_sp.symm]
    refine reaches_forget_u64 (spF + 0x70#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0x88#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 0x70 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit spF 0x78 0x10 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0xa8#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x98#64) 0x10 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0xb0#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0xb8#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0xc0#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0xc8#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0xd0#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xb8#64) 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xb8#64) 16 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0x788#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (a.futPtr + 0x790#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x738#64) 0x50 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x738#64) 0x58 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x738#64) 0x60 0x40 (by decide) (by sep_frame; exact Entails.rfl) ?_
    exact Reaches.mono_pre (by dsimp only [ptsToU64, spF]; simp only [Nat.reduceAdd]; sep_perm)
      (mdp_ppi_promote_and_ok_0b24 (Frame := DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗ openatCap ∗ fsEntries dqFs entries ∗ Frame) (rb := rTo0b24) (rem := rem) (pa := paL) (sa := saL) (dqCt := dqCt) (localRegId := localRegId) (pm := pm) (kp := kp) (innerAddrs := innerAddrs) (ourSpkKp := ourSpkKp) (kpkPub := kpkPub) (kpkSec := kpkSec) (bobSd0 := bobSd0) (curr' := curr') m a hpl hctx hrt_ctx hm hp ha hsp0 hf_le (by omega) (by omega) (by omega) hacb hkp rfl rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsimdF)
        (fun paP saP pko20 rOut hpaP hsaP hpko =>
          hok localRegId paP saP pko20 rOut hlr (by omega) (by omega) hpko))


/-! ## 3. Full `+0x0830 -> +0x16b4` / `+0x3558` `process_prekey` Composition -/

private theorem eval_at_0748 {pops : CliProtocolModelOps} {entries : FsPath → Option FsEntry}
    {pm : PreKeySignalMessage} {rName lName : List (BitVec 8)}
    {chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk : DirChanges}
    {curr curr' : Option ProtoSessionData} {peerOpt : Option IdentityKey}
    {spkRec} {ourSpkKp : KeyPair} {kp : KyberPayload}
    {kpkRec kpkPub kpkSec} {ourOpkKp : Option KeyPair}
    (heval : evalPeerIdentity entries chIdPeers rName = some peerOpt)
    (htrust : HandshakeDecryptPrekeyFront1.peerTrustedBool peerOpt pm.identityKey = true)
    (hpm : pops.promoteMatch [] curr pm.messageVersion.toNat pm.baseKey.serialize = some (false, [], curr'))
    (hver_f : (pm.messageVersion == 3#8) = false)
    (hspk : evalGetSignedPreKey entries chSpk pm.signedPreKeyId = some spkRec)
    (hspkDec : curveKeyPairDecode spkRec.publicKey spkRec.privateKey = .ok ourSpkKp)
    (hkp : pm.kyberPayload = some kp)
    (hkpk : evalGetKyberPreKey entries chKpkOt chKpkLr kp.preKeyId = some kpkRec)
    (hkpkDec : kemKeyPairOpt kpkRec.publicKey kpkRec.privateKey = some (kpkPub, kpkSec))
    (hopkRes : (pm.preKeyId = none ∧ ourOpkKp = none) ∨
      ∃ opkId opkRec kp0, pm.preKeyId = some opkId ∧
        evalGetPreKey entries chOpk opkId = some opkRec ∧
        curveKeyPairDecode opkRec.preKey.publicKey opkRec.preKey.privateKey = .ok kp0 ∧
        ourOpkKp = some kp0) :
    handshakeProcessPrekeyEval pops entries pm rName lName chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk curr =
      (match evalGetIdentityKeyPair entries chIdOwn with
       | none => none
       | some (ourIk, ourIdSk) =>
         match pops.bobEval ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey
           kpkPub kpkSec kp.ciphertext ourOpkKp
           (isSameAccountBool ourIk lName pm.identityKey rName) ourSpkKp with
         | .error _ => none
         | .ok bobSd0 =>
           match evalGetLocalRegId entries chIdOwn with
           | none => none
           | some localRegId =>
             some (pops.promotePrev [] curr',
               { bobSd0 with
                 remoteRegistrationId := pm.registrationId
                 localRegistrationId := localRegId },
               some (kp.preKeyId, pm.signedPreKeyId), pm.preKeyId)) := by
  unfold handshakeProcessPrekeyEval; rw [heval]; dsimp only
  refine Eq.trans (ite_eq_right (by revert htrust; clear heval; cases peerOpt with | none => intro _ h; cases h | some _ => intro htr h; dsimp only [HandshakeDecryptPrekeyFront1.peerTrustedBool] at htr h; rw [htr] at h; cases h)) ?_
  rw [hpm]; dsimp only; refine Eq.trans (ite_eq_right (Bool.eq_false_iff.mp hver_f)) ?_
  rw [hspk]; dsimp only; rw [hspkDec]; dsimp only; rw [hkp]; dsimp only
  rw [hkpk]; dsimp only; rw [hkpkDec]; dsimp only
  rcases hopkRes with ⟨hno, rfl⟩ | ⟨opkId, opkRec, kp0, hso, hopk, hopkD, rfl⟩
  · rw [hno]; rfl
  · rw [hso]; dsimp only; rw [hopk]; dsimp only; rw [hopkD]; rfl

set_option maxHeartbeats 400000 in
/-- Composes `promote_matching_session` (`+0x0830`), `get_signed_pre_key` (`+0x0ec0`),
`get_kyber_pre_key` (`+0x0934`), optional `get_pre_key` (`+0x0968`), `get_identity_key_pair` +
`initialize_bob_session` (`+0x0748`), and `get_local_registration_id` + `promote_state` (`+0x0994`)
against `handshakeProcessPrekeyEval` (`+0x0830 -> +0x16b4` on `some`, `+0x3558` on `none`). -/
theorem mdp_front_process_prekey_from_830 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortPre Frame : SepProp}
    {rb0 rb : MachineRegs} {rem pa sa : Nat} {wB0 wD0 : BitVec 64}
    {dqCt dqLoc dqRem dqIdOwn dqOpk dqSpk dqKpkOt dqKpkLr dqFs : Dfrac}
    {entries : FsPath → Option FsEntry}
    {chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk : DirChanges}
    {lName rName : List (BitVec 8)} {lDev rDev : BitVec 8}
    {pm : PreKeySignalMessage} {innerAddrs : Option (List (BitVec 8))}
    {peerOpt : Option IdentityKey} {curr : Option ProtoSessionData} {post : BitVec 64 → SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ m.Ctx) (hrt : RuntimeSatisfiesModule pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hp : CliExtProtocol onExit pl ctx m F K pops abortPre) (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (ha : MdpFrontArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
    (hrem : 1184 + m.mallocStackNeed + m.freeStackNeed + pops.callStack + sops.pollStack ≤ rem)
    (hpa : 6500000 + 3 * pops.callPhys + sops.spkPollPhys + sops.kpkPollPhys + 2 * sops.keyPollPhys + sops.pollPhys ≤ pa)
    (hsa : 512 + 3 * pops.callSlots + sops.spkPollSlots + sops.kpkPollSlots + 2 * sops.keyPollSlots + sops.pollSlots ≤ sa)
    (heval_peer : evalPeerIdentity entries chIdPeers rName = some peerOpt)
    (htrust : HandshakeDecryptPrekeyFront1.peerTrustedBool peerOpt pm.identityKey = true)
    (hpm_bnd : pops.promoteMatchingBounded [] curr)
    (hdom_pm : ∀ matched prev' curr',
      pops.promoteMatch [] curr pm.messageVersion.toNat pm.baseKey.serialize = some (matched, prev', curr') →
      prev' = [] ∧ (matched = true → ∃ sd, curr' = some sd) ∧ (matched = false → pops.archiveCurrBounded curr'))
    (hv_spk : DirValidRead entries signedPreKeysDirBytes chSpk (decimalBytes pm.signedPreKeyId.toNat))
    (hb_spk : SpkFileBounded entries signedPreKeysDirBytes chSpk (decimalBytes pm.signedPreKeyId.toNat))
    (hv_opk : ∀ opkId, pm.preKeyId = some opkId →
      DirValidRead entries oneTimePreKeysDirBytes chOpk (decimalBytes opkId.toNat))
    (hv_kpk : ∀ kp, pm.kyberPayload = some kp →
      DirValidRead entries oneTimeKyberDirBytes chKpkOt (decimalBytes kp.preKeyId.toNat) ∧
      SpkFileBounded entries oneTimeKyberDirBytes chKpkOt (decimalBytes kp.preKeyId.toNat) ∧
      DirValidRead entries lastResortKyberDirBytes chKpkLr (decimalBytes kp.preKeyId.toNat) ∧
      SpkFileBounded entries lastResortKyberDirBytes chKpkLr (decimalBytes kp.preKeyId.toNat))
    (hv_id : DirValidRead entries [] chIdOwn idKeyPairFileBytes)
    (hv_reg : DirValidRead entries [] chIdOwn regIdFileBytes)
    (hdec_ok : pops.allowSampleNttExcuse ∨
      ∀ kp kpkRec kpkPub kpkSec,
        pm.kyberPayload = some kp →
        evalGetKyberPreKey entries chKpkOt chKpkLr kp.preKeyId = some kpkRec →
        kemKeyPairOpt kpkRec.publicKey kpkRec.privateKey = some (kpkPub, kpkSec) →
        Kyber1024DecapsTerminates kpkSec)
    (hbobPre : ∀ ourIk ourIdSk ourSpkKp kp kpkRec kpkPub kpkSec ourOpkKp,
      evalGetIdentityKeyPair entries chIdOwn = some (ourIk, ourIdSk) →
      (∃ spkRec, evalGetSignedPreKey entries chSpk pm.signedPreKeyId = some spkRec ∧
        curveKeyPairDecode spkRec.publicKey spkRec.privateKey = .ok ourSpkKp) →
      pm.kyberPayload = some kp →
      evalGetKyberPreKey entries chKpkOt chKpkLr kp.preKeyId = some kpkRec →
      kemKeyPairOpt kpkRec.publicKey kpkRec.privateKey = some (kpkPub, kpkSec) →
      ((pm.preKeyId = none ∧ ourOpkKp = none) ∨
        ∃ opkId opkRec kp0, pm.preKeyId = some opkId ∧
          evalGetPreKey entries chOpk opkId = some opkRec ∧
          curveKeyPairDecode opkRec.preKey.publicKey opkRec.preKey.privateKey = .ok kp0 ∧
          ourOpkKp = some kp0) →
      pops.bobPre ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kp.ciphertext ourOpkKp)
    (hsp : rb.sp = rb0.sp - 0xcf0#64) (hx0 : rb.x0 = a.ctPtr + 168#64) (hx9 : rb.x9 = a.ctPtr)
    (hx19 : rb.x19 = a.futPtr) (hx20 : rb.x20 = a.pollSretPtr) (hx22 : rb.x22 = a.signedPreKeyStorePtr)
    (hx23 : rb.x23 = a.futPtr + 0xe0#64) (hx24 : rb.x24 = pl.atomAddr signedPreKeyStoreVtAtom.id)
    (hx27 : rb.x27 = a.futPtr + 0x398#64) (hx28 : rb.x28 = a.cxPtr) (hx29 : rb.x29 = rb0.sp - 0x60#64)
    (hsimd : SimdV10To15Eq rb0 rb)
    (hcont_err :
      handshakeProcessPrekeyEval pops entries pm rName lName chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk curr = none →
      ∀ prevE currE paE saE w0 tail40 rErr,
        pa - (6500000 + 3 * pops.callPhys + sops.spkPollPhys + sops.kpkPollPhys + 2 * sops.keyPollPhys + sops.pollPhys) ≤ paE →
        sa - (512 + 3 * pops.callSlots + sops.spkPollSlots + sops.kpkPollSlots + 2 * sops.keyPollSlots + sops.pollSlots) ≤ saE →
        tail40.length = 40 → rErr.sp = rb0.sp - 0xcf0#64 → rErr.x19 = a.futPtr → rErr.x20 = a.pollSretPtr →
        rErr.x27 = (rb0.sp - 0xcf0#64) + 0x220#64 → rErr.x23 = w0 →
        rErr.x22.truncate 32 = word32OfBytesLE tail40 0 → SimdV10To15Eq rb0 rErr →
        Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x3558#64)
          (MdpErr3558Pre m a rb0 rErr rem paE saE w0 tail40 prevE currE ctx
            (PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
              CliAddressOwn m.Block a.localAddrPtr dqLoc lName lDev ∗
              CliAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev ∗
              DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗
              DirOwn m.Block a.preKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 dqOpk chOpk ∗
              DirOwn m.Block a.signedPreKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗
              DirOwn m.Block a.kyberPreKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 dqKpkOt chKpkOt ∗
              DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 dqKpkLr chKpkLr ∗
              openatCap ∗ fsEntries dqFs entries ∗ Frame)) post)
    (hok :
      ∀ prevFinal sd kyberUsedOpt opkUsedOpt paOk saOk pko20 rOut,
        handshakeProcessPrekeyEval pops entries pm rName lName chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk curr =
          some (prevFinal, sd, kyberUsedOpt, opkUsedOpt) →
        MdpPko20Match kyberUsedOpt opkUsedOpt pko20 →
        pa - (6500000 + 3 * pops.callPhys + sops.spkPollPhys + sops.kpkPollPhys + 2 * sops.keyPollPhys + sops.pollPhys) ≤ paOk →
        sa - (512 + 3 * pops.callSlots + sops.spkPollSlots + sops.kpkPollSlots + 2 * sops.keyPollSlots + sops.pollSlots) ≤ saOk →
        rOut.sp = rb0.sp - 0xcf0#64 → rOut.x19 = a.futPtr → rOut.x25 = a.pollSretPtr →
        rOut.x26 = (rb0.sp - 0xcf0#64) + 0x380#64 → rOut.x27 = a.remoteAddrPtr →
        rOut.x28 = a.cxPtr → rOut.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 rOut →
        Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x16b4#64)
          (MdpStageBEntryPre m a rb0 rOut rem paOk saOk dqCt pm innerAddrs prevFinal sd pko20 ctx
            (CliAddressOwn m.Block a.localAddrPtr dqLoc lName lDev ∗
              CliAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev ∗
              DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗
              DirOwn m.Block a.preKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 dqOpk chOpk ∗
              DirOwn m.Block a.signedPreKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗
              DirOwn m.Block a.kyberPreKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 dqKpkOt chKpkOt ∗
              DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 dqKpkLr chKpkLr ∗
              openatCap ∗ fsEntries dqFs entries ∗ Frame)) post)
    (hmlkem : pops.allowMlKem := by trivial) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x0830#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗ ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗ SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] curr ∗ ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗ ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗ MdpPpiEnv pl a ∗ ptsToUninit (a.futPtr + 0x398#64) 0x60 ∗ ptsToUninit (a.futPtr + 0x488#64) 0x69 ∗ ptsToU8 (a.futPtr + 0x4f1#64) .full 0#8 ∗ ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗ ptsToUninit (a.futPtr + 0x4f3#64) 0x2e5 ∗ PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗ CliAddressOwn m.Block a.localAddrPtr dqLoc lName lDev ∗ CliAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev ∗ DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗ DirOwn m.Block a.preKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 dqOpk chOpk ∗ DirOwn m.Block a.signedPreKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗ DirOwn m.Block a.kyberPreKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 dqKpkOt chKpkOt ∗ DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 dqKpkLr chKpkLr ∗ openatCap ∗ fsEntries dqFs entries ∗ ptsToUninit spF 0xa8 ∗ ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗ ptsToU64 (spF + 0xb0#64) .full wB0 ∗ ptsToU64 (spF + 0xb8#64) .full (a.futPtr + 0x390#64) ∗ ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗ ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗ ptsToU64 (spF + 0xd0#64) .full wD0 ∗ ptsToUninit (spF + 0xd8#64) 0xba8 ∗ MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap pa sa ∗ Frame) post := by
  dsimp only; set spF := rb0.sp - 0xcf0#64
  let StoresRest := CliAddressOwn m.Block a.localAddrPtr dqLoc lName lDev ∗ CliAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev ∗ DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗ DirOwn m.Block a.preKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 dqOpk chOpk ∗ DirOwn m.Block a.signedPreKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗ DirOwn m.Block a.kyberPreKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 dqKpkOt chKpkOt ∗ DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 dqKpkLr chKpkLr ∗ openatCap ∗ fsEntries dqFs entries ∗ Frame
  refine Reaches.mono_pre (by dsimp only [StoresRest, spF]; sep_perm)
    (mdp_front_promote_matching (Frame := StoresRest) (rb := rb) (rem := rem) (pa := pa) (sa := sa) (wB0 := wB0) (wD0 := wD0) (dqCt := dqCt) (pm := pm) (innerAddrs := innerAddrs) (curr := curr) m a hpl hctx hrt_ctx hm hrt hlog hp ha hsp0 hf_le (by omega) (by omega) (by omega) hpm_bnd (fun m0 p0 c0 h => ⟨(hdom_pm m0 p0 c0 h).1, (hdom_pm m0 p0 c0 h).2.1⟩) hsp hx0 hx9 hx19 hx20 hx22 hx23 hx24 hx27 hx28 hx29 hsimd
      (fun herr prevE currE paE saE w0 tail40 rErr hpaE hsaE hl40 a1 a2 a3 a4 a5 a6 a7 => ?_)
      (fun sd remIk paOk saOk pko20 rOut hpm hremIk hikEq hpko hpaOk hsaOk a1 a2 a3 a4 a5 a6 a7 a8 => ?_)
      (fun curr' pa3 sa3 rPpi hpm hver3 hpa3 hsa3 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 hsimdPpi => ?_))
  · have hnone : handshakeProcessPrekeyEval pops entries pm rName lName chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk curr = none := by
      unfold handshakeProcessPrekeyEval; rw [heval_peer]; dsimp only
      refine Eq.trans (ite_eq_right (by revert htrust; clear heval_peer; cases peerOpt with | none => intro _ h; cases h | some _ => intro htr h; dsimp only [HandshakeDecryptPrekeyFront1.peerTrustedBool] at htr h; rw [htr] at h; cases h)) ?_
      rcases herr with h0 | ⟨curr', h1, hv3⟩ | ⟨sd, h2, hremE⟩
      · rw [h0]
      · rw [h1]; dsimp only; rw [hv3]; rfl
      · rw [h2]; dsimp only
        rcases hremE with ⟨e, he⟩ | hnoneR | ⟨remIk, hsomeR, hfalse⟩
        · rw [he]
        · rw [hnoneR]
        · rw [hsomeR]; dsimp only; rw [hfalse]; rfl
    exact Reaches.mono_pre (by dsimp only [MdpErr3558Pre, StoresRest]; sep_perm)
      (hcont_err hnone prevE currE paE saE w0 tail40 rErr (by omega) (by omega) hl40 a1 a2 a3 a4 a5 a6 a7)
  · have hsome : handshakeProcessPrekeyEval pops entries pm rName lName chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk curr = some ([], sd, none, none) := by
      unfold handshakeProcessPrekeyEval; rw [heval_peer]; dsimp only
      refine Eq.trans (ite_eq_right (by revert htrust; clear heval_peer; cases peerOpt with | none => intro _ h; cases h | some _ => intro htr h; dsimp only [HandshakeDecryptPrekeyFront1.peerTrustedBool] at htr h; rw [htr] at h; cases h)) ?_
      rw [hpm]; dsimp only; rw [hremIk]; dsimp only; rw [hikEq]; rfl
    exact Reaches.mono_pre (by dsimp only [MdpStageBEntryPre, StoresRest]; sep_perm)
      (hok [] sd none none paOk saOk pko20 rOut hsome hpko (by omega) (by omega) a1 a2 a3 a4 a5 a6 a7 a8)
  · have hver_f : (pm.messageVersion == 3#8) = false := beq_false_of_ne hver3
    refine Reaches.mono_pre (by dsimp only [StoresRest]; sep_perm)
      (mdp_ppi_get_spk_0ec0 (Frame := CliAddressOwn m.Block a.localAddrPtr dqLoc lName lDev ∗ CliAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev ∗ DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗ DirOwn m.Block a.preKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 dqOpk chOpk ∗ DirOwn m.Block a.kyberPreKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 dqKpkOt chKpkOt ∗ DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 dqKpkLr chKpkLr ∗ Frame) (rb := rPpi) (rem := rem) (pa := pa3) (sa := sa3) (wB0 := wB0) (wD0 := wD0) (dqCt := dqCt) (dqSpk := dqSpk) (dqFs := dqFs) (entries := entries) (chSpk := chSpk) (pm := pm) (innerAddrs := innerAddrs) (curr' := curr') m a hpl hctx hrt_ctx hm hrt hlog hp hs ha hsp0 hf_le (by omega) (by omega) (by omega) hv_spk hb_spk b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 hsimdPpi
        (fun herrS paE saE w0 tail40 rErr hpaE hsaE hl40 a1 a2 a3 a4 a5 a6 a7 => ?_)
        (fun spkRec ourSpkKp kp kpkFut pa4 sa4 wB0' wD0' rKpk hspk hspkDec hkp hpa4 hsa4 c1 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 hsimdKpk => ?_))
    · have hnone : handshakeProcessPrekeyEval pops entries pm rName lName chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk curr = none := by
        unfold handshakeProcessPrekeyEval; rw [heval_peer]; dsimp only
        refine Eq.trans (ite_eq_right (by revert htrust; clear heval_peer; cases peerOpt with | none => intro _ h; cases h | some _ => intro htr h; dsimp only [HandshakeDecryptPrekeyFront1.peerTrustedBool] at htr h; rw [htr] at h; cases h)) ?_
        rw [hpm]; dsimp only; refine Eq.trans (ite_eq_right (Bool.eq_false_iff.mp hver_f)) ?_
        rcases herrS with h0 | ⟨spkRec, err, h1, h2⟩ | ⟨spkRec, ourSpkKp, h1, h2, h3⟩
        · rw [h0]
        · rw [h1]; dsimp only; rw [h2]
        · rw [h1]; dsimp only; rw [h2]; dsimp only; rw [h3]
      exact Reaches.mono_pre (by dsimp only [MdpErr3558Pre]; sep_perm)
        (hcont_err hnone [] curr' paE saE w0 tail40 rErr (by omega) (by omega) hl40 a1 a2 a3 a4 a5 a6 a7)
    · obtain ⟨hv_kot, hb_kot, hv_klr, hb_klr⟩ := hv_kpk kp hkp
      have h_from_0748 : ∀ kpkRec kpkPub kpkSec ourOpkKp idKpFut paN saN wB1 wD1 rId,
          evalGetKyberPreKey entries chKpkOt chKpkLr kp.preKeyId = some kpkRec →
          kemKeyPairOpt kpkRec.publicKey kpkRec.privateKey = some (kpkPub, kpkSec) →
          ((pm.preKeyId = none ∧ ourOpkKp = none) ∨
            ∃ opkId opkRec kp0, pm.preKeyId = some opkId ∧
              evalGetPreKey entries chOpk opkId = some opkRec ∧
              curveKeyPairDecode opkRec.preKey.publicKey opkRec.preKey.privateKey = .ok kp0 ∧
              ourOpkKp = some kp0) →
          pa - (6100000 + pops.callPhys + sops.spkPollPhys + sops.kpkPollPhys + sops.keyPollPhys) ≤ paN →
          sa - (448 + pops.callSlots + sops.spkPollSlots + sops.kpkPollSlots + sops.keyPollSlots) ≤ saN →
          rId.sp = rb0.sp - 0xcf0#64 → rId.x0 = idKpFut →
          rId.x1 = pl.atomAddr getIdentityKeyPairFutVtAtom.id →
          rId.x19 = a.futPtr → rId.x20 = a.pollSretPtr → rId.x21 = a.futPtr + 0x390#64 →
          rId.x24 = a.futPtr + 0x2c8#64 → rId.x25 = a.futPtr + 0x4f2#64 →
          rId.x26 = (rb0.sp - 0xcf0#64) + 0x380#64 → rId.x27 = a.futPtr + 0x398#64 →
          rId.x28 = a.cxPtr → rId.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 rId →
          Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x0748#64)
            (ctx ∗ regsOwn rId ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
              ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
              SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] curr' ∗
              ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗ ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗
              MdpPpiEnv pl a ∗ KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗
              KemKeyPairOwn m.Block (a.futPtr + 0x3d8#64) .full kpkPub kpkSec ∗
              ptsToU64 (a.futPtr + 0x488#64) .full (a.ctPtr + 0x90#64) ∗ ptsToUninit (a.futPtr + 0x490#64) 0x20 ∗
              LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptKeyPairAt (a.futPtr + 0x4b0#64) .full ourOpkKp ∗
              ptsToU8 (a.futPtr + 0x4f1#64) .full 1#8 ∗ ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗ ptsToUninit (a.futPtr + 0x4f3#64) 5 ∗
              ptsToU64 (a.futPtr + 0x4f8#64) .full idKpFut ∗
              ptsToU64 (a.futPtr + 0x500#64) .full (pl.atomAddr LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.getIdentityKeyPairFutVtAtom.id) ∗
              ptsToUninit (a.futPtr + 0x508#64) 0x2d0 ∗ BoxedFuture16SelfOwn m.Block idKpFut a.identityStorePtr 0#8 ∗
              PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗ StoresRest ∗
              ptsToUninit spF 0x90 ∗ ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗
              ptsToUninit (spF + 0x98#64) 0x10 ∗ ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗
              ptsToU64 (spF + 0xb0#64) .full wB1 ∗ ptsToU64 (spF + 0xb8#64) .full (a.futPtr + 0x390#64) ∗
              ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗ ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗
              ptsToU64 (spF + 0xd0#64) .full wD1 ∗ ptsToUninit (spF + 0xd8#64) 0xba8 ∗
              MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap paN saN) post := by
        intro kpkRec kpkPub kpkSec ourOpkKp idKpFut paN saN wB1 wD1 rId hkpk hkpkDec hopkRes hpaN hsaN d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 hsimdId
        have heval748 := eval_at_0748 (lName := lName) (chIdOwn := chIdOwn) heval_peer htrust hpm hver_f hspk hspkDec hkp hkpk hkpkDec hopkRes
        refine Reaches.mono_pre (by dsimp only [StoresRest]; sep_perm)
          (mdp_ppi_id_kp_and_bob_0748 (Frame := DirOwn m.Block a.preKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 dqOpk chOpk ∗ DirOwn m.Block a.signedPreKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗ DirOwn m.Block a.kyberPreKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 dqKpkOt chKpkOt ∗ DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 dqKpkLr chKpkLr ∗ Frame) (rb := rId) (rem := rem) (pa := paN) (sa := saN) (idKpFut := idKpFut) (wB0 := wB1) (wD0 := wD1) (dqCt := dqCt) (dqLoc := dqLoc) (dqRem := dqRem) (dqIdOwn := dqIdOwn) (dqFs := dqFs) (entries := entries) (chIdOwn := chIdOwn) (lName := lName) (rName := rName) (lDev := lDev) (rDev := rDev) (pm := pm) (kp := kp) (innerAddrs := innerAddrs) (ourSpkKp := ourSpkKp) (ourOpkKp := ourOpkKp) (kpkPub := kpkPub) (kpkSec := kpkSec) (curr' := curr') m a hpl hctx hrt_ctx hm hlog hp hs ha hsp0 hf_le (by omega) (by omega) (by omega) hkp (hdec_ok.imp_right fun h => h kp kpkRec kpkPub kpkSec hkp hkpk hkpkDec) (fun ourIk ourIdSk hid => hbobPre ourIk ourIdSk ourSpkKp kp kpkRec kpkPub kpkSec ourOpkKp hid ⟨spkRec, hspk, hspkDec⟩ hkp hkpk hkpkDec hopkRes) hv_id d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 hsimdId
            (fun herrI paE saE w0 tail40 rErr hpaE hsaE hl40 a1 a2 a3 a4 a5 a6 a7 => ?_)
            (fun ourIk ourIdSk bobSd0 localRegFut paL saL rLr hid hbob hpaL hsaL e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 hsimdLr => ?_)
            hmlkem)
        · have hnone : handshakeProcessPrekeyEval pops entries pm rName lName chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk curr = none := by
            rw [heval748]; rcases herrI with h0 | ⟨ourIk, ourIdSk, err, h1, h2⟩
            · rw [h0]
            · rw [h1]; dsimp only; rw [h2]
          exact Reaches.mono_pre (by dsimp only [MdpErr3558Pre]; sep_perm)
            (hcont_err hnone [] curr' paE saE w0 tail40 rErr (by omega) (by omega) hl40 a1 a2 a3 a4 a5 a6 a7)
        · refine Reaches.mono_pre (by sep_perm)
            (mdp_ppi_local_reg_and_promote_0994 (Frame := CliAddressOwn m.Block a.localAddrPtr dqLoc lName lDev ∗ CliAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev ∗ DirOwn m.Block a.preKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 dqOpk chOpk ∗ DirOwn m.Block a.signedPreKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗ DirOwn m.Block a.kyberPreKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 dqKpkOt chKpkOt ∗ DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 dqKpkLr chKpkLr ∗ Frame) (rb := rLr) (rem := rem) (pa := paL) (sa := saL) (localRegFut := localRegFut) (dqCt := dqCt) (dqIdOwn := dqIdOwn) (dqFs := dqFs) (entries := entries) (chIdOwn := chIdOwn) (pm := pm) (kp := kp) (innerAddrs := innerAddrs) (ourSpkKp := ourSpkKp) (kpkPub := kpkPub) (kpkSec := kpkSec) (bobSd0 := bobSd0) (curr' := curr') m a hpl hctx hrt_ctx hm hlog hp hs ha hsp0 hf_le (by omega) (by omega) (by omega) ((hdom_pm false [] curr' hpm).2.2 rfl) hkp hv_reg e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 hsimdLr
              (fun hlr paE saE w0 tail40 rErr hpaE hsaE hl40 a1 a2 a3 a4 a5 a6 a7 => ?_)
              (fun localRegId paP saP pko20 rOut hlr hpaP hsaP hpko f1 f2 f3 f4 f5 f6 f7 f8 => ?_))
          · have hnone : handshakeProcessPrekeyEval pops entries pm rName lName chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk curr = none := by
              rw [heval748, hid]; dsimp only; rw [hbob]; dsimp only; rw [hlr]
            exact Reaches.mono_pre (by dsimp only [MdpErr3558Pre]; sep_perm)
              (hcont_err hnone [] curr' paE saE w0 tail40 rErr (by omega) (by omega) hl40 a1 a2 a3 a4 a5 a6 a7)
          · have hsome : handshakeProcessPrekeyEval pops entries pm rName lName chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk curr =
                some (pops.promotePrev [] curr', { bobSd0 with remoteRegistrationId := pm.registrationId, localRegistrationId := localRegId }, some (kp.preKeyId, pm.signedPreKeyId), pm.preKeyId) := by
              rw [heval748, hid]; dsimp only; rw [hbob]; dsimp only; rw [hlr]
            exact Reaches.mono_pre (by dsimp only [MdpStageBEntryPre]; sep_perm)
              (hok _ _ _ _ paP saP pko20 rOut hsome hpko (by omega) (by omega) f1 f2 f3 f4 f5 f6 f7 f8)
      refine Reaches.mono_pre (by sep_perm)
        (mdp_ppi_get_kpk_0934 (Frame := CliAddressOwn m.Block a.localAddrPtr dqLoc lName lDev ∗ CliAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev ∗ DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗ DirOwn m.Block a.preKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 dqOpk chOpk ∗ DirOwn m.Block a.signedPreKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗ Frame) (rb := rKpk) (rem := rem) (pa := pa4) (sa := sa4) (kpkFut := kpkFut) (wB0 := wB0') (wD0 := wD0') (dqCt := dqCt) (dqKpkOt := dqKpkOt) (dqKpkLr := dqKpkLr) (dqFs := dqFs) (entries := entries) (chKpkOt := chKpkOt) (chKpkLr := chKpkLr) (pm := pm) (kp := kp) (innerAddrs := innerAddrs) (ourSpkKp := ourSpkKp) (curr' := curr') m a hpl hctx hrt_ctx hm hrt hlog hp hs ha hsp0 hf_le (by omega) (by omega) (by omega) hkp hv_kot hv_klr hb_kot hb_klr c1 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 hsimdKpk
          (fun herrK paE saE w0 tail40 rErr hpaE hsaE hl40 a1 a2 a3 a4 a5 a6 a7 => ?_)
          (fun kpkRec kpkPub kpkSec idKpFut paN saN wB1 wD1 rId hkpk hkpkDec hnoOpk hpaN hsaN d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 hsimdId => ?_)
          (fun kpkRec kpkPub kpkSec opkId opkFut paO saO wB1 wD1 rOpk hkpk hkpkDec hsomeOpk hpaO hsaO d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 hsimdOpk => ?_))
      · have hnone : handshakeProcessPrekeyEval pops entries pm rName lName chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk curr = none := by
          unfold handshakeProcessPrekeyEval; rw [heval_peer]; dsimp only
          refine Eq.trans (ite_eq_right (by revert htrust; clear heval_peer; cases peerOpt with | none => intro _ h; cases h | some _ => intro htr h; dsimp only [HandshakeDecryptPrekeyFront1.peerTrustedBool] at htr h; rw [htr] at h; cases h)) ?_
          rw [hpm]; dsimp only; refine Eq.trans (ite_eq_right (Bool.eq_false_iff.mp hver_f)) ?_
          rw [hspk]; dsimp only; rw [hspkDec]; dsimp only; rw [hkp]; dsimp only
          rcases herrK with h0 | ⟨kpkRec, h1, h2⟩
          · rw [h0]
          · rw [h1]; dsimp only; rw [h2]
        exact Reaches.mono_pre (by dsimp only [MdpErr3558Pre]; sep_perm)
          (hcont_err hnone [] curr' paE saE w0 tail40 rErr (by omega) (by omega) hl40 a1 a2 a3 a4 a5 a6 a7)
      · exact Reaches.mono_pre (by dsimp only [StoresRest]; sep_perm)
          (h_from_0748 kpkRec kpkPub kpkSec none idKpFut paN saN wB1 wD1 rId hkpk hkpkDec (Or.inl ⟨hnoOpk, rfl⟩) (by omega) (by omega) d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 hsimdId)
      · refine Reaches.mono_pre (by sep_perm)
          (mdp_ppi_get_opk_0968 (Frame := PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗ CliAddressOwn m.Block a.localAddrPtr dqLoc lName lDev ∗ CliAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev ∗ DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗ DirOwn m.Block a.signedPreKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗ DirOwn m.Block a.kyberPreKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 dqKpkOt chKpkOt ∗ DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 dqKpkLr chKpkLr ∗ Frame) (rb := rOpk) (rem := rem) (pa := paO) (sa := saO) (opkId := opkId) (opkFut := opkFut) (wB0 := wB1) (wD0 := wD1) (dqOpk := dqOpk) (dqFs := dqFs) (entries := entries) (chOpk := chOpk) (ourSpkKp := ourSpkKp) (kpkPub := kpkPub) (kpkSec := kpkSec) (curr' := curr') m a hpl hctx hrt_ctx hm hlog hp hs ha hsp0 hf_le (by omega) (by omega) (by omega) (hv_opk opkId hsomeOpk) d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 hsimdOpk
            (fun herrO paE saE w0 tail40 rErr hpaE hsaE hl40 a1 a2 a3 a4 a5 a6 a7 => ?_)
            (fun opkRec ourOpkKp idKpFut paN saN wB2 wD2 rId hopk hopkDec hpaN hsaN g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 hsimdId => ?_))
        · have hnone : handshakeProcessPrekeyEval pops entries pm rName lName chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk curr = none := by
            unfold handshakeProcessPrekeyEval; rw [heval_peer]; dsimp only
            refine Eq.trans (ite_eq_right (by revert htrust; clear heval_peer; cases peerOpt with | none => intro _ h; cases h | some _ => intro htr h; dsimp only [HandshakeDecryptPrekeyFront1.peerTrustedBool] at htr h; rw [htr] at h; cases h)) ?_
            rw [hpm]; dsimp only; refine Eq.trans (ite_eq_right (Bool.eq_false_iff.mp hver_f)) ?_
            rw [hspk]; dsimp only; rw [hspkDec]; dsimp only; rw [hkp]; dsimp only
            rw [hkpk]; dsimp only; rw [hkpkDec]; dsimp only; rw [hsomeOpk]; dsimp only
            rcases herrO with h0 | ⟨opkRec, err, h1, h2⟩
            · rw [h0]
            · rw [h1]; dsimp only; rw [h2]; rfl
          exact Reaches.mono_pre (by dsimp only [MdpErr3558Pre]; sep_perm)
            (hcont_err hnone [] curr' paE saE w0 tail40 rErr (by omega) (by omega) hl40 a1 a2 a3 a4 a5 a6 a7)
        · exact Reaches.mono_pre (by dsimp only [StoresRest]; sep_perm)
            (h_from_0748 kpkRec kpkPub kpkSec (some ourOpkKp) idKpFut paN saN wB2 wD2 rId hkpk hkpkDec (Or.inr ⟨opkId, opkRec, ourOpkKp, hsomeOpk, hopk, hopkDec, rfl⟩) (by omega) (by omega) g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 hsimdId)

end LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2
