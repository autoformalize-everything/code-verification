/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2d -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.Spec
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
import LibsignalBinary.Proofs.Cli.HrmSpecs
import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
import LibsignalBinary.Proofs.Cli.HandshakeBase
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
/-!
# `message_decrypt_prekey` Stage A Part 2e (`Cli.HandshakeDecryptPrekeyFront2e`)
Proves `get_identity_key_pair` polling, `IdentityKey::is_same_account`, `RecipientParameters`
assembly, `initialize_bob_session` (including `SampleNttStuckPost` discharge via
`SampleNttExcuseCtx`), `SessionStructure` staging to `a.futPtr + 0x4f8`, and
`get_local_registration_id` dispatch (`+0x0748 -> +0x0994`, plus `.err -> +0x3558` and shared
`+0x1574` `KemKeyPairOwn` error drop) for `messageDecryptPrekeyClosureAtom` in
[LibsignalBinary](../../../README.md).
-/
set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2e
open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved AbiCallOk StackBelow Reaches emp regsOwn ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit fdCredit fsEntries emp_sepConj sepConj_emp sepConj_assoc sepConj_mono_left sepConj_mono_right sepConj_elim_left sepConj_elim_right sepExists_elim sepExists_intro sepExists_mono sepExists_sepConj_left sepExists_sepConj_right pure_sepConj_elim_left pure_sepConj_intro_left sepImp_intro sepImp_mp ptsTo_append)
open AtomSep.ObjLink (CodeAtom CodeAtomLoaded LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustDeallocSym)
open CryptoGames.LibsignalSession (ShaCompress PublicKey PrivateKey IdentityKey KeyPair SignalProtocolError)
open CryptoGames.LibsignalSessionApi (KyberPayload PreKeySignalMessage)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord resultOkNeg2Word RustBoxSliceOwn PublicKeyAt IdentityKeyAt PrivateKeyAt KeyPairAt IdentityKeyPairAt KemKeyPairOwn ProtocolAddressOwn ProtoSessionData SessionStructureOwn SessionRecordRawOwn SignalMessageOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx SampleNttExcuseCtx reaches_of_sampleNttStuck)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CliAddressOwn OptPreKeyIdAt OptKeyPairAt OptKyberPayloadOwn PreKeySignalMessageOwn RecipientParamsOwn PollReadyVecResultOwn DirOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (identityStoreVtAtom getIdentityKeyPairFutVtAtom getLocalRegistrationIdFutVtAtom noopRetSpec noopRetSpec_frameX16 noopRetSpec_frameX30 cliAddressOwn_to_protocolAddressOwn protocolAddressOwn_to_cliAddressOwn DirValidRead idKeyPairFileBytes evalGetIdentityKeyPair PollReadyIdentityKeyPairResultOwn BoxedFuture16SelfOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (boxed16SelfTraitSpec getLocalRegistrationIdSpec boxed16SelfTraitSpec_frameX16 boxed16SelfTraitSpec_frameX30 getIdentityKeyPairPollSpec getIdentityKeyPairPollSpec_frameX16 getIdentityKeyPairPollSpec_frameX30)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps CliExtStoresSpqr)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (identityKeyIsSameAccountSym initializeBobSessionSym SessionStructureResultOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (isSameAccountBool identityKeyIsSameAccountSpec identityKeyIsSameAccountSpec_frameX16 identityKeyIsSameAccountSpec_frameX30)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (initializeBobSessionSpec initializeBobSessionSpec_frameX16 initializeBobSessionSpec_frameX30)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (checkSubCodeAtom shiftAtomPl shiftAtomAddr shiftAtomPl_symAddr_apply shiftAtomPl_no_veneers)
open LibsignalBinary.Proofs.Cli.HandshakeBase (messageDecryptPrekeyClosureAtom hrm_memcpy_uninit_ok)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (pure_eq_emp RelocAt reloc_pure reloc_pair reaches_forget_reloc)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 dealloc_no_refund_in_hrm_ctx reaches_merge_uninit)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (reloc_ptsTo_len reloc_u8 reloc_boxSlice reloc_pubKey reloc_privKey reloc_idKey reloc_keyPair relocHead_speAny relocHead_sessionStructure split_ptsTo_word64 split_ptsTo_word128 reaches_materialize_uninit reaches_blr_call)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (reaches_forget_ptsTo_len reaches_forget_u64 reaches_forget_u8)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (reaches_apply_sub)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (MdpSavedRegs SimdV10To15Eq simdV10To15Eq_step BoxedFutRawOwn boxedFut16Self_to_raw vt_slot_get_local_reg)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1 (MdpFrontArgs MdpFrontArgsValid MdpArgsBlock MdpPpiEnv MdpErr3558Pre MdpPpiFutErrOwn MdpPpiStackErrOwn regs_eq_of_fields simdV10To15Eq_upd sepImp_mp_swap reaches_pers_extract reaches_bupd_sub reaches_with_fut_vt liftMdpSymOk reaches_with_mdpSub exit_mdpSub neg1_add1_ne_zero split_tail40_words5 split_uninit mdp_ppi_err_at_15f8 mdp_ppi_err_drop_kem_15b0)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2a (reaches_bind_framed)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2b (readSlice_7_0_4 readSlice_7_3_4 readSlice_8_1_4 readSlice_8_4_4 writeSlice_7_0 writeSlice_7_3 leBytes32_word32_4 zext64_trunc32 trunc8_zext64 orr_wzr_trunc32 obtain_bytes7 spe_err_to_any reaches_step_sub)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  noopRetSpec_frameX16 noopRetSpec_frameX30
  boxed16SelfTraitSpec_frameX16 boxed16SelfTraitSpec_frameX30
  getIdentityKeyPairPollSpec_frameX16 getIdentityKeyPairPollSpec_frameX30
  identityKeyIsSameAccountSpec_frameX16 identityKeyIsSameAccountSpec_frameX30
  initializeBobSessionSpec_frameX16 initializeBobSessionSpec_frameX30
  readSlice_7_0_4 readSlice_7_3_4 readSlice_8_1_4 readSlice_8_4_4
  writeSlice_7_0 writeSlice_7_3 leBytes32_word32_4 zext64_trunc32 trunc8_zext64 orr_wzr_trunc32

macro "exit_mdp2e_to " c:term:max targetOff:term : tactic =>
  `(tactic| (apply exit_mdpSub $c $targetOff; on_goal 1 => (dsimp only [shiftAtomPl, shiftAtomAddr]; simp only [BEq.rfl, ↓reduceIte, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceAdd]; try rfl)))

/-! ## 1. Sub-Atom Windows (`0x0748`, `0x0a28`, `0x1090`, `0x1558`) -/
@[expose] def mdpWin0748Atom : CodeAtom :=
  { id := { unit := "__mdp_front2e", idx := 0x0748 }, align := 4, bytes := [ 0xf9400c29#32, 0x910fc3e8#32, 0xaa1c03e1#32, 0xd63f0120#32, 0x394fc3f6#32, 0x71000adf#32, 0x54001641#32, 0x528000c8#32 ].flatMap leBytes32, relocs := [  ] }
set_option maxRecDepth 200000 in theorem mdpWin0748Atom_ok : checkSubCodeAtom messageDecryptPrekeyClosureAtom mdpWin0748Atom 0x748 = true := by decide

@[expose] def mdpWin0a28Atom : CodeAtom :=
  { id := { unit := "__mdp_front2e", idx := 0x0a28 }, align := 4, bytes := [ 0xb8471348#32, 0xb943f7e9#32, 0xf94217ea#32, 0xf90057f9#32, 0xf9428279#32, 0xf94203f7#32, 0xb903dbe8#32, 0x3950c3e8#32, 0xb805b349#32, 0xf941ffe9#32, 0x381783a8#32, 0xf94207e8#32, 0xf9003be9#32, 0xf94213e9#32, 0xa908efe8#32, 0xf9420be8#32, 0xf9420ffb#32, 0xf81703aa#32, 0xf9006be8#32, 0xf9400328#32, 0xa90b57e9#32, 0xf9427e75#32, 0xb4000068#32, 0xaa1503e0#32, 0xd63f0100#32, 0xf9400721#32, 0xb4000081#32, 0xf9400b22#32, 0xaa1503e0#32, 0x94000000#32, 0x36002f96#32, 0xd360fef6#32, 0xf94057f9#32, 0xf94047ea#32, 0xf9403beb#32, 0x3953c668#32, 0xd348ff75#32, 0x370057a8#32, 0x140002ce#32 ].flatMap leBytes32, relocs := [ { offset := 0x74, kind := .call26, target := .sym rustDeallocSym false, addend := 0 } ] }
set_option maxRecDepth 200000 in theorem mdpWin0a28Atom_ok : checkSubCodeAtom messageDecryptPrekeyClosureAtom mdpWin0a28Atom 0xa28 = true := by decide

@[expose] def mdpWin1090Atom : CodeAtom :=
  { id := { unit := "__mdp_front2e", idx := 0x1090 }, align := 4, bytes := [ 0xb943dbe8#32, 0xf9403bea#32, 0x91135f09#32, 0xf94047eb#32, 0xf9405bec#32, 0x912a83f6#32, 0xb9079a68#32, 0x91137f08#32, 0xf9423e61#32, 0xf900012a#32, 0xb845b349#32, 0x911e626a#32, 0xf9000117#32, 0x91139f08#32, 0x912503f7#32, 0xf900010b#32, 0xf9406beb#32, 0x9113df08#32, 0xb8003149#32, 0x9113bf09#32, 0xf9423a63#32, 0xf900012b#32, 0x9113ff09#32, 0x385783ab#32, 0xf900011b#32, 0xf85703a8#32, 0xf9404bf8#32, 0xad400540#32, 0x911e6260#32, 0xf900012c#32, 0x911f3e69#32, 0xf9424675#32, 0x391f5e6b#32, 0xf9000128#32, 0x3953c268#32, 0xf9423669#32, 0xad0006e0#32, 0xad410940#32, 0x91032122#32, 0xf90067f4#32, 0xad010ae0#32, 0xad410301#32, 0xad400f02#32, 0x3910c3e8#32, 0x910f6268#32, 0x3913c67f#32, 0xad0102c1#32, 0x3dc13260#32, 0x3dc13661#32, 0xad000ec2#32, 0x3dc12e62#32, 0xad040740#32, 0x3dc13a60#32, 0x3d801f42#32, 0x3ccc8122#32, 0x3d802b40#32, 0xad400500#32, 0xad0f8740#32, 0x3ccd8120#32, 0x3cca8121#32, 0xad198342#32, 0x3ccb8122#32, 0x3d811f41#32, 0x3d812342#32, 0x94000000#32, 0xad4006e0#32, 0x91196268#32, 0x911a6269#32, 0x3dc02b43#32, 0x391e0660#32, 0x91196260#32, 0xaa1803e1#32, 0xf9039e75#32, 0xad000500#32, 0xad410ae0#32, 0x3d81de63#32, 0xad010900#32, 0xad4006c0#32, 0x3950c3e8#32, 0xad000520#32, 0xad4102c2#32, 0x391e0268#32, 0x911c6268#32, 0xad010122#32, 0xad440740#32, 0x3dc01f42#32, 0x3d81d660#32, 0x3d81da61#32, 0xad4f8740#32, 0x3d81d262#32, 0xad000500#32, 0xad598740#32, 0x911b6268#32, 0xad000500#32, 0x3dc12340#32, 0x3dc11f41#32, 0x911be268#32, 0xad000101#32, 0x910fc3e8#32, 0x94000000#32, 0xf941fbf5#32, 0xf941fff6#32, 0xf94203f7#32, 0xf94207f4#32, 0xf9420bf8#32, 0xf9420ffb#32, 0xb10006bf#32, 0xf94213f9#32, 0x540018c0#32, 0x910fc3e8#32, 0x912a83e0#32, 0x52802402#32, 0x9100e101#32, 0x94000000#32, 0x9114c260#32, 0x912a83e1#32, 0x52802402#32, 0xf9027e75#32, 0xf9028276#32, 0xf9028677#32, 0xf9028a74#32, 0xf9028e78#32, 0xf902927b#32, 0xf9029679#32, 0x94000000#32, 0xf9421268#32, 0x9113e269#32, 0xf9420e60#32, 0xf9032a69#32, 0xf9401108#32, 0xd63f0100#32, 0xf9405ff5#32, 0xf94057f9#32, 0xf9404bfb#32, 0xf94067f4#32, 0xf903c660#32, 0xf903ca61#32, 0x17fffdb8#32 ].flatMap leBytes32, relocs := [ { offset := 0x100, kind := .call26, target := .sym identityKeyIsSameAccountSym false, addend := 0 }, { offset := 0x18c, kind := .call26, target := .sym initializeBobSessionSym false, addend := 0 }, { offset := 0x1c4, kind := .call26, target := .sym "memcpy" false, addend := 0 }, { offset := 0x1f0, kind := .call26, target := .sym "memcpy" false, addend := 0 } ] }
set_option maxRecDepth 200000 in theorem mdpWin1090Atom_ok : checkSubCodeAtom messageDecryptPrekeyClosureAtom mdpWin1090Atom 0x1090 = true := by decide
#derive_code_word_tree mdpWin1090Atom

@[expose] def mdpWin1558Atom : CodeAtom :=
  { id := { unit := "__mdp_front2e", idx := 0x1558 }, align := 4, bytes := [ 0xf90047f4#32, 0xf94067f4#32, 0xf9005bf9#32, 0xf94057f9#32, 0xf9003bf6#32, 0xd360fef6#32, 0xf9006bf8#32, 0xf9439261#32, 0xb4000081#32, 0xf9438e60#32, 0x52800022#32, 0x94000000#32, 0xf9439a61#32, 0xb4000081#32, 0xf9439660#32, 0x52800022#32, 0x94000000#32, 0xf94047ea#32, 0xf9403beb#32, 0x3953c668#32, 0xd348ff75#32, 0x36000268#32 ].flatMap leBytes32, relocs := [ { offset := 0x2c, kind := .call26, target := .sym rustDeallocSym false, addend := 0 }, { offset := 0x40, kind := .call26, target := .sym rustDeallocSym false, addend := 0 } ] }
set_option maxRecDepth 200000 in theorem mdpWin1558Atom_ok : checkSubCodeAtom messageDecryptPrekeyClosureAtom mdpWin1558Atom 0x1558 = true := by decide

/-! ## 2. Byte / Word / `RelocAt` Helpers & Shared `+0x1574` `KemKeyPairOwn` Error Drop -/
theorem split_ptsTo32_dq (p : BitVec 64) (dq : Dfrac) {bs : List (BitVec 8)} (hlen : bs.length = 32) :
    ptsTo p dq bs = (ptsToU128 p dq (word128OfBytesLE bs 0) ∗ ptsToU128 (p + 16#64) dq (word128OfBytesLE (bs.drop 16) 0)) := by
  have h1 : bs = bs.take 16 ++ bs.drop 16 := (List.take_append_drop 16 bs).symm
  have hw0 : leBytes128 (word128OfBytesLE bs 0) = bs.take 16 := by rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero]
  have hw1 : leBytes128 (word128OfBytesLE (bs.drop 16) 0) = bs.drop 16 := by rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [hlen]), List.drop_zero, List.take_of_length_le (by simp [hlen])]
  have hlen16 : (bs.take 16).length = 16 := by simp [hlen]
  unfold ptsToU128; rw [hw0, hw1]; conv_lhs => rw [h1]
  rw [ptsTo_append (by simp [hlen]), hlen16]

theorem leBytes128_pair32_eq {bs : List (BitVec 8)} (hlen : bs.length = 32) :
    leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16) = bs := by
  have hw0 : leBytes128 (word128OfBytesLE bs 0) = bs.take 16 := by rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero]
  have hw1 : leBytes128 (word128OfBytesLE bs 16) = bs.drop 16 := by rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.take_of_length_le (by simp [hlen])]
  rw [hw0, hw1, List.take_append_drop]

theorem leBytes128_drop16_eq {bs : List (BitVec 8)} (hlen : bs.length = 32) :
    leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE (bs.drop 16) 0) = bs := by
  have hw0 : leBytes128 (word128OfBytesLE bs 0) = bs.take 16 := by rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero]
  have hw1 : leBytes128 (word128OfBytesLE (bs.drop 16) 0) = bs.drop 16 := by rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [hlen]), List.drop_zero, List.take_of_length_le (by simp [hlen])]
  rw [hw0, hw1, List.take_append_drop]

theorem readSlice_0_32 {bs : List (BitVec 8)} (h : bs.length = 32) :
    AtomSep.Pure.readSlice bs 0 32 = bs := by
  simp [AtomSep.Pure.readSlice, h]

theorem reloc_kemKeyPair (block : BitVec 64 → Nat → SepProp) (ek dk : List (BitVec 8)) :
    RelocAt (fun p => KemKeyPairOwn block p .full ek dk) .full 32 := by
  intro src dst hdst; unfold KemKeyPairOwn
  refine pure_sepConj_elim_left fun ⟨_, hek, hdk⟩ => ?_
  have hp := reloc_pair (reloc_boxSlice block .full ek) (reloc_boxSlice block .full dk) src dst hdst
  refine Entails.trans hp (sepExists_mono fun bs => sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
  dsimp only; rw [pure_eq_emp ⟨hdst, hek, hdk⟩, emp_sepConj]; exact sepImp_mp _ _

theorem reloc_optKeyPair (opt : Option KeyPair) :
    RelocAt (fun p => OptKeyPairAt p .full opt) .full 65 := by
  cases opt with
  | none =>
    intro src dst hdst; unfold OptKeyPairAt
    refine sepExists_elim fun t64 => pure_sepConj_elim_left fun ⟨_, hl64⟩ => ?_
    have hp := reloc_pair (reloc_u8 .full 0#8) (reloc_ptsTo_len .full t64 64 hl64) src dst hdst
    refine Entails.trans hp (sepExists_mono fun bs => sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
    refine Entails.trans (sepImp_mp _ _) (Entails.trans ?_ (sepExists_intro _ t64))
    rw [pure_eq_emp ⟨hdst, hl64⟩, emp_sepConj]; exact Entails.rfl
  | some kp =>
    unfold OptKeyPairAt; exact reloc_pure (reloc_pair (reloc_u8 .full 1#8) (reloc_keyPair .full kp))

theorem reloc_idKeyPair (ik : IdentityKey) (sk : PrivateKey) :
    RelocAt (fun p => IdentityKeyPairAt p .full ik sk) .full 64 := by
  unfold IdentityKeyPairAt; exact reloc_pure (reloc_pair (reloc_idKey .full ik) (reloc_privKey .full sk))

set_option maxHeartbeats 400000 in
/-- Drops `KemKeyPairOwn m.Block (a.futPtr + 0x718#64)` at `+0x1574..+0x15b0` (with `[a.futPtr + 0x4f1] = 0#8`),
forgets `ourSpkKp` at `a.futPtr + 0x398`, and exits via `mdp_ppi_err_at_15f8` (`+0x15f8 -> +0x3558`).
Shared by `initialize_bob_session = .error` (`+0x1558`) and `get_local_registration_id = none` (`+0x12b8`). -/
theorem mdp_ppi_err_drop_kem_1574 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    {rb0 rb : MachineRegs} {rem pa sa : Nat} {w0 : BitVec 64} {tail40 : List (BitVec 8)}
    {prev : List (List (BitVec 8))} {curr : Option ProtoSessionData}
    {ourSpkKp : KeyPair} {kpkPub kpkSec : List (BitVec 8)} {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ m.Ctx) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (ha : MdpFrontArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
    (hrem : 48 + m.freeStackNeed ≤ rem)
    (hw0 : w0 ≠ resultOkNeg2Word ∧ w0 ≠ (-3#64 : BitVec 64)) (ht40 : tail40.length = 40)
    (hsp : rb.sp = rb0.sp - 0xcf0#64) (hx19 : rb.x19 = a.futPtr) (hx20 : rb.x20 = a.pollSretPtr)
    (hx25 : rb.x25 = a.futPtr + 0x4f2#64) (hx26 : rb.x26 = (rb0.sp - 0xcf0#64) + 0x380#64)
    (htw0_lo : rb.x23.truncate 32 = (word64OfBytesLE tail40 0).truncate 32)
    (htw0_hi : rb.x22.truncate 32 = (word64OfBytesLE tail40 0 >>> 32).truncate 32)
    (hx27 : rb.x27 = word64OfBytesLE (tail40.drop 24) 0) (hsimd : SimdV10To15Eq rb0 rb)
    (hcont_err : ∀ rErr, rErr.sp = rb0.sp - 0xcf0#64 → rErr.x19 = a.futPtr → rErr.x20 = a.pollSretPtr →
      rErr.x27 = (rb0.sp - 0xcf0#64) + 0x220#64 → rErr.x23 = w0 →
      rErr.x22.truncate 32 = word32OfBytesLE tail40 0 → SimdV10To15Eq rb0 rErr →
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x3558#64)
        (MdpErr3558Pre m a rb0 rErr rem pa sa w0 tail40 prev curr ctx Frame) post) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x1574#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
        ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev curr ∗
        ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗ ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗
        MdpPpiEnv pl a ∗ KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗ ptsToUninit (a.futPtr + 0x3d8#64) 0x20 ∗
        ptsToUninit (a.futPtr + 0x488#64) 0x69 ∗ ptsToU8 (a.futPtr + 0x4f1#64) .full 0#8 ∗ ptsToUninit (a.futPtr + 0x4f2#64) 1 ∗
        ptsToUninit (a.futPtr + 0x4f3#64) 0x225 ∗ KemKeyPairOwn m.Block (a.futPtr + 0x718#64) .full kpkPub kpkSec ∗
        ptsToUninit (a.futPtr + 0x738#64) 0xa0 ∗
        ptsToUninit spF 0x70 ∗ ptsToU64 (spF + 0x70#64) .full w0 ∗ ptsToUninit (spF + 0x78#64) 0x10 ∗
        ptsToU64 (spF + 0x88#64) .full (word64OfBytesLE (tail40.drop 8) 0) ∗
        ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗ ptsToUninit (spF + 0x98#64) 0x18 ∗
        ptsToU64 (spF + 0xb0#64) .full (word64OfBytesLE (tail40.drop 32) 0) ∗ ptsToUninit (spF + 0xb8#64) 0x18 ∗
        ptsToU64 (spF + 0xd0#64) .full (word64OfBytesLE (tail40.drop 16) 0) ∗ ptsToUninit (spF + 0xd8#64) 0xba8 ∗
        MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap pa sa ∗
        ((ptsToU64 a.pollSretPtr .full w0 ∗ ptsTo (a.pollSretPtr + 8#64) .full tail40) -∗
          PollReadyVecResultOwn m.Block a.pollSretPtr none) ∗ Frame) post := by
  dsimp only [KemKeyPairOwn, RustBoxSliceOwn]; set spF := rb0.sp - 0xcf0#64
  have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hsp_lt : spF.toNat + 0xc80 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hfree_rem : m.freeStackNeed ≤ rem := by omega
  sym_open_inv as ⟨ekPtr, dkPtr, _, hek_len, hdk_len, _, _, hek_ne, _, _, _, hdk_ne, _⟩
  simp only [hek_len, hdk_len, show ¬(1568 = 0) by decide, show ¬(3168 = 0) by decide, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_forget_ptsTo_len ekPtr (bs := kpkPub) 1568 hek_len (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len dkPtr (bs := kpkSec) 3168 hdk_len (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_mdpSub mdpWin1558Atom 0x1558 0x1c hpl hctx mdpWin1558Atom_ok rfl (by sep_frame; exact Entails.rfl) fun [_] hcode hven => ?_
  have _ := hcode; have hv2c := hven mdpWin1558Atom.id 0x2c; have hv40 := hven mdpWin1558Atom.id 0x40; have _ := hv2c; have _ := hv40
  rw [regs_eq_of_fields rb { rb with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x25 := a.futPtr + 0x4f2#64, x26 := spF + 0x380#64, x27 := word64OfBytesLE (tail40.drop 24) 0 } (hsp := hsp) (h19 := hx19) (h20 := hx20) (h25 := hx25) (h26 := hx26) (h27 := hx27)]
  sym_steps; sym_call (liftMdpSymOk mdpWin1558Atom 0x1558 (dealloc_no_refund_in_hrm_ctx m ekPtr 1568 pa sa hpl hrt_ctx hm))
  sym_bind_regs r1; have hcs1 := ‹CalleeSavedPreserved _ _›; have hsimd1 : SimdV10To15Eq rb0 r1 := simdV10To15Eq_upd (simdV10To15Eq_step hsimd hcs1)
  sym_steps; sym_call (liftMdpSymOk mdpWin1558Atom 0x1558 (dealloc_no_refund_in_hrm_ctx m dkPtr 3168 pa sa hpl hrt_ctx hm))
  sym_bind_regs r2; have hcs2 := ‹CalleeSavedPreserved _ _›; have hsimd2 : SimdV10To15Eq rb0 r2 := simdV10To15Eq_upd (simdV10To15Eq_step hsimd1 hcs2)
  sym_steps; sym_bind_regs r3; exit_mdp2e_to ctx 0x15f8#64
  refine reaches_forget_reloc (reloc_keyPair .full ourSpkKp) (a.futPtr + 0x398#64) (by bv_omega) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x398#64) 64 0x20 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u8 (a.futPtr + 0x4f1#64) 0#8 (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x488#64) 0x69 1 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x718#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (a.futPtr + 0x720#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (a.futPtr + 0x728#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (a.futPtr + 0x730#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x4f3#64) 0x225 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x4f3#64) 0x22d 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x4f3#64) 0x235 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x4f3#64) 0x23d 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x4f3#64) 0x245 0xa0 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x70#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0x88#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit spF 0x70 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit spF 0x78 0x10 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit spF 0x88 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre (by dsimp only [MdpPpiFutErrOwn, MdpPpiStackErrOwn, spF]; sep_perm)
    (mdp_ppi_err_at_15f8 (rb := r3) m a hpl hctx hlog ha hsp0 hf_le (by omega) hw0 ht40 rfl rfl rfl rfl rfl rfl htw0_lo htw0_hi rfl rfl rfl (simdV10To15Eq_upd hsimd2) hcont_err)

/-- Splits `(0#8 @ sret) ∗ IdentityKeyPairAt (sret + 1)` into GP-register/stack words for `+0x0a28`,
and folds `ourIk` (`0..32` + `skHead7` at `32..39`) at `+0x10fc` followed by `ourIdSk` (`32..64`) at `+0x1124`. -/
theorem split_id_kp_sret_1 (sret dst : BitVec 64) (ourIk : IdentityKey) (ourIdSk : PrivateKey) :
    ∃ a0 a1 a2 a3 a4 a5 a6 : BitVec 8, ∃ skHead7 : List (BitVec 8),
      ∃ wMid0 wMid1 wMid2 wMid3 wMid4 wMid5 w55 : BitVec 64, ∃ a63 : BitVec 8,
      ((ptsToU8 sret .full 0#8 ∗ IdentityKeyPairAt (sret + 1#64) .full ourIk ourIdSk) ⊢
        ptsTo sret .full [0#8, a0, a1, a2, a3, a4, a5, a6] ∗
        ptsToU64 (sret + 8#64) .full wMid0 ∗ ptsToU64 (sret + 16#64) .full wMid1 ∗
        ptsToU64 (sret + 24#64) .full wMid2 ∗ ptsToU64 (sret + 32#64) .full wMid3 ∗
        ptsToU64 (sret + 40#64) .full wMid4 ∗ ptsToU64 (sret + 48#64) .full wMid5 ∗
        ptsToU64 (sret + 56#64) .full w55 ∗ ptsToU8 (sret + 64#64) .full a63) ∧
      ((ptsTo dst .full [a0, a1, a2, a3, a4, a5, a6] ∗
        ptsToU64 (dst + 7#64) .full wMid0 ∗ ptsToU64 (dst + 15#64) .full wMid1 ∗
        ptsToU64 (dst + 23#64) .full wMid2 ∗ ptsToU64 (dst + 31#64) .full wMid3) ⊢
        ptsTo dst .full ourIk.publicKey.bytes.toList ∗ ptsTo (dst + 32#64) .full skHead7) ∧
      ((ptsTo (dst + 32#64) .full skHead7 ∗
        ptsToU64 (dst + 39#64) .full wMid4 ∗ ptsToU64 (dst + 47#64) .full wMid5 ∗
        ptsToU64 (dst + 55#64) .full w55 ∗ ptsToU8 (dst + 63#64) .full a63) ⊢
        ptsTo (dst + 32#64) .full ourIdSk.bytes.toList) := by
  let kp : KeyPair := ⟨ourIk.publicKey, ourIdSk⟩
  have hpk32 : kp.publicKey.bytes.toList.length = 32 := kp.publicKey.bytes.2
  have hsk32 : kp.privateKey.bytes.toList.length = 32 := kp.privateKey.bytes.2
  rcases h_pk : kp.publicKey.bytes.toList with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, pkTail25⟩⟩⟩⟩⟩⟩⟩
    <;> try (exfalso; rw [h_pk] at hpk32; simp at hpk32; done)
  have hl25 : pkTail25.length = 25 := by rw [h_pk] at hpk32; simp at hpk32; omega
  let skBs := kp.privateKey.bytes.toList; let skHead7 := skBs.take 7; let mid32 := pkTail25 ++ skHead7; let mid16 := (skBs.drop 7).take 16
  let wMid0 := word64OfBytesLE mid32 0; let wMid1 := word64OfBytesLE (mid32.drop 8) 0
  let wMid2 := word64OfBytesLE (mid32.drop 16) 0; let wMid3 := word64OfBytesLE (mid32.drop 24) 0
  let wMid4 := word64OfBytesLE mid16 0; let wMid5 := word64OfBytesLE (mid16.drop 8) 0
  let w55 := word64OfBytesLE (skBs.drop 23) 0; let a63 := skBs.getD 31 0#8
  have hl7 : skHead7.length = 7 := by simp [skHead7, skBs, hsk32]
  have hl32 : mid32.length = 32 := by simp [mid32, hl25, hl7]
  have hl16 : mid16.length = 16 := by simp [mid16, skBs, hsk32]
  have hw55 : leBytes64 w55 = (skBs.drop 23).take 8 := by simpa only [List.drop_zero] using AtomSep.Pure.leBytes64_word64OfBytesLE (xs := skBs.drop 23) (off := 0) (by simp [skBs, hsk32])
  have ha63 : [a63] = skBs.drop 31 := by
    rcases h31 : skBs.drop 31 with _ | ⟨b31, rest⟩; · exfalso; simpa [skBs, hsk32] using congrArg List.length h31
    have hr0 : rest = [] := by simpa [skBs, hsk32] using congrArg List.length h31
    dsimp only [a63]; rw [List.getD_eq_getElem?_getD, show skBs[31]? = (skBs.drop 31)[0]? by simp [List.getElem?_drop], h31, hr0]; rfl
  have hsk_eq : skHead7 ++ mid16 ++ leBytes64 w55 ++ [a63] = skBs := by
    rw [hw55, ha63]
    have t3 : (skBs.drop 23).take 8 ++ skBs.drop 31 = skBs.drop 23 := by simpa [List.drop_drop] using List.take_append_drop 8 (skBs.drop 23)
    have t2 : mid16 ++ skBs.drop 23 = skBs.drop 7 := by simpa [mid16, List.drop_drop] using List.take_append_drop 16 (skBs.drop 7)
    simp only [List.append_assoc, t3, t2, skHead7, List.take_append_drop]
  have hmid32_sp : ∀ p : BitVec 64, ptsTo p .full mid32 = (ptsToU64 p .full wMid0 ∗ ptsToU64 (p + 8#64) .full wMid1 ∗ ptsToU64 (p + 16#64) .full wMid2 ∗ ptsToU64 (p + 24#64) .full wMid3) := fun p => by
    rw [split_ptsTo_word64 p (n := 24) hl32, split_ptsTo_word64 (p + 8#64) (n := 16) (by simp [hl32]), split_ptsTo_word64 ((p + 8#64) + 8#64) (n := 8) (by simp [hl32]), split_ptsTo_word64 (((p + 8#64) + 8#64) + 8#64) (n := 0) (by simp [hl32]), show List.drop 8 (List.drop 8 (List.drop 8 (List.drop 8 mid32))) = [] by simp [hl32], AtomSep.ptsTo_nil, sepConj_emp]
    simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]; rfl
  have hmid16_sp : ∀ p : BitVec 64, ptsTo p .full mid16 = (ptsToU64 p .full wMid4 ∗ ptsToU64 (p + 8#64) .full wMid5) := fun p => by
    rw [split_ptsTo_word64 p (n := 8) hl16, split_ptsTo_word64 (p + 8#64) (n := 0) (by simp [hl16]), show List.drop 8 (List.drop 8 mid16) = [] by simp [hl16], AtomSep.ptsTo_nil, sepConj_emp]
  refine ⟨a0, a1, a2, a3, a4, a5, a6, skHead7, wMid0, wMid1, wMid2, wMid3, wMid4, wMid5, w55, a63, ?_, ?_, ?_⟩
  · dsimp only [IdentityKeyPairAt, IdentityKeyAt, PublicKeyAt, PrivateKeyAt]
    refine Entails.trans (by sep_perm : _ ⊢ ⌜(sret + 1#64).toNat + 64 ≤ 2 ^ 64⌝ ∗ (⌜(sret + 1#64).toNat + 32 ≤ 2 ^ 64⌝ ∗ (⌜((sret + 1#64) + 32#64).toNat + 32 ≤ 2 ^ 64⌝ ∗ (ptsToU8 sret .full 0#8 ∗ ptsTo (sret + 1#64) .full kp.publicKey.bytes.toList ∗ ptsTo ((sret + 1#64) + 32#64) .full skBs))))
      (pure_sepConj_elim_left fun _ => pure_sepConj_elim_left fun _ => pure_sepConj_elim_left fun _ => ?_)
    change (ptsTo sret .full [0#8] ∗ ptsTo (sret + 1#64) .full kp.publicKey.bytes.toList ∗ ptsTo ((sret + 1#64) + 32#64) .full skBs) ⊢ _
    rw [h_pk, show (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: pkTail25) = [a0, a1, a2, a3, a4, a5, a6] ++ pkTail25 from rfl, ← hsk_eq]
    have j1 := (ptsTo_append (addr := sret + 1#64) (dq := .full) (bs1 := [a0, a1, a2, a3, a4, a5, a6] ++ pkTail25) (bs2 := skHead7 ++ mid16 ++ leBytes64 w55 ++ [a63]) (by simp [hl25, hl7, hl16])).symm
    rw [show BitVec.ofNat 64 ([a0, a1, a2, a3, a4, a5, a6] ++ pkTail25).length = 32#64 by simp [hl25]] at j1
    have j0 := (ptsTo_append (addr := sret) (dq := .full) (bs1 := [0#8]) (bs2 := ([a0, a1, a2, a3, a4, a5, a6] ++ pkTail25) ++ (skHead7 ++ mid16 ++ leBytes64 w55 ++ [a63])) (by simp [hl25, hl7, hl16])).symm
    rw [show BitVec.ofNat 64 ([0#8] : List (BitVec 8)).length = 1#64 from rfl] at j0
    have hl_eq : [0#8] ++ (([a0, a1, a2, a3, a4, a5, a6] ++ pkTail25) ++ (skHead7 ++ mid16 ++ leBytes64 w55 ++ [a63])) = [0#8, a0, a1, a2, a3, a4, a5, a6] ++ (mid32 ++ (mid16 ++ (leBytes64 w55 ++ [a63]))) := by simp [mid32, List.append_assoc]
    have s1 := ptsTo_append (addr := sret) (dq := .full) (bs1 := [0#8, a0, a1, a2, a3, a4, a5, a6]) (bs2 := mid32 ++ (mid16 ++ (leBytes64 w55 ++ [a63]))) (by simp [hl32, hl16])
    have s2 := ptsTo_append (addr := sret + 8#64) (dq := .full) (bs1 := mid32) (bs2 := mid16 ++ (leBytes64 w55 ++ [a63])) (by simp [hl32, hl16])
    have s3 := ptsTo_append (addr := sret + 40#64) (dq := .full) (bs1 := mid16) (bs2 := leBytes64 w55 ++ [a63]) (by simp [hl16])
    have s4 := ptsTo_append (addr := sret + 56#64) (dq := .full) (bs1 := leBytes64 w55) (bs2 := [a63]) (by simp)
    rw [show BitVec.ofNat 64 ([0#8, a0, a1, a2, a3, a4, a5, a6] : List (BitVec 8)).length = 8#64 from rfl] at s1
    rw [show BitVec.ofNat 64 mid32.length = 32#64 by simp [hl32], show (sret + 8#64) + 32#64 = sret + 40#64 by bv_omega] at s2
    rw [show BitVec.ofNat 64 mid16.length = 16#64 by simp [hl16], show (sret + 40#64) + 16#64 = sret + 56#64 by bv_omega] at s3
    rw [show BitVec.ofNat 64 (leBytes64 w55).length = 8#64 from rfl, show (sret + 56#64) + 8#64 = sret + 64#64 by bv_omega] at s4
    rw [j1, j0, hl_eq, s1, s2, s3, s4, hmid32_sp (sret + 8#64), hmid16_sp (sret + 40#64)]
    dsimp only [ptsToU64, ptsToU8]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  · have hjm : (ptsToU64 (dst + 7#64) .full wMid0 ∗ ptsToU64 (dst + 15#64) .full wMid1 ∗ ptsToU64 (dst + 23#64) .full wMid2 ∗ ptsToU64 (dst + 31#64) .full wMid3) = ptsTo (dst + 7#64) .full mid32 := by
      have hm := (hmid32_sp (dst + 7#64)).symm; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm ⊢; exact hm
    refine Entails.trans (by sep_perm : _ ⊢ ptsTo dst .full [a0, a1, a2, a3, a4, a5, a6] ∗ (ptsToU64 (dst + 7#64) .full wMid0 ∗ ptsToU64 (dst + 15#64) .full wMid1 ∗ ptsToU64 (dst + 23#64) .full wMid2 ∗ ptsToU64 (dst + 31#64) .full wMid3)) ?_
    rw [hjm]
    have jp0 := (ptsTo_append (addr := dst) (dq := .full) (bs1 := [a0, a1, a2, a3, a4, a5, a6]) (bs2 := mid32) (by simp [hl32])).symm
    have sp0 := ptsTo_append (addr := dst) (dq := .full) (bs1 := [a0, a1, a2, a3, a4, a5, a6] ++ pkTail25) (bs2 := skHead7) (by simp [hl25, hl7])
    rw [show BitVec.ofNat 64 ([a0, a1, a2, a3, a4, a5, a6] : List (BitVec 8)).length = 7#64 from rfl] at jp0
    rw [show BitVec.ofNat 64 ([a0, a1, a2, a3, a4, a5, a6] ++ pkTail25).length = 32#64 by simp [hl25]] at sp0
    have hpk_list : [a0, a1, a2, a3, a4, a5, a6] ++ mid32 = ([a0, a1, a2, a3, a4, a5, a6] ++ pkTail25) ++ skHead7 := by simp [mid32]
    rw [jp0, hpk_list, sp0, show [a0, a1, a2, a3, a4, a5, a6] ++ pkTail25 = a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: pkTail25 from rfl]; exact Entails.rfl
  · have hjm4 : (ptsToU64 (dst + 39#64) .full wMid4 ∗ ptsToU64 (dst + 47#64) .full wMid5) = ptsTo (dst + 39#64) .full mid16 := by
      have hm := (hmid16_sp (dst + 39#64)).symm; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm; exact hm
    refine Entails.trans (by sep_perm : _ ⊢ ptsTo (dst + 32#64) .full skHead7 ∗ (ptsToU64 (dst + 39#64) .full wMid4 ∗ ptsToU64 (dst + 47#64) .full wMid5) ∗ ptsToU64 (dst + 55#64) .full w55 ∗ ptsToU8 (dst + 63#64) .full a63) ?_
    rw [hjm4]; dsimp only [ptsToU64, ptsToU8]
    have jp3 := (ptsTo_append (addr := dst + 55#64) (dq := .full) (bs1 := leBytes64 w55) (bs2 := [a63]) (by simp)).symm
    have jp2 := (ptsTo_append (addr := dst + 39#64) (dq := .full) (bs1 := mid16) (bs2 := leBytes64 w55 ++ [a63]) (by simp [hl16])).symm
    have jp1 := (ptsTo_append (addr := dst + 32#64) (dq := .full) (bs1 := skHead7) (bs2 := mid16 ++ (leBytes64 w55 ++ [a63])) (by simp [hl7, hl16])).symm
    rw [show BitVec.ofNat 64 (leBytes64 w55).length = 8#64 from rfl, show (dst + 55#64) + 8#64 = dst + 63#64 by bv_omega] at jp3
    rw [show BitVec.ofNat 64 mid16.length = 16#64 by simp [hl16], show (dst + 39#64) + 16#64 = dst + 55#64 by bv_omega] at jp2
    rw [show BitVec.ofNat 64 skHead7.length = 7#64 by simp [hl7], show (dst + 32#64) + 7#64 = dst + 39#64 by bv_omega] at jp1
    change (ptsTo (dst + 32#64) .full skHead7 ∗ ptsTo (dst + 39#64) .full mid16 ∗ ptsTo (dst + 55#64) .full (leBytes64 w55) ∗ ptsTo (dst + 63#64) .full [a63]) ⊢ ptsTo (dst + 32#64) .full skBs
    rw [jp3, jp2, jp1, ← hsk_eq]; simp only [List.append_assoc]; exact Entails.rfl

theorem split_ptsTo65_qwords4_u8 (p : BitVec 64) {bs : List (BitVec 8)} (hlen : bs.length = 65) :
    ptsTo p .full bs =
      (ptsToU128 p .full (word128OfBytesLE bs 0) ∗
        ptsToU128 (p + 16#64) .full (word128OfBytesLE (bs.drop 16) 0) ∗
        ptsToU128 (p + 32#64) .full (word128OfBytesLE (bs.drop 32) 0) ∗
        ptsToU128 (p + 48#64) .full (word128OfBytesLE (bs.drop 48) 0) ∗
        ptsToU8 (p + 64#64) .full (bs.getD 64 0#8)) := by
  have hb64 : bs.drop 64 = [bs.getD 64 0#8] := by
    rcases hd : bs.drop 64 with _ | ⟨b64, rest⟩; · exfalso; simpa [hlen] using congrArg List.length hd
    have hr0 : rest = [] := by simpa [hlen] using congrArg List.length hd
    rw [List.getD_eq_getElem?_getD, show bs[64]? = (bs.drop 64)[0]? by simp [List.getElem?_drop], hd, hr0]; rfl
  rw [split_ptsTo_word128 p (n := 49) hlen,
    split_ptsTo_word128 (p + 16#64) (n := 33) (by simp [hlen]),
    split_ptsTo_word128 ((p + 16#64) + 16#64) (n := 17) (by simp [hlen]),
    split_ptsTo_word128 (((p + 16#64) + 16#64) + 16#64) (n := 1) (by simp [hlen])]
  simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd, hb64]; rfl

theorem pksm_lens_bob (block : BitVec 64 → Nat → SepProp) (ctPtr : BitVec 64) (dq : Dfrac)
    (pm : PreKeySignalMessage) (kp : KyberPayload) (innerAddrs : Option (List (BitVec 8)))
    (hkp : pm.kyberPayload = some kp) :
    PreKeySignalMessageOwn block ctPtr dq pm innerAddrs ⊢
      RustBoxSliceOwn block (ctPtr + 0x90#64) dq kp.ciphertext ∗
      PublicKeyAt (ctPtr + 0xa8#64) dq pm.baseKey ∗
      IdentityKeyAt (ctPtr + 0xc8#64) dq pm.identityKey ∗
      ((RustBoxSliceOwn block (ctPtr + 0x90#64) dq kp.ciphertext ∗
        PublicKeyAt (ctPtr + 0xa8#64) dq pm.baseKey ∗
        IdentityKeyAt (ctPtr + 0xc8#64) dq pm.identityKey) -∗
        PreKeySignalMessageOwn block ctPtr dq pm innerAddrs) := by
  unfold PreKeySignalMessageOwn; rw [hkp]; dsimp only [OptKyberPayloadOwn]
  refine sepExists_elim fun pad7 => pure_sepConj_elim_left fun ⟨hb248, hl7⟩ => ?_
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine sepExists_elim fun pad4 => ?_
  let Rest := SignalMessageOwn block ctPtr dq pm.message innerAddrs ∗
    OptPreKeyIdAt (ctPtr + 0x78#64) dq pm.preKeyId ∗
    RustBoxSliceOwn block (ctPtr + 0x80#64) dq pm.serialized ∗
    ptsToU32 ((ctPtr + 0x90#64) + 16#64) dq kp.preKeyId ∗
    ptsTo ((ctPtr + 0x90#64) + 20#64) dq pad4 ∗
    ptsToU32 (ctPtr + 0xe8#64) dq pm.registrationId ∗
    ptsToU32 (ctPtr + 0xec#64) dq pm.signedPreKeyId ∗
    ptsToU8 (ctPtr + 0xf0#64) dq pm.messageVersion ∗
    ptsTo (ctPtr + 0xf1#64) dq pad7
  refine Entails.trans (by dsimp only [Rest]; sep_perm : _ ⊢ ⌜(ctPtr + 0x90#64).toNat + 24 ≤ 2 ^ 64 ∧ pad4.length = 4⌝ ∗ (RustBoxSliceOwn block (ctPtr + 0x90#64) dq kp.ciphertext ∗ PublicKeyAt (ctPtr + 0xa8#64) dq pm.baseKey ∗ IdentityKeyAt (ctPtr + 0xc8#64) dq pm.identityKey ∗ Rest)) ?_
  refine pure_sepConj_elim_left fun ⟨hb24, hl4⟩ => ?_
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
  refine Entails.trans ?_ (sepExists_intro _ pad7); refine Entails.trans ?_ (sepExists_intro _ pad4)
  rw [pure_eq_emp ⟨hb248, hl7⟩, pure_eq_emp ⟨hb24, hl4⟩]; simp only [emp_sepConj]; dsimp only [Rest]; sep_perm

theorem reaches_forget_recipientParams_keep_kem {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {P R : SepProp} (block : BitVec 64 → Nat → SepProp)
    (ptr ctBoxPtr : BitVec 64) (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey) (kpkPub kpkSec : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ RecipientParamsOwn block ptr ctBoxPtr .full ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗ R)
    (hk : Reaches onExit pc ((ptsToUninit ptr 0xc0 ∗ KemKeyPairOwn block (ptr + 0xc0#64) .full kpkPub kpkSec ∗ ptsToUninit (ptr + 0xe0#64) 0x50) ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; dsimp only [RecipientParamsOwn]; sym_open_inv as ⟨pad6, hb304, hl6⟩
  refine reaches_forget_reloc (reloc_idKeyPair ourIk ourIdSk) ptr (by omega) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_reloc (reloc_keyPair .full ourSpkKp) (ptr + 0x40#64) (by bv_omega) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_reloc (reloc_idKey .full theirIk) (ptr + 0x80#64) (by bv_omega) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_reloc (reloc_pubKey .full theirEk) (ptr + 0xa0#64) (by bv_omega) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit ptr 0x40 0x40 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit ptr 0x80 0x20 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit ptr 0xa0 0x20 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (ptr + 0xe0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_reloc (reloc_optKeyPair ourOpkKp) (ptr + 0xe8#64) (by bv_omega) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u8 (ptr + 0x129#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (ptr + 0x12a#64) (bs := pad6) 6 hl6 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (ptr + 0xe0#64) 8 65 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (ptr + 0xe0#64) 73 1 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (ptr + 0xe0#64) 74 6 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre (by sep_perm) hk

/-! ## 3. `initialize_bob_session` `Err` (`+0x1558`), `Ok` (`+0x1244`), & Staging (`+0x1090`) -/
set_option maxHeartbeats 400000 in
/-- Handles `initialize_bob_session = .error err` at `+0x1558 -> +0x1574 -> +0x3558`. -/
theorem mdp_bob_err_1558 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    {rb0 rb : MachineRegs} {rem pa sa : Nat} {wSpe : BitVec 64} {bs40 : List (BitVec 8)}
    {curr' : Option ProtoSessionData} {ourSpkKp : KeyPair} {kpkPub kpkSec : List (BitVec 8)}
    {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ m.Ctx) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (ha : MdpFrontArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
    (hrem : 48 + m.freeStackNeed ≤ rem)
    (hwSpe : wSpe ≠ resultOkNeg2Word ∧ wSpe ≠ (-3#64 : BitVec 64)) (hl40 : bs40.length = 40)
    (hsp : rb.sp = rb0.sp - 0xcf0#64) (hx19 : rb.x19 = a.futPtr)
    (hx20 : rb.x20 = word64OfBytesLE (bs40.drop 8) 0) (hx22 : rb.x22 = wSpe)
    (hx23 : rb.x23 = word64OfBytesLE bs40 0) (hx24 : rb.x24 = word64OfBytesLE (bs40.drop 16) 0)
    (hx25 : rb.x25 = word64OfBytesLE (bs40.drop 32) 0) (hx26 : rb.x26 = (rb0.sp - 0xcf0#64) + 0x380#64)
    (hx27 : rb.x27 = word64OfBytesLE (bs40.drop 24) 0) (hsimd : SimdV10To15Eq rb0 rb)
    (hcont_err : ∀ rErr, rErr.sp = rb0.sp - 0xcf0#64 → rErr.x19 = a.futPtr → rErr.x20 = a.pollSretPtr →
      rErr.x27 = (rb0.sp - 0xcf0#64) + 0x220#64 → rErr.x23 = wSpe →
      rErr.x22.truncate 32 = word32OfBytesLE bs40 0 → SimdV10To15Eq rb0 rErr →
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x3558#64)
        (MdpErr3558Pre m a rb0 rErr rem pa sa wSpe bs40 [] curr' ctx Frame) post) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x1558#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
        ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] curr' ∗
        ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗ ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗
        MdpPpiEnv pl a ∗ KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗ ptsToUninit (a.futPtr + 0x3d8#64) 0x20 ∗
        ptsToUninit (a.futPtr + 0x488#64) 0x69 ∗ ptsToU8 (a.futPtr + 0x4f1#64) .full 0#8 ∗ ptsToUninit (a.futPtr + 0x4f2#64) 1 ∗
        ptsToUninit (a.futPtr + 0x4f3#64) 0x225 ∗ KemKeyPairOwn m.Block (a.futPtr + 0x718#64) .full kpkPub kpkSec ∗
        ptsToUninit (a.futPtr + 0x738#64) 0xa0 ∗
        ptsToUninit spF 0x70 ∗ ptsToUninit (spF + 0x70#64) 8 ∗ ptsToUninit (spF + 0x78#64) 0x10 ∗
        ptsToUninit (spF + 0x88#64) 8 ∗ ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗
        ptsToUninit (spF + 0x98#64) 0x10 ∗ ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗
        ptsToUninit (spF + 0xb0#64) 8 ∗ ptsToU64 (spF + 0xb8#64) .full (a.futPtr + 0x390#64) ∗
        ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗ ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗
        ptsToUninit (spF + 0xd0#64) 8 ∗ ptsToUninit (spF + 0xd8#64) 0xba8 ∗
        MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap pa sa ∗
        ((ptsToU64 a.pollSretPtr .full wSpe ∗ ptsTo (a.pollSretPtr + 8#64) .full bs40) -∗
          PollReadyVecResultOwn m.Block a.pollSretPtr none) ∗ Frame) post := by
  dsimp only; set spF := rb0.sp - 0xcf0#64
  have hsp_lt : spF.toNat + 0xc80 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have _ := hspF_al
  refine reaches_with_mdpSub mdpWin1558Atom 0x1558 0 hpl hctx mdpWin1558Atom_ok rfl (by sep_frame; exact Entails.rfl) fun [_] hcode _ => ?_
  have _ := hcode
  rw [regs_eq_of_fields rb { rb with sp := spF, x19 := a.futPtr, x20 := word64OfBytesLE (bs40.drop 8) 0, x22 := wSpe, x23 := word64OfBytesLE bs40 0, x24 := word64OfBytesLE (bs40.drop 16) 0, x25 := word64OfBytesLE (bs40.drop 32) 0, x26 := spF + 0x380#64, x27 := word64OfBytesLE (bs40.drop 24) 0 } (hsp := hsp) (h19 := hx19) (h20 := hx20) (h22 := hx22) (h23 := hx23) (h24 := hx24) (h25 := hx25) (h26 := hx26) (h27 := hx27)]
  sym_steps to 0x1c; sym_bind_regs r1; exit_mdp2e_to ctx 0x1574#64
  refine reaches_forget_u64 (spF + 0xa8#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x98#64) 0x10 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xb8#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0xc0#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0xc8#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xb8#64) 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xb8#64) 16 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre (by dsimp only [ptsToU64, spF]; sep_perm)
    (mdp_ppi_err_drop_kem_1574 (Frame := Frame) (rb := r1) (w0 := wSpe) (tail40 := bs40) (prev := []) (curr := curr') (ourSpkKp := ourSpkKp) (kpkPub := kpkPub) (kpkSec := kpkSec) m a hpl hctx hrt_ctx hm hlog ha hsp0 hf_le hrem hwSpe hl40 rfl rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsimd) hcont_err)

set_option maxHeartbeats 400000 in
/-- Moves `SessionStructureOwn` (`344` B) from `spF + 1008` to `a.futPtr + 0x4f8`, stores
`a.futPtr + 0x4f8` at `a.futPtr + 0x650`, dispatches `identity_store.get_local_registration_id()`,
stores `(localRegFut, vt)` at `a.futPtr + 0x788..0x798`, and jumps to `+0x0994` (`+0x1244 -> +0x0994`). -/
theorem mdp_bob_ok_1244 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortPre Frame : SepProp}
    {rb0 rb : MachineRegs} {rem paB saB : Nat} {w0 : BitVec 64} {bs336 : List (BitVec 8)}
    {bobSd0 : ProtoSessionData} {ourSpkKp : KeyPair} {kpkPub kpkSec : List (BitVec 8)}
    {post : BitVec 64 → SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (ha : MdpFrontArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
    (hrem : 32 + m.mallocStackNeed ≤ rem) (hpa16 : mallocPhysCost 16 ≤ paB) (hsa16 : mallocSlotsCost 16 ≤ saB)
    (hl336 : bs336.length = 336)
    (hsp : rb.sp = rb0.sp - 0xcf0#64) (hx19 : rb.x19 = a.futPtr)
    (hx20 : rb.x20 = word64OfBytesLE (bs336.drop 16) 0) (hx21 : rb.x21 = w0)
    (hx22 : rb.x22 = word64OfBytesLE bs336 0) (hx23 : rb.x23 = word64OfBytesLE (bs336.drop 8) 0)
    (hx24 : rb.x24 = word64OfBytesLE (bs336.drop 24) 0) (hx25 : rb.x25 = word64OfBytesLE (bs336.drop 40) 0)
    (hx26 : rb.x26 = (rb0.sp - 0xcf0#64) + 0x380#64) (hx27 : rb.x27 = word64OfBytesLE (bs336.drop 32) 0)
    (hx28 : rb.x28 = a.cxPtr) (hx29 : rb.x29 = rb0.sp - 0x60#64) (hsimd : SimdV10To15Eq rb0 rb)
    (hok : ∀ localRegFut rLr,
      rLr.sp = rb0.sp - 0xcf0#64 → rLr.x0 = localRegFut →
      rLr.x1 = pl.atomAddr getLocalRegistrationIdFutVtAtom.id →
      rLr.x19 = a.futPtr → rLr.x20 = a.pollSretPtr → rLr.x21 = a.futPtr + 0x390#64 →
      rLr.x25 = a.futPtr + 0x4f2#64 → rLr.x26 = (rb0.sp - 0xcf0#64) + 0x380#64 →
      rLr.x27 = a.futPtr + 0x398#64 → rLr.x28 = a.cxPtr → rLr.x29 = rb0.sp - 0x60#64 →
      SimdV10To15Eq rb0 rLr →
      let spF := rb0.sp - 0xcf0#64
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x0994#64)
        (ctx ∗ regsOwn rLr ∗ StackBelow spF rem ∗ MdpPpiEnv pl a ∗
          KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗ ptsToUninit (a.futPtr + 0x3d8#64) 0x20 ∗
          SessionStructureOwn m.Block (a.futPtr + 0x4f8#64) .full bobSd0 ∗
          ptsToU64 (a.futPtr + 0x650#64) .full (a.futPtr + 0x4f8#64) ∗
          ptsToUninit (a.futPtr + 0x658#64) 0xc0 ∗
          KemKeyPairOwn m.Block (a.futPtr + 0x718#64) .full kpkPub kpkSec ∗
          ptsToUninit (a.futPtr + 0x738#64) 0x50 ∗
          ptsToU64 (a.futPtr + 0x788#64) .full localRegFut ∗
          ptsToU64 (a.futPtr + 0x790#64) .full (pl.atomAddr getLocalRegistrationIdFutVtAtom.id) ∗
          ptsToUninit (a.futPtr + 0x798#64) 0x40 ∗
          BoxedFuture16SelfOwn m.Block localRegFut a.identityStorePtr 0#8 ∗
          ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗
          ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗
          ptsToU64 (spF + 0xb8#64) .full (a.futPtr + 0x390#64) ∗
          ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗
          ptsToUninit (spF + 0x3f0#64) 344 ∗ ptsToUninit (spF + 0xaa0#64) 288 ∗
          m.Heap (paB - mallocPhysCost 16) (saB - mallocSlotsCost 16) ∗ Frame) post) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x1244#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ MdpPpiEnv pl a ∗
        KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗ ptsToUninit (a.futPtr + 0x3d8#64) 0x20 ∗
        ptsToUninit (a.futPtr + 0x4f8#64) 0x158 ∗ ptsToUninit (a.futPtr + 0x650#64) 8 ∗
        ptsToUninit (a.futPtr + 0x658#64) 0xc0 ∗
        KemKeyPairOwn m.Block (a.futPtr + 0x718#64) .full kpkPub kpkSec ∗
        ptsToUninit (a.futPtr + 0x738#64) 0x50 ∗ ptsToUninit (a.futPtr + 0x788#64) 8 ∗
        ptsToUninit (a.futPtr + 0x790#64) 8 ∗ ptsToUninit (a.futPtr + 0x798#64) 0x40 ∗
        ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗
        ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗
        ptsToU64 (spF + 0xb8#64) .full (a.futPtr + 0x390#64) ∗
        ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗
        ptsToU64 (spF + 0x3f0#64) .full w0 ∗ ptsTo (spF + 0x3f8#64) .full bs336 ∗
        ptsToUninit (spF + 0xaa0#64) 288 ∗
        ((ptsToU64 (a.futPtr + 0x4f8#64) .full w0 ∗ ptsTo (a.futPtr + 0x500#64) .full bs336) -∗
          SessionStructureOwn m.Block (a.futPtr + 0x4f8#64) .full bobSd0) ∗
        m.Heap paB saB ∗ Frame) post := by
  dsimp only [MdpPpiEnv]; set spF := rb0.sp - 0xcf0#64
  have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hsp_lt : spF.toNat + 0xc80 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h336_sp : ∀ p : BitVec 64, ptsTo p .full bs336 =
      (ptsToU64 p .full (word64OfBytesLE bs336 0) ∗ ptsToU64 (p + 8#64) .full (word64OfBytesLE (bs336.drop 8) 0) ∗
        ptsToU64 (p + 16#64) .full (word64OfBytesLE (bs336.drop 16) 0) ∗ ptsToU64 (p + 24#64) .full (word64OfBytesLE (bs336.drop 24) 0) ∗
        ptsToU64 (p + 32#64) .full (word64OfBytesLE (bs336.drop 32) 0) ∗ ptsToU64 (p + 40#64) .full (word64OfBytesLE (bs336.drop 40) 0) ∗
        ptsTo (p + 48#64) .full (bs336.drop 48)) := fun p => by
    rw [split_ptsTo_word64 p (n := 328) hl336, split_ptsTo_word64 (p + 8#64) (n := 320) (by simp [hl336]),
      split_ptsTo_word64 ((p + 8#64) + 8#64) (n := 312) (by simp [hl336]), split_ptsTo_word64 (((p + 8#64) + 8#64) + 8#64) (n := 304) (by simp [hl336]),
      split_ptsTo_word64 ((((p + 8#64) + 8#64) + 8#64) + 8#64) (n := 296) (by simp [hl336]), split_ptsTo_word64 (((((p + 8#64) + 8#64) + 8#64) + 8#64) + 8#64) (n := 288) (by simp [hl336])]
    simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
  have h4f8_sp : ptsToUninit (a.futPtr + 0x4f8#64) 0x158 =
      (ptsToUninit (a.futPtr + 0x4f8#64) 8 ∗ ptsToUninit (a.futPtr + 0x500#64) 8 ∗ ptsToUninit (a.futPtr + 0x508#64) 8 ∗ ptsToUninit (a.futPtr + 0x510#64) 8 ∗
        ptsToUninit (a.futPtr + 0x518#64) 8 ∗ ptsToUninit (a.futPtr + 0x520#64) 8 ∗ ptsToUninit (a.futPtr + 0x528#64) 8 ∗ ptsToUninit (a.futPtr + 0x530#64) 288) := by
    rw [split_uninit (a.futPtr + 0x4f8#64) 8 336 0x158, show (a.futPtr + 0x4f8#64) + 8#64 = a.futPtr + 0x500#64 by bv_omega,
      split_uninit (a.futPtr + 0x500#64) 8 328 336, show (a.futPtr + 0x500#64) + 8#64 = a.futPtr + 0x508#64 by bv_omega,
      split_uninit (a.futPtr + 0x508#64) 8 320 328, show (a.futPtr + 0x508#64) + 8#64 = a.futPtr + 0x510#64 by bv_omega,
      split_uninit (a.futPtr + 0x510#64) 8 312 320, show (a.futPtr + 0x510#64) + 8#64 = a.futPtr + 0x518#64 by bv_omega,
      split_uninit (a.futPtr + 0x518#64) 8 304 312, show (a.futPtr + 0x518#64) + 8#64 = a.futPtr + 0x520#64 by bv_omega,
      split_uninit (a.futPtr + 0x520#64) 8 296 304, show (a.futPtr + 0x520#64) + 8#64 = a.futPtr + 0x528#64 by bv_omega,
      split_uninit (a.futPtr + 0x528#64) 8 288 296, show (a.futPtr + 0x528#64) + 8#64 = a.futPtr + 0x530#64 by bv_omega]
  have hs_sp := h336_sp (spF + 0x3f8#64); simp only [BitVec.add_assoc, BitVec.reduceAdd] at hs_sp
  sep_rw [Entails.of_eq hs_sp]; sep_rw [Entails.of_eq h4f8_sp]
  have hmc_len : (bs336.drop 48).length = (BitVec.zeroExtend 64 (BitVec.truncate 32 288#64)).toNat := by simp [hl336]
  have hmc_aa0 : (spF + 2720#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 288#64)).toNat ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hmc_428 : (spF + 1064#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 288#64)).toNat ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hmc_530 : (a.futPtr + 1328#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 288#64)).toNat ≤ 2 ^ 64 := by bv_omega
  refine reaches_pers_extract (vt_slot_get_local_reg hctx) (hk := ?_)
  refine reaches_with_mdpSub mdpWin1090Atom 0x1090 0x1b4 hpl hctx mdpWin1090Atom_ok rfl (by sep_frame; exact Entails.rfl) fun [_] hcode hven => ?_
  have _ := hcode; have hv1c4 := hven mdpWin1090Atom.id 0x1c4; have hv1f0 := hven mdpWin1090Atom.id 0x1f0; have _ := hv1c4; have _ := hv1f0
  rw [regs_eq_of_fields rb { rb with sp := spF, x19 := a.futPtr, x20 := word64OfBytesLE (bs336.drop 16) 0, x21 := w0, x22 := word64OfBytesLE bs336 0, x23 := word64OfBytesLE (bs336.drop 8) 0, x24 := word64OfBytesLE (bs336.drop 24) 0, x25 := word64OfBytesLE (bs336.drop 40) 0, x26 := spF + 0x380#64, x27 := word64OfBytesLE (bs336.drop 32) 0, x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 } (hsp := hsp) (h19 := hx19) (h20 := hx20) (h21 := hx21) (h22 := hx22) (h23 := hx23) (h24 := hx24) (h25 := hx25) (h26 := hx26) (h27 := hx27) (h28 := hx28) (h29 := hx29)]
  sym_steps
  sym_call (liftMdpSymOk mdpWin1090Atom 0x1090 (hrm_memcpy_uninit_ok .full (bs336.drop 48) hpl hctx))
  sym_bind_regs rM1; have hsimdM1 : SimdV10To15Eq rb0 rM1 := simdV10To15Eq_upd (simdV10To15Eq_step hsimd ‹CalleeSavedPreserved _ _›)
  sym_steps
  sym_call (liftMdpSymOk mdpWin1090Atom 0x1090 (hrm_memcpy_uninit_ok .full (bs336.drop 48) hpl hctx))
  sym_bind_regs rM2; have hsimdM2 : SimdV10To15Eq rb0 rM2 := simdV10To15Eq_upd (simdV10To15Eq_step hsimdM1 ‹CalleeSavedPreserved _ _›)
  have hd_jn := (h336_sp (a.futPtr + 0x500#64)).symm; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hd_jn
  sep_rw [Entails.of_eq hd_jn]
  refine reaches_apply_sub (sepImp_mp_swap (ptsToU64 (a.futPtr + 0x4f8#64) .full w0 ∗ ptsTo (a.futPtr + 0x500#64) .full bs336) (SessionStructureOwn m.Block (a.futPtr + 0x4f8#64) .full bobSd0)) (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x208; sym_step; sym_bind_regs rCallLr
  have hsimdCL : SimdV10To15Eq rb0 rCallLr := simdV10To15Eq_upd hsimdM2
  refine reaches_blr_call (rb := rCallLr) (cap := rem) (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin1090Atom.id 0x1090).atomAddr mdpWin1090Atom.id + 0x20c#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _) (hs.get_local_reg_ok a.identityStorePtr paB saB)) hspF_al rfl (by dsimp [getLocalRegistrationIdSpec, boxed16SelfTraitSpec]; omega)
    (by rw [show rCallLr.sp = spF from rfl]; dsimp only [getLocalRegistrationIdSpec, boxed16SelfTraitSpec]; rw [pure_eq_emp ⟨rfl, hpa16, hsa16⟩, emp_sepConj]; sep_frame; try exact Entails.rfl) fun rLr1 hcsLr1 => ?_
  rw [show rCallLr.sp = spF from rfl]; dsimp only [getLocalRegistrationIdSpec, boxed16SelfTraitSpec]; sym_open_inv as ⟨hvt_lr⟩
  have hsimdLr1 : SimdV10To15Eq rb0 rLr1 := simdV10To15Eq_step hsimdCL hcsLr1
  rw [regs_eq_of_fields rLr1 { rLr1 with sp := spF, x1 := pl.atomAddr getLocalRegistrationIdFutVtAtom.id, x19 := a.futPtr, x26 := spF + 0x380#64, x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 } (hsp := hcsLr1.sp_eq) (h1 := hvt_lr) (h19 := hcsLr1.x19_eq) (h26 := hcsLr1.x26_eq) (h28 := hcsLr1.x28_eq) (h29 := hcsLr1.x29_eq)]
  sym_steps; sym_bind_regs rOut; exit_mdp2e_to ctx 0x0994#64
  sep_rw [Entails.of_eq hs_sp.symm]
  refine reaches_forget_u64 (spF + 0x3f0#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_ptsTo_len (spF + 0x3f8#64) (bs := bs336) 336 hl336 (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x3f0#64) 8 336 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 2720#64) (bs := bs336.drop 48) 288 (by simp [hl336]) (by sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre (by dsimp only [MdpPpiEnv, ptsToU64, spF]; sep_perm)
    (hok rLr1.x0 rOut rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsimdLr1))

@[simp] theorem word128_leBytes128_pair_0 (x y : BitVec 128) :
    word128OfBytesLE (leBytes128 x ++ leBytes128 y) 0 = x := by
  have h : leBytes128 (word128OfBytesLE (leBytes128 x ++ leBytes128 y) 0) = leBytes128 x := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp), List.drop_zero, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  simpa only [AtomSep.Pure.word128OfBytesLE_leBytes128] using congrArg (fun bs => word128OfBytesLE bs 0) h

@[simp] theorem word128_leBytes128_pair_16 (x y : BitVec 128) :
    word128OfBytesLE (leBytes128 x ++ leBytes128 y) 16 = y := by
  have h : leBytes128 (word128OfBytesLE (leBytes128 x ++ leBytes128 y) 16) = leBytes128 y := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp), List.drop_append, List.drop_eq_nil_of_le (by simp)]; simp
  simpa only [AtomSep.Pure.word128OfBytesLE_leBytes128] using congrArg (fun bs => word128OfBytesLE bs 0) h

theorem pack_recipientParams (block : BitVec 64 → Nat → SepProp) (futPtr ctPtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey) (kpkPub kpkSec : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool) (pad6 : List (BitVec 8))
    (hfut_lt : futPtr.toNat + 0x7d8 ≤ 2 ^ 64) (hl6 : pad6.length = 6) :
    (ptsTo (futPtr + 1624#64) .full ourIk.publicKey.bytes.toList ∗ ptsTo (futPtr + 1656#64) .full ourIdSk.bytes.toList ∗
      ptsTo (futPtr + 1688#64) .full ourSpkKp.publicKey.bytes.toList ∗ ptsTo (futPtr + 1720#64) .full ourSpkKp.privateKey.bytes.toList ∗
      ptsTo (futPtr + 1752#64) .full theirIk.publicKey.bytes.toList ∗ ptsTo (futPtr + 1784#64) .full theirEk.bytes.toList ∗
      KemKeyPairOwn block (futPtr + 0x718#64) .full kpkPub kpkSec ∗ ptsToU64 (futPtr + 1848#64) .full (ctPtr + 0x90#64) ∗
      OptKeyPairAt (futPtr + 0x740#64) .full ourOpkKp ∗
      ptsTo (futPtr + 1921#64) .full [BitVec.truncate 8 (if selfSess then 1#64 else 0#64)] ∗
      ptsTo (futPtr + 1922#64) .full pad6) ⊢
      RecipientParamsOwn block (futPtr + 0x658#64) (ctPtr + 0x90#64) .full
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess := by
  have hsb : BitVec.truncate 8 (if selfSess then 1#64 else 0#64) = if selfSess then 1#8 else 0#8 := by cases selfSess <;> rfl
  rw [hsb]; unfold RecipientParamsOwn; refine Entails.trans ?_ (sepExists_intro _ pad6)
  dsimp only [IdentityKeyPairAt, KeyPairAt, IdentityKeyAt, PublicKeyAt, PrivateKeyAt, ptsToU8]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  repeat rw [pure_eq_emp (by first | exact ⟨by bv_omega, hl6⟩ | bv_omega)]
  simp only [emp_sepConj]; sep_perm

set_option maxHeartbeats 400000 in
/-- First half of Bob staging (`+0x1090 -> +0x1194`, i.e., `mdpWin1090Atom` `+0x00 -> +0x104`):
reassembles `(ourIk, ourIdSk)` at `a.futPtr + 0x798`, stages all `RecipientParameters` fields onto
`spF + 0x3f0..0xaa0`, runs `IdentityKey::is_same_account`, and forgets `a.futPtr + 0x3d8, 0x4b0, 0x798`
and temporary stack slots (`spF + 0x70, 0x88, 0xb0, 0xd0, 0x3d8, 0xc00`). -/
theorem mdp_stage_bob_pre_1090 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) [SepPersistent ctx]
    [SepPersistent (CodeAtomLoaded mdpWin1090Atom (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin1090Atom.id 0x1090) ∗ ctx)]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {abortPre : SepProp}
    (hp : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (rb0 r : MachineRegs) (spF : BitVec 64) (rem : Nat)
    (dqCt dqLoc dqRem : Dfrac) (lName rName : List (BitVec 8)) (lDev rDev : BitVec 8)
    (pm : PreKeySignalMessage) (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (kemBs opkBs : List (BitVec 8)) (hlKem : kemBs.length = 32) (hlOpk : opkBs.length = 65)
    (a0 a1 a2 a3 a4 a5 a6 a63 : BitVec 8) (skHead7 : List (BitVec 8))
    (wMid0 wMid1 wMid2 wMid3 wMid4 wMid5 w55 : BitVec 64)
    (hfold_ik : (ptsTo (a.futPtr + 0x798#64) .full [a0, a1, a2, a3, a4, a5, a6] ∗
      ptsToU64 ((a.futPtr + 0x798#64) + 7#64) .full wMid0 ∗ ptsToU64 ((a.futPtr + 0x798#64) + 15#64) .full wMid1 ∗
      ptsToU64 ((a.futPtr + 0x798#64) + 23#64) .full wMid2 ∗ ptsToU64 ((a.futPtr + 0x798#64) + 31#64) .full wMid3) ⊢
      ptsTo (a.futPtr + 0x798#64) .full ourIk.publicKey.bytes.toList ∗ ptsTo ((a.futPtr + 0x798#64) + 32#64) .full skHead7)
    (hfold_sk : (ptsTo ((a.futPtr + 0x798#64) + 32#64) .full skHead7 ∗
      ptsToU64 ((a.futPtr + 0x798#64) + 39#64) .full wMid4 ∗ ptsToU64 ((a.futPtr + 0x798#64) + 47#64) .full wMid5 ∗
      ptsToU64 ((a.futPtr + 0x798#64) + 55#64) .full w55 ∗ ptsToU8 ((a.futPtr + 0x798#64) + 63#64) .full a63) ⊢
      ptsTo ((a.futPtr + 0x798#64) + 32#64) .full ourIdSk.bytes.toList)
    (hpl : CliHrmPlacement pl) (ha : MdpFrontArgsValid a)
    (_hsp_lt : spF.toNat + 0xc90 ≤ 2 ^ 64) (hspF_al : spF.toNat % 16 = 0) (hrem : 1184 ≤ rem)
    (hr_sp : r.sp = spF) (hr_19 : r.x19 = a.futPtr) (hr_20 : r.x20 = a.pollSretPtr)
    (hr_23 : r.x23 = wMid1) (hr_24 : r.x24 = a.futPtr + 0x2c8#64)
    (hr_26 : r.x26 = spF + 0x380#64) (hr_27 : r.x27 = wMid4)
    (hr_28 : r.x28 = a.cxPtr) (hr_29 : r.x29 = spF + 0xc90#64) (hsimd : SimdV10To15Eq rb0 r) :
    let plS := shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin1090Atom.id 0x1090
    Reaches onExit (plS.atomAddr mdpWin1090Atom.id + 0#64)
      ((CodeAtomLoaded mdpWin1090Atom plS ∗ ctx) ∗ regsOwn r ∗ StackBelow spF rem ∗ MdpPpiEnv pl a ∗
        KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗
        ptsTo (a.futPtr + 0x3d8#64) .full kemBs ∗
        ptsToU64 (a.futPtr + 0x488#64) .full (a.ctPtr + 0x90#64) ∗
        ptsTo (a.futPtr + 0x4b0#64) .full opkBs ∗
        ptsToU8 (a.futPtr + 0x4f1#64) .full 1#8 ∗
        ptsToUninit (a.futPtr + 0x798#64) 0x40 ∗
        CliAddressOwn m.Block a.localAddrPtr dqLoc lName lDev ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev ∗
        PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗
        IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey ∗
        ptsToU64 (spF + 0x70#64) .full wMid0 ∗ ptsToU64 (spF + 0x88#64) .full wMid2 ∗
        ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗ ptsToU64 (spF + 0xb0#64) .full wMid5 ∗
        ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗ ptsToU64 (spF + 0xd0#64) .full wMid3 ∗
        ptsTo (spF + 0x3d8#64) .full [a0, a1, a2, a3, a4, a5, a6] ∗
        ptsToUninit (spF + 0x3f0#64) 65 ∗ ptsToUninit (spF + 0x570#64) 32 ∗
        ptsToUninit (spF + 0x6b0#64) 32 ∗ ptsToUninit (spF + 0x7f0#64) 32 ∗
        ptsToUninit (spF + 0x940#64) 64 ∗ ptsToUninit (spF + 0xaa0#64) 64 ∗
        ptsToU64 (spF + 0xc00#64) .full w55 ∗ ptsToU8 (spF + 0xc08#64) .full a63)
      (fun pc' => ⌜pc' = plS.atomAddr mdpWin1090Atom.id + 0x104#64⌝ ∗
        ∃ₛ rSa, ⌜rSa.sp = spF ∧
          rSa.x0 = (if isSameAccountBool ourIk lName pm.identityKey rName then 1#64 else 0#64) ∧
          rSa.x19 = a.futPtr ∧ rSa.x21 = a.ctPtr + 0x90#64 ∧
          rSa.x22 = spF + 2720#64 ∧ rSa.x23 = spF + 2368#64 ∧ rSa.x24 = a.futPtr + 0x398#64 ∧
          rSa.x26 = spF + 0x380#64 ∧ rSa.x28 = a.cxPtr ∧ rSa.x29 = spF + 0xc90#64 ∧
          SimdV10To15Eq rb0 rSa⌝ ∗
        regsOwn rSa ∗ StackBelow spF rem ∗ MdpPpiEnv pl a ∗
        KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗ ptsToUninit (a.futPtr + 0x3d8#64) 0x20 ∗
        ptsToU64 (a.futPtr + 0x488#64) .full (a.ctPtr + 0x90#64) ∗
        ptsToUninit (a.futPtr + 0x4b0#64) 65 ∗ ptsToU8 (a.futPtr + 0x4f1#64) .full 0#8 ∗
        ptsToUninit (a.futPtr + 0x798#64) 0x40 ∗
        CliAddressOwn m.Block a.localAddrPtr dqLoc lName lDev ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev ∗
        PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗
        IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey ∗
        ptsToUninit (spF + 0x70#64) 8 ∗ ptsToUninit (spF + 0x88#64) 8 ∗
        ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗ ptsToUninit (spF + 0xb0#64) 8 ∗
        ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗ ptsToUninit (spF + 0xd0#64) 8 ∗
        ptsToUninit (spF + 0x3d8#64) 7 ∗
        ptsToU128 (spF + 1008#64) .full (word128OfBytesLE opkBs 0) ∗
        ptsTo (spF + 1024#64) .full (leBytes128 (word128OfBytesLE (opkBs.drop 16) 0) ++ leBytes128 (word128OfBytesLE (opkBs.drop 32) 0)) ∗
        ptsToU128 (spF + 1056#64) .full (word128OfBytesLE (opkBs.drop 48) 0) ∗
        ptsToU8 (spF + 1072#64) .full (opkBs.getD 64 0#8) ∗
        ptsTo (spF + 1392#64) .full kemBs ∗
        ptsTo (spF + 1712#64) .full pm.identityKey.publicKey.bytes.toList ∗
        ptsToU128 (spF + 2032#64) .full (word128OfBytesLE pm.baseKey.bytes.toList 0) ∗
        ptsToU128 (spF + 2048#64) .full (word128OfBytesLE (pm.baseKey.bytes.toList.drop 16) 0) ∗
        ptsTo (spF + 2368#64) .full ourIk.publicKey.bytes.toList ∗
        ptsTo (spF + 2400#64) .full ourIdSk.bytes.toList ∗
        ptsTo (spF + 2720#64) .full ourSpkKp.publicKey.bytes.toList ∗
        ptsTo (spF + 2752#64) .full ourSpkKp.privateKey.bytes.toList ∗
        ptsToUninit (spF + 0xc00#64) 9) := by
  dsimp only; let plS := shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin1090Atom.id 0x1090
  have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1; have _ := hspF_al; have _ := hrem
  have hcode : CodeAtomLoaded mdpWin1090Atom plS ∗ ctx ⊢ CodeAtomLoaded mdpWin1090Atom plS := sepConj_elim_left _ _
  have hv100 := shiftAtomPl_no_veneers (parentId := messageDecryptPrekeyClosureAtom.id) (subId := mdpWin1090Atom.id) (startOff := 0x1090) hpl.no_veneers mdpWin1090Atom.id 0x100
  have _ := hcode; have _ := hv100
  (conv => arg 3; dsimp only [MdpPpiEnv, KeyPairAt, IdentityKeyAt, PublicKeyAt, PrivateKeyAt])
  sym_open_inv as ⟨_, _, _, hb_bk, hb_ik⟩
  refine reaches_apply_sub (cliAddressOwn_to_protocolAddressOwn m.Block a.localAddrPtr dqLoc lName lDev) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨lDev32, hlDev⟩
  refine reaches_apply_sub (cliAddressOwn_to_protocolAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨rDev32, hrDev⟩
  have h798_sp : ptsToUninit (a.futPtr + 0x798#64) 0x40 =
      (ptsToUninit (a.futPtr + 0x798#64) 7 ∗ ptsToUninit (a.futPtr + 1951#64) 8 ∗ ptsToUninit (a.futPtr + 1959#64) 8 ∗ ptsToUninit (a.futPtr + 1967#64) 8 ∗ ptsToUninit (a.futPtr + 1975#64) 8 ∗ ptsToUninit (a.futPtr + 1983#64) 8 ∗ ptsToUninit (a.futPtr + 1991#64) 8 ∗ ptsToUninit (a.futPtr + 1999#64) 8 ∗ ptsToUninit (a.futPtr + 2007#64) 1) := by
    rw [split_uninit (a.futPtr + 0x798#64) 7 57 0x40, show (a.futPtr + 0x798#64) + 7#64 = a.futPtr + 1951#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd], split_uninit (a.futPtr + 1951#64) 8 49 57, show (a.futPtr + 1951#64) + 8#64 = a.futPtr + 1959#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd], split_uninit (a.futPtr + 1959#64) 8 41 49, show (a.futPtr + 1959#64) + 8#64 = a.futPtr + 1967#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd], split_uninit (a.futPtr + 1967#64) 8 33 41, show (a.futPtr + 1967#64) + 8#64 = a.futPtr + 1975#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd], split_uninit (a.futPtr + 1975#64) 8 25 33, show (a.futPtr + 1975#64) + 8#64 = a.futPtr + 1983#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd], split_uninit (a.futPtr + 1983#64) 8 17 25, show (a.futPtr + 1983#64) + 8#64 = a.futPtr + 1991#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd], split_uninit (a.futPtr + 1991#64) 8 9 17, show (a.futPtr + 1991#64) + 8#64 = a.futPtr + 1999#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd], split_uninit (a.futPtr + 1999#64) 8 1 9, show (a.futPtr + 1999#64) + 8#64 = a.futPtr + 2007#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd]]
  have h3f0_sp : ptsToUninit (spF + 0x3f0#64) 65 = (ptsToUninit (spF + 1008#64) 16 ∗ ptsToUninit (spF + 1024#64) 32 ∗ ptsToUninit (spF + 1056#64) 16 ∗ ptsToUninit (spF + 1072#64) 1) := by
    rw [show spF + 0x3f0#64 = spF + 1008#64 from rfl, split_uninit (spF + 1008#64) 16 49 65, show (spF + 1008#64) + 16#64 = spF + 1024#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd], split_uninit (spF + 1024#64) 32 17 49, show (spF + 1024#64) + 32#64 = spF + 1056#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd], split_uninit (spF + 1056#64) 16 1 17, show (spF + 1056#64) + 16#64 = spF + 1072#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd]]
  have h7f0_sp : ptsToUninit (spF + 0x7f0#64) 32 = (ptsToUninit (spF + 2032#64) 16 ∗ ptsToUninit (spF + 2048#64) 16) := by
    rw [show spF + 0x7f0#64 = spF + 2032#64 from rfl, split_uninit (spF + 2032#64) 16 16 32, show (spF + 2032#64) + 16#64 = spF + 2048#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd]]
  have h940_sp : ptsToUninit (spF + 0x940#64) 64 = (ptsToUninit (spF + 2368#64) 32 ∗ ptsToUninit (spF + 2400#64) 32) := by
    rw [show spF + 0x940#64 = spF + 2368#64 from rfl, split_uninit (spF + 2368#64) 32 32 64, show (spF + 2368#64) + 32#64 = spF + 2400#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd]]
  have haa0_sp : ptsToUninit (spF + 0xaa0#64) 64 = (ptsToUninit (spF + 2720#64) 32 ∗ ptsToUninit (spF + 2752#64) 32) := by
    rw [show spF + 0xaa0#64 = spF + 2720#64 from rfl, split_uninit (spF + 2720#64) 32 32 64, show (spF + 2720#64) + 32#64 = spF + 2752#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd]]
  have hopk_s := split_ptsTo65_qwords4_u8 (a.futPtr + 0x4b0#64) hlOpk
  have hbk_s := split_ptsTo32_dq (a.ctPtr + 0xa8#64) dqCt (bs := pm.baseKey.bytes.toList) pm.baseKey.bytes.2
  have hik_s := split_ptsTo32_dq (a.ctPtr + 0xc8#64) dqCt (bs := pm.identityKey.publicKey.bytes.toList) pm.identityKey.publicKey.bytes.2
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hfold_ik hfold_sk hopk_s hbk_s hik_s
  sep_rw [Entails.of_eq h798_sp]; sep_rw [Entails.of_eq h3f0_sp]; sep_rw [Entails.of_eq h7f0_sp]
  sep_rw [Entails.of_eq h940_sp]; sep_rw [Entails.of_eq haa0_sp]
  sep_rw [Entails.of_eq hopk_s]; sep_rw [Entails.of_eq hbk_s]; sep_rw [Entails.of_eq hik_s]
  refine reaches_materialize_uninit (a.futPtr + 0x798#64) 7 (by sep_frame; exact Entails.rfl) fun d7 hd7 => ?_
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, rfl⟩ := obtain_bytes7 hd7
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [regs_eq_of_fields r { r with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x23 := wMid1, x24 := a.futPtr + 0x2c8#64, x26 := spF + 0x380#64, x27 := wMid4, x28 := a.cxPtr, x29 := spF + 0xc90#64 } (hsp := hr_sp) (h19 := hr_19) (h20 := hr_20) (h23 := hr_23) (h24 := hr_24) (h26 := hr_26) (h27 := hr_27) (h28 := hr_28) (h29 := hr_29)]
  sym_steps to 0x6c
  simp only [AtomSep.Pure.readSlice, AtomSep.Pure.writeSlice, leBytes32_word32_4, List.take, List.drop]
  refine reaches_apply_sub hfold_ik (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x94
  refine reaches_apply_sub hfold_sk (by dsimp only [ptsToU64, ptsToU8]; sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x100
  sep_rw [Entails.of_eq hik_s.symm]; sep_rw [Entails.of_eq hbk_s.symm]
  have hik_o : ptsTo (a.futPtr + 1944#64) .full ourIk.publicKey.bytes.toList ⊢ IdentityKeyAt (a.futPtr + 1944#64) .full ourIk := by
    dsimp only [IdentityKeyAt, PublicKeyAt]; rw [pure_eq_emp (by bv_omega), emp_sepConj]; exact Entails.rfl
  have hik_t : ptsTo (a.ctPtr + 200#64) dqCt pm.identityKey.publicKey.bytes.toList ⊢ IdentityKeyAt (a.ctPtr + 200#64) dqCt pm.identityKey := by
    dsimp only [IdentityKeyAt, PublicKeyAt]; rw [pure_eq_emp hb_ik, emp_sepConj]; exact Entails.rfl
  have hpack_spk : (ptsTo (a.futPtr + 0x398#64) .full ourSpkKp.publicKey.bytes.toList ∗ ptsTo (a.futPtr + 952#64) .full ourSpkKp.privateKey.bytes.toList) ⊢ KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp := by
    dsimp only [KeyPairAt, PublicKeyAt, PrivateKeyAt]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    repeat rw [pure_eq_emp (by bv_omega)]
    simp only [emp_sepConj]; exact Entails.rfl
  have hpack_bk : ptsTo (a.ctPtr + 0xa8#64) dqCt pm.baseKey.bytes.toList ⊢ PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey := by
    dsimp only [PublicKeyAt]; rw [pure_eq_emp hb_bk, emp_sepConj]; exact Entails.rfl
  refine reaches_apply_sub hik_o (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub hik_t (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub hpack_spk (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub hpack_bk (by sep_frame; exact Entails.rfl) ?_
  sym_call (liftMdpSymOk mdpWin1090Atom 0x1090 (hp.identity_key_same_account_ok (a.futPtr + 1944#64) a.localAddrPtr (a.ctPtr + 200#64) a.remoteAddrPtr .full dqLoc dqCt dqRem ourIk lName lDev32 pm.identityKey rName rDev32))
  sym_bind_regs rSa; have hcsSa := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨hx0_sa⟩
  have hsimdSa : SimdV10To15Eq rb0 rSa := simdV10To15Eq_upd (simdV10To15Eq_step hsimd hcsSa)
  refine reaches_apply_sub (Entails.trans (protocolAddressOwn_to_cliAddressOwn m.Block a.localAddrPtr dqLoc lName lDev32) (by rw [hlDev]; exact Entails.rfl)) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (Entails.trans (protocolAddressOwn_to_cliAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev32) (by rw [hrDev]; exact Entails.rfl)) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (a.futPtr + 0x3d8#64) (bs := kemBs) 32 hlKem (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (a.futPtr + 1200#64) (bs := leBytes128 (word128OfBytesLE opkBs 0)) 16 rfl (by (try dsimp only [ptsToU128]); sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (a.futPtr + 1216#64) (bs := leBytes128 (word128OfBytesLE (opkBs.drop 16) 0)) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (a.futPtr + 1232#64) (bs := leBytes128 (word128OfBytesLE (opkBs.drop 32) 0)) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (a.futPtr + 1248#64) (bs := leBytes128 (word128OfBytesLE (opkBs.drop 48) 0)) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u8 (a.futPtr + 1264#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x4b0#64) 16 16 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x4b0#64) 32 16 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x4b0#64) 48 16 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x4b0#64) 64 1 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_reloc (reloc_idKey .full ourIk) (a.futPtr + 1944#64) (by bv_omega) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (a.futPtr + 1976#64) (bs := ourIdSk.bytes.toList) 32 ourIdSk.bytes.2 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x798#64) 32 32 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x70#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0x88#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0xb0#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0xd0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x3d8#64) (bs := [a0, a1, a2, a3, a4, a5, a6]) 7 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xc00#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u8 (spF + 0xc08#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xc00#64) 8 1 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre ?_ (Reaches.refl onExit _ _)
  refine Entails.trans ?_ (sepExists_intro _ rSa)
  exact pure_sepConj_intro_left ⟨rfl, by dsimp only [rSa]; exact hx0_sa, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimdSa⟩
    (Entails.trans (by
      dsimp only [MdpPpiEnv, ptsToU64, ptsToU8, ptsToU128]
      try rw [readSlice_0_32 (bs := ourIk.publicKey.bytes.toList) ourIk.publicKey.bytes.2]
      try rw [readSlice_0_32 (bs := ourIdSk.bytes.toList) ourIdSk.bytes.2]
      try rw [readSlice_0_32 (bs := ourSpkKp.publicKey.bytes.toList) ourSpkKp.publicKey.bytes.2]
      try rw [readSlice_0_32 (bs := ourSpkKp.privateKey.bytes.toList) ourSpkKp.privateKey.bytes.2]
      try rw [leBytes128_pair32_eq (bs := ourIk.publicKey.bytes.toList) ourIk.publicKey.bytes.2]
      try rw [leBytes128_pair32_eq (bs := ourIdSk.bytes.toList) ourIdSk.bytes.2]
      try rw [leBytes128_pair32_eq (bs := ourSpkKp.publicKey.bytes.toList) ourSpkKp.publicKey.bytes.2]
      try rw [leBytes128_pair32_eq (bs := ourSpkKp.privateKey.bytes.toList) ourSpkKp.privateKey.bytes.2]
      try rw [leBytes128_pair32_eq (bs := kemBs) hlKem]
      try rw [leBytes128_drop16_eq (bs := pm.identityKey.publicKey.bytes.toList) pm.identityKey.publicKey.bytes.2]
      simp only [Nat.reduceAdd, trunc8_zext64, show BitVec.truncate 8 0#64 = 0#8 from rfl]
      sep_frame; exact Entails.rfl) (sepConj_elim_left _ _))

end LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2e
