/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2b -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Protocol.Placement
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
import LibsignalBinary.Proofs.Cli.StoresDropSpe
import LibsignalBinary.Proofs.Cli.HandshakeBase
import LibsignalBinary.Proofs.Cli.HandshakeDrops1
import LibsignalBinary.Proofs.Cli.RatchetDefs
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
/-!
# `message_decrypt_prekey` Stage A Part 2c (`Cli.HandshakeDecryptPrekeyFront2c`)
Proves `get_kyber_pre_key`, `kem::KeyPair::from_public_and_private`, the dummy
`"missing pq ciphertext"` error allocation + drop, and `pm.preKeyId` dispatch (`+0x0934 ->
+0x0748 / +0x0968`, plus `.err -> +0x3558`) for `messageDecryptPrekeyClosureAtom` in
[LibsignalBinary](../../../README.md).
-/
set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2c
open Arm64
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved AbiCallOk StackBelow Reaches emp regsOwn ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit fdCredit fsEntries emp_sepConj sepConj_emp sepConj_assoc sepConj_mono_left sepConj_mono_right sepConj_elim_left sepConj_elim_right sepExists_elim sepExists_intro sepExists_sepConj_left pure_sepConj_elim_left pure_sepConj_intro_left sepImp_intro ptsTo_append)
open AtomSep.ObjLink (CodeAtom CodeAtomLoaded LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustAllocSym rustDeallocSym rustNoAllocShimSym rustNoAllocShimSpec rdlAllocSpec rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30 rdlAllocSpec_frameX16 rdlAllocSpec_frameX30)
open CryptoGames.LibsignalSession (ShaCompress KeyPair)
open CryptoVerification.RecordCodecs (SignedPreKeyRecordStructure)
open CryptoGames.LibsignalSessionApi (KyberPayload PreKeySignalMessage)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Generated.Cli (lanon_003f00a79e91920624d59726495b7b90_48Atom lanon_003f00a79e91920624d59726495b7b90_49Atom lanon_f338034f43cf1bed19add95adef97012_89Atom libsignal_cli_handshake_cst16_off30Atom)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Protocol.Placement (maxLogLevelFilterSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord resultOkNeg2Word speTagBaseWord isSpeStringTag SpeRuntimeVal SignalProtocolErrorValOwn SignalProtocolErrorAnyOwn ResultNeg2AnyErrOwn RustBoxSliceOwn RustVecU8Own PublicKeyAt IdentityKeyAt KeyPairAt KemKeyPairOwn ProtoSessionData SessionRecordRawOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (decimalBytes SignedPreKeyRecordStructureOwn OptPreKeyIdAt OptKeyPairAt OptKyberPayloadOwn PreKeySignalMessageOwn PollReadyVecResultOwn DirOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (identityStoreVtAtom preKeyStoreVtAtom getIdentityKeyPairFutVtAtom getPreKeyFutVtAtom getKyberPreKeyFutVtAtom noopRetSpec noopRetSpec_frameX16 noopRetSpec_frameX30 DirValidRead SpkFileBounded oneTimeKyberDirBytes lastResortKyberDirBytes evalGetKyberPreKey PollReadySignedPreKeyResultOwn BoxedFuture16SelfOwn BoxedFuture16IdOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (boxed16SelfTraitSpec boxed16IdTraitSpec getIdentityKeyPairSpec getPreKeySpec boxed16SelfTraitSpec_frameX16 boxed16SelfTraitSpec_frameX30 boxed16IdTraitSpec_frameX16 boxed16IdTraitSpec_frameX30 getKyberPreKeyPollSpec getKyberPreKeyPollSpec_frameX16 getKyberPreKeyPollSpec_frameX30)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps CliExtStoresSpqr)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (kemKeyPairSerdeFromPubPrivSym)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (kemKeyPairOpt kemKeyPairHeapAfter kemKeyPairFromPubPrivSpec_frameX16 kemKeyPairFromPubPrivSpec_frameX30)
open LibsignalBinary.Proofs.Cli.StoresDropSpe (dropGlueSpeValSpec dropGlueSpeValSpec_frameX16 dropGlueSpeValSpec_frameX30)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (checkSubCodeAtom shiftAtomPl shiftAtomAddr shiftAtomPl_atomAddr_ne shiftAtomPl_no_veneers)
open LibsignalBinary.Proofs.Cli.RatchetDefs (mallocPhysCost_le_linear mallocSlotsCost_le_const)
open LibsignalBinary.Proofs.Cli.HandshakeBase (messageDecryptPrekeyClosureAtom handshakeDropGlueSpeAtom pack_rustVecU8Own_full_exact reaches_pure_4th reaches_pure_in_4th reaches_contradict_false)
open LibsignalBinary.Proofs.Cli.HandshakeDrops1 (handshake_drop_glue_spe_val_hrm_ok)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (pure_eq_emp)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 dealloc_no_refund_in_hrm_ctx reaches_merge_uninit)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (reloc_keyPair relocHead_speAny split_ptsTo_word64 reaches_materialize_uninit reaches_blr_call)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (reaches_forget_ptsTo_len reaches_forget_u64 reaches_forget_u8)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (reaches_apply_sub)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (MdpSavedRegs SimdV10To15Eq simdV10To15Eq_step BoxedFutRawOwn boxedFut16Id_to_raw vt_slot_get_id_kp vt_slot_get_opk hrm_ctx_lanon_89 hrm_ctx_hs_cst16_30)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1 (MdpFrontArgs MdpFrontArgsValid MdpArgsBlock MdpPpiEnv MdpErr3558Pre MdpPpiFutErrOwn MdpPpiStackErrOwn regs_eq_of_fields simdV10To15Eq_upd sepImp_mp_swap reaches_pers_extract reaches_bupd_sub reaches_with_fut_vt liftMdpSymOk liftMdpAtomOk reaches_with_mdpSub reaches_with_maxLogSub neg1_add1_ne_zero neg2_add2_ne_zero split_ptsTo_word32 split_tail40_words5 split_uninit mdp_ppi_err_at_15f8)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2a (reaches_forget_u32 reaches_bind_framed)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2b (leBytes32_word32_4 orr_wzr_trunc32 cap64_not_niche cap64_zero_iff VecTailOwn OptBlockOwn unpack_vecU8_full reaches_forget_vec_to_opt rustBoxSlice_ptr_lens reaches_step_sub reaches_cond_dealloc_sub reaches_cond_dealloc_slot)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  noopRetSpec_frameX16 noopRetSpec_frameX30
  boxed16SelfTraitSpec_frameX16 boxed16SelfTraitSpec_frameX30
  boxed16IdTraitSpec_frameX16 boxed16IdTraitSpec_frameX30
  getKyberPreKeyPollSpec_frameX16 getKyberPreKeyPollSpec_frameX30
  kemKeyPairFromPubPrivSpec_frameX16 kemKeyPairFromPubPrivSpec_frameX30
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  dropGlueSpeValSpec_frameX16 dropGlueSpeValSpec_frameX30

/-! ## 1. Sub-Atom Windows (`0x0934`, `0x0bbc`, `0x0d94`, `0x1328`, `0x1444`, `0x3604`, `0x3660`) -/
@[expose] def mdpWin0934Atom : CodeAtom :=
  { id := { unit := "__mdp_front2c", idx := 0x0934 }, align := 4, bytes := [ 0xf9400c29#32, 0x910fc3e8#32, 0xaa1c03e1#32, 0xaa1c03f4#32, 0xd63f0120#32, 0xf941fbfc#32, 0xb1000b9f#32, 0x54001361#32, 0xf94067f4#32, 0x52800088#32, 0x1400016b#32 ].flatMap leBytes32, relocs := [  ] }
set_option maxRecDepth 200000 in theorem mdpWin0934Atom_ok : checkSubCodeAtom messageDecryptPrekeyClosureAtom mdpWin0934Atom 0x934 = true := by decide
@[expose] def mdpWin0bbcAtom : CodeAtom :=
  { id := { unit := "__mdp_front2c", idx := 0x0bbc }, align := 4, bytes := [ 0xf94207e8#32, 0xf9428278#32, 0xf94213e9#32, 0xf941fff7#32, 0xf94203f6#32, 0xa908efe8#32, 0xf9420be8#32, 0xf9420ffb#32, 0xa90b57e9#32, 0xf94217e9#32, 0xf9427e75#32, 0xf9006be8#32, 0xf9400308#32, 0xf9003be9#32, 0xb4000068#32, 0xaa1503e0#32, 0xd63f0100#32, 0xf9400701#32, 0xb4000081#32, 0xf9400b02#32, 0xaa1503e0#32, 0x94000000#32, 0xb100079f#32, 0x54003880#32, 0xf9406be2#32, 0x912a83e8#32, 0xaa1703e0#32, 0xaa1603e1#32, 0xaa1b03e3#32, 0xf90057f9#32, 0x94000000#32, 0xf94553f9#32, 0xf94557f6#32, 0xf9455be9#32, 0xf9455ff5#32, 0xf94563fb#32, 0xb1000b3f#32, 0x54003fa1#32, 0x52800028#32, 0xf901ee76#32, 0x3913c668#32, 0xf901f269#32, 0xf901f675#32, 0xf901fa7b#32, 0xb40000bc#32, 0xaa1703e0#32, 0xaa1c03e1#32, 0x52800022#32, 0x94000000#32, 0xa948efe1#32, 0x910b2278#32, 0xf9406be0#32, 0xf94057f9#32, 0xb4000061#32, 0x52800022#32, 0x94000000#32, 0xf9405be1#32, 0xaa1403fc#32, 0xb4000081#32, 0xf9403be0#32, 0x52800022#32, 0x94000000#32, 0xf9423675#32, 0xf8490eb6#32, 0x94000000#32, 0x528002a0#32, 0x52800021#32, 0x94000000#32, 0xf94067f4#32, 0xb4015560#32, 0x90000008#32, 0x91000108#32, 0x52800069#32, 0x3dc00100#32, 0xf840d108#32, 0x391043e9#32, 0x90000009#32, 0xaa0003ea#32, 0xf90203e0#32, 0x3d800000#32, 0x3dc00120#32, 0xf800d008#32, 0x528002a8#32, 0xf90207e8#32, 0x3d801f40#32, 0xb4013a76#32, 0x910fc3e0#32, 0x94000000#32, 0xf9423668#32, 0xf9024675#32, 0x9000000a#32, 0x294f5509#32, 0xf9400148#32, 0x7100053f#32, 0x54014681#32, 0xf100091f#32, 0x540002c9#32 ].flatMap leBytes32, relocs := [ { offset := 0x54, kind := .call26, target := .sym rustDeallocSym false, addend := 0 }, { offset := 0x78, kind := .call26, target := .sym kemKeyPairSerdeFromPubPrivSym false, addend := 0 }, { offset := 0xc0, kind := .call26, target := .sym rustDeallocSym false, addend := 0 }, { offset := 0xdc, kind := .call26, target := .sym rustDeallocSym false, addend := 0 }, { offset := 0xf4, kind := .call26, target := .sym rustDeallocSym false, addend := 0 }, { offset := 0x100, kind := .call26, target := .sym rustNoAllocShimSym false, addend := 0 }, { offset := 0x10c, kind := .call26, target := .sym rustAllocSym false, addend := 0 }, { offset := 0x118, kind := .adrpHi21, target := .atom lanon_f338034f43cf1bed19add95adef97012_89Atom.id 0, addend := 0 }, { offset := 0x11c, kind := .addLo12, target := .atom lanon_f338034f43cf1bed19add95adef97012_89Atom.id 0, addend := 0 }, { offset := 0x130, kind := .adrpHi21, target := .atom libsignal_cli_handshake_cst16_off30Atom.id 0, addend := 0 }, { offset := 0x140, kind := .ldst128Lo12, target := .atom libsignal_cli_handshake_cst16_off30Atom.id 0, addend := 0 }, { offset := 0x15c, kind := .call26, target := .atom handshakeDropGlueSpeAtom.id 0, addend := 0 }, { offset := 0x168, kind := .adrpHi21, target := .sym maxLogLevelFilterSym false, addend := 0 }, { offset := 0x170, kind := .ldst64Lo12, target := .sym maxLogLevelFilterSym false, addend := 0 } ] }
set_option maxRecDepth 200000 in theorem mdpWin0bbcAtom_ok : checkSubCodeAtom messageDecryptPrekeyClosureAtom mdpWin0bbcAtom 0xbbc = true := by decide
@[expose] def mdpWin0d94Atom : CodeAtom :=
  { id := { unit := "__mdp_front2c", idx := 0x0d94 }, align := 4, bytes := [ 0xf9420a68#32, 0xf9420660#32, 0x2a1503e1#32, 0xf9400d08#32, 0xd63f0100#32, 0xf9405ff5#32, 0xf9027e60#32, 0xf9028261#32, 0x17fffeed#32 ].flatMap leBytes32, relocs := [  ] }
set_option maxRecDepth 200000 in theorem mdpWin0d94Atom_ok : checkSubCodeAtom messageDecryptPrekeyClosureAtom mdpWin0d94Atom 0xd94 = true := by decide
@[expose] def mdpWin1328Atom : CodeAtom :=
  { id := { unit := "__mdp_front2c", idx := 0x1328 }, align := 4, bytes := [ 0xaa1403fc#32, 0xf94067f4#32, 0xf94047ea#32, 0xaa1703eb#32, 0x1400005b#32 ].flatMap leBytes32, relocs := [  ] }
set_option maxRecDepth 200000 in theorem mdpWin1328Atom_ok : checkSubCodeAtom messageDecryptPrekeyClosureAtom mdpWin1328Atom 0x1328 = true := by decide
@[expose] def mdpWin1444Atom : CodeAtom :=
  { id := { unit := "__mdp_front2c", idx := 0x1444 }, align := 4, bytes := [ 0xf94567f8#32, 0xf90037e9#32, 0xb40000bc#32, 0xaa1703e0#32, 0xaa1c03e1#32, 0x52800022#32, 0x94000000#32, 0xf94047e1#32, 0xb4000081#32, 0xf9406be0#32, 0x52800022#32, 0x94000000#32, 0xf9405be1#32, 0xaa1403fc#32, 0xb4000081#32, 0xf9403be0#32, 0x52800022#32, 0x94000000#32, 0xf94037ea#32, 0xf94067f4#32, 0xaa1903eb#32, 0xf94057f9#32, 0xf9005bf8#32, 0xf9006bf5#32, 0xd360fec8#32, 0xd348ff75#32, 0x2a1603f7#32, 0x2a0803f6#32, 0x14000051#32 ].flatMap leBytes32, relocs := [ { offset := 0x18, kind := .call26, target := .sym rustDeallocSym false, addend := 0 }, { offset := 0x2c, kind := .call26, target := .sym rustDeallocSym false, addend := 0 }, { offset := 0x44, kind := .call26, target := .sym rustDeallocSym false, addend := 0 } ] }
set_option maxRecDepth 200000 in theorem mdpWin1444Atom_ok : checkSubCodeAtom messageDecryptPrekeyClosureAtom mdpWin1444Atom 0x1444 = true := by decide
@[expose] def mdpWin3604Atom : CodeAtom :=
  { id := { unit := "__mdp_front2c", idx := 0x3604 }, align := 4, bytes := [ 0xf100051f#32, 0x540002c9#32 ].flatMap leBytes32, relocs := [  ] }
set_option maxRecDepth 200000 in theorem mdpWin3604Atom_ok : checkSubCodeAtom messageDecryptPrekeyClosureAtom mdpWin3604Atom 0x3604 = true := by decide
@[expose] def mdpWin3660Atom : CodeAtom :=
  { id := { unit := "__mdp_front2c", idx := 0x3660 }, align := 4, bytes := [ 0xf9405ff5#32, 0x3912c27f#32, 0xf9421268#32, 0xf9420e60#32, 0xf9400d08#32, 0xd63f0100#32, 0xf9027e60#32, 0xf9028261#32, 0x17fff432#32 ].flatMap leBytes32, relocs := [  ] }
set_option maxRecDepth 200000 in theorem mdpWin3660Atom_ok : checkSubCodeAtom messageDecryptPrekeyClosureAtom mdpWin3660Atom 0x3660 = true := by decide

/-! ## 2. `get_identity_key_pair` Dispatch (`+0x3668`) & Dummy `SPE` Alloc+Drop (`+0x0cb4`) -/
private theorem kemKeyPairHeapAfter_exists {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pubBs privBs : List (BitVec 8)) (pa sa : Nat) :
    kemKeyPairHeapAfter m pubBs privBs pa sa ⊢
      ∃ₛ pa' sa' : Nat, ⌜pa - mallocPhysCost 1568 - mallocPhysCost 3168 ≤ pa' ∧ sa - mallocSlotsCost 1568 - mallocSlotsCost 3168 ≤ sa'⌝ ∗ m.Heap pa' sa' := by
  unfold kemKeyPairHeapAfter; split
  · split
    · refine Entails.trans ?_ (sepExists_intro _ (pa - mallocPhysCost 1568 - mallocPhysCost 3168))
      refine Entails.trans ?_ (sepExists_intro _ (sa - mallocSlotsCost 1568 - mallocSlotsCost 3168))
      rw [pure_eq_emp ⟨Nat.le_refl _, Nat.le_refl _⟩, emp_sepConj]; exact Entails.rfl
    · refine Entails.trans ?_ (sepExists_intro _ (pa - mallocPhysCost 1568 + VerifiedLibraries.Mallocng.Pure.freePhysRefund 1568))
      refine Entails.trans ?_ (sepExists_intro _ (sa - mallocSlotsCost 1568))
      rw [pure_eq_emp ⟨by omega, by omega⟩, emp_sepConj]; exact Entails.rfl
  · refine Entails.trans ?_ (sepExists_intro _ pa); refine Entails.trans ?_ (sepExists_intro _ sa)
    rw [pure_eq_emp ⟨by omega, by omega⟩, emp_sepConj]; exact Entails.rfl

private theorem kemKeyPairHeapAfter_eq_some {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) {pubBs privBs ek dk : List (BitVec 8)} (pa sa : Nat)
    (hsome : kemKeyPairOpt pubBs privBs = some (ek, dk)) :
    kemKeyPairHeapAfter m pubBs privBs pa sa =
      m.Heap (pa - mallocPhysCost 1568 - mallocPhysCost 3168) (sa - mallocSlotsCost 1568 - mallocSlotsCost 3168) := by
  unfold kemKeyPairOpt at hsome; split at hsome
  · rename_i hc; simp only [Bool.and_eq_true] at hc
    unfold kemKeyPairHeapAfter; simp [hc.1.1.1, hc.1.1.2, hc.1.2, hc.2]
  · cases hsome

private theorem mov_w_val (w : BitVec 32) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 w))).truncate 32 = w := by
  simp

set_option maxHeartbeats 400000 in
/-- Dispatches `identity_store.get_identity_key_pair()` (`+0x3668 -> +0x0748`) and stores the
`16`-byte `BoxedFuture16SelfOwn` fat pointer at `a.futPtr + 0x4f8..0x508`. Shared by `Front2c`
(`pm.preKeyId = none`) and `Front2d` (`pm.preKeyId = some opkId`). -/
theorem mdp_ppi_dispatch_id_kp_3668 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs) {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortPre Frame : SepProp}
    {rb0 rb : MachineRegs} {rem pa sa : Nat} {futOld vtOld : BitVec 64} {post : BitVec 64 → SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (ha : MdpFrontArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (_hf_le : 3312 ≤ rb0.sp.toNat)
    (hrem : 32 + m.mallocStackNeed ≤ rem) (hpa : mallocPhysCost 16 ≤ pa) (hsa : mallocSlotsCost 16 ≤ sa)
    (hsp : rb.sp = rb0.sp - 0xcf0#64) (hx19 : rb.x19 = a.futPtr) (hx20 : rb.x20 = a.pollSretPtr)
    (hx21 : rb.x21 = a.futPtr + 0x390#64) (hx24 : rb.x24 = a.futPtr + 0x2c8#64)
    (hx25 : rb.x25 = a.futPtr + 0x4f2#64) (hx26 : rb.x26 = (rb0.sp - 0xcf0#64) + 0x380#64)
    (hx27 : rb.x27 = a.futPtr + 0x398#64) (hx28 : rb.x28 = a.cxPtr) (hx29 : rb.x29 = rb0.sp - 0x60#64)
    (hsimd : SimdV10To15Eq rb0 rb)
    (hok : ∀ idKpFut rOut,
      rOut.sp = rb0.sp - 0xcf0#64 → rOut.x0 = idKpFut →
      rOut.x1 = pl.atomAddr getIdentityKeyPairFutVtAtom.id →
      rOut.x19 = a.futPtr → rOut.x20 = a.pollSretPtr → rOut.x21 = a.futPtr + 0x390#64 →
      rOut.x24 = a.futPtr + 0x2c8#64 → rOut.x25 = a.futPtr + 0x4f2#64 →
      rOut.x26 = (rb0.sp - 0xcf0#64) + 0x380#64 → rOut.x27 = a.futPtr + 0x398#64 →
      rOut.x28 = a.cxPtr → rOut.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 rOut →
      let spF := rb0.sp - 0xcf0#64
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x0748#64)
        (ctx ∗ regsOwn rOut ∗ StackBelow spF rem ∗ MdpPpiEnv pl a ∗
          ptsToU64 (a.futPtr + 0x4f8#64) .full idKpFut ∗
          ptsToU64 (a.futPtr + 0x500#64) .full (pl.atomAddr getIdentityKeyPairFutVtAtom.id) ∗
          BoxedFuture16SelfOwn m.Block idKpFut a.identityStorePtr 0#8 ∗
          m.Heap (pa - mallocPhysCost 16) (sa - mallocSlotsCost 16) ∗ Frame) post) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x3668#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ MdpPpiEnv pl a ∗
        ptsToU64 (a.futPtr + 0x4f8#64) .full futOld ∗ ptsToU64 (a.futPtr + 0x500#64) .full vtOld ∗
        m.Heap pa sa ∗ Frame) post := by
  dsimp only [MdpPpiEnv]; set spF := rb0.sp - 0xcf0#64
  have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  refine reaches_pers_extract (vt_slot_get_id_kp hctx) (hk := ?_)
  refine reaches_with_mdpSub mdpWin3660Atom 0x3660 0x08 hpl hctx mdpWin3660Atom_ok rfl (by sep_frame; exact Entails.rfl) fun [_] hcode _ => ?_
  have _ := hcode
  rw [regs_eq_of_fields rb { rb with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := a.futPtr + 0x390#64, x24 := a.futPtr + 0x2c8#64, x25 := a.futPtr + 0x4f2#64, x26 := spF + 0x380#64, x27 := a.futPtr + 0x398#64, x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 } (hsp := hsp) (h19 := hx19) (h20 := hx20) (h21 := hx21) (h24 := hx24) (h25 := hx25) (h26 := hx26) (h27 := hx27) (h28 := hx28) (h29 := hx29)]
  sym_steps to 0x14; sym_step; sym_bind_regs rCallId
  have hsimdCI : SimdV10To15Eq rb0 rCallId := simdV10To15Eq_upd hsimd
  refine reaches_blr_call (rb := rCallId) (cap := rem) (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin3660Atom.id 0x3660).atomAddr mdpWin3660Atom.id + 0x18#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _) (hs.get_id_kp_ok a.identityStorePtr pa sa)) hspF_al rfl (by dsimp [getIdentityKeyPairSpec, boxed16SelfTraitSpec]; omega)
    (by rw [show rCallId.sp = spF from rfl]; dsimp only [getIdentityKeyPairSpec, boxed16SelfTraitSpec]; rw [pure_eq_emp ⟨rfl, hpa, hsa⟩, emp_sepConj]; sep_frame; try exact Entails.rfl) fun rId1 hcsId1 => ?_
  rw [show rCallId.sp = spF from rfl]; dsimp only [getIdentityKeyPairSpec, boxed16SelfTraitSpec]; sym_open_inv as ⟨hvt_id⟩
  have hsimdId1 : SimdV10To15Eq rb0 rId1 := simdV10To15Eq_step hsimdCI hcsId1
  rw [regs_eq_of_fields rId1 { rId1 with sp := spF, x1 := pl.atomAddr getIdentityKeyPairFutVtAtom.id, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := a.futPtr + 0x390#64, x24 := a.futPtr + 0x2c8#64, x25 := a.futPtr + 0x4f2#64, x26 := spF + 0x380#64, x27 := a.futPtr + 0x398#64, x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 } (hsp := hcsId1.sp_eq) (h1 := hvt_id) (h19 := hcsId1.x19_eq) (h20 := hcsId1.x20_eq) (h21 := hcsId1.x21_eq) (h24 := hcsId1.x24_eq) (h25 := hcsId1.x25_eq) (h26 := hcsId1.x26_eq) (h27 := hcsId1.x27_eq) (h28 := hcsId1.x28_eq) (h29 := hcsId1.x29_eq)]
  sym_steps; sym_bind_regs rOut; exit_mdp2b_to ctx 0x0748#64
  exact Reaches.mono_pre (by dsimp only [MdpPpiEnv, ptsToU64, spF]; refine Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_elim_left _ _))
    (hok rId1.x0 rOut rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsimdId1))

set_option maxHeartbeats 400000 in
/-- Steps `+0x0cb4..+0x0d1c` (`mdpWin0bbcAtom` `+0xf8..+0x160`): allocates and immediately drops
the eager `"missing pq ciphertext"` `SignalProtocolError` because `ctBoxPtr ≠ 0#64`, while loading
`x20 := a.pollSretPtr` and `x21 := a.ctPtr + 0x90#64`. -/
private theorem mdp_alloc_drop_dummy_spe_0cb4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) [SepPersistent ctx]
    [SepPersistent (CodeAtomLoaded mdpWin0bbcAtom (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin0bbcAtom.id 0x0bbc) ∗ ctx)]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs) (rb0 r : MachineRegs) (spF ctBoxPtr : BitVec 64)
    (dqCt : Dfrac) (pa sa rem : Nat)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ m.Ctx) (hrt : RuntimeSatisfiesModule pl)
    (ha : MdpFrontArgsValid a) (hsp_lt : spF.toNat + 0xc80 ≤ 2 ^ 64) (hspF_al : spF.toNat % 16 = 0)
    (hrem : 32 + m.mallocStackNeed + m.freeStackNeed ≤ rem)
    (hpa21 : mallocPhysCost 21 ≤ pa) (hsa21 : mallocSlotsCost 21 ≤ sa) (hct_ne : ctBoxPtr ≠ 0#64)
    (hr_sp : r.sp = spF) (hr_19 : r.x19 = a.futPtr) (hr_24 : r.x24 = a.futPtr + 0x2c8#64)
    (hr_25 : r.x25 = a.futPtr + 0x4f2#64) (hr_26 : r.x26 = spF + 0x380#64)
    (hr_27 : r.x27 = a.futPtr + 0x398#64) (hr_28 : r.x28 = a.cxPtr) (hr_29 : r.x29 = rb0.sp - 0x60#64)
    (hsimd : SimdV10To15Eq rb0 r) :
    let plS := shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin0bbcAtom.id 0x0bbc
    Reaches onExit (plS.atomAddr mdpWin0bbcAtom.id + 0xf8#64)
      ((CodeAtomLoaded mdpWin0bbcAtom plS ∗ ctx) ∗ regsOwn r ∗ StackBelow spF rem ∗
        ptsToU64 (a.futPtr + 0x468#64) .full a.ctPtr ∗ ptsToU64 (a.ctPtr + 0x90#64) dqCt ctBoxPtr ∗
        ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗ ptsToUninit (spF + 0x3f0#64) 48 ∗ m.Heap pa sa)
      (fun pc' => ⌜pc' = plS.atomAddr mdpWin0bbcAtom.id + 0x160#64⌝ ∗
        ∃ₛ r', ⌜r'.sp = spF ∧ r'.x19 = a.futPtr ∧ r'.x20 = a.pollSretPtr ∧ r'.x21 = a.ctPtr + 0x90#64 ∧
          r'.x24 = a.futPtr + 0x2c8#64 ∧ r'.x25 = a.futPtr + 0x4f2#64 ∧ r'.x26 = spF + 0x380#64 ∧
          r'.x27 = a.futPtr + 0x398#64 ∧ r'.x28 = a.cxPtr ∧ r'.x29 = rb0.sp - 0x60#64 ∧ SimdV10To15Eq rb0 r'⌝ ∗
        regsOwn r' ∗ StackBelow spF rem ∗
        ptsToU64 (a.futPtr + 0x468#64) .full a.ctPtr ∗ ptsToU64 (a.ctPtr + 0x90#64) dqCt ctBoxPtr ∗
        ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗ ptsToUninit (spF + 0x3f0#64) 48 ∗
        m.Heap (pa - mallocPhysCost 21) (sa - mallocSlotsCost 21)) := by
  dsimp only; let plS := shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin0bbcAtom.id 0x0bbc
  have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hct_248 : a.ctPtr.toNat + 248 ≤ 2 ^ 64 := by dsimp only [MdpFrontArgsValid] at ha; omega
  have h3f0_48 : (spF + 0x3f0#64).toNat + 48 ≤ 2 ^ 64 := by bv_omega
  have hro89 : CodeAtomLoaded mdpWin0bbcAtom plS ∗ ctx ⊢ ptsTo (plS.atomAddr lanon_f338034f43cf1bed19add95adef97012_89Atom.id) .discarded lanon_f338034f43cf1bed19add95adef97012_89Atom.bytes := by
    rw [shiftAtomPl_atomAddr_ne pl messageDecryptPrekeyClosureAtom.id mdpWin0bbcAtom.id lanon_f338034f43cf1bed19add95adef97012_89Atom.id 0xbbc (by decide)]
    exact Entails.trans (sepConj_elim_right _ _) (hrm_ctx_lanon_89 hctx)
  have hroc30 : CodeAtomLoaded mdpWin0bbcAtom plS ∗ ctx ⊢ ptsTo (plS.atomAddr libsignal_cli_handshake_cst16_off30Atom.id) .discarded libsignal_cli_handshake_cst16_off30Atom.bytes := by
    rw [shiftAtomPl_atomAddr_ne pl messageDecryptPrekeyClosureAtom.id mdpWin0bbcAtom.id libsignal_cli_handshake_cst16_off30Atom.id 0xbbc (by decide)]
    exact Entails.trans (sepConj_elim_right _ _) (hrm_ctx_hs_cst16_30 hctx)
  refine reaches_pers_extract hro89 (hk := ?_)
  refine reaches_pers_extract hroc30 (hk := ?_)
  have h3f0_sp : ptsToUninit (spF + 0x3f0#64) 48 = (ptsToUninit (spF + 0x3f0#64) 16 ∗ ptsToUninit (spF + 0x400#64) 8 ∗ ptsToUninit (spF + 0x408#64) 8 ∗ ptsToUninit (spF + 0x410#64) 1 ∗ ptsToUninit (spF + 0x411#64) 15) := by
    rw [split_uninit (spF + 0x3f0#64) 16 32 48, show (spF + 0x3f0#64) + 16#64 = spF + 0x400#64 by bv_omega, split_uninit (spF + 0x400#64) 8 24 32, show (spF + 0x400#64) + 8#64 = spF + 0x408#64 by bv_omega, split_uninit (spF + 0x408#64) 8 16 24, show (spF + 0x408#64) + 8#64 = spF + 0x410#64 by bv_omega, split_uninit (spF + 0x410#64) 1 15 16, show (spF + 0x410#64) + 1#64 = spF + 0x411#64 by bv_omega]
  sep_rw [Entails.of_eq h3f0_sp]
  refine reaches_materialize_uninit (spF + 0x411#64) 15 (by sep_frame; exact Entails.rfl) fun pad15 hl15 => ?_
  have hcode : CodeAtomLoaded mdpWin0bbcAtom plS ∗ ctx ⊢ CodeAtomLoaded mdpWin0bbcAtom plS := sepConj_elim_left _ _
  have hv100 := shiftAtomPl_no_veneers (parentId := messageDecryptPrekeyClosureAtom.id) (subId := mdpWin0bbcAtom.id) (startOff := 0x0bbc) hpl.no_veneers mdpWin0bbcAtom.id 0x100
  have hv10c := shiftAtomPl_no_veneers (parentId := messageDecryptPrekeyClosureAtom.id) (subId := mdpWin0bbcAtom.id) (startOff := 0x0bbc) hpl.no_veneers mdpWin0bbcAtom.id 0x10c
  have hv15c := shiftAtomPl_no_veneers (parentId := messageDecryptPrekeyClosureAtom.id) (subId := mdpWin0bbcAtom.id) (startOff := 0x0bbc) hpl.no_veneers mdpWin0bbcAtom.id 0x15c
  have _ := hcode; have _ := hv100; have _ := hv10c; have _ := hv15c
  rw [regs_eq_of_fields r { r with sp := spF, x19 := a.futPtr, x24 := a.futPtr + 0x2c8#64, x25 := a.futPtr + 0x4f2#64, x26 := spF + 0x380#64, x27 := a.futPtr + 0x398#64, x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 } (hsp := hr_sp) (h19 := hr_19) (h24 := hr_24) (h25 := hr_25) (h26 := hr_26) (h27 := hr_27) (h28 := hr_28) (h29 := hr_29)]
  have hshim_rem : 0 ≤ rem := Nat.zero_le _
  have halloc_rem : m.mallocStackNeed ≤ rem := by omega
  have hdrop_rem : 32 + m.freeStackNeed ≤ rem := by omega
  sym_steps; sym_call (liftMdpSymOk mdpWin0bbcAtom 0x0bbc (hrt.rust_no_alloc_shim_ok hrt_ctx))
  sym_bind_regs rSh; have hcsSh := ‹CalleeSavedPreserved _ _›; have hsimdSh : SimdV10To15Eq rb0 rSh := simdV10To15Eq_upd (simdV10To15Eq_step hsimd hcsSh)
  sym_steps
  have hpure_alloc : 1 ≤ (BitVec.zeroExtend 64 21#32).toNat ∧ (BitVec.zeroExtend 64 21#32).toNat ≤ MAX_MALLOC_REQ ∧ (BitVec.zeroExtend 64 1#32).toNat ≤ 16 ∧ (BitVec.zeroExtend 64 1#32).toNat ≤ (BitVec.zeroExtend 64 21#32).toNat ∧ mallocPhysCost (BitVec.zeroExtend 64 21#32).toNat ≤ pa ∧ mallocSlotsCost (BitVec.zeroExtend 64 21#32).toNat ≤ sa := by
    change 1 ≤ 21 ∧ 21 ≤ MAX_MALLOC_REQ ∧ 1 ≤ 16 ∧ 1 ≤ 21 ∧ mallocPhysCost 21 ≤ pa ∧ mallocSlotsCost 21 ≤ sa
    dsimp [MAX_MALLOC_REQ]; exact ⟨by omega, by omega, by omega, by omega, hpa21, hsa21⟩
  sym_call (liftMdpSymOk mdpWin0bbcAtom 0x0bbc (hrt.rust_alloc_ok m pa sa hrt_ctx hm))
  sym_bind_regs rAl; have hcsAl := ‹CalleeSavedPreserved _ _›; have hsimdAl : SimdV10To15Eq rb0 rAl := simdV10To15Eq_upd (simdV10To15Eq_step hsimdSh hcsAl)
  have h21_eq : (BitVec.zeroExtend 64 (BitVec.truncate 32 21#64)).toNat = 21 := rfl
  rw [h21_eq]
  refine Reaches.assert_pure (φ := rAl.x0 ≠ 0#64 ∧ rAl.x0.toNat % 16 = 0 ∧ rAl.x0.toNat + 21 ≤ USER_VA_LIMIT ∧ rAl.x0.toNat + 21 ≤ 2 ^ 64) (by sep_cancel) fun ⟨hbuf_nz, _, _, hbuf_bnd⟩ => ?_
  sym_step; sym_branch hbr_oom
  · exact False.elim (hbuf_nz (beq_iff_eq.mp hbr_oom))
  · refine reaches_materialize_uninit rAl.x0 21 (by sep_frame; exact Entails.rfl) fun u21 hu21 => ?_
    dsimp only [rAl] at hbuf_nz hbuf_bnd ⊢
    sym_steps to 0x140
    have hw1_len : (AtomSep.Pure.writeSlice u21 0 (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice lanon_f338034f43cf1bed19add95adef97012_89Atom.bytes 0 16) 0))).length = 21 := by rw [AtomSep.Pure.writeSlice_length (by simp [hu21]), hu21]
    have _ := hw1_len
    sym_steps to 0x154; sym_branch hbr_ctz
    · exact False.elim (hct_ne (by simpa using hbr_ctz))
    · sym_step; sym_bind_regs rPreDrop
      let str21 := AtomSep.Pure.writeSlice (AtomSep.Pure.writeSlice u21 0 (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice lanon_f338034f43cf1bed19add95adef97012_89Atom.bytes 0 16) 0))) 13 (leBytes64 (word64OfBytesLE (AtomSep.Pure.readSlice lanon_f338034f43cf1bed19add95adef97012_89Atom.bytes 13 8) 0))
      have hstr21 : str21.length = 21 := by dsimp only [str21]; rw [AtomSep.Pure.writeSlice_length (by simp [hw1_len]), hw1_len]
      have hc30_eq : leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice libsignal_cli_handshake_cst16_off30Atom.bytes 0 16) 0) = leBytes64 (speTagBaseWord + 24#64) ++ leBytes64 21#64 := by decide
      have hspe_pack : (ptsTo ((spF + 0x380#64) + 112#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice libsignal_cli_handshake_cst16_off30Atom.bytes 0 16) 0)) ∗ ptsTo (spF + 1024#64) .full (leBytes64 rAl.x0) ∗ ptsTo (spF + 1032#64) .full (leBytes64 (BitVec.zeroExtend 64 21#32)) ∗ ptsTo (spF + 1040#64) .full [BitVec.truncate 8 3#64] ∗ ptsTo (spF + 0x411#64) .full pad15 ∗ ptsTo rAl.x0 .full str21 ∗ m.Block rAl.x0 21) ⊢ SignalProtocolErrorValOwn m.Block (spF + 1008#64) .full (.withString 24 str21 (3#8 :: pad15)) := by
        rw [hc30_eq, ← HandshakeBase.ptsToU64_pair_eq ((spF + 0x380#64) + 112#64) (speTagBaseWord + 24#64) 21#64]
        have ht16 : (ptsTo (spF + 1040#64) .full [3#8] ∗ ptsTo (spF + 0x411#64) .full pad15) = ptsTo ((spF + 1008#64) + 32#64) .full (3#8 :: pad15) := by
          have hp := (ptsTo_append (addr := spF + 1040#64) (dq := .full) (bs1 := [3#8]) (bs2 := pad15) (by simp [hl15])).symm
          simpa only [List.singleton_append, List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd] using hp
        have hvec := pack_rustVecU8Own_full_exact (block := m.Block) (hdrPtr := (spF + 1008#64) + 8#64) (bufPtr := rAl.x0) (bs := str21) ⟨by bv_omega, Nat.le_refl _, by rw [hstr21]; decide, hbuf_nz, by rw [hstr21]; exact hbuf_bnd⟩ (by rw [hstr21]; decide)
        rw [hstr21] at hvec
        dsimp only [SignalProtocolErrorValOwn]
        rw [pure_eq_emp ⟨h3f0_48, by decide, by simp [hl15]⟩, emp_sepConj]
        dsimp only [ptsToU64] at hvec ⊢
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at ht16 hvec ⊢
        exact Entails.trans (by sep_rw [Entails.of_eq ht16]; sep_perm) (sepConj_mono_right _ (sepConj_mono_left _ hvec))
      refine reaches_apply_sub hspe_pack (by sep_frame; exact Entails.rfl) ?_
      sym_call (liftMdpAtomOk mdpWin0bbcAtom 0x0bbc (handshake_drop_glue_spe_val_hrm_ok m (spF + 1008#64) (.withString 24 str21 (3#8 :: pad15)) (pa - mallocPhysCost 21) (sa - mallocSlotsCost 21) hpl hctx hrt_ctx hm))
      sym_bind_regs rOut; have hcsOut := ‹CalleeSavedPreserved _ _›
      have hsimdOut : SimdV10To15Eq rb0 rOut := simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd hsimdAl) hcsOut)
      refine Reaches.mono_pre ?_ (Reaches.refl onExit _ _)
      refine Entails.trans ?_ (sepExists_intro _ rOut)
      exact pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimdOut⟩
        (Entails.trans (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) (sepConj_elim_left _ _))

/-! ## 3. `kem_kp_serde` Error (`+0x1444`) & `mdp_ppi_get_kpk_0934` (`+0x0934 -> +0x0748 / +0x0968`) -/
set_option maxHeartbeats 400000 in
private theorem mdp_ppi_kpk_serde_err_1444 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs) {Frame : SepProp}
    {rb0 r : MachineRegs} {rem paK saK capPub capPriv capSig : Nat}
    {pubPtr privPtr sigPtr futKpk vtKpk wSpe : BitVec 64} {bs40 : List (BitVec 8)}
    {ourSpkKp : KeyPair} {curr' : Option ProtoSessionData} {post : BitVec 64 → SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ m.Ctx) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (ha : MdpFrontArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
    (hrem : 48 + m.freeStackNeed ≤ rem)
    (hwSpe : wSpe ≠ resultOkNeg2Word ∧ wSpe ≠ (-3#64 : BitVec 64)) (hl40 : bs40.length = 40)
    (hcapPub63 : capPub < 2 ^ 63) (hcapPriv63 : capPriv < 2 ^ 63) (hcapSig63 : capSig < 2 ^ 63)
    (hpub_ne : pubPtr ≠ 0#64) (hpriv_ne : privPtr ≠ 0#64) (hsig_ne : sigPtr ≠ 0#64)
    (hr_sp : r.sp = rb0.sp - 0xcf0#64) (hr_9 : r.x9 = word64OfBytesLE (bs40.drop 8) 0)
    (hr_19 : r.x19 = a.futPtr) (hr_20 : r.x20 = a.cxPtr)
    (hr_21 : r.x21 = word64OfBytesLE (bs40.drop 16) 0) (hr_22 : r.x22 = word64OfBytesLE bs40 0)
    (hr_23 : r.x23 = pubPtr) (hr_25 : r.x25 = wSpe) (hr_26 : r.x26 = (rb0.sp - 0xcf0#64) + 0x380#64)
    (hr_27 : r.x27 = word64OfBytesLE (bs40.drop 24) 0) (hr_28 : r.x28 = BitVec.ofNat 64 capPub)
    (hr_29 : r.x29 = rb0.sp - 0x60#64) (hsimd : SimdV10To15Eq rb0 r)
    (hcont_err : ∀ rErr, rErr.sp = rb0.sp - 0xcf0#64 → rErr.x19 = a.futPtr → rErr.x20 = a.pollSretPtr →
      rErr.x27 = (rb0.sp - 0xcf0#64) + 0x220#64 → rErr.x23 = wSpe →
      rErr.x22.truncate 32 = word32OfBytesLE bs40 0 → SimdV10To15Eq rb0 rErr →
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x3558#64)
        (MdpErr3558Pre m a rb0 rErr rem paK saK wSpe bs40 [] curr' ctx Frame) post) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x1444#64)
      (ctx ∗ regsOwn r ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗ ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗ SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] curr' ∗ ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗ ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗ MdpPpiEnv pl a ∗ KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗ ptsToUninit (a.futPtr + 0x3d8#64) 0x20 ∗ ptsToUninit (a.futPtr + 0x488#64) 0x69 ∗ ptsToU8 (a.futPtr + 0x4f1#64) .full 0#8 ∗ ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗ ptsToUninit (a.futPtr + 0x4f3#64) 5 ∗ ptsToU64 (a.futPtr + 0x4f8#64) .full futKpk ∗ ptsToU64 (a.futPtr + 0x500#64) .full vtKpk ∗ ptsToUninit (a.futPtr + 0x508#64) 0x2d0 ∗ OptBlockOwn m.Block pubPtr capPub ∗ OptBlockOwn m.Block privPtr capPriv ∗ OptBlockOwn m.Block sigPtr capSig ∗ ptsToUninit spF 0x68 ∗ ptsToUninit (spF + 0x68#64) 8 ∗ ptsToU64 (spF + 0x70#64) .full sigPtr ∗ ptsToUninit (spF + 0x78#64) 0x10 ∗ ptsToU64 (spF + 0x88#64) .full (BitVec.ofNat 64 capPriv) ∗ ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗ ptsToUninit (spF + 0x98#64) 0x10 ∗ ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗ ptsToU64 (spF + 0xb0#64) .full (BitVec.ofNat 64 capSig) ∗ ptsToU64 (spF + 0xb8#64) .full (a.futPtr + 0x390#64) ∗ ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗ ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗ ptsToU64 (spF + 0xd0#64) .full privPtr ∗ ptsToUninit (spF + 0xd8#64) 0x9c8 ∗ ptsToU64 (spF + 0xaa0#64) .full wSpe ∗ ptsTo (spF + 0xaa8#64) .full bs40 ∗ ptsToUninit (spF + 0xad0#64) 0x1b0 ∗ MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap paK saK ∗ ((ptsToU64 a.pollSretPtr .full wSpe ∗ ptsTo (a.pollSretPtr + 8#64) .full bs40) -∗ PollReadyVecResultOwn m.Block a.pollSretPtr none) ∗ Frame) post := by
  dsimp only; set spF := rb0.sp - 0xcf0#64
  have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hsp_lt : spF.toNat + 0xc80 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hfree_rem : m.freeStackNeed ≤ rem := by omega
  have h40_sp := split_tail40_words5 (spF + 0xaa8#64) hl40
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h40_sp; sep_rw [Entails.of_eq h40_sp]
  refine reaches_with_mdpSub mdpWin1444Atom 0x1444 0 hpl hctx mdpWin1444Atom_ok rfl (by sep_frame; exact Entails.rfl) fun [_] hcode hven => ?_
  have _ := hcode; have hv18 := hven mdpWin1444Atom.id 0x18; have hv2c := hven mdpWin1444Atom.id 0x2c; have hv44 := hven mdpWin1444Atom.id 0x44
  have _ := hv18; have _ := hv2c; have _ := hv44
  rw [regs_eq_of_fields r { r with sp := spF, x9 := word64OfBytesLE (bs40.drop 8) 0, x19 := a.futPtr, x20 := a.cxPtr, x21 := word64OfBytesLE (bs40.drop 16) 0, x22 := word64OfBytesLE bs40 0, x23 := pubPtr, x25 := wSpe, x26 := spF + 0x380#64, x27 := word64OfBytesLE (bs40.drop 24) 0, x28 := BitVec.ofNat 64 capPub, x29 := rb0.sp - 0x60#64 } (hsp := hr_sp) (h9 := hr_9) (h19 := hr_19) (h20 := hr_20) (h21 := hr_21) (h22 := hr_22) (h23 := hr_23) (h25 := hr_25) (h26 := hr_26) (h27 := hr_27) (h28 := hr_28) (h29 := hr_29)]
  sym_steps to 0x08; sym_bind_regs rD1Pre; have hsimdD1P : SimdV10To15Eq rb0 rD1Pre := simdV10To15Eq_upd hsimd
  refine reaches_cond_dealloc_sub ctx mdpWin1444Atom 0x1444 m rD1Pre spF pubPtr capPub paK saK rem
    (pcEnd := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin1444Atom.id 0x1444).atomAddr mdpWin1444Atom.id + 0x1c#64)
    (by sep_frame; exact Entails.rfl) (fun [_] => by mdp_cond_dealloc m hpl hrt_ctx hm mdpWin1444Atom 0x1444 capPub hcapPub63 pubPtr paK saK) fun rD1 hcsD1 => ?_
  have hsimdD1 : SimdV10To15Eq rb0 rD1 := simdV10To15Eq_step hsimdD1P hcsD1
  rw [regs_eq_of_fields rD1 { rD1 with sp := spF, x19 := a.futPtr, x20 := a.cxPtr, x21 := word64OfBytesLE (bs40.drop 16) 0, x22 := word64OfBytesLE bs40 0, x24 := word64OfBytesLE (bs40.drop 32) 0, x25 := wSpe, x26 := spF + 0x380#64, x27 := word64OfBytesLE (bs40.drop 24) 0 } (hsp := hcsD1.sp_eq) (h19 := hcsD1.x19_eq) (h20 := hcsD1.x20_eq) (h21 := hcsD1.x21_eq) (h22 := hcsD1.x22_eq) (h24 := hcsD1.x24_eq) (h25 := hcsD1.x25_eq) (h26 := hcsD1.x26_eq) (h27 := hcsD1.x27_eq)]
  sym_steps to 0x20; sym_bind_regs rD2Pre; have hsimdD2P : SimdV10To15Eq rb0 rD2Pre := simdV10To15Eq_upd hsimdD1
  refine reaches_cond_dealloc_slot ctx mdpWin1444Atom 0x1444 m rD2Pre spF (spF + 0xd0#64) privPtr capPriv paK saK rem
    (pcEnd := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin1444Atom.id 0x1444).atomAddr mdpWin1444Atom.id + 0x30#64)
    (by (try dsimp only [ptsToU64]); sep_frame; exact Entails.rfl) (fun [_] => by mdp_cond_dealloc m hpl hrt_ctx hm mdpWin1444Atom 0x1444 capPriv hcapPriv63 privPtr paK saK) fun rD2 hcsD2 => ?_
  have hsimdD2 : SimdV10To15Eq rb0 rD2 := simdV10To15Eq_step hsimdD2P hcsD2
  rw [regs_eq_of_fields rD2 { rD2 with sp := spF, x19 := a.futPtr, x20 := a.cxPtr, x21 := word64OfBytesLE (bs40.drop 16) 0, x22 := word64OfBytesLE bs40 0, x24 := word64OfBytesLE (bs40.drop 32) 0, x25 := wSpe, x26 := spF + 0x380#64, x27 := word64OfBytesLE (bs40.drop 24) 0 } (hsp := hcsD2.sp_eq) (h19 := hcsD2.x19_eq) (h20 := hcsD2.x20_eq) (h21 := hcsD2.x21_eq) (h22 := hcsD2.x22_eq) (h24 := hcsD2.x24_eq) (h25 := hcsD2.x25_eq) (h26 := hcsD2.x26_eq) (h27 := hcsD2.x27_eq)]
  sym_steps to 0x38; sym_bind_regs rD3Pre; have hsimdD3P : SimdV10To15Eq rb0 rD3Pre := simdV10To15Eq_upd hsimdD2
  refine reaches_cond_dealloc_slot ctx mdpWin1444Atom 0x1444 m rD3Pre spF (spF + 0x70#64) sigPtr capSig paK saK rem
    (pcEnd := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin1444Atom.id 0x1444).atomAddr mdpWin1444Atom.id + 0x48#64)
    (by (try dsimp only [ptsToU64]); sep_frame; exact Entails.rfl) (fun [_] => by mdp_cond_dealloc m hpl hrt_ctx hm mdpWin1444Atom 0x1444 capSig hcapSig63 sigPtr paK saK) fun rD3 hcsD3 => ?_
  have hsimdD3 : SimdV10To15Eq rb0 rD3 := simdV10To15Eq_step hsimdD3P hcsD3
  rw [regs_eq_of_fields rD3 { rD3 with sp := spF, x19 := a.futPtr, x21 := word64OfBytesLE (bs40.drop 16) 0, x22 := word64OfBytesLE bs40 0, x24 := word64OfBytesLE (bs40.drop 32) 0, x25 := wSpe, x26 := spF + 0x380#64, x27 := word64OfBytesLE (bs40.drop 24) 0, x28 := a.cxPtr } (hsp := hcsD3.sp_eq) (h19 := hcsD3.x19_eq) (h21 := hcsD3.x21_eq) (h22 := hcsD3.x22_eq) (h24 := hcsD3.x24_eq) (h25 := hcsD3.x25_eq) (h26 := hcsD3.x26_eq) (h27 := hcsD3.x27_eq) (h28 := hcsD3.x28_eq)]
  sym_steps; sym_bind_regs rE; have hsimdE : SimdV10To15Eq rb0 rE := simdV10To15Eq_upd hsimdD3
  exit_mdp2b_to ctx 0x15f8#64
  sep_rw [Entails.of_eq h40_sp.symm]
  refine reaches_apply_sub (reloc_keyPair .full ourSpkKp (a.futPtr + 0x398#64) (a.futPtr + 0x398#64) (by bv_omega)) (by sep_frame; exact Entails.rfl) ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun kpBs => ?_
  refine Reaches.mono_pre (by dsimp only; sep_frame; try exact Entails.rfl : _ ⊢ ⌜kpBs.length = 64⌝ ∗ ((ptsTo (a.futPtr + 0x398#64) .full kpBs -∗ KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp) ∗ _)) ?_
  refine Reaches.pure_left fun hkp64 => Reaches.mono_pre (sepConj_elim_right _ _) ?_
  refine reaches_forget_ptsTo_len (a.futPtr + 0x398#64) 64 hkp64 (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x398#64) 64 0x20 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u8 (a.futPtr + 0x4f1#64) 0#8 (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u8 (a.futPtr + 0x4f2#64) 0#8 (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x488#64) 0x69 1 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x4f8#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (a.futPtr + 0x500#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x4f3#64) 5 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x4f3#64) 13 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x4f3#64) 21 0x2d0 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x68#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0x70#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0x88#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit spF 0x68 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit spF 0x70 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit spF 0x78 0x10 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit spF 0x88 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xa8#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x98#64) 0x10 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xb8#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0xc0#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0xc8#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xb8#64) 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xb8#64) 16 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xaa0#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_ptsTo_len (spF + 0xaa8#64) 40 hl40 (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x9c8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x9d0 40 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x9f8 0x1b0 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre (by dsimp only [MdpPpiFutErrOwn, MdpPpiStackErrOwn, ptsToU64, spF]; refine Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_elim_left _ _))
    (mdp_ppi_err_at_15f8 (rb := rE) (w0 := wSpe) (tail40 := bs40) (prev := []) (curr := curr') m a hpl hctx hlog ha hsp0 hf_le (by omega) hwSpe hl40 rfl rfl rfl rfl rfl rfl (mov_w_val _) (mov_w_val _) rfl rfl rfl hsimdE hcont_err)

set_option maxHeartbeats 400000 in
/-- Finishes the `some (kpkPub, kpkSec)` path of `mdp_ppi_get_kpk_0934` from `+0x0cb4`: runs the
dummy `"missing pq ciphertext"` alloc+drop, cleans stack scratch, and dispatches on `pm.preKeyId`
(`none -> +0x0748`, `some opkId -> +0x0968`). -/
private theorem mdp_ppi_kpk_tail_0cb4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs) {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortPre Frame : SepProp}
    {rb0 rC3 : MachineRegs} {rem paK2 saK2 capPriv capSig : Nat} {kpkFut sigPtr privPtr wA0 wA8 wB0s wB8s wC0s : BitVec 64}
    {pad8K kpkPub kpkSec : List (BitVec 8)} {dqCt dqKpkOt dqKpkLr dqFs : Dfrac}
    {entries : FsPath → Option FsEntry} {chKpkOt chKpkLr : DirChanges}
    {pm : PreKeySignalMessage} {kp : KyberPayload} {innerAddrs : Option (List (BitVec 8))}
    {ourSpkKp : KeyPair} {curr' : Option ProtoSessionData} {post : BitVec 64 → SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ m.Ctx) (hrt : RuntimeSatisfiesModule pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (ha : MdpFrontArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
    (hrem : 64 + m.mallocStackNeed + m.freeStackNeed ≤ rem)
    (hpa2 : mallocPhysCost 21 + mallocPhysCost 16 ≤ paK2) (hsa2 : mallocSlotsCost 21 + mallocSlotsCost 16 ≤ saK2)
    (hkp_eq : pm.kyberPayload = some kp) (hl8K : pad8K.length = 8)
    (hsp : rC3.sp = rb0.sp - 0xcf0#64) (hx19 : rC3.x19 = a.futPtr) (hx24 : rC3.x24 = a.futPtr + 0x2c8#64)
    (hx25 : rC3.x25 = a.futPtr + 0x4f2#64) (hx26 : rC3.x26 = (rb0.sp - 0xcf0#64) + 0x380#64)
    (hx27 : rC3.x27 = a.futPtr + 0x398#64) (hx28 : rC3.x28 = a.cxPtr) (hx29 : rC3.x29 = rb0.sp - 0x60#64)
    (hsimdC3 : SimdV10To15Eq rb0 rC3)
    (hok_no_opk : ∀ idKpFut rId, pm.preKeyId = none → rId.sp = rb0.sp - 0xcf0#64 → rId.x0 = idKpFut → rId.x1 = pl.atomAddr getIdentityKeyPairFutVtAtom.id → rId.x19 = a.futPtr → rId.x20 = a.pollSretPtr → rId.x21 = a.futPtr + 0x390#64 → rId.x24 = a.futPtr + 0x2c8#64 → rId.x25 = a.futPtr + 0x4f2#64 → rId.x26 = (rb0.sp - 0xcf0#64) + 0x380#64 → rId.x27 = a.futPtr + 0x398#64 → rId.x28 = a.cxPtr → rId.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 rId →
      let spF := rb0.sp - 0xcf0#64
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x0748#64) (ctx ∗ regsOwn rId ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗ ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗ SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] curr' ∗ ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗ ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗ MdpPpiEnv pl a ∗ KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗ KemKeyPairOwn m.Block (a.futPtr + 0x3d8#64) .full kpkPub kpkSec ∗ ptsToU64 (a.futPtr + 0x488#64) .full (a.ctPtr + 0x90#64) ∗ ptsToUninit (a.futPtr + 0x490#64) 0x20 ∗ OptKeyPairAt (a.futPtr + 0x4b0#64) .full none ∗ ptsToU8 (a.futPtr + 0x4f1#64) .full 1#8 ∗ ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗ ptsToUninit (a.futPtr + 0x4f3#64) 5 ∗ ptsToU64 (a.futPtr + 0x4f8#64) .full idKpFut ∗ ptsToU64 (a.futPtr + 0x500#64) .full (pl.atomAddr getIdentityKeyPairFutVtAtom.id) ∗ ptsToUninit (a.futPtr + 0x508#64) 0x2d0 ∗ BoxedFuture16SelfOwn m.Block idKpFut a.identityStorePtr 0#8 ∗ PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗ DirOwn m.Block a.kyberPreKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 dqKpkOt chKpkOt ∗ DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 dqKpkLr chKpkLr ∗ openatCap ∗ fsEntries dqFs entries ∗ ptsToUninit spF 0x90 ∗ ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗ ptsToUninit (spF + 0x98#64) 0x10 ∗ ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗ ptsToU64 (spF + 0xb0#64) .full (BitVec.ofNat 64 capSig) ∗ ptsToU64 (spF + 0xb8#64) .full (a.futPtr + 0x390#64) ∗ ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗ ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗ ptsToU64 (spF + 0xd0#64) .full privPtr ∗ ptsToUninit (spF + 0xd8#64) 0xba8 ∗ MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap (paK2 - mallocPhysCost 21 - mallocPhysCost 16) (saK2 - mallocSlotsCost 21 - mallocSlotsCost 16) ∗ Frame) post)
    (hok_some_opk : ∀ opkId opkFut rOpk, pm.preKeyId = some opkId → rOpk.sp = rb0.sp - 0xcf0#64 → rOpk.x0 = opkFut → rOpk.x1 = pl.atomAddr getPreKeyFutVtAtom.id → rOpk.x19 = a.futPtr → rOpk.x20 = a.pollSretPtr → rOpk.x21 = a.futPtr + 0x390#64 → rOpk.x25 = a.futPtr + 0x4f2#64 → rOpk.x26 = (rb0.sp - 0xcf0#64) + 0x380#64 → rOpk.x27 = a.futPtr + 0x398#64 → rOpk.x28 = a.cxPtr → rOpk.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 rOpk →
      let spF := rb0.sp - 0xcf0#64
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x0968#64) (ctx ∗ regsOwn rOpk ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗ ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗ SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] curr' ∗ ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗ ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗ MdpPpiEnv pl a ∗ KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗ KemKeyPairOwn m.Block (a.futPtr + 0x3d8#64) .full kpkPub kpkSec ∗ ptsToU64 (a.futPtr + 0x488#64) .full (a.ctPtr + 0x90#64) ∗ ptsToUninit (a.futPtr + 0x490#64) 0x61 ∗ ptsToU8 (a.futPtr + 0x4f1#64) .full 1#8 ∗ ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗ ptsToUninit (a.futPtr + 0x4f3#64) 5 ∗ ptsToU64 (a.futPtr + 0x4f8#64) .full opkFut ∗ ptsToU64 (a.futPtr + 0x500#64) .full (pl.atomAddr getPreKeyFutVtAtom.id) ∗ ptsToUninit (a.futPtr + 0x508#64) 0x2d0 ∗ BoxedFuture16IdOwn m.Block opkFut a.preKeyStorePtr opkId 0#8 ∗ PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗ DirOwn m.Block a.kyberPreKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 dqKpkOt chKpkOt ∗ DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 dqKpkLr chKpkLr ∗ openatCap ∗ fsEntries dqFs entries ∗ ptsToUninit spF 0x90 ∗ ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗ ptsToUninit (spF + 0x98#64) 0x10 ∗ ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗ ptsToU64 (spF + 0xb0#64) .full (BitVec.ofNat 64 capSig) ∗ ptsToU64 (spF + 0xb8#64) .full (a.futPtr + 0x390#64) ∗ ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗ ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗ ptsToU64 (spF + 0xd0#64) .full privPtr ∗ ptsToUninit (spF + 0xd8#64) 0xba8 ∗ MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap (paK2 - mallocPhysCost 21 - mallocPhysCost 16) (saK2 - mallocSlotsCost 21 - mallocSlotsCost 16) ∗ Frame) post) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x0cb4#64)
      (ctx ∗ regsOwn rC3 ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗ ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗ SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] curr' ∗ ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗ ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗ MdpPpiEnv pl a ∗ KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗ KemKeyPairOwn m.Block (a.futPtr + 0x3d8#64) .full kpkPub kpkSec ∗ ptsToUninit (a.futPtr + 0x488#64) 0x69 ∗ ptsToU8 (a.futPtr + 0x4f1#64) .full 1#8 ∗ ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗ ptsToUninit (a.futPtr + 0x4f3#64) 5 ∗ ptsToU64 (a.futPtr + 0x4f8#64) .full kpkFut ∗ ptsToU64 (a.futPtr + 0x500#64) .full (pl.atomAddr getKyberPreKeyFutVtAtom.id) ∗ ptsToUninit (a.futPtr + 0x508#64) 0x2d0 ∗ PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗ DirOwn m.Block a.kyberPreKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 dqKpkOt chKpkOt ∗ DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 dqKpkLr chKpkLr ∗ openatCap ∗ fsEntries dqFs entries ∗ ptsToUninit spF 0x68 ∗ ptsToUninit (spF + 0x68#64) 8 ∗ ptsToU64 (spF + 0x70#64) .full sigPtr ∗ ptsToUninit (spF + 0x78#64) 0x10 ∗ ptsToU64 (spF + 0x88#64) .full (BitVec.ofNat 64 capPriv) ∗ ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗ ptsToUninit (spF + 0x98#64) 0x10 ∗ ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗ ptsToU64 (spF + 0xb0#64) .full (BitVec.ofNat 64 capSig) ∗ ptsToU64 (spF + 0xb8#64) .full (a.futPtr + 0x390#64) ∗ ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗ ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗ ptsToU64 (spF + 0xd0#64) .full privPtr ∗ ptsToUninit (spF + 0xd8#64) 0x9c8 ∗ ptsToU64 (spF + 0xaa0#64) .full wA0 ∗ ptsToU64 (spF + 0xaa8#64) .full wA8 ∗ ptsToU64 (spF + 0xab0#64) .full wB0s ∗ ptsToU64 (spF + 0xab8#64) .full wB8s ∗ ptsToU64 (spF + 0xac0#64) .full wC0s ∗ ptsTo (spF + 0xac8#64) .full pad8K ∗ ptsToUninit (spF + 0xad0#64) 0x1b0 ∗ MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap paK2 saK2 ∗ Frame) post := by
  dsimp only; set spF := rb0.sp - 0xcf0#64
  have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hsp_lt : spF.toNat + 0xc80 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  refine reaches_with_mdpSub mdpWin0bbcAtom 0x0bbc 0xf8 hpl hctx mdpWin0bbcAtom_ok rfl (by sep_frame; exact Entails.rfl) fun [_] hcodeB _ => ?_
  have _ := hcodeB
  dsimp only [PreKeySignalMessageOwn, MdpPpiEnv]; sym_open_inv as ⟨pad7Pm, hct_248, hpad7Pm⟩
  have hrepack_pm : (LibsignalBinary.Proofs.Protocol.DefsLayout.SignalMessageOwn m.Block a.ctPtr dqCt pm.message innerAddrs ∗ OptPreKeyIdAt (a.ctPtr + 0x78#64) dqCt pm.preKeyId ∗ RustBoxSliceOwn m.Block (a.ctPtr + 0x80#64) dqCt pm.serialized ∗ OptKyberPayloadOwn m.Block (a.ctPtr + 0x90#64) dqCt pm.kyberPayload ∗ PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗ IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey ∗ ptsToU32 (a.ctPtr + 0xe8#64) dqCt pm.registrationId ∗ ptsToU32 (a.ctPtr + 0xec#64) dqCt pm.signedPreKeyId ∗ ptsToU8 (a.ctPtr + 0xf0#64) dqCt pm.messageVersion ∗ ptsTo (a.ctPtr + 0xf1#64) dqCt pad7Pm) ⊢ PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs := by
    unfold PreKeySignalMessageOwn; refine Entails.trans ?_ (sepExists_intro _ pad7Pm); rw [pure_eq_emp ⟨hct_248, hpad7Pm⟩, emp_sepConj]; exact Entails.rfl
  rw [hkp_eq]; dsimp only [OptKyberPayloadOwn]; sym_open_inv as ⟨pad4Kp, hkp24, hl4Kp⟩
  refine reaches_apply_sub (rustBoxSlice_ptr_lens m.Block (a.ctPtr + 0x90#64) dqCt kp.ciphertext) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨ctBoxPtr, hct_ne⟩
  have hd8_dummy : ptsToUninit (spF + 0xd8#64) 0x9c8 = (ptsToUninit (spF + 0xd8#64) 0x318 ∗ ptsToUninit (spF + 0x3f0#64) 48 ∗ ptsToUninit (spF + 0x420#64) 0x680) := by
    rw [split_uninit (spF + 0xd8#64) 0x318 0x6b0 0x9c8, show (spF + 0xd8#64) + 0x318#64 = spF + 0x3f0#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd], split_uninit (spF + 0x3f0#64) 48 0x680 0x6b0, show (spF + 0x3f0#64) + 48#64 = spF + 0x420#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd]]
  sep_rw [Entails.of_eq hd8_dummy]
  have hdup_c : CodeAtomLoaded mdpWin0bbcAtom (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin0bbcAtom.id 0x0bbc) ∗ ctx ⊢ (CodeAtomLoaded mdpWin0bbcAtom (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin0bbcAtom.id 0x0bbc) ∗ ctx) ∗ (CodeAtomLoaded mdpWin0bbcAtom (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin0bbcAtom.id 0x0bbc) ∗ ctx) := Entails.of_eq (AtomSep.pers_dup _)
  refine reaches_apply_sub hdup_c (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (mdp_alloc_drop_dummy_spe_0cb4 ctx m a rb0 rC3 spF ctBoxPtr dqCt paK2 saK2 rem hpl hctx hrt_ctx hm hrt ha hsp_lt hspF_al (by omega) (by omega) (by omega) hct_ne hsp hx19 hx24 hx25 hx26 hx27 hx28 hx29 hsimdC3) fun pc' => ?_
  sym_open_inv as ⟨rPostDummy, hpc', hspPD, h19PD, h20PD, h21PD, h24PD, h25PD, h26PD, h27PD, h28PD, h29PD, hsimdPD2⟩; rw [hpc']
  refine reaches_apply_sub (sepImp_mp_swap (ptsToU64 (a.ctPtr + 0x90#64) dqCt ctBoxPtr) (RustBoxSliceOwn m.Block (a.ctPtr + 0x90#64) dqCt kp.ciphertext)) (by sep_frame; exact Entails.rfl) ?_
  have hrepack_kp1 : (RustBoxSliceOwn m.Block (a.ctPtr + 0x90#64) dqCt kp.ciphertext ∗ ptsToU32 ((a.ctPtr + 0x90#64) + 16#64) dqCt kp.preKeyId ∗ ptsTo ((a.ctPtr + 0x90#64) + 20#64) dqCt pad4Kp) ⊢ OptKyberPayloadOwn m.Block (a.ctPtr + 0x90#64) dqCt pm.kyberPayload := by
    rw [hkp_eq]; unfold OptKyberPayloadOwn; refine Entails.trans ?_ (sepExists_intro _ pad4Kp); rw [pure_eq_emp ⟨hkp24, hl4Kp⟩, emp_sepConj]; exact Entails.rfl
  refine reaches_apply_sub hrepack_kp1 (by sep_frame; exact Entails.rfl) ?_
  have h488_sp : ptsToUninit (a.futPtr + 0x488#64) 0x69 = (ptsToUninit (a.futPtr + 0x488#64) 8 ∗ ptsToUninit (a.futPtr + 0x490#64) 0x61) := by
    rw [split_uninit (a.futPtr + 0x488#64) 8 0x61 0x69, show (a.futPtr + 0x488#64) + 8#64 = a.futPtr + 0x490#64 by bv_omega]
  sep_rw [Entails.of_eq h488_sp]
  refine reaches_forget_u64 (spF + 0x70#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0x88#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit spF 0x68 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit spF 0x70 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit spF 0x78 0x10 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit spF 0x88 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xaa0#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0xaa8#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0xab0#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0xab8#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0xac0#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_ptsTo_len (spF + 0xac8#64) 8 hl8K (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0xd8#64) 0x318 48 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x348 0x680 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x9c8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x9d0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x9d8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x9e0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x9e8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x9f0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x9f8 0x1b0 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_maxLogSub mdpWin0bbcAtom 0x0bbc hlog (by sep_frame; exact Entails.rfl) ?_
  rw [regs_eq_of_fields rPostDummy { rPostDummy with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := a.ctPtr + 0x90#64, x24 := a.futPtr + 0x2c8#64, x25 := a.futPtr + 0x4f2#64, x26 := spF + 0x380#64, x27 := a.futPtr + 0x398#64, x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 } (hsp := hspPD) (h19 := h19PD) (h20 := h20PD) (h21 := h21PD) (h24 := h24PD) (h25 := h25PD) (h26 := h26PD) (h27 := h27PD) (h28 := h28PD) (h29 := h29PD)]
  cases hopk_id : pm.preKeyId with
  | none =>
    dsimp only [OptPreKeyIdAt]; sym_open_inv as ⟨tail4Opk, hopk8, hl4Opk⟩
    have ht4_sp : ptsTo ((a.ctPtr + 0x78#64) + 4#64) dqCt tail4Opk = ptsToU32 ((a.ctPtr + 0x78#64) + 4#64) dqCt (word32OfBytesLE tail4Opk 0) := by
      rcases tail4Opk with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;> try (exfalso; simp at hl4Opk; done)
      dsimp only [ptsToU32]; rw [leBytes32_word32_4]
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at ht4_sp ⊢; sep_rw [Entails.of_eq ht4_sp]
    sym_steps; sym_bind_regs rTo3604; exit_mdp2b_to ctx 0x3604#64
    sep_rw [Entails.of_eq ht4_sp.symm]
    have hrepack_opk0 : (ptsToU32 (a.ctPtr + 0x78#64) dqCt 0#32 ∗ ptsTo (a.ctPtr + 0x7c#64) dqCt tail4Opk) ⊢ OptPreKeyIdAt (a.ctPtr + 0x78#64) dqCt pm.preKeyId := by
      rw [hopk_id]; unfold OptPreKeyIdAt; simp only [BitVec.add_assoc, BitVec.reduceAdd]; refine Entails.trans ?_ (sepExists_intro _ tail4Opk); rw [pure_eq_emp ⟨hopk8, hl4Opk⟩, emp_sepConj]; exact Entails.rfl
    refine reaches_apply_sub hrepack_opk0 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_apply_sub hrepack_pm (by sep_frame; exact Entails.rfl) ?_
    refine reaches_with_mdpSub mdpWin3604Atom 0x3604 0 hpl hctx mdpWin3604Atom_ok rfl (by sep_frame; exact Entails.rfl) fun [_] hcode3604 _ => ?_
    have _ := hcode3604; sym_steps; sym_bind_regs rTo3660; exit_mdp2b_to ctx 0x3660#64
    have h490_sp : ptsToUninit (a.futPtr + 0x490#64) 0x61 = (ptsToUninit (a.futPtr + 0x490#64) 0x20 ∗ ptsToUninit (a.futPtr + 0x4b0#64) 1 ∗ ptsToUninit (a.futPtr + 0x4b1#64) 64) := by
      rw [split_uninit (a.futPtr + 0x490#64) 0x20 0x41 0x61, show (a.futPtr + 0x490#64) + 0x20#64 = a.futPtr + 0x4b0#64 by bv_omega, split_uninit (a.futPtr + 0x4b0#64) 1 64 0x41, show (a.futPtr + 0x4b0#64) + 1#64 = a.futPtr + 0x4b1#64 by bv_omega]
    sep_rw [Entails.of_eq h490_sp]
    refine reaches_materialize_uninit (a.futPtr + 0x4b1#64) 64 (by sep_frame; exact Entails.rfl) fun tail64Opk hl64Opk => ?_
    refine reaches_with_mdpSub mdpWin3660Atom 0x3660 0 hpl hctx mdpWin3660Atom_ok rfl (by sep_frame; exact Entails.rfl) fun [_] hcode3660 _ => ?_
    have _ := hcode3660; sym_steps to 0x08; sym_bind_regs rAt3668; exit_mdp2b_to ctx 0x3668#64
    have hpack_optkp0 : (ptsTo (a.futPtr + 1200#64) .full [0#8] ∗ ptsTo (a.futPtr + 0x4b1#64) .full tail64Opk) ⊢ OptKeyPairAt (a.futPtr + 0x4b0#64) .full none := by
      unfold OptKeyPairAt; refine Entails.trans ?_ (sepExists_intro _ tail64Opk); rw [pure_eq_emp ⟨by bv_omega, hl64Opk⟩, emp_sepConj]; dsimp only [ptsToU8]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
    refine reaches_apply_sub hpack_optkp0 (by sep_frame; exact Entails.rfl) ?_
    exact Reaches.mono_pre (by dsimp only [MdpPpiEnv, ptsToU8, ptsToU64, spF]; sep_frame; exact Entails.rfl)
      (mdp_ppi_dispatch_id_kp_3668 (rb := rAt3668) (pa := paK2 - mallocPhysCost 21) (sa := saK2 - mallocSlotsCost 21) (futOld := kpkFut) (vtOld := pl.atomAddr getKyberPreKeyFutVtAtom.id) m a hpl hctx hs ha hsp0 hf_le (by omega) (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd (simdV10To15Eq_upd (simdV10To15Eq_upd hsimdPD2)))
        (fun idKpFut rId a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 => Reaches.mono_pre (by dsimp only [MdpPpiEnv, ptsToU8, ptsToU64, spF]; sep_perm) (hok_no_opk idKpFut rId hopk_id a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13)))
  | some opkId =>
    dsimp only [OptPreKeyIdAt]; sym_open_inv as ⟨hopk8⟩
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sym_steps; sym_bind_regs rTo0d94; exit_mdp2b_to ctx 0x0d94#64
    have hrepack_opk1 : (ptsToU32 (a.ctPtr + 0x78#64) dqCt 1#32 ∗ ptsToU32 (a.ctPtr + 0x7c#64) dqCt opkId) ⊢ OptPreKeyIdAt (a.ctPtr + 0x78#64) dqCt pm.preKeyId := by
      rw [hopk_id]; unfold OptPreKeyIdAt; simp only [BitVec.add_assoc, BitVec.reduceAdd]; rw [pure_eq_emp hopk8, emp_sepConj]; exact Entails.rfl
    refine reaches_apply_sub hrepack_opk1 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_apply_sub hrepack_pm (by sep_frame; exact Entails.rfl) ?_
    refine reaches_pers_extract (vt_slot_get_opk hctx) (hk := ?_)
    refine reaches_with_mdpSub mdpWin0d94Atom 0x0d94 0 hpl hctx mdpWin0d94Atom_ok rfl (by sep_frame; exact Entails.rfl) fun [_] hcode0d94 _ => ?_
    have _ := hcode0d94; sym_steps to 0x10; sym_step; sym_bind_regs rCallOpk
    have hsimdCO : SimdV10To15Eq rb0 rCallOpk := simdV10To15Eq_upd (simdV10To15Eq_upd hsimdPD2)
    refine reaches_blr_call (rb := rCallOpk) (cap := rem) (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin0d94Atom.id 0x0d94).atomAddr mdpWin0d94Atom.id + 0x14#64)
      (AbiCallOk.mono_ctx (sepConj_elim_right _ _) (hs.get_opk_ok a.preKeyStorePtr opkId (paK2 - mallocPhysCost 21) (saK2 - mallocSlotsCost 21))) hspF_al rfl (by dsimp [getPreKeySpec, boxed16IdTraitSpec]; omega)
      (by rw [show rCallOpk.sp = spF from rfl]; dsimp only [getPreKeySpec, boxed16IdTraitSpec]; rw [pure_eq_emp ⟨rfl, by simp [rCallOpk], by omega, by omega⟩, emp_sepConj]; sep_frame; try exact Entails.rfl) fun rOpk1 hcsOpk1 => ?_
    rw [show rCallOpk.sp = spF from rfl]; dsimp only [getPreKeySpec, boxed16IdTraitSpec]; sym_open_inv as ⟨hvt_opk⟩
    have hsimdOpk1 : SimdV10To15Eq rb0 rOpk1 := simdV10To15Eq_step hsimdCO hcsOpk1
    rw [regs_eq_of_fields rOpk1 { rOpk1 with sp := spF, x1 := pl.atomAddr getPreKeyFutVtAtom.id, x19 := a.futPtr, x20 := a.pollSretPtr, x25 := a.futPtr + 0x4f2#64, x26 := spF + 0x380#64, x27 := a.futPtr + 0x398#64, x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 } (hsp := hcsOpk1.sp_eq) (h1 := hvt_opk) (h19 := hcsOpk1.x19_eq) (h20 := hcsOpk1.x20_eq) (h25 := hcsOpk1.x25_eq) (h26 := hcsOpk1.x26_eq) (h27 := hcsOpk1.x27_eq) (h28 := hcsOpk1.x28_eq) (h29 := hcsOpk1.x29_eq)]
    sym_steps; sym_bind_regs rOutOpk; exit_mdp2b_to ctx 0x0968#64
    exact Reaches.mono_pre (by dsimp only [MdpPpiEnv, ptsToU8, ptsToU64, spF]; refine Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_elim_left _ _))
      (hok_some_opk opkId rOpk1.x0 rOutOpk hopk_id rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsimdOpk1))

set_option maxHeartbeats 400000 in
/-- Handles the `some kpkRec` branch of `mdp_ppi_get_kpk_0934` from `+0x0bbc` to `+0x0cb4`: drops
`kpkFut`, decodes `kem::KeyPair`, frees `kpkRec`'s three `Vec<u8>` buffers, and delegates to
`mdp_ppi_kpk_tail_0cb4` (or `mdp_ppi_kpk_serde_err_1444` on error). -/
private theorem mdp_ppi_kpk_some_0bbc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs) {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortPre Frame : SepProp}
    {rb0 rToBbc : MachineRegs} {rem pa sa paK saK capPub capPriv capSig : Nat} {kpkFut pubPtr privPtr sigPtr wD0 : BitVec 64}
    {pad4Kpk : List (BitVec 8)} {kpkRec : SignedPreKeyRecordStructure} {dqCt dqKpkOt dqKpkLr dqFs : Dfrac}
    {entries : FsPath → Option FsEntry} {chKpkOt chKpkLr : DirChanges}
    {pm : PreKeySignalMessage} {kp : KyberPayload} {innerAddrs : Option (List (BitVec 8))}
    {ourSpkKp : KeyPair} {curr' : Option ProtoSessionData} {post : BitVec 64 → SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ m.Ctx) (hrt : RuntimeSatisfiesModule pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hp : CliExtProtocol onExit pl ctx m F K pops abortPre) (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (ha : MdpFrontArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
    (hrem : 64 + m.mallocStackNeed + m.freeStackNeed ≤ rem)
    (hpa : 4500000 + sops.kpkPollPhys ≤ pa) (hsa : 256 + sops.kpkPollSlots ≤ sa)
    (hpaK : pa - sops.kpkPollPhys ≤ paK) (hsaK : sa - sops.kpkPollSlots ≤ saK)
    (hkp_eq : pm.kyberPayload = some kp) (hkpk : evalGetKyberPreKey entries chKpkOt chKpkLr kp.preKeyId = some kpkRec)
    (hfut_ne : kpkFut ≠ 0#64) (hl4Kpk : pad4Kpk.length = 4)
    (hpub_le : kpkRec.publicKey.length ≤ capPub) (hcapPub63 : capPub < 2 ^ 63) (hpub_ne : pubPtr ≠ 0#64) (hpub_bnd : pubPtr.toNat + capPub ≤ 2 ^ 64)
    (hpriv_le : kpkRec.privateKey.length ≤ capPriv) (hcapPriv63 : capPriv < 2 ^ 63) (hpriv_ne : privPtr ≠ 0#64) (hpriv_bnd : privPtr.toNat + capPriv ≤ 2 ^ 64)
    (hsig_le : kpkRec.signature.length ≤ capSig) (hcapSig63 : capSig < 2 ^ 63) (hsig_ne : sigPtr ≠ 0#64) (hsig_bnd : sigPtr.toNat + capSig ≤ 2 ^ 64)
    (hsp : rToBbc.sp = rb0.sp - 0xcf0#64) (hx19 : rToBbc.x19 = a.futPtr) (hx20 : rToBbc.x20 = a.cxPtr)
    (hx21 : rToBbc.x21 = a.futPtr + 0x390#64) (hx25 : rToBbc.x25 = a.futPtr + 0x4f2#64)
    (hx26 : rToBbc.x26 = (rb0.sp - 0xcf0#64) + 0x380#64) (hx27 : rToBbc.x27 = a.futPtr + 0x398#64)
    (hx28 : rToBbc.x28 = BitVec.ofNat 64 capPub) (hx29 : rToBbc.x29 = rb0.sp - 0x60#64)
    (hsimd : SimdV10To15Eq rb0 rToBbc)
    (hcont_err : (evalGetKyberPreKey entries chKpkOt chKpkLr kp.preKeyId = none ∨ ∃ kpkRec, evalGetKyberPreKey entries chKpkOt chKpkLr kp.preKeyId = some kpkRec ∧ kemKeyPairOpt kpkRec.publicKey kpkRec.privateKey = none) → ∀ paE saE w0 tail40 rErr, pa - (2500000 + sops.kpkPollPhys) ≤ paE → sa - (160 + sops.kpkPollSlots) ≤ saE → tail40.length = 40 → rErr.sp = rb0.sp - 0xcf0#64 → rErr.x19 = a.futPtr → rErr.x20 = a.pollSretPtr → rErr.x27 = (rb0.sp - 0xcf0#64) + 0x220#64 → rErr.x23 = w0 → rErr.x22.truncate 32 = word32OfBytesLE tail40 0 → SimdV10To15Eq rb0 rErr → Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x3558#64) (MdpErr3558Pre m a rb0 rErr rem paE saE w0 tail40 [] curr' ctx (PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗ DirOwn m.Block a.kyberPreKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 dqKpkOt chKpkOt ∗ DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 dqKpkLr chKpkLr ∗ openatCap ∗ fsEntries dqFs entries ∗ Frame)) post)
    (hok_no_opk : ∀ kpkRec kpkPub kpkSec idKpFut paN saN wB0' wD0' rId, evalGetKyberPreKey entries chKpkOt chKpkLr kp.preKeyId = some kpkRec → kemKeyPairOpt kpkRec.publicKey kpkRec.privateKey = some (kpkPub, kpkSec) → pm.preKeyId = none → pa - (4500000 + sops.kpkPollPhys) ≤ paN → sa - (256 + sops.kpkPollSlots) ≤ saN → rId.sp = rb0.sp - 0xcf0#64 → rId.x0 = idKpFut → rId.x1 = pl.atomAddr getIdentityKeyPairFutVtAtom.id → rId.x19 = a.futPtr → rId.x20 = a.pollSretPtr → rId.x21 = a.futPtr + 0x390#64 → rId.x24 = a.futPtr + 0x2c8#64 → rId.x25 = a.futPtr + 0x4f2#64 → rId.x26 = (rb0.sp - 0xcf0#64) + 0x380#64 → rId.x27 = a.futPtr + 0x398#64 → rId.x28 = a.cxPtr → rId.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 rId →
      let spF := rb0.sp - 0xcf0#64
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x0748#64) (ctx ∗ regsOwn rId ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗ ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗ SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] curr' ∗ ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗ ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗ MdpPpiEnv pl a ∗ KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗ KemKeyPairOwn m.Block (a.futPtr + 0x3d8#64) .full kpkPub kpkSec ∗ ptsToU64 (a.futPtr + 0x488#64) .full (a.ctPtr + 0x90#64) ∗ ptsToUninit (a.futPtr + 0x490#64) 0x20 ∗ OptKeyPairAt (a.futPtr + 0x4b0#64) .full none ∗ ptsToU8 (a.futPtr + 0x4f1#64) .full 1#8 ∗ ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗ ptsToUninit (a.futPtr + 0x4f3#64) 5 ∗ ptsToU64 (a.futPtr + 0x4f8#64) .full idKpFut ∗ ptsToU64 (a.futPtr + 0x500#64) .full (pl.atomAddr getIdentityKeyPairFutVtAtom.id) ∗ ptsToUninit (a.futPtr + 0x508#64) 0x2d0 ∗ BoxedFuture16SelfOwn m.Block idKpFut a.identityStorePtr 0#8 ∗ PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗ DirOwn m.Block a.kyberPreKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 dqKpkOt chKpkOt ∗ DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 dqKpkLr chKpkLr ∗ openatCap ∗ fsEntries dqFs entries ∗ ptsToUninit spF 0x90 ∗ ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗ ptsToUninit (spF + 0x98#64) 0x10 ∗ ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗ ptsToU64 (spF + 0xb0#64) .full wB0' ∗ ptsToU64 (spF + 0xb8#64) .full (a.futPtr + 0x390#64) ∗ ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗ ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗ ptsToU64 (spF + 0xd0#64) .full wD0' ∗ ptsToUninit (spF + 0xd8#64) 0xba8 ∗ MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap paN saN ∗ Frame) post)
    (hok_some_opk : ∀ kpkRec kpkPub kpkSec opkId opkFut paO saO wB0' wD0' rOpk, evalGetKyberPreKey entries chKpkOt chKpkLr kp.preKeyId = some kpkRec → kemKeyPairOpt kpkRec.publicKey kpkRec.privateKey = some (kpkPub, kpkSec) → pm.preKeyId = some opkId → pa - (4500000 + sops.kpkPollPhys) ≤ paO → sa - (256 + sops.kpkPollSlots) ≤ saO → rOpk.sp = rb0.sp - 0xcf0#64 → rOpk.x0 = opkFut → rOpk.x1 = pl.atomAddr getPreKeyFutVtAtom.id → rOpk.x19 = a.futPtr → rOpk.x20 = a.pollSretPtr → rOpk.x21 = a.futPtr + 0x390#64 → rOpk.x25 = a.futPtr + 0x4f2#64 → rOpk.x26 = (rb0.sp - 0xcf0#64) + 0x380#64 → rOpk.x27 = a.futPtr + 0x398#64 → rOpk.x28 = a.cxPtr → rOpk.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 rOpk →
      let spF := rb0.sp - 0xcf0#64
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x0968#64) (ctx ∗ regsOwn rOpk ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗ ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗ SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] curr' ∗ ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗ ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗ MdpPpiEnv pl a ∗ KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗ KemKeyPairOwn m.Block (a.futPtr + 0x3d8#64) .full kpkPub kpkSec ∗ ptsToU64 (a.futPtr + 0x488#64) .full (a.ctPtr + 0x90#64) ∗ ptsToUninit (a.futPtr + 0x490#64) 0x61 ∗ ptsToU8 (a.futPtr + 0x4f1#64) .full 1#8 ∗ ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗ ptsToUninit (a.futPtr + 0x4f3#64) 5 ∗ ptsToU64 (a.futPtr + 0x4f8#64) .full opkFut ∗ ptsToU64 (a.futPtr + 0x500#64) .full (pl.atomAddr getPreKeyFutVtAtom.id) ∗ ptsToUninit (a.futPtr + 0x508#64) 0x2d0 ∗ BoxedFuture16IdOwn m.Block opkFut a.preKeyStorePtr opkId 0#8 ∗ PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗ DirOwn m.Block a.kyberPreKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 dqKpkOt chKpkOt ∗ DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 dqKpkLr chKpkLr ∗ openatCap ∗ fsEntries dqFs entries ∗ ptsToUninit spF 0x90 ∗ ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗ ptsToUninit (spF + 0x98#64) 0x10 ∗ ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗ ptsToU64 (spF + 0xb0#64) .full wB0' ∗ ptsToU64 (spF + 0xb8#64) .full (a.futPtr + 0x390#64) ∗ ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗ ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗ ptsToU64 (spF + 0xd0#64) .full wD0' ∗ ptsToUninit (spF + 0xd8#64) 0xba8 ∗ MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap paO saO ∗ Frame) post) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x0bbc#64)
      (ctx ∗ regsOwn rToBbc ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗ ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗ SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] curr' ∗ ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗ ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗ MdpPpiEnv pl a ∗ KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗ ptsToUninit (a.futPtr + 0x3d8#64) 0x20 ∗ ptsToUninit (a.futPtr + 0x488#64) 0x69 ∗ ptsToU8 (a.futPtr + 0x4f1#64) .full 0#8 ∗ ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗ ptsToUninit (a.futPtr + 0x4f3#64) 5 ∗ ptsToU64 (a.futPtr + 0x4f8#64) .full kpkFut ∗ ptsToU64 (a.futPtr + 0x500#64) .full (pl.atomAddr getKyberPreKeyFutVtAtom.id) ∗ ptsToUninit (a.futPtr + 0x508#64) 0x2d0 ∗ ptsToUninit kpkFut 16 ∗ m.Block kpkFut 16 ∗ ptsToU64 (spF + 0x3f0#64) .full (BitVec.ofNat 64 capPub) ∗ ptsToU64 (spF + 0x3f8#64) .full pubPtr ∗ ptsToU64 (spF + 0x400#64) .full (BitVec.ofNat 64 kpkRec.publicKey.length) ∗ ptsTo pubPtr .full kpkRec.publicKey ∗ VecTailOwn m.Block pubPtr kpkRec.publicKey.length capPub ∗ ptsToU64 (spF + 0x408#64) .full (BitVec.ofNat 64 capPriv) ∗ ptsToU64 (spF + 0x410#64) .full privPtr ∗ ptsToU64 (spF + 0x418#64) .full (BitVec.ofNat 64 kpkRec.privateKey.length) ∗ ptsTo privPtr .full kpkRec.privateKey ∗ VecTailOwn m.Block privPtr kpkRec.privateKey.length capPriv ∗ ptsToU64 (spF + 0x420#64) .full (BitVec.ofNat 64 capSig) ∗ ptsToU64 (spF + 0x428#64) .full sigPtr ∗ ptsToU64 (spF + 0x430#64) .full (BitVec.ofNat 64 kpkRec.signature.length) ∗ ptsTo sigPtr .full kpkRec.signature ∗ VecTailOwn m.Block sigPtr kpkRec.signature.length capSig ∗ ptsToU64 (spF + 0x438#64) .full kpkRec.timestamp ∗ ptsToU32 (spF + 0x440#64) .full kpkRec.id ∗ ptsTo (spF + 0x444#64) .full pad4Kpk ∗ PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗ DirOwn m.Block a.kyberPreKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 dqKpkOt chKpkOt ∗ DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 dqKpkLr chKpkLr ∗ openatCap ∗ fsEntries dqFs entries ∗ ptsToUninit spF 0x68 ∗ ptsToUninit (spF + 0x68#64) 8 ∗ ptsToUninit (spF + 0x70#64) 8 ∗ ptsToUninit (spF + 0x78#64) 0x10 ∗ ptsToUninit (spF + 0x88#64) 16 ∗ ptsToUninit (spF + 0x98#64) 0x10 ∗ ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗ ptsToUninit (spF + 0xb0#64) 16 ∗ ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗ ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗ ptsToU64 (spF + 0xd0#64) .full wD0 ∗ ptsToUninit (spF + 0xd8#64) 0x318 ∗ ptsToUninit (spF + 0x448#64) 0x658 ∗ ptsToUninit (spF + 0xaa0#64) 48 ∗ ptsToUninit (spF + 0xad0#64) 0x1b0 ∗ MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap paK saK ∗ Frame) post := by
  dsimp only; set spF := rb0.sp - 0xcf0#64
  have hsret_48 : a.pollSretPtr.toNat + 48 ≤ 2 ^ 64 := ha.2.2.1; have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hsp_lt : spF.toNat + 0xc80 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hmc1568 := mallocPhysCost_le_linear 1568; have hsc1568 := mallocSlotsCost_le_const 1568
  have hmc3168 := mallocPhysCost_le_linear 3168; have hsc3168 := mallocSlotsCost_le_const 3168
  have hmc21 := mallocPhysCost_le_linear 21; have hsc21 := mallocSlotsCost_le_const 21
  have hmc16 := mallocPhysCost_le_linear 16; have hsc16 := mallocSlotsCost_le_const 16
  have ⟨_, hnot1⟩ := cap64_not_niche hcapPub63
  refine reaches_with_fut_vt hs.vt_get_kpk (hk := ?_); dsimp only
  refine reaches_with_mdpSub mdpWin0bbcAtom 0x0bbc 0 hpl hctx mdpWin0bbcAtom_ok rfl (by sep_frame; exact Entails.rfl) fun [_] hcodeB hvenB => ?_
  have _ := hcodeB; have hv54 := hvenB mdpWin0bbcAtom.id 0x54; have hv78 := hvenB mdpWin0bbcAtom.id 0x78; have hvc0 := hvenB mdpWin0bbcAtom.id 0xc0; have hvdc := hvenB mdpWin0bbcAtom.id 0xdc; have hvf4 := hvenB mdpWin0bbcAtom.id 0xf4
  have _ := hv54; have _ := hv78; have _ := hvc0; have _ := hvdc; have _ := hvf4
  rw [regs_eq_of_fields rToBbc { rToBbc with sp := spF, x19 := a.futPtr, x20 := a.cxPtr, x21 := a.futPtr + 0x390#64, x25 := a.futPtr + 0x4f2#64, x26 := spF + 0x380#64, x27 := a.futPtr + 0x398#64, x28 := BitVec.ofNat 64 capPub, x29 := rb0.sp - 0x60#64 } (hsp := hsp) (h19 := hx19) (h20 := hx20) (h21 := hx21) (h25 := hx25) (h26 := hx26) (h27 := hx27) (h28 := hx28) (h29 := hx29)]
  sym_steps to 0x38; sym_bind_regs rPreD; have hsimdPD : SimdV10To15Eq rb0 rPreD := simdV10To15Eq_upd hsimd
  refine reaches_step_sub ctx mdpWin0bbcAtom 0x0bbc rPreD spF rem
    (pcEnd := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin0bbcAtom.id 0x0bbc).atomAddr mdpWin0bbcAtom.id + 0x44#64)
    (by sep_frame; exact Entails.rfl)
    (fun [_] => by
      sym_branch hdz
      · sym_pack_post
      · sym_steps to 0x40; sym_step; sym_bind_regs rCD
        refine reaches_blr_call (rb := rCD) (cap := rem) (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin0bbcAtom.id 0x0bbc).atomAddr mdpWin0bbcAtom.id + 0x44#64) (AbiCallOk.mono_ctx (sepConj_elim_right _ _) hs.fut_drop_noop_ok) hspF_al rfl (by dsimp [noopRetSpec]; omega) (by rw [show rCD.sp = spF from rfl]; dsimp only [noopRetSpec]; sep_frame; exact Entails.rfl) fun rD1 _ => ?_
        rw [show rCD.sp = spF from rfl]; dsimp only [noopRetSpec]; sym_pack_post)
    fun rD hcsD => ?_
  have hsimdD : SimdV10To15Eq rb0 rD := simdV10To15Eq_step hsimdPD hcsD
  rw [regs_eq_of_fields rD { rD with sp := spF, x19 := a.futPtr, x20 := a.cxPtr, x21 := kpkFut, x22 := BitVec.ofNat 64 kpkRec.publicKey.length, x23 := pubPtr, x24 := pl.atomAddr getKyberPreKeyFutVtAtom.id, x25 := a.futPtr + 0x4f2#64, x26 := spF + 0x380#64, x27 := BitVec.ofNat 64 kpkRec.privateKey.length, x28 := BitVec.ofNat 64 capPub, x29 := rb0.sp - 0x60#64 } (hsp := hcsD.sp_eq) (h19 := hcsD.x19_eq) (h20 := hcsD.x20_eq) (h21 := hcsD.x21_eq) (h22 := hcsD.x22_eq) (h23 := hcsD.x23_eq) (h24 := hcsD.x24_eq) (h25 := hcsD.x25_eq) (h26 := hcsD.x26_eq) (h27 := hcsD.x27_eq) (h28 := hcsD.x28_eq) (h29 := hcsD.x29_eq)]
  have hfree_rem : m.freeStackNeed ≤ rem := by omega
  sym_steps; sym_call (liftMdpSymOk mdpWin0bbcAtom 0x0bbc (dealloc_no_refund_in_hrm_ctx m kpkFut 16 paK saK hpl hrt_ctx hm))
  sym_bind_regs rF; have hcsF := ‹CalleeSavedPreserved _ _›; have hsimdF : SimdV10To15Eq rb0 rF := simdV10To15Eq_upd (simdV10To15Eq_step hsimdD hcsF)
  sym_steps; sym_branch hbr1
  · exact False.elim (neg1_add1_ne_zero hnot1 (by simpa using hbr1))
  · have hpub63 : kpkRec.publicKey.length < 2 ^ 63 := by omega
    have hpriv63 : kpkRec.privateKey.length < 2 ^ 63 := by omega
    have hpub_lt : pubPtr.toNat + kpkRec.publicKey.length ≤ 2 ^ 64 := by omega
    have hpriv_lt : privPtr.toNat + kpkRec.privateKey.length ≤ 2 ^ 64 := by omega
    have haa0_48 : (spF + 2720#64).toNat + 48 ≤ 2 ^ 64 := by bv_omega
    have hst_kem : 64 + m.mallocStackNeed + m.freeStackNeed ≤ rem := by omega
    have hpa_kem : mallocPhysCost 1568 + mallocPhysCost 3168 ≤ paK := by omega
    have hsa_kem : mallocSlotsCost 1568 + mallocSlotsCost 3168 ≤ saK := by omega
    sym_steps; sym_call (liftMdpSymOk mdpWin0bbcAtom 0x0bbc (hp.kem_kp_serde_ok (spF + 2720#64) pubPtr privPtr .full .full kpkRec.publicKey kpkRec.privateKey paK saK))
    sym_bind_regs rKem; have hcsKem := ‹CalleeSavedPreserved _ _›; have hsimdKem : SimdV10To15Eq rb0 rKem := simdV10To15Eq_upd (simdV10To15Eq_step hsimdF hcsKem)
    refine reaches_forget_vec_to_opt m.Block pubPtr kpkRec.publicKey capPub hpub_le hpub_bnd (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_vec_to_opt m.Block privPtr kpkRec.privateKey capPriv hpriv_le hpriv_bnd (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_vec_to_opt m.Block sigPtr kpkRec.signature capSig hsig_le hsig_bnd (by sep_frame; exact Entails.rfl) ?_
    sep_rw [Entails.of_eq (RatchetClone0.ptsToU64_pair_eq (spF + 0x88#64) (BitVec.ofNat 64 capPriv) (a.futPtr + 0x398#64)).symm]
    sep_rw [Entails.of_eq (RatchetClone0.ptsToU64_pair_eq (spF + 0xb0#64) (BitVec.ofNat 64 capSig) (a.futPtr + 0x390#64)).symm]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_forget_u64 (spF + 0x3f0#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0x3f8#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0x400#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0x408#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0x410#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0x418#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0x420#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0x428#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0x430#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0x438#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u32 (spF + 0x440#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_ptsTo_len (spF + 0x444#64) 4 hl4Kpk (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xd8#64) 0x318 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x320 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x328 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x330 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x338 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x340 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x348 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x350 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x358 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x360 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x368 4 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x36c 4 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x370 0x658 (by decide) (by sep_frame; exact Entails.rfl) ?_
    cases hkem : kemKeyPairOpt kpkRec.publicKey kpkRec.privateKey with
    | none =>
      dsimp only [ResultNeg2AnyErrOwn]
      refine reaches_apply_sub (kemKeyPairHeapAfter_exists m kpkRec.publicKey kpkRec.privateKey paK saK) (by sep_frame; exact Entails.rfl) ?_
      sym_open_inv as ⟨paE, saE, hpaE, hsaE⟩
      refine reaches_apply_sub (relocHead_speAny m.Block (spF + 2720#64) a.pollSretPtr hsret_48) (by sep_frame; exact Entails.rfl) ?_
      sym_open_inv as ⟨wSpe, bs40, hwSpe, hl40⟩
      have h40_sp := split_tail40_words5 ((spF + 2720#64) + 8#64) hl40
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h40_sp; sep_rw [Entails.of_eq h40_sp]
      sym_steps; sym_branch hbr_kem2; swap
      · exact False.elim (neg2_add2_ne_zero hwSpe.1 (by simpa using hbr_kem2))
      · sym_bind_regs rTo1444; exit_mdp2b_to ctx 0x1444#64
        sep_rw [Entails.of_eq h40_sp.symm]
        exact Reaches.mono_pre (by dsimp only [PollReadyVecResultOwn, ptsToU64, spF]; refine Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_elim_left _ _))
          (mdp_ppi_kpk_serde_err_1444 (Frame := PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗ DirOwn m.Block a.kyberPreKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 dqKpkOt chKpkOt ∗ DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 dqKpkLr chKpkLr ∗ openatCap ∗ fsEntries dqFs entries ∗ Frame) (r := rTo1444) (futKpk := kpkFut) (vtKpk := pl.atomAddr getKyberPreKeyFutVtAtom.id) (wSpe := wSpe) (bs40 := bs40) m a hpl hctx hrt_ctx hm hlog ha hsp0 hf_le (by omega) hwSpe hl40 hcapPub63 hcapPriv63 hcapSig63 hpub_ne hpriv_ne hsig_ne rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsimdKem)
            (fun rErr => hcont_err (Or.inr ⟨kpkRec, hkpk, hkem⟩) paE saE wSpe bs40 rErr (by omega) (by omega) hl40))
    | some kemPair =>
      rcases kemPair with ⟨kpkPub, kpkSec⟩
      rw [kemKeyPairHeapAfter_eq_some m paK saK hkem]
      obtain ⟨paK2, hpaK2⟩ : ∃ n, paK - mallocPhysCost 1568 - mallocPhysCost 3168 = n := ⟨_, rfl⟩
      obtain ⟨saK2, hsaK2⟩ : ∃ n, saK - mallocSlotsCost 1568 - mallocSlotsCost 3168 = n := ⟨_, rfl⟩
      rw [hpaK2, hsaK2]
      dsimp only [ResultNeg2AnyErrOwn, KemKeyPairOwn, RustBoxSliceOwn]
      sym_open_inv as ⟨pad8K, ekPtr, dkPtr, _, _, hl8K, _, hek_len, hdk_len, _, hek_63, hek_ne, hek_bnd, _, hdk_63, hdk_ne, hdk_bnd⟩
      simp only [hek_len, hdk_len, show ¬(1568 = 0) by decide, show ¬(3168 = 0) by decide, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
      have h3d8_sp : ptsToUninit (a.futPtr + 0x3d8#64) 0x20 = (ptsToUninit (a.futPtr + 0x3d8#64) 8 ∗ ptsToUninit (a.futPtr + 0x3e0#64) 8 ∗ ptsToUninit (a.futPtr + 0x3e8#64) 8 ∗ ptsToUninit (a.futPtr + 0x3f0#64) 8) := by
        rw [split_uninit (a.futPtr + 0x3d8#64) 8 24 0x20, show (a.futPtr + 0x3d8#64) + 8#64 = a.futPtr + 0x3e0#64 by bv_omega, split_uninit (a.futPtr + 0x3e0#64) 8 16 24, show (a.futPtr + 0x3e0#64) + 8#64 = a.futPtr + 0x3e8#64 by bv_omega, split_uninit (a.futPtr + 0x3e8#64) 8 8 16, show (a.futPtr + 0x3e8#64) + 8#64 = a.futPtr + 0x3f0#64 by bv_omega]
      sep_rw [Entails.of_eq h3d8_sp]
      sym_steps to 0xb0; sym_bind_regs rC1Pre; have hsimdC1P : SimdV10To15Eq rb0 rC1Pre := simdV10To15Eq_upd hsimdKem
      have hpack_kem : (ptsTo (a.futPtr + 984#64) .full (leBytes64 ekPtr) ∗ ptsTo (a.futPtr + 992#64) .full (leBytes64 (BitVec.ofNat 64 1568)) ∗ ptsTo (a.futPtr + 1000#64) .full (leBytes64 dkPtr) ∗ ptsTo (a.futPtr + 1008#64) .full (leBytes64 (BitVec.ofNat 64 3168)) ∗ ptsTo ekPtr .full kpkPub ∗ m.Block ekPtr 1568 ∗ ptsTo dkPtr .full kpkSec ∗ m.Block dkPtr 3168) ⊢ KemKeyPairOwn m.Block (a.futPtr + 0x3d8#64) .full kpkPub kpkSec := by
        unfold KemKeyPairOwn RustBoxSliceOwn
        have h1 : (ptsTo (a.futPtr + 984#64) .full (leBytes64 ekPtr) ∗ ptsTo (a.futPtr + 992#64) .full (leBytes64 (BitVec.ofNat 64 1568)) ∗ ptsTo ekPtr .full kpkPub ∗ m.Block ekPtr 1568) ⊢ ∃ₛ b, ⌜(a.futPtr + 0x3d8#64).toNat + 16 ≤ 2 ^ 64 ∧ kpkPub.length < 2 ^ 63 ∧ b ≠ 0#64 ∧ b.toNat + kpkPub.length ≤ 2 ^ 64⌝ ∗ ptsToU64 (a.futPtr + 0x3d8#64) .full b ∗ ptsToU64 ((a.futPtr + 0x3d8#64) + 8#64) .full (BitVec.ofNat 64 kpkPub.length) ∗ (if kpkPub.length = 0 then emp else ptsTo b .full kpkPub ∗ (if Dfrac.full = Dfrac.full then m.Block b kpkPub.length else emp)) := by
          refine Entails.trans ?_ (sepExists_intro _ ekPtr); rw [pure_eq_emp ⟨by bv_omega, hek_63, hek_ne, hek_bnd⟩, emp_sepConj]; simp only [hek_len, show ¬(1568 = 0) by decide, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]; dsimp only [ptsToU64]; sep_perm
        have h2 : (ptsTo (a.futPtr + 1000#64) .full (leBytes64 dkPtr) ∗ ptsTo (a.futPtr + 1008#64) .full (leBytes64 (BitVec.ofNat 64 3168)) ∗ ptsTo dkPtr .full kpkSec ∗ m.Block dkPtr 3168) ⊢ ∃ₛ b, ⌜((a.futPtr + 0x3d8#64) + 16#64).toNat + 16 ≤ 2 ^ 64 ∧ kpkSec.length < 2 ^ 63 ∧ b ≠ 0#64 ∧ b.toNat + kpkSec.length ≤ 2 ^ 64⌝ ∗ ptsToU64 ((a.futPtr + 0x3d8#64) + 16#64) .full b ∗ ptsToU64 (((a.futPtr + 0x3d8#64) + 16#64) + 8#64) .full (BitVec.ofNat 64 kpkSec.length) ∗ (if kpkSec.length = 0 then emp else ptsTo b .full kpkSec ∗ (if Dfrac.full = Dfrac.full then m.Block b kpkSec.length else emp)) := by
          refine Entails.trans ?_ (sepExists_intro _ dkPtr); rw [pure_eq_emp ⟨by bv_omega, hdk_63, hdk_ne, hdk_bnd⟩, emp_sepConj]; simp only [hdk_len, show ¬(3168 = 0) by decide, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]; dsimp only [ptsToU64]; sep_perm
        rw [pure_eq_emp ⟨by bv_omega, hek_len, hdk_len⟩, emp_sepConj]
        exact Entails.trans (by sep_perm) (AtomSep.sepConj_mono h1 h2)
      refine reaches_apply_sub hpack_kem (by sep_frame; exact Entails.rfl) ?_
      refine reaches_cond_dealloc_sub ctx mdpWin0bbcAtom 0x0bbc m rC1Pre spF pubPtr capPub paK2 saK2 rem
        (pcEnd := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin0bbcAtom.id 0x0bbc).atomAddr mdpWin0bbcAtom.id + 0xc4#64)
        (by sep_frame; exact Entails.rfl) (fun [_] => by mdp_cond_dealloc m hpl hrt_ctx hm mdpWin0bbcAtom 0x0bbc capPub hcapPub63 pubPtr paK2 saK2) fun rC1 hcsC1 => ?_
      have hsimdC1 : SimdV10To15Eq rb0 rC1 := simdV10To15Eq_step hsimdC1P hcsC1
      rw [regs_eq_of_fields rC1 { rC1 with sp := spF, x19 := a.futPtr, x20 := a.cxPtr, x26 := spF + 0x380#64, x29 := rb0.sp - 0x60#64 } (hsp := hcsC1.sp_eq) (h19 := hcsC1.x19_eq) (h20 := hcsC1.x20_eq) (h26 := hcsC1.x26_eq) (h29 := hcsC1.x29_eq)]
      sep_rw [Entails.of_eq (RatchetClone0.ptsToU64_pair_eq (spF + 0x88#64) (BitVec.ofNat 64 capPriv) (a.futPtr + 0x398#64))]
      sym_steps to 0xd4; sym_bind_regs rC2Pre; have hsimdC2P : SimdV10To15Eq rb0 rC2Pre := simdV10To15Eq_upd hsimdC1
      refine reaches_cond_dealloc_sub ctx mdpWin0bbcAtom 0x0bbc m rC2Pre spF privPtr capPriv paK2 saK2 rem
        (pcEnd := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin0bbcAtom.id 0x0bbc).atomAddr mdpWin0bbcAtom.id + 0xe0#64)
        (by sep_frame; exact Entails.rfl)
        (fun [_] => by
          dsimp only [OptBlockOwn]; cases capPriv with
          | zero => simp only [↓reduceIte, emp_sepConj]; sym_steps; sym_pack_post
          | succ c =>
            have hnz : BitVec.ofNat 64 (c + 1) ≠ 0#64 := (cap64_zero_iff hcapPriv63).not.mpr (Nat.succ_ne_zero c)
            simp only [Nat.succ_ne_zero, ↓reduceIte]; sym_branch hz
            · exact False.elim (hnz (by simpa using hz))
            · sym_steps; sym_call (liftMdpSymOk mdpWin0bbcAtom 0x0bbc (dealloc_no_refund_in_hrm_ctx m privPtr (c + 1) paK2 saK2 hpl hrt_ctx hm)); sym_pack_post)
        fun rC2 hcsC2 => ?_
      have hsimdC2 : SimdV10To15Eq rb0 rC2 := simdV10To15Eq_step hsimdC2P hcsC2
      rw [regs_eq_of_fields rC2 { rC2 with sp := spF, x19 := a.futPtr, x20 := a.cxPtr, x24 := a.futPtr + 0x2c8#64, x25 := a.futPtr + 0x4f2#64, x26 := spF + 0x380#64, x27 := a.futPtr + 0x398#64, x29 := rb0.sp - 0x60#64 } (hsp := hcsC2.sp_eq) (h19 := hcsC2.x19_eq) (h20 := hcsC2.x20_eq) (h24 := hcsC2.x24_eq) (h25 := hcsC2.x25_eq) (h26 := hcsC2.x26_eq) (h27 := hcsC2.x27_eq) (h29 := hcsC2.x29_eq)]
      sym_steps to 0xe8; sym_bind_regs rC3Pre; have hsimdC3P : SimdV10To15Eq rb0 rC3Pre := simdV10To15Eq_upd hsimdC2
      refine reaches_cond_dealloc_slot ctx mdpWin0bbcAtom 0x0bbc m rC3Pre spF (spF + 0x70#64) sigPtr capSig paK2 saK2 rem
        (pcEnd := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin0bbcAtom.id 0x0bbc).atomAddr mdpWin0bbcAtom.id + 0xf8#64)
        (by (try dsimp only [ptsToU64]); sep_frame; exact Entails.rfl) (fun [_] => by mdp_cond_dealloc m hpl hrt_ctx hm mdpWin0bbcAtom 0x0bbc capSig hcapSig63 sigPtr paK2 saK2) fun rC3 hcsC3 => ?_
      have hsimdC3 : SimdV10To15Eq rb0 rC3 := simdV10To15Eq_step hsimdC3P hcsC3
      exit_mdp2b_to ctx 0x0cb4#64
      sep_rw [Entails.of_eq (RatchetClone0.ptsToU64_pair_eq (spF + 0x88#64) (BitVec.ofNat 64 capPriv) (a.futPtr + 0x398#64)).symm]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      exact Reaches.mono_pre (by dsimp only [ptsToU8, ptsToU64, spF]; refine Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_elim_left _ _))
        (mdp_ppi_kpk_tail_0cb4 (rC3 := rC3) (paK2 := paK2) (saK2 := saK2) (capPriv := capPriv) (capSig := capSig) (kpkFut := kpkFut) (sigPtr := sigPtr) (privPtr := privPtr) (wA0 := resultOkNeg2Word) (wA8 := ekPtr) (wB0s := BitVec.ofNat 64 1568) (wB8s := dkPtr) (wC0s := BitVec.ofNat 64 3168) (pad8K := pad8K) (kpkPub := kpkPub) (kpkSec := kpkSec) m a hpl hctx hrt_ctx hm hrt hlog hs ha hsp0 hf_le (by omega) (by omega) (by omega) hkp_eq hl8K hcsC3.sp_eq hcsC3.x19_eq hcsC3.x24_eq hcsC3.x25_eq hcsC3.x26_eq hcsC3.x27_eq hcsC3.x28_eq hcsC3.x29_eq hsimdC3
          (fun idKpFut rId hopk_id => hok_no_opk kpkRec kpkPub kpkSec idKpFut (paK2 - mallocPhysCost 21 - mallocPhysCost 16) (saK2 - mallocSlotsCost 21 - mallocSlotsCost 16) (BitVec.ofNat 64 capSig) privPtr rId hkpk hkem hopk_id (by omega) (by omega))
          (fun opkId opkFut rOpk hopk_id => hok_some_opk kpkRec kpkPub kpkSec opkId opkFut (paK2 - mallocPhysCost 21 - mallocPhysCost 16) (saK2 - mallocSlotsCost 21 - mallocSlotsCost 16) (BitVec.ofNat 64 capSig) privPtr rOpk hkpk hkem hopk_id (by omega) (by omega)))

set_option maxHeartbeats 400000 in
/-- Verifies `get_kyber_pre_key`, `kem::KeyPair::from_public_and_private`, the dummy `"missing pq
ciphertext"` alloc+drop, and `pm.preKeyId` dispatch (`+0x0934 -> +0x0748` when `pm.preKeyId = none`
and `-> +0x0968` when `pm.preKeyId = some opkId`, plus `.err -> +0x3558`). -/
theorem mdp_ppi_get_kpk_0934 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs) {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortPre Frame : SepProp}
    {rb0 rb : MachineRegs} {rem pa sa : Nat} {kpkFut wB0 wD0 : BitVec 64} {dqCt dqKpkOt dqKpkLr dqFs : Dfrac}
    {entries : FsPath → Option FsEntry} {chKpkOt chKpkLr : DirChanges}
    {pm : PreKeySignalMessage} {kp : KyberPayload} {innerAddrs : Option (List (BitVec 8))}
    {ourSpkKp : KeyPair} {curr' : Option ProtoSessionData} {post : BitVec 64 → SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ m.Ctx) (hrt : RuntimeSatisfiesModule pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hp : CliExtProtocol onExit pl ctx m F K pops abortPre) (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (ha : MdpFrontArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
    (hrem : 64 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem)
    (hpa : 4500000 + sops.kpkPollPhys ≤ pa) (hsa : 256 + sops.kpkPollSlots ≤ sa)
    (hkp_eq : pm.kyberPayload = some kp)
    (hv_kpk_ot : DirValidRead entries oneTimeKyberDirBytes chKpkOt (decimalBytes kp.preKeyId.toNat))
    (hv_kpk_lr : DirValidRead entries lastResortKyberDirBytes chKpkLr (decimalBytes kp.preKeyId.toNat))
    (hb_kpk_ot : SpkFileBounded entries oneTimeKyberDirBytes chKpkOt (decimalBytes kp.preKeyId.toNat))
    (hb_kpk_lr : SpkFileBounded entries lastResortKyberDirBytes chKpkLr (decimalBytes kp.preKeyId.toNat))
    (hsp : rb.sp = rb0.sp - 0xcf0#64) (hx0 : rb.x0 = kpkFut)
    (hx1 : rb.x1 = pl.atomAddr getKyberPreKeyFutVtAtom.id) (hx19 : rb.x19 = a.futPtr)
    (hx20 : rb.x20 = a.pollSretPtr) (hx21 : rb.x21 = a.futPtr + 0x390#64)
    (hx25 : rb.x25 = a.futPtr + 0x4f2#64) (hx26 : rb.x26 = (rb0.sp - 0xcf0#64) + 0x380#64)
    (hx27 : rb.x27 = a.futPtr + 0x398#64) (hx28 : rb.x28 = a.cxPtr) (hx29 : rb.x29 = rb0.sp - 0x60#64)
    (hsimd : SimdV10To15Eq rb0 rb)
    (hcont_err : (evalGetKyberPreKey entries chKpkOt chKpkLr kp.preKeyId = none ∨ ∃ kpkRec, evalGetKyberPreKey entries chKpkOt chKpkLr kp.preKeyId = some kpkRec ∧ kemKeyPairOpt kpkRec.publicKey kpkRec.privateKey = none) → ∀ paE saE w0 tail40 rErr, pa - (2500000 + sops.kpkPollPhys) ≤ paE → sa - (160 + sops.kpkPollSlots) ≤ saE → tail40.length = 40 → rErr.sp = rb0.sp - 0xcf0#64 → rErr.x19 = a.futPtr → rErr.x20 = a.pollSretPtr → rErr.x27 = (rb0.sp - 0xcf0#64) + 0x220#64 → rErr.x23 = w0 → rErr.x22.truncate 32 = word32OfBytesLE tail40 0 → SimdV10To15Eq rb0 rErr → Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x3558#64) (MdpErr3558Pre m a rb0 rErr rem paE saE w0 tail40 [] curr' ctx (PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗ DirOwn m.Block a.kyberPreKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 dqKpkOt chKpkOt ∗ DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 dqKpkLr chKpkLr ∗ openatCap ∗ fsEntries dqFs entries ∗ Frame)) post)
    (hok_no_opk : ∀ kpkRec kpkPub kpkSec idKpFut paN saN wB0' wD0' rId, evalGetKyberPreKey entries chKpkOt chKpkLr kp.preKeyId = some kpkRec → kemKeyPairOpt kpkRec.publicKey kpkRec.privateKey = some (kpkPub, kpkSec) → pm.preKeyId = none → pa - (4500000 + sops.kpkPollPhys) ≤ paN → sa - (256 + sops.kpkPollSlots) ≤ saN → rId.sp = rb0.sp - 0xcf0#64 → rId.x0 = idKpFut → rId.x1 = pl.atomAddr getIdentityKeyPairFutVtAtom.id → rId.x19 = a.futPtr → rId.x20 = a.pollSretPtr → rId.x21 = a.futPtr + 0x390#64 → rId.x24 = a.futPtr + 0x2c8#64 → rId.x25 = a.futPtr + 0x4f2#64 → rId.x26 = (rb0.sp - 0xcf0#64) + 0x380#64 → rId.x27 = a.futPtr + 0x398#64 → rId.x28 = a.cxPtr → rId.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 rId →
      let spF := rb0.sp - 0xcf0#64
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x0748#64) (ctx ∗ regsOwn rId ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗ ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗ SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] curr' ∗ ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗ ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗ MdpPpiEnv pl a ∗ KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗ KemKeyPairOwn m.Block (a.futPtr + 0x3d8#64) .full kpkPub kpkSec ∗ ptsToU64 (a.futPtr + 0x488#64) .full (a.ctPtr + 0x90#64) ∗ ptsToUninit (a.futPtr + 0x490#64) 0x20 ∗ OptKeyPairAt (a.futPtr + 0x4b0#64) .full none ∗ ptsToU8 (a.futPtr + 0x4f1#64) .full 1#8 ∗ ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗ ptsToUninit (a.futPtr + 0x4f3#64) 5 ∗ ptsToU64 (a.futPtr + 0x4f8#64) .full idKpFut ∗ ptsToU64 (a.futPtr + 0x500#64) .full (pl.atomAddr getIdentityKeyPairFutVtAtom.id) ∗ ptsToUninit (a.futPtr + 0x508#64) 0x2d0 ∗ BoxedFuture16SelfOwn m.Block idKpFut a.identityStorePtr 0#8 ∗ PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗ DirOwn m.Block a.kyberPreKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 dqKpkOt chKpkOt ∗ DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 dqKpkLr chKpkLr ∗ openatCap ∗ fsEntries dqFs entries ∗ ptsToUninit spF 0x90 ∗ ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗ ptsToUninit (spF + 0x98#64) 0x10 ∗ ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗ ptsToU64 (spF + 0xb0#64) .full wB0' ∗ ptsToU64 (spF + 0xb8#64) .full (a.futPtr + 0x390#64) ∗ ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗ ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗ ptsToU64 (spF + 0xd0#64) .full wD0' ∗ ptsToUninit (spF + 0xd8#64) 0xba8 ∗ MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap paN saN ∗ Frame) post)
    (hok_some_opk : ∀ kpkRec kpkPub kpkSec opkId opkFut paO saO wB0' wD0' rOpk, evalGetKyberPreKey entries chKpkOt chKpkLr kp.preKeyId = some kpkRec → kemKeyPairOpt kpkRec.publicKey kpkRec.privateKey = some (kpkPub, kpkSec) → pm.preKeyId = some opkId → pa - (4500000 + sops.kpkPollPhys) ≤ paO → sa - (256 + sops.kpkPollSlots) ≤ saO → rOpk.sp = rb0.sp - 0xcf0#64 → rOpk.x0 = opkFut → rOpk.x1 = pl.atomAddr getPreKeyFutVtAtom.id → rOpk.x19 = a.futPtr → rOpk.x20 = a.pollSretPtr → rOpk.x21 = a.futPtr + 0x390#64 → rOpk.x25 = a.futPtr + 0x4f2#64 → rOpk.x26 = (rb0.sp - 0xcf0#64) + 0x380#64 → rOpk.x27 = a.futPtr + 0x398#64 → rOpk.x28 = a.cxPtr → rOpk.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 rOpk →
      let spF := rb0.sp - 0xcf0#64
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x0968#64) (ctx ∗ regsOwn rOpk ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗ ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗ SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] curr' ∗ ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗ ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗ MdpPpiEnv pl a ∗ KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗ KemKeyPairOwn m.Block (a.futPtr + 0x3d8#64) .full kpkPub kpkSec ∗ ptsToU64 (a.futPtr + 0x488#64) .full (a.ctPtr + 0x90#64) ∗ ptsToUninit (a.futPtr + 0x490#64) 0x61 ∗ ptsToU8 (a.futPtr + 0x4f1#64) .full 1#8 ∗ ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗ ptsToUninit (a.futPtr + 0x4f3#64) 5 ∗ ptsToU64 (a.futPtr + 0x4f8#64) .full opkFut ∗ ptsToU64 (a.futPtr + 0x500#64) .full (pl.atomAddr getPreKeyFutVtAtom.id) ∗ ptsToUninit (a.futPtr + 0x508#64) 0x2d0 ∗ BoxedFuture16IdOwn m.Block opkFut a.preKeyStorePtr opkId 0#8 ∗ PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗ DirOwn m.Block a.kyberPreKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 dqKpkOt chKpkOt ∗ DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 dqKpkLr chKpkLr ∗ openatCap ∗ fsEntries dqFs entries ∗ ptsToUninit spF 0x90 ∗ ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗ ptsToUninit (spF + 0x98#64) 0x10 ∗ ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗ ptsToU64 (spF + 0xb0#64) .full wB0' ∗ ptsToU64 (spF + 0xb8#64) .full (a.futPtr + 0x390#64) ∗ ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗ ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗ ptsToU64 (spF + 0xd0#64) .full wD0' ∗ ptsToUninit (spF + 0xd8#64) 0xba8 ∗ MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap paO saO ∗ Frame) post) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x0934#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗ ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗ SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] curr' ∗ ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗ ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗ MdpPpiEnv pl a ∗ KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗ ptsToUninit (a.futPtr + 0x3d8#64) 0x20 ∗ ptsToUninit (a.futPtr + 0x488#64) 0x69 ∗ ptsToU8 (a.futPtr + 0x4f1#64) .full 0#8 ∗ ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗ ptsToUninit (a.futPtr + 0x4f3#64) 5 ∗ ptsToU64 (a.futPtr + 0x4f8#64) .full kpkFut ∗ ptsToU64 (a.futPtr + 0x500#64) .full (pl.atomAddr getKyberPreKeyFutVtAtom.id) ∗ ptsToUninit (a.futPtr + 0x508#64) 0x2d0 ∗ BoxedFuture16IdOwn m.Block kpkFut a.kyberPreKeyStorePtr kp.preKeyId 0#8 ∗ PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗ DirOwn m.Block a.kyberPreKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 dqKpkOt chKpkOt ∗ DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 dqKpkLr chKpkLr ∗ openatCap ∗ fsEntries dqFs entries ∗ ptsToUninit spF 0x90 ∗ ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗ ptsToUninit (spF + 0x98#64) 0x10 ∗ ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗ ptsToU64 (spF + 0xb0#64) .full wB0 ∗ ptsToU64 (spF + 0xb8#64) .full (a.futPtr + 0x390#64) ∗ ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗ ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗ ptsToU64 (spF + 0xd0#64) .full wD0 ∗ ptsToUninit (spF + 0xd8#64) 0xba8 ∗ MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap pa sa ∗ Frame) post := by
  dsimp only; set spF := rb0.sp - 0xcf0#64
  have hsret_48 : a.pollSretPtr.toNat + 48 ≤ 2 ^ 64 := ha.2.2.1; have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hkpk_80 : a.kyberPreKeyStorePtr.toNat + 80 ≤ 2 ^ 64 := by dsimp only [MdpFrontArgsValid] at ha; tauto
  have hsp_lt : spF.toNat + 0xc80 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h3f0_al : (spF + 0x3f0#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h3f0_88 : (spF + 0x3f0#64).toNat + 88 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hsp_lo : ptsToUninit spF 0x90 = (ptsToUninit spF 0x68 ∗ ptsToUninit (spF + 0x68#64) 8 ∗ ptsToUninit (spF + 0x70#64) 8 ∗ ptsToUninit (spF + 0x78#64) 0x10 ∗ ptsToUninit (spF + 0x88#64) 8) := by
    rw [split_uninit spF 0x68 0x28 0x90, split_uninit (spF + 0x68#64) 8 0x20 0x28, show (spF + 0x68#64) + 8#64 = spF + 0x70#64 by bv_omega, split_uninit (spF + 0x70#64) 8 0x18 0x20, show (spF + 0x70#64) + 8#64 = spF + 0x78#64 by bv_omega, split_uninit (spF + 0x78#64) 0x10 8 0x18, show (spF + 0x78#64) + 0x10#64 = spF + 0x88#64 by bv_omega]
  have hd8_sp : ptsToUninit (spF + 0xd8#64) 0xba8 = (ptsToUninit (spF + 0xd8#64) 0x318 ∗ ptsToUninit (spF + 0x3f0#64) 88 ∗ ptsToUninit (spF + 0x448#64) 0x658 ∗ ptsToUninit (spF + 0xaa0#64) 48 ∗ ptsToUninit (spF + 0xad0#64) 0x1b0) := by
    rw [split_uninit (spF + 0xd8#64) 0x318 0x890 0xba8, show (spF + 0xd8#64) + 0x318#64 = spF + 0x3f0#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd], split_uninit (spF + 0x3f0#64) 88 0x838 0x890, show (spF + 0x3f0#64) + 88#64 = spF + 0x448#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd], split_uninit (spF + 0x448#64) 0x658 0x1e0 0x838, show (spF + 0x448#64) + 0x658#64 = spF + 0xaa0#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd], split_uninit (spF + 0xaa0#64) 48 0x1b0 0x1e0, show (spF + 0xaa0#64) + 48#64 = spF + 0xad0#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd]]
  sep_rw [Entails.of_eq hsp_lo]; sep_rw [Entails.of_eq hd8_sp]
  refine reaches_with_fut_vt hs.vt_get_kpk (hk := ?_); dsimp only
  refine reaches_with_mdpSub mdpWin0934Atom 0x0934 0 hpl hctx mdpWin0934Atom_ok rfl (by sep_frame; exact Entails.rfl) fun [_] hcode0 _ => ?_
  have _ := hcode0
  rw [regs_eq_of_fields rb { rb with sp := spF, x0 := kpkFut, x1 := pl.atomAddr getKyberPreKeyFutVtAtom.id, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := a.futPtr + 0x390#64, x25 := a.futPtr + 0x4f2#64, x26 := spF + 0x380#64, x27 := a.futPtr + 0x398#64, x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 } (hsp := hsp) (h0 := hx0) (h1 := hx1) (h19 := hx19) (h20 := hx20) (h21 := hx21) (h25 := hx25) (h26 := hx26) (h27 := hx27) (h28 := hx28) (h29 := hx29)]
  sym_steps to 0x10; sym_step; sym_bind_regs rPollK
  have hsimdPK : SimdV10To15Eq rb0 rPollK := simdV10To15Eq_upd hsimd
  refine reaches_blr_call (rb := rPollK) (cap := rem) (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin0934Atom.id 0x0934).atomAddr mdpWin0934Atom.id + 0x14#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _) (hs.poll_get_kpk_ok (spF + 0x3f0#64) kpkFut a.kyberPreKeyStorePtr kp.preKeyId dqKpkOt dqKpkLr dqFs entries chKpkOt chKpkLr pa sa)) hspF_al rfl (by dsimp [getKyberPreKeyPollSpec]; omega)
    (by rw [show rPollK.sp = spF from rfl]; dsimp only [getKyberPreKeyPollSpec]; rw [pure_eq_emp ⟨rfl, rfl, h3f0_al, h3f0_88, hkpk_80, hv_kpk_ot, hv_kpk_lr, hb_kpk_ot, hb_kpk_lr, by omega, by omega⟩, emp_sepConj]; sep_frame; try exact Entails.rfl) fun rK2 hcsK2 => ?_
  rw [show rPollK.sp = spF from rfl]; dsimp only [getKyberPreKeyPollSpec]; sym_open_inv as ⟨paK, saK, hpaK, hsaK⟩
  have hsimdK2 : SimdV10To15Eq rb0 rK2 := simdV10To15Eq_step hsimdPK hcsK2
  refine reaches_bupd_sub (boxedFut16Id_to_raw m.Block kpkFut a.kyberPreKeyStorePtr kp.preKeyId 1#8) (by sep_frame; exact Entails.rfl) ?_
  dsimp only [BoxedFutRawOwn]; sym_open_inv as ⟨hfut_ne, _, _⟩
  rw [regs_eq_of_fields rK2 { rK2 with sp := spF, x19 := a.futPtr, x20 := a.cxPtr, x21 := a.futPtr + 0x390#64, x25 := a.futPtr + 0x4f2#64, x26 := spF + 0x380#64, x27 := a.futPtr + 0x398#64, x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 } (hsp := hcsK2.sp_eq) (h19 := hcsK2.x19_eq) (h20 := hcsK2.x20_eq) (h21 := hcsK2.x21_eq) (h25 := hcsK2.x25_eq) (h26 := hcsK2.x26_eq) (h27 := hcsK2.x27_eq) (h28 := hcsK2.x28_eq) (h29 := hcsK2.x29_eq)]
  refine reaches_forget_u64 (spF + 0x90#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x88#64) 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xb0#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0xb8#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xb0#64) 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  cases hkpk : evalGetKyberPreKey entries chKpkOt chKpkLr kp.preKeyId with
  | none =>
    dsimp only [PollReadySignedPreKeyResultOwn]; sym_open_inv as ⟨tail32, _, hl32⟩
    refine reaches_apply_sub (relocHead_speAny m.Block ((spF + 0x3f0#64) + 8#64) a.pollSretPtr hsret_48) (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨wSpe, bs40, hwSpe, hl40⟩
    have h40_sp := split_tail40_words5 (((spF + 0x3f0#64) + 8#64) + 8#64) hl40
    have ht32_sp := split_ptsTo_word64 ((spF + 0x3f0#64) + 56#64) (bs := tail32) (n := 24) hl32
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h40_sp ht32_sp
    sep_rw [Entails.of_eq h40_sp]; sep_rw [Entails.of_eq ht32_sp]
    sym_steps; sym_bind_regs rToBbc; exit_mdp2b_to ctx 0x0bbc#64
    refine reaches_with_fut_vt hs.vt_get_kpk (hk := ?_); dsimp only
    refine reaches_with_mdpSub mdpWin0bbcAtom 0x0bbc 0 hpl hctx mdpWin0bbcAtom_ok rfl (by sep_frame; exact Entails.rfl) fun [_] hcodeB hvenB => ?_
    have _ := hcodeB; have hv54 := hvenB mdpWin0bbcAtom.id 0x54; have _ := hv54
    sym_steps to 0x38; sym_bind_regs rPreD; have hsimdPD : SimdV10To15Eq rb0 rPreD := simdV10To15Eq_upd (simdV10To15Eq_upd hsimdK2)
    refine reaches_step_sub ctx mdpWin0bbcAtom 0x0bbc rPreD spF rem
      (pcEnd := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin0bbcAtom.id 0x0bbc).atomAddr mdpWin0bbcAtom.id + 0x44#64)
      (by sep_frame; exact Entails.rfl)
      (fun [_] => by
        sym_branch hdz
        · sym_pack_post
        · sym_steps to 0x40; sym_step; sym_bind_regs rCD
          refine reaches_blr_call (rb := rCD) (cap := rem) (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin0bbcAtom.id 0x0bbc).atomAddr mdpWin0bbcAtom.id + 0x44#64) (AbiCallOk.mono_ctx (sepConj_elim_right _ _) hs.fut_drop_noop_ok) hspF_al rfl (by dsimp [noopRetSpec]; omega) (by rw [show rCD.sp = spF from rfl]; dsimp only [noopRetSpec]; sep_frame; exact Entails.rfl) fun rD1 _ => ?_
          rw [show rCD.sp = spF from rfl]; dsimp only [noopRetSpec]; sym_pack_post)
      fun rD hcsD => ?_
    have hsimdD : SimdV10To15Eq rb0 rD := simdV10To15Eq_step hsimdPD hcsD
    rw [regs_eq_of_fields rD { rD with sp := spF, x19 := a.futPtr, x20 := a.cxPtr, x21 := kpkFut, x22 := word64OfBytesLE bs40 0, x23 := wSpe, x24 := pl.atomAddr getKyberPreKeyFutVtAtom.id, x25 := a.futPtr + 0x4f2#64, x26 := spF + 0x380#64, x27 := word64OfBytesLE (bs40.drop 24) 0, x28 := vecNoneNicheWord, x29 := rb0.sp - 0x60#64 } (hsp := hcsD.sp_eq) (h19 := hcsD.x19_eq) (h20 := hcsD.x20_eq) (h21 := hcsD.x21_eq) (h22 := hcsD.x22_eq) (h23 := hcsD.x23_eq) (h24 := hcsD.x24_eq) (h25 := hcsD.x25_eq) (h26 := hcsD.x26_eq) (h27 := hcsD.x27_eq) (h28 := hcsD.x28_eq) (h29 := hcsD.x29_eq)]
    have hfree_rem : m.freeStackNeed ≤ rem := by omega
    sym_steps; sym_call (liftMdpSymOk mdpWin0bbcAtom 0x0bbc (dealloc_no_refund_in_hrm_ctx m kpkFut 16 paK saK hpl hrt_ctx hm))
    sym_bind_regs rF; have hcsF := ‹CalleeSavedPreserved _ _›; have hsimdF : SimdV10To15Eq rb0 rF := simdV10To15Eq_upd (simdV10To15Eq_step hsimdD hcsF)
    sym_steps; sym_bind_regs rTo1328; exit_mdp2b_to ctx 0x1328#64
    sep_rw [Entails.of_eq h40_sp.symm]; sep_rw [Entails.of_eq ht32_sp.symm]
    sep_rw [Entails.of_eq (RatchetClone0.ptsToU64_pair_eq (spF + 0x88#64) (word64OfBytesLE (bs40.drop 8) 0) (a.futPtr + 0x398#64)).symm]
    sep_rw [Entails.of_eq (RatchetClone0.ptsToU64_pair_eq (spF + 0xb0#64) (word64OfBytesLE (bs40.drop 32) 0) (a.futPtr + 0x390#64)).symm]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_with_mdpSub mdpWin1328Atom 0x1328 0 hpl hctx mdpWin1328Atom_ok rfl (by sep_frame; exact Entails.rfl) fun [_] hcode3 _ => ?_
    have _ := hcode3; sym_steps; sym_bind_regs rTo14a4; exit_mdp2b_to ctx 0x14a4#64
    refine reaches_with_mdpSub mdpWin1444Atom 0x1444 0x60 hpl hctx mdpWin1444Atom_ok rfl (by sep_frame; exact Entails.rfl) fun [_] hcode4 _ => ?_
    have _ := hcode4; sym_steps; sym_bind_regs rE; have hsimdE : SimdV10To15Eq rb0 rE := simdV10To15Eq_upd (simdV10To15Eq_upd (simdV10To15Eq_upd hsimdF))
    exit_mdp2b_to ctx 0x15f8#64
    refine reaches_apply_sub (reloc_keyPair .full ourSpkKp (a.futPtr + 0x398#64) (a.futPtr + 0x398#64) (by bv_omega)) (by sep_frame; exact Entails.rfl) ?_
    rw [sepExists_sepConj_left]; refine Reaches.exists_left fun kpBs => ?_
    refine Reaches.mono_pre (by dsimp only; sep_frame; try exact Entails.rfl : _ ⊢ ⌜kpBs.length = 64⌝ ∗ ((ptsTo (a.futPtr + 0x398#64) .full kpBs -∗ KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp) ∗ _)) ?_
    refine Reaches.pure_left fun hkp64 => Reaches.mono_pre (sepConj_elim_right _ _) ?_
    refine reaches_forget_ptsTo_len (a.futPtr + 0x398#64) 64 hkp64 (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x398#64) 64 0x20 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u8 (a.futPtr + 0x4f1#64) 0#8 (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u8 (a.futPtr + 0x4f2#64) 0#8 (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x488#64) 0x69 1 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0x4f8#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (a.futPtr + 0x500#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x4f3#64) 5 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x4f3#64) 13 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x4f3#64) 21 0x2d0 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x70#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0x88#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit spF 0x68 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit spF 0x70 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit spF 0x78 0x10 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit spF 0x88 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0xa8#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x98#64) 0x10 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0xb8#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0xc0#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0xc8#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xb8#64) 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xb8#64) 16 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x3f0#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0x3f8#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_ptsTo_len (spF + 0x400#64) 40 hl40 (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_ptsTo_len (spF + 0x428#64) 32 hl32 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xd8#64) 0x318 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x320 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x328 40 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x350 32 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x370 0x658 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x9c8 48 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x9f8 0x1b0 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine Reaches.mono_pre (by dsimp only [MdpPpiFutErrOwn, MdpPpiStackErrOwn, PollReadyVecResultOwn, ptsToU64, spF]; refine Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_elim_left _ _))
      (mdp_ppi_err_at_15f8 (rb := rE) (w0 := wSpe) (tail40 := bs40) (prev := []) (curr := curr') m a hpl hctx hlog ha hsp0 hf_le (by omega) hwSpe hl40 rfl rfl rfl rfl rfl rfl (mov_w_val _) (mov_w_val _) rfl rfl rfl hsimdE (hcont_err (Or.inl hkpk) paK saK wSpe bs40 · (by omega) (by omega) hl40))
  | some kpkRec =>
    dsimp only [PollReadySignedPreKeyResultOwn, SignedPreKeyRecordStructureOwn]; sym_open_inv as ⟨pad4Kpk, _, hl4Kpk⟩
    refine reaches_apply_sub (unpack_vecU8_full m.Block (spF + 0x3f0#64) kpkRec.publicKey) (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨capPub, pubPtr, hpub_le, hcapPub63, hpub_ne, hpub_bnd⟩
    refine reaches_apply_sub (unpack_vecU8_full m.Block ((spF + 0x3f0#64) + 24#64) kpkRec.privateKey) (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨capPriv, privPtr, hpriv_le, hcapPriv63, hpriv_ne, hpriv_bnd⟩
    refine reaches_apply_sub (unpack_vecU8_full m.Block ((spF + 0x3f0#64) + 48#64) kpkRec.signature) (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨capSig, sigPtr, hsig_le, hcapSig63, hsig_ne, hsig_bnd⟩
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have ⟨hnot2, _⟩ := cap64_not_niche hcapPub63
    sym_steps; sym_branch hbr2; swap
    · exact False.elim (neg2_add2_ne_zero hnot2 (by simpa using hbr2))
    · sym_bind_regs rToBbc; exit_mdp2b_to ctx 0x0bbc#64
      exact Reaches.mono_pre (by dsimp only [ptsToU8, ptsToU32, ptsToU64, spF]; refine Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_elim_left _ _))
        (mdp_ppi_kpk_some_0bbc (rToBbc := rToBbc) (pa := pa) (sa := sa) (paK := paK) (saK := saK) (capPub := capPub) (capPriv := capPriv) (capSig := capSig) (kpkFut := kpkFut) (pubPtr := pubPtr) (privPtr := privPtr) (sigPtr := sigPtr) (wD0 := wD0) (pad4Kpk := pad4Kpk) (kpkRec := kpkRec) m a hpl hctx hrt_ctx hm hrt hlog hp hs ha hsp0 hf_le (by omega) hpa hsa hpaK hsaK hkp_eq hkpk hfut_ne hl4Kpk hpub_le hcapPub63 hpub_ne hpub_bnd hpriv_le hcapPriv63 hpriv_ne hpriv_bnd hsig_le hcapSig63 hsig_ne hsig_bnd rfl rfl rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsimdK2) hcont_err hok_no_opk hok_some_opk)

end LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2c
