/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2a -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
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
import LibsignalBinary.Proofs.Cli.ParseAlloc
import LibsignalBinary.Proofs.Cli.HandshakeBase
import LibsignalBinary.Proofs.Cli.RatchetDefs
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
/-!
# `message_decrypt_prekey` Stage A Part 2b (`Cli.HandshakeDecryptPrekeyFront2b`)
Proves `get_spk` (`+0x0ec0 -> +0x0934`, plus error exits via `+0x1600`, `+0x15f8`) and shared
`Vec<u8>` / unaligned `KeyPair` helpers for `messageDecryptPrekeyClosureAtom` in
[LibsignalBinary](../../../README.md).
-/
set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2b
open Arm64
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved AbiCallOk StackBelow Reaches emp regsOwn ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit fdCredit fsEntries emp_sepConj sepConj_emp sepConj_assoc sepConj_mono_left sepConj_mono_right sepConj_elim_left sepConj_elim_right sepExists_elim sepExists_intro sepExists_sepConj_left pure_sepConj_elim_left pure_sepConj_intro_left sepImp_intro ptsTo_append)
open AtomSep.ObjLink (CodeAtom CodeAtomLoaded LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open CryptoGames.LibsignalSession (ShaCompress KeyPair SignalProtocolError)
open CryptoGames.LibsignalSessionApi (KyberPayload PreKeySignalMessage)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Generated.Cli (lanon_003f00a79e91920624d59726495b7b90_46Atom lanon_f338034f43cf1bed19add95adef97012_88Atom)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord resultOkNeg2Word speTagBaseWord SignalProtocolErrorAnyOwn SignalProtocolErrorOwn RustBoxSliceOwn RustVecU8Own PublicKeyAt PrivateKeyAt IdentityKeyAt KeyPairAt ProtoSessionData SessionRecordRawOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (decimalBytes SignedPreKeyRecordStructureOwn OptPreKeyIdAt OptKyberPayloadOwn PreKeySignalMessageOwn PollReadyVecResultOwn DirOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (signedPreKeyStoreVtAtom getSignedPreKeyFutVtAtom getKyberPreKeyFutVtAtom cliDropGlueGetIdentityClosureAtom noopRetSpec noopRetSpec_frameX16 noopRetSpec_frameX30 DirValidRead SpkFileBounded signedPreKeysDirBytes evalGetSignedPreKey PollReadySignedPreKeyResultOwn BoxedFuture16IdOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (boxed16IdTraitSpec getSignedPreKeySpec getKyberPreKeySpec boxed16IdTraitSpec_frameX16 boxed16IdTraitSpec_frameX30 getSignedPreKeyPollSpec getSignedPreKeyPollSpec_frameX16 getSignedPreKeyPollSpec_frameX30)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps CliExtStoresSpqr)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (curveKeyPairDecode CurveKeyPairSerdeResultOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (curveKeyPairSerdeFromPubPrivSpec_frameX16 curveKeyPairSerdeFromPubPrivSpec_frameX30)
open LibsignalBinary.Proofs.Cli.ParseAlloc (strToOwnedSpec_frameX16 strToOwnedSpec_frameX30)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (checkSubCodeAtom shiftAtomPl shiftAtomAddr)
open LibsignalBinary.Proofs.Cli.RatchetDefs (mallocPhysCost_le_linear mallocSlotsCost_le_const)
open LibsignalBinary.Proofs.Cli.HandshakeBase (messageDecryptPrekeyClosureAtom str_to_owned_hrm_ok)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (pure_eq_emp)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 dealloc_no_refund_in_hrm_ctx reaches_merge_uninit)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (reloc_keyPair relocHead_speAny split_ptsTo_word64 split_ptsTo_word128 reaches_materialize_uninit reaches_blr_call)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (reaches_forget_ptsTo_len reaches_forget_u64 reaches_forget_u8)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (reaches_apply_sub)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (MdpSavedRegs SimdV10To15Eq simdV10To15Eq_step BoxedFutRawOwn boxedFut16Id_to_raw vt_slot_get_spk vt_slot_get_kpk hrm_ctx_lanon_88)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1 (MdpFrontArgs MdpFrontArgsValid MdpArgsBlock MdpPpiEnv MdpErr3558Pre MdpPpiFutErrOwn MdpPpiStackErrOwn regs_eq_of_fields simdV10To15Eq_upd cs_of_fields sepImp_mp_swap reaches_pers_extract reaches_bupd_sub reaches_with_fut_vt liftMdpSymOk liftMdpAtomOk reaches_with_mdpSub exit_mdpSub neg1_add1_ne_zero neg2_add2_ne_zero ptsToU32_pair_u64 split_tail40_words5 spe_withString_sret_wand spe_withString_tail40_words split_uninit mdp_ppi_err_at_1600 mdp_ppi_err_at_15f8)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2a (reaches_forget_u32 reaches_bind_framed)

macro "exit_mdp2b_to " c:term:max targetOff:term : tactic =>
  `(tactic| (apply exit_mdpSub $c $targetOff; on_goal 1 => (dsimp only [shiftAtomPl, shiftAtomAddr]; simp only [BEq.rfl, ↓reduceIte, BitVec.sub_eq_add_neg, BitVec.add_assoc]; refine congrArg (fun d => _ + d) ?_; bv_omega)))

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  noopRetSpec_frameX16 noopRetSpec_frameX30
  strToOwnedSpec_frameX16 strToOwnedSpec_frameX30
  boxed16IdTraitSpec_frameX16 boxed16IdTraitSpec_frameX30
  getSignedPreKeyPollSpec_frameX16 getSignedPreKeyPollSpec_frameX30
  curveKeyPairSerdeFromPubPrivSpec_frameX16 curveKeyPairSerdeFromPubPrivSpec_frameX30

/-! ## 1. Sub-Atom Windows (`0x0ec0`, `0x1308`, `0x3418`) -/
@[expose] def mdpWin0ec0Atom : CodeAtom :=
  { id := { unit := "__mdp_front2", idx := 0xec0 }, align := 4, bytes := [ 0xb940ed01#32, 0xf9400f08#32, 0xaa1603e0#32, 0xd63f0100#32, 0xf9405ff5#32, 0x910e03fa#32, 0xf9027e60#32, 0xf9028261#32, 0xf9400c29#32, 0x910fc3e8#32, 0xaa1c03e1#32, 0xaa1c03f9#32, 0xd63f0120#32, 0xf941fbfc#32, 0xb1000b9f#32, 0x540000a1#32, 0xf94057f9#32, 0x52800068#32, 0x39000328#32, 0x140001c2#32, 0xf94207e8#32, 0xf9428278#32, 0xf94213e9#32, 0xf941fff6#32, 0xf94203f7#32, 0xa908efe8#32, 0xf9420be8#32, 0xf9420ffb#32, 0xa90b57e9#32, 0xf94217e9#32, 0xf9427e75#32, 0xf9006be8#32, 0xf9400308#32, 0xf90037e9#32, 0xb4000068#32, 0xaa1503e0#32, 0xd63f0100#32, 0xf9400701#32, 0xb4000081#32, 0xf9400b02#32, 0xaa1503e0#32, 0x94000000#32, 0xb100079f#32, 0x54001ce0#32, 0xf9406be2#32, 0x912a83e8#32, 0xaa1603e0#32, 0xaa1703e1#32, 0xaa1b03e3#32, 0x94000000#32, 0x396a83e8#32, 0x7100051f#32, 0x54001d61#32, 0xf94557e8#32, 0xf9455bf7#32, 0xf94563f8#32, 0xf94567fb#32, 0xf9456bf5#32, 0xf9003be8#32, 0xf9455fe8#32, 0xf90067e8#32, 0xb40000bc#32, 0xaa1603e0#32, 0xaa1c03e1#32, 0x52800022#32, 0x94000000#32, 0xf94047e1#32, 0xb4000081#32, 0xf9406be0#32, 0x52800022#32, 0x94000000#32, 0xf9405be1#32, 0xaa1903fc#32, 0xb4000081#32, 0xf94037e0#32, 0x52800022#32, 0x94000000#32, 0xf94067ea#32, 0xf94057f9#32, 0xf9403beb#32, 0xf9005bf5#32, 0xf9006bf8#32, 0x140000c4#32 ].flatMap leBytes32, relocs := [ { offset := 0xa4, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }, { offset := 0xc4, kind := .call26, target := .sym "_RNvXs5_NtNtCsaH01afIOROt_18libsignal_protocol5state13signed_prekeyNtNtCsam87zzszM7h_14libsignal_core5curve7KeyPairNtB5_12KeyPairSerde23from_public_and_private" false, addend := 0 }, { offset := 0x104, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }, { offset := 0x118, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }, { offset := 0x130, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 } ] }
set_option maxRecDepth 200000 in theorem mdpWin0ec0Atom_ok : checkSubCodeAtom messageDecryptPrekeyClosureAtom mdpWin0ec0Atom 0xec0 = true := by decide
@[expose] def mdpWin1308Atom : CodeAtom :=
  { id := { unit := "__mdp_front2", idx := 0x1308 }, align := 4, bytes := [ 0xaa1903fc#32, 0xf94057f9#32, 0xf94047ea#32, 0xaa1603eb#32, 0xd360fd58#32, 0xd360fef6#32, 0xd348ff75#32, 0x140000b7#32, 0xaa1403fc#32, 0xf94067f4#32, 0xf94047ea#32, 0xaa1703eb#32, 0x1400005b#32, 0xb94aa7e8#32, 0x912a83ec#32, 0x912503ed#32, 0xb8401189#32, 0xf9456fea#32, 0xf9404bfb#32, 0xb80031a8#32, 0x396b83e8#32, 0xf94563eb#32, 0xb90943e9#32, 0x2a0903e9#32, 0x3cc08180#32, 0x390fe3e8#32, 0xb84031a8#32, 0x3cc28181#32, 0x910b226c#32, 0xf901fbea#32, 0xf9455fea#32, 0xb9000369#32, 0x910f3e69#32, 0xf9405ff5#32, 0xb8003368#32, 0xf80e718a#32, 0xf941fbe8#32, 0x394fe3ea#32, 0x3c8d7180#32, 0xf80ef18b#32, 0x3c8f7181#32, 0xf9000128#32, 0x390f5e6a#32, 0xb40000bc#32, 0xaa1603e0#32, 0xaa1c03e1#32, 0x52800022#32, 0x94000000#32, 0xf94047e1#32, 0xb4000081#32, 0xf9406be0#32, 0x52800022#32, 0x94000000#32, 0xf9405be1#32, 0xaa1903fc#32, 0xf90067f4#32, 0xb4000081#32, 0xf94037e0#32, 0x52800022#32, 0x94000000#32, 0xf9423668#32, 0xf94057f9#32, 0xf9404909#32, 0xb40100a9#32, 0xf9420269#32, 0xb940a101#32, 0xf941fe60#32, 0xf9400d28#32, 0xd63f0100#32, 0xf9027e60#32, 0xf9028261#32, 0x17fffd44#32, 0xf94047ea#32, 0xf9403beb#32, 0xd360fef6#32, 0x3953c668#32, 0xd348ff75#32, 0x37000ba8#32, 0x1400006e#32, 0xf94567f8#32, 0xf90037e9#32, 0xb40000bc#32, 0xaa1703e0#32, 0xaa1c03e1#32, 0x52800022#32, 0x94000000#32, 0xf94047e1#32, 0xb4000081#32, 0xf9406be0#32, 0x52800022#32, 0x94000000#32, 0xf9405be1#32, 0xaa1403fc#32, 0xb4000081#32, 0xf9403be0#32, 0x52800022#32, 0x94000000#32, 0xf94037ea#32, 0xf94067f4#32, 0xaa1903eb#32, 0xf94057f9#32, 0xf9005bf8#32, 0xf9006bf5#32, 0xd360fec8#32, 0xd348ff75#32, 0x2a1603f7#32, 0x2a0803f6#32, 0x14000051#32 ].flatMap leBytes32, relocs := [ { offset := 0xbc, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }, { offset := 0xd0, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }, { offset := 0xec, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }, { offset := 0x154, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }, { offset := 0x168, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }, { offset := 0x180, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 } ] }
set_option maxRecDepth 200000 in theorem mdpWin1308Atom_ok : checkSubCodeAtom messageDecryptPrekeyClosureAtom mdpWin1308Atom 0x1308 = true := by decide
@[expose] def mdpWin3418Atom : CodeAtom :=
  { id := { unit := "__mdp_front2", idx := 0x3418 }, align := 4, bytes := [ 0x90000001#32, 0x91000021#32, 0x910fc3e0#32, 0x528002a2#32, 0x94000000#32, 0xf94203e8#32, 0xb943f7f6#32, 0xaa1f03f5#32, 0xb943f3f7#32, 0xf941ffea#32, 0x5280007b#32, 0xf9006be8#32, 0xd28000c8#32, 0xf94067f4#32, 0xf2f00008#32, 0x9100490b#32, 0x17fff868#32 ].flatMap leBytes32, relocs := [ { offset := 0x0, kind := .adrpHi21, target := .atom { unit := "libsignal_cli_handshake", idx := 106 } 0, addend := 0 }, { offset := 0x4, kind := .addLo12, target := .atom { unit := "libsignal_cli_handshake", idx := 106 } 0, addend := 0 }, { offset := 0x10, kind := .call26, target := .atom { unit := "libsignal_cli_handshake", idx := 34 } 0, addend := 0 } ] }
set_option maxRecDepth 200000 in theorem mdpWin3418Atom_ok : checkSubCodeAtom messageDecryptPrekeyClosureAtom mdpWin3418Atom 0x3418 = true := by decide

/-! ## 2. Byte / `Vec<u8>` / Unaligned `KeyPair` Copy Helpers -/
@[local simp] theorem readSlice_4_0_4 (b0 b1 b2 b3 : BitVec 8) : AtomSep.Pure.readSlice [b0, b1, b2, b3] 0 4 = [b0, b1, b2, b3] := rfl
@[local simp] theorem readSlice_7_0_4 (b0 b1 b2 b3 b4 b5 b6 : BitVec 8) : AtomSep.Pure.readSlice [b0, b1, b2, b3, b4, b5, b6] 0 4 = [b0, b1, b2, b3] := rfl
@[local simp] theorem readSlice_7_3_4 (u0 u1 u2 b0 b1 b2 b3 : BitVec 8) : AtomSep.Pure.readSlice [u0, u1, u2, b0, b1, b2, b3] 3 4 = [b0, b1, b2, b3] := rfl
@[local simp] theorem readSlice_8_1_4 (z a0 a1 a2 a3 a4 a5 a6 : BitVec 8) : AtomSep.Pure.readSlice [z, a0, a1, a2, a3, a4, a5, a6] 1 4 = [a0, a1, a2, a3] := rfl
@[local simp] theorem readSlice_8_4_4 (z a0 a1 a2 a3 a4 a5 a6 : BitVec 8) : AtomSep.Pure.readSlice [z, a0, a1, a2, a3, a4, a5, a6] 4 4 = [a3, a4, a5, a6] := rfl
@[local simp] theorem writeSlice_7_0 (u0 u1 u2 u3 u4 u5 u6 b0 b1 b2 b3 : BitVec 8) : AtomSep.Pure.writeSlice [u0, u1, u2, u3, u4, u5, u6] 0 [b0, b1, b2, b3] = [b0, b1, b2, b3, u4, u5, u6] := rfl
@[local simp] theorem writeSlice_7_3 (u0 u1 u2 u3 u4 u5 u6 b0 b1 b2 b3 : BitVec 8) : AtomSep.Pure.writeSlice [u0, u1, u2, u3, u4, u5, u6] 3 [b0, b1, b2, b3] = [u0, u1, u2, b0, b1, b2, b3] := rfl
@[local simp] theorem leBytes32_word32_4 (x0 x1 x2 x3 : BitVec 8) : leBytes32 (word32OfBytesLE [x0, x1, x2, x3] 0) = [x0, x1, x2, x3] := AtomSep.Pure.leBytes32_word32OfBytesLE (xs := [x0, x1, x2, x3]) (off := 0) (by simp)
@[local simp] theorem zext64_trunc32 (x : BitVec 32) : (x.zeroExtend 64).truncate 32 = x := by simp

theorem obtain_bytes7 {bs : List (BitVec 8)} (h : bs.length = 7) : ∃ b0 b1 b2 b3 b4 b5 b6, bs = [b0, b1, b2, b3, b4, b5, b6] := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | _⟩⟩⟩⟩⟩⟩⟩ <;> try (exfalso; simp at h; done)
  exact ⟨b0, b1, b2, b3, b4, b5, b6, rfl⟩

private theorem getD_of_drop_cons {bs rest : List (BitVec 8)} {k : Nat} {b d : BitVec 8} (h : bs.drop k = b :: rest) : bs.getD k d = b := by
  rw [List.getD_eq_getElem?_getD, show bs[k]? = (bs.drop k)[0]? by simp [List.getElem?_drop], h]; rfl

theorem spe_err_to_any (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (err : SignalProtocolError) : SignalProtocolErrorOwn block p .full err ⊢ SignalProtocolErrorAnyOwn block p .full :=
  sepExists_elim fun rv => pure_sepConj_elim_left fun _ => sepExists_intro _ rv

theorem cap64_not_niche {cap : Nat} (h : cap < 2 ^ 63) : BitVec.ofNat 64 cap ≠ resultOkNeg2Word ∧ BitVec.ofNat 64 cap ≠ vecNoneNicheWord := by
  dsimp only [resultOkNeg2Word, vecNoneNicheWord]; constructor <;> bv_omega

theorem cap64_zero_iff {cap : Nat} (h : cap < 2 ^ 63) : (BitVec.ofNat 64 cap = 0#64) ↔ cap = 0 := by
  constructor
  · intro heq; have ht := congrArg BitVec.toNat heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; exact ht
  · intro rfl; rfl

@[expose] def VecTailOwn (block : BitVec 64 → Nat → SepProp) (bufPtr : BitVec 64) (len cap : Nat) : SepProp :=
  if cap = 0 then emp else ptsToUninit (bufPtr + BitVec.ofNat 64 len) (cap - len) ∗ block bufPtr cap

@[expose] def OptBlockOwn (block : BitVec 64 → Nat → SepProp) (bufPtr : BitVec 64) (cap : Nat) : SepProp :=
  if cap = 0 then emp else ptsToUninit bufPtr cap ∗ block bufPtr cap

theorem unpack_vecU8_full (block : BitVec 64 → Nat → SepProp) (hdrPtr : BitVec 64) (bs : List (BitVec 8)) :
    RustVecU8Own block hdrPtr .full bs ⊢ ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
      ⌜bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
      ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      ptsTo bufPtr .full bs ∗ VecTailOwn block bufPtr bs.length cap := by
  unfold RustVecU8Own VecTailOwn; simp only [↓reduceIte]
  refine sepExists_elim fun cap => sepExists_elim fun bufPtr => pure_sepConj_elim_left fun ⟨_, hle, hc63, hne, hbnd⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro _ cap); refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  rw [pure_eq_emp ⟨hle, hc63, hne, hbnd⟩, emp_sepConj]
  cases cap with
  | zero =>
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil; simp only [↓reduceIte, AtomSep.ptsTo_nil, sepConj_emp]; exact Entails.rfl
  | succ c => simp only [Nat.succ_ne_zero, ↓reduceIte]; sep_perm

theorem reaches_forget_vec_to_opt {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp}
    (block : BitVec 64 → Nat → SepProp) (bufPtr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat)
    {post : BitVec 64 → SepProp} (hle : bs.length ≤ cap) (hbnd : bufPtr.toNat + cap ≤ 2 ^ 64)
    (hperm : P ⊢ (ptsTo bufPtr .full bs ∗ VecTailOwn block bufPtr bs.length cap) ∗ R)
    (hk : Reaches onExit pc (OptBlockOwn block bufPtr cap ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; dsimp only [VecTailOwn]; dsimp only [OptBlockOwn] at hk
  cases cap with
  | zero =>
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil; simp only [↓reduceIte, AtomSep.ptsTo_nil, emp_sepConj] at hk ⊢; exact hk
  | succ c =>
    simp only [Nat.succ_ne_zero, ↓reduceIte] at hk ⊢
    refine reaches_forget_ptsTo_len bufPtr (bs := bs) bs.length rfl (by sep_frame; exact Entails.rfl) ?_
    have hm : (ptsToUninit bufPtr bs.length ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (c + 1 - bs.length)) = ptsToUninit bufPtr (c + 1) := by
      rw [← AtomSep.ptsToUninit_add (by omega), Nat.add_sub_of_le hle]
    exact Reaches.mono_pre (by sep_rw [Entails.of_eq hm]; sep_perm) hk

theorem rustBoxSlice_ptr_lens (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    RustBoxSliceOwn block ptr dq bs ⊢ ∃ₛ bufPtr : BitVec 64, ⌜bufPtr ≠ 0#64⌝ ∗ ptsToU64 ptr dq bufPtr ∗ (ptsToU64 ptr dq bufPtr -∗ RustBoxSliceOwn block ptr dq bs) := by
  unfold RustBoxSliceOwn; refine sepExists_elim fun bufPtr => pure_sepConj_elim_left fun ⟨hp16, h63, hne, hbnd⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro _ bufPtr); rw [pure_eq_emp hne, emp_sepConj]
  let Extra := ptsToU64 (ptr + 8#64) dq (BitVec.ofNat 64 bs.length) ∗ (if bs.length = 0 then emp else ptsTo bufPtr dq bs ∗ (if dq = .full then block bufPtr bs.length else emp))
  refine Entails.trans (by dsimp only [Extra]; sep_perm : _ ⊢ ptsToU64 ptr dq bufPtr ∗ Extra) (sepConj_mono_right _ (sepImp_intro ?_))
  refine Entails.trans ?_ (sepExists_intro _ bufPtr); rw [pure_eq_emp ⟨hp16, h63, hne, hbnd⟩, emp_sepConj]; dsimp only [Extra]; sep_perm

/-- Splits `(0#8 @ sret) ∗ KeyPairAt (sret + 1)` into 7 aligned/unaligned chunks for the `+0x133c`, `+0x14b8`, and `+0x0a28/+0x1090` copies, and folds them back at `dst`. -/
theorem split_kp_sret_1 (sret dst : BitVec 64) (kp : KeyPair) (hdst : dst.toNat + 64 ≤ 2 ^ 64) :
    ∃ a0 a1 a2 a3 a4 a5 a6 : BitVec 8, ∃ qMid0 : BitVec 128, ∃ wMid2 wMid3 : BitVec 64, ∃ qMid4 : BitVec 128, ∃ w55 : BitVec 64, ∃ a63 : BitVec 8,
      ((ptsToU8 sret .full 0#8 ∗ KeyPairAt (sret + 1#64) .full kp) ⊢
        ptsTo sret .full [0#8, a0, a1, a2, a3, a4, a5, a6] ∗ ptsToU128 (sret + 8#64) .full qMid0 ∗
        ptsToU64 (sret + 24#64) .full wMid2 ∗ ptsToU64 (sret + 32#64) .full wMid3 ∗
        ptsToU128 (sret + 40#64) .full qMid4 ∗ ptsToU64 (sret + 56#64) .full w55 ∗ ptsToU8 (sret + 64#64) .full a63) ∧
      ((ptsTo dst .full [a0, a1, a2, a3, a4, a5, a6] ∗ ptsToU128 (dst + 7#64) .full qMid0 ∗
        ptsToU64 (dst + 23#64) .full wMid2 ∗ ptsToU64 (dst + 31#64) .full wMid3 ∗
        ptsToU128 (dst + 39#64) .full qMid4 ∗ ptsToU64 (dst + 55#64) .full w55 ∗ ptsToU8 (dst + 63#64) .full a63) ⊢
        KeyPairAt dst .full kp) := by
  have hpk32 : kp.publicKey.bytes.toList.length = 32 := kp.publicKey.bytes.2
  have hsk32 : kp.privateKey.bytes.toList.length = 32 := kp.privateKey.bytes.2
  rcases h_pk : kp.publicKey.bytes.toList with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, pkTail25⟩⟩⟩⟩⟩⟩⟩
    <;> try (exfalso; rw [h_pk] at hpk32; simp at hpk32; done)
  have hl25 : pkTail25.length = 25 := by rw [h_pk] at hpk32; simp at hpk32; omega
  let skBs := kp.privateKey.bytes.toList; let skHead7 := skBs.take 7; let mid32 := pkTail25 ++ skHead7; let mid16 := (skBs.drop 7).take 16
  let qMid0 := word128OfBytesLE mid32 0; let wMid2 := word64OfBytesLE (mid32.drop 16) 0; let wMid3 := word64OfBytesLE (mid32.drop 24) 0
  let qMid4 := word128OfBytesLE mid16 0; let w55 := word64OfBytesLE (skBs.drop 23) 0; let a63 := skBs.getD 31 0#8
  have hl7 : skHead7.length = 7 := by simp [skHead7, skBs, hsk32]
  have hl32 : mid32.length = 32 := by simp [mid32, hl25, hl7]
  have hl16 : mid16.length = 16 := by simp [mid16, skBs, hsk32]
  have hw55 : leBytes64 w55 = (skBs.drop 23).take 8 := by simpa only [List.drop_zero] using AtomSep.Pure.leBytes64_word64OfBytesLE (xs := skBs.drop 23) (off := 0) (by simp [skBs, hsk32])
  have ha63 : [a63] = skBs.drop 31 := by
    rcases h31 : skBs.drop 31 with _ | ⟨b31, rest⟩; · exfalso; simpa [skBs, hsk32] using congrArg List.length h31
    have hr0 : rest = [] := by simpa [skBs, hsk32] using congrArg List.length h31
    dsimp only [a63]; rw [getD_of_drop_cons h31, hr0]
  have hsk_eq : skHead7 ++ mid16 ++ leBytes64 w55 ++ [a63] = skBs := by
    rw [hw55, ha63]
    have t3 : (skBs.drop 23).take 8 ++ skBs.drop 31 = skBs.drop 23 := by simpa [List.drop_drop] using List.take_append_drop 8 (skBs.drop 23)
    have t2 : mid16 ++ skBs.drop 23 = skBs.drop 7 := by simpa [mid16, List.drop_drop] using List.take_append_drop 16 (skBs.drop 7)
    simp only [List.append_assoc, t3, t2, skHead7, List.take_append_drop]
  have hmid32_sp : ∀ p : BitVec 64, ptsTo p .full mid32 = (ptsToU128 p .full qMid0 ∗ ptsToU64 (p + 16#64) .full wMid2 ∗ ptsToU64 (p + 24#64) .full wMid3) := fun p => by
    rw [split_ptsTo_word128 p (n := 16) hl32, split_ptsTo_word64 (p + 16#64) (n := 8) (by simp [hl32]), split_ptsTo_word64 ((p + 16#64) + 8#64) (n := 0) (by simp [hl32]), show List.drop 8 (List.drop 8 (List.drop 16 mid32)) = [] by simp [hl32], AtomSep.ptsTo_nil, sepConj_emp]
    simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]; rfl
  have hmid16_sp : ∀ p : BitVec 64, ptsTo p .full mid16 = ptsToU128 p .full qMid4 := fun p => by
    rw [split_ptsTo_word128 p (n := 0) hl16, show mid16.drop 16 = [] by simp [hl16], AtomSep.ptsTo_nil, sepConj_emp]
  refine ⟨a0, a1, a2, a3, a4, a5, a6, qMid0, wMid2, wMid3, qMid4, w55, a63, ?_, ?_⟩
  · dsimp only [KeyPairAt, PublicKeyAt, PrivateKeyAt]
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
  · have hjm : (ptsToU128 (dst + 7#64) .full qMid0 ∗ ptsToU64 (dst + 23#64) .full wMid2 ∗ ptsToU64 (dst + 31#64) .full wMid3) = ptsTo (dst + 7#64) .full mid32 := by
      have hm := (hmid32_sp (dst + 7#64)).symm; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm; exact hm
    have hjm4 : ptsToU128 (dst + 39#64) .full qMid4 = ptsTo (dst + 39#64) .full mid16 := (hmid16_sp (dst + 39#64)).symm
    refine Entails.trans (by sep_perm : _ ⊢ ptsTo dst .full [a0, a1, a2, a3, a4, a5, a6] ∗ (ptsToU128 (dst + 7#64) .full qMid0 ∗ ptsToU64 (dst + 23#64) .full wMid2 ∗ ptsToU64 (dst + 31#64) .full wMid3) ∗ ptsToU128 (dst + 39#64) .full qMid4 ∗ ptsToU64 (dst + 55#64) .full w55 ∗ ptsToU8 (dst + 63#64) .full a63) ?_
    rw [hjm, hjm4]; dsimp only [KeyPairAt, PublicKeyAt, PrivateKeyAt, ptsToU64, ptsToU8]
    rw [pure_eq_emp hdst, pure_eq_emp (by omega : dst.toNat + 32 ≤ 2 ^ 64), pure_eq_emp (by bv_omega : (dst + 32#64).toNat + 32 ≤ 2 ^ 64), emp_sepConj, emp_sepConj, emp_sepConj]
    have jp0 := (ptsTo_append (addr := dst) (dq := .full) (bs1 := [a0, a1, a2, a3, a4, a5, a6]) (bs2 := mid32) (by simp [hl32])).symm
    have sp0 := ptsTo_append (addr := dst) (dq := .full) (bs1 := [a0, a1, a2, a3, a4, a5, a6] ++ pkTail25) (bs2 := skHead7) (by simp [hl25, hl7])
    rw [show BitVec.ofNat 64 ([a0, a1, a2, a3, a4, a5, a6] : List (BitVec 8)).length = 7#64 from rfl] at jp0
    rw [show BitVec.ofNat 64 ([a0, a1, a2, a3, a4, a5, a6] ++ pkTail25).length = 32#64 by simp [hl25]] at sp0
    have jp3 := (ptsTo_append (addr := dst + 55#64) (dq := .full) (bs1 := leBytes64 w55) (bs2 := [a63]) (by simp)).symm
    have jp2 := (ptsTo_append (addr := dst + 39#64) (dq := .full) (bs1 := mid16) (bs2 := leBytes64 w55 ++ [a63]) (by simp [hl16])).symm
    have jp1 := (ptsTo_append (addr := dst + 32#64) (dq := .full) (bs1 := skHead7) (bs2 := mid16 ++ (leBytes64 w55 ++ [a63])) (by simp [hl7, hl16])).symm
    rw [show BitVec.ofNat 64 (leBytes64 w55).length = 8#64 from rfl, show (dst + 55#64) + 8#64 = dst + 63#64 by bv_omega] at jp3
    rw [show BitVec.ofNat 64 mid16.length = 16#64 by simp [hl16], show (dst + 39#64) + 16#64 = dst + 55#64 by bv_omega] at jp2
    rw [show BitVec.ofNat 64 skHead7.length = 7#64 by simp [hl7], show (dst + 32#64) + 7#64 = dst + 39#64 by bv_omega] at jp1
    have hpk_list : [a0, a1, a2, a3, a4, a5, a6] ++ mid32 = ([a0, a1, a2, a3, a4, a5, a6] ++ pkTail25) ++ skHead7 := by simp [mid32]
    change (ptsTo dst .full [a0, a1, a2, a3, a4, a5, a6] ∗ ptsTo (dst + 7#64) .full mid32 ∗ ptsTo (dst + 39#64) .full mid16 ∗ ptsTo (dst + 55#64) .full (leBytes64 w55) ∗ ptsTo (dst + 63#64) .full [a63]) ⊢ ptsTo dst .full kp.publicKey.bytes.toList ∗ ptsTo (dst + 32#64) .full skBs
    rw [h_pk, ← hsk_eq, ← sepConj_assoc, jp0, hpk_list, sp0]
    simp only [sepConj_assoc]; rw [jp3, jp2, jp1]; simp only [List.append_assoc]; exact Entails.rfl

/-! ## 3. Shared Error & Conditional Dealloc Bridges (`+0x3418`) -/
set_option maxHeartbeats 400000 in
/-- Bridges `+0x3418 -> +0x15f8 -> +0x3558` (`InvalidMessage` with `lanon_..._88Atom` 21-byte string when `pm.kyberPayload = none`). -/
private theorem mdp_err_str_3418 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs) {rb0 rb : MachineRegs} {rem pa sa : Nat}
    {wB0 wD0 : BitVec 64} {prev : List (List (BitVec 8))} {curr : Option ProtoSessionData} {Frame : SepProp}
    {post : BitVec 64 → SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ m.Ctx) (hrt : RuntimeSatisfiesModule pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (ha : MdpFrontArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
    (hrem : 48 + m.mallocStackNeed ≤ rem) (hpa : mallocPhysCost 21 ≤ pa) (hsa : mallocSlotsCost 21 ≤ sa)
    (hsp : rb.sp = rb0.sp - 0xcf0#64) (hx19 : rb.x19 = a.futPtr)
    (hx25 : rb.x25 = a.futPtr + 0x4f2#64) (hx26 : rb.x26 = (rb0.sp - 0xcf0#64) + 0x380#64)
    (hsimd : SimdV10To15Eq rb0 rb)
    (hcont_err : ∀ paE saE w0 tail40 rErr, pa - mallocPhysCost 21 ≤ paE → sa - mallocSlotsCost 21 ≤ saE →
      tail40.length = 40 → rErr.sp = rb0.sp - 0xcf0#64 → rErr.x19 = a.futPtr → rErr.x20 = a.pollSretPtr →
      rErr.x27 = (rb0.sp - 0xcf0#64) + 0x220#64 → rErr.x23 = w0 →
      rErr.x22.truncate 32 = word32OfBytesLE tail40 0 → SimdV10To15Eq rb0 rErr →
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x3558#64)
        (MdpErr3558Pre m a rb0 rErr rem paE saE w0 tail40 prev curr ctx Frame) post) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x3418#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗ MdpPpiFutErrOwn m a prev curr ∗
        ptsToUninit spF 0x90 ∗ ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗ ptsToUninit (spF + 0x98#64) 0x18 ∗
        ptsToU64 (spF + 0xb0#64) .full wB0 ∗ ptsToUninit (spF + 0xb8#64) 0x10 ∗
        ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗ ptsToU64 (spF + 0xd0#64) .full wD0 ∗
        ptsToUninit (spF + 0xd8#64) 0x318 ∗ ptsToUninit (spF + 0x3f0#64) 24 ∗ ptsToUninit (spF + 0x408#64) 0x878 ∗
        MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap pa sa ∗ Frame) post := by
  dsimp only; set spF := rb0.sp - 0xcf0#64
  have hsret_48 : a.pollSretPtr.toNat + 48 ≤ 2 ^ 64 := ha.2.2.1; have hsp_lt : spF.toNat + 0xc80 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h3f0_24 : (spF + 0x3f0#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
  have h88_len : lanon_f338034f43cf1bed19add95adef97012_88Atom.bytes.length = 21 := by decide
  refine reaches_pers_extract (hrm_ctx_lanon_88 hctx) (hk := ?_)
  refine RatchetEncrypt1.reaches_ptsTo_lt_pow64 (ptr := pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_88Atom.id) (dq := .discarded) (bs := lanon_f338034f43cf1bed19add95adef97012_88Atom.bytes) (by sep_frame; exact Entails.rfl) fun hsrc_lt => ?_
  have hsrc_bnd : (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_88Atom.id).toNat + lanon_f338034f43cf1bed19add95adef97012_88Atom.bytes.length ≤ 2 ^ 64 := Nat.le_of_lt hsrc_lt
  refine reaches_with_mdpSub mdpWin3418Atom 0x3418 0 hpl hctx mdpWin3418Atom_ok rfl (by sep_frame; exact Entails.rfl) fun [_] hcode hven => ?_
  have _ := hcode; have hv10 := hven mdpWin3418Atom.id 0x10; have _ := hv10
  rw [regs_eq_of_fields rb { rb with sp := spF, x19 := a.futPtr, x25 := a.futPtr + 0x4f2#64, x26 := spF + 0x380#64 } (hsp := hsp) (h19 := hx19) (h25 := hx25) (h26 := hx26)]
  sym_steps; sym_bind_regs rPreS
  rw [regs_eq_of_fields rPreS { rPreS with x1 := pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_88Atom.id } (h1 := by dsimp only [rPreS, shiftAtomPl, shiftAtomAddr]; rfl)]
  have h1_le : 1 ≤ lanon_f338034f43cf1bed19add95adef97012_88Atom.bytes.length := by rw [h88_len]; decide
  have hmax : lanon_f338034f43cf1bed19add95adef97012_88Atom.bytes.length ≤ MAX_MALLOC_REQ := by rw [h88_len]; dsimp [MAX_MALLOC_REQ]; omega
  have hx2_len : (BitVec.zeroExtend 64 21#32) = BitVec.ofNat 64 lanon_f338034f43cf1bed19add95adef97012_88Atom.bytes.length := by rw [h88_len]; rfl
  have hpa21 : mallocPhysCost lanon_f338034f43cf1bed19add95adef97012_88Atom.bytes.length ≤ pa := by rw [h88_len]; exact hpa
  have hsa21 : mallocSlotsCost lanon_f338034f43cf1bed19add95adef97012_88Atom.bytes.length ≤ sa := by rw [h88_len]; exact hsa
  sym_call (liftMdpAtomOk mdpWin3418Atom 0x3418 (str_to_owned_hrm_ok m (spF + 1008#64) (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_88Atom.id) .discarded lanon_f338034f43cf1bed19add95adef97012_88Atom.bytes pa sa hpl hctx hrt_ctx hm hrt))
  sym_bind_regs rS; have hcsS := ‹CalleeSavedPreserved _ _›
  have hsimdS : SimdV10To15Eq rb0 rS := simdV10To15Eq_upd (simdV10To15Eq_step hsimd hcsS)
  rw [h88_len]
  refine reaches_apply_sub (spe_withString_sret_wand m.Block (spF + 1008#64) a.pollSretPtr 24 lanon_f338034f43cf1bed19add95adef97012_88Atom.bytes (leBytes64 3#64 ++ leBytes64 wB0) hsret_48 (by decide) (by simp)) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨tw0, vt16, hvt16⟩
  have htw0_sp := (ptsToU32_pair_u64 (spF + 1008#64) tw0).symm
  have hvt_sp : ptsTo ((spF + 1008#64) + 8#64) .full vt16 = (ptsToU64 (spF + 1016#64) .full (word64OfBytesLE vt16 0) ∗ ptsToU64 (spF + 1024#64) .full (word64OfBytesLE (vt16.drop 8) 0)) := by
    rw [split_ptsTo_word64 ((spF + 1008#64) + 8#64) (n := 8) (by omega), split_ptsTo_word64 (((spF + 1008#64) + 8#64) + 8#64) (n := 0) (by simp [hvt16]), show List.drop 8 (List.drop 8 vt16) = [] by simp [hvt16], AtomSep.ptsTo_nil, sepConj_emp]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [Entails.of_eq htw0_sp]; sep_rw [Entails.of_eq hvt_sp]
  sym_steps; sym_bind_regs rE; have hsimdE : SimdV10To15Eq rb0 rE := simdV10To15Eq_upd hsimdS
  exit_mdp2b_to ctx 0x15f8#64
  let tail40 := leBytes64 tw0 ++ vt16 ++ (leBytes64 3#64 ++ leBytes64 wB0)
  have htl40 : tail40.length = 40 := by simp [tail40, hvt16]
  have htws := spe_withString_tail40_words tw0 3#64 wB0 hvt16
  have hw0_ne : speTagBaseWord + 24#64 ≠ resultOkNeg2Word ∧ speTagBaseWord + 24#64 ≠ (-3#64 : BitVec 64) := by decide
  have hx11_e : rE.x11 = speTagBaseWord + 24#64 := by dsimp only [rE, speTagBaseWord]; decide
  refine reaches_forget_u64 (spF + 0xc8#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xb8#64) 0x10 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u32 (spF + 1008#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u32 ((spF + 1008#64) + 4#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 1016#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 1024#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x318 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x31c 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x320 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x328 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x330 0x878 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  have hd0_eq : ptsTo (spF + 208#64) .full (leBytes64 (word64OfBytesLE (vt16.drop 8) 0)) = ptsToU64 (spF + 0xd0#64) .full (word64OfBytesLE (tail40.drop 16) 0) := by dsimp only [ptsToU64, tail40]; rw [htws.2.2.1]
  have hb0_eq : ptsToU64 (spF + 0xb0#64) .full wB0 = ptsToU64 (spF + 0xb0#64) .full (word64OfBytesLE (tail40.drop 32) 0) := by rw [← htws.2.2.2.2]
  sep_rw [Entails.of_eq hd0_eq]; sep_rw [Entails.of_eq hb0_eq]
  refine Reaches.mono_pre ?_ (mdp_ppi_err_at_15f8 (rb := rE) (w0 := speTagBaseWord + 24#64) (tail40 := tail40) (prev := prev) (curr := curr) (Frame := Frame) m a hpl hctx hlog ha hsp0 hf_le (by omega) hw0_ne htl40 rfl rfl rfl rfl rfl hx11_e (by dsimp only [rE]; rw [htws.1]; simp) (by dsimp only [rE]; rw [htws.1]; simp) (by dsimp only [rE]; rw [htws.2.1]) (by dsimp only [rE]; rw [htws.2.2.2.1]; decide) (by dsimp only [rE]; rw [htws.2.2.2.1]; decide) hsimdE (hcont_err (pa - mallocPhysCost 21) (sa - mallocSlotsCost 21) (speTagBaseWord + 24#64) tail40 · (Nat.le_refl _) (Nat.le_refl _) htl40))
  dsimp only [MdpPpiStackErrOwn, spF]; sep_perm

/-- Runs a register/stack-only sub-block (such as an optional `Box<dyn Future>` drop `cbz x8, skip; mov x0, ...; blr x8`) via `reaches_bind_framed`, avoiding large join goals. -/
theorem reaches_step_sub {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) [SepPersistent ctx] (subAtom : CodeAtom) (startOff : Nat)
    (r : MachineRegs) (spF : BitVec 64) (rem : Nat)
    {pcStart pcEnd : BitVec 64} {Pre Frame : SepProp} {post : BitVec 64 → SepProp}
    (hframe : Pre ⊢ ((CodeAtomLoaded subAtom (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id subAtom.id startOff) ∗ ctx) ∗
      regsOwn r ∗ StackBelow spF rem) ∗ Frame)
    (hstep : ∀ [SepPersistent (CodeAtomLoaded subAtom (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id subAtom.id startOff) ∗ ctx)],
      Reaches onExit pcStart
        ((CodeAtomLoaded subAtom (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id subAtom.id startOff) ∗ ctx) ∗
          regsOwn r ∗ StackBelow spF rem)
        (fun pc' => ⌜pc' = pcEnd⌝ ∗ ∃ₛ r', ⌜CalleeSavedPreserved r r'⌝ ∗ regsOwn r' ∗ StackBelow spF rem))
    (hcont : ∀ r', CalleeSavedPreserved r r' →
      Reaches onExit pcEnd ((CodeAtomLoaded subAtom (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id subAtom.id startOff) ∗ ctx) ∗
        regsOwn r' ∗ StackBelow spF rem ∗ Frame) post) :
    Reaches onExit pcStart Pre post := by
  let c := CodeAtomLoaded subAtom (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id subAtom.id startOff) ∗ ctx
  have hframe' : Pre ⊢ (c ∗ regsOwn r ∗ StackBelow spF rem) ∗ (c ∗ Frame) :=
    Entails.trans hframe (by dsimp only [c]; (conv_lhs => rw [AtomSep.pers_dup (CodeAtomLoaded _ _ ∗ ctx)]); sep_perm)
  refine reaches_bind_framed hframe' (@hstep inferInstance) fun pc' => ?_
  sym_open_inv as ⟨r', hpc', hcs'⟩; rw [hpc']
  exact Reaches.mono_pre (by dsimp only [c]; sep_perm) (hcont r' hcs')

/-- Runs a conditional `__rust_dealloc` block (`cbz cap_reg, skip; ...; bl __rust_dealloc`) consuming `OptBlockOwn m.Block bufPtr cap` without duplicating downstream proof branches. -/
theorem reaches_cond_dealloc_sub {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) [SepPersistent ctx] (subAtom : CodeAtom) (startOff : Nat)
    (m : MallocngIface onExit pl) (r : MachineRegs) (spF bufPtr : BitVec 64) (cap pa sa rem : Nat)
    {pcStart pcEnd : BitVec 64} {Pre Frame : SepProp} {post : BitVec 64 → SepProp}
    (hframe : Pre ⊢ ((CodeAtomLoaded subAtom (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id subAtom.id startOff) ∗ ctx) ∗
      regsOwn r ∗ StackBelow spF rem ∗ OptBlockOwn m.Block bufPtr cap ∗ m.Heap pa sa) ∗ Frame)
    (hstep : ∀ [SepPersistent (CodeAtomLoaded subAtom (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id subAtom.id startOff) ∗ ctx)],
      Reaches onExit pcStart
        ((CodeAtomLoaded subAtom (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id subAtom.id startOff) ∗ ctx) ∗
          regsOwn r ∗ StackBelow spF rem ∗ OptBlockOwn m.Block bufPtr cap ∗ m.Heap pa sa)
        (fun pc' => ⌜pc' = pcEnd⌝ ∗ ∃ₛ r', ⌜CalleeSavedPreserved r r'⌝ ∗ regsOwn r' ∗ StackBelow spF rem ∗ m.Heap pa sa))
    (hcont : ∀ r', CalleeSavedPreserved r r' →
      Reaches onExit pcEnd ((CodeAtomLoaded subAtom (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id subAtom.id startOff) ∗ ctx) ∗
        regsOwn r' ∗ StackBelow spF rem ∗ m.Heap pa sa ∗ Frame) post) :
    Reaches onExit pcStart Pre post := by
  let c := CodeAtomLoaded subAtom (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id subAtom.id startOff) ∗ ctx
  have hframe' : Pre ⊢ (c ∗ regsOwn r ∗ StackBelow spF rem ∗ OptBlockOwn m.Block bufPtr cap ∗ m.Heap pa sa) ∗ (c ∗ Frame) :=
    Entails.trans hframe (by dsimp only [c]; (conv_lhs => rw [AtomSep.pers_dup (CodeAtomLoaded _ _ ∗ ctx)]); sep_perm)
  refine reaches_bind_framed hframe' (@hstep inferInstance) fun pc' => ?_
  sym_open_inv as ⟨r', hpc', hcs'⟩; rw [hpc']
  exact Reaches.mono_pre (by dsimp only [c]; sep_perm) (hcont r' hcs')

theorem reaches_cond_dealloc_slot {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) [SepPersistent ctx] (subAtom : CodeAtom) (startOff : Nat)
    (m : MallocngIface onExit pl) (r : MachineRegs) (spF slotPtr bufPtr : BitVec 64) (cap pa sa rem : Nat)
    {pcStart pcEnd : BitVec 64} {Pre Frame : SepProp} {post : BitVec 64 → SepProp}
    (hframe : Pre ⊢ ((CodeAtomLoaded subAtom (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id subAtom.id startOff) ∗ ctx) ∗
      regsOwn r ∗ StackBelow spF rem ∗ ptsToU64 slotPtr .full bufPtr ∗ OptBlockOwn m.Block bufPtr cap ∗ m.Heap pa sa) ∗ Frame)
    (hstep : ∀ [SepPersistent (CodeAtomLoaded subAtom (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id subAtom.id startOff) ∗ ctx)],
      Reaches onExit pcStart
        ((CodeAtomLoaded subAtom (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id subAtom.id startOff) ∗ ctx) ∗
          regsOwn r ∗ StackBelow spF rem ∗ ptsToU64 slotPtr .full bufPtr ∗ OptBlockOwn m.Block bufPtr cap ∗ m.Heap pa sa)
        (fun pc' => ⌜pc' = pcEnd⌝ ∗ ∃ₛ r', ⌜CalleeSavedPreserved r r'⌝ ∗ regsOwn r' ∗ StackBelow spF rem ∗ ptsToU64 slotPtr .full bufPtr ∗ m.Heap pa sa))
    (hcont : ∀ r', CalleeSavedPreserved r r' →
      Reaches onExit pcEnd ((CodeAtomLoaded subAtom (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id subAtom.id startOff) ∗ ctx) ∗
        regsOwn r' ∗ StackBelow spF rem ∗ ptsToU64 slotPtr .full bufPtr ∗ m.Heap pa sa ∗ Frame) post) :
    Reaches onExit pcStart Pre post := by
  let c := CodeAtomLoaded subAtom (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id subAtom.id startOff) ∗ ctx
  have hframe' : Pre ⊢ (c ∗ regsOwn r ∗ StackBelow spF rem ∗ ptsToU64 slotPtr .full bufPtr ∗ OptBlockOwn m.Block bufPtr cap ∗ m.Heap pa sa) ∗ (c ∗ Frame) :=
    Entails.trans hframe (by dsimp only [c]; (conv_lhs => rw [AtomSep.pers_dup (CodeAtomLoaded _ _ ∗ ctx)]); sep_perm)
  refine reaches_bind_framed hframe' (@hstep inferInstance) fun pc' => ?_
  sym_open_inv as ⟨r', hpc', hcs'⟩; rw [hpc']
  exact Reaches.mono_pre (by dsimp only [c]; sep_perm) (hcont r' hcs')

macro "mdp_cond_dealloc" m:term:arg hpl:term:arg hrt_ctx:term:arg hm:term:arg subAtom:term:arg off:term:arg cap:ident hcap63:term:arg bufPtr:term:arg pa:term:arg sa:term:arg : tactic => `(tactic|
  ((try dsimp only [OptBlockOwn, ptsToU64]); cases $cap:ident with
   | zero => simp only [↓reduceIte, emp_sepConj]; sym_steps; sym_pack_post
   | succ c =>
     have hnz : BitVec.ofNat 64 (c + 1) ≠ 0#64 := (cap64_zero_iff $hcap63).not.mpr (Nat.succ_ne_zero c)
     simp only [Nat.succ_ne_zero, ↓reduceIte]; (try sym_steps); sym_branch hz
     · exact False.elim (hnz (by simpa using hz))
     · sym_steps; sym_call (liftMdpSymOk $subAtom $off (dealloc_no_refund_in_hrm_ctx $m $bufPtr (c + 1) $pa $sa $hpl $hrt_ctx $hm)); (try dsimp only [ptsToU64]); sym_pack_post))

theorem trunc8_zext64 (b : BitVec 8) : (b.zeroExtend 64).truncate 8 = b := by apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
theorem orr_wzr_trunc32 (w : BitVec 32) : (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 w).truncate 32 = w := by
  rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 from rfl, BitVec.zero_or]; exact zext64_trunc32 w

set_option maxHeartbeats 400000 in
/-- Copies the unaligned 64-byte `ourSpkKp` from `spF + 0xaa1` (`CurveKeyPairSerdeResultOwn`) to `a.futPtr + 0x398` (`+0x133c -> +0x13b4` in `mdpWin1308Atom`) over its minimal 8-atom footprint. -/
private theorem mdp_copy_spk_133c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) [SepPersistent (CodeAtomLoaded mdpWin1308Atom (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin1308Atom.id 0x1308) ∗ ctx)]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs) (rb0 r : MachineRegs) (spF : BitVec 64) (ourSpkKp : KeyPair)
    (ha : MdpFrontArgsValid a) (_hsp_lt : spF.toNat + 0xc80 ≤ 2 ^ 64) (hspF_al : spF.toNat % 16 = 0)
    (hr_sp : r.sp = spF) (hr_19 : r.x19 = a.futPtr) (hsimd : SimdV10To15Eq rb0 r) :
    Reaches onExit ((shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin1308Atom.id 0x1308).atomAddr mdpWin1308Atom.id + 0x34#64)
      ((CodeAtomLoaded mdpWin1308Atom (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin1308Atom.id 0x1308) ∗ ctx) ∗
        regsOwn r ∗ CurveKeyPairSerdeResultOwn m.Block (spF + 2720#64) .full (.ok ourSpkKp) ∗
        ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗ ptsToU64 (spF + 0xb8#64) .full (a.futPtr + 0x390#64) ∗
        ptsToUninit (spF + 0x3f0#64) 8 ∗ ptsToUninit (spF + 0x3f8#64) 1 ∗ ptsToUninit (spF + 0x940#64) 7 ∗ ptsToUninit (a.futPtr + 0x398#64) 64)
      (fun pc' => ⌜pc' = (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin1308Atom.id 0x1308).atomAddr mdpWin1308Atom.id + 0xac#64⌝ ∗
        ∃ₛ r', ⌜r'.sp = spF ∧ r'.x19 = a.futPtr ∧ r'.x20 = r.x20 ∧ r'.x21 = a.futPtr + 0x390#64 ∧ r'.x22 = r.x22 ∧ r'.x25 = r.x25 ∧ r'.x26 = r.x26 ∧ r'.x27 = a.futPtr + 0x398#64 ∧ r'.x28 = r.x28 ∧ r'.x29 = r.x29 ∧ SimdV10To15Eq rb0 r'⌝ ∗
        regsOwn r' ∗ KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗ ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗ ptsToU64 (spF + 0xb8#64) .full (a.futPtr + 0x390#64) ∗
        ptsToUninit (spF + 0x3f0#64) 8 ∗ ptsToUninit (spF + 0x3f8#64) 1 ∗ ptsToUninit (spF + 0x940#64) 7 ∗ ptsToUninit (spF + 0xaa0#64) 72) := by
  have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1; have _ := hspF_al
  have h398_sp : ptsToUninit (a.futPtr + 0x398#64) 64 = (ptsToUninit (a.futPtr + 0x398#64) 7 ∗ ptsToUninit (a.futPtr + 0x39f#64) 16 ∗ ptsToUninit (a.futPtr + 0x3af#64) 8 ∗ ptsToUninit (a.futPtr + 0x3b7#64) 8 ∗ ptsToUninit (a.futPtr + 0x3bf#64) 16 ∗ ptsToUninit (a.futPtr + 0x3cf#64) 8 ∗ ptsToUninit (a.futPtr + 0x3d7#64) 1) := by
    rw [split_uninit (a.futPtr + 0x398#64) 7 57 64, show (a.futPtr + 0x398#64) + 7#64 = a.futPtr + 0x39f#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd], split_uninit (a.futPtr + 0x39f#64) 16 41 57, show (a.futPtr + 0x39f#64) + 16#64 = a.futPtr + 0x3af#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd], split_uninit (a.futPtr + 0x3af#64) 8 33 41, show (a.futPtr + 0x3af#64) + 8#64 = a.futPtr + 0x3b7#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd], split_uninit (a.futPtr + 0x3b7#64) 8 25 33, show (a.futPtr + 0x3b7#64) + 8#64 = a.futPtr + 0x3bf#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd], split_uninit (a.futPtr + 0x3bf#64) 16 9 25, show (a.futPtr + 0x3bf#64) + 16#64 = a.futPtr + 0x3cf#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd], split_uninit (a.futPtr + 0x3cf#64) 8 1 9, show (a.futPtr + 0x3cf#64) + 8#64 = a.futPtr + 0x3d7#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd]]
  dsimp only [CurveKeyPairSerdeResultOwn]; sym_open_inv as ⟨pad7K, _, hl7K⟩
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, qMid0, wMid2, wMid3, qMid4, w55, a63, hsp_kp, hfold_kp⟩ := split_kp_sret_1 (spF + 2720#64) (a.futPtr + 0x398#64) ourSpkKp (by bv_omega)
  refine reaches_apply_sub hsp_kp (by sep_frame; exact Entails.rfl) ?_; sep_rw [Entails.of_eq h398_sp]
  refine reaches_materialize_uninit (spF + 0x940#64) 7 (by sep_frame; exact Entails.rfl) fun u7 hu7 => ?_; obtain ⟨u0, u1, u2, u3, u4, u5, u6, rfl⟩ := obtain_bytes7 hu7
  refine reaches_materialize_uninit (a.futPtr + 0x398#64) 7 (by sep_frame; exact Entails.rfl) fun d7 hd7 => ?_; obtain ⟨d0, d1, d2, d3, d4, d5, d6, rfl⟩ := obtain_bytes7 hd7
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [regs_eq_of_fields r { r with sp := spF, x19 := a.futPtr } (hsp := hr_sp) (h19 := hr_19)]
  sym_steps to 0xac; simp only [AtomSep.Pure.readSlice, AtomSep.Pure.writeSlice, orr_wzr_trunc32, trunc8_zext64, leBytes32_word32_4, List.take, List.drop]
  refine reaches_apply_sub hfold_kp (by dsimp only [ptsToU8, ptsToU64, ptsToU128]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rOut
  refine reaches_forget_ptsTo_len (spF + 1008#64) 8 rfl (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_ptsTo_len (spF + 1016#64) 1 rfl (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_ptsTo_len (spF + 2368#64) 7 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 2720#64) 8 rfl (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_ptsTo_len (spF + 2728#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_ptsTo_len (spF + 2744#64) 8 rfl (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_ptsTo_len (spF + 2752#64) 8 rfl (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_ptsTo_len (spF + 2760#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_ptsTo_len (spF + 2776#64) 8 rfl (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_ptsTo_len (spF + 2784#64) 1 rfl (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_ptsTo_len (spF + 2785#64) 7 hl7K (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 2720#64) 8 16 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 2720#64) 24 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 2720#64) 32 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 2720#64) 40 16 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 2720#64) 56 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 2720#64) 64 1 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 2720#64) 65 7 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre ?_ (Reaches.refl onExit _ _)
  refine Entails.trans ?_ (sepExists_intro _ rOut)
  exact pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, simdV10To15Eq_upd hsimd⟩
    (Entails.trans (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) (sepConj_elim_left _ _))

/-! ## 4. Phase B1: `get_spk` + `KeyPairSerde::from_public_and_private` (`+0x0ec0 -> +0x0934`) -/
set_option maxHeartbeats 400000 in
/-- Continuation from `+0x133c` (`curveKeyPairDecode = .ok ourSpkKp`): copies `ourSpkKp`, frees `spkRec` buffers, checks `pm.kyberPayload`, and dispatches `get_kyber_pre_key` (`+0x133c -> +0x0934 / +0x3418`). -/
private theorem mdp_ppi_spk_ok_133c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs) {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortPre Frame : SepProp}
    {rb0 r : MachineRegs} {rem paS saS capPub capPriv capSig : Nat} {pubPtr privPtr sigPtr futSpk vtSpk : BitVec 64} {dqCt : Dfrac} {pm : PreKeySignalMessage} {innerAddrs : Option (List (BitVec 8))} {curr' : Option ProtoSessionData} {ourSpkKp : KeyPair} {post : BitVec 64 → SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hrt : RuntimeSatisfiesModule pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre) (ha : MdpFrontArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat) (hrem : 48 + m.mallocStackNeed + m.freeStackNeed ≤ rem) (hpaS : 1200000 ≤ paS) (hsaS : 64 ≤ saS)
    (hcapPub63 : capPub < 2 ^ 63) (hcapPriv63 : capPriv < 2 ^ 63) (hcapSig63 : capSig < 2 ^ 63)
    (hpub_ne : pubPtr ≠ 0#64) (hpriv_ne : privPtr ≠ 0#64) (hsig_ne : sigPtr ≠ 0#64)
    (hr_sp : r.sp = rb0.sp - 0xcf0#64) (hr_19 : r.x19 = a.futPtr) (hr_20 : r.x20 = a.pollSretPtr) (hr_22 : r.x22 = pubPtr) (hr_25 : r.x25 = a.cxPtr) (hr_26 : r.x26 = (rb0.sp - 0xcf0#64) + 0x380#64) (hr_28 : r.x28 = BitVec.ofNat 64 capPub) (hr_29 : r.x29 = rb0.sp - 0x60#64) (hsimd : SimdV10To15Eq rb0 r)
    (hcont_err : pm.kyberPayload = none → ∀ paE saE w0 tail40 rErr, paS - mallocPhysCost 21 ≤ paE → saS - mallocSlotsCost 21 ≤ saE → tail40.length = 40 → rErr.sp = rb0.sp - 0xcf0#64 → rErr.x19 = a.futPtr → rErr.x20 = a.pollSretPtr → rErr.x27 = (rb0.sp - 0xcf0#64) + 0x220#64 → rErr.x23 = w0 → rErr.x22.truncate 32 = word32OfBytesLE tail40 0 → SimdV10To15Eq rb0 rErr → Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x3558#64) (MdpErr3558Pre m a rb0 rErr rem paE saE w0 tail40 [] curr' ctx (PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗ Frame)) post)
    (hok : ∀ kp kpkFut pa4 sa4 wB0' wD0' rKpk, pm.kyberPayload = some kp → paS - mallocPhysCost 16 ≤ pa4 → saS - mallocSlotsCost 16 ≤ sa4 → rKpk.sp = rb0.sp - 0xcf0#64 → rKpk.x0 = kpkFut → rKpk.x1 = pl.atomAddr getKyberPreKeyFutVtAtom.id → rKpk.x19 = a.futPtr → rKpk.x20 = a.pollSretPtr → rKpk.x21 = a.futPtr + 0x390#64 → rKpk.x25 = a.futPtr + 0x4f2#64 → rKpk.x26 = (rb0.sp - 0xcf0#64) + 0x380#64 → rKpk.x27 = a.futPtr + 0x398#64 → rKpk.x28 = a.cxPtr → rKpk.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 rKpk → let spF := rb0.sp - 0xcf0#64; Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x0934#64) (ctx ∗ regsOwn rKpk ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗ ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗ SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] curr' ∗ ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗ ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗ MdpPpiEnv pl a ∗ KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗ ptsToUninit (a.futPtr + 0x3d8#64) 0x20 ∗ ptsToUninit (a.futPtr + 0x488#64) 0x69 ∗ ptsToU8 (a.futPtr + 0x4f1#64) .full 0#8 ∗ ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗ ptsToUninit (a.futPtr + 0x4f3#64) 5 ∗ ptsToU64 (a.futPtr + 0x4f8#64) .full kpkFut ∗ ptsToU64 (a.futPtr + 0x500#64) .full (pl.atomAddr getKyberPreKeyFutVtAtom.id) ∗ ptsToUninit (a.futPtr + 0x508#64) 0x2d0 ∗ BoxedFuture16IdOwn m.Block kpkFut a.kyberPreKeyStorePtr kp.preKeyId 0#8 ∗ PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗ ptsToUninit spF 0x90 ∗ ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗ ptsToUninit (spF + 0x98#64) 0x10 ∗ ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗ ptsToU64 (spF + 0xb0#64) .full wB0' ∗ ptsToU64 (spF + 0xb8#64) .full (a.futPtr + 0x390#64) ∗ ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗ ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗ ptsToU64 (spF + 0xd0#64) .full wD0' ∗ ptsToUninit (spF + 0xd8#64) 0xba8 ∗ MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap pa4 sa4 ∗ Frame) post) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x133c#64) (ctx ∗ regsOwn r ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗ ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗ SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] curr' ∗ ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗ ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗ MdpPpiEnv pl a ∗ ptsToUninit (a.futPtr + 0x398#64) 64 ∗ ptsToUninit (a.futPtr + 0x3d8#64) 0x20 ∗ ptsToUninit (a.futPtr + 0x488#64) 0x69 ∗ ptsToU8 (a.futPtr + 0x4f1#64) .full 0#8 ∗ ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗ ptsToUninit (a.futPtr + 0x4f3#64) 5 ∗ ptsToU64 (a.futPtr + 0x4f8#64) .full futSpk ∗ ptsToU64 (a.futPtr + 0x500#64) .full vtSpk ∗ ptsToUninit (a.futPtr + 0x508#64) 0x2d0 ∗ PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗ OptBlockOwn m.Block pubPtr capPub ∗ OptBlockOwn m.Block privPtr capPriv ∗ OptBlockOwn m.Block sigPtr capSig ∗ CurveKeyPairSerdeResultOwn m.Block (spF + 2720#64) .full (.ok ourSpkKp) ∗ ptsToUninit spF 0x68 ∗ ptsToU64 (spF + 0x68#64) .full sigPtr ∗ ptsToUninit (spF + 0x70#64) 8 ∗ ptsToUninit (spF + 0x78#64) 0x10 ∗ ptsToU64 (spF + 0x88#64) .full (BitVec.ofNat 64 capPriv) ∗ ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗ ptsToUninit (spF + 0x98#64) 0x10 ∗ ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗ ptsToU64 (spF + 0xb0#64) .full (BitVec.ofNat 64 capSig) ∗ ptsToU64 (spF + 0xb8#64) .full (a.futPtr + 0x390#64) ∗ ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗ ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗ ptsToU64 (spF + 0xd0#64) .full privPtr ∗ ptsToUninit (spF + 0xd8#64) 0x318 ∗ ptsToUninit (spF + 0x3f0#64) 8 ∗ ptsToUninit (spF + 0x3f8#64) 1 ∗ ptsToUninit (spF + 0x3f9#64) 79 ∗ ptsToUninit (spF + 0x448#64) 0x4f8 ∗ ptsToUninit (spF + 0x940#64) 7 ∗ ptsToUninit (spF + 0x947#64) 0x159 ∗ ptsToUninit (spF + 0xae8#64) 0x198 ∗ MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap paS saS ∗ Frame) post := by
  dsimp only; set spF := rb0.sp - 0xcf0#64
  have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1; have hsp_lt : spF.toNat + 0xc80 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := (by dsimp only [spF]; bv_omega); have hfree_rem : m.freeStackNeed ≤ rem := by omega
  have hmc16 : mallocPhysCost 16 ≤ 132608 ∧ mallocSlotsCost 16 ≤ 32 := by unfold mallocPhysCost mallocSlotsCost VerifiedLibraries.Mallocng.Pure.MMAP_THRESHOLD; simp only [show 16 < 131052 by omega, ↓reduceIte]; exact ⟨Nat.le_trans (Nat.min_le_right _ _) (by omega), by omega⟩
  have hpa21_val : mallocPhysCost 21 ≤ 133000 := by unfold mallocPhysCost VerifiedLibraries.Mallocng.Pure.MMAP_THRESHOLD; simp only [show 21 < 131052 by omega, ↓reduceIte]; exact Nat.le_trans (Nat.min_le_right _ _) (by omega)
  have hsa21_val := mallocSlotsCost_le_const 21
  have hd8_3418 : ptsToUninit (spF + 0xd8#64) 0xba8 = (ptsToUninit (spF + 0xd8#64) 0x318 ∗ ptsToUninit (spF + 0x3f0#64) 24 ∗ ptsToUninit (spF + 0x408#64) 0x878) := by
    rw [split_uninit (spF + 0xd8#64) 0x318 0x890 0xba8, show (spF + 0xd8#64) + 0x318#64 = spF + 0x3f0#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd], split_uninit (spF + 0x3f0#64) 24 0x878 0x890, show (spF + 0x3f0#64) + 24#64 = spF + 0x408#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd]]
  dsimp only [PreKeySignalMessageOwn]; sym_open_inv as ⟨pad7Pm, hct_248, hpad7Pm⟩
  have hrepack_pm : (LibsignalBinary.Proofs.Protocol.DefsLayout.SignalMessageOwn m.Block a.ctPtr dqCt pm.message innerAddrs ∗ OptPreKeyIdAt (a.ctPtr + 0x78#64) dqCt pm.preKeyId ∗ RustBoxSliceOwn m.Block (a.ctPtr + 0x80#64) dqCt pm.serialized ∗ OptKyberPayloadOwn m.Block (a.ctPtr + 0x90#64) dqCt pm.kyberPayload ∗ PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗ IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey ∗ ptsToU32 (a.ctPtr + 0xe8#64) dqCt pm.registrationId ∗ ptsToU32 (a.ctPtr + 0xec#64) dqCt pm.signedPreKeyId ∗ ptsToU8 (a.ctPtr + 0xf0#64) dqCt pm.messageVersion ∗ ptsTo (a.ctPtr + 0xf1#64) dqCt pad7Pm) ⊢ PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs := by
    unfold PreKeySignalMessageOwn; refine Entails.trans ?_ (sepExists_intro _ pad7Pm); rw [pure_eq_emp ⟨hct_248, hpad7Pm⟩, emp_sepConj]; exact Entails.rfl
  refine reaches_pers_extract (vt_slot_get_kpk hctx) (hk := ?_)
  refine reaches_with_mdpSub mdpWin1308Atom 0x1308 0x34 hpl hctx mdpWin1308Atom_ok rfl (by sep_frame; exact Entails.rfl) fun [_] hcode2 hven2 => ?_
  have _ := hcode2; have hvbc := hven2 mdpWin1308Atom.id 0xbc; have hvd0 := hven2 mdpWin1308Atom.id 0xd0; have hvec := hven2 mdpWin1308Atom.id 0xec
  have _ := hvbc; have _ := hvd0; have _ := hvec
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (mdp_copy_spk_133c ctx m a rb0 r spF ourSpkKp ha hsp_lt hspF_al hr_sp hr_19 hsimd) fun pc' => ?_
  sym_open_inv as ⟨rK1Pre, hpc', hspK, h19K, h20K, h21K, h22K, h25K, h26K, h27K, h28K, h29K, hsimdK1P⟩; rw [hpc']
  rw [regs_eq_of_fields rK1Pre { rK1Pre with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := a.futPtr + 0x390#64, x22 := pubPtr, x25 := a.cxPtr, x26 := spF + 0x380#64, x27 := a.futPtr + 0x398#64, x28 := BitVec.ofNat 64 capPub, x29 := rb0.sp - 0x60#64 } (hsp := hspK) (h19 := h19K) (h20 := h20K.trans hr_20) (h21 := h21K) (h22 := h22K.trans hr_22) (h25 := h25K.trans hr_25) (h26 := h26K.trans hr_26) (h27 := h27K) (h28 := h28K.trans hr_28) (h29 := h29K.trans hr_29)]; sym_bind_regs rK1Pre'
  refine reaches_cond_dealloc_sub ctx mdpWin1308Atom 0x1308 m rK1Pre' spF pubPtr capPub paS saS rem
    (pcEnd := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin1308Atom.id 0x1308).atomAddr mdpWin1308Atom.id + 0xc0#64)
    (by sep_frame; exact Entails.rfl) (fun [_] => by mdp_cond_dealloc m hpl hrt_ctx hm mdpWin1308Atom 0x1308 capPub hcapPub63 pubPtr paS saS) fun rK1 hcsK1 => ?_
  have hsimdK1 : SimdV10To15Eq rb0 rK1 := simdV10To15Eq_step hsimdK1P hcsK1
  rw [regs_eq_of_fields rK1 { rK1 with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := a.futPtr + 0x390#64, x25 := a.cxPtr, x26 := spF + 0x380#64, x27 := a.futPtr + 0x398#64, x29 := rb0.sp - 0x60#64 } (hsp := hcsK1.sp_eq) (h19 := hcsK1.x19_eq) (h20 := hcsK1.x20_eq) (h21 := hcsK1.x21_eq) (h25 := hcsK1.x25_eq) (h26 := hcsK1.x26_eq) (h27 := hcsK1.x27_eq) (h29 := hcsK1.x29_eq)]
  sym_steps to 0xc4; sym_bind_regs rK2Pre; have hsimdK2P : SimdV10To15Eq rb0 rK2Pre := simdV10To15Eq_upd hsimdK1
  refine reaches_cond_dealloc_slot ctx mdpWin1308Atom 0x1308 m rK2Pre spF (spF + 0xd0#64) privPtr capPriv paS saS rem
    (pcEnd := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin1308Atom.id 0x1308).atomAddr mdpWin1308Atom.id + 0xd4#64)
    (by (try dsimp only [ptsToU64]); sep_frame; exact Entails.rfl) (fun [_] => by mdp_cond_dealloc m hpl hrt_ctx hm mdpWin1308Atom 0x1308 capPriv hcapPriv63 privPtr paS saS) fun rK2 hcsK2 => ?_
  have hsimdK2 : SimdV10To15Eq rb0 rK2 := simdV10To15Eq_step hsimdK2P hcsK2
  rw [regs_eq_of_fields rK2 { rK2 with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := a.futPtr + 0x390#64, x25 := a.cxPtr, x26 := spF + 0x380#64, x27 := a.futPtr + 0x398#64, x29 := rb0.sp - 0x60#64 } (hsp := hcsK2.sp_eq) (h19 := hcsK2.x19_eq) (h20 := hcsK2.x20_eq) (h21 := hcsK2.x21_eq) (h25 := hcsK2.x25_eq) (h26 := hcsK2.x26_eq) (h27 := hcsK2.x27_eq) (h29 := hcsK2.x29_eq)]
  sym_steps to 0xe0; sym_bind_regs rK3Pre; have hsimdK3P : SimdV10To15Eq rb0 rK3Pre := simdV10To15Eq_upd hsimdK2
  refine reaches_cond_dealloc_slot ctx mdpWin1308Atom 0x1308 m rK3Pre spF (spF + 0x68#64) sigPtr capSig paS saS rem
    (pcEnd := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin1308Atom.id 0x1308).atomAddr mdpWin1308Atom.id + 0xf0#64)
    (by (try dsimp only [ptsToU64]); sep_frame; exact Entails.rfl) (fun [_] => by mdp_cond_dealloc m hpl hrt_ctx hm mdpWin1308Atom 0x1308 capSig hcapSig63 sigPtr paS saS) fun rK3 hcsK3 => ?_
  have hsimdK3 : SimdV10To15Eq rb0 rK3 := simdV10To15Eq_step hsimdK3P hcsK3
  rw [regs_eq_of_fields rK3 { rK3 with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := a.futPtr + 0x390#64, x26 := spF + 0x380#64, x27 := a.futPtr + 0x398#64, x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 } (hsp := hcsK3.sp_eq) (h19 := hcsK3.x19_eq) (h20 := hcsK3.x20_eq) (h21 := hcsK3.x21_eq) (h26 := hcsK3.x26_eq) (h27 := hcsK3.x27_eq) (h28 := hcsK3.x28_eq) (h29 := hcsK3.x29_eq)]
  dsimp only [MdpPpiEnv]
  refine reaches_forget_u64 (spF + 0x68#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0x88#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit spF 0x68 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit spF 0x70 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit spF 0x78 0x10 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit spF 0x88 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0xd8#64) 0x318 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x320 1 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x321 79 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x370 0x4f8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x868 7 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x86f 0x159 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x9c8 72 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0xa10 0x198 (by decide) (by sep_frame; exact Entails.rfl) ?_
  cases hkp_opt : pm.kyberPayload with
  | none =>
    dsimp only [OptKyberPayloadOwn]; sym_open_inv as ⟨tail16Kp, _, hl16Kp⟩
    sym_steps; sym_bind_regs rNoKp; exit_mdp2b_to ctx 0x3418#64
    have hrepack_kp0 : (ptsToU64 (a.ctPtr + 0x90#64) dqCt 0#64 ∗ ptsTo ((a.ctPtr + 0x90#64) + 8#64) dqCt tail16Kp) ⊢ OptKyberPayloadOwn m.Block (a.ctPtr + 0x90#64) dqCt pm.kyberPayload := by
      rw [hkp_opt]; unfold OptKyberPayloadOwn; refine Entails.trans ?_ (sepExists_intro _ tail16Kp); rw [pure_eq_emp ⟨by bv_omega, hl16Kp⟩, emp_sepConj]; exact Entails.rfl
    refine reaches_apply_sub hrepack_kp0 (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    refine reaches_apply_sub hrepack_pm (by sep_frame; exact Entails.rfl) ?_
    refine reaches_apply_sub (reloc_keyPair .full ourSpkKp (a.futPtr + 0x398#64) (a.futPtr + 0x398#64) (by bv_omega)) (by sep_frame; exact Entails.rfl) ?_
    rw [sepExists_sepConj_left]; refine Reaches.exists_left fun kpBs => ?_
    refine Reaches.mono_pre (by dsimp only; sep_frame; try exact Entails.rfl : _ ⊢ ⌜kpBs.length = 64⌝ ∗ ((ptsTo (a.futPtr + 0x398#64) .full kpBs -∗ KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp) ∗ _)) ?_
    refine Reaches.pure_left fun hkp64 => Reaches.mono_pre (sepConj_elim_right _ _) ?_
    refine reaches_forget_ptsTo_len (a.futPtr + 0x398#64) 64 hkp64 (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x398#64) 64 0x20 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u8 (a.futPtr + 0x4f1#64) 0#8 (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u8 (a.futPtr + 0x4f2#64) 0#8 (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x488#64) 0x69 1 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0x4f8#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (a.futPtr + 0x500#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x4f3#64) 5 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x4f3#64) 13 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x4f3#64) 21 0x2d0 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0xa8#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x98#64) 0x10 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0xb8#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0xc0#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xb8#64) 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    sep_rw [Entails.of_eq hd8_3418]
    exact Reaches.mono_pre (by dsimp only [MdpPpiFutErrOwn, MdpPpiEnv, ptsToU64, spF]; refine Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_elim_left _ _))
      (mdp_err_str_3418 (rb := rNoKp) (wB0 := BitVec.ofNat 64 capSig) (wD0 := privPtr) (prev := []) (curr := curr') m a hpl hctx hrt_ctx hm hrt hlog ha hsp0 hf_le (by omega) (by omega) (by omega) rfl rfl rfl rfl (simdV10To15Eq_upd hsimdK3) (hcont_err hkp_opt))
  | some kp =>
    dsimp only [OptKyberPayloadOwn]; sym_open_inv as ⟨pad4Kp, hkp24, hl4Kp⟩
    refine reaches_apply_sub (rustBoxSlice_ptr_lens m.Block (a.ctPtr + 0x90#64) dqCt kp.ciphertext) (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨ctBoxPtr, hct_ne⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sym_steps; sym_branch hbr_kpz
    · exact False.elim (hct_ne (by simpa using hbr_kpz))
    · sym_steps to 0x110; sym_step; sym_bind_regs rCallKpk
      have hsimdCK : SimdV10To15Eq rb0 rCallKpk := simdV10To15Eq_upd hsimdK3
      refine reaches_blr_call (rb := rCallKpk) (cap := rem) (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin1308Atom.id 0x1308).atomAddr mdpWin1308Atom.id + 0x114#64)
        (AbiCallOk.mono_ctx (sepConj_elim_right _ _) (hs.get_kpk_ok a.kyberPreKeyStorePtr kp.preKeyId paS saS)) hspF_al rfl (by dsimp [getKyberPreKeySpec, boxed16IdTraitSpec]; omega)
        (by rw [show rCallKpk.sp = spF from rfl]; dsimp only [getKyberPreKeySpec, boxed16IdTraitSpec]; rw [pure_eq_emp ⟨rfl, by simp [rCallKpk], by omega, by omega⟩, emp_sepConj]; sep_frame; try exact Entails.rfl) fun rK4 hcsK4 => ?_
      rw [show rCallKpk.sp = spF from rfl]; dsimp only [getKyberPreKeySpec, boxed16IdTraitSpec]; sym_open_inv as ⟨hvt_k4⟩
      have hsimdK4 : SimdV10To15Eq rb0 rK4 := simdV10To15Eq_step hsimdCK hcsK4
      rw [regs_eq_of_fields rK4 { rK4 with sp := spF, x1 := pl.atomAddr getKyberPreKeyFutVtAtom.id, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := a.futPtr + 0x390#64, x25 := a.futPtr + 0x4f2#64, x26 := spF + 0x380#64, x27 := a.futPtr + 0x398#64, x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 } (hsp := hcsK4.sp_eq) (h1 := hvt_k4) (h19 := hcsK4.x19_eq) (h20 := hcsK4.x20_eq) (h21 := hcsK4.x21_eq) (h25 := hcsK4.x25_eq) (h26 := hcsK4.x26_eq) (h27 := hcsK4.x27_eq) (h28 := hcsK4.x28_eq) (h29 := hcsK4.x29_eq)]
      sym_steps; sym_bind_regs rOutKpk; exit_mdp2b_to ctx 0x0934#64
      refine reaches_apply_sub (sepImp_mp_swap (ptsToU64 (a.ctPtr + 0x90#64) dqCt ctBoxPtr) (RustBoxSliceOwn m.Block (a.ctPtr + 0x90#64) dqCt kp.ciphertext)) (by sep_frame; exact Entails.rfl) ?_
      have hrepack_kp1 : (RustBoxSliceOwn m.Block (a.ctPtr + 0x90#64) dqCt kp.ciphertext ∗ ptsToU32 (a.ctPtr + 0xa0#64) dqCt kp.preKeyId ∗ ptsTo (a.ctPtr + 0xa4#64) dqCt pad4Kp) ⊢ OptKyberPayloadOwn m.Block (a.ctPtr + 0x90#64) dqCt pm.kyberPayload := by
        rw [hkp_opt]; unfold OptKyberPayloadOwn; simp only [BitVec.add_assoc, BitVec.reduceAdd]; refine Entails.trans ?_ (sepExists_intro _ pad4Kp); rw [pure_eq_emp ⟨hkp24, hl4Kp⟩, emp_sepConj]; exact Entails.rfl
      refine reaches_apply_sub hrepack_kp1 (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl) ?_
      refine reaches_apply_sub hrepack_pm (by sep_frame; exact Entails.rfl) ?_
      exact Reaches.mono_pre (by dsimp only [MdpPpiEnv, ptsToU64, spF]; refine Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_elim_left _ _))
        (hok kp rK4.x0 (paS - mallocPhysCost 16) (saS - mallocSlotsCost 16) (BitVec.ofNat 64 capSig) privPtr rOutKpk hkp_opt (Nat.le_refl _) (Nat.le_refl _) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsimdK4))

set_option maxHeartbeats 400000 in
/-- Continuation from `+0x0f88` (`curveKeyPairDecode = .error err`): frees `spkRec` buffers and exits via `+0x1318 -> +0x1600 -> +0x3558`. -/
private theorem mdp_ppi_spk_err_0f88 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs) {Frame : SepProp}
    {rb0 r : MachineRegs} {rem paS saS capPub capPriv capSig : Nat} {pubPtr privPtr sigPtr futSpk vtSpk : BitVec 64} {curr' : Option ProtoSessionData} {err : SignalProtocolError} {post : BitVec 64 → SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (ha : MdpFrontArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat) (hrem : 48 + m.freeStackNeed ≤ rem)
    (hcapPub63 : capPub < 2 ^ 63) (hcapPriv63 : capPriv < 2 ^ 63) (hcapSig63 : capSig < 2 ^ 63)
    (hpub_ne : pubPtr ≠ 0#64) (hpriv_ne : privPtr ≠ 0#64) (hsig_ne : sigPtr ≠ 0#64)
    (hr_sp : r.sp = rb0.sp - 0xcf0#64) (hr_19 : r.x19 = a.futPtr) (hr_20 : r.x20 = a.pollSretPtr) (hr_22 : r.x22 = pubPtr) (hr_25 : r.x25 = a.cxPtr) (hr_26 : r.x26 = (rb0.sp - 0xcf0#64) + 0x380#64) (hr_28 : r.x28 = BitVec.ofNat 64 capPub) (hsimd : SimdV10To15Eq rb0 r)
    (hcont_err : ∀ w0 tail40 rErr, tail40.length = 40 → rErr.sp = rb0.sp - 0xcf0#64 → rErr.x19 = a.futPtr → rErr.x20 = a.pollSretPtr → rErr.x27 = (rb0.sp - 0xcf0#64) + 0x220#64 → rErr.x23 = w0 → rErr.x22.truncate 32 = word32OfBytesLE tail40 0 → SimdV10To15Eq rb0 rErr → Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x3558#64) (MdpErr3558Pre m a rb0 rErr rem paS saS w0 tail40 [] curr' ctx Frame) post) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x0f88#64) (ctx ∗ regsOwn r ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗ ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗ SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] curr' ∗ ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗ ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗ MdpPpiEnv pl a ∗ ptsToUninit (a.futPtr + 0x398#64) 0x60 ∗ ptsToUninit (a.futPtr + 0x488#64) 0x69 ∗ ptsToU8 (a.futPtr + 0x4f1#64) .full 0#8 ∗ ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗ ptsToUninit (a.futPtr + 0x4f3#64) 5 ∗ ptsToU64 (a.futPtr + 0x4f8#64) .full futSpk ∗ ptsToU64 (a.futPtr + 0x500#64) .full vtSpk ∗ ptsToUninit (a.futPtr + 0x508#64) 0x2d0 ∗ OptBlockOwn m.Block pubPtr capPub ∗ OptBlockOwn m.Block privPtr capPriv ∗ OptBlockOwn m.Block sigPtr capSig ∗ CurveKeyPairSerdeResultOwn m.Block (spF + 2720#64) .full (.error err) ∗ ptsToUninit spF 0x68 ∗ ptsToU64 (spF + 0x68#64) .full sigPtr ∗ ptsToUninit (spF + 0x70#64) 8 ∗ ptsToUninit (spF + 0x78#64) 0x10 ∗ ptsToU64 (spF + 0x88#64) .full (BitVec.ofNat 64 capPriv) ∗ ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗ ptsToUninit (spF + 0x98#64) 0x10 ∗ ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗ ptsToU64 (spF + 0xb0#64) .full (BitVec.ofNat 64 capSig) ∗ ptsToU64 (spF + 0xb8#64) .full (a.futPtr + 0x390#64) ∗ ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗ ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗ ptsToU64 (spF + 0xd0#64) .full privPtr ∗ ptsToUninit (spF + 0xd8#64) 0x370 ∗ ptsToUninit (spF + 0x448#64) 0x4f8 ∗ ptsToUninit (spF + 0x940#64) 7 ∗ ptsToUninit (spF + 0x947#64) 0x159 ∗ ptsToUninit (spF + 0xae8#64) 0x198 ∗ MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap paS saS ∗ Frame) post := by
  dsimp only; set spF := rb0.sp - 0xcf0#64
  have hsret_48 : a.pollSretPtr.toNat + 48 ≤ 2 ^ 64 := ha.2.2.1; have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hsp_lt : spF.toNat + 0xc80 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hfree_rem : m.freeStackNeed ≤ rem := by omega
  dsimp only [CurveKeyPairSerdeResultOwn]; sym_open_inv as ⟨pad7E, tail16E, _, hl7E, hl16E⟩
  refine reaches_apply_sub (spe_err_to_any m.Block ((spF + 2720#64) + 8#64) err) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (relocHead_speAny m.Block ((spF + 2720#64) + 8#64) a.pollSretPtr hsret_48) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨wSpe, bs40, hwSpe, hl40⟩
  have h40_sp := split_tail40_words5 (((spF + 2720#64) + 8#64) + 8#64) hl40
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h40_sp; sep_rw [Entails.of_eq h40_sp]
  refine reaches_with_mdpSub mdpWin0ec0Atom 0x0ec0 0xc8 hpl hctx mdpWin0ec0Atom_ok rfl (by sep_frame; exact Entails.rfl) fun [_] hcode hven => ?_
  have _ := hcode; have hv104 := hven mdpWin0ec0Atom.id 0x104; have hv118 := hven mdpWin0ec0Atom.id 0x118; have hv130 := hven mdpWin0ec0Atom.id 0x130
  have _ := hv104; have _ := hv118; have _ := hv130
  rw [regs_eq_of_fields r { r with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x22 := pubPtr, x25 := a.cxPtr, x26 := spF + 0x380#64, x28 := BitVec.ofNat 64 capPub } (hsp := hr_sp) (h19 := hr_19) (h20 := hr_20) (h22 := hr_22) (h25 := hr_25) (h26 := hr_26) (h28 := hr_28)]
  sym_steps to 0xf4; sym_bind_regs rD1Pre; have hsimdD1P : SimdV10To15Eq rb0 rD1Pre := simdV10To15Eq_upd hsimd
  refine reaches_cond_dealloc_sub ctx mdpWin0ec0Atom 0x0ec0 m rD1Pre spF pubPtr capPub paS saS rem
    (pcEnd := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin0ec0Atom.id 0x0ec0).atomAddr mdpWin0ec0Atom.id + 0x108#64)
    (by sep_frame; exact Entails.rfl) (fun [_] => by mdp_cond_dealloc m hpl hrt_ctx hm mdpWin0ec0Atom 0x0ec0 capPub hcapPub63 pubPtr paS saS) fun rD1 hcsD1 => ?_
  have hsimdD1 : SimdV10To15Eq rb0 rD1 := simdV10To15Eq_step hsimdD1P hcsD1
  rw [regs_eq_of_fields rD1 { rD1 with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := word64OfBytesLE (bs40.drop 32) 0, x23 := word64OfBytesLE bs40 0, x24 := word64OfBytesLE (bs40.drop 16) 0, x25 := a.cxPtr, x26 := spF + 0x380#64, x27 := word64OfBytesLE (bs40.drop 24) 0 } (hsp := hcsD1.sp_eq) (h19 := hcsD1.x19_eq) (h20 := hcsD1.x20_eq) (h21 := hcsD1.x21_eq) (h23 := hcsD1.x23_eq) (h24 := hcsD1.x24_eq) (h25 := hcsD1.x25_eq) (h26 := hcsD1.x26_eq) (h27 := hcsD1.x27_eq)]
  sym_steps to 0x10c; sym_bind_regs rD2Pre; have hsimdD2P : SimdV10To15Eq rb0 rD2Pre := simdV10To15Eq_upd hsimdD1
  refine reaches_cond_dealloc_slot ctx mdpWin0ec0Atom 0x0ec0 m rD2Pre spF (spF + 0xd0#64) privPtr capPriv paS saS rem
    (pcEnd := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin0ec0Atom.id 0x0ec0).atomAddr mdpWin0ec0Atom.id + 0x11c#64)
    (by (try dsimp only [ptsToU64]); sep_frame; exact Entails.rfl) (fun [_] => by mdp_cond_dealloc m hpl hrt_ctx hm mdpWin0ec0Atom 0x0ec0 capPriv hcapPriv63 privPtr paS saS) fun rD2 hcsD2 => ?_
  have hsimdD2 : SimdV10To15Eq rb0 rD2 := simdV10To15Eq_step hsimdD2P hcsD2
  rw [regs_eq_of_fields rD2 { rD2 with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := word64OfBytesLE (bs40.drop 32) 0, x23 := word64OfBytesLE bs40 0, x24 := word64OfBytesLE (bs40.drop 16) 0, x25 := a.cxPtr, x26 := spF + 0x380#64, x27 := word64OfBytesLE (bs40.drop 24) 0 } (hsp := hcsD2.sp_eq) (h19 := hcsD2.x19_eq) (h20 := hcsD2.x20_eq) (h21 := hcsD2.x21_eq) (h23 := hcsD2.x23_eq) (h24 := hcsD2.x24_eq) (h25 := hcsD2.x25_eq) (h26 := hcsD2.x26_eq) (h27 := hcsD2.x27_eq)]
  sym_steps to 0x124; sym_bind_regs rD3Pre; have hsimdD3P : SimdV10To15Eq rb0 rD3Pre := simdV10To15Eq_upd hsimdD2
  refine reaches_cond_dealloc_slot ctx mdpWin0ec0Atom 0x0ec0 m rD3Pre spF (spF + 0x68#64) sigPtr capSig paS saS rem
    (pcEnd := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin0ec0Atom.id 0x0ec0).atomAddr mdpWin0ec0Atom.id + 0x134#64)
    (by (try dsimp only [ptsToU64]); sep_frame; exact Entails.rfl) (fun [_] => by mdp_cond_dealloc m hpl hrt_ctx hm mdpWin0ec0Atom 0x0ec0 capSig hcapSig63 sigPtr paS saS) fun rD3 hcsD3 => ?_
  have hsimdD3 : SimdV10To15Eq rb0 rD3 := simdV10To15Eq_step hsimdD3P hcsD3
  rw [regs_eq_of_fields rD3 { rD3 with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := word64OfBytesLE (bs40.drop 32) 0, x23 := word64OfBytesLE bs40 0, x24 := word64OfBytesLE (bs40.drop 16) 0, x26 := spF + 0x380#64, x27 := word64OfBytesLE (bs40.drop 24) 0, x28 := a.cxPtr } (hsp := hcsD3.sp_eq) (h19 := hcsD3.x19_eq) (h20 := hcsD3.x20_eq) (h21 := hcsD3.x21_eq) (h23 := hcsD3.x23_eq) (h24 := hcsD3.x24_eq) (h26 := hcsD3.x26_eq) (h27 := hcsD3.x27_eq) (h28 := hcsD3.x28_eq)]
  sym_steps; sym_bind_regs rB1; exit_mdp2b_to ctx 0x1318#64
  refine reaches_with_mdpSub mdpWin1308Atom 0x1308 0x10 hpl hctx mdpWin1308Atom_ok rfl (by sep_frame; exact Entails.rfl) fun [_] hcode2 _ => ?_
  have _ := hcode2; sym_steps; sym_bind_regs rE; have hsimdE : SimdV10To15Eq rb0 rE := simdV10To15Eq_upd (simdV10To15Eq_upd hsimdD3)
  exit_mdp2b_to ctx 0x1600#64
  sep_rw [Entails.of_eq h40_sp.symm]
  refine reaches_forget_u8 (a.futPtr + 0x4f1#64) 0#8 (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u8 (a.futPtr + 0x4f2#64) 0#8 (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x488#64) 0x69 1 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x4f8#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (a.futPtr + 0x500#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x4f3#64) 5 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x4f3#64) 13 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x4f3#64) 21 0x2d0 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x68#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0x70#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0x88#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit spF 0x68 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit spF 0x70 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit spF 0x78 0x10 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit spF 0x88 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xa8#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x98#64) 0x10 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xb8#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0xc0#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0xc8#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xb8#64) 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xb8#64) 16 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u8 (spF + 0xaa0#64) _ (by dsimp only [ptsToU8]; sep_frame; exact Entails.rfl) ?_; refine reaches_forget_ptsTo_len ((spF + 0xaa0#64) + 1#64) 7 hl7E (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0xaa8#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_; refine reaches_forget_ptsTo_len (spF + 0xab0#64) 40 hl40 (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_ptsTo_len ((spF + 2720#64) + 56#64) 16 hl16E (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0xd8#64) 0x370 0x4f8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x868 7 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x86f 0x159 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x9c8 1 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x9c9 7 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x9d0 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x9d8 40 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0xa00 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0xa10 0x198 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre (by dsimp only [MdpPpiFutErrOwn, MdpPpiStackErrOwn, PollReadyVecResultOwn, ptsToU64, spF]; refine Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_elim_left _ _))
    (mdp_ppi_err_at_1600 (rb := rE) (w0 := wSpe) (tail40 := bs40) (prev := []) (curr := curr') m a hpl hctx hlog ha hsp0 hf_le (by omega) hwSpe hl40 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hsimdE (hcont_err wSpe bs40 · hl40))

set_option maxHeartbeats 400000 in
/-- Verifies `get_signed_pre_key`, `curve::KeyPair::from_public_and_private`, the `pm.kyberPayload` check (`+0x3418`), and the `get_kyber_pre_key` dispatch (`+0x0ec0 -> +0x0934`). -/
theorem mdp_ppi_get_spk_0ec0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs) {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortPre Frame : SepProp}
    {rb0 rb : MachineRegs} {rem pa sa : Nat} {wB0 wD0 : BitVec 64} {dqCt dqSpk dqFs : Dfrac} {entries : FsPath → Option FsEntry} {chSpk : DirChanges}
    {pm : PreKeySignalMessage} {innerAddrs : Option (List (BitVec 8))} {curr' : Option ProtoSessionData} {post : BitVec 64 → SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hrt : RuntimeSatisfiesModule pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hp : CliExtProtocol onExit pl ctx m F K pops abortPre) (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (ha : MdpFrontArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
    (hrem : 304 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem) (hpa : 1500000 + sops.spkPollPhys ≤ pa) (hsa : 96 + sops.spkPollSlots ≤ sa)
    (hv_spk : DirValidRead entries signedPreKeysDirBytes chSpk (decimalBytes pm.signedPreKeyId.toNat)) (hb_spk : SpkFileBounded entries signedPreKeysDirBytes chSpk (decimalBytes pm.signedPreKeyId.toNat))
    (hsp : rb.sp = rb0.sp - 0xcf0#64) (hx8 : rb.x8 = a.ctPtr) (hx19 : rb.x19 = a.futPtr) (hx20 : rb.x20 = a.pollSretPtr) (hx22 : rb.x22 = a.signedPreKeyStorePtr)
    (hx24 : rb.x24 = pl.atomAddr signedPreKeyStoreVtAtom.id) (hx25 : rb.x25 = a.futPtr + 0x4f2#64) (hx27 : rb.x27 = a.futPtr + 0x398#64) (hx28 : rb.x28 = a.cxPtr) (hx29 : rb.x29 = rb0.sp - 0x60#64) (hsimd : SimdV10To15Eq rb0 rb)
    (hcont_err : (evalGetSignedPreKey entries chSpk pm.signedPreKeyId = none ∨ (∃ spkRec err, evalGetSignedPreKey entries chSpk pm.signedPreKeyId = some spkRec ∧ curveKeyPairDecode spkRec.publicKey spkRec.privateKey = .error err) ∨ (∃ spkRec ourSpkKp, evalGetSignedPreKey entries chSpk pm.signedPreKeyId = some spkRec ∧ curveKeyPairDecode spkRec.publicKey spkRec.privateKey = .ok ourSpkKp ∧ pm.kyberPayload = none)) → ∀ paE saE w0 tail40 rErr, pa - (1500000 + sops.spkPollPhys) ≤ paE → sa - (96 + sops.spkPollSlots) ≤ saE → tail40.length = 40 → rErr.sp = rb0.sp - 0xcf0#64 → rErr.x19 = a.futPtr → rErr.x20 = a.pollSretPtr → rErr.x27 = (rb0.sp - 0xcf0#64) + 0x220#64 → rErr.x23 = w0 → rErr.x22.truncate 32 = word32OfBytesLE tail40 0 → SimdV10To15Eq rb0 rErr → Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x3558#64) (MdpErr3558Pre m a rb0 rErr rem paE saE w0 tail40 [] curr' ctx (PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗ DirOwn m.Block a.signedPreKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗ openatCap ∗ fsEntries dqFs entries ∗ Frame)) post)
    (hok : ∀ spkRec ourSpkKp kp kpkFut pa4 sa4 wB0' wD0' rKpk, evalGetSignedPreKey entries chSpk pm.signedPreKeyId = some spkRec → curveKeyPairDecode spkRec.publicKey spkRec.privateKey = .ok ourSpkKp → pm.kyberPayload = some kp → pa - (300000 + sops.spkPollPhys) ≤ pa4 → sa - (64 + sops.spkPollSlots) ≤ sa4 → rKpk.sp = rb0.sp - 0xcf0#64 → rKpk.x0 = kpkFut → rKpk.x1 = pl.atomAddr getKyberPreKeyFutVtAtom.id → rKpk.x19 = a.futPtr → rKpk.x20 = a.pollSretPtr → rKpk.x21 = a.futPtr + 0x390#64 → rKpk.x25 = a.futPtr + 0x4f2#64 → rKpk.x26 = (rb0.sp - 0xcf0#64) + 0x380#64 → rKpk.x27 = a.futPtr + 0x398#64 → rKpk.x28 = a.cxPtr → rKpk.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 rKpk → let spF := rb0.sp - 0xcf0#64; Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x0934#64) (ctx ∗ regsOwn rKpk ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗ ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗ SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] curr' ∗ ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗ ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗ MdpPpiEnv pl a ∗ KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗ ptsToUninit (a.futPtr + 0x3d8#64) 0x20 ∗ ptsToUninit (a.futPtr + 0x488#64) 0x69 ∗ ptsToU8 (a.futPtr + 0x4f1#64) .full 0#8 ∗ ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗ ptsToUninit (a.futPtr + 0x4f3#64) 5 ∗ ptsToU64 (a.futPtr + 0x4f8#64) .full kpkFut ∗ ptsToU64 (a.futPtr + 0x500#64) .full (pl.atomAddr getKyberPreKeyFutVtAtom.id) ∗ ptsToUninit (a.futPtr + 0x508#64) 0x2d0 ∗ BoxedFuture16IdOwn m.Block kpkFut a.kyberPreKeyStorePtr kp.preKeyId 0#8 ∗ PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗ DirOwn m.Block a.signedPreKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗ openatCap ∗ fsEntries dqFs entries ∗ ptsToUninit spF 0x90 ∗ ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗ ptsToUninit (spF + 0x98#64) 0x10 ∗ ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗ ptsToU64 (spF + 0xb0#64) .full wB0' ∗ ptsToU64 (spF + 0xb8#64) .full (a.futPtr + 0x390#64) ∗ ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗ ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗ ptsToU64 (spF + 0xd0#64) .full wD0' ∗ ptsToUninit (spF + 0xd8#64) 0xba8 ∗ MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap pa4 sa4 ∗ Frame) post) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x0ec0#64) (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗ ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗ SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] curr' ∗ ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗ ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗ MdpPpiEnv pl a ∗ ptsToUninit (a.futPtr + 0x398#64) 0x60 ∗ ptsToUninit (a.futPtr + 0x488#64) 0x69 ∗ ptsToU8 (a.futPtr + 0x4f1#64) .full 0#8 ∗ ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗ ptsToUninit (a.futPtr + 0x4f3#64) 0x2e5 ∗ PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗ DirOwn m.Block a.signedPreKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗ openatCap ∗ fsEntries dqFs entries ∗ ptsToUninit spF 0x90 ∗ ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗ ptsToUninit (spF + 0x98#64) 0x10 ∗ ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗ ptsToU64 (spF + 0xb0#64) .full wB0 ∗ ptsToU64 (spF + 0xb8#64) .full (a.futPtr + 0x390#64) ∗ ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗ ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗ ptsToU64 (spF + 0xd0#64) .full wD0 ∗ ptsToUninit (spF + 0xd8#64) 0xba8 ∗ MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap pa sa ∗ Frame) post := by
  dsimp only; set spF := rb0.sp - 0xcf0#64
  have hsret_48 : a.pollSretPtr.toNat + 48 ≤ 2 ^ 64 := ha.2.2.1; have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hsp_lt : spF.toNat + 0xc80 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h3f0_al : (spF + 0x3f0#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h3f0_88 : (spF + 0x3f0#64).toNat + 88 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hmc16 : mallocPhysCost 16 ≤ 132608 ∧ mallocSlotsCost 16 ≤ 32 := by unfold mallocPhysCost mallocSlotsCost VerifiedLibraries.Mallocng.Pure.MMAP_THRESHOLD; simp only [show 16 < 131052 by omega, ↓reduceIte]; exact ⟨Nat.le_trans (Nat.min_le_right _ _) (by omega), by omega⟩
  have hpa21_val : mallocPhysCost 21 ≤ 133000 := by unfold mallocPhysCost VerifiedLibraries.Mallocng.Pure.MMAP_THRESHOLD; simp only [show 21 < 131052 by omega, ↓reduceIte]; exact Nat.le_trans (Nat.min_le_right _ _) (by omega)
  have hsa21_val := mallocSlotsCost_le_const 21
  have h4f3_sp : ptsToUninit (a.futPtr + 0x4f3#64) 0x2e5 = (ptsToUninit (a.futPtr + 0x4f3#64) 5 ∗ ptsToUninit (a.futPtr + 0x4f8#64) 8 ∗ ptsToUninit (a.futPtr + 0x500#64) 8 ∗ ptsToUninit (a.futPtr + 0x508#64) 0x2d0) := by
    rw [split_uninit (a.futPtr + 0x4f3#64) 5 0x2e0 0x2e5, show (a.futPtr + 0x4f3#64) + 5#64 = a.futPtr + 0x4f8#64 by bv_omega, split_uninit (a.futPtr + 0x4f8#64) 8 0x2d8 0x2e0, show (a.futPtr + 0x4f8#64) + 8#64 = a.futPtr + 0x500#64 by bv_omega, split_uninit (a.futPtr + 0x500#64) 8 0x2d0 0x2d8, show (a.futPtr + 0x500#64) + 8#64 = a.futPtr + 0x508#64 by bv_omega]
  have hsp_lo : ptsToUninit spF 0x90 = (ptsToUninit spF 0x68 ∗ ptsToUninit (spF + 0x68#64) 8 ∗ ptsToUninit (spF + 0x70#64) 8 ∗ ptsToUninit (spF + 0x78#64) 0x10 ∗ ptsToUninit (spF + 0x88#64) 8) := by
    rw [split_uninit spF 0x68 0x28 0x90, split_uninit (spF + 0x68#64) 8 0x20 0x28, show (spF + 0x68#64) + 8#64 = spF + 0x70#64 by bv_omega, split_uninit (spF + 0x70#64) 8 0x18 0x20, show (spF + 0x70#64) + 8#64 = spF + 0x78#64 by bv_omega, split_uninit (spF + 0x78#64) 0x10 8 0x18, show (spF + 0x78#64) + 0x10#64 = spF + 0x88#64 by bv_omega]
  have hd8_sp : ptsToUninit (spF + 0xd8#64) 0xba8 = (ptsToUninit (spF + 0xd8#64) 0x318 ∗ ptsToUninit (spF + 0x3f0#64) 88 ∗ ptsToUninit (spF + 0x448#64) 0x4f8 ∗ ptsToUninit (spF + 0x940#64) 7 ∗ ptsToUninit (spF + 0x947#64) 0x159 ∗ ptsToUninit (spF + 0xaa0#64) 72 ∗ ptsToUninit (spF + 0xae8#64) 0x198) := by
    rw [split_uninit (spF + 0xd8#64) 0x318 0x890 0xba8, show (spF + 0xd8#64) + 0x318#64 = spF + 0x3f0#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd], split_uninit (spF + 0x3f0#64) 88 0x838 0x890, show (spF + 0x3f0#64) + 88#64 = spF + 0x448#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd], split_uninit (spF + 0x448#64) 0x4f8 0x340 0x838, show (spF + 0x448#64) + 0x4f8#64 = spF + 0x940#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd], split_uninit (spF + 0x940#64) 7 0x339 0x340, show (spF + 0x940#64) + 7#64 = spF + 0x947#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd], split_uninit (spF + 0x947#64) 0x159 0x1e0 0x339, show (spF + 0x947#64) + 0x159#64 = spF + 0xaa0#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd], split_uninit (spF + 0xaa0#64) 72 0x198 0x1e0, show (spF + 0xaa0#64) + 72#64 = spF + 0xae8#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd]]
  have h398_sp : ptsToUninit (a.futPtr + 0x398#64) 0x60 = (ptsToUninit (a.futPtr + 0x398#64) 64 ∗ ptsToUninit (a.futPtr + 0x3d8#64) 0x20) := by
    rw [split_uninit (a.futPtr + 0x398#64) 64 0x20 0x60, show (a.futPtr + 0x398#64) + 64#64 = a.futPtr + 0x3d8#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd]]
  have hd8_re : ptsToUninit (spF + 0xd8#64) 0x370 = (ptsToUninit (spF + 0xd8#64) 0x318 ∗ ptsToUninit (spF + 0x3f0#64) 8 ∗ ptsToUninit (spF + 0x3f8#64) 1 ∗ ptsToUninit (spF + 0x3f9#64) 79) := by
    rw [split_uninit (spF + 0xd8#64) 0x318 88 0x370, show (spF + 0xd8#64) + 0x318#64 = spF + 0x3f0#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd], split_uninit (spF + 0x3f0#64) 8 80 88, show (spF + 0x3f0#64) + 8#64 = spF + 0x3f8#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd], split_uninit (spF + 0x3f8#64) 1 79 80, show (spF + 0x3f8#64) + 1#64 = spF + 0x3f9#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd]]
  sep_rw [Entails.of_eq h4f3_sp]; sep_rw [Entails.of_eq hsp_lo]; sep_rw [Entails.of_eq hd8_sp]
  dsimp only [PreKeySignalMessageOwn]; sym_open_inv as ⟨pad7Pm, hct_248, hpad7Pm⟩
  have hrepack_pm : (LibsignalBinary.Proofs.Protocol.DefsLayout.SignalMessageOwn m.Block a.ctPtr dqCt pm.message innerAddrs ∗ OptPreKeyIdAt (a.ctPtr + 0x78#64) dqCt pm.preKeyId ∗ RustBoxSliceOwn m.Block (a.ctPtr + 0x80#64) dqCt pm.serialized ∗ OptKyberPayloadOwn m.Block (a.ctPtr + 0x90#64) dqCt pm.kyberPayload ∗ PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗ IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey ∗ ptsToU32 (a.ctPtr + 0xe8#64) dqCt pm.registrationId ∗ ptsToU32 (a.ctPtr + 0xec#64) dqCt pm.signedPreKeyId ∗ ptsToU8 (a.ctPtr + 0xf0#64) dqCt pm.messageVersion ∗ ptsTo (a.ctPtr + 0xf1#64) dqCt pad7Pm) ⊢ PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs := by
    unfold PreKeySignalMessageOwn; refine Entails.trans ?_ (sepExists_intro _ pad7Pm); rw [pure_eq_emp ⟨hct_248, hpad7Pm⟩, emp_sepConj]; exact Entails.rfl
  refine reaches_pers_extract (vt_slot_get_spk hctx) (hk := ?_)
  refine reaches_with_fut_vt hs.vt_get_spk (hk := ?_); dsimp only
  refine reaches_with_mdpSub mdpWin0ec0Atom 0x0ec0 0 hpl hctx mdpWin0ec0Atom_ok rfl (by sep_frame; exact Entails.rfl) fun [_] hcode hven => ?_
  have _ := hcode; have hva4 := hven mdpWin0ec0Atom.id 0xa4; have hvc4 := hven mdpWin0ec0Atom.id 0xc4; have hv104 := hven mdpWin0ec0Atom.id 0x104; have hv118 := hven mdpWin0ec0Atom.id 0x118; have hv130 := hven mdpWin0ec0Atom.id 0x130
  have _ := hva4; have _ := hvc4; have _ := hv104; have _ := hv118; have _ := hv130
  rw [regs_eq_of_fields rb { rb with sp := spF, x8 := a.ctPtr, x19 := a.futPtr, x20 := a.pollSretPtr, x22 := a.signedPreKeyStorePtr, x24 := pl.atomAddr signedPreKeyStoreVtAtom.id, x25 := a.futPtr + 0x4f2#64, x27 := a.futPtr + 0x398#64, x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 } (hsp := hsp) (h8 := hx8) (h19 := hx19) (h20 := hx20) (h22 := hx22) (h24 := hx24) (h25 := hx25) (h27 := hx27) (h28 := hx28) (h29 := hx29)]
  sym_steps to 0x0c; sym_step; sym_bind_regs rCallSpk
  have hsimdCS : SimdV10To15Eq rb0 rCallSpk := simdV10To15Eq_upd hsimd
  refine reaches_blr_call (rb := rCallSpk) (cap := rem) (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin0ec0Atom.id 0x0ec0).atomAddr mdpWin0ec0Atom.id + 0x10#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _) (hs.get_spk_ok a.signedPreKeyStorePtr pm.signedPreKeyId pa sa)) hspF_al rfl (by dsimp [getSignedPreKeySpec, boxed16IdTraitSpec]; omega)
    (by rw [show rCallSpk.sp = spF from rfl]; dsimp only [getSignedPreKeySpec, boxed16IdTraitSpec]; rw [pure_eq_emp ⟨rfl, by simp [rCallSpk], by omega, by omega⟩, emp_sepConj]; sep_frame; try exact Entails.rfl) fun rS1 hcsS1 => ?_
  rw [show rCallSpk.sp = spF from rfl]; dsimp only [getSignedPreKeySpec, boxed16IdTraitSpec]; sym_open_inv as ⟨hvt_s1⟩
  have hsimdS1 : SimdV10To15Eq rb0 rS1 := simdV10To15Eq_step hsimdCS hcsS1
  rw [regs_eq_of_fields rS1 { rS1 with sp := spF, x1 := pl.atomAddr getSignedPreKeyFutVtAtom.id, x19 := a.futPtr, x20 := a.pollSretPtr, x27 := a.futPtr + 0x398#64, x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 } (hsp := hcsS1.sp_eq) (h1 := hvt_s1) (h19 := hcsS1.x19_eq) (h20 := hcsS1.x20_eq) (h27 := hcsS1.x27_eq) (h28 := hcsS1.x28_eq) (h29 := hcsS1.x29_eq)]
  sym_steps to 0x30; sym_step; sym_bind_regs rPollSpk
  have hsimdPS : SimdV10To15Eq rb0 rPollSpk := simdV10To15Eq_upd hsimdS1
  refine reaches_blr_call (rb := rPollSpk) (cap := rem) (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin0ec0Atom.id 0x0ec0).atomAddr mdpWin0ec0Atom.id + 0x34#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _) (hs.poll_get_spk_ok (spF + 0x3f0#64) rS1.x0 a.signedPreKeyStorePtr pm.signedPreKeyId dqSpk dqFs entries chSpk (pa - mallocPhysCost 16) (sa - mallocSlotsCost 16))) hspF_al rfl (by dsimp [getSignedPreKeyPollSpec]; omega)
    (by rw [show rPollSpk.sp = spF from rfl]; dsimp only [getSignedPreKeyPollSpec]; rw [pure_eq_emp ⟨rfl, rfl, h3f0_al, h3f0_88, hv_spk, hb_spk, by omega, by omega⟩, emp_sepConj]; sep_frame; try exact Entails.rfl) fun rS2 hcsS2 => ?_
  rw [show rPollSpk.sp = spF from rfl]; dsimp only [getSignedPreKeyPollSpec]; sym_open_inv as ⟨paS, saS, hpaS, hsaS⟩
  have hsimdS2 : SimdV10To15Eq rb0 rS2 := simdV10To15Eq_step hsimdPS hcsS2
  refine reaches_bupd_sub (boxedFut16Id_to_raw m.Block rS1.x0 a.signedPreKeyStorePtr pm.signedPreKeyId 1#8) (by sep_frame; exact Entails.rfl) ?_
  dsimp only [BoxedFutRawOwn]; sym_open_inv as ⟨hfut_ne, _, _⟩
  rw [regs_eq_of_fields rS2 { rS2 with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := a.futPtr + 0x390#64, x25 := a.cxPtr, x26 := spF + 0x380#64, x27 := a.futPtr + 0x398#64, x29 := rb0.sp - 0x60#64 } (hsp := hcsS2.sp_eq) (h19 := hcsS2.x19_eq) (h20 := hcsS2.x20_eq) (h21 := hcsS2.x21_eq) (h25 := hcsS2.x25_eq) (h26 := hcsS2.x26_eq) (h27 := hcsS2.x27_eq) (h29 := hcsS2.x29_eq)]
  refine reaches_forget_u64 (spF + 0x90#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x88#64) 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xb0#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0xb8#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xb0#64) 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  cases hspk : evalGetSignedPreKey entries chSpk pm.signedPreKeyId with
  | none =>
    dsimp only [PollReadySignedPreKeyResultOwn]
    sym_open_inv as ⟨tail32, _, hl32⟩
    refine reaches_apply_sub (relocHead_speAny m.Block ((spF + 0x3f0#64) + 8#64) a.pollSretPtr hsret_48) (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨wSpe, bs40, hwSpe, hl40⟩
    have h40_sp := split_tail40_words5 (((spF + 0x3f0#64) + 8#64) + 8#64) hl40
    have ht32_sp := split_ptsTo_word64 ((spF + 0x3f0#64) + 56#64) (bs := tail32) (n := 24) hl32
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h40_sp ht32_sp
    sep_rw [Entails.of_eq h40_sp]; sep_rw [Entails.of_eq ht32_sp]
    sym_steps to 0x88; sym_bind_regs rPreD; have hsimdPD : SimdV10To15Eq rb0 rPreD := simdV10To15Eq_upd hsimdS2
    refine reaches_step_sub ctx mdpWin0ec0Atom 0x0ec0 rPreD spF rem
      (pcEnd := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin0ec0Atom.id 0x0ec0).atomAddr mdpWin0ec0Atom.id + 0x94#64)
      (by sep_frame; exact Entails.rfl)
      (fun [_] => by
        sym_branch hdz
        · sym_pack_post
        · sym_steps to 0x90; sym_step; sym_bind_regs rCD
          refine reaches_blr_call (rb := rCD) (cap := rem) (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin0ec0Atom.id 0x0ec0).atomAddr mdpWin0ec0Atom.id + 0x94#64) (AbiCallOk.mono_ctx (sepConj_elim_right _ _) hs.fut_drop_noop_ok) hspF_al rfl (by dsimp [noopRetSpec]; omega) (by rw [show rCD.sp = spF from rfl]; dsimp only [noopRetSpec]; sep_frame; exact Entails.rfl) fun rD1 _ => ?_
          rw [show rCD.sp = spF from rfl]; dsimp only [noopRetSpec]; sym_pack_post)
      fun rD hcsD => ?_
    have hsimdD : SimdV10To15Eq rb0 rD := simdV10To15Eq_step hsimdPD hcsD
    rw [regs_eq_of_fields rD { rD with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := rS1.x0, x22 := wSpe, x23 := word64OfBytesLE bs40 0, x24 := pl.atomAddr getSignedPreKeyFutVtAtom.id, x25 := a.cxPtr, x26 := spF + 0x380#64, x27 := word64OfBytesLE (bs40.drop 24) 0, x28 := vecNoneNicheWord } (hsp := hcsD.sp_eq) (h19 := hcsD.x19_eq) (h20 := hcsD.x20_eq) (h21 := hcsD.x21_eq) (h22 := hcsD.x22_eq) (h23 := hcsD.x23_eq) (h24 := hcsD.x24_eq) (h25 := hcsD.x25_eq) (h26 := hcsD.x26_eq) (h27 := hcsD.x27_eq) (h28 := hcsD.x28_eq)]
    have hfree_rem : m.freeStackNeed ≤ rem := by omega
    sym_steps; sym_call (liftMdpSymOk mdpWin0ec0Atom 0x0ec0 (dealloc_no_refund_in_hrm_ctx m rS1.x0 16 paS saS hpl hrt_ctx hm))
    sym_bind_regs rF; have hcsF := ‹CalleeSavedPreserved _ _›; have hsimdF : SimdV10To15Eq rb0 rF := simdV10To15Eq_upd (simdV10To15Eq_step hsimdD hcsF)
    sym_steps; sym_bind_regs rB0; exit_mdp2b_to ctx 0x1308#64
    sep_rw [Entails.of_eq h40_sp.symm]; sep_rw [Entails.of_eq ht32_sp.symm]
    sep_rw [Entails.of_eq (RatchetClone0.ptsToU64_pair_eq (spF + 0x88#64) (word64OfBytesLE (bs40.drop 8) 0) (a.futPtr + 0x398#64)).symm]
    sep_rw [Entails.of_eq (RatchetClone0.ptsToU64_pair_eq (spF + 0xb0#64) (word64OfBytesLE (bs40.drop 32) 0) (a.futPtr + 0x390#64)).symm]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_with_mdpSub mdpWin1308Atom 0x1308 0 hpl hctx mdpWin1308Atom_ok rfl (by sep_frame; exact Entails.rfl) fun [_] hcode2 _ => ?_
    have _ := hcode2; sym_steps; sym_bind_regs rE; have hsimdE : SimdV10To15Eq rb0 rE := simdV10To15Eq_upd (simdV10To15Eq_upd hsimdF)
    exit_mdp2b_to ctx 0x1600#64
    refine reaches_apply_sub hrepack_pm (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u8 (a.futPtr + 0x4f1#64) 0#8 (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u8 (a.futPtr + 0x4f2#64) 0#8 (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x488#64) 0x69 1 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0x4f8#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (a.futPtr + 0x500#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x4f3#64) 5 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x4f3#64) 13 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x4f3#64) 21 0x2d0 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x68#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0x88#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit spF 0x68 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit spF 0x70 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit spF 0x78 0x10 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit spF 0x88 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0xa8#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x98#64) 0x10 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0xb8#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0xc0#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0xc8#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xb8#64) 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xb8#64) 16 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x3f0#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0x3f8#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_ptsTo_len (spF + 0x400#64) (bs := bs40) 40 hl40 (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_ptsTo_len (spF + 0x428#64) (bs := tail32) 32 hl32 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xd8#64) 0x318 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x320 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x328 40 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x350 32 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x370 0x4f8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x868 7 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x86f 0x159 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x9c8 72 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0xa10 0x198 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine Reaches.mono_pre (by dsimp only [MdpPpiFutErrOwn, MdpPpiStackErrOwn, PollReadyVecResultOwn, spF]; refine Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_elim_left _ _))
      (mdp_ppi_err_at_1600 (rb := rE) (w0 := wSpe) (tail40 := bs40) (prev := []) (curr := curr') m a hpl hctx hlog ha hsp0 hf_le (by omega) hwSpe hl40 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hsimdE (hcont_err (Or.inl hspk) paS saS wSpe bs40 · (by omega) (by omega) hl40))
  | some spkRec =>
    dsimp only [PollReadySignedPreKeyResultOwn, SignedPreKeyRecordStructureOwn]
    sym_open_inv as ⟨pad4Spk, _, hl4Spk⟩
    refine reaches_apply_sub (unpack_vecU8_full m.Block (spF + 0x3f0#64) spkRec.publicKey) (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨capPub, pubPtr, hpub_le, hcapPub63, hpub_ne, hpub_bnd⟩
    refine reaches_apply_sub (unpack_vecU8_full m.Block ((spF + 0x3f0#64) + 24#64) spkRec.privateKey) (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨capPriv, privPtr, hpriv_le, hcapPriv63, hpriv_ne, hpriv_bnd⟩
    refine reaches_apply_sub (unpack_vecU8_full m.Block ((spF + 0x3f0#64) + 48#64) spkRec.signature) (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨capSig, sigPtr, hsig_le, hcapSig63, hsig_ne, hsig_bnd⟩
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have ⟨hnot2, hnot1⟩ := cap64_not_niche hcapPub63
    sym_steps; sym_branch hbr2; swap
    · exact False.elim (neg2_add2_ne_zero hnot2 (by simpa using hbr2))
    · sym_steps to 0x88; sym_bind_regs rPreD; have hsimdPD : SimdV10To15Eq rb0 rPreD := simdV10To15Eq_upd hsimdS2
      refine reaches_step_sub ctx mdpWin0ec0Atom 0x0ec0 rPreD spF rem
        (pcEnd := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin0ec0Atom.id 0x0ec0).atomAddr mdpWin0ec0Atom.id + 0x94#64)
        (by sep_frame; exact Entails.rfl)
        (fun [_] => by
          sym_branch hdz
          · sym_pack_post
          · sym_steps to 0x90; sym_step; sym_bind_regs rCD
            refine reaches_blr_call (rb := rCD) (cap := rem) (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin0ec0Atom.id 0x0ec0).atomAddr mdpWin0ec0Atom.id + 0x94#64) (AbiCallOk.mono_ctx (sepConj_elim_right _ _) hs.fut_drop_noop_ok) hspF_al rfl (by dsimp [noopRetSpec]; omega) (by rw [show rCD.sp = spF from rfl]; dsimp only [noopRetSpec]; sep_frame; exact Entails.rfl) fun rD1 _ => ?_
            rw [show rCD.sp = spF from rfl]; dsimp only [noopRetSpec]; sym_pack_post)
        fun rD hcsD => ?_
      have hsimdD : SimdV10To15Eq rb0 rD := simdV10To15Eq_step hsimdPD hcsD
      rw [regs_eq_of_fields rD { rD with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := rS1.x0, x22 := pubPtr, x23 := BitVec.ofNat 64 spkRec.publicKey.length, x24 := pl.atomAddr getSignedPreKeyFutVtAtom.id, x25 := a.cxPtr, x26 := spF + 0x380#64, x27 := BitVec.ofNat 64 spkRec.privateKey.length, x28 := BitVec.ofNat 64 capPub, x29 := rb0.sp - 0x60#64 } (hsp := hcsD.sp_eq) (h19 := hcsD.x19_eq) (h20 := hcsD.x20_eq) (h21 := hcsD.x21_eq) (h22 := hcsD.x22_eq) (h23 := hcsD.x23_eq) (h24 := hcsD.x24_eq) (h25 := hcsD.x25_eq) (h26 := hcsD.x26_eq) (h27 := hcsD.x27_eq) (h28 := hcsD.x28_eq) (h29 := hcsD.x29_eq)]
      have hfree_rem : m.freeStackNeed ≤ rem := by omega
      sym_steps; sym_call (liftMdpSymOk mdpWin0ec0Atom 0x0ec0 (dealloc_no_refund_in_hrm_ctx m rS1.x0 16 paS saS hpl hrt_ctx hm))
      sym_bind_regs rF; have hcsF := ‹CalleeSavedPreserved _ _›; have hsimdF : SimdV10To15Eq rb0 rF := simdV10To15Eq_upd (simdV10To15Eq_step hsimdD hcsF)
      sym_steps; sym_branch hbr1
      · exact False.elim (neg1_add1_ne_zero hnot1 (by simpa using hbr1))
      · have hpub63 : spkRec.publicKey.length < 2 ^ 63 := by omega
        have hpriv63 : spkRec.privateKey.length < 2 ^ 63 := by omega
        have hpub_lt : pubPtr.toNat + spkRec.publicKey.length ≤ 2 ^ 64 := by omega
        have hpriv_lt : privPtr.toNat + spkRec.privateKey.length ≤ 2 ^ 64 := by omega
        have haa0_72 : (spF + 2720#64).toNat + 72 ≤ 2 ^ 64 := by bv_omega
        have hst_serde : 304 ≤ rem := by omega
        sym_steps; sym_call (liftMdpSymOk mdpWin0ec0Atom 0x0ec0 (hp.curve_kp_serde_ok (spF + 2720#64) pubPtr privPtr .full .full spkRec.publicKey spkRec.privateKey))
        sym_bind_regs rKp; have hcsKp := ‹CalleeSavedPreserved _ _›; have hsimdKp : SimdV10To15Eq rb0 rKp := simdV10To15Eq_upd (simdV10To15Eq_step hsimdF hcsKp)
        refine reaches_forget_vec_to_opt m.Block pubPtr spkRec.publicKey capPub hpub_le hpub_bnd (by sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_vec_to_opt m.Block privPtr spkRec.privateKey capPriv hpriv_le hpriv_bnd (by sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_vec_to_opt m.Block sigPtr spkRec.signature capSig hsig_le hsig_bnd (by sep_frame; exact Entails.rfl) ?_
        sep_rw [Entails.of_eq (RatchetClone0.ptsToU64_pair_eq (spF + 0x88#64) (BitVec.ofNat 64 capPriv) (a.futPtr + 0x398#64)).symm]
        sep_rw [Entails.of_eq (RatchetClone0.ptsToU64_pair_eq (spF + 0xb0#64) (BitVec.ofNat 64 capSig) (a.futPtr + 0x390#64)).symm]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        refine reaches_forget_u64 (spF + 0x3f0#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0x3f8#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0x400#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0x408#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0x410#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0x418#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0x420#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0x428#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0x430#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0x438#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u32 (spF + 0x440#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_ptsTo_len (spF + 0x444#64) 4 hl4Spk (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit (spF + 0xd8#64) 0x318 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x320 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x328 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x330 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x338 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x340 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x348 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x350 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x358 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x360 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x368 4 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x36c 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
        refine reaches_apply_sub hrepack_pm (by sep_frame; exact Entails.rfl) ?_
        cases hdec : curveKeyPairDecode spkRec.publicKey spkRec.privateKey with
        | error err =>
          exit_mdp2b_to ctx 0x0f88#64
          exact Reaches.mono_pre (by dsimp only [ptsToU64, spF]; refine Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_elim_left _ _))
            (mdp_ppi_spk_err_0f88 (Frame := PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗ DirOwn m.Block a.signedPreKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗ openatCap ∗ fsEntries dqFs entries ∗ Frame) (r := rKp) (futSpk := rS1.x0) (vtSpk := pl.atomAddr getSignedPreKeyFutVtAtom.id) m a hpl hctx hrt_ctx hm hlog ha hsp0 hf_le (by omega) hcapPub63 hcapPriv63 hcapSig63 hpub_ne hpriv_ne hsig_ne rfl rfl rfl rfl rfl rfl rfl hsimdKp
              (fun w0 t40 rErr ht40 => hcont_err (Or.inr (Or.inl ⟨spkRec, err, hspk, hdec⟩)) paS saS w0 t40 rErr (by omega) (by omega) ht40))
        | ok ourSpkKp =>
          dsimp only [CurveKeyPairSerdeResultOwn]; sym_open_inv as ⟨pad7K, hkp72, hl7K⟩
          sep_rw [Entails.of_eq h398_sp]; sep_rw [Entails.of_eq hd8_re]
          sym_steps; sym_bind_regs rTo3c; exit_mdp2b_to ctx 0x133c#64
          have hrepack_kp : (ptsToU8 (spF + 2720#64) .full 0#8 ∗ KeyPairAt ((spF + 2720#64) + 1#64) .full ourSpkKp ∗ ptsTo ((spF + 2720#64) + 65#64) .full pad7K) ⊢ CurveKeyPairSerdeResultOwn m.Block (spF + 2720#64) .full (.ok ourSpkKp) := by
            unfold CurveKeyPairSerdeResultOwn; refine Entails.trans ?_ (sepExists_intro _ pad7K); rw [pure_eq_emp ⟨hkp72, hl7K⟩, emp_sepConj]; exact Entails.rfl
          refine reaches_apply_sub hrepack_kp (by dsimp only [ptsToU8]; sep_frame; exact Entails.rfl) ?_
          exact Reaches.mono_pre (by dsimp only [ptsToU64, spF]; refine Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_elim_left _ _))
            (mdp_ppi_spk_ok_133c (Frame := DirOwn m.Block a.signedPreKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗ openatCap ∗ fsEntries dqFs entries ∗ Frame) (r := rTo3c) (futSpk := rS1.x0) (vtSpk := pl.atomAddr getSignedPreKeyFutVtAtom.id) m a hpl hctx hrt_ctx hm hrt hlog hs ha hsp0 hf_le (by omega) (by omega) (by omega) hcapPub63 hcapPriv63 hcapSig63 hpub_ne hpriv_ne hsig_ne rfl rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsimdKp)
              (fun hkp_opt paE saE w0 t40 rErr hpE hsE ht40 => hcont_err (Or.inr (Or.inr ⟨spkRec, ourSpkKp, hspk, hdec, hkp_opt⟩)) paE saE w0 t40 rErr (by omega) (by omega) ht40)
              (fun kp kpkFut pa4 sa4 wB0' wD0' rKpk hkp_opt hp4 hs4 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 => Reaches.mono_pre (by sep_perm) (hok spkRec ourSpkKp kp kpkFut pa4 sa4 wB0' wD0' rKpk hspk hdec hkp_opt (by omega) (by omega) a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12)))

end LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2b
