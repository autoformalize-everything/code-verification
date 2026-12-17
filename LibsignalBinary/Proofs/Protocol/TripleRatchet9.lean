/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.TripleRatchet1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.TripleRatchet4 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionBuild1 -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import ProofLib.VDec
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionMutators1
import LibsignalBinary.Proofs.Protocol.SessionBuild3
import LibsignalBinary.Proofs.Protocol.SessionMerge2a
import LibsignalBinary.Proofs.Protocol.TripleRatchetV1Common
import GeneratedLean.VDec.OutgoingTripleRatchetFromSessDecomp

/-!
# `OutgoingTripleRatchet::from_session_state` VDec Proof (`Protocol.TripleRatchet9`, `P118`)

Verifies `P118` (`OutgoingTripleRatchet::from_session_state`) directly on its decompiled
`LowIR` (`GeneratedLean.VDec.OutgoingTripleRatchetFromSessDecomp`) via `ProofLib.VDec`,
exposing `otr_from_session_state_of_exact_remote_ik_atom_ok`, `otr_from_session_state_atom_ok`,
`otr_from_session_state_sym_ok`, and `otr_from_session_state_of_remote_ik_spec_sym_ok` for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Protocol.TripleRatchet9

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk SepProp SepPersistent Entails
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  sepExists_intro emp_sepConj sepConj_emp sepConj_mono_left
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Common (clampScalarBytes)
open CryptoGames.LibsignalSession (PublicKey SenderChain InvalidSessionReason SignalProtocolError)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  maxLogLevelFilterSym ProtocolPlacementCore ProtocolCoreCtx ProtocolAllocDropCtx
  ProtocolSessionCoreCtx ProtocolMergedRoCtx
)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (ProtocolRatchetCoreCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord speTagBaseWord isSpeCopyTag RustVecU8Own
  VecProtoMessageKeyOwn OptProtoChainKeyOwn ProtoChainOwn OptProtoChainOwn
  VecProtoChainOwn OptPendingPreKeyOwn OptPendingKyberOwn
  ProtoSessionData SessionStructureOwn PublicKeyAt PrivateKeyAt KeyPairAt
  IdentityKeyAt ChainKeyAt OutgoingTripleRatchetOwn OutgoingTripleRatchetResultOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (decodeIdentityKey sessionStateRemoteIkSpec)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  curveKeyPairDecode CurvePubKeyResultOwn
  publicKeyDeserializeSpec public_key_deserialize_sym_ok public_key_try_from_sym_ok
)
open LibsignalBinary.Proofs.Protocol.DropGlue (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp ofNat64_add_one_ne_zero pack_rustVecU8Src)
open LibsignalBinary.Proofs.Protocol.SessionMutators1 (dealloc_no_refund_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (ofNat64_eq_zero_iff)
open LibsignalBinary.Proofs.Protocol.SessionBuild1 (
  sessionStateRemoteIkSym trunc32_zext64 dropGlueSpeCopySpec drop_glue_spe_copy_le27_atom_ok
)
open LibsignalBinary.Proofs.Protocol.SessionBuild3 (session_state_remote_ik_exact_sym_ok)
open LibsignalBinary.Proofs.Protocol.TripleRatchet1 (otrFromSessionStateAtom otrFromSessionStateSym)
open LibsignalBinary.Proofs.Protocol.TripleRatchet4 (
  protoSenderChainDecode protoChainKeyDecode protoSessionVersion protoRemoteIkDecode
  RemoteIkExactResultOwn sessionStateRemoteIkExactSpec
  otrExtract otrSessionAfter otrFromPhysNeed otrFromSlotsNeed otrFromStackNeed
  otrFromSessionStateSpec cst16_off120_extract cst16_off120_le128 pack_otr_err20
  keyToBytes32_bytesToKey32
)
open LibsignalBinary.Proofs.Protocol.TripleRatchetV1Common (
  b7 w16 w32 w64 le32_eq ab0_off_bound_of
  clamp_lo_b clamp_hi_b pack_loc7_14 le16_pack_loc45_direct trunc8_lsr48_loc6_direct
  trunc16_lsr40_w64 trunc8_lsr16_lsr40_w64 trunc32_w64_eq trunc8_lsr32_w64
  trunc32_pack_lo trunc32_pack_hi trunc8_zext32 trunc16_zext32 trunc8_zext64_ver
  list_eq_ofFn_32 clampScalarBytes_ofFn list_eq_len7
  ptsTo_split_n ptsToU64_split_u32 ptsTo_split_u64_b8 ptsTo_split_7b_lo ptsTo_split_7b_hi
  ptsTo_split_rk ptsTo_split_sk_otr ptsTo_split_loc_in ptsTo_split_loc_out
  ptsTo_split_rem ptsTo_split_ck_out ptsTo_reslice_ck11 ptsTo_reslice_b24
  ptsTo_join_u64_tail ptsTo_join_u64_3 ptsTo_join_pair64_pad24 ptsTo_join_b36_pl40
  ptsTo_join_spe40 ptsTo_join_off
  PqVecOk PqTail open_vec_at vec_slice_open vec_slice_close vec_open_close pack_empty_vec_u8 rustVecU8Own_len_lt
  pack_opt_sc_none pack_opt_sc_some pack_opt_ck_none pack_opt_ck_some
  curvePubKeyResultOwn_forget_err wpOps_forget_vec_data
  wpOps_call_dealloc_gen wpOps_call_deser_gen wpOps_call_remik_gen wpOps_call_drop_spe_gen
  abiCallOk_absorb_pers remote_ik_spec_lift_exact packArgsSret_1_some
)
open LibsignalBinary.Generated.Protocol (
  cst16_off120Atom cst16_off120AtomId lanon_c518ed943afc4d1f65a73b0e5cb56628_310Atom
)
open VDec.IR (AllocaId AllocaBaseBoundsMod16Ok CalleeEnv IRReaches allocasUninit)
open VDec.Lift (
  abiCallSpec abiCallSpecSret abiCallPostSret
  calleeEnvOfList calleeAbiEnv_ofList calleeEntryOk_abi calleeEntryOk_abi_atom
  calleeEntryOk_abi_sret calleeEntryOk_data
  liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds_mod16
)
open GeneratedLean.VDec.OutgoingTripleRatchetFromSessDecomp (
  outgoingTripleRatchetFromSessMachCFG outgoingTripleRatchetFromSessHints
  outgoingTripleRatchetFromSessIR outgoingTripleRatchetFromSess_decompiled
  outgoingTripleRatchetFromSess_all64
)

/-! ## 1. `CalleeEnv`, Session Framing, & Alloca Bounds -/

private def otrCallees {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (statePtr : BitVec 64) (sd : ProtoSessionData) : CalleeEnv :=
  calleeEnvOfList pl outgoingTripleRatchetFromSessMachCFG.symSigs [
    fun s => ∃ ptr req pa sa, s = abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed),
    fun s => ∃ remSret,
      s = abiCallSpecSret 1 0 (sessionStateRemoteIkExactSpec pl m.Block remSret statePtr .full (otrSessionAfter sd) 176),
    fun s => ∃ sretPtr slicePtr dqSlice bs, s = abiCallSpecSret 2 0 (publicKeyDeserializeSpec sretPtr slicePtr dqSlice bs),
    fun s => ∃ sretPtr slicePtr dqSlice bs, s = abiCallSpecSret 2 0 (publicKeyDeserializeSpec sretPtr slicePtr dqSlice bs),
    fun s => ∃ selfPtr tag payload40, s = abiCallSpec 1 1 (dropGlueSpeCopySpec selfPtr tag payload40),
    fun _ => False, fun _ => False, fun _ => False, fun _ => False,
    fun _ => False, fun _ => False, fun _ => False, fun _ => False, fun _ => False
  ]

private abbrev otrTailPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr statePtr : BitVec 64) (sd : ProtoSessionData)
    (pa sa pn sln sn : Nat) : List VDec.IR.Val → SepProp :=
  abiCallPostSret
    ((otrFromSessionStateSpec m.Heap m.Block otrExtract otrSessionAfter
        sretPtr statePtr sd pa sa pn sln sn).frame
      (ptsTo (pl.atomAddr cst16_off120AtomId) .discarded cst16_off120Atom.bytes))
    [.i64 sretPtr, .i64 statePtr] 0

private abbrev otrPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64)
    (sretPtr statePtr : BitVec 64) (sd : ProtoSessionData)
    (pa sa pn sln sn : Nat) : List VDec.IR.Val → SepProp := fun rv =>
  otrTailPost m sretPtr statePtr sd pa sa pn sln sn rv ∗
  allocasUninit ab outgoingTripleRatchetFromSessIR.allocas 0

private abbrev OtrHab (ab : AllocaId → BitVec 64) : Prop :=
  AllocaBaseBoundsMod16Ok outgoingTripleRatchetFromSessIR.allocas
    outgoingTripleRatchetFromSessHints.layout.allocaOffs ab

private theorem ab0_off_bound {ab : AllocaId → BitVec 64} (hab : OtrHab ab) {off len : Nat}
    (hle : off + len ≤ 196) : (ab 0 + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 :=
  ab0_off_bound_of (Nat.le_trans (hab.toBoundsOk 0 196 rfl).2 (by decide)) hle

private theorem ab0_140_align8 {ab : AllocaId → BitVec 64} (hab : OtrHab ab) :
    (ab 0 + 140#64).toNat % 8 = 0 := by
  have h196 : (ab 0).toNat + 196 ≤ 2 ^ 64 := Nat.le_trans (hab.toBoundsOk 0 196 rfl).2 (by decide)
  have hm16 : (ab 0).toNat % 16 = 92 % 16 := hab.toMod16Ok.mod16 (i := 0) (off := 92) rfl
  rw [BitVec.toNat_add, show (140#64 : BitVec 64).toNat = 140 from rfl,
      Nat.mod_eq_of_lt (a := (ab 0).toNat + 140) (by omega)]; omega

private theorem otr_allocas_uninit_eq (ab : AllocaId → BitVec 64) :
    allocasUninit ab outgoingTripleRatchetFromSessIR.allocas 0 = ptsToUninit (ab 0) 196 := by
  simp [outgoingTripleRatchetFromSessIR, allocasUninit, sepConj_emp]

private theorem otr_symAddr_8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (statePtr : BitVec 64) (sd : ProtoSessionData) :
    (otrCallees m statePtr sd).symAddr 8 = pl.atomAddr cst16_off120AtomId := by
  simp [otrCallees, calleeEnvOfList, VDec.Lift.symAddrOfSigs, outgoingTripleRatchetFromSessMachCFG]

private def OtrSessRest (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (sd : ProtoSessionData) : SepProp :=
  RustVecU8Own block ptr .full sd.localIdentityPublic ∗
  RustVecU8Own block (ptr + 0x18#64) .full sd.remoteIdentityPublic ∗
  RustVecU8Own block (ptr + 0x30#64) .full sd.rootKey ∗
  VecProtoChainOwn block (ptr + 0x48#64) .full sd.receiverChains ∗
  RustVecU8Own block (ptr + 0x60#64) .full sd.aliceBaseKey ∗
  OptPendingPreKeyOwn block (ptr + 0xf8#64) .full sd.pendingPreKey ∗
  OptPendingKyberOwn block (ptr + 0x128#64) .full sd.pendingKyberPreKey ∗
  ptsToU32 (ptr + 0x14c#64) .full sd.previousCounter ∗
  ptsToU32 (ptr + 0x150#64) .full sd.remoteRegistrationId ∗
  ptsToU32 (ptr + 0x154#64) .full sd.localRegistrationId

private theorem session_otr_open (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (sd : ProtoSessionData) :
    SessionStructureOwn block ptr .full sd ⊢
      ⌜ptr.toNat + 344 ≤ 2 ^ 64⌝ ∗ RustVecU8Own block (ptr + 0x78#64) .full sd.pqRatchetState ∗
      OptProtoChainOwn block (ptr + 0x90#64) .full sd.senderChain ∗
      ptsToU32 (ptr + 0x148#64) .full sd.sessionVersion ∗ OtrSessRest block ptr sd := by
  dsimp only [SessionStructureOwn, OtrSessRest]; sep_perm

private theorem session_otr_close (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (sd : ProtoSessionData) (pq' : List (BitVec 8)) (hsd344 : ptr.toNat + 344 ≤ 2 ^ 64) :
    (RustVecU8Own block (ptr + 0x78#64) .full pq' ∗ OptProtoChainOwn block (ptr + 0x90#64) .full sd.senderChain ∗
      ptsToU32 (ptr + 0x148#64) .full sd.sessionVersion ∗ OtrSessRest block ptr sd) ⊢
    SessionStructureOwn block ptr .full { sd with pqRatchetState := pq' } := by
  dsimp only [SessionStructureOwn, OtrSessRest]; rw [pure_eq_emp hsd344, emp_sepConj]; sep_perm

private theorem otr_pack_ok_result (block : BitVec 64 → Nat → SepProp)
    (sretPtr pqBuf : BitVec 64) (sd : ProtoSessionData)
    (ch : DefsLayout.ProtoChainData) (srPk locPk : PublicKey)
    (remIk : CryptoGames.LibsignalSession.IdentityKey) (ckData : DefsLayout.ProtoChainKeyData)
    (pqCap : Nat) (pad7_out : List (BitVec 8))
    (hsret200 : sretPtr.toNat + 200 ≤ 2 ^ 64) (hpq : PqVecOk pqCap pqBuf sd.pqRatchetState)
    (hsk32 : ch.senderRatchetKeyPrivate.length = 32) (hpad7 : pad7_out.length = 7) :
    (ptsToU64 sretPtr .full (BitVec.ofNat 64 pqCap) ∗ ptsToU64 (sretPtr + 8#64) .full pqBuf ∗
      ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 sd.pqRatchetState.length) ∗
      PqTail block pqCap pqBuf sd.pqRatchetState ∗
      ptsTo (sretPtr + 24#64) .full srPk.bytes.toList ∗
      ptsTo (sretPtr + 56#64) .full (clampScalarBytes ch.senderRatchetKeyPrivate) ∗
      ptsTo (sretPtr + 88#64) .full locPk.bytes.toList ∗
      ptsTo (sretPtr + 120#64) .full remIk.publicKey.bytes.toList ∗
      ptsTo (sretPtr + 152#64) .full (CryptoGames.HMAC.keyToBytes32 (CryptoGames.HKDF.bytesToKey32 ckData.key)) ∗
      ptsToU32 (sretPtr + 184#64) .full ckData.index ∗ ptsToU32 (sretPtr + 188#64) .full sd.previousCounter ∗
      ptsToU8 (sretPtr + 192#64) .full (BitVec.ofNat 8 (protoSessionVersion sd).toNat) ∗
      ptsTo (sretPtr + 193#64) .full pad7_out) ⊢
    OutgoingTripleRatchetResultOwn block sretPtr .full
      (.ok ⟨⟨srPk, ⟨⟨clampScalarBytes ch.senderRatchetKeyPrivate, by simp [clampScalarBytes, hsk32]⟩⟩⟩,
        ⟨CryptoGames.HKDF.bytesToKey32 ckData.key, ckData.index⟩,
        sd.previousCounter, sd.pqRatchetState, BitVec.ofNat 8 (protoSessionVersion sd).toNat, ⟨locPk⟩, remIk⟩) := by
  have hpack_pq := pack_rustVecU8Src (block := block) (ptr := sretPtr)
    (bufPtr := pqBuf) (dq := .full) (cap := pqCap) (bs := sd.pqRatchetState) ⟨by omega, hpq⟩
  simp only [↓reduceIte] at hpack_pq
  dsimp only [OutgoingTripleRatchetResultOwn, OutgoingTripleRatchetOwn,
    KeyPairAt, IdentityKeyAt, PublicKeyAt, PrivateKeyAt, ChainKeyAt, PqTail]
  refine Entails.trans ?_ (sepExists_intro _ pad7_out)
  rw [pure_eq_emp ⟨hsret200, hpad7⟩,
      pure_eq_emp (show (sretPtr + 0x18#64).toNat + 64 ≤ 2 ^ 64 by bv_omega),
      pure_eq_emp (show (sretPtr + 0x18#64).toNat + 32 ≤ 2 ^ 64 by bv_omega),
      pure_eq_emp (show (sretPtr + 0x18#64 + 32#64).toNat + 32 ≤ 2 ^ 64 by bv_omega),
      pure_eq_emp (show (sretPtr + 0x58#64).toNat + 32 ≤ 2 ^ 64 by bv_omega),
      pure_eq_emp (show (sretPtr + 0x78#64).toNat + 32 ≤ 2 ^ 64 by bv_omega),
      pure_eq_emp (show (sretPtr + 0x98#64).toNat + 36 ≤ 2 ^ 64 by bv_omega)]
  simp only [emp_sepConj, BitVec.add_assoc, BitVec.reduceAdd, List.Vector.toList]
  sep_rw [hpack_pq]; sep_perm

private def OtrAb0KeyFrame (ab0 pqBuf : BitVec 64) (pqCap : Nat)
    (sd : ProtoSessionData) (ckData : DefsLayout.ProtoChainKeyData) (sr sk ck : Fin 32 → BitVec 8) : SepProp :=
  ptsToU64 ab0 .full
    (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (w32 ck 0))) |||
      BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (protoSessionVersion sd))) <<< 32) ∗
  ptsToU32 (ab0 + 8#64) .full (BitVec.truncate 32 (BitVec.zeroExtend 64 ckData.index)) ∗
  ptsToU64 (ab0 + 12#64) .full (w64 ck 15) ∗ ptsToU64 (ab0 + 20#64) .full pqBuf ∗
  ptsToU64 (ab0 + 28#64) .full (BitVec.ofNat 64 pqCap) ∗ ptsToU32 (ab0 + 36#64) .full (w32 sk 1) ∗
  AtomSep.ptsToU16 (ab0 + 40#64) .full (BitVec.truncate 16 (BitVec.zeroExtend 32 (w16 sk 5))) ∗
  ptsToUninit (ab0 + 42#64) 2 ∗ ptsToU64 (ab0 + 44#64) .full (w64 sr 23) ∗
  ptsToU8 (ab0 + 52#64) .full (BitVec.truncate 8 (BitVec.zeroExtend 32 (BitVec.truncate 8 (BitVec.zeroExtend 32 (sr 31))))) ∗
  ptsToUninit (ab0 + 53#64) 7 ∗ ptsTo (ab0 + 60#64) .full (b7 sr) ∗ ptsToUninit (ab0 + 67#64) 1 ∗
  ptsToU64 (ab0 + 124#64) .full (w64 ck 23) ∗
  ptsToU8 (ab0 + 132#64) .full (BitVec.truncate 8 (BitVec.zeroExtend 32 (ck 31))) ∗ ptsToUninit (ab0 + 133#64) 7

private abbrev OtrAb0MidUninit (ab0 : BitVec 64) : SepProp :=
  ptsToUninit (ab0 + 68#64) 8 ∗ ptsToUninit (ab0 + 76#64) 1 ∗ ptsToUninit (ab0 + 77#64) 7 ∗
  ptsToUninit (ab0 + 84#64) 4 ∗ ptsToUninit (ab0 + 88#64) 2 ∗ ptsToUninit (ab0 + 90#64) 2 ∗
  ptsToUninit (ab0 + 92#64) 4 ∗ ptsToUninit (ab0 + 96#64) 4 ∗
  ptsToUninit (ab0 + 100#64) 8 ∗ ptsToUninit (ab0 + 108#64) 1 ∗ ptsToUninit (ab0 + 109#64) 1 ∗
  ptsToUninit (ab0 + 110#64) 6 ∗ ptsToUninit (ab0 + 116#64) 4 ∗ ptsToUninit (ab0 + 120#64) 2 ∗
  ptsToUninit (ab0 + 122#64) 2

private abbrev cst120 (pl : LinkPlacement) : SepProp :=
  ptsTo (pl.atomAddr cst16_off120AtomId) .discarded cst16_off120Atom.bytes

private abbrev otrReach {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64) (sretPtr statePtr : BitVec 64)
    (sd : ProtoSessionData) (pa sa pn sln sn : Nat) (bid : Nat) (args : List VDec.IR.Val) (P : SepProp) : Prop :=
  IRReaches outgoingTripleRatchetFromSessIR (otrCallees m statePtr sd) ab
    (otrPost m ab sretPtr statePtr sd pa sa pn sln sn) bid args P
    (tailPost := otrTailPost m sretPtr statePtr sd pa sa pn sln sn)

private abbrev otrPostPq {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr statePtr : BitVec 64) (sd : ProtoSessionData)
    (pa sa pqCap : Nat) (pqBuf : BitVec 64) : SepProp :=
  ptsToUninit sretPtr 200 ∗ PqTail m.Block pqCap pqBuf sd.pqRatchetState ∗
  SessionStructureOwn m.Block statePtr .full { sd with pqRatchetState := [] } ∗ m.Heap pa sa ∗ cst120 pl

/-! ## 2. Factored `LowIR` Stage Proofs -/

section OtrProofs
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {m : MallocngIface onExit pl} {ab : AllocaId → BitVec 64}
  {sretPtr statePtr : BitVec 64} {sd : ProtoSessionData} {pa sa pn sln sn : Nat}

local notation "OR" => otrReach m ab sretPtr statePtr sd pa sa pn sln sn
local notation "OPP" => otrPostPq m sretPtr statePtr sd pa sa

private theorem otr_cst120_eq :
    cst120 pl = ptsTo ((otrCallees m statePtr sd).symAddr 8) .discarded cst16_off120Atom.bytes := by
  dsimp only [cst120]; rw [otr_symAddr_8]

private theorem otr_ret_12 (P : SepProp)
    (hp : P ⊢ OutgoingTripleRatchetResultOwn m.Block sretPtr .full (otrExtract sd) ∗
      SessionStructureOwn m.Block statePtr .full (otrSessionAfter sd) ∗
      m.Heap pa sa ∗ cst120 pl ∗ ptsToUninit (ab 0) 196) : OR 12 [] P := by
  ir_enter; refine Entails.trans hp ?_
  dsimp only [otrPost, otrTailPost, abiCallPostSret, AtomSep.AbiSpec.frame, otrFromSessionStateSpec,
    outgoingTripleRatchetFromSessIR, allocasUninit, cst120]
  rw [sepConj_emp]
  refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_left _ (sepExists_intro (fun pa' => ∃ₛ sa', _) pa)))
  refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_left _ (sepExists_intro _ sa)))
  rw [pure_eq_emp ⟨Nat.sub_le _ _, Nat.sub_le _ _⟩, emp_sepConj]; sep_perm

private theorem otr_err_11 (r : InvalidSessionReason) (hsret200 : sretPtr.toNat + 200 ≤ 2 ^ 64)
    (hextr : otrExtract sd = .error (.invalidSessionStructure r)) (hafter : otrSessionAfter sd = sd)
    (payload40 : List (BitVec 8)) (hpl40 : payload40.length = 40) :
    OR 11 [.i64 sretPtr, .v128 (word128OfBytesLE cst16_off120Atom.bytes 0)]
      (ptsToUninit sretPtr 16 ∗ ptsTo (sretPtr + 0x10#64) .full payload40 ∗ ptsToUninit (sretPtr + 0x38#64) 144 ∗
        SessionStructureOwn m.Block statePtr .full sd ∗ m.Heap pa sa ∗ cst120 pl ∗ ptsToUninit (ab 0) 196) := by
  ir_enter; ir_materialize_uninit (sretPtr + 0x38#64), tail144, htail144; ir_steps; rw [cst16_off120_le128]
  ir_sep_apply (pack_otr_err20 (block := m.Block) (sretPtr := sretPtr)
    (payload40 := payload40) (tail144 := tail144) r hsret200 hpl40 htail144)
  exact otr_ret_12 _ (by rw [hextr, hafter]; sep_perm)

private theorem otr_err_10 (r : InvalidSessionReason) (w1 w2 : BitVec 64)
    (hsret200 : sretPtr.toNat + 200 ≤ 2 ^ 64)
    (hextr : otrExtract sd = .error (.invalidSessionStructure r)) (hafter : otrSessionAfter sd = sd) :
    OR 10 [.i64 sretPtr, .i64 w1, .i64 w2]
      (ptsToUninit sretPtr 200 ∗ SessionStructureOwn m.Block statePtr .full sd ∗
        m.Heap pa sa ∗ cst120 pl ∗ ptsToUninit (ab 0) 196) := by
  ir_enter; ir_alloca_split sretPtr, [16, 16, 24, 144]
  ir_materialize_uninit (sretPtr + 32#64), pad24, hpad24
  rw [otr_cst120_eq (m := m) (statePtr := statePtr) (sd := sd)]; ir_steps
  rw [← otr_cst120_eq (m := m) (statePtr := statePtr) (sd := sd)]
  have hj := ptsTo_join_pair64_pad24 (sretPtr + 0x10#64) w1 w2 pad24 hpad24
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hj; ir_sep_rw [hj]
  exact IRReaches.conseq (by sep_perm)
    (otr_err_11 r hsret200 hextr hafter (leBytes64 w1 ++ leBytes64 w2 ++ pad24) (by simp [hpad24]))

private theorem otr_err_15 (r : InvalidSessionReason) (w1 : BitVec 64)
    (hsret200 : sretPtr.toNat + 200 ≤ 2 ^ 64)
    (hextr : otrExtract sd = .error (.invalidSessionStructure r)) (hafter : otrSessionAfter sd = sd) :
    OR 15 [.i64 sretPtr, .i64 w1]
      (ptsToUninit sretPtr 200 ∗ SessionStructureOwn m.Block statePtr .full sd ∗
        m.Heap pa sa ∗ cst120 pl ∗ ptsToUninit (ab 0) 196) := by
  ir_enter; ir_alloca_split sretPtr, [16, 8, 2, 1, 4, 1, 24, 144]
  ir_materialize_uninit (sretPtr + 32#64), pad24, hpad24
  rw [otr_cst120_eq (m := m) (statePtr := statePtr) (sd := sd)]; ir_steps
  rw [← otr_cst120_eq (m := m) (statePtr := statePtr) (sd := sd)]
  let pl40 := leBytes64 w1 ++ leBytes16 (BitVec.truncate 16 0x18#32) ++
    [BitVec.truncate 8 0#32] ++ leBytes32 0#32 ++ [BitVec.truncate 8 0#32] ++ pad24
  have hjoin : (ptsToU64 (sretPtr + 0x10#64) .full w1 ∗
      AtomSep.ptsToU16 (sretPtr + 0x18#64) .full (BitVec.truncate 16 0x18#32) ∗
      ptsToU8 (sretPtr + 0x1a#64) .full (BitVec.truncate 8 0#32) ∗ ptsToU32 (sretPtr + 0x1b#64) .full 0#32 ∗
      ptsToU8 (sretPtr + 0x1f#64) .full (BitVec.truncate 8 0#32) ∗ ptsTo (sretPtr + 32#64) .full pad24) =
      ptsTo (sretPtr + 0x10#64) .full pl40 := by dsimp only [pl40]; close_pts_join hpad24
  ir_sep_rw [hjoin]
  exact IRReaches.conseq (by sep_perm) (otr_err_11 r hsret200 hextr hafter pl40 (by simp [pl40, hpad24]))

private theorem otr_err_34 (pqBuf : BitVec 64) (r : InvalidSessionReason) (pqCap : Nat)
    (hsret200 : sretPtr.toNat + 200 ≤ 2 ^ 64) (hpq : PqVecOk pqCap pqBuf sd.pqRatchetState)
    (hextr : otrExtract sd = .error (.invalidSessionStructure r))
    (hafter : otrSessionAfter sd = { sd with pqRatchetState := [] })
    (payload40 : List (BitVec 8)) (hpl40 : payload40.length = 40) :
    OR 34 [.i64 sretPtr, .v128 (word128OfBytesLE cst16_off120Atom.bytes 0),
        .i64 (BitVec.ofNat 64 pqCap), .i64 pqBuf]
      (ptsToUninit sretPtr 16 ∗ ptsTo (sretPtr + 0x10#64) .full payload40 ∗ ptsToUninit (sretPtr + 0x38#64) 144 ∗
        PqTail m.Block pqCap pqBuf sd.pqRatchetState ∗
        SessionStructureOwn m.Block statePtr .full { sd with pqRatchetState := [] } ∗
        m.Heap pa sa ∗ cst120 pl ∗ ptsToUninit (ab 0) 196) := by
  have ⟨hpqLe, hpq63, hpqNe, hpqBnd⟩ := hpq
  ir_enter; ir_materialize_uninit (sretPtr + 0x38#64), tail144, htail144; ir_steps; rw [cst16_off120_le128]
  have hpack := pack_otr_err20 (block := m.Block) (sretPtr := sretPtr)
    (payload40 := payload40) (tail144 := tail144) r hsret200 hpl40 htail144
  ir_branch_bv hcap0
  · ir_sep_apply hpack
    have hc0 : pqCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcap0
    subst hc0; dsimp only [PqTail]; simp only [↓reduceIte]
    exact otr_ret_12 _ (by rw [hextr, hafter]; sep_perm)
  · ir_sep_apply hpack
    have hc_ne0 : pqCap ≠ 0 := fun h0 => by subst h0; simp at hcap0
    dsimp only [PqTail]; simp only [hc_ne0, ↓reduceIte]; ir_enter
    refine wpOps_forget_vec_data pqBuf pqCap sd.pqRatchetState hpqLe hpqBnd (by sep_frame; exact Entails.rfl) ?_
    rw [show BitVec.zeroExtend 64 1#32 = 1#64 from rfl]
    refine wpOps_call_dealloc_gen (m := m) 0 3 2 0 pqBuf pqCap pa sa ⟨pqBuf, pqCap, pa, sa, rfl⟩
      rfl rfl rfl hpqNe (by sep_frame; exact Entails.rfl) ?_
    exact VDec.IR.wpOps.nil (otr_ret_12 _ (by rw [hextr, hafter]; sep_perm))

private theorem otr_err_33 (pqBuf : BitVec 64) (r : InvalidSessionReason) (pqCap : Nat)
    (hsret200 : sretPtr.toNat + 200 ≤ 2 ^ 64) (hpq : PqVecOk pqCap pqBuf sd.pqRatchetState)
    (hextr : otrExtract sd = .error (.invalidSessionStructure r))
    (hafter : otrSessionAfter sd = { sd with pqRatchetState := [] })
    (payload40 : List (BitVec 8)) (hpl40 : payload40.length = 40) :
    OR 33 [.i64 sretPtr, .v128 (word128OfBytesLE cst16_off120Atom.bytes 0)]
      (ptsToUninit sretPtr 16 ∗ ptsTo (sretPtr + 0x10#64) .full payload40 ∗ ptsToUninit (sretPtr + 0x38#64) 144 ∗
        ptsToUninit (ab 0) 20 ∗ ptsToU64 (ab 0 + 20#64) .full pqBuf ∗
        ptsToU64 (ab 0 + 28#64) .full (BitVec.ofNat 64 pqCap) ∗ ptsToUninit (ab 0 + 36#64) 160 ∗
        PqTail m.Block pqCap pqBuf sd.pqRatchetState ∗
        SessionStructureOwn m.Block statePtr .full { sd with pqRatchetState := [] } ∗
        m.Heap pa sa ∗ cst120 pl) := by
  ir_enter; ir_steps; ir_alloca_reclaim (ab 0), 196, [20, 8, 8, 160]
  exact IRReaches.conseq (by sep_perm) (otr_err_34 pqBuf r pqCap hsret200 hpq hextr hafter payload40 hpl40)

private theorem otr_err_32 (pqBuf : BitVec 64) (r : InvalidSessionReason)
    (pqCap tag : Nat) (x10 x8 x9 : BitVec 64)
    (hab : OtrHab ab) (hsret200 : sretPtr.toNat + 200 ≤ 2 ^ 64) (hpq : PqVecOk pqCap pqBuf sd.pqRatchetState)
    (hextr : otrExtract sd = .error (.invalidSessionStructure r))
    (hafter : otrSessionAfter sd = { sd with pqRatchetState := [] })
    (htag_eq : x9 = speTagBaseWord + BitVec.ofNat 64 tag)
    (htag27 : tag ≤ 27) (hcopy : isSpeCopyTag tag = true) :
    OR 32 [.i64 x10, .i64 x8, .i64 x9, .i64 sretPtr]
      (ptsToUninit (ab 0) 20 ∗ ptsToU64 (ab 0 + 20#64) .full pqBuf ∗
        ptsToU64 (ab 0 + 28#64) .full (BitVec.ofNat 64 pqCap) ∗ ptsToUninit (ab 0 + 36#64) 104 ∗
        ptsToUninit (ab 0 + 140#64) 56 ∗ OPP pqCap pqBuf) := by
  dsimp only [otrPostPq]; ir_enter
  ir_alloca_split (ab 0 + 140#64), [16, 32, 8]; ir_materialize_uninit (ab 0 + 156#64), pad32, hpad32
  ir_steps; rw [htag_eq, show BitVec.ofInt 64 140 = 140#64 from rfl]
  have h140_join := ptsTo_join_u64_tail (ab 0 + 140#64 + 8#64) (x8 ||| x10 &&& 255#64) pad32 (by omega)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h140_join ⊢; ir_sep_rw [h140_join]
  refine wpOps_call_drop_spe_gen 4 0 (ab 0 + 140#64) tag (leBytes64 (x8 ||| x10 &&& 255#64) ++ pad32)
    ⟨ab 0 + 140#64, tag, _, rfl⟩ rfl ⟨ab0_off_bound hab (by omega), htag27, hcopy, by simp [hpad32]⟩
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) fun _ => ?_
  ir_alloca_split sretPtr, [16, 16, 24, 144]; ir_materialize_uninit (sretPtr + 32#64), pad24, hpad24
  rw [otr_cst120_eq (m := m) (statePtr := statePtr) (sd := sd)]; ir_steps
  rw [← otr_cst120_eq (m := m) (statePtr := statePtr) (sd := sd)]
  ir_alloca_reclaim (ab 0 + 36#64), 160, [104, 48, 8]
  have hj := ptsTo_join_pair64_pad24 (sretPtr + 0x10#64)
    ((otrCallees m statePtr sd).symAddr 13) (BitVec.zeroExtend 64 0x1a#32) pad24 hpad24
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hj; ir_sep_rw [hj]
  exact IRReaches.conseq (by sep_perm)
    (otr_err_33 pqBuf r pqCap hsret200 hpq hextr hafter
      (leBytes64 ((otrCallees m statePtr sd).symAddr 13) ++ leBytes64 (BitVec.zeroExtend 64 0x1a#32) ++ pad24)
      (by simp [hpad24]))

private theorem otr_loc_err_ok (pqBuf : BitVec 64) (pqCap : Nat) (e : SignalProtocolError)
    (hab : OtrHab ab) (hsret200 : sretPtr.toNat + 200 ≤ 2 ^ 64) (hpq : PqVecOk pqCap pqBuf sd.pqRatchetState)
    (hextr : otrExtract sd = .error (.invalidSessionStructure .missingSenderChain))
    (hafter : otrSessionAfter sd = { sd with pqRatchetState := [] })
    (env : List VDec.IR.Val) {onRet onTailRet : List VDec.IR.Val → SepProp → Prop}
    (h24 : VDec.IR.envGet env 24 = .i64 sretPtr) :
    VDec.IR.wpOps (otrCallees m statePtr sd) ab
      [.pure (.allocaAddr 0 196) [], .pure (.const64 0xffffffffffffffc8#64) [],
       .pure .add64 [1, 0], .load .B8 false false 0,
       .pure (.allocaAddr 0 196) [], .pure (.const64 0xffffffffffffffd1#64) [],
       .pure .add64 [1, 0], .load .B8 false false 0,
       .pure (.const32 0x1#32) [], .pure .sub32 [5, 0], .pure .subFlags32 [6, 1],
       .pure .zext32to64 [3], .pure .zext32to64 [4]]
      env
      (ptsToUninit (ab 0) 20 ∗ ptsToU64 (ab 0 + 20#64) .full pqBuf ∗
        ptsToU64 (ab 0 + 28#64) .full (BitVec.ofNat 64 pqCap) ∗ ptsToUninit (ab 0 + 36#64) 104 ∗
        CurvePubKeyResultOwn (ab 0 + 140#64) .full (.error e) ∗ ptsToUninit (ab 0 + 180#64) 16 ∗
        OPP pqCap pqBuf)
      (fun env' P' => VDec.IR.wpTerm (otrCallees m statePtr sd) (fun bid args Q => OR bid args Q)
        onRet (.condBr (.flags .NE 2) 20 [43, 1, 37, 36, 35, 34, 33, 32, 42, 31, 30, 41, 29]
          17 [0, 37]) env' P' outgoingTripleRatchetFromSessIR.allocas ab onTailRet) := by
  have sp8 : ∀ w : BitVec 64, ptsToU64 (ab 0 + 140#64 + 8#64) .full w =
      (ptsToU8 (ab 0 + 148#64) .full (BitVec.truncate 8 w) ∗
       ptsToU8 (ab 0 + 149#64) .full (BitVec.truncate 8 (w >>> 8)) ∗
       ptsTo (ab 0 + 150#64) .full ((leBytes64 w).drop 2)) := fun w => by
    simpa [BitVec.add_assoc, BitVec.reduceAdd] using ptsTo_split_u64_b8 (ab 0 + 148#64) w
  cases e with
  | noKeyTypeIdentifier =>
    dsimp only [CurvePubKeyResultOwn]; ir_exists pad7_l; ir_exists tail24_l; ir_pure_left ⟨_, hpad7_l, htail24_l⟩
    ir_sep_rw [sp8 0#64]; ir_steps; ir_branch_bv hloc_ok
    · exfalso; simp at hloc_ok
    · ir_enter; ir_steps; ir_branch_bv hgt
      · exfalso; simp at hgt
      · ir_enter; ir_branch_bv hne
        · exfalso; simp at hne
        · ir_enter; simp only [h24]; ir_alloca_reclaim (ab 0 + 140#64), 56, [1, 7, 1, 1, 6, 24, 16]
          exact IRReaches.conseq (by sep_perm)
            (otr_err_32 pqBuf .missingSenderChain pqCap 7 _ _ _ hab hsret200 hpq hextr hafter (by decide) (by omega) (by decide))
  | badKeyType t =>
    dsimp only [CurvePubKeyResultOwn]; ir_exists pad7_l; ir_exists tail30_l; ir_pure_left ⟨_, hpad7_l, htail30_l⟩
    ir_sep_rw [show ptsTo (ab 0 + 140#64 + 8#64) .full [1#8, t] =
        (ptsToU8 (ab 0 + 148#64) .full 1#8 ∗ ptsToU8 (ab 0 + 149#64) .full t) by
      simpa [ptsToU8, BitVec.add_assoc, BitVec.reduceAdd] using
        TripleRatchetV1Common.ptsTo_cons_eq (ab 0 + 148#64) .full 1#8 [t] (by simp)]
    ir_steps; ir_branch_bv hloc_ok
    · exfalso; simp at hloc_ok
    · ir_enter; ir_steps; ir_branch_bv hgt
      · exfalso; simp at hgt
      · ir_enter; ir_branch_bv hne
        · ir_enter; ir_enter; simp only [h24]; ir_alloca_reclaim (ab 0 + 140#64), 56, [1, 7, 1, 1, 30, 16]
          exact IRReaches.conseq (by sep_perm)
            (otr_err_32 pqBuf .missingSenderChain pqCap 8 _ _ _ hab hsret200 hpq hextr hafter (by decide) (by omega) (by decide))
        · exfalso; simp at hne
  | badKeyLength n =>
    dsimp only [CurvePubKeyResultOwn]; ir_exists pad7_l; ir_exists tail16_l; ir_pure_left ⟨_, hpad7_l, htail16_l⟩
    ir_sep_rw [sp8 2#64]; ir_steps; ir_branch_bv hloc_ok
    · exfalso; simp at hloc_ok
    · ir_enter; ir_steps; ir_branch_bv hgt
      · ir_enter; ir_branch_bv hne2
        · exfalso; simp at hne2
        · ir_enter; ir_steps; ir_enter; simp only [h24]
          ir_alloca_reclaim (ab 0 + 140#64), 56, [1, 7, 1, 1, 6, 8, 16, 16]
          exact IRReaches.conseq (by sep_perm)
            (otr_err_32 pqBuf .missingSenderChain pqCap 9 _ _ _ hab hsret200 hpq hextr hafter (by decide) (by omega) (by decide))
      · exfalso; simp at hgt
  | _ => dsimp only [CurvePubKeyResultOwn]; ir_pure_left h; exact False.elim h

private theorem otr_b25_ok (pqBuf : BitVec 64)
    (ch : DefsLayout.ProtoChainData) (srPk locPk : PublicKey)
    (remIk : CryptoGames.LibsignalSession.IdentityKey) (ckData : DefsLayout.ProtoChainKeyData)
    (sr sk lk rk ck : Fin 32 → BitVec 8) (pqCap : Nat) (pad22 : List (BitVec 8))
    (hab : OtrHab ab) (hsret200 : sretPtr.toNat + 200 ≤ 2 ^ 64) (hpq : PqVecOk pqCap pqBuf sd.pqRatchetState)
    (hsk32 : ch.senderRatchetKeyPrivate.length = 32) (hck32 : ckData.key.length = 32)
    (hsr_eq : srPk.bytes.toList = List.ofFn sr) (hsk_eq : ch.senderRatchetKeyPrivate = List.ofFn sk)
    (hloc_eq : locPk.bytes.toList = List.ofFn lk) (hrem_eq : remIk.publicKey.bytes.toList = List.ofFn rk)
    (hck_eq : ckData.key = List.ofFn ck) (hpad22 : pad22.length = 22)
    (hextr : otrExtract sd = .ok
      ⟨⟨srPk, ⟨⟨clampScalarBytes ch.senderRatchetKeyPrivate, by simp [clampScalarBytes, hsk32]⟩⟩⟩,
       ⟨CryptoGames.HKDF.bytesToKey32 ckData.key, ckData.index⟩,
       sd.previousCounter, sd.pqRatchetState, BitVec.ofNat 8 (protoSessionVersion sd).toNat, ⟨locPk⟩, remIk⟩)
    (hafter : otrSessionAfter sd = { sd with pqRatchetState := [] }) :
    OR 25
      [.i32 (BitVec.zeroExtend 32 (lk 6)), .i32 (BitVec.zeroExtend 32 (w16 lk 4)),
       .i64 (BitVec.zeroExtend 64 (w32 lk 9)), .i64 (w64 rk 6),
       .i64 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (sk 31))),
       .i64 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (lk 8))),
       .i64 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (lk 7))),
       .i64 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (w16 lk 13))),
       .i64 (w64 ck 7), .i64 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (sk 0))),
       .i64 (w64 rk 14), .i64 (BitVec.zeroExtend 64 (w32 lk 0)),
       .i64 sretPtr, .i64 (w64 sr 7), .i64 (w64 sr 15),
       .i64 (BitVec.ofNat 64 sd.pqRatchetState.length), .i64 (w64 lk 15),
       .i64 (w64 sk 7), .i64 (w64 sk 15), .i64 (w64 ck 4), .i64 (w64 sk 23), .i64 statePtr]
      (OtrAb0KeyFrame (ab 0) pqBuf pqCap sd ckData sr sk ck ∗
        ptsToU64 (ab 0 + 68#64) .full (w64 lk 23) ∗
        ptsToU8 (ab 0 + 76#64) .full (BitVec.truncate 8 (BitVec.zeroExtend 32 (lk 31))) ∗
        ptsToUninit (ab 0 + 77#64) 7 ∗ ptsToUninit (ab 0 + 84#64) 4 ∗
        ptsToUninit (ab 0 + 88#64) 2 ∗ ptsToUninit (ab 0 + 90#64) 2 ∗
        ptsToUninit (ab 0 + 92#64) 4 ∗ ptsToUninit (ab 0 + 96#64) 4 ∗
        ptsToU64 (ab 0 + 100#64) .full (w64 rk 22) ∗
        AtomSep.ptsToU16 (ab 0 + 108#64) .full (BitVec.truncate 16 (BitVec.zeroExtend 32 (w16 rk 30))) ∗
        ptsToUninit (ab 0 + 110#64) 6 ∗ ptsToU32 (ab 0 + 116#64) .full (w32 rk 0) ∗
        AtomSep.ptsToU16 (ab 0 + 120#64) .full (BitVec.truncate 16 (BitVec.zeroExtend 32 (w16 rk 4))) ∗
        ptsToUninit (ab 0 + 122#64) 2 ∗
        ptsToU64 (ab 0 + 140#64) .full ((8#64 &&& 281474976710655#64 ||| 9223372036854775808#64) + 12#64) ∗
        ptsToU64 (ab 0 + 140#64 + 8#64) .full ((otrCallees m statePtr sd).symAddr 12) ∗
        ptsToU64 (ab 0 + 156#64) .full (BitVec.zeroExtend 64 0x1b#32) ∗
        ptsToU64 (ab 0 + 164#64) .full (w64 rk 22) ∗ AtomSep.ptsToU16 (ab 0 + 172#64) .full (w16 rk 30) ∗
        ptsTo (ab 0 + 140#64 + 0x22#64) .full pad22 ∗
        ptsToUninit sretPtr 200 ∗ PqTail m.Block pqCap pqBuf sd.pqRatchetState ∗
        SessionStructureOwn m.Block statePtr .full (otrSessionAfter sd) ∗ m.Heap pa sa ∗ cst120 pl) := by
  dsimp only [OtrAb0KeyFrame]
  rw [ptsTo_split_n (ab 0 + 140#64 + 0x22#64) .full 14 pad22 (by omega) (by omega)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; ir_enter; ir_steps
  have hdrop_join := ptsTo_join_spe40 (ab 0 + 148#64) ((otrCallees m statePtr sd).symAddr 12)
    (BitVec.zeroExtend 64 0x1b#32) (w64 rk 22) (w16 rk 30) (pad22.take 14) (by simp [hpad22])
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hdrop_join; ir_sep_rw [hdrop_join]
  ir_sep_rw [show ptsToU64 (ab 0 + 140#64) .full ((8#64 &&& 281474976710655#64 ||| 9223372036854775808#64) + 12#64) =
      ptsToU64 (ab 0 + 140#64) .full (speTagBaseWord + BitVec.ofNat 64 20) by rfl]
  refine wpOps_call_drop_spe_gen 4 0 (ab 0 + 140#64) 20
    (leBytes64 ((otrCallees m statePtr sd).symAddr 12) ++ leBytes64 (BitVec.zeroExtend 64 0x1b#32) ++
     leBytes64 (w64 rk 22) ++ leBytes16 (w16 rk 30) ++ pad22.take 14)
    ⟨ab 0 + 140#64, 20, _, rfl⟩ rfl ⟨ab0_off_bound hab (by omega), by omega, by decide, by simp [hpad22]⟩
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) fun _ => ?_
  ir_alloca_split (ab 0 + 140#64), [8, 2, 38]
  ir_alloca_split sretPtr,
    [16, 8, 7, 8, 8, 8, 1, 1, 4, 2, 8, 8, 8, 1, 4, 2, 1, 8, 8, 8, 1, 4, 2, 8, 8, 8, 2, 4, 8, 2, 1, 4, 1, 2, 1, 8, 1, 8, 1, 7]
  ir_materialize_uninit (sretPtr + 193#64), pad7_out, hpad7_out
  ir_copy_7b_mat (ab 0 + 60#64), (sretPtr + 24#64), sr
  rw [show List.take 3 (leBytes32 (word32OfBytesLE [sr 0, sr 1, sr 2, sr 3] 0)) = [sr 0, sr 1, sr 2] by rw [le32_eq]; rfl,
      show sretPtr + 27#64 = sretPtr + 24#64 + 3#64 by bv_omega]
  ir_sep_rw [← ptsTo_split_7b_hi (ab 0 + 60#64) .full (sr 0) (sr 1) (sr 2) (sr 3) (sr 4) (sr 5) (sr 6)]
  ir_sep_rw [← ptsTo_split_7b_hi (sretPtr + 24#64) .full (sr 0) (sr 1) (sr 2) (sr 3) (sr 4) (sr 5) (sr 6)]
  ir_enter; ir_steps; rw [ptsToU64_split_u32 (ab 0) .full]; ir_enter; ir_steps
  ir_open_inv (session_otr_open m.Block statePtr (otrSessionAfter sd)) as [hsd344_25]
  dsimp only [OtrSessRest]
  have hprev_eq : (otrSessionAfter sd).previousCounter = sd.previousCounter := by rw [hafter]
  rw [hprev_eq]; ir_enter; ir_steps; rw [← hprev_eq]
  have hcl25 := session_otr_close m.Block statePtr (otrSessionAfter sd) (otrSessionAfter sd).pqRatchetState hsd344_25
  dsimp only [OtrSessRest] at hcl25; ir_sep_apply hcl25
  ir_alloca_reclaim (ab 0), 196,
    [4, 4, 4, 8, 8, 8, 4, 2, 2, 8, 1, 7, 7, 1, 8, 1, 7, 4, 2, 2, 4, 4, 8, 2, 6, 4, 2, 2, 8, 1, 7, 8, 2, 38, 8]
  ir_sep_rw [ptsToU64_split_u32 (sretPtr + 184#64) .full]; rw [clamp_lo_b, clamp_hi_b]
  simp only [trunc8_zext32, trunc16_zext32, trunc32_zext64, trunc8_zext64_ver,
    trunc32_pack_lo, trunc32_pack_hi, pack_loc7_14, le16_pack_loc45_direct,
    trunc8_lsr48_loc6_direct, trunc16_lsr40_w64, trunc8_lsr16_lsr40_w64, trunc32_w64_eq, trunc8_lsr32_w64]
  ir_sep_rw [show ptsToU32 (sretPtr + 184#64 + 4#64) .full (otrSessionAfter sd).previousCounter =
    ptsToU32 (sretPtr + 188#64) .full sd.previousCounter by rw [hprev_eq]; simp only [BitVec.add_assoc, BitVec.reduceAdd]]
  ir_sep_rw [show ptsToU8 (sretPtr + 119#64) .full (BitVec.ofNat 8 (BitVec.zeroExtend 32 (lk 31)).toNat) =
    ptsToU8 (sretPtr + 119#64) .full (lk 31) by congr 1; bv_omega]
  ir_sep_rw [show ptsToU8 (sretPtr + 192#64) .full
      (BitVec.truncate 8 ((BitVec.zeroExtend 64 (w32 ck 0) ||| BitVec.zeroExtend 64 (protoSessionVersion sd) <<< 32) >>> 32)) =
    ptsToU8 (sretPtr + 192#64) .full (BitVec.ofNat 8 (protoSessionVersion sd).toNat) by
    congr 1; rw [show BitVec.ofNat 8 (protoSessionVersion sd).toNat = BitVec.truncate 8 (protoSessionVersion sd) by
      apply BitVec.eq_of_toNat_eq; simp]
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, show 32 + i < 64 by omega, show i < 64 by omega]]
  ir_join_key ptsTo_split_rk, (sretPtr + 24#64), sr, hsr_eq
  ir_join_clamped ptsTo_split_sk_otr, (sretPtr + 56#64), sk, hsk_eq
  ir_join_key ptsTo_split_loc_out, (sretPtr + 88#64), lk, hloc_eq
  ir_join_key ptsTo_split_rem, (sretPtr + 120#64), rk, hrem_eq
  ir_join_hkdf_key ptsTo_split_ck_out, (sretPtr + 152#64), ck, hck32, hck_eq
  ir_sep_apply (otr_pack_ok_result m.Block sretPtr pqBuf sd ch srPk locPk remIk ckData pqCap pad7_out
    hsret200 hpq hsk32 hpad7_out)
  exact otr_ret_12 _ (by rw [hextr]; sep_perm)

private theorem otr_b20_ok (pqBuf : BitVec 64)
    (ch : DefsLayout.ProtoChainData) (srPk locPk : PublicKey) (ckData : DefsLayout.ProtoChainKeyData)
    (sr sk lk ck : Fin 32 → BitVec 8) (pqCap : Nat) (sc : SenderChain)
    (hab : OtrHab ab) (hsret200 : sretPtr.toNat + 200 ≤ 2 ^ 64) (hpq : PqVecOk pqCap pqBuf sd.pqRatchetState)
    (hsk32 : ch.senderRatchetKeyPrivate.length = 32) (hck32 : ckData.key.length = 32)
    (hsr_eq : srPk.bytes.toList = List.ofFn sr) (hsk_eq : ch.senderRatchetKeyPrivate = List.ofFn sk)
    (hloc_pk_eq : locPk.bytes.toList = List.ofFn lk) (hck_key_eq : ckData.key = List.ofFn ck)
    (hsc_eq_val : sc = ⟨⟨srPk, ⟨⟨clampScalarBytes ch.senderRatchetKeyPrivate, by simp [clampScalarBytes, hsk32]⟩⟩⟩,
      ⟨CryptoGames.HKDF.bytesToKey32 ckData.key, ckData.index⟩⟩)
    (hsc_dec : sd.senderChain.bind protoSenderChainDecode = some sc)
    (hver_nle : ¬ 256 ≤ (protoSessionVersion sd).toNat)
    (hloc_ok_dec : decodeIdentityKey sd.localIdentityPublic = .ok ⟨locPk⟩)
    (hafter : otrSessionAfter sd = { sd with pqRatchetState := [] })
    (hrem63 : sd.remoteIdentityPublic.length < 2 ^ 63) (pad7_loc : List (BitVec 8)) (hpad7_loc : pad7_loc.length = 7) :
    OR 20
      [.i64 statePtr, .i64 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (lk 8))), .i64 sretPtr,
       .i64 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (sk 31))), .i64 (w64 ck 7),
       .i64 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (sk 0))), .i64 (w64 sr 7), .i64 (w64 sr 15),
       .i64 (BitVec.ofNat 64 sd.pqRatchetState.length), .i64 (w64 sk 7), .i64 (w64 sk 15),
       .i64 (w64 ck 4), .i64 (w64 sk 23)]
      (OtrAb0KeyFrame (ab 0) pqBuf pqCap sd ckData sr sk ck ∗ OtrAb0MidUninit (ab 0) ∗
        ptsToU8 (ab 0 + 140#64) .full 0#8 ∗ ptsToU32 (ab 0 + 141#64) .full (w32 lk 0) ∗
        AtomSep.ptsToU16 (ab 0 + 145#64) .full (w16 lk 4) ∗ ptsToU8 (ab 0 + 147#64) .full (lk 6) ∗
        ptsToU8 (ab 0 + 148#64) .full (lk 7) ∗ ptsToU8 (ab 0 + 149#64) .full (lk 8) ∗
        ptsToU32 (ab 0 + 150#64) .full (w32 lk 9) ∗ AtomSep.ptsToU16 (ab 0 + 154#64) .full (w16 lk 13) ∗
        ptsToU64 (ab 0 + 156#64) .full (w64 lk 15) ∗ ptsToU64 (ab 0 + 164#64) .full (w64 lk 23) ∗
        ptsToU8 (ab 0 + 172#64) .full (lk 31) ∗ ptsTo (ab 0 + 140#64 + 33#64) .full pad7_loc ∗
        ptsToUninit (ab 0 + 180#64) 16 ∗ OPP pqCap pqBuf) := by
  dsimp only [OtrAb0KeyFrame, OtrAb0MidUninit, otrPostPq]; ir_enter; ir_steps
  ir_alloca_reclaim (ab 0 + 140#64), 56, [1, 4, 2, 1, 1, 1, 4, 2, 8, 8, 1, 7, 16]
  have hrem63' : (otrSessionAfter sd).remoteIdentityPublic.length < 2 ^ 63 := by rw [hafter]; exact hrem63
  refine wpOps_call_remik_gen 1 0 40 (ab 0 + 140#64) statePtr (otrSessionAfter sd) ⟨ab 0 + 140#64, rfl⟩
    rfl rfl ⟨ab0_140_align8 hab, ab0_off_bound hab (by omega), hrem63'⟩ (by rw [hafter]; sep_frame; exact Entails.rfl) ?_
  rw [show (otrSessionAfter sd).remoteIdentityPublic = sd.remoteIdentityPublic by rw [hafter]]
  cases hrem_eq : protoRemoteIkDecode sd.remoteIdentityPublic with
  | error e =>
    have hextr : otrExtract sd = .error (.invalidSessionStructure .missingRemoteIdentity) := by
      simp [otrExtract, hsc_dec, hver_nle, hloc_ok_dec, hrem_eq]
    dsimp only [RemoteIkExactResultOwn]; ir_exists pad7_r; ir_exists tail32_r; ir_pure_left ⟨_, hpad7_r, htail32_r⟩
    ir_steps; ir_branch_bv hrem_ne
    · exfalso; simp at hrem_ne
    · ir_enter; ir_alloca_split sretPtr, [16, 16, 24, 144]
      ir_materialize_uninit (sretPtr + 32#64), pad24, hpad24
      rw [otr_cst120_eq (m := m) (statePtr := statePtr) (sd := sd)]; ir_steps
      rw [← otr_cst120_eq (m := m) (statePtr := statePtr) (sd := sd)]
      ir_alloca_reclaim (ab 0), 20, [8, 4, 8]
      ir_alloca_reclaim (ab 0 + 36#64), 160,
        [4, 2, 2, 8, 1, 7, 7, 1, 8, 1, 7, 4, 2, 2, 4, 4, 8, 1, 1, 6, 4, 2, 2, 8, 1, 7, 1, 7, 8, 8, 32]
      have hj := ptsTo_join_pair64_pad24 (sretPtr + 0x10#64)
        (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_310Atom.id) 27#64 pad24 hpad24
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hj; ir_sep_rw [hj]
      exact IRReaches.conseq (by rw [hafter]; sep_perm)
        (otr_err_33 pqBuf .missingRemoteIdentity pqCap hsret200 hpq hextr hafter
          (leBytes64 (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_310Atom.id) ++ leBytes64 27#64 ++ pad24)
          (by simp [hpad24]))
  | ok optRem =>
    cases optRem with
    | none =>
      have hextr : otrExtract sd = .error (.invalidSessionStructure .missingRemoteIdentity) := by
        simp [otrExtract, hsc_dec, hver_nle, hloc_ok_dec, hrem_eq]
      dsimp only [RemoteIkExactResultOwn]; ir_exists pad54; ir_pure_left ⟨_, hpad54⟩
      ir_steps; ir_branch_bv hrem_ne
      · ir_alloca_reclaim (ab 0 + 108#64), 2, [1, 1]
        rw [ptsTo_split_n (ab 0 + 140#64 + 2#64) .full 32 pad54 (by omega) (by omega)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        rcases list_eq_ofFn_32 (show (pad54.take 32).length = 32 by simp [hpad54]) with ⟨pf, hp32⟩
        rw [hp32]
        have hrem_sp := ptsTo_split_rem (ab 0 + 142#64) .full pf
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at hrem_sp; ir_sep_rw [hrem_sp]
        ir_enter; ir_steps; ir_alloca_reclaim (ab 0 + 140#64), 16, [1, 1, 4, 2, 8]; ir_steps; ir_branch_bv hbit0
        · set b24_src := leBytes64 ((otrCallees m statePtr sd).symAddr 12) ++
            leBytes64 (BitVec.zeroExtend 64 0x1b#32) ++ leBytes64 (w64 pf 22)
          have h148 := ptsTo_join_u64_3 (ab 0 + 148#64)
            ((otrCallees m statePtr sd).symAddr 12) (BitVec.zeroExtend 64 0x1b#32) (w64 pf 22)
          simp only [BitVec.add_assoc, BitVec.reduceAdd] at h148 ⊢; ir_sep_rw [h148]
          have hb24_sp := ptsTo_reslice_b24 (ab 0 + 148#64) b24_src (by simp [b24_src])
          simp only [BitVec.add_assoc, BitVec.reduceAdd] at hb24_sp; ir_sep_rw [hb24_sp]
          ir_enter; ir_alloca_split sretPtr, [16, 4, 2, 8, 8, 18, 144]
          ir_materialize_uninit (sretPtr + 38#64), pad18, hpad18
          rw [otr_cst120_eq (m := m) (statePtr := statePtr) (sd := sd)]; ir_steps
          rw [← otr_cst120_eq (m := m) (statePtr := statePtr) (sd := sd)]
          ir_alloca_reclaim (ab 0), 20, [8, 4, 8]
          ir_alloca_reclaim (ab 0 + 36#64), 160,
            [4, 2, 2, 8, 1, 7, 7, 1, 8, 1, 7, 4, 2, 2, 4, 4, 8, 2, 6, 4, 2, 2, 8, 1, 7, 8, 4, 2, 8, 8, 2, 2, 22]
          rw [trunc16_zext32]
          let pl40 := leBytes32 (word32OfBytesLE (b24_src.take 4) 0) ++ leBytes16 (word16OfBytesLE ((b24_src.drop 4).take 2) 0) ++
            leBytes64 (word64OfBytesLE ((b24_src.drop 6).take 8) 0) ++ leBytes64 (word64OfBytesLE ((b24_src.drop 14).take 8) 0) ++ pad18
          have hj := ptsTo_join_b36_pl40 (sretPtr + 0x10#64)
            (word32OfBytesLE (b24_src.take 4) 0) (word16OfBytesLE ((b24_src.drop 4).take 2) 0)
            (word64OfBytesLE ((b24_src.drop 6).take 8) 0) (word64OfBytesLE ((b24_src.drop 14).take 8) 0) pad18 hpad18
          simp only [BitVec.add_assoc, BitVec.reduceAdd] at hj; ir_sep_rw [hj]
          exact IRReaches.conseq (by rw [hafter]; sep_perm)
            (otr_err_33 pqBuf .missingRemoteIdentity pqCap hsret200 hpq hextr hafter pl40 (by simp [pl40, hpad18]))
        · exfalso; simp at hbit0
      · exfalso; simp at hrem_ne
    | some remIk =>
      have hextr : otrExtract sd = .ok ⟨sc.ratchetKey, sc.chainKey, sd.previousCounter,
          sd.pqRatchetState, BitVec.ofNat 8 (protoSessionVersion sd).toNat, ⟨locPk⟩, remIk⟩ := by
        simp [otrExtract, hsc_dec, hver_nle, hloc_ok_dec, hrem_eq]
      rw [hsc_eq_val] at hextr
      dsimp only [RemoteIkExactResultOwn, IdentityKeyAt, PublicKeyAt]
      ir_exists pad22; ir_pure_left ⟨_, hpad22⟩; ir_pure_left _
      rcases list_eq_ofFn_32 remIk.publicKey.bytes.toList_length with ⟨rk, hrem_pk_eq⟩
      rw [hrem_pk_eq]; ir_steps; ir_branch_bv hrem_ne
      · ir_alloca_reclaim (ab 0 + 108#64), 2, [1, 1]
        ir_sep_rw [show ptsTo (ab 0 + 140#64 + 2#64) .full (List.ofFn rk) =
            ptsTo (ab 0 + 142#64) .full (List.ofFn rk) by simp only [BitVec.add_assoc, BitVec.reduceAdd]]
        have hrem_sp := ptsTo_split_rem (ab 0 + 142#64) .full rk
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at hrem_sp; ir_sep_rw [hrem_sp]
        ir_enter; ir_steps; ir_alloca_reclaim (ab 0 + 140#64), 16, [1, 1, 4, 2, 8]; ir_steps; ir_branch_bv hbit0
        · exfalso; simp at hbit0
        · exact IRReaches.conseq (by dsimp only [OtrAb0KeyFrame]; sep_perm)
            (otr_b25_ok pqBuf ch srPk locPk remIk ckData sr sk lk rk ck pqCap pad22
              hab hsret200 hpq hsk32 hck32 hsr_eq hsk_eq hloc_pk_eq hrem_pk_eq hck_key_eq hpad22 hextr hafter)
      · exfalso; simp at hrem_ne

private theorem otr_b7_ok (ch : DefsLayout.ProtoChainData) (srPk : PublicKey)
    (ckData : DefsLayout.ProtoChainKeyData) (sr sk : Fin 32 → BitVec 8)
    (capSk capCk : Nat) (bufSk bufCk : BitVec 64) (padCk : List (BitVec 8))
    (hab : OtrHab ab) (hsret200 : sretPtr.toNat + 200 ≤ 2 ^ 64) (hsd344 : statePtr.toNat + 344 ≤ 2 ^ 64)
    (hsc_eq : sd.senderChain = some ch) (hdes : PublicKey.deserialize ch.senderRatchetKey = .ok srPk)
    (hsk32 : ch.senderRatchetKeyPrivate.length = 32) (hck_eq : ch.chainKey = some ckData)
    (hck32 : ckData.key.length = 32) (hsr_eq : srPk.bytes.toList = List.ofFn sr)
    (hsk_eq : ch.senderRatchetKeyPrivate = List.ofFn sk)
    (hsc104 : (statePtr + 0x90#64).toNat + 104 ≤ 2 ^ 64)
    (hsk_p : ((statePtr + 0x90#64) + 24#64).toNat + 24 ≤ 2 ^ 64 ∧ PqVecOk capSk bufSk ch.senderRatchetKeyPrivate)
    (hck_pad : ((statePtr + 0x90#64) + 72#64).toNat + 32 ≤ 2 ^ 64 ∧ padCk.length = 4)
    (hck_p : ((statePtr + 0x90#64) + 72#64).toNat + 24 ≤ 2 ^ 64 ∧ PqVecOk capCk bufCk ckData.key) :
    OR 7
      [.i64 statePtr, .i64 sretPtr,
       .i64 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (sk 31))),
       .i64 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (sk 0))),
       .i64 (w64 sr 7), .i64 (w64 sr 15), .i64 (w64 sk 7), .i64 (w64 sk 15), .i64 (w64 sk 23)]
      (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 4 ∗ ptsToUninit (ab 0 + 12#64) 8 ∗
        ptsToUninit (ab 0 + 20#64) 8 ∗ ptsToUninit (ab 0 + 28#64) 8 ∗
        ptsToU32 (ab 0 + 36#64) .full (w32 sk 1) ∗
        AtomSep.ptsToU16 (ab 0 + 40#64) .full (BitVec.truncate 16 (BitVec.zeroExtend 32 (w16 sk 5))) ∗
        ptsToUninit (ab 0 + 42#64) 2 ∗ ptsToU64 (ab 0 + 44#64) .full (w64 sr 23) ∗
        ptsToU8 (ab 0 + 52#64) .full (BitVec.truncate 8 (BitVec.zeroExtend 32 (BitVec.truncate 8 (BitVec.zeroExtend 32 (sr 31))))) ∗
        ptsToUninit (ab 0 + 53#64) 7 ∗ ptsTo (ab 0 + 60#64) .full (b7 sr) ∗
        ptsToUninit (ab 0 + 67#64) 1 ∗ OtrAb0MidUninit (ab 0) ∗
        ptsToUninit (ab 0 + 124#64) 8 ∗ ptsToUninit (ab 0 + 132#64) 1 ∗
        ptsToUninit (ab 0 + 133#64) 7 ∗ ptsToUninit (ab 0 + 140#64) 40 ∗ ptsToUninit (ab 0 + 180#64) 16 ∗
        ptsToUninit sretPtr 200 ∗ RustVecU8Own m.Block (statePtr + 0x78#64) .full sd.pqRatchetState ∗
        RustVecU8Own m.Block (statePtr + 0x90#64) .full ch.senderRatchetKey ∗
        ptsToU64 (statePtr + 0xa8#64) .full (BitVec.ofNat 64 capSk) ∗ ptsToU64 (statePtr + 0xb0#64) .full bufSk ∗
        ptsToU64 (statePtr + 0xb8#64) .full (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length) ∗
        ptsTo bufSk .full ch.senderRatchetKeyPrivate ∗
        ptsToUninit (bufSk + BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length)
          (capSk - ch.senderRatchetKeyPrivate.length) ∗ m.Block bufSk capSk ∗
        VecProtoMessageKeyOwn m.Block ((statePtr + 0x90#64) + 48#64) .full ch.messageKeys ∗
        ptsToU64 (statePtr + 0xd8#64) .full (BitVec.ofNat 64 capCk) ∗ ptsToU64 (statePtr + 0xe0#64) .full bufCk ∗
        ptsToU64 (statePtr + 0xe8#64) .full (BitVec.ofNat 64 ckData.key.length) ∗
        ptsTo bufCk .full ckData.key ∗
        ptsToUninit (bufCk + BitVec.ofNat 64 ckData.key.length) (capCk - ckData.key.length) ∗ m.Block bufCk capCk ∗
        ptsToU32 (statePtr + 0xf0#64) .full ckData.index ∗ ptsTo (statePtr + 0xf4#64) .full padCk ∗
        ptsToU32 (statePtr + 0x148#64) .full sd.sessionVersion ∗
        OtrSessRest m.Block statePtr sd ∗ m.Heap pa sa ∗ cst120 pl) := by
  let sc : SenderChain :=
    ⟨⟨srPk, ⟨⟨clampScalarBytes ch.senderRatchetKeyPrivate, by simp [clampScalarBytes, hsk32]⟩⟩⟩,
     ⟨CryptoGames.HKDF.bytesToKey32 ckData.key, ckData.index⟩⟩
  have hsc_dec : sd.senderChain.bind protoSenderChainDecode = some sc := by
    simp [hsc_eq, protoSenderChainDecode, curveKeyPairDecode, hdes, hsk32, hck_eq, protoChainKeyDecode, hck32, sc]
  have hafter : otrSessionAfter sd = { sd with pqRatchetState := [] } := by simp [otrSessionAfter, hsc_dec]
  rcases list_eq_ofFn_32 hck32 with ⟨ck, hck_key_eq⟩
  ir_sep_apply (open_vec_at (block := m.Block) (statePtr + 0x78#64) sd.pqRatchetState)
  ir_exists pqCap; ir_exists pqBuf; ir_pure_left ⟨hpqHdr24, hpq⟩
  ir_alloca_reclaim (ab 0 + 140#64), 56, [40, 16]; ir_alloca_split (ab 0 + 140#64), [2, 1, 8, 45]
  rw [hck_key_eq]; ir_sep_rw [ptsTo_split_loc_out bufCk .full ck]
  ir_enter; ir_steps; rw [trunc16_zext32, trunc8_zext32]
  have hresl := ptsTo_reslice_ck11 (ab 0 + 140#64)
    (ck 4) (ck 5) (ck 6) (ck 7) (ck 8) (ck 9) (ck 10) (ck 11) (ck 12) (ck 13) (ck 14)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hresl; ir_sep_rw [hresl]; ir_steps
  have hver_eff : (if ConditionHolds .EQ (AtomSep.subPState sd.sessionVersion 0#32) = true
      then 2#32 else sd.sessionVersion) = protoSessionVersion sd := by
    rw [AtomSep.conditionHolds_EQ_subPState]; dsimp only [protoSessionVersion]
    by_cases hv0 : sd.sessionVersion = 0#32 <;> simp [hv0]
  rw [hver_eff, show BitVec.zeroExtend 64 1#32 = 1#64 from rfl]
  have hcapSk_ne0 : capSk ≠ 0 := by have := hsk_p.2.1; omega
  have hcapCk_ne0 : capCk ≠ 0 := by have := hck_p.2.1; omega
  have hclose_ck := pack_opt_ck_some (block := m.Block) ((statePtr + 0x90#64) + 72#64) capCk bufCk ckData padCk hck_pad hck_p
  have hclose_sk := vec_open_close (block := m.Block) ((statePtr + 0x90#64) + 24#64) capSk bufSk ch.senderRatchetKeyPrivate hsk_p
  dsimp only [PqTail] at hclose_ck hclose_sk
  simp only [BitVec.add_assoc, BitVec.reduceAdd, hcapCk_ne0, hcapSk_ne0, ↓reduceIte] at hclose_ck hclose_sk
  have hclose_sc_some := pack_opt_sc_some (block := m.Block) (statePtr + 0x90#64) ch hsc104
  rw [← hsc_eq] at hclose_sc_some
  ir_branch_bv hver_ok
  · ir_sep_apply (pack_empty_vec_u8 (block := m.Block) (statePtr + 0x78#64) hpqHdr24)
    ir_sep_rw [← ptsTo_split_loc_out bufCk .full ck]; rw [← hck_key_eq]
    ir_sep_apply hclose_ck; rw [← hck_eq]; ir_sep_apply hclose_sk
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hclose_sc_some ⊢; ir_sep_apply hclose_sc_some
    have hver_nle : ¬ 256 ≤ (protoSessionVersion sd).toNat := by
      simp only [decide_eq_true_eq] at hver_ok; have : (0xff#32 : BitVec 32).toNat = 255 := rfl; omega
    ir_alloca_reclaim (ab 0 + 140#64), 56, [8, 3, 45]; ir_alloca_split (ab 0 + 140#64), [40, 16]
    dsimp only [OtrSessRest]
    ir_open_inv (rustVecU8Own_len_lt m.Block (statePtr + 0x18#64) .full sd.remoteIdentityPublic) as [hrem63]
    ir_sep_apply (open_vec_at (block := m.Block) statePtr sd.localIdentityPublic)
    ir_exists locCap; ir_exists locBuf; ir_pure_left hloc_p
    ir_sep_apply (vec_slice_open (block := m.Block) locCap locBuf sd.localIdentityPublic hloc_p.2.1)
    ir_enter; ir_steps
    refine wpOps_call_deser_gen 3 0 11 10 (ab 0 + 140#64) locBuf .full sd.localIdentityPublic
      ⟨ab 0 + 140#64, locBuf, .full, sd.localIdentityPublic, rfl⟩ rfl rfl rfl
      ⟨by have := hloc_p.2.1; have := hloc_p.2.2.1; omega, ab0_off_bound hab (by omega),
       by have := hloc_p.2.1; have := hloc_p.2.2.2.2; omega⟩ (by sep_frame; exact Entails.rfl) ?_
    ir_sep_apply (vec_slice_close (block := m.Block) statePtr locCap locBuf sd.localIdentityPublic hloc_p)
    have hclose_s := session_otr_close m.Block statePtr sd [] hsd344
    dsimp only [OtrSessRest] at hclose_s; ir_sep_apply hclose_s
    cases hloc_des : PublicKey.deserialize sd.localIdentityPublic with
    | ok locPk =>
      have hloc_ok_dec : decodeIdentityKey sd.localIdentityPublic = .ok ⟨locPk⟩ := by simp [decodeIdentityKey, hloc_des]; rfl
      dsimp only [CurvePubKeyResultOwn, PublicKeyAt]; ir_exists pad7_loc; ir_pure_left ⟨_, hpad7_loc⟩; ir_pure_left _
      rcases list_eq_ofFn_32 locPk.bytes.toList_length with ⟨lk, hloc_pk_eq⟩; rw [hloc_pk_eq]
      ir_sep_rw [show ptsTo (ab 0 + 140#64 + 1#64) .full (List.ofFn lk) =
          ptsTo (ab 0 + 141#64) .full (List.ofFn lk) by simp only [BitVec.add_assoc, BitVec.reduceAdd]]
      have hloc_sp := ptsTo_split_loc_in (ab 0 + 141#64) .full lk
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hloc_sp; ir_sep_rw [hloc_sp]
      ir_steps; ir_branch_bv hloc_ok
      · exact IRReaches.conseq (by dsimp only [OtrAb0KeyFrame, OtrAb0MidUninit, otrPostPq]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
          (otr_b20_ok pqBuf ch srPk locPk ckData sr sk lk ck pqCap sc hab hsret200 hpq hsk32 hck32
            hsr_eq hsk_eq hloc_pk_eq hck_key_eq rfl hsc_dec hver_nle hloc_ok_dec hafter hrem63 pad7_loc hpad7_loc)
      · exfalso; simp at hloc_ok
    | error eLoc =>
      have hloc_err : decodeIdentityKey sd.localIdentityPublic = .error eLoc := by simp [decodeIdentityKey, hloc_des]; rfl
      have hextr : otrExtract sd = .error (.invalidSessionStructure .missingSenderChain) := by
        simp [otrExtract, hsc_dec, hver_nle, hloc_err]
      dsimp only [OtrAb0MidUninit]; ir_alloca_reclaim (ab 0), 20, [8, 4, 8]
      ir_alloca_reclaim (ab 0 + 36#64), 104,
        [4, 2, 2, 8, 1, 7, 7, 1, 8, 1, 7, 4, 2, 2, 4, 4, 8, 1, 1, 6, 4, 2, 2, 8, 1, 7]
      exact VDec.IR.wpOps.conseq (by dsimp only [otrPostPq]; simp only [BitVec.add_assoc]; sep_perm)
        (otr_loc_err_ok pqBuf pqCap eLoc hab hsret200 hpq hextr hafter _ rfl)
  · ir_sep_apply (pack_empty_vec_u8 (block := m.Block) (statePtr + 0x78#64) hpqHdr24)
    ir_sep_rw [← ptsTo_split_loc_out bufCk .full ck]; rw [← hck_key_eq]
    ir_sep_apply hclose_ck; rw [← hck_eq]; ir_sep_apply hclose_sk
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hclose_sc_some ⊢; ir_sep_apply hclose_sc_some
    ir_sep_apply (session_otr_close m.Block statePtr sd [] hsd344)
    have hver_ge : 256 ≤ (protoSessionVersion sd).toNat := by
      simp only [decide_eq_false_iff_not] at hver_ok; have : (0xff#32 : BitVec 32).toNat = 255 := rfl; omega
    have hextr : otrExtract sd = .error (.invalidSessionStructure .versionTooLarge) := by simp [otrExtract, hsc_dec, hver_ge]
    ir_enter; ir_alloca_split sretPtr, [16, 1, 4, 2, 1, 8, 24, 144]
    ir_materialize_uninit (sretPtr + 32#64), pad24, hpad24
    rw [otr_cst120_eq (m := m) (statePtr := statePtr) (sd := sd)]; ir_steps
    rw [← otr_cst120_eq (m := m) (statePtr := statePtr) (sd := sd)]
    dsimp only [OtrAb0MidUninit]
    ir_alloca_reclaim (ab 0), 196,
      [8, 4, 8, 8, 8, 4, 2, 2, 8, 1, 7, 7, 1, 8, 1, 7, 4, 2, 2, 4, 4, 8, 1, 1, 6, 4, 2, 2, 8, 1, 7, 8, 3, 45]
    let sym7 := (otrCallees m statePtr sd).symAddr 7
    let pl40 := [BitVec.truncate 8 sym7] ++ leBytes32 (BitVec.truncate 32 (sym7 >>> 8)) ++
      leBytes16 (BitVec.truncate 16 (sym7 >>> (40 % 64))) ++ [BitVec.truncate 8 (sym7 >>> 56)] ++
      leBytes64 (BitVec.zeroExtend 64 0x1a#32) ++ pad24
    have hjoin : (ptsToU8 (sretPtr + 0x10#64) .full (BitVec.truncate 8 sym7) ∗
        ptsToU32 (sretPtr + 0x11#64) .full (BitVec.truncate 32 (sym7 >>> 8)) ∗
        AtomSep.ptsToU16 (sretPtr + 0x15#64) .full (BitVec.truncate 16 (sym7 >>> (40 % 64))) ∗
        ptsToU8 (sretPtr + 0x17#64) .full (BitVec.truncate 8 (sym7 >>> 56)) ∗
        ptsToU64 (sretPtr + 0x18#64) .full (BitVec.zeroExtend 64 0x1a#32) ∗
        ptsTo (sretPtr + 32#64) .full pad24) = ptsTo (sretPtr + 0x10#64) .full pl40 := by
      dsimp only [pl40]; close_pts_join hpad24
    ir_sep_rw [hjoin]
    exact IRReaches.conseq (by sep_perm)
      (otr_err_34 pqBuf .versionTooLarge pqCap hsret200 hpq hextr hafter pl40 (by simp [pl40, hpad24]))

private theorem otr_ir_ok (hab : OtrHab ab) (hsret200 : sretPtr.toNat + 200 ≤ 2 ^ 64) :
    OR 0 [.i64 sretPtr, .i64 statePtr]
      (ptsToUninit sretPtr 200 ∗ SessionStructureOwn m.Block statePtr .full sd ∗
        m.Heap pa sa ∗ cst120 pl ∗ ptsToUninit (ab 0) 196) := by
  ir_open_inv (session_otr_open m.Block statePtr sd) as [hsd344]
  cases hsc_eq : sd.senderChain with
  | none =>
    have hextr : otrExtract sd = .error (.invalidSessionStructure .missingSenderChain) := by simp [otrExtract, hsc_eq]
    have hafter : otrSessionAfter sd = sd := by simp [otrSessionAfter, hsc_eq]
    dsimp only [OptProtoChainOwn]; ir_exists tail96; ir_pure_left ⟨hsc104, htail96⟩
    ir_enter; ir_steps; ir_branch_bv heq_sc
    · ir_enter
      have hsc_n := pack_opt_sc_none (block := m.Block) (statePtr + 0x90#64) tail96 ⟨hsc104, htail96⟩
      rw [← hsc_eq] at hsc_n; ir_sep_apply hsc_n
      ir_sep_apply (session_otr_close m.Block statePtr sd sd.pqRatchetState hsd344)
      exact IRReaches.conseq (by sep_perm) (otr_err_10 .missingSenderChain _ _ hsret200 hextr hafter)
    · exfalso; simp [vecNoneNicheWord] at heq_sc
  | some ch =>
    dsimp only [OptProtoChainOwn, ProtoChainOwn]; ir_pure_left hsc104
    ir_sep_apply (open_vec_at (block := m.Block) (statePtr + 0x90#64) ch.senderRatchetKey)
    ir_exists capSr; ir_exists bufSr; ir_pure_left hsr_p
    ir_sep_apply (vec_slice_open (block := m.Block) capSr bufSr ch.senderRatchetKey hsr_p.2.1)
    ir_enter; ir_steps; ir_branch_bv heq_sc
    · exfalso; rw [ofNat64_add_one_ne_zero hsr_p.2.2.1] at heq_sc; cases heq_sc
    · ir_alloca_split (ab 0), [140, 40, 16]; ir_enter; ir_steps
      refine wpOps_call_deser_gen 2 0 4 1 (ab 0 + 140#64) bufSr .full ch.senderRatchetKey
        ⟨ab 0 + 140#64, bufSr, .full, ch.senderRatchetKey, rfl⟩ rfl rfl rfl
        ⟨by have := hsr_p.2.1; have := hsr_p.2.2.1; omega, ab0_off_bound hab (by omega),
         by have := hsr_p.2.1; have := hsr_p.2.2.2.2; omega⟩ (by sep_frame; exact Entails.rfl) ?_
      have hclose_sr := vec_slice_close (block := m.Block) (statePtr + 0x90#64) capSr bufSr ch.senderRatchetKey hsr_p
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hclose_sr
      have hclose_sc_some := pack_opt_sc_some (block := m.Block) (statePtr + 0x90#64) ch hsc104
      rw [← hsc_eq] at hclose_sc_some
      have hclose_sess_orig := session_otr_close m.Block statePtr sd sd.pqRatchetState hsd344
      cases hdes : PublicKey.deserialize ch.senderRatchetKey with
      | error eSr =>
        have hnone_dec : sd.senderChain.bind protoSenderChainDecode = none := by
          simp [hsc_eq, protoSenderChainDecode, curveKeyPairDecode, hdes]
        have hextr : otrExtract sd = .error (.invalidSessionStructure .missingSenderChain) := by simp [otrExtract, hnone_dec]
        have hafter : otrSessionAfter sd = sd := by simp [otrSessionAfter, hnone_dec]
        ir_sep_apply (curvePubKeyResultOwn_forget_err (ab 0 + 140#64) eSr); ir_bupd; ir_steps; ir_branch_bv hne_ok
        · exfalso; simp at hne_ok
        · ir_enter; ir_sep_apply hclose_sr; ir_sep_apply hclose_sc_some; ir_sep_apply hclose_sess_orig
          ir_alloca_reclaim (ab 0), 196, [140, 1, 39, 16]
          exact IRReaches.conseq (by sep_perm) (otr_err_10 .missingSenderChain _ _ hsret200 hextr hafter)
      | ok srPk =>
        dsimp only [CurvePubKeyResultOwn, PublicKeyAt]; ir_exists pad7_sr; ir_pure_left ⟨_, hpad7_sr⟩; ir_pure_left _
        ir_steps; ir_branch_bv hne_ok
        · ir_sep_apply hclose_sr
          ir_sep_apply (open_vec_at (block := m.Block) ((statePtr + 0x90#64) + 24#64) ch.senderRatchetKeyPrivate)
          ir_exists capSk; ir_exists bufSk; ir_pure_left hsk_p
          have hclose_sk := vec_open_close (block := m.Block) ((statePtr + 0x90#64) + 24#64)
            capSk bufSk ch.senderRatchetKeyPrivate hsk_p
          simp only [BitVec.add_assoc, BitVec.reduceAdd] at hclose_sk
          ir_alloca_split (ab 0),
            [8, 4, 8, 8, 8, 4, 2, 2, 8, 1, 7, 7, 1, 8, 1, 7, 4, 2, 2, 4, 4, 8, 1, 1, 6, 4, 2, 2, 8, 1, 7]
          rcases list_eq_ofFn_32 srPk.bytes.toList_length with ⟨sr, hsr_eq⟩; rw [hsr_eq]
          ir_sep_rw [show ptsTo (ab 0 + 140#64 + 1#64) .full (List.ofFn sr) =
              ptsTo (ab 0 + 141#64) .full (List.ofFn sr) by simp only [BitVec.add_assoc, BitVec.reduceAdd]]
          have hsr_sp := ptsTo_split_rk (ab 0 + 141#64) .full sr
          simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsr_sp; ir_sep_rw [hsr_sp]
          ir_enter; ir_copy_7b_mat (ab 0 + 141#64), (ab 0 + 60#64), sr
          rw [show List.take 3 (leBytes32 (word32OfBytesLE [sr 0, sr 1, sr 2, sr 3] 0)) = [sr 0, sr 1, sr 2] by rw [le32_eq]; rfl,
              show ab 0 + BitVec.ofInt 64 196 + 18446744073709551483#64 = ab 0 + 60#64 + 3#64 by bv_omega]
          ir_branch_bv hsk_ne
          · have hsk_neq : ch.senderRatchetKeyPrivate.length ≠ 32 := fun heq => by simp [heq] at hsk_ne
            have hnone_dec : sd.senderChain.bind protoSenderChainDecode = none := by
              simp [hsc_eq, protoSenderChainDecode, curveKeyPairDecode, hdes, hsk_neq]
            have hextr : otrExtract sd = .error (.invalidSessionStructure .missingSenderChain) := by simp [otrExtract, hnone_dec]
            have hafter : otrSessionAfter sd = sd := by simp [otrSessionAfter, hnone_dec]
            ir_enter; ir_sep_apply hclose_sk; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hclose_sc_some ⊢
            ir_sep_apply hclose_sc_some; ir_sep_apply hclose_sess_orig
            ir_alloca_reclaim (ab 0), 196,
              [8, 4, 8, 8, 8, 4, 2, 2, 8, 1, 7, 3, 4, 1, 8, 1, 7, 4, 2, 2, 4, 4, 8, 1, 1, 6, 4, 2, 2, 8, 1, 7, 1, 3, 4, 8, 8, 8, 1, 7, 16]
            exact IRReaches.conseq (by sep_perm) (otr_err_10 .missingSenderChain _ _ hsret200 hextr hafter)
          · ir_sep_rw [← ptsTo_split_7b_hi (ab 0 + 60#64) .full (sr 0) (sr 1) (sr 2) (sr 3) (sr 4) (sr 5) (sr 6)]
            ir_alloca_reclaim (ab 0 + 140#64), 40, [1, 3, 4, 8, 8, 8, 1, 7]
            have hsk32 : ch.senderRatchetKeyPrivate.length = 32 := by
              have ht := congrArg BitVec.toNat (bne_eq_false_iff_eq.mp hsk_ne)
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hsk_p.2.1; have := hsk_p.2.2.1; omega)] at ht; exact ht
            have hcapSk_ne0 : capSk ≠ 0 := by have := hsk_p.2.1; omega
            dsimp only [PqTail] at hclose_sk ⊢; simp only [hcapSk_ne0, ↓reduceIte] at hclose_sk ⊢
            rcases list_eq_ofFn_32 hsk32 with ⟨sk, hsk_eq⟩
            cases hck_eq : ch.chainKey with
            | none =>
              have hnone_dec : sd.senderChain.bind protoSenderChainDecode = none := by
                simp [hsc_eq, protoSenderChainDecode, curveKeyPairDecode, hdes, hsk32, hck_eq, protoChainKeyDecode]
              dsimp only [OptProtoChainKeyOwn]; ir_exists tail24; ir_pure_left ⟨hck32, htail24⟩
              rw [hsk_eq]; ir_sep_rw [ptsTo_split_sk_otr bufSk .full sk]
              ir_enter; ir_steps; ir_branch_bv hck_none
              · ir_enter
                have hclose_ck := pack_opt_ck_none (block := m.Block) ((statePtr + 0x90#64) + 72#64) tail24 ⟨hck32, htail24⟩
                rw [← hck_eq] at hclose_ck; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hclose_ck
                ir_sep_rw [← ptsTo_split_sk_otr bufSk .full sk]; rw [← hsk_eq]
                ir_sep_apply hclose_ck; ir_sep_apply hclose_sk
                simp only [BitVec.add_assoc, BitVec.reduceAdd] at hclose_sc_some ⊢
                ir_sep_apply hclose_sc_some; ir_sep_apply hclose_sess_orig
                ir_alloca_reclaim (ab 0), 196,
                  [8, 4, 8, 8, 8, 4, 2, 2, 8, 1, 7, 7, 1, 8, 1, 7, 4, 2, 2, 4, 4, 8, 1, 1, 6, 4, 2, 2, 8, 1, 7, 40, 16]
                exact IRReaches.conseq (by sep_perm)
                  (otr_err_15 .missingSenderChain _ hsret200 (by simp [otrExtract, hnone_dec]) (by simp [otrSessionAfter, hnone_dec]))
              · exfalso; simp [vecNoneNicheWord] at hck_none
            | some ckData =>
              dsimp only [OptProtoChainKeyOwn]; ir_exists padCk; ir_pure_left hck_pad
              ir_sep_apply (open_vec_at (block := m.Block) ((statePtr + 0x90#64) + 72#64) ckData.key)
              ir_exists capCk; ir_exists bufCk; ir_pure_left hck_p
              have hclose_ck := pack_opt_ck_some (block := m.Block) ((statePtr + 0x90#64) + 72#64)
                capCk bufCk ckData padCk hck_pad hck_p
              simp only [BitVec.add_assoc, BitVec.reduceAdd] at hclose_ck
              rw [hsk_eq]; ir_sep_rw [ptsTo_split_sk_otr bufSk .full sk]
              ir_enter; ir_steps; ir_branch_bv hck_none
              · exfalso; rw [ofNat64_add_one_ne_zero hck_p.2.2.1] at hck_none; cases hck_none
              · ir_enter; ir_steps; ir_branch_bv hck_ne
                · ir_sep_rw [← ptsTo_split_sk_otr bufSk .full sk]; rw [← hsk_eq]
                  have hck_neq : ckData.key.length ≠ 32 := fun heq => by simp [heq] at hck_ne
                  have hnone_dec : sd.senderChain.bind protoSenderChainDecode = none := by
                    simp [hsc_eq, protoSenderChainDecode, curveKeyPairDecode, hdes, hsk32, hck_eq, protoChainKeyDecode, hck_neq]
                  ir_enter; ir_sep_apply hclose_ck; rw [← hck_eq]; ir_sep_apply hclose_sk
                  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hclose_sc_some ⊢
                  ir_sep_apply hclose_sc_some; ir_sep_apply hclose_sess_orig
                  ir_alloca_reclaim (ab 0), 196,
                    [8, 4, 8, 8, 8, 4, 2, 2, 8, 1, 7, 7, 1, 8, 1, 7, 4, 2, 2, 4, 4, 8, 1, 1, 6, 4, 2, 2, 8, 1, 7, 40, 16]
                  exact IRReaches.conseq (by sep_perm)
                    (otr_err_15 .missingSenderChain _ hsret200 (by simp [otrExtract, hnone_dec]) (by simp [otrSessionAfter, hnone_dec]))
                · ir_sep_rw [← ptsTo_split_sk_otr bufSk .full sk]; rw [← hsk_eq]
                  have hck32 : ckData.key.length = 32 := by
                    have ht := congrArg BitVec.toNat (bne_eq_false_iff_eq.mp hck_ne)
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hck_p.2.1; have := hck_p.2.2.1; omega)] at ht; exact ht
                  have hcapCk_ne0 : capCk ≠ 0 := by have := hck_p.2.1; omega
                  simp only [hcapCk_ne0, ↓reduceIte]
                  ir_alloca_reclaim (ab 0 + 100#64), 8, [8]; ir_alloca_reclaim (ab 0 + 108#64), 1, [1]
                  exact IRReaches.conseq (by dsimp only [OtrAb0MidUninit]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
                    (otr_b7_ok ch srPk ckData sr sk capSk capCk bufSk bufCk padCk hab hsret200 hsd344
                      hsc_eq hdes hsk32 hck_eq hck32 hsr_eq hsk_eq hsc104 hsk_p hck_pad hck_p)
        · exfalso; simp at hne_ok

end OtrProofs

/-! ## 3. Callee Environment & Top-Level `AbiCallOk` Contracts (`P118`) -/

private theorem otr_callees_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (statePtr : BitVec 64) (sd : ProtoSessionData) (mcs : Nat)
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hRemoteIk : ∀ remSret : BitVec 64,
      AbiCallOk onExit (pl.symAddr sessionStateRemoteIkSym) ctx
        (sessionStateRemoteIkExactSpec pl m.Block remSret statePtr .full (otrSessionAfter sd) 176))
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64)
    (hmcs_free : m.freeStackNeed ≤ mcs) (hmcs_176 : 176 ≤ mcs) :
    VDec.Lift.CalleeAbiEnv onExit otrFromSessionStateAtom pl ctx mcs
      outgoingTripleRatchetFromSessMachCFG.symSigs
      (otrCallees m statePtr sd) outgoingTripleRatchetFromSessMachCFG.sretSyms := by
  have hnv : ∀ {t} r, r ∈ otrFromSessionStateAtom.relocs →
      (r.kind = Arm64.Obj.RelocKind.call26 ∨ r.kind = Arm64.Obj.RelocKind.jump26) →
      r.target = t → pl.veneerAt otrFromSessionStateAtom.id r.offset = none :=
    fun r _ _ _ => hpl.no_veneers otrFromSessionStateAtom.id r.offset
  refine calleeAbiEnv_ofList fun i _ hp => ?_
  match i with
  | 0 => cases hp; exact calleeEntryOk_abi rfl hnv fun _ ⟨ptr, req, pa, sa, hs⟩ =>
      ⟨_, hs, {}, hmcs_free, dealloc_no_refund_in_runtime_ctx m ptr req pa sa hpl hrt hm⟩
  | 1 => cases hp; exact calleeEntryOk_abi_sret rfl hnv fun _ ⟨remSret, hs⟩ =>
      ⟨_, hs, {}, hmcs_176, hRemoteIk remSret⟩
  | 2 => cases hp; exact calleeEntryOk_abi_sret rfl hnv fun _ ⟨sretPtr, slicePtr, dqSlice, bs, hs⟩ =>
      ⟨_, hs, {}, Nat.zero_le _, public_key_deserialize_sym_ok sretPtr slicePtr dqSlice bs hpl hcore hlog hlog_align hlog_bnd⟩
  | 3 => cases hp; exact calleeEntryOk_abi_sret rfl hnv fun _ ⟨sretPtr, slicePtr, dqSlice, bs, hs⟩ =>
      ⟨_, hs, {}, Nat.zero_le _, public_key_try_from_sym_ok sretPtr slicePtr dqSlice bs hpl hcore hlog hlog_align hlog_bnd⟩
  | 4 => cases hp; exact calleeEntryOk_abi_atom rfl hnv fun _ ⟨selfPtr, tag, payload40, hs⟩ =>
      ⟨_, hs, {}, by dsimp only [dropGlueSpeCopySpec]; omega, drop_glue_spe_copy_le27_atom_ok selfPtr tag payload40 hdrop⟩
  | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 => cases hp; exact calleeEntryOk_data
  | _ + 14 => simp at hp

/-- Entry `+0x000 ..` & full `AbiCallOk` parameterized by exact `remote_identity_key`. -/
public theorem otr_from_session_state_of_exact_remote_ik_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr statePtr : BitVec 64) (sd : ProtoSessionData)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hrat : ctx ⊢ ProtocolRatchetCoreCtx pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl) (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hRemoteIk : ∀ remSret : BitVec 64,
      AbiCallOk onExit (pl.symAddr sessionStateRemoteIkSym) ctx
        (sessionStateRemoteIkExactSpec pl m.Block remSret statePtr .full (otrSessionAfter sd) 176))
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide)
    (hphys : otrFromPhysNeed ≤ physNeed := by omega)
    (hslots : otrFromSlotsNeed ≤ slotsNeed := by omega)
    (hstack : otrFromStackNeed m ≤ stackNeed := by omega) :
    AbiCallOk onExit (pl.atomAddr otrFromSessionStateAtom.id) ctx
      (otrFromSessionStateSpec m.Heap m.Block otrExtract otrSessionAfter
        sretPtr statePtr sd physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  have _ := hphys; have _ := hslots
  have hcode : ctx ⊢ CodeAtomLoaded otrFromSessionStateAtom pl :=
    Entails.trans hrat (by unfold ProtocolRatchetCoreCtx; sep_cancel)
  have hcst120 : ctx ⊢ cst120 pl :=
    Entails.trans hro (Entails.trans (by unfold ProtocolMergedRoCtx; sep_cancel) (cst16_off120_extract pl))
  have hmcs_176 : 176 ≤ stackNeed - 384 := by unfold otrFromStackNeed at hstack; omega
  have hmcs_free : m.freeStackNeed ≤ stackNeed - 384 := by unfold otrFromStackNeed at hstack; omega
  refine abiCallOk_absorb_pers hcst120 ?_
  refine liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds_mod16
    otrFromSessionStateAtom outgoingTripleRatchetFromSessMachCFG
    outgoingTripleRatchetFromSessHints outgoingTripleRatchetFromSessIR
    (otrCallees m statePtr sd)
    ((otrFromSessionStateSpec m.Heap m.Block otrExtract otrSessionAfter
        sretPtr statePtr sd physAvail slotsAvail physNeed slotsNeed stackNeed).frame (cst120 pl))
    1 0 (stackNeed - 384) hcode outgoingTripleRatchetFromSess_decompiled
    outgoingTripleRatchetFromSess_all64 rfl rfl rfl
    (by unfold otrFromStackNeed at hstack; dsimp only [AtomSep.AbiSpec.frame, otrFromSessionStateSpec,
          outgoingTripleRatchetFromSessHints]; omega)
    {}
    (otr_callees_ok m statePtr sd (stackNeed - 384) hpl hcore hdrop hlog hrt hm hRemoteIk
      hlog_align hlog_bnd hmcs_free hmcs_176)
    ?_
    (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by omega))
  intro ab args hab
  cases hpack : VDec.Lift.packArgsSret 1 args with
  | none =>
    simp only [abiCallSpecSret, VDec.Lift.abiCallPreSret, hpack, Option.elim]
    ir_pure_left h; exact False.elim h
  | some regs =>
    obtain ⟨sretV, stateV, rfl⟩ := packArgsSret_1_some hpack
    ir_sep_rw [otr_allocas_uninit_eq ab]
    ir_sep_rw [show (abiCallSpecSret 1 0
        ((otrFromSessionStateSpec m.Heap m.Block otrExtract otrSessionAfter
            sretPtr statePtr sd physAvail slotsAvail physNeed slotsNeed stackNeed).frame
          (cst120 pl))).pre [.i64 sretV, .i64 stateV] =
      (⌜sretV = sretPtr ∧ stateV = statePtr ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 200 ≤ 2 ^ 64 ∧
          physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
        ptsToUninit sretPtr 200 ∗ SessionStructureOwn m.Block statePtr .full sd ∗
        m.Heap physAvail slotsAvail) ∗ cst120 pl from by
        simp only [abiCallSpecSret, VDec.Lift.abiCallPreSret_1, AtomSep.AbiSpec.frame, otrFromSessionStateSpec]]
    ir_pure_left ⟨hx8, hx0, _, hsret200, _, _⟩; subst sretV stateV
    exact IRReaches.conseq (by sep_perm) (otr_ir_ok hab hsret200)

/-- Self-contained `AbiCallOk` for `P118` (`otrFromSessionStateAtom`) discharging
`SessionState::remote_identity_key` via `Protocol.SessionBuild3`. -/
public theorem otr_from_session_state_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr statePtr : BitVec 64) (sd : ProtoSessionData)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hrat : ctx ⊢ ProtocolRatchetCoreCtx pl) (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide)
    (hphys : otrFromPhysNeed ≤ physNeed := by omega)
    (hslots : otrFromSlotsNeed ≤ slotsNeed := by omega)
    (hstack : otrFromStackNeed m ≤ stackNeed := by omega) :
    AbiCallOk onExit (pl.atomAddr otrFromSessionStateAtom.id) ctx
      (otrFromSessionStateSpec m.Heap m.Block otrExtract otrSessionAfter
        sretPtr statePtr sd physAvail slotsAvail physNeed slotsNeed stackNeed) :=
  otr_from_session_state_of_exact_remote_ik_atom_ok m sretPtr statePtr sd
    physAvail slotsAvail physNeed slotsNeed stackNeed hpl hcore hrat hdrop hro hlog hrt hm
    (fun remSret => session_state_remote_ik_exact_sym_ok m.Block remSret statePtr .full
      (otrSessionAfter sd) 176 hpl hcore hsess hdrop hlog (by omega) hlog_align hlog_bnd)
    hlog_align hlog_bnd hphys hslots hstack

/-- Symbol-level `AbiCallOk` for `P118` (`otrFromSessionStateSym`, `hpl.sym_02`). -/
public theorem otr_from_session_state_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr statePtr : BitVec 64) (sd : ProtoSessionData)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hrat : ctx ⊢ ProtocolRatchetCoreCtx pl) (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide)
    (hphys : otrFromPhysNeed ≤ physNeed := by omega)
    (hslots : otrFromSlotsNeed ≤ slotsNeed := by omega)
    (hstack : otrFromStackNeed m ≤ stackNeed := by omega) :
    AbiCallOk onExit (pl.symAddr otrFromSessionStateSym) ctx
      (otrFromSessionStateSpec m.Heap m.Block otrExtract otrSessionAfter
        sretPtr statePtr sd physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  rw [show pl.symAddr otrFromSessionStateSym = _ from hpl.sym_02]
  exact otr_from_session_state_atom_ok m sretPtr statePtr sd
    physAvail slotsAvail physNeed slotsNeed stackNeed
    hpl hcore hsess hrat hdrop hro hlog hrt hm hlog_align hlog_bnd hphys hslots hstack

/-- Lifts `DefsSpecsHkdf.sessionStateRemoteIkSpec` (when `sd.remoteIdentityPublic` is valid or
empty) to `otrFromSessionStateSpec` without requiring `ProtocolSessionCoreCtx`. -/
public theorem otr_from_session_state_of_remote_ik_spec_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr statePtr : BitVec 64) (sd : ProtoSessionData)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hok : sd.remoteIdentityPublic.isEmpty = true ∨ ∃ ik, decodeIdentityKey sd.remoteIdentityPublic = .ok ik)
    (hpl : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hrat : ctx ⊢ ProtocolRatchetCoreCtx pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl) (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hRemoteIkSpec : ∀ remSret : BitVec 64,
      AbiCallOk onExit (pl.symAddr sessionStateRemoteIkSym) ctx
        (sessionStateRemoteIkSpec m.Block remSret statePtr .full (otrSessionAfter sd) 176))
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide)
    (hphys : otrFromPhysNeed ≤ physNeed := by omega)
    (hslots : otrFromSlotsNeed ≤ slotsNeed := by omega)
    (hstack : otrFromStackNeed m ≤ stackNeed := by omega) :
    AbiCallOk onExit (pl.symAddr otrFromSessionStateSym) ctx
      (otrFromSessionStateSpec m.Heap m.Block otrExtract otrSessionAfter
        sretPtr statePtr sd physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  rw [show pl.symAddr otrFromSessionStateSym = _ from hpl.sym_02]
  have hrem_eq : (otrSessionAfter sd).remoteIdentityPublic = sd.remoteIdentityPublic := by
    rcases TripleRatchet4.otr_session_after_eq sd with h | h <;> rw [h]
  exact otr_from_session_state_of_exact_remote_ik_atom_ok m sretPtr statePtr sd
    physAvail slotsAvail physNeed slotsNeed stackNeed hpl hcore hrat hdrop hro hlog hrt hm
    (fun remSret => remote_ik_spec_lift_exact hrem_eq hok (hRemoteIkSpec remSret))
    hlog_align hlog_bnd hphys hslots hstack

end LibsignalBinary.Proofs.Protocol.TripleRatchet9
