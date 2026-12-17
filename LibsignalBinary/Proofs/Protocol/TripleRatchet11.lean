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
public import LibsignalBinary.Proofs.Protocol.TripleRatchet10a -- proof-setup: allow-public-import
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
import GeneratedLean.VDec.TripleRatchetFromSessDecomp

/-!
# `TripleRatchet::from_session_state` VDec Proof (`Protocol.TripleRatchet11`, `P117`)

Verifies `P117` (`TripleRatchet::from_session_state`, `hpl.sym_38`) directly on its decompiled
`LowIR` (`GeneratedLean.VDec.TripleRatchetFromSessDecomp`) via `ProofLib.VDec`, exposing
`tr_from_session_state_of_exact_remote_ik_atom_ok`, `tr_from_session_state_atom_ok`,
`tr_from_session_state_sym_ok`, and `tr_from_session_state_of_remote_ik_spec_sym_ok`, and
re-exporting the pure models, soundness lemmas, and canonical `AbiSpec` from `TripleRatchet10a`
for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Protocol.TripleRatchet11

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk SepProp SepPersistent Entails
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append sepExists_intro emp_sepConj sepConj_emp
  sepConj_mono_left sepConj_mono_right bupd_frame_r
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.LibsignalSession (
  PublicKey SenderChain ReceiverChain InvalidSessionReason SignalProtocolError
)
open VerifiedLibraries.Common (clampScalarBytes)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  maxLogLevelFilterSym ProtocolPlacementCore ProtocolCoreCtx ProtocolAllocDropCtx
  ProtocolSessionCoreCtx ProtocolMergedRoCtx
)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (ProtocolRatchetCoreCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord speTagBaseWord isSpeCopyTag RustVecU8Own ProtoChainData ProtoChainKeyData
  VecProtoMessageKeyOwn OptProtoChainKeyOwn ProtoChainOwn OptProtoChainOwn
  ProtoChainSliceOwn VecProtoChainOwn OptPendingPreKeyOwn OptPendingKyberOwn
  ProtoSessionData SessionStructureOwn PublicKeyAt PrivateKeyAt KeyPairAt
  IdentityKeyAt ChainKeyAt OptSenderChainAt RatchetStateOwn TripleRatchetOwn TripleRatchetResultOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (decodeIdentityKey sessionStateRemoteIkSpec)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  curveKeyPairDecode CurvePubKeyResultOwn
  publicKeyDeserializeSpec public_key_deserialize_sym_ok public_key_try_from_sym_ok
)
open LibsignalBinary.Proofs.Protocol.DropGlue (
  freeBlockNoRefundSpec dropGlueVecChainSpec drop_glue_vec_chain_atom_ok
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp ofNat64_add_one_ne_zero)
open LibsignalBinary.Proofs.Protocol.SessionMutators1 (dealloc_no_refund_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (ofNat64_eq_zero_iff)
open LibsignalBinary.Proofs.Protocol.SessionBuild1 (
  sessionStateRemoteIkSym le16_w16 le32_w32 le64_w64 dropGlueSpeCopySpec drop_glue_spe_copy_le27_atom_ok
)
open LibsignalBinary.Proofs.Protocol.SessionBuild3 (session_state_remote_ik_exact_sym_ok)
open LibsignalBinary.Proofs.Protocol.TripleRatchet1 (trFromSessionStateAtom trFromSessionStateSym)
open LibsignalBinary.Proofs.Protocol.TripleRatchet4 (
  protoSenderChainDecode protoChainKeyDecode protoRemoteIkDecode
  RemoteIkExactResultOwn sessionStateRemoteIkExactSpec cst16_off120_le128 keyToBytes32_bytesToKey32
)
open LibsignalBinary.Proofs.Protocol.TripleRatchet10a (
  protoReceiverChainDecode? ProtoReceiverChainsWf map_ofReceiverChain_filterMap
  protoOptSenderChainDecode trMaxForwardJumps trExtract trSessionAfter
  trFromPhysNeed trFromSlotsNeed trFromStackNeed trFromSessionStateSpec
  cst16_off3a0_ptsTo pack_tr_err20 pack_empty_vec_u8 pack_empty_vec_chain
)
open LibsignalBinary.Proofs.Protocol.TripleRatchetV1Common (
  b7 w16 w32 w64 len_le32 len_le64 ab0_off_bound_of bv64_eq_of_le
  extractLsb_lo64 extractLsb_hi64 clamp_hi_b_direct clamp_hi_bfm_ze
  pack_loc7_14 le16_pack_loc45 trunc8_lsr48_loc6
  trunc16_lsr40_w64 trunc8_lsr16_lsr40_w64 trunc32_w64_eq trunc8_lsr32_w64
  trunc32_or1_shl32 trunc32_or1_shl32_hi trunc8_zext32 trunc16_zext32
  list_eq_ofFn_32 clampScalarBytes_ofFn
  ptsTo_cons_eq ptsTo_split_n ptsTo_join_step ptsTo_join_off
  ptsTo_eq_u16 ptsTo_eq_u32 ptsTo_eq_u64
  ptsToU64_split_u32 ptsToU128_eq_pair64 ptsTo_split_u64_b8
  ptsTo_split_7b_lo ptsTo_split_7b_hi ptsTo_split_7b_uninit_lo ptsTo_split_11q
  ptsTo_split_rk ptsTo_split_loc_in ptsTo_split_loc_out ptsTo_split_rem
  ptsTo_split_sr_in ptsTo_split_sr_out ptsTo_split_sk_io ptsTo_split_ck_out
  ptsTo_reslice_ck11 ptsTo_reslice_b24
  ptsTo_join_u64_tail ptsTo_join_u64_3 ptsTo_join_pair64_pad24 ptsTo_join_b36_pl40 ptsTo_join_spe40
  PqVecOk PqTail open_vec_at vec_slice_open vec_slice_close vec_open_close pack_empty_vec_u8 sessionStructureOwn_remIk_len_lt
  pack_opt_sc_none pack_opt_sc_some pack_opt_ck_none pack_opt_ck_some
  pq_vec_forget_bupd curvePubKeyResultOwn_forget_err
  wpOps_call_dealloc_gen wpOps_call_deser_gen wpOps_call_remik_gen wpOps_call_drop_spe_gen wpOps_call_drop_vc_gen
  abiCallOk_absorb_pers remote_ik_spec_lift_exact packArgsSret_5_some
)
open LibsignalBinary.Generated.Protocol (
  cst16_off120Atom cst16_off3a0AtomId lanon_c518ed943afc4d1f65a73b0e5cb56628_310Atom
)
open VDec.IR (AllocaId AllocaBaseBoundsMod16Ok CalleeEnv IRReaches allocasUninit)
open VDec.Lift (
  abiCallSpec abiCallSpecSret abiCallPostSret FrameLayout
  calleeEnvOfList calleeAbiEnv_ofList calleeEntryOk_abi calleeEntryOk_abi_atom
  calleeEntryOk_abi_sret calleeEntryOk_data
  liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds_mod16
)
open GeneratedLean.VDec.TripleRatchetFromSessDecomp (
  tripleRatchetFromSessMachCFG tripleRatchetFromSessHints
  tripleRatchetFromSessIR tripleRatchetFromSess_decompiled tripleRatchetFromSess_all64
)

-- Re-export `TripleRatchet10a` pure models, soundness lemmas, budgets, & canonical `AbiSpec`
public section

export LibsignalBinary.Proofs.Protocol.TripleRatchet10a (
  protoMessageKeyDecode? protoMessageKeyDecode_ofGenerator
  protoReceiverChainDecode? protoReceiverChainDecode_ofReceiverChain
  filterMap_protoReceiverChainDecode_ofReceiverChain
)
export LibsignalBinary.Proofs.Protocol.TripleRatchet10a (
  ProtoReceiverChainsWf map_ofReceiverChain_filterMap protoReceiverChainsWf_ofSession
  protoOptSenderChainDecode protoOptSenderChainDecode_ofSenderChain
)
export LibsignalBinary.Proofs.Protocol.TripleRatchet10a (
  trMaxForwardJumps trExtract trSessionAfter tr_session_after_eq trExtract_ofSession
)
export LibsignalBinary.Proofs.Protocol.TripleRatchet10a (
  trSessionAfter_ofSession trExtract_maxForwardJumps trExtract_chainsOk
  trFromPhysNeed trFromSlotsNeed
)
export LibsignalBinary.Proofs.Protocol.TripleRatchet10a (
  trFromStackNeed trFromSessionStateSpec
  trFromSessionStateSpec_frameX16 trFromSessionStateSpec_frameX30
)

@[simp] theorem protoReceiverChainsWf_nil : ProtoReceiverChainsWf [] := ⟨[], rfl⟩

@[simp] theorem protoReceiverChainsWf_map_ofReceiverChain (rcs : List ReceiverChain) :
    ProtoReceiverChainsWf (rcs.map .ofReceiverChain) := ⟨rcs, rfl⟩

end

/-! ## 1. `CalleeEnv`, `VecProtoChainHeap`, & TR-Specific Framing Helpers -/

private def VecProtoChainHeap (block : BitVec 64 → Nat → SepProp)
    (rcCap : Nat) (rcBuf : BitVec 64) (chs : List ProtoChainData) : SepProp :=
  ⌜chs.length ≤ rcCap ∧ rcCap < 2 ^ 63 ∧ 104 * rcCap < 2 ^ 63 ∧
    rcBuf ≠ 0#64 ∧ rcBuf.toNat % 8 = 0 ∧ rcBuf.toNat + 104 * rcCap ≤ 2 ^ 64⌝ ∗
  (if rcCap = 0 then emp
   else ProtoChainSliceOwn block rcBuf .full chs ∗
     ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * chs.length)) (104 * (rcCap - chs.length)) ∗
     block rcBuf (104 * rcCap))

private theorem vecProtoChainOwn_of_words (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (rcCap : Nat) (rcBuf : BitVec 64) (chs : List ProtoChainData)
    (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 rcCap) ∗ ptsToU64 (hdrPtr + 8#64) .full rcBuf ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 chs.length) ∗ VecProtoChainHeap block rcCap rcBuf chs) ⊢
    VecProtoChainOwn block hdrPtr .full chs := by
  refine Entails.trans (by sep_perm : _ ⊢ VecProtoChainHeap block rcCap rcBuf chs ∗
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 rcCap) ∗ ptsToU64 (hdrPtr + 8#64) .full rcBuf ∗
     ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 chs.length))) ?_
  dsimp only [VecProtoChainOwn, VecProtoChainHeap]; simp only [↓reduceIte]
  rw [AtomSep.sepConj_assoc]
  refine AtomSep.pure_sepConj_elim_left fun hp => ?_
  refine Entails.trans ?_ (sepExists_intro _ rcCap); refine Entails.trans ?_ (sepExists_intro _ rcBuf)
  exact AtomSep.pure_sepConj_intro_left ⟨hhdr, hp⟩ (by sep_perm)

private theorem vecProtoChainOwn_of_bytes (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (rcCap : Nat) (rcBuf : BitVec 64) (chs : List ProtoChainData)
    (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) :
    (ptsTo hdrPtr .full (leBytes64 (BitVec.ofNat 64 rcCap) ++ leBytes64 rcBuf ++
        leBytes64 (BitVec.ofNat 64 chs.length)) ∗ VecProtoChainHeap block rcCap rcBuf chs) ⊢
    VecProtoChainOwn block hdrPtr .full chs := by
  rw [← ptsTo_join_u64_3 hdrPtr (BitVec.ofNat 64 rcCap) rcBuf (BitVec.ofNat 64 chs.length)]
  exact Entails.trans (by sep_perm) (vecProtoChainOwn_of_words block hdrPtr rcCap rcBuf chs hhdr)

private def trCallees {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (statePtr : BitVec 64) (sd : ProtoSessionData) : CalleeEnv :=
  calleeEnvOfList pl tripleRatchetFromSessMachCFG.symSigs [
    fun s => ∃ ptr req pa sa, s = abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed),
    fun s => ∃ remSret,
      s = abiCallSpecSret 1 0 (sessionStateRemoteIkExactSpec pl m.Block remSret statePtr .full (trSessionAfter sd) 176),
    fun s => ∃ sretPtr slicePtr dqSlice bs, s = abiCallSpecSret 2 0 (publicKeyDeserializeSpec sretPtr slicePtr dqSlice bs),
    fun s => ∃ sretPtr slicePtr dqSlice bs, s = abiCallSpecSret 2 0 (publicKeyDeserializeSpec sretPtr slicePtr dqSlice bs),
    fun s => ∃ hdrPtr chs pa sa, s = abiCallSpec 1 0 (dropGlueVecChainSpec m.Heap m.Block hdrPtr chs pa sa m.freeStackNeed),
    fun s => ∃ selfPtr tag payload40, s = abiCallSpec 1 1 (dropGlueSpeCopySpec selfPtr tag payload40),
    fun _ => False, fun _ => False, fun _ => False, fun _ => False,
    fun _ => False, fun _ => False, fun _ => False, fun _ => False
  ]

private abbrev trTailPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr statePtr selfSessWord x2 x3 x4 : BitVec 64)
    (sd : ProtoSessionData) (selfSession : Bool) (pa sa pn sln sn : Nat) : List VDec.IR.Val → SepProp :=
  abiCallPostSret
    ((trFromSessionStateSpec m.Heap m.Block trExtract trSessionAfter
        sretPtr statePtr sd selfSession pa sa pn sln sn).frame
      (ptsTo (pl.atomAddr cst16_off3a0AtomId) .discarded cst16_off120Atom.bytes))
    [.i64 sretPtr, .i64 statePtr, .i64 selfSessWord, .i64 x2, .i64 x3, .i64 x4] 0

private abbrev trPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64)
    (sretPtr statePtr selfSessWord x2 x3 x4 : BitVec 64)
    (sd : ProtoSessionData) (selfSession : Bool) (pa sa pn sln sn : Nat) : List VDec.IR.Val → SepProp := fun rv =>
  trTailPost m sretPtr statePtr selfSessWord x2 x3 x4 sd selfSession pa sa pn sln sn rv ∗
  allocasUninit ab tripleRatchetFromSessIR.allocas 0

private abbrev TrHab (ab : AllocaId → BitVec 64) : Prop :=
  AllocaBaseBoundsMod16Ok tripleRatchetFromSessIR.allocas tripleRatchetFromSessHints.layout.allocaOffs ab

private theorem tr_symAddr_8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (statePtr : BitVec 64) (sd : ProtoSessionData) :
    (trCallees m statePtr sd).symAddr 8 = pl.atomAddr cst16_off3a0AtomId := by
  simp [trCallees, calleeEnvOfList, VDec.Lift.symAddrOfSigs, tripleRatchetFromSessMachCFG]

private theorem tr_allocas_uninit_eq (ab : AllocaId → BitVec 64) :
    allocasUninit ab tripleRatchetFromSessIR.allocas 0 = ptsToUninit (ab 0) 388 := by
  simp [allocasUninit, tripleRatchetFromSessIR, sepConj_emp]

private theorem tr_ab0_off_bound {ab : AllocaId → BitVec 64} (hab : TrHab ab) {off len : Nat}
    (hle : off + len ≤ 388) : (ab 0 + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 :=
  ab0_off_bound_of (Nat.le_trans (hab.toBoundsOk 0 388 rfl).2 (by decide)) hle

private theorem tr_ab0_324_align8 {ab : AllocaId → BitVec 64} (hab : TrHab ab) :
    (ab 0 + 324#64).toNat % 8 = 0 := by
  have hmod16 : (ab 0).toNat % 16 = 12 := hab.toMod16Ok.mod16 (i := 0) (off := 12) rfl
  have h388 : (ab 0).toNat + 388 ≤ 2 ^ 64 := Nat.le_trans (hab.toBoundsOk 0 388 rfl).2 (by decide)
  rw [BitVec.toNat_add, show (324#64 : BitVec 64).toNat = 324 from rfl,
      Nat.mod_eq_of_lt (a := (ab 0).toNat + 324) (by omega)]; omega

private theorem tr_csinv_maxForwardJumps (selfSessWord : BitVec 64) (selfSession : Bool)
    (hself : (selfSessWord.truncate 32 != 0#32) = selfSession) :
    (if ConditionHolds .EQ (AtomSep.subPState (BitVec.truncate 32 selfSessWord) 0#32)
     then BitVec.zeroExtend 64 25000#32 else ~~~(0 : BitVec 64)) =
    BitVec.ofNat 64 (trMaxForwardJumps selfSession) := by
  rw [AtomSep.conditionHolds_EQ_subPState]; cases selfSession with
  | false => rw [show BitVec.truncate 32 selfSessWord = 0#32 by simpa [bne_iff_ne] using hself]; decide
  | true =>
    rw [beq_eq_false_iff_ne.mpr (show BitVec.truncate 32 selfSessWord ≠ 0#32 by simpa [bne_iff_ne] using hself)]
    decide

private theorem cst16_off120_u128_eq (p : BitVec 64) :
    AtomSep.ptsToU128 p .full (word128OfBytesLE cst16_off120Atom.bytes 0) =
    ptsTo p .full (leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + 20#64)) := by
  dsimp only [AtomSep.ptsToU128]
  rw [show leBytes128 (word128OfBytesLE cst16_off120Atom.bytes 0) = cst16_off120Atom.bytes by decide,
    show cst16_off120Atom.bytes = leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + 20#64) by
      rw [← cst16_off120_le128]; decide]

private theorem tr_pack_sr20_27 (sr : Fin 32 → BitVec 8) :
    BitVec.truncate 64 (((BitVec.zeroExtend 64 (w32 sr 23) |||
        BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (sr 27)) <<< 32) ++ w64 sr 15) >>> (40 % 64)) = w64 sr 20 := by
  apply bv64_eq_of_le; rw [le64_w64]; dsimp only [w64, w32]; close_le_eq

private theorem tr_ab0_split_b9 (ab : AllocaId → BitVec 64) :
    ptsToUninit (ab 0) 252 =
      (ptsToUninit (ab 0) 28 ∗ ptsToUninit (ab 0 + 28#64) 16 ∗ ptsToUninit (ab 0 + 44#64) 16 ∗
       ptsToUninit (ab 0 + 60#64) 16 ∗ ptsToUninit (ab 0 + 76#64) 8 ∗ ptsToUninit (ab 0 + 84#64) 4 ∗
       ptsToUninit (ab 0 + 88#64) 1 ∗ ptsToUninit (ab 0 + 89#64) 4 ∗ ptsToUninit (ab 0 + 93#64) 2 ∗
       ptsToUninit (ab 0 + 95#64) 8 ∗ ptsToUninit (ab 0 + 103#64) 16 ∗ ptsToUninit (ab 0 + 119#64) 1 ∗
       ptsToUninit (ab 0 + 120#64) 4 ∗ ptsToUninit (ab 0 + 124#64) 8 ∗ ptsToUninit (ab 0 + 132#64) 2 ∗
       ptsToUninit (ab 0 + 134#64) 1 ∗ ptsToUninit (ab 0 + 135#64) 4 ∗ ptsToUninit (ab 0 + 139#64) 1 ∗
       ptsToUninit (ab 0 + 140#64) 2 ∗ ptsToUninit (ab 0 + 142#64) 1 ∗ ptsToUninit (ab 0 + 143#64) 8 ∗
       ptsToUninit (ab 0 + 151#64) 1 ∗ ptsToUninit (ab 0 + 152#64) 4 ∗ ptsToUninit (ab 0 + 156#64) 7 ∗
       ptsToUninit (ab 0 + 163#64) 8 ∗ ptsToUninit (ab 0 + 171#64) 8 ∗ ptsToUninit (ab 0 + 179#64) 8 ∗
       ptsToUninit (ab 0 + 187#64) 1 ∗ ptsToUninit (ab 0 + 188#64) 8 ∗ ptsToUninit (ab 0 + 196#64) 4 ∗
       ptsToUninit (ab 0 + 200#64) 4 ∗ ptsToUninit (ab 0 + 204#64) 24 ∗ ptsToUninit (ab 0 + 228#64) 8 ∗
       ptsToUninit (ab 0 + 236#64) 1 ∗ ptsToUninit (ab 0 + 237#64) 7 ∗ ptsToUninit (ab 0 + 244#64) 7 ∗
       ptsToUninit (ab 0 + 251#64) 1) := by close_uninit_split

private theorem tr_pq_empty_pack {block : BitVec 64 → Nat → SepProp}
    (statePtr : BitVec 64) (hsd344 : statePtr.toNat + 344 ≤ 2 ^ 64) :
    (ptsToU64 (statePtr + 120#64) .full 0#64 ∗ ptsToU64 (statePtr + 120#64 + 8#64) .full (BitVec.zeroExtend 64 1#32) ∗
      ptsToU64 (statePtr + 136#64) .full 0#64) ⊢ RustVecU8Own block (statePtr + 0x78#64) .full [] := by
  have h := TripleRatchetV1Common.pack_empty_vec_u8 (block := block) (statePtr + 0x78#64) (by bv_omega)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h ⊢
  rw [show BitVec.zeroExtend 64 1#32 = 1#64 by decide]; exact h

private def TrSessRest (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (sd : ProtoSessionData) : SepProp :=
  RustVecU8Own block ptr .full sd.localIdentityPublic ∗ RustVecU8Own block (ptr + 0x18#64) .full sd.remoteIdentityPublic ∗
  RustVecU8Own block (ptr + 0x60#64) .full sd.aliceBaseKey ∗ RustVecU8Own block (ptr + 0x78#64) .full sd.pqRatchetState ∗
  OptPendingPreKeyOwn block (ptr + 0xf8#64) .full sd.pendingPreKey ∗
  OptPendingKyberOwn block (ptr + 0x128#64) .full sd.pendingKyberPreKey ∗
  ptsToU32 (ptr + 0x148#64) .full sd.sessionVersion ∗ ptsToU32 (ptr + 0x14c#64) .full sd.previousCounter ∗
  ptsToU32 (ptr + 0x150#64) .full sd.remoteRegistrationId ∗ ptsToU32 (ptr + 0x154#64) .full sd.localRegistrationId

private theorem tr_sess_open (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (sd : ProtoSessionData) :
    SessionStructureOwn block ptr .full sd ⊢
      ⌜ptr.toNat + 344 ≤ 2 ^ 64⌝ ∗ RustVecU8Own block (ptr + 0x30#64) .full sd.rootKey ∗
      VecProtoChainOwn block (ptr + 0x48#64) .full sd.receiverChains ∗
      OptProtoChainOwn block (ptr + 0x90#64) .full sd.senderChain ∗ TrSessRest block ptr sd := by
  dsimp only [SessionStructureOwn, TrSessRest]; sep_perm

private theorem tr_sess_close_empty_rc (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (sd : ProtoSessionData) (hsd344 : ptr.toNat + 344 ≤ 2 ^ 64) :
    (RustVecU8Own block (ptr + 0x30#64) .full sd.rootKey ∗ VecProtoChainOwn block (ptr + 0x48#64) .full [] ∗
      OptProtoChainOwn block (ptr + 0x90#64) .full sd.senderChain ∗ TrSessRest block ptr sd) ⊢
    SessionStructureOwn block ptr .full { sd with receiverChains := [] } := by
  dsimp only [SessionStructureOwn, TrSessRest]; rw [pure_eq_emp hsd344, emp_sepConj]; sep_perm

private def TrB9Rest (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (sd : ProtoSessionData) : SepProp :=
  RustVecU8Own block (ptr + 0x18#64) .full sd.remoteIdentityPublic ∗ RustVecU8Own block (ptr + 0x30#64) .full sd.rootKey ∗
  VecProtoChainOwn block (ptr + 0x48#64) .full [] ∗ RustVecU8Own block (ptr + 0x60#64) .full sd.aliceBaseKey ∗
  OptProtoChainOwn block (ptr + 0x90#64) .full sd.senderChain ∗
  OptPendingPreKeyOwn block (ptr + 0xf8#64) .full sd.pendingPreKey ∗
  OptPendingKyberOwn block (ptr + 0x128#64) .full sd.pendingKyberPreKey ∗
  ptsToU32 (ptr + 0x148#64) .full sd.sessionVersion ∗ ptsToU32 (ptr + 0x150#64) .full sd.remoteRegistrationId ∗
  ptsToU32 (ptr + 0x154#64) .full sd.localRegistrationId

private theorem tr_b9_sess_open (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (sd : ProtoSessionData) :
    SessionStructureOwn block ptr .full { sd with receiverChains := [] } ⊢
      ⌜ptr.toNat + 344 ≤ 2 ^ 64⌝ ∗ RustVecU8Own block ptr .full sd.localIdentityPublic ∗
      RustVecU8Own block (ptr + 0x78#64) .full sd.pqRatchetState ∗
      ptsToU32 (ptr + 0x14c#64) .full sd.previousCounter ∗ TrB9Rest block ptr sd := by
  dsimp only [SessionStructureOwn, TrB9Rest]; sep_perm

private theorem tr_b9_sess_close (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (sd : ProtoSessionData) (hsd344 : ptr.toNat + 344 ≤ 2 ^ 64) :
    (RustVecU8Own block ptr .full sd.localIdentityPublic ∗ RustVecU8Own block (ptr + 0x78#64) .full [] ∗
      ptsToU32 (ptr + 0x14c#64) .full sd.previousCounter ∗ TrB9Rest block ptr sd) ⊢
    SessionStructureOwn block ptr .full { sd with receiverChains := [], pqRatchetState := [] } := by
  dsimp only [SessionStructureOwn, TrB9Rest]; rw [pure_eq_emp hsd344, emp_sepConj]; sep_perm

private theorem tr_hrs_split (p : BitVec 64) (rcCap : Nat) (rcBuf : BitVec 64)
    (nChs : Nat) (rsTail152 : List (BitVec 8)) (h152 : rsTail152.length = 152) :
    ptsTo p .full (leBytes64 (BitVec.ofNat 64 rcCap) ++ leBytes64 rcBuf ++
        leBytes64 (BitVec.ofNat 64 nChs) ++ rsTail152) =
      (ptsTo p .full (leBytes64 (BitVec.ofNat 64 rcCap) ++ leBytes64 rcBuf ++ leBytes64 (BitVec.ofNat 64 nChs)) ∗
       ptsTo (p + 24#64) .full rsTail152) :=
  (ptsTo_join_step (by simp) (by simp [h152])).symm

private theorem tr_b9_pack_rs (block : BitVec 64 → Nat → SepProp)
    (p rcBuf : BitVec 64) (rcCap : Nat) (sd : ProtoSessionData) (selfSession : Bool)
    (optSc : Option SenderChain) (scBytes104 pad4 : List (BitVec 8))
    (hp176 : p.toNat + 176 ≤ 2 ^ 64) (hsc104 : scBytes104.length = 104) (hpad4 : pad4.length = 4)
    (hwf : ProtoReceiverChainsWf sd.receiverChains)
    (hopt : ptsTo (p + 24#64) .full scBytes104 ⊢ OptSenderChainAt (p + 24#64) .full optSc) :
    (ptsTo p .full (leBytes64 (BitVec.ofNat 64 rcCap) ++ leBytes64 rcBuf ++
        leBytes64 (BitVec.ofNat 64 sd.receiverChains.length) ++
        (scBytes104 ++ CryptoGames.HMAC.keyToBytes32 (bytesToKey32 sd.rootKey) ++
          leBytes64 (BitVec.ofNat 64 (trMaxForwardJumps selfSession)) ++ leBytes32 sd.previousCounter ++ pad4)) ∗
      VecProtoChainHeap block rcCap rcBuf sd.receiverChains) ⊢
    RatchetStateOwn block p .full
      ⟨bytesToKey32 sd.rootKey, optSc, sd.receiverChains.filterMap protoReceiverChainDecode?,
       sd.previousCounter, trMaxForwardJumps selfSession⟩ := by
  have hsplit : ptsTo p .full (leBytes64 (BitVec.ofNat 64 rcCap) ++ leBytes64 rcBuf ++
        leBytes64 (BitVec.ofNat 64 sd.receiverChains.length) ++
        (scBytes104 ++ CryptoGames.HMAC.keyToBytes32 (bytesToKey32 sd.rootKey) ++
          leBytes64 (BitVec.ofNat 64 (trMaxForwardJumps selfSession)) ++ leBytes32 sd.previousCounter ++ pad4)) =
      (ptsTo p .full (leBytes64 (BitVec.ofNat 64 rcCap) ++ leBytes64 rcBuf ++
          leBytes64 (BitVec.ofNat 64 sd.receiverChains.length)) ∗
       ptsTo (p + 24#64) .full scBytes104 ∗ ptsTo (p + 128#64) .full (CryptoGames.HMAC.keyToBytes32 (bytesToKey32 sd.rootKey)) ∗
       ptsToU64 (p + 160#64) .full (BitVec.ofNat 64 (trMaxForwardJumps selfSession)) ∗
       ptsToU32 (p + 168#64) .full sd.previousCounter ∗ ptsTo (p + 172#64) .full pad4) := by
    dsimp only [ptsToU32, ptsToU64]; simp only [← AtomSep.sepConj_assoc]
    repeat' (rw [ptsTo_join_step (by simp [hsc104]) (by simp [hsc104, hpad4])]; try simp only [List.append_assoc])
  rw [hsplit]; dsimp only [RatchetStateOwn]; rw [map_ofReceiverChain_filterMap hwf]
  refine Entails.trans ?_ (sepExists_intro _ pad4); rw [pure_eq_emp ⟨hp176, hpad4⟩, emp_sepConj]
  refine Entails.trans ?_ (sepConj_mono_left _ (vecProtoChainOwn_of_bytes block p rcCap rcBuf sd.receiverChains (by bv_omega)))
  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ hopt))
  simp only [BitVec.ofNat, OfNat.ofNat]; sep_perm

private theorem tr_opt_sc_none (p : BitVec 64) (tail100 : List (BitVec 8))
    (hp : p.toNat + 104 ≤ 2 ^ 64) (ht100 : tail100.length = 100) :
    ptsTo p .full (leBytes32 0#32 ++ tail100) ⊢ OptSenderChainAt p .full none := by
  dsimp only [OptSenderChainAt]; rw [ptsTo_append (by simp [ht100]), len_le32]
  refine Entails.trans ?_ (sepExists_intro _ tail100)
  rw [pure_eq_emp ⟨hp, ht100⟩, emp_sepConj]; dsimp only [ptsToU32]; sep_perm

private theorem tr_opt_sc_some (p : BitVec 64) (ch : ProtoChainData) (srPk : PublicKey)
    (ckData : ProtoChainKeyData) (hp : p.toNat + 104 ≤ 2 ^ 64) (hsk32 : ch.senderRatchetKeyPrivate.length = 32) :
    ptsTo p .full (leBytes32 1#32 ++ srPk.bytes.toList ++ clampScalarBytes ch.senderRatchetKeyPrivate ++
      CryptoGames.HMAC.keyToBytes32 (bytesToKey32 ckData.key) ++ leBytes32 ckData.index) ⊢
    OptSenderChainAt p .full
      (some ⟨⟨srPk, ⟨⟨clampScalarBytes ch.senderRatchetKeyPrivate, by simp [clampScalarBytes, hsk32]⟩⟩⟩,
             ⟨bytesToKey32 ckData.key, ckData.index⟩⟩) := by
  have hcl32 : (clampScalarBytes ch.senderRatchetKeyPrivate).length = 32 := by simp [clampScalarBytes, hsk32]
  have hsp : ptsTo p .full (leBytes32 1#32 ++ srPk.bytes.toList ++ clampScalarBytes ch.senderRatchetKeyPrivate ++
      CryptoGames.HMAC.keyToBytes32 (bytesToKey32 ckData.key) ++ leBytes32 ckData.index) =
      (ptsToU32 p .full 1#32 ∗ ptsTo (p + 4#64) .full srPk.bytes.toList ∗
       ptsTo (p + 36#64) .full (clampScalarBytes ch.senderRatchetKeyPrivate) ∗
       ptsTo (p + 68#64) .full (CryptoGames.HMAC.keyToBytes32 (bytesToKey32 ckData.key)) ∗
       ptsToU32 (p + 100#64) .full ckData.index) := by
    dsimp only [ptsToU32]; simp only [← AtomSep.sepConj_assoc]
    repeat' (rw [ptsTo_join_step (by simp [hcl32]) (by simp [hcl32])]; try simp only [List.append_assoc])
  rw [hsp]; dsimp only [OptSenderChainAt, KeyPairAt, PublicKeyAt, PrivateKeyAt, ChainKeyAt]
  rw [pure_eq_emp hp, pure_eq_emp (show (p + 4#64).toNat + 64 ≤ 2 ^ 64 by bv_omega),
      pure_eq_emp (show (p + 4#64).toNat + 32 ≤ 2 ^ 64 by bv_omega),
      pure_eq_emp (show (p + 4#64 + 32#64).toNat + 32 ≤ 2 ^ 64 by bv_omega),
      pure_eq_emp (show (p + 0x44#64).toNat + 36 ≤ 2 ^ 64 by bv_omega)]
  simp only [emp_sepConj, BitVec.add_assoc, BitVec.reduceAdd, List.Vector.toList]; sep_perm

private abbrev cst3a0 (pl : LinkPlacement) : SepProp :=
  ptsTo (pl.atomAddr cst16_off3a0AtomId) .discarded cst16_off120Atom.bytes

private abbrev trPqUninit (block : BitVec 64 → Nat → SepProp) (pqCap : Nat) (pqBuf : BitVec 64) : SepProp :=
  if pqCap = 0 then emp else ptsToUninit pqBuf pqCap ∗ block pqBuf pqCap

private abbrev rs176Bytes (sd : ProtoSessionData) (rcCap : Nat) (rcBuf : BitVec 64)
    (rsTail152 : List (BitVec 8)) : List (BitVec 8) :=
  leBytes64 (BitVec.ofNat 64 rcCap) ++ leBytes64 rcBuf ++
  leBytes64 (BitVec.ofNat 64 sd.receiverChains.length) ++ rsTail152

private abbrev TrRsPack (block : BitVec 64 → Nat → SepProp) (sd : ProtoSessionData) (selfSession : Bool)
    (rcCap : Nat) (rcBuf : BitVec 64) (rsTail152 : List (BitVec 8)) (optSc : Option SenderChain) : Prop :=
  ∀ p : BitVec 64, p.toNat + 176 ≤ 2 ^ 64 → ProtoReceiverChainsWf sd.receiverChains →
    (ptsTo p .full (rs176Bytes sd rcCap rcBuf rsTail152) ∗ VecProtoChainHeap block rcCap rcBuf sd.receiverChains) ⊢
    RatchetStateOwn block p .full
      ⟨bytesToKey32 sd.rootKey, optSc, sd.receiverChains.filterMap protoReceiverChainDecode?,
       sd.previousCounter, trMaxForwardJumps selfSession⟩

private abbrev trReach {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64)
    (sretPtr statePtr selfSessWord x2 x3 x4 : BitVec 64) (sd : ProtoSessionData) (selfSession : Bool)
    (pa sa pn sln sn : Nat) (bid : Nat) (args : List VDec.IR.Val) (P : SepProp) : Prop :=
  IRReaches tripleRatchetFromSessIR (trCallees m statePtr sd) ab
    (trPost m ab sretPtr statePtr selfSessWord x2 x3 x4 sd selfSession pa sa pn sln sn) bid args P
    (tailPost := trTailPost m sretPtr statePtr selfSessWord x2 x3 x4 sd selfSession pa sa pn sln sn)

private abbrev trErrCore {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64) (sretPtr statePtr : BitVec 64)
    (sd : ProtoSessionData) (pa sa pqCap : Nat) (pqBuf : BitVec 64) : SepProp :=
  ptsToUninit sretPtr 264 ∗ SessionStructureOwn m.Block statePtr .full (trSessionAfter sd) ∗
  VecProtoChainOwn m.Block (ab 0 + 28#64) .full sd.receiverChains ∗
  trPqUninit m.Block pqCap pqBuf ∗ m.Heap pa sa ∗ cst3a0 pl

private abbrev trLiveCore {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64) (sretPtr statePtr : BitVec 64)
    (sd : ProtoSessionData) (pa sa rcCap pqCap : Nat) (rcBuf pqBuf : BitVec 64)
    (rsTail152 : List (BitVec 8)) : SepProp :=
  ptsToUninit sretPtr 264 ∗ SessionStructureOwn m.Block statePtr .full (trSessionAfter sd) ∗
  ptsTo (ab 0 + 28#64) .full (rs176Bytes sd rcCap rcBuf rsTail152) ∗
  VecProtoChainHeap m.Block rcCap rcBuf sd.receiverChains ∗
  PqTail m.Block pqCap pqBuf sd.pqRatchetState ∗ m.Heap pa sa ∗ cst3a0 pl

/-! ## 2. Factored `LowIR` Stage Proofs -/

section TrProofs
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {m : MallocngIface onExit pl} {ab : AllocaId → BitVec 64}
  {sretPtr statePtr selfSessWord x2 x3 x4 : BitVec 64}
  {sd : ProtoSessionData} {selfSession : Bool} {pa sa pn sln sn : Nat}

local notation "TR" => trReach m ab sretPtr statePtr selfSessWord x2 x3 x4 sd selfSession pa sa pn sln sn
local notation "TEC" => trErrCore m ab sretPtr statePtr sd pa sa
local notation "TLC" => trLiveCore m ab sretPtr statePtr sd pa sa

private theorem tr_cst3a0_eq :
    cst3a0 pl = ptsTo ((trCallees m statePtr sd).symAddr 8) .discarded cst16_off120Atom.bytes := by
  dsimp only [cst3a0]; rw [tr_symAddr_8]

private theorem tr_ret_7 (P : SepProp)
    (hP : P ⊢ TripleRatchetResultOwn m.Block sretPtr .full (trExtract sd selfSession) ∗
        SessionStructureOwn m.Block statePtr .full (trSessionAfter sd) ∗ m.Heap pa sa ∗
        cst3a0 pl ∗ ptsToUninit (ab 0) 388) : TR 7 [] P := by
  ir_enter; refine Entails.trans hP ?_
  dsimp only [trPost, trTailPost, abiCallPostSret, AtomSep.AbiSpec.frame, trFromSessionStateSpec,
    tripleRatchetFromSessIR, allocasUninit, cst3a0]
  rw [sepConj_emp]
  refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_left _ (sepExists_intro (fun pa' => ∃ₛ sa', _) pa)))
  refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_left _ (sepExists_intro _ sa)))
  rw [pure_eq_emp ⟨Nat.sub_le _ _, Nat.sub_le _ _⟩, emp_sepConj]; sep_perm

private theorem tr_pack_err20_pair64 (r : InvalidSessionReason) (w1 w2 : BitVec 64)
    (b24 b208 : List (BitVec 8)) (hsret264 : sretPtr.toNat + 264 ≤ 2 ^ 64)
    (hb24 : b24.length = 24) (hb208 : b208.length = 208) :
    (ptsTo sretPtr .full (leBytes128 (word128OfBytesLE cst16_off120Atom.bytes 0)) ∗
      ptsToU64 (sretPtr + 16#64) .full w1 ∗ ptsToU64 (sretPtr + 16#64 + 8#64) .full w2 ∗
      ptsTo (sretPtr + 32#64) .full b24 ∗ ptsTo (sretPtr + 56#64) .full b208) ⊢
      TripleRatchetResultOwn m.Block sretPtr .full (.error (.invalidSessionStructure r)) := by
  have h40 := ptsTo_join_pair64_pad24 (sretPtr + 16#64) w1 w2 b24 hb24
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h40
  refine Entails.trans ?_ (pack_tr_err20 (block := m.Block) (sretPtr := sretPtr)
    (payload40 := leBytes64 w1 ++ leBytes64 w2 ++ b24) (tail208 := b208) r hsret264 (by simp [hb24]) hb208)
  rw [← cst16_off120_le128, show sretPtr + 0x10#64 = sretPtr + 16#64 from rfl, ← h40]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

private theorem tr_err_b6 (r : InvalidSessionReason) (w1 w2 : BitVec 64)
    (hsret264 : sretPtr.toNat + 264 ≤ 2 ^ 64)
    (hextr : trExtract sd selfSession = .error (.invalidSessionStructure r)) :
    TR 6 [.i64 sretPtr, .i64 w1, .i64 w2]
      (ptsToUninit sretPtr 264 ∗ SessionStructureOwn m.Block statePtr .full (trSessionAfter sd) ∗
        m.Heap pa sa ∗ cst3a0 pl ∗ ptsToUninit (ab 0) 388) := by
  ir_enter; ir_alloca_split sretPtr, [16, 16, 24, 208]
  ir_materialize_uninit (sretPtr + 32#64), b24, hb24; ir_materialize_uninit (sretPtr + 56#64), b208, hb208
  rw [tr_cst3a0_eq (m := m) (statePtr := statePtr) (sd := sd)]; ir_steps
  rw [← tr_cst3a0_eq (m := m) (statePtr := statePtr) (sd := sd)]
  exact tr_ret_7 _ (by
    rw [hextr]; sep_rw [tr_pack_err20_pair64 r w1 w2 b24 b208 hsret264 hb24 hb208]; sep_perm)

private theorem tr_err_b5 (r : InvalidSessionReason) (w1 w2 : BitVec 64)
    (hsret264 : sretPtr.toNat + 264 ≤ 2 ^ 64)
    (hextr : trExtract sd selfSession = .error (.invalidSessionStructure r)) :
    TR 5 [.i64 sretPtr, .i64 w1, .i64 w2]
      (ptsToUninit sretPtr 264 ∗ SessionStructureOwn m.Block statePtr .full (trSessionAfter sd) ∗
        VecProtoChainOwn m.Block (ab 0 + 324#64) .full sd.receiverChains ∗
        m.Heap pa sa ∗ cst3a0 pl ∗ ptsToUninit (ab 0) 324 ∗ ptsToUninit (ab 0 + 348#64) 40) := by
  ir_enter
  refine wpOps_call_drop_vc_gen (m := m) 4 0 (ab 0 + 324#64) sd.receiverChains pa sa
    ⟨ab 0 + 324#64, sd.receiverChains, pa, sa, rfl⟩ rfl (by sep_frame; exact Entails.rfl) ?_
  refine VDec.IR.wpOps.nil (IRReaches.conseq (by
    rw [show ptsToUninit (ab 0) 388 = (ptsToUninit (ab 0) 324 ∗ ptsToUninit (ab 0 + 324#64) 24 ∗
      ptsToUninit (ab 0 + 348#64) 40) by close_uninit_split]; sep_perm) (tr_err_b6 r w1 w2 hsret264 hextr))

private theorem tr_err_b33 :
    TR 33 []
      (TripleRatchetResultOwn m.Block sretPtr .full (trExtract sd selfSession) ∗
        SessionStructureOwn m.Block statePtr .full (trSessionAfter sd) ∗
        VecProtoChainOwn m.Block (ab 0 + 28#64) .full sd.receiverChains ∗ m.Heap pa sa ∗
        cst3a0 pl ∗ ptsToUninit (ab 0) 28 ∗ ptsToUninit (ab 0 + 52#64) 336) := by
  ir_enter
  refine wpOps_call_drop_vc_gen (m := m) 4 0 (ab 0 + 28#64) sd.receiverChains pa sa
    ⟨ab 0 + 28#64, sd.receiverChains, pa, sa, rfl⟩ rfl (by sep_frame; exact Entails.rfl) ?_
  exact VDec.IR.wpOps.nil (tr_ret_7 _ (by
    rw [show ptsToUninit (ab 0) 388 = (ptsToUninit (ab 0) 28 ∗ ptsToUninit (ab 0 + 28#64) 24 ∗
      ptsToUninit (ab 0 + 52#64) 336) by close_uninit_split]; sep_perm))

private theorem tr_err_b32 (pqCap : Nat) (pqBuf : BitVec 64) (hpqBuf : pqBuf ≠ 0#64) :
    TR 32 [.i64 pqBuf, .i64 (BitVec.ofNat 64 pqCap)]
      (TripleRatchetResultOwn m.Block sretPtr .full (trExtract sd selfSession) ∗
        SessionStructureOwn m.Block statePtr .full (trSessionAfter sd) ∗
        VecProtoChainOwn m.Block (ab 0 + 28#64) .full sd.receiverChains ∗
        ptsToUninit pqBuf pqCap ∗ m.Block pqBuf pqCap ∗ m.Heap pa sa ∗
        cst3a0 pl ∗ ptsToUninit (ab 0) 28 ∗ ptsToUninit (ab 0 + 52#64) 336) := by
  ir_enter
  refine wpOps_call_dealloc_gen (m := m) 0 4 2 0 pqBuf pqCap pa sa ⟨pqBuf, pqCap, pa, sa, rfl⟩
    rfl rfl rfl hpqBuf (by sep_frame; exact Entails.rfl) ?_
  exact VDec.IR.wpOps.nil (IRReaches.conseq (by sep_perm) tr_err_b33)

private theorem tr_err_b35 (r : InvalidSessionReason) (pqCap : Nat) (pqBuf : BitVec 64)
    (payload40 : List (BitVec 8)) (hsret264 : sretPtr.toNat + 264 ≤ 2 ^ 64)
    (hpl40 : payload40.length = 40) (hpqCap63 : pqCap < 2 ^ 63) (hpqBuf : pqBuf ≠ 0#64)
    (hextr : trExtract sd selfSession = .error (.invalidSessionStructure r)) :
    TR 35 [.i64 sretPtr, .v128 (word128OfBytesLE cst16_off120Atom.bytes 0), .i64 (BitVec.ofNat 64 pqCap)]
      (ptsToUninit sretPtr 16 ∗ ptsTo (sretPtr + 16#64) .full payload40 ∗ ptsToUninit (sretPtr + 56#64) 208 ∗
        SessionStructureOwn m.Block statePtr .full (trSessionAfter sd) ∗
        VecProtoChainOwn m.Block (ab 0 + 28#64) .full sd.receiverChains ∗
        trPqUninit m.Block pqCap pqBuf ∗ m.Heap pa sa ∗ cst3a0 pl ∗
        ptsToUninit (ab 0) 20 ∗ ptsToU64 (ab 0 + 20#64) .full pqBuf ∗ ptsToUninit (ab 0 + 52#64) 336) := by
  ir_enter; ir_materialize_uninit (sretPtr + 56#64), b208, hb208; ir_steps
  have hpack : (ptsTo sretPtr .full (leBytes128 (word128OfBytesLE cst16_off120Atom.bytes 0)) ∗
      ptsTo (sretPtr + 16#64) .full payload40 ∗ ptsTo (sretPtr + 56#64) .full b208) ⊢
      TripleRatchetResultOwn m.Block sretPtr .full (trExtract sd selfSession) := by
    rw [hextr]; refine Entails.trans ?_ (pack_tr_err20 r hsret264 hpl40 hb208)
    rw [← cst16_off120_u128_eq]; sep_perm
  ir_branch_bv hnz
  · have hpq_ne : pqCap ≠ 0 := fun h0 => by subst h0; simp at hnz
    dsimp only [trPqUninit]; simp only [hpq_ne, ↓reduceIte]
    ir_alloca_reclaim (ab 0), 28, [20, 8]; ir_sep_apply hpack
    exact IRReaches.conseq (by sep_perm) (tr_err_b32 pqCap pqBuf hpqBuf)
  · have hpq_z : pqCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp (by simpa [bne_iff_ne] using hnz)
    subst hpq_z; dsimp only [trPqUninit]; simp only [↓reduceIte, emp_sepConj]
    ir_enter; ir_alloca_reclaim (ab 0), 28, [20, 8]; ir_sep_apply hpack
    exact IRReaches.conseq (by sep_perm) tr_err_b33

private theorem tr_err_b31 (r : InvalidSessionReason) (pqCap : Nat) (pqBuf w0 w1 w2 : BitVec 64) (tag : Nat)
    (hab : TrHab ab) (hsret264 : sretPtr.toNat + 264 ≤ 2 ^ 64)
    (hpqCap63 : pqCap < 2 ^ 63) (hpqBuf : pqBuf ≠ 0#64)
    (htag : tag ≤ 27) (hcopy : isSpeCopyTag tag = true) (hw2_tag : w2 = speTagBaseWord + BitVec.ofNat 64 tag)
    (hextr : trExtract sd selfSession = .error (.invalidSessionStructure r)) :
    TR 31 [.i64 w0, .i64 w1, .i64 w2, .i64 sretPtr, .i64 (BitVec.ofNat 64 pqCap), .i64 pqBuf]
      (TEC pqCap pqBuf ∗ ptsToUninit (ab 0) 28 ∗ ptsToUninit (ab 0 + 52#64) 336) := by
  dsimp only [trErrCore]; ir_enter; ir_alloca_split (ab 0 + 52#64), [272, 16, 32, 16]
  ir_steps; ir_materialize_uninit (ab 0 + 340#64), pad32, hpad32
  have h40 := ptsTo_join_u64_tail (ab 0 + 324#64 + 8#64) (w1 ||| (w0 &&& 255#64)) pad32 (by omega)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h40 ⊢; ir_sep_rw [h40]; rw [hw2_tag]
  refine wpOps_call_drop_spe_gen 5 0 (ab 0 + 324#64) tag (leBytes64 (w1 ||| (w0 &&& 255#64)) ++ pad32)
    ⟨ab 0 + 324#64, tag, _, rfl⟩ rfl ⟨tr_ab0_off_bound hab (off := 324) (len := 48) (by omega), htag, hcopy, by simp [hpad32]⟩
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) fun _ => ?_
  ir_alloca_split sretPtr, [16, 16, 24, 208]
  ir_materialize_uninit (sretPtr + 32#64), b24, hb24; ir_materialize_uninit (sretPtr + 56#64), b208, hb208
  rw [tr_cst3a0_eq (m := m) (statePtr := statePtr) (sd := sd)]; ir_steps
  rw [← tr_cst3a0_eq (m := m) (statePtr := statePtr) (sd := sd)]
  have hpack_err := tr_pack_err20_pair64 (m := m) r ((trCallees m statePtr sd).symAddr 13)
    (BitVec.zeroExtend 64 26#32) b24 b208 hsret264 hb24 hb208
  rw [← hextr] at hpack_err
  ir_branch_bv hz
  · have hpq_z : pqCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp (by simpa using hz)
    subst hpq_z; dsimp only [trPqUninit]; simp only [↓reduceIte, emp_sepConj]
    ir_alloca_reclaim (ab 0 + 52#64), 336, [272, 48, 16]; ir_sep_apply hpack_err
    exact IRReaches.conseq (by sep_perm) tr_err_b33
  · have hpq_ne : pqCap ≠ 0 := fun h0 => by subst h0; simp at hz
    dsimp only [trPqUninit]; simp only [hpq_ne, ↓reduceIte]
    ir_alloca_reclaim (ab 0 + 52#64), 336, [272, 48, 16]; ir_sep_apply hpack_err
    exact IRReaches.conseq (by sep_perm) (tr_err_b32 pqCap pqBuf hpqBuf)

private theorem tr_b25_ok (rcCap pqCap : Nat) (rcBuf pqBuf : BitVec 64)
    (rsTail152 pad22r : List (BitVec 8)) (optSc : Option SenderChain)
    (locPk : PublicKey) (remIk : CryptoGames.LibsignalSession.IdentityKey) (lk rk : Fin 32 → BitVec 8)
    (hab : TrHab ab) (hsret264 : sretPtr.toNat + 264 ≤ 2 ^ 64) (hrsTail152 : rsTail152.length = 152)
    (hpad22r : pad22r.length = 22) (hpq : PqVecOk pqCap pqBuf sd.pqRatchetState)
    (hlk_eq : locPk.bytes.toList = List.ofFn lk) (hrk_rem_eq : remIk.publicKey.bytes.toList = List.ofFn rk)
    (hextr : trExtract sd selfSession =
      .ok ⟨⟨bytesToKey32 sd.rootKey, optSc, sd.receiverChains.filterMap protoReceiverChainDecode?,
            sd.previousCounter, trMaxForwardJumps selfSession⟩, sd.pqRatchetState, ⟨locPk⟩, remIk⟩)
    (hrcWf : ProtoReceiverChainsWf sd.receiverChains)
    (hrsPack : TrRsPack m.Block sd selfSession rcCap rcBuf rsTail152 optSc) :
    TR 25
      [.i64 (BitVec.zeroExtend 64 (w32 lk 9)), .i64 (w64 rk 6),
       .i64 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (lk 7))),
       .i64 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (lk 8))), .i64 (w64 rk 14),
       .i64 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (w16 lk 4))),
       .i64 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (w16 lk 13))),
       .i64 (BitVec.zeroExtend 64 (w32 lk 0)), .i64 sretPtr, .i64 (BitVec.ofNat 64 pqCap)]
      (TLC rcCap pqCap rcBuf pqBuf rsTail152 ∗
        ptsToU32 (ab 0) .full (BitVec.zeroExtend 32 (lk 6)) ∗ ptsToU64 (ab 0 + 4#64) .full (w64 lk 15) ∗
        ptsToU64 (ab 0 + 12#64) .full (BitVec.ofNat 64 sd.pqRatchetState.length) ∗
        ptsToU64 (ab 0 + 12#64 + 8#64) .full pqBuf ∗ ptsToU64 (ab 0 + 204#64) .full (w64 lk 23) ∗
        ptsToU8 (ab 0 + 212#64) .full (BitVec.truncate 8 (BitVec.zeroExtend 32 (lk 31))) ∗
        ptsToUninit (ab 0 + 213#64) 7 ∗ ptsToU32 (ab 0 + 220#64) .full (w32 rk 0) ∗
        AtomSep.ptsToU16 (ab 0 + 224#64) .full (BitVec.truncate 16 (BitVec.zeroExtend 32 (w16 rk 4))) ∗
        ptsToUninit (ab 0 + 226#64) 74 ∗ ptsToU64 (ab 0 + 300#64) .full (w64 rk 22) ∗
        AtomSep.ptsToU16 (ab 0 + 308#64) .full (BitVec.truncate 16 (BitVec.zeroExtend 32 (w16 rk 30))) ∗
        ptsToUninit (ab 0 + 310#64) 14 ∗
        ptsToU64 (ab 0 + 324#64) .full ((8#64 &&& 281474976710655#64 ||| 9223372036854775808#64) + 12#64) ∗
        ptsToU64 (ab 0 + 324#64 + 8#64) .full ((trCallees m statePtr sd).symAddr 10) ∗
        ptsToU64 (ab 0 + 340#64) .full (BitVec.zeroExtend 64 27#32) ∗
        ptsToU64 (ab 0 + 326#64 + 22#64) .full (w64 rk 22) ∗
        AtomSep.ptsToU16 (ab 0 + 326#64 + 30#64) .full (w16 rk 30) ∗
        ptsTo (ab 0 + 324#64 + 0x22#64) .full pad22r ∗ ptsToUninit (ab 0 + 380#64) 8) := by
  dsimp only [trLiveCore, rs176Bytes]; ir_enter; ir_steps
  ir_sep_rw [ptsTo_split_n (ab 0 + 324#64 + 0x22#64) .full 14 pad22r (by omega) (by omega)]
  have hspe := ptsTo_join_spe40 (ab 0 + 332#64) ((trCallees m statePtr sd).symAddr 10)
    (BitVec.zeroExtend 64 27#32) (w64 rk 22) (w16 rk 30) (pad22r.take 14) (by simp [hpad22r])
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hspe ⊢; ir_sep_rw [hspe]
  ir_sep_rw [show ptsToU64 (ab 0 + 324#64) .full ((8#64 &&& 281474976710655#64 ||| 9223372036854775808#64) + 12#64) =
    ptsToU64 (ab 0 + 324#64) .full (speTagBaseWord + BitVec.ofNat 64 20) by rfl]
  refine wpOps_call_drop_spe_gen 5 0 (ab 0 + 324#64) 20
    (leBytes64 ((trCallees m statePtr sd).symAddr 10) ++ leBytes64 (BitVec.zeroExtend 64 27#32) ++
     leBytes64 (w64 rk 22) ++ leBytes16 (w16 rk 30) ++ pad22r.take 14)
    ⟨ab 0 + 324#64, 20, _, rfl⟩ rfl
    ⟨tr_ab0_off_bound hab (off := 324) (len := 48) (by omega), by omega, by decide, by simp [hpad22r]⟩
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) fun _ => ?_
  ir_alloca_split (ab 0 + 324#64), [8, 2, 38]
  set rs176 := rs176Bytes sd rcCap rcBuf rsTail152
  have hrs176_len : rs176.length = 176 := by simp [rs176, hrsTail152]
  ir_sep_rw [ptsTo_split_11q (ab 0 + 28#64) .full rs176 hrs176_len]
  ir_alloca_split sretPtr, [32, 32, 32, 32, 32, 16, 16, 8, 4, 2, 1, 8, 8, 8, 1, 4, 2, 8, 8, 8, 2]
  ir_steps; ir_enter; ir_steps
  ir_sep_rw [← ptsTo_split_11q (ab 0 + 28#64) .full rs176 hrs176_len]
  ir_sep_rw [← ptsTo_split_11q sretPtr .full rs176 hrs176_len]
  simp only [le16_pack_loc45, trunc8_lsr48_loc6, pack_loc7_14, trunc8_zext32, trunc16_zext32]
  ir_join_key ptsTo_split_loc_out, (sretPtr + 200#64), lk, hlk_eq
  ir_join_key ptsTo_split_rem, (sretPtr + 232#64), rk, hrk_rem_eq
  ir_alloca_reclaim (ab 0), 388, [4, 8, 8, 8, 176, 8, 1, 7, 4, 2, 74, 8, 2, 14, 8, 2, 38, 8, 8]
  exact tr_ret_7 _ (by
    rw [hextr]; dsimp only [TripleRatchetResultOwn, TripleRatchetOwn, IdentityKeyAt, PublicKeyAt]
    have hpq_pack := vec_open_close (block := m.Block) (sretPtr + 0xb0#64) pqCap pqBuf sd.pqRatchetState ⟨by bv_omega, hpq⟩
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpq_pack
    rw [pure_eq_emp hsret264, pure_eq_emp (show (sretPtr + 0xc8#64).toNat + 32 ≤ 2 ^ 64 by bv_omega),
      pure_eq_emp (show (sretPtr + 0xe8#64).toNat + 32 ≤ 2 ^ 64 by bv_omega), emp_sepConj, emp_sepConj, emp_sepConj]
    refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_left _ (hrsPack sretPtr (by bv_omega) hrcWf)))
    refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_left _ hpq_pack)))
    simp only [BitVec.add_assoc, BitVec.ofNat, OfNat.ofNat]; sep_perm)

private theorem tr_b20_ok (rcCap pqCap : Nat) (rcBuf pqBuf : BitVec 64)
    (rsTail152 pad7 : List (BitVec 8)) (optSc : Option SenderChain) (locPk : PublicKey) (lk : Fin 32 → BitVec 8)
    (hab : TrHab ab) (hsret264 : sretPtr.toNat + 264 ≤ 2 ^ 64) (hrsTail152 : rsTail152.length = 152)
    (hpad7 : pad7.length = 7) (hpq : PqVecOk pqCap pqBuf sd.pqRatchetState) (hrk32 : sd.rootKey.length = 32)
    (hoptSc : protoOptSenderChainDecode sd.senderChain = .ok optSc)
    (hloc : decodeIdentityKey sd.localIdentityPublic = .ok ⟨locPk⟩) (hlk_eq : locPk.bytes.toList = List.ofFn lk)
    (hsessAfter : trSessionAfter sd = { sd with receiverChains := [], pqRatchetState := [] })
    (hrsPack : TrRsPack m.Block sd selfSession rcCap rcBuf rsTail152 optSc)
    (hrcs : (∃ tr, trExtract sd selfSession = .ok tr) → ProtoReceiverChainsWf sd.receiverChains) :
    TR 20
      [.i64 (BitVec.ofNat 64 sd.pqRatchetState.length), .i64 pqBuf, .i64 statePtr, .i64 sretPtr,
       .i64 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (lk 8))), .i64 (BitVec.ofNat 64 pqCap)]
      (TLC rcCap pqCap rcBuf pqBuf rsTail152 ∗ ptsToUninit (ab 0) 28 ∗ ptsToUninit (ab 0 + 204#64) 120 ∗
        ptsToU8 (ab 0 + 324#64) .full 0#8 ∗ ptsTo (ab 0 + 325#64) .full (List.ofFn lk) ∗
        ptsTo (ab 0 + 357#64) .full pad7 ∗ ptsToUninit (ab 0 + 364#64) 24) := by
  have ⟨hpqLenLe, hpqCap63, hpqBuf, hpqBufBnd⟩ := hpq
  dsimp only [trLiveCore, rs176Bytes]
  have hrk_beq : (sd.rootKey.length == 32) = true := beq_iff_eq.mpr hrk32
  have hrem_field : (trSessionAfter sd).remoteIdentityPublic = sd.remoteIdentityPublic := by rw [hsessAfter]
  ir_enter
  ir_sep_apply (sessionStructureOwn_remIk_len_lt (block := m.Block) (statePtr := statePtr) (sd := trSessionAfter sd))
  ir_pure_left hrem63
  ir_sep_rw [ptsTo_split_loc_in (ab 0 + 325#64) .full lk]
  ir_alloca_split (ab 0), [4, 8, 16]; ir_alloca_split (ab 0 + 204#64), [8, 1, 111]; ir_steps
  ir_sep_rw [← ptsTo_split_loc_in (ab 0 + 325#64) .full lk]
  ir_alloca_reclaim (ab 0 + 324#64), 64, [1, 32, 7, 24]; ir_alloca_split (ab 0 + 324#64), [56, 8]
  refine wpOps_call_remik_gen 1 0 38 (ab 0 + 324#64) statePtr (trSessionAfter sd) ⟨ab 0 + 324#64, rfl⟩
    rfl rfl ⟨tr_ab0_324_align8 hab, tr_ab0_off_bound hab (off := 324) (len := 56) (by omega), hrem63⟩
    (by sep_frame; exact Entails.rfl) ?_
  rw [hrem_field]
  have hrs_split := tr_hrs_split (ab 0 + 28#64) rcCap rcBuf sd.receiverChains.length rsTail152 hrsTail152
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hrs_split
  have herr_rem : ∀ (pl40 : List (BitVec 8)), pl40.length = 40 →
      trExtract sd selfSession = .error (.invalidSessionStructure .missingRemoteIdentity) →
      TR 35 [.i64 sretPtr, .v128 (word128OfBytesLE cst16_off120Atom.bytes 0), .i64 (BitVec.ofNat 64 pqCap)]
        (ptsToUninit sretPtr 16 ∗ ptsTo (sretPtr + 16#64) .full pl40 ∗ ptsToUninit (sretPtr + 56#64) 208 ∗
          SessionStructureOwn m.Block statePtr .full (trSessionAfter sd) ∗
          ptsTo (ab 0 + 28#64) .full (leBytes64 (BitVec.ofNat 64 rcCap) ++ leBytes64 rcBuf ++
            leBytes64 (BitVec.ofNat 64 sd.receiverChains.length)) ∗
          VecProtoChainHeap m.Block rcCap rcBuf sd.receiverChains ∗
          PqTail m.Block pqCap pqBuf sd.pqRatchetState ∗ m.Heap pa sa ∗ cst3a0 pl ∗
          ptsToUninit (ab 0) 20 ∗ ptsToU64 (ab 0 + 20#64) .full pqBuf ∗ ptsToUninit (ab 0 + 52#64) 336) :=
    fun pl40 hpl40 hextr => by
      refine IRReaches.bupd (Entails.trans (by sep_frame; exact Entails.rfl)
        (Entails.trans (sepConj_mono_left _ (pq_vec_forget_bupd pqCap pqBuf sd.pqRatchetState hpqLenLe hpqBufBnd))
          (bupd_frame_r _ _))) ?_
      ir_sep_apply (vecProtoChainOwn_of_bytes m.Block (ab 0 + 28#64) rcCap rcBuf
        sd.receiverChains (tr_ab0_off_bound hab (off := 28) (len := 24) (by omega)))
      exact IRReaches.conseq (by dsimp only [trPqUninit]; sep_perm)
        (tr_err_b35 .missingRemoteIdentity pqCap pqBuf pl40 hsret264 hpl40 hpqCap63 hpqBuf hextr)
  cases hrem_dec : protoRemoteIkDecode sd.remoteIdentityPublic with
  | error eRem =>
    have hextr : trExtract sd selfSession = .error (.invalidSessionStructure .missingRemoteIdentity) := by
      unfold trExtract; simp [hrk_beq, hoptSc, hloc, hrem_dec]
    dsimp only [RemoteIkExactResultOwn]; ir_exists pad7r; ir_exists tail32r; ir_pure_left ⟨_, hpad7r, htail32r⟩
    ir_steps; ir_branch_bv hne
    · exfalso; revert hne; decide
    · ir_enter; ir_alloca_split sretPtr, [16, 16, 24, 208]
      rw [tr_cst3a0_eq (m := m) (statePtr := statePtr) (sd := sd)]; ir_steps
      rw [← tr_cst3a0_eq (m := m) (statePtr := statePtr) (sd := sd)]
      ir_materialize_uninit (sretPtr + 32#64), b24, hb24; ir_sep_rw [hrs_split]
      ir_alloca_reclaim (ab 0), 20, [4, 8, 8]
      ir_alloca_reclaim (ab 0 + 52#64), 336, [152, 8, 1, 111, 1, 7, 8, 8, 32, 8]
      have h40o := ptsTo_join_pair64_pad24 (sretPtr + 16#64)
        (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_310Atom.id) 27#64 b24 hb24
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h40o; ir_sep_rw [h40o]
      exact IRReaches.conseq (by simp only [BitVec.add_assoc]; sep_perm)
        (herr_rem (leBytes64 (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_310Atom.id) ++ leBytes64 27#64 ++ b24)
          (by simp [hb24]) hextr)
  | ok optRem =>
    cases optRem with
    | none =>
      have hextr : trExtract sd selfSession = .error (.invalidSessionStructure .missingRemoteIdentity) := by
        unfold trExtract; simp [hrk_beq, hoptSc, hloc, hrem_dec]
      dsimp only [RemoteIkExactResultOwn]; ir_exists pad54; ir_pure_left ⟨_, hpad54⟩; ir_steps; ir_branch_bv hne
      · ir_enter
        rcases list_eq_ofFn_32 (show (pad54.take 32).length = 32 by simp [hpad54]) with ⟨t32, ht32⟩
        ir_sep_rw [show ptsTo (ab 0 + 324#64 + 2#64) .full pad54 =
          (ptsTo (ab 0 + 326#64) .full (List.ofFn t32) ∗ ptsTo (ab 0 + 358#64) .full (pad54.drop 32)) by
          rw [ptsTo_split_n _ .full 32 pad54 (by omega) (by omega), ht32]; simp only [BitVec.add_assoc, BitVec.reduceAdd]]
        ir_sep_rw [ptsTo_split_rem (ab 0 + 326#64) .full t32]
        ir_alloca_split (ab 0 + 213#64), [7, 4, 2, 26, 4, 2, 18, 4, 20, 8, 2, 14]
        ir_steps; ir_alloca_reclaim (ab 0 + 324#64), 16, [1, 1, 4, 2, 8]; ir_steps; ir_branch_bv hbz
        · ir_enter
          set b24_src := leBytes64 ((trCallees m statePtr sd).symAddr 10) ++
            leBytes64 (BitVec.zeroExtend 64 27#32) ++ leBytes64 (w64 t32 22)
          have h332 := ptsTo_join_u64_3 (ab 0 + 332#64)
            ((trCallees m statePtr sd).symAddr 10) (BitVec.zeroExtend 64 27#32) (w64 t32 22)
          simp only [BitVec.add_assoc, BitVec.reduceAdd] at h332 ⊢; ir_sep_rw [h332]
          ir_sep_rw [ptsTo_reslice_b24 (ab 0 + 332#64) b24_src (by simp [b24_src])]
          simp only [BitVec.add_assoc]; ir_alloca_split sretPtr, [16, 4, 2, 8, 8, 18, 208]
          rw [tr_cst3a0_eq (m := m) (statePtr := statePtr) (sd := sd)]; ir_steps
          rw [← tr_cst3a0_eq (m := m) (statePtr := statePtr) (sd := sd)]
          ir_materialize_uninit (sretPtr + 38#64), b18, hb18; ir_sep_rw [hrs_split]
          ir_alloca_reclaim (ab 0), 20, [4, 8, 8]
          ir_alloca_reclaim (ab 0 + 52#64), 336,
            [152, 8, 1, 7, 4, 2, 26, 4, 2, 18, 4, 20, 8, 2, 14, 8, 4, 2, 8, 8, 2, 2, 22, 8]
          rw [trunc16_zext32]
          let pl40 := leBytes32 (word32OfBytesLE (b24_src.take 4) 0) ++ leBytes16 (word16OfBytesLE ((b24_src.drop 4).take 2) 0) ++
            leBytes64 (word64OfBytesLE ((b24_src.drop 6).take 8) 0) ++ leBytes64 (word64OfBytesLE ((b24_src.drop 14).take 8) 0) ++ b18
          have hpl40 := ptsTo_join_b36_pl40 (sretPtr + 16#64)
            (word32OfBytesLE (b24_src.take 4) 0) (word16OfBytesLE ((b24_src.drop 4).take 2) 0)
            (word64OfBytesLE ((b24_src.drop 6).take 8) 0) (word64OfBytesLE ((b24_src.drop 14).take 8) 0) b18 hb18
          simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpl40; ir_sep_rw [hpl40]
          exact IRReaches.conseq (by sep_perm) (herr_rem pl40 (by simp [pl40, hb18]) hextr)
        · exfalso; revert hbz; decide
      · exfalso; revert hne; decide
    | some remIk =>
      have hextr : trExtract sd selfSession =
          .ok ⟨⟨bytesToKey32 sd.rootKey, optSc, sd.receiverChains.filterMap protoReceiverChainDecode?,
                sd.previousCounter, trMaxForwardJumps selfSession⟩, sd.pqRatchetState, ⟨locPk⟩, remIk⟩ := by
        unfold trExtract; simp [hrk_beq, hoptSc, hloc, hrem_dec]
      have hrcWf : ProtoReceiverChainsWf sd.receiverChains := hrcs ⟨_, hextr⟩
      rcases list_eq_ofFn_32 (show remIk.publicKey.bytes.toList.length = 32 by simp) with ⟨rk, hrk_rem_eq⟩
      dsimp only [RemoteIkExactResultOwn, IdentityKeyAt, PublicKeyAt]
      ir_exists pad22r; ir_pure_left ⟨_, hpad22r⟩; ir_pure_left _; ir_steps; ir_branch_bv hne
      · ir_enter
        ir_sep_rw [show ptsTo (ab 0 + 324#64 + 2#64) .full remIk.publicKey.bytes.toList =
          ptsTo (ab 0 + 326#64) .full (List.ofFn rk) by rw [hrk_rem_eq]; simp only [BitVec.add_assoc, BitVec.reduceAdd]]
        ir_sep_rw [ptsTo_split_rem (ab 0 + 326#64) .full rk]
        ir_alloca_split (ab 0 + 213#64), [7, 4, 2, 74, 8, 2, 14]
        ir_steps; ir_alloca_reclaim (ab 0 + 324#64), 16, [1, 1, 4, 2, 8]; ir_steps; ir_branch_bv hbz
        · exfalso; revert hbz; decide
        · exact IRReaches.conseq (by dsimp only [trLiveCore, rs176Bytes]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
            (tr_b25_ok rcCap pqCap rcBuf pqBuf rsTail152 pad22r optSc locPk remIk lk rk hab hsret264 hrsTail152
              hpad22r hpq hlk_eq hrk_rem_eq hextr hrcWf hrsPack)
      · exfalso; revert hne; decide

private theorem tr_b11_after_call (rcCap pqCap : Nat) (rcBuf pqBuf : BitVec 64)
    (rsTail152 : List (BitVec 8)) (optSc : Option SenderChain)
    (hab : TrHab ab) (hsret264 : sretPtr.toNat + 264 ≤ 2 ^ 64) (hrsTail152 : rsTail152.length = 152)
    (hpq : PqVecOk pqCap pqBuf sd.pqRatchetState) (hrk32 : sd.rootKey.length = 32)
    (hoptSc : protoOptSenderChainDecode sd.senderChain = .ok optSc)
    (hsessAfter : trSessionAfter sd = { sd with receiverChains := [], pqRatchetState := [] })
    (hrsPack : TrRsPack m.Block sd selfSession rcCap rcBuf rsTail152 optSc)
    (hrcs : (∃ tr, trExtract sd selfSession = .ok tr) → ProtoReceiverChainsWf sd.receiverChains)
    {onRet onTailRet : List VDec.IR.Val → SepProp → Prop} (env : List VDec.IR.Val)
    (h28 : VDec.IR.envGet env 27 = .i64 (BitVec.ofNat 64 sd.pqRatchetState.length))
    (h27 : VDec.IR.envGet env 26 = .i64 pqBuf) (h26 : VDec.IR.envGet env 25 = .i64 statePtr)
    (h25 : VDec.IR.envGet env 24 = .i64 sretPtr) (h24 : VDec.IR.envGet env 23 = .i64 (BitVec.ofNat 64 pqCap)) :
    VDec.IR.wpOps (trCallees m statePtr sd) ab
      [.pure (.allocaAddr 0 388) [], .pure (.const64 0xffffffffffffffc0#64) [],
       .pure .add64 [1, 0], .load .B8 false false 0,
       .pure (.allocaAddr 0 388) [], .pure (.const64 0xffffffffffffffc9#64) [],
       .pure .add64 [1, 0], .load .B8 false false 0,
       .pure (.const32 0x1#32) [], .pure .sub32 [5, 0], .pure .subFlags32 [6, 1],
       .pure .zext32to64 [3], .pure .zext32to64 [4]]
      env
      (TLC rcCap pqCap rcBuf pqBuf rsTail152 ∗ ptsToUninit (ab 0) 28 ∗ ptsToUninit (ab 0 + 204#64) 120 ∗
        CurvePubKeyResultOwn (ab 0 + 324#64) .full (PublicKey.deserialize sd.localIdentityPublic) ∗
        ptsToUninit (ab 0 + 364#64) 24)
      (fun env' P' => VDec.IR.wpTerm (trCallees m statePtr sd) (fun bid args Q => TR bid args Q)
        onRet (.condBr (.flags .NE 2) 20 [40, 39, 38, 37, 1, 36] 12 [0, 37, 36, 39]) env' P'
        tripleRatchetFromSessIR.allocas ab onTailRet) := by
  have ⟨hpqLenLe, hpqCap63, hpqBuf, hpqBufBnd⟩ := hpq
  dsimp only [trLiveCore, rs176Bytes]
  have hrk_beq : (sd.rootKey.length == 32) = true := beq_iff_eq.mpr hrk32
  cases hdes_loc : PublicKey.deserialize sd.localIdentityPublic with
  | ok locPk =>
    have hloc_ik : decodeIdentityKey sd.localIdentityPublic = .ok ⟨locPk⟩ := by simp [decodeIdentityKey, hdes_loc]; rfl
    rcases list_eq_ofFn_32 (show locPk.bytes.toList.length = 32 by simp) with ⟨lk, hlk_eq⟩
    dsimp only [CurvePubKeyResultOwn, PublicKeyAt]; ir_exists pad7; ir_pure_left ⟨_, hpad7⟩; ir_pure_left _
    ir_sep_rw [show ptsTo (ab 0 + 324#64 + 1#64) .full locPk.bytes.toList =
      ptsTo (ab 0 + 325#64) .full (List.ofFn lk) by rw [hlk_eq]; simp only [BitVec.add_assoc, BitVec.reduceAdd]]
    ir_sep_rw [ptsTo_split_loc_in (ab 0 + 325#64) .full lk]; ir_steps; ir_branch_bv hne
    · simp only [h28, h27, h26, h25, h24]; ir_sep_rw [← ptsTo_split_loc_in (ab 0 + 325#64) .full lk]
      exact IRReaches.conseq (by dsimp only [trLiveCore, rs176Bytes]; sep_perm)
        (tr_b20_ok rcCap pqCap rcBuf pqBuf rsTail152 pad7 optSc locPk lk hab hsret264 hrsTail152
          hpad7 hpq hrk32 hoptSc hloc_ik hlk_eq hsessAfter hrsPack hrcs)
    · exfalso; revert hne; decide
  | error eLoc =>
    have hloc_err : decodeIdentityKey sd.localIdentityPublic = .error eLoc := by simp [decodeIdentityKey, hdes_loc]; rfl
    have hextr : trExtract sd selfSession = .error (.invalidSessionStructure .missingSenderChain) := by
      unfold trExtract; simp [hrk_beq, hoptSc, hloc_err]
    have hrs_split := tr_hrs_split (ab 0 + 28#64) rcCap rcBuf sd.receiverChains.length rsTail152 hrsTail152
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hrs_split
    ir_sep_rw [hrs_split]; ir_alloca_reclaim (ab 0 + 52#64), 272, [152, 120]
    refine VDec.IR.wpOps.conseq (Entails.trans (by sep_frame; exact Entails.rfl)
      (Entails.trans (sepConj_mono_left _ (pq_vec_forget_bupd pqCap pqBuf sd.pqRatchetState hpqLenLe hpqBufBnd))
        (bupd_frame_r _ _))) (VDec.IR.wpOps.bupd ?_)
    ir_sep_apply (vecProtoChainOwn_of_bytes m.Block (ab 0 + 28#64) rcCap rcBuf sd.receiverChains
      (tr_ab0_off_bound hab (off := 28) (len := 24) (by omega)))
    have sp8 : ∀ w : BitVec 64, ptsToU64 (ab 0 + 324#64 + 8#64) .full w =
        (ptsToU8 (ab 0 + 332#64) .full (BitVec.truncate 8 w) ∗
         ptsToU8 (ab 0 + 333#64) .full (BitVec.truncate 8 (w >>> 8)) ∗
         ptsTo (ab 0 + 334#64) .full ((leBytes64 w).drop 2)) := fun w => by
      simpa [BitVec.add_assoc, BitVec.reduceAdd] using ptsTo_split_u64_b8 (ab 0 + 332#64) w
    cases eLoc with
    | noKeyTypeIdentifier =>
      dsimp only [CurvePubKeyResultOwn]; ir_exists pad7; ir_exists tail24; ir_pure_left ⟨_, hpad7, htail24⟩
      ir_sep_rw [sp8 0#64]; ir_steps; ir_branch_bv hne
      · exfalso; revert hne; decide
      · simp only [h27, h25, h24]; ir_enter; ir_steps; ir_branch_bv h1
        · exfalso; revert h1; decide
        · ir_enter; ir_branch_bv h2
          · exfalso; revert h2; decide
          · ir_enter; ir_alloca_reclaim (ab 0 + 52#64), 336, [272, 1, 7, 1, 1, 6, 24, 24]
            exact IRReaches.conseq (by dsimp only [trErrCore, trPqUninit]; sep_perm)
              (tr_err_b31 .missingSenderChain pqCap pqBuf _ _ _ 7 hab hsret264 hpqCap63 hpqBuf (by omega) (by decide) (by decide) hextr)
    | badKeyType bt =>
      dsimp only [CurvePubKeyResultOwn]; ir_exists pad7; ir_exists tail30; ir_pure_left ⟨_, hpad7, htail30⟩
      ir_sep_rw [show ptsTo (ab 0 + 324#64 + 8#64) .full [1#8, bt] =
          (ptsToU8 (ab 0 + 332#64) .full 1#8 ∗ ptsToU8 (ab 0 + 333#64) .full bt) by
        simpa [ptsToU8, BitVec.add_assoc, BitVec.reduceAdd] using ptsTo_cons_eq (ab 0 + 332#64) .full 1#8 [bt] (by simp)]
      ir_steps; ir_branch_bv hne
      · exfalso; revert hne; decide
      · simp only [h27, h25, h24]; ir_enter; ir_steps; ir_branch_bv h1
        · exfalso; revert h1; decide
        · ir_enter; ir_branch_bv h2
          · ir_enter; ir_alloca_reclaim (ab 0 + 52#64), 336, [272, 1, 7, 1, 1, 30, 24]
            exact IRReaches.conseq (by dsimp only [trErrCore, trPqUninit]; sep_perm)
              (tr_err_b31 .missingSenderChain pqCap pqBuf _ _ _ 8 hab hsret264 hpqCap63 hpqBuf (by omega) (by decide) (by decide) hextr)
          · exfalso; revert h2; decide
    | badKeyLength bl =>
      dsimp only [CurvePubKeyResultOwn]; ir_exists pad7; ir_exists tail16; ir_pure_left ⟨_, hpad7, htail16⟩
      ir_sep_rw [sp8 2#64]; ir_steps; ir_branch_bv hne
      · exfalso; revert hne; decide
      · simp only [h27, h25, h24]; ir_enter; ir_steps; ir_branch_bv h1
        · ir_enter; ir_branch_bv h2
          · exfalso; revert h2; decide
          · ir_enter
            ir_sep_rw [show ptsToU64 (ab 0 + 324#64 + 16#64) .full (BitVec.ofNat 64 bl) =
              ptsToU64 (ab 0 + 340#64) .full (BitVec.ofNat 64 bl) by simp only [BitVec.add_assoc, BitVec.reduceAdd]]
            ir_steps; ir_alloca_reclaim (ab 0 + 52#64), 336, [272, 1, 7, 1, 1, 6, 8, 16, 24]
            exact IRReaches.conseq (by dsimp only [trErrCore, trPqUninit]; sep_perm)
              (tr_err_b31 .missingSenderChain pqCap pqBuf _ _ _ 9 hab hsret264 hpqCap63 hpqBuf (by omega) (by decide) (by decide) hextr)
        · exfalso; revert h1; decide
    | _ => dsimp only [CurvePubKeyResultOwn]; ir_pure_left h; exact False.elim h

private theorem ofNat64_eq_32_ne {n cap : Nat} (hle : n ≤ cap) (h63 : cap < 2 ^ 63)
    (h : (BitVec.ofNat 64 n != 32#64) = false) : n = 32 := by
  have heq : BitVec.ofNat 64 n = 32#64 := bne_eq_false_iff_eq.mp h
  have := congrArg BitVec.toNat heq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this

private theorem cap_add1_eq0_absurd {cap : Nat} (h63 : cap < 2 ^ 63)
    (h : (BitVec.ofNat 64 cap + 1#64 == 0#64) = true) : False := by
  rw [ofNat64_add_one_ne_zero h63] at h; cases h

private def trB9Base {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ab : VDec.IR.AllocaId → BitVec 64)
    (statePtr sretPtr : BitVec 64) (sd : ProtoSessionData) (pa sa rcCap : Nat)
    (rcBuf : BitVec 64) (rk : Fin 32 → BitVec 8) : SepProp :=
  ptsToUninit sretPtr 264 ∗ SessionStructureOwn m.Block statePtr .full { sd with receiverChains := [] } ∗
  VecProtoChainHeap m.Block rcCap rcBuf sd.receiverChains ∗ m.Heap pa sa ∗ cst3a0 pl ∗
  ptsToUninit (ab 0) 252 ∗ ptsToU64 (ab 0 + 252#64) .full (w64 rk 23) ∗
  ptsToU8 (ab 0 + 260#64) .full (rk 31) ∗ ptsToUninit (ab 0 + 261#64) 7 ∗
  ptsTo (ab 0 + 268#64) .full (b7 rk) ∗
  ptsToU64 (ab 0 + 324#64) .full (BitVec.ofNat 64 rcCap) ∗ ptsToU64 (ab 0 + 332#64) .full rcBuf ∗
  ptsToU64 (ab 0 + 340#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗ ptsToUninit (ab 0 + 348#64) 40

local notation "TRB9" => trB9Base m ab statePtr sretPtr sd pa sa

private theorem tr_b9_core (rcCap : Nat) (rcBuf : BitVec 64) (rk : Fin 32 → BitVec 8)
    (wSelf u0 u1 u2 u3 u4 u5 u6 u12tag u7 u8 u9 : BitVec 64) (u10 : BitVec 128) (u11 u12 u13 : BitVec 64)
    (u276 : BitVec 64) (g284 : BitVec 8) (u292 : BitVec 32) (u296 : BitVec 16)
    (optSc : Option SenderChain) (scBytes104 : List (BitVec 8))
    (hab : TrHab ab) (hsret264 : sretPtr.toNat + 264 ≤ 2 ^ 64)
    (hself : (wSelf.truncate 32 != 0#32) = selfSession)
    (hrk32 : sd.rootKey.length = 32) (hrk_eq : sd.rootKey = List.ofFn rk)
    (hoptSc : protoOptSenderChainDecode sd.senderChain = .ok optSc)
    (hrcCap63 : rcCap < 2 ^ 63) (hsc104 : scBytes104.length = 104)
    (hpackSc :
      (ptsToU64 (ab 0 + 44#64 + 8#64) .full u12tag ∗ ptsToU64 (ab 0 + 60#64) .full u7 ∗
       ptsToU64 (ab 0 + 60#64 + 8#64) .full u8 ∗ ptsToU64 (ab 0 + 76#64) .full u6 ∗
       ptsToU32 (ab 0 + 84#64) .full (BitVec.truncate 32 u0) ∗ ptsToU8 (ab 0 + 88#64) .full (BitVec.truncate 8 u9) ∗
       ptsToU32 (ab 0 + 89#64) .full u292 ∗
       AtomSep.ptsToU16 (ab 0 + 93#64) .full (BitVec.truncate 16 (BitVec.zeroExtend 32 (BitVec.truncate 16 (BitVec.zeroExtend 32 u296)))) ∗
       ptsToU64 (ab 0 + 95#64) .full u2 ∗ ptsTo (ab 0 + 103#64) .full (leBytes128 u10) ∗
       ptsToU8 (ab 0 + 119#64) .full (BitVec.truncate 8 u11) ∗
       ptsToU32 (ab 0 + 120#64) .full (BitVec.truncate 32 u12) ∗ ptsToU64 (ab 0 + 124#64) .full u13 ∗
       AtomSep.ptsToU16 (ab 0 + 132#64) .full (BitVec.truncate 16 u1) ∗
       ptsToU8 (ab 0 + 134#64) .full (BitVec.truncate 8 (BitVec.truncate 32 u1 >>> 16)) ∗
       ptsToU32 (ab 0 + 135#64) .full (BitVec.truncate 32 u3) ∗
       ptsToU8 (ab 0 + 139#64) .full (BitVec.truncate 8 (u3 >>> 32)) ∗
       AtomSep.ptsToU16 (ab 0 + 140#64) .full (BitVec.truncate 16 u4) ∗
       ptsToU8 (ab 0 + 142#64) .full (BitVec.truncate 8 (BitVec.truncate 32 u4 >>> 16)) ∗
       ptsToU64 (ab 0 + 143#64) .full u276 ∗
       ptsToU8 (ab 0 + 151#64) .full (BitVec.truncate 8 (BitVec.zeroExtend 32 g284 &&& 255#32)) ∗
       ptsToU32 (ab 0 + 152#64) .full (BitVec.truncate 32 u5)) = ptsTo (ab 0 + 52#64) .full scBytes104)
    (hopt : ∀ p : BitVec 64, p.toNat + 104 ≤ 2 ^ 64 → ptsTo p .full scBytes104 ⊢ OptSenderChainAt p .full optSc)
    (hrcs : (∃ tr, trExtract sd selfSession = .ok tr) → ProtoReceiverChainsWf sd.receiverChains) :
    TR 9 [.i64 statePtr, .i64 sretPtr, .i64 wSelf, .i64 u0, .i64 u1, .i64 u2, .i64 u3,
       .i64 u4, .i64 u5, .i64 u6, .i64 (w64 rk 7), .i64 (w64 rk 15),
       .i64 u12tag, .i64 u7, .i64 u8, .i64 u9, .v128 u10, .i64 u11, .i64 u12, .i64 u13]
      (TRB9 rcCap rcBuf rk ∗ ptsToUninit (ab 0 + 275#64) 1 ∗
        ptsToU64 (ab 0 + 276#64) .full u276 ∗ ptsToU8 (ab 0 + 284#64) .full g284 ∗
        ptsToUninit (ab 0 + 285#64) 7 ∗ ptsToU32 (ab 0 + 292#64) .full u292 ∗
        AtomSep.ptsToU16 (ab 0 + 296#64) .full u296 ∗ ptsToUninit (ab 0 + 298#64) 26) := by
  dsimp only [trB9Base]
  have hrk_beq : (sd.rootKey.length == 32) = true := beq_iff_eq.mpr hrk32
  have hsessAfter : trSessionAfter sd = { sd with receiverChains := [], pqRatchetState := [] } := by
    unfold trSessionAfter; simp [hrk_beq, hoptSc]
  ir_enter; ir_open_inv (tr_b9_sess_open m.Block statePtr sd) as [hsd344]
  ir_sep_apply (open_vec_at statePtr sd.localIdentityPublic); ir_exists locCap; ir_exists locBuf; ir_pure_left hloc_p
  ir_sep_apply (open_vec_at (statePtr + 0x78#64) sd.pqRatchetState); ir_exists pqCap; ir_exists pqBuf; ir_pure_left hpq_p
  ir_sep_rw [tr_ab0_split_b9 ab]; ir_alloca_split (ab 0 + 298#64), [2, 8, 1, 15]
  ir_copy_7b_uninit (ab 0 + 268#64), (ab 0 + 244#64), rk
  rw [show List.take 3 (leBytes32 (word32OfBytesLE [rk 0, rk 1, rk 2, rk 3] 0)) = [rk 0, rk 1, rk 2] by rw [le32_w32]; rfl,
      show ab 0 + BitVec.ofInt 64 28 + 219#64 = ab 0 + 244#64 + 3#64 by bv_omega]
  ir_branch_bv hrc_niche
  · exact False.elim (cap_add1_eq0_absurd hrcCap63 hrc_niche)
  · ir_enter; ir_materialize_uninit (ab 0 + 200#64), pad4, hpad4
    ir_sep_rw [← ptsTo_split_7b_hi (ab 0 + 244#64) .full (rk 0) (rk 1) (rk 2) (rk 3) (rk 4) (rk 5) (rk 6)]
    ir_copy_7b_uninit (ab 0 + 244#64), (ab 0 + 156#64), rk
    rw [show List.take 3 (leBytes32 (word32OfBytesLE [rk 0, rk 1, rk 2, rk 3] 0)) = [rk 0, rk 1, rk 2] by rw [le32_w32]; rfl,
        show ab 0 + BitVec.ofInt 64 28 + 131#64 = ab 0 + 156#64 + 3#64 by bv_omega,
        show List.drop 2 (List.drop 4 (leBytes64 (w64 rk 23))) = [rk 29, rk 30] by rw [le64_w64]; rfl]
    ir_enter; ir_steps
    ir_sep_rw [← ptsTo_split_7b_hi (ab 0 + 156#64) .full (rk 0) (rk 1) (rk 2) (rk 3) (rk 4) (rk 5) (rk 6)]
    ir_sep_rw [← ptsTo_split_7b_hi (ab 0 + 244#64) .full (rk 0) (rk 1) (rk 2) (rk 3) (rk 4) (rk 5) (rk 6)]
    ir_sep_rw [← ptsTo_split_7b_hi (ab 0 + 268#64) .full (rk 0) (rk 1) (rk 2) (rk 3) (rk 4) (rk 5) (rk 6)]
    ir_alloca_reclaim (ab 0 + 204#64), 184, [24, 4, 2, 2, 1, 7, 7, 1, 8, 1, 7, 7, 1, 8, 1, 7, 4, 2, 2, 8, 1, 15, 8, 8, 8, 40]
    ir_alloca_split (ab 0 + 204#64), [120, 40, 24]
    ir_sep_apply (vec_slice_open (block := m.Block) locCap locBuf sd.localIdentityPublic hloc_p.2.1)
    refine wpOps_call_deser_gen 3 0 21 28 (ab 0 + 324#64) locBuf .full sd.localIdentityPublic
      ⟨ab 0 + 324#64, locBuf, .full, sd.localIdentityPublic, rfl⟩ rfl rfl rfl
      ⟨by have := hloc_p.2.1; have := hloc_p.2.2.1; omega, tr_ab0_off_bound hab (off := 324) (len := 40) (by omega),
       by have := hloc_p.2.1; have := hloc_p.2.2.2.2; omega⟩ (by sep_frame; exact Entails.rfl) ?_
    rw [tr_csinv_maxForwardJumps wSelf selfSession hself]
    simp only [trunc8_zext32, SessionBuild1.trunc32_zext64,
      AtomSep.Pure.word16OfBytesLE_leBytes16, AtomSep.Pure.word32OfBytesLE_leBytes32]
    ir_sep_rw [hpackSc]; ir_join_hkdf_key ptsTo_split_rk, (ab 0 + 156#64), rk, hrk32, hrk_eq
    set rsTail152 : List (BitVec 8) :=
      scBytes104 ++ CryptoGames.HMAC.keyToBytes32 (bytesToKey32 sd.rootKey) ++
      leBytes64 (BitVec.ofNat 64 (trMaxForwardJumps selfSession)) ++ leBytes32 sd.previousCounter ++ pad4
    have hrs176_eq : (ptsToU64 (ab 0 + 28#64) .full (BitVec.ofNat 64 rcCap) ∗ ptsToU64 (ab 0 + 28#64 + 8#64) .full rcBuf ∗
        ptsToU64 (ab 0 + 44#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗ ptsTo (ab 0 + 52#64) .full scBytes104 ∗
        ptsTo (ab 0 + 156#64) .full (CryptoGames.HMAC.keyToBytes32 (bytesToKey32 sd.rootKey)) ∗
        ptsToU64 (ab 0 + 188#64) .full (BitVec.ofNat 64 (trMaxForwardJumps selfSession)) ∗
        ptsToU32 (ab 0 + 196#64) .full sd.previousCounter ∗ ptsTo (ab 0 + 200#64) .full pad4) =
        ptsTo (ab 0 + 28#64) .full (rs176Bytes sd rcCap rcBuf rsTail152) := by
      dsimp only [rs176Bytes, rsTail152, ptsToU64, ptsToU32]; simp only [BitVec.add_assoc, BitVec.reduceAdd, ← AtomSep.sepConj_assoc]
      repeat' (rw [ptsTo_join_off (by simp [hsc104]) (by simp [hsc104, hpad4])]; try simp only [List.append_assoc])
    ir_sep_rw [hrs176_eq]
    ir_sep_apply (vec_slice_close statePtr locCap locBuf sd.localIdentityPublic hloc_p)
    ir_sep_apply (tr_pq_empty_pack (block := m.Block) statePtr hsd344)
    ir_sep_apply (tr_b9_sess_close m.Block statePtr sd hsd344)
    exact VDec.IR.wpOps.conseq (by dsimp only [trLiveCore, rs176Bytes]; rw [hsessAfter]; sep_perm)
      (tr_b11_after_call rcCap pqCap rcBuf pqBuf rsTail152 optSc hab hsret264 (by simp [rsTail152, hsc104, hpad4])
        hpq_p.2 hrk32 hoptSc hsessAfter
        (fun p hp176 hwf => tr_b9_pack_rs m.Block p rcBuf rcCap sd selfSession optSc scBytes104 pad4
          hp176 hsc104 hpad4 hwf (hopt (p + 24#64) (by bv_omega))) hrcs _ rfl rfl rfl rfl rfl)

private theorem tr_b9_none_ok (rcCap : Nat) (rcBuf : BitVec 64) (rk : Fin 32 → BitVec 8)
    (u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 : BitVec 64) (u10 : BitVec 128) (u11 u12 u13 : BitVec 64)
    (hab : TrHab ab) (hsret264 : sretPtr.toNat + 264 ≤ 2 ^ 64)
    (hself : (selfSessWord.truncate 32 != 0#32) = selfSession)
    (hrk32 : sd.rootKey.length = 32) (hrk_eq : sd.rootKey = List.ofFn rk)
    (hsc_none : sd.senderChain = none) (hrcCap63 : rcCap < 2 ^ 63)
    (hrcs : (∃ tr, trExtract sd selfSession = .ok tr) → ProtoReceiverChainsWf sd.receiverChains) :
    TR 9 [.i64 statePtr, .i64 sretPtr, .i64 selfSessWord, .i64 u0, .i64 u1, .i64 u2, .i64 u3,
       .i64 u4, .i64 u5, .i64 u6, .i64 (w64 rk 7), .i64 (w64 rk 15),
       .i64 0#64, .i64 u7, .i64 u8, .i64 u9, .v128 u10, .i64 u11, .i64 u12, .i64 u13]
      (TRB9 rcCap rcBuf rk ∗ ptsToUninit (ab 0 + 275#64) 49) := by
  ir_alloca_split (ab 0 + 275#64), [1, 8, 1, 7, 4, 2, 26]
  ir_materialize_uninit (ab 0 + 276#64), u276, hu276; ir_materialize_uninit (ab 0 + 284#64), u284, hu284
  ir_materialize_uninit (ab 0 + 292#64), u292, hu292; ir_materialize_uninit (ab 0 + 296#64), u296, hu296
  rcases u284 with _ | ⟨g284, _ | _⟩ <;> try (simp at hu284; done)
  ir_sep_rw [ptsTo_eq_u64 (ab 0 + 276#64) .full u276 hu276]
  ir_sep_rw [show ptsTo (ab 0 + 284#64) .full [g284] = ptsToU8 (ab 0 + 284#64) .full g284 from rfl]
  ir_sep_rw [ptsTo_eq_u32 (ab 0 + 292#64) .full u292 hu292]; ir_sep_rw [ptsTo_eq_u16 (ab 0 + 296#64) .full u296 hu296]
  set tail100 : List (BitVec 8) :=
    leBytes32 (BitVec.truncate 32 (0#64 >>> 32)) ++
    leBytes64 u7 ++ leBytes64 u8 ++ leBytes64 u6 ++ leBytes32 (BitVec.truncate 32 u0) ++ [BitVec.truncate 8 u9] ++
    leBytes32 (word32OfBytesLE u292 0) ++
    leBytes16 (BitVec.truncate 16 (BitVec.zeroExtend 32 (BitVec.truncate 16 (BitVec.zeroExtend 32 (word16OfBytesLE u296 0))))) ++
    leBytes64 u2 ++ leBytes128 u10 ++ [BitVec.truncate 8 u11] ++ leBytes32 (BitVec.truncate 32 u12) ++ leBytes64 u13 ++
    leBytes16 (BitVec.truncate 16 u1) ++ [BitVec.truncate 8 (BitVec.truncate 32 u1 >>> 16)] ++
    leBytes32 (BitVec.truncate 32 u3) ++ [BitVec.truncate 8 (u3 >>> 32)] ++
    leBytes16 (BitVec.truncate 16 u4) ++ [BitVec.truncate 8 (BitVec.truncate 32 u4 >>> 16)] ++
    leBytes64 (word64OfBytesLE u276 0) ++ [BitVec.truncate 8 (BitVec.zeroExtend 32 g284 &&& 255#32)] ++
    leBytes32 (BitVec.truncate 32 u5)
  have ht100 : tail100.length = 100 := by simp [tail100]
  refine IRReaches.conseq (by sep_perm)
    (tr_b9_core rcCap rcBuf rk selfSessWord u0 u1 u2 u3 u4 u5 u6 0#64 u7 u8 u9 u10 u11 u12 u13
      (word64OfBytesLE u276 0) g284 (word32OfBytesLE u292 0) (word16OfBytesLE u296 0)
      none (leBytes32 0#32 ++ tail100) hab hsret264 hself hrk32 hrk_eq (by rw [hsc_none]; rfl)
      hrcCap63 (by simp [ht100]) ?_ (fun p hp => tr_opt_sc_none p tail100 hp ht100) hrcs)
  rw [ptsToU64_split_u32 (ab 0 + 44#64 + 8#64) .full 0#64, show BitVec.truncate 32 0#64 = 0#32 from rfl]
  dsimp only [tail100]; close_pts_join ht100

private theorem tr_b9_some_ok (rcCap : Nat) (rcBuf : BitVec 64)
    (rk sr sk ck : Fin 32 → BitVec 8) (ch : ProtoChainData) (srPk : PublicKey) (ckData : ProtoChainKeyData)
    (hab : TrHab ab) (hsret264 : sretPtr.toNat + 264 ≤ 2 ^ 64)
    (hself : (selfSessWord.truncate 32 != 0#32) = selfSession)
    (hrk32 : sd.rootKey.length = 32) (hrk_eq : sd.rootKey = List.ofFn rk) (hsc_some : sd.senderChain = some ch)
    (hsr_des : PublicKey.deserialize ch.senderRatchetKey = .ok srPk) (hsr_eq : srPk.bytes.toList = List.ofFn sr)
    (hsk32 : ch.senderRatchetKeyPrivate.length = 32) (hsk_eq : ch.senderRatchetKeyPrivate = List.ofFn sk)
    (hck_some : ch.chainKey = some ckData) (hck32 : ckData.key.length = 32) (hck_eq : ckData.key = List.ofFn ck)
    (hrcCap63 : rcCap < 2 ^ 63)
    (hrcs : (∃ tr, trExtract sd selfSession = .ok tr) → ProtoReceiverChainsWf sd.receiverChains) :
    TR 9 [.i64 statePtr, .i64 sretPtr,
       .i64 (BitVec.zeroExtend 64 (0#32 ||| BitVec.truncate 32 selfSessWord)),
       .i64 (BitVec.zeroExtend 64 (w32 sr 28)), .i64 (w64 ck 7 >>> (40 % 64)),
       .i64 (w64 sk 7), .i64 (w64 ck 15), .i64 (w64 ck 15 >>> (40 % 64)), .i64 (BitVec.zeroExtend 64 ckData.index),
       .i64 (BitVec.truncate 64 (((BitVec.zeroExtend 64 (w32 sr 23) |||
          BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (sr 27)) <<< 32) ++ w64 sr 15) >>> (40 % 64))),
       .i64 (w64 rk 7), .i64 (w64 rk 15), .i64 (1#64 ||| BitVec.zeroExtend 64 (w32 sr 0) <<< 32),
       .i64 (w64 sr 4), .i64 (w64 sr 12),
       .i64 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (sk 0) &&& 4294967288#32)),
       .v128 (word128OfBytesLE [sk 15, sk 16, sk 17, sk 18, sk 19, sk 20, sk 21, sk 22,
                                sk 23, sk 24, sk 25, sk 26, sk 27, sk 28, sk 29, sk 30] 0),
       .i64 (evalBitfield RegWidth.W32 BitfieldOp.BFM (BitVec.zeroExtend 64 64#32)
         (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (sk 31))) 0 5),
       .i64 (BitVec.zeroExtend 64 (w32 ck 0)), .i64 (w64 ck 4)]
      (TRB9 rcCap rcBuf rk ∗ ptsToUninit (ab 0 + 275#64) 1 ∗
        ptsToU64 (ab 0 + 276#64) .full (w64 ck 23) ∗ ptsToU8 (ab 0 + 284#64) .full (ck 31) ∗
        ptsToUninit (ab 0 + 285#64) 7 ∗ ptsToU32 (ab 0 + 292#64) .full (w32 sk 1) ∗
        AtomSep.ptsToU16 (ab 0 + 296#64) .full (w16 sk 5) ∗ ptsToUninit (ab 0 + 298#64) 26) := by
  let sc : SenderChain :=
    ⟨⟨srPk, ⟨⟨clampScalarBytes ch.senderRatchetKeyPrivate, by simp [clampScalarBytes, hsk32]⟩⟩⟩,
     ⟨bytesToKey32 ckData.key, ckData.index⟩⟩
  have hcl32 : (clampScalarBytes ch.senderRatchetKeyPrivate).length = 32 := by simp [clampScalarBytes, hsk32]
  have hoptSc : protoOptSenderChainDecode sd.senderChain = .ok (some sc) := by
    simp [hsc_some, protoOptSenderChainDecode, protoSenderChainDecode,
      curveKeyPairDecode, protoChainKeyDecode, hsr_des, hsk32, hck_some, hck32, sc]
  have hself' : ((BitVec.zeroExtend 64 (0#32 ||| BitVec.truncate 32 selfSessWord)).truncate 32 != 0#32) = selfSession := by
    simpa [show (BitVec.zeroExtend 64 (0#32 ||| BitVec.truncate 32 selfSessWord)).truncate 32 =
      selfSessWord.truncate 32 by simp] using hself
  refine tr_b9_core rcCap rcBuf rk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (w64 ck 23) (ck 31) (w32 sk 1) (w16 sk 5)
    (some sc) (leBytes32 1#32 ++ srPk.bytes.toList ++ clampScalarBytes ch.senderRatchetKeyPrivate ++
      CryptoGames.HMAC.keyToBytes32 (bytesToKey32 ckData.key) ++ leBytes32 ckData.index)
    hab hsret264 hself' hrk32 hrk_eq hoptSc hrcCap63 (by simp [hcl32]) ?_
    (fun p hp => tr_opt_sc_some p ch srPk ckData hp hsk32) hrcs
  rw [ptsToU64_split_u32 (ab 0 + 44#64 + 8#64) .full, tr_pack_sr20_27, clamp_hi_b_direct]
  simp only [trunc16_zext32, SessionBuild1.trunc32_zext64, trunc16_lsr40_w64,
    trunc8_lsr16_lsr40_w64, trunc32_w64_eq, trunc8_lsr32_w64, trunc32_or1_shl32, trunc32_or1_shl32_hi,
    show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (sk 0) &&& 4294967288#32)) = sk 0 &&& 248#8 by bv8_eq,
    show BitVec.truncate 8 (BitVec.zeroExtend 32 (ck 31) &&& 255#32) = ck 31 by bv8_eq]
  have hrhs : ptsTo (ab 0 + 52#64) .full (leBytes32 1#32 ++ srPk.bytes.toList ++
      clampScalarBytes ch.senderRatchetKeyPrivate ++
      CryptoGames.HMAC.keyToBytes32 (bytesToKey32 ckData.key) ++ leBytes32 ckData.index) =
      (ptsToU32 (ab 0 + 52#64) .full 1#32 ∗ ptsTo (ab 0 + 56#64) .full srPk.bytes.toList ∗
       ptsTo (ab 0 + 88#64) .full (clampScalarBytes ch.senderRatchetKeyPrivate) ∗
       ptsTo (ab 0 + 120#64) .full (CryptoGames.HMAC.keyToBytes32 (bytesToKey32 ckData.key)) ∗
       ptsToU32 (ab 0 + 152#64) .full ckData.index) := by close_pts_join hcl32
  rw [hrhs, hsr_eq, hsk_eq, clampScalarBytes_ofFn, keyToBytes32_bytesToKey32 hck32, hck_eq,
      ptsTo_split_sr_out, ptsTo_split_sk_io, ptsTo_split_ck_out]
  simp only [AtomSep.ptsToU128, AtomSep.sepConj_assoc, BitVec.add_assoc, BitVec.reduceAdd, w16, w32, w64]; simp

private def trSrCore {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ab : VDec.IR.AllocaId → BitVec 64)
    (statePtr sretPtr : BitVec 64) (sd : ProtoSessionData) (pa sa rcCap : Nat)
    (rcBuf : BitVec 64) (ch : ProtoChainData) : SepProp :=
  ptsToUninit sretPtr 264 ∗ RustVecU8Own m.Block (statePtr + 0x30#64) .full sd.rootKey ∗
  VecProtoChainOwn m.Block (statePtr + 0x48#64) .full [] ∗
  RustVecU8Own m.Block (statePtr + 0x90#64) .full ch.senderRatchetKey ∗
  RustVecU8Own m.Block (statePtr + 0x90#64 + 24#64) .full ch.senderRatchetKeyPrivate ∗
  VecProtoMessageKeyOwn m.Block (statePtr + 0x90#64 + 48#64) .full ch.messageKeys ∗
  OptProtoChainKeyOwn m.Block (statePtr + 0x90#64 + 72#64) .full ch.chainKey ∗
  TrSessRest m.Block statePtr sd ∗ VecProtoChainHeap m.Block rcCap rcBuf sd.receiverChains ∗
  m.Heap pa sa ∗ cst3a0 pl ∗
  ptsToU64 (ab 0 + 324#64) .full (BitVec.ofNat 64 rcCap) ∗ ptsToU64 (ab 0 + 332#64) .full rcBuf ∗
  ptsToU64 (ab 0 + 340#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗ ptsToUninit (ab 0 + 348#64) 40

local notation "TRSR" => trSrCore m ab statePtr sretPtr sd pa sa

private theorem tr_ir_sr_ok (rcCap : Nat) (rcBuf : BitVec 64) (rk sr : Fin 32 → BitVec 8)
    (ch : ProtoChainData) (srPk : PublicKey) (pad7sr : List (BitVec 8))
    (hab : TrHab ab) (hsret264 : sretPtr.toNat + 264 ≤ 2 ^ 64) (hsd344 : statePtr.toNat + 344 ≤ 2 ^ 64)
    (hch104 : (statePtr + 0x90#64).toNat + 104 ≤ 2 ^ 64)
    (hself : (selfSessWord.truncate 32 != 0#32) = selfSession)
    (hrk32 : sd.rootKey.length = 32) (hrk_eq : sd.rootKey = List.ofFn rk)
    (hsc : sd.senderChain = some ch) (hdes_sr : PublicKey.deserialize ch.senderRatchetKey = .ok srPk)
    (hsr_eq : srPk.bytes.toList = List.ofFn sr) (hpad7sr : pad7sr.length = 7) (hrcCap63 : rcCap < 2 ^ 63)
    (hrcs : (∃ tr, trExtract sd selfSession = .ok tr) → ProtoReceiverChainsWf sd.receiverChains) :
    TR 15 [.i64 statePtr, .i64 sretPtr, .i64 (BitVec.zeroExtend 64 (BitVec.truncate 32 selfSessWord)),
        .i64 (w64 rk 7), .i64 (w64 rk 15)]
      (TRSR rcCap rcBuf ch ∗ ptsToUninit (ab 0) 28 ∗ ptsToU8 (ab 0 + 28#64) .full 0#8 ∗
        ptsTo (ab 0 + 28#64 + 1#64) .full srPk.bytes.toList ∗ ptsTo (ab 0 + 28#64 + 33#64) .full pad7sr ∗
        ptsToUninit (ab 0 + 68#64) 184 ∗ ptsToU64 (ab 0 + 252#64) .full (w64 rk 23) ∗
        ptsToU8 (ab 0 + 260#64) .full (BitVec.truncate 8 (BitVec.zeroExtend 32 (rk 31))) ∗
        ptsToUninit (ab 0 + 261#64) 7 ∗ ptsTo (ab 0 + 268#64) .full (b7 rk) ∗ ptsToUninit (ab 0 + 275#64) 49) := by
  have hvc_pack : (ptsToU64 (ab 0 + 324#64) .full (BitVec.ofNat 64 rcCap) ∗ ptsToU64 (ab 0 + 332#64) .full rcBuf ∗
      ptsToU64 (ab 0 + 340#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗
      VecProtoChainHeap m.Block rcCap rcBuf sd.receiverChains) ⊢
      VecProtoChainOwn m.Block (ab 0 + 324#64) .full sd.receiverChains := by
    simpa [BitVec.add_assoc, BitVec.reduceAdd] using
      vecProtoChainOwn_of_words m.Block (ab 0 + 324#64) rcCap rcBuf sd.receiverChains
        (tr_ab0_off_bound hab (off := 324) (len := 24) (by omega))
  have hclose_sc := pack_opt_sc_some (block := m.Block) (statePtr + 0x90#64) ch hch104
  rw [← hsc] at hclose_sc
  have hrk_beq : (sd.rootKey.length == 32) = true := beq_iff_eq.mpr hrk32
  have herr_b5 : ∀ (w1 w2 : BitVec 64),
      protoOptSenderChainDecode sd.senderChain = .error (.invalidSessionStructure .missingSenderChain) →
      TR 5 [.i64 sretPtr, .i64 w1, .i64 w2] (TRSR rcCap rcBuf ch ∗ ptsToUninit (ab 0) 324) := fun w1 w2 hdec => by
    dsimp only [trSrCore]
    have hextr : trExtract sd selfSession = .error (.invalidSessionStructure .missingSenderChain) := by
      unfold trExtract; simp [hrk_beq, hdec]
    have hsessAfter : trSessionAfter sd = { sd with receiverChains := [] } := by
      unfold trSessionAfter; simp [hrk_beq, hdec]
    ir_sep_apply hclose_sc; ir_sep_apply (tr_sess_close_empty_rc m.Block statePtr sd hsd344); ir_sep_apply hvc_pack
    exact IRReaches.conseq (by rw [hsessAfter]; sep_perm) (tr_err_b5 .missingSenderChain w1 w2 hsret264 hextr)
  dsimp only [trSrCore]; ir_enter
  ir_sep_apply (open_vec_at (statePtr + 0x90#64 + 24#64) ch.senderRatchetKeyPrivate)
  ir_exists skCap; ir_exists skBuf; ir_pure_left hsk_p
  ir_sep_rw [show ptsTo (ab 0 + 28#64 + 1#64) .full srPk.bytes.toList =
    ptsTo (ab 0 + 29#64) .full (List.ofFn sr) by rw [hsr_eq]; simp only [BitVec.add_assoc, BitVec.reduceAdd]]
  ir_sep_rw [ptsTo_split_sr_in (ab 0 + 29#64) .full sr]
  ir_alloca_split (ab 0 + 275#64), [1, 8, 1, 7, 4, 2, 2, 2, 1, 5, 2, 1, 4, 1, 3, 1, 2, 1, 1]
  ir_steps
  have hsk_pack_vec := vec_open_close (block := m.Block) (statePtr + 0x90#64 + 24#64)
    skCap skBuf ch.senderRatchetKeyPrivate hsk_p
  ir_branch_bv hsk_ne_cond
  · have hsk_ne : ch.senderRatchetKeyPrivate.length ≠ 32 := fun h32 => by rw [h32] at hsk_ne_cond; revert hsk_ne_cond; decide
    ir_enter; ir_sep_rw [← ptsTo_split_sr_in (ab 0 + 29#64) .full sr]
    ir_alloca_reclaim (ab 0), 324, [28, 1, 32, 7, 184, 8, 1, 7, 7, 1, 8, 1, 7, 4, 2, 2, 2, 1, 5, 2, 1, 4, 1, 3, 1, 2, 1, 1]
    ir_sep_apply hsk_pack_vec
    exact IRReaches.conseq (by dsimp only [trSrCore]; sep_perm)
      (herr_b5 _ _ (by simp [hsc, protoOptSenderChainDecode, protoSenderChainDecode, curveKeyPairDecode, hdes_sr, hsk_ne]))
  · have hsk32 := ofNat64_eq_32_ne hsk_p.2.1 hsk_p.2.2.1 hsk_ne_cond
    ir_enter; cases hck : ch.chainKey with
    | none =>
      dsimp only [OptProtoChainKeyOwn]; ir_exists ckTail; ir_pure_left hck_p; ir_steps; ir_branch_bv hck_eq
      · ir_enter; ir_sep_rw [← ptsTo_split_sr_in (ab 0 + 29#64) .full sr]
        ir_alloca_reclaim (ab 0), 324, [28, 1, 32, 7, 184, 8, 1, 7, 7, 1, 8, 1, 7, 4, 2, 2, 2, 1, 5, 2, 1, 4, 1, 3, 1, 2, 1, 1]
        have hck_pack := pack_opt_ck_none (block := m.Block) (statePtr + 0x90#64 + 72#64) ckTail hck_p
        rw [← hck] at hck_pack; ir_sep_apply hck_pack; ir_sep_apply hsk_pack_vec
        exact IRReaches.conseq (by dsimp only [trSrCore]; sep_perm) (herr_b5 _ _
          (by simp [hsc, protoOptSenderChainDecode, protoSenderChainDecode, curveKeyPairDecode, protoChainKeyDecode, hdes_sr, hsk32, hck]))
      · exfalso; revert hck_eq; decide
    | some ckData =>
      dsimp only [OptProtoChainKeyOwn]; ir_exists ckPad; ir_pure_left hck_pad
      ir_sep_apply (open_vec_at (statePtr + 0x90#64 + 72#64) ckData.key)
      ir_exists ckCap; ir_exists ckBuf; ir_pure_left hck_p; ir_steps; ir_branch_bv hck_eq
      · exact False.elim (cap_add1_eq0_absurd hck_p.2.2.1 hck_eq)
      · ir_enter; ir_steps
        have hck_pack_some := pack_opt_ck_some (block := m.Block) (statePtr + 0x90#64 + 72#64)
          ckCap ckBuf ckData ckPad hck_pad hck_p
        rw [← hck] at hck_pack_some
        ir_branch_bv hck_ne_cond
        · have hck_ne : ckData.key.length ≠ 32 := fun h32 => by rw [h32] at hck_ne_cond; revert hck_ne_cond; decide
          ir_enter; ir_steps
          ir_sep_rw [show (AtomSep.ptsToU16 (ab 0 + 308#64) .full (BitVec.truncate 16 17#32) ∗
              ptsToU8 (ab 0 + 310#64) .full (BitVec.truncate 8 0#32) ∗
              ptsToU32 (ab 0 + 311#64) .full 0#32 ∗ ptsToU8 (ab 0 + 315#64) .full (BitVec.truncate 8 0#32)) =
              ptsToU64 (ab 0 + 308#64) .full 17#64 by close_pts_join hpad7sr; rfl]
          ir_steps; ir_sep_rw [← ptsTo_split_sr_in (ab 0 + 29#64) .full sr]
          ir_alloca_reclaim (ab 0), 324, [28, 1, 32, 7, 184, 8, 1, 7, 7, 1, 8, 1, 7, 4, 2, 2, 2, 1, 5, 8, 3, 1, 2, 1, 1]
          ir_sep_apply hck_pack_some; ir_sep_apply hsk_pack_vec
          exact IRReaches.conseq (by dsimp only [trSrCore]; sep_perm) (herr_b5 _ _
            (by simp [hsc, protoOptSenderChainDecode, protoSenderChainDecode, curveKeyPairDecode, protoChainKeyDecode,
              hdes_sr, hsk32, hck, beq_eq_false_iff_ne.mpr hck_ne]))
        · have hck32 := ofNat64_eq_32_ne hck_p.2.1 hck_p.2.2.1 hck_ne_cond
          have hsk_cap_nz : skCap ≠ 0 := by have := hsk_p.2.1; omega
          have hck_cap_nz : ckCap ≠ 0 := by have := hck_p.2.1; omega
          dsimp only [PqTail] at hsk_pack_vec hck_pack_some ⊢
          simp only [hsk_cap_nz, hck_cap_nz, ↓reduceIte] at hsk_pack_vec hck_pack_some ⊢
          rcases list_eq_ofFn_32 hsk32 with ⟨sk, hsk_eq⟩; rcases list_eq_ofFn_32 hck32 with ⟨ck, hck_eq⟩
          ir_enter
          ir_sep_rw [show ptsTo skBuf .full ch.senderRatchetKeyPrivate = ptsTo skBuf .full (List.ofFn sk) by rw [hsk_eq]]
          ir_sep_rw [show ptsTo ckBuf .full ckData.key = ptsTo ckBuf .full (List.ofFn ck) by rw [hck_eq]]
          ir_sep_rw [ptsTo_split_sk_io skBuf .full sk]; ir_sep_rw [ptsTo_split_loc_out ckBuf .full ck]
          ir_sep_rw [show (ptsToUninit (ab 0 + 303#64) 5 ∗ ptsToUninit (ab 0 + 308#64) 2 ∗
              ptsToUninit (ab 0 + 310#64) 1 ∗ ptsToUninit (ab 0 + 311#64) 4 ∗
              ptsToUninit (ab 0 + 315#64) 1 ∗ ptsToUninit (ab 0 + 316#64) 3) =
              (ptsToUninit (ab 0 + 303#64) 8 ∗ ptsToUninit (ab 0 + 311#64) 8) by close_uninit_split]
          ir_steps
          rw [show ab 0 + BitVec.ofInt 64 30 = ab 0 + 30#64 by bv_omega,
              show List.drop 2 (leBytes32 (w32 sr 0)) = [sr 2, sr 3] by rw [le32_w32]; rfl]
          ir_alloca_reclaim (ab 0 + 31#64), 13, [2, 2, 1, 8]; ir_alloca_split (ab 0 + 31#64), [8, 5]; ir_steps
          simp only [trunc8_zext32, trunc16_zext32]
          have h28 := ptsTo_reslice_ck11 (ab 0 + 28#64)
            (ck 4) (ck 5) (ck 6) (ck 7) (ck 8) (ck 9) (ck 10) (ck 11) (ck 12) (ck 13) (ck 14)
          simp only [BitVec.add_assoc, BitVec.reduceAdd] at h28; ir_sep_rw [h28]
          ir_sep_rw [show (AtomSep.ptsToU16 (ab 0 + 300#64) .full (w16 sr 4) ∗ ptsToU8 (ab 0 + 302#64) .full (sr 6) ∗
              ptsToU64 (ab 0 + 303#64) .full (w64 sr 7) ∗ ptsToU64 (ab 0 + 311#64) .full (w64 sr 15)) =
              (ptsToU64 (ab 0 + 300#64) .full (w64 sr 4) ∗ ptsToU64 (ab 0 + 308#64) .full (w64 sr 12) ∗
               ptsTo (ab 0 + 316#64) .full [sr 20, sr 21, sr 22]) by
            dsimp only [AtomSep.ptsToU16, ptsToU8, ptsToU64]; rw [le16_w16, le64_w64, le64_w64, le64_w64, le64_w64]
            simp only [← AtomSep.sepConj_assoc]
            repeat' (rw [ptsTo_join_off (by simp) (by simp)]; try simp only [List.append_assoc])
            rfl]
          ir_steps
          ir_sep_rw [← ptsTo_split_sk_io skBuf .full sk]; ir_sep_rw [← ptsTo_split_loc_out ckBuf .full ck]
          rw [← hsk_eq, ← hck_eq]
          ir_alloca_reclaim (ab 0), 252, [28, 8, 3, 5, 8, 4, 1, 4, 7, 184]
          ir_alloca_reclaim (ab 0 + 298#64), 26, [2, 8, 8, 3, 1, 2, 1, 1]
          ir_sep_apply hck_pack_some; ir_sep_apply hsk_pack_vec; ir_sep_apply hclose_sc
          ir_sep_apply (tr_sess_close_empty_rc m.Block statePtr sd hsd344)
          rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 selfSessWord))) =
              BitVec.zeroExtend 64 (0#32 ||| BitVec.truncate 32 selfSessWord) by simp only [BitVec.zero_or]; bv_omega,
            show BitVec.zeroExtend 64 1#32 = 1#64 from rfl, clamp_hi_bfm_ze (sk 31), trunc8_zext32]
          exact IRReaches.conseq (by dsimp only [trB9Base]; sep_perm)
            (tr_b9_some_ok rcCap rcBuf rk sr sk ck ch srPk ckData hab hsret264 hself hrk32 hrk_eq hsc hdes_sr hsr_eq
              hsk32 hsk_eq hck hck32 hck_eq hrcCap63 hrcs)

private theorem tr_ir_ok (hab : TrHab ab) (hsret264 : sretPtr.toNat + 264 ≤ 2 ^ 64)
    (hself : (selfSessWord.truncate 32 != 0#32) = selfSession)
    (hrcs : (∃ tr, trExtract sd selfSession = .ok tr) → ProtoReceiverChainsWf sd.receiverChains) :
    TR 0 [.i64 sretPtr, .i64 statePtr, .i64 selfSessWord, .i64 x2, .i64 x3, .i64 x4]
      (ptsToUninit sretPtr 264 ∗ SessionStructureOwn m.Block statePtr .full sd ∗ m.Heap pa sa ∗
        cst3a0 pl ∗ ptsToUninit (ab 0) 388) := by
  ir_enter; ir_open_inv (tr_sess_open m.Block statePtr sd) as [hsd344]
  dsimp only [VecProtoChainOwn]; simp only [↓reduceIte]; ir_exists rcCap; ir_exists rcBuf; ir_pure_left hrc_p
  have hrc128 : (ptsToU64 (statePtr + 0x48#64) .full (BitVec.ofNat 64 rcCap) ∗
      ptsToU64 (statePtr + 0x48#64 + 8#64) .full rcBuf) =
      AtomSep.ptsToU128 (statePtr + 72#64) .full (rcBuf ++ BitVec.ofNat 64 rcCap) := by
    rw [ptsToU128_eq_pair64, extractLsb_lo64, extractLsb_hi64]
  ir_sep_rw [hrc128]
  ir_sep_apply (open_vec_at (statePtr + 0x30#64) sd.rootKey); ir_exists rkCap; ir_exists rkBuf; ir_pure_left hrk_p
  ir_alloca_split (ab 0), [252, 8, 1, 7, 7, 49, 16, 8, 40]; ir_steps
  ir_sep_rw [show AtomSep.ptsToU128 (ab 0 + 300#64 + 24#64) .full (rcBuf ++ BitVec.ofNat 64 rcCap) =
    (ptsToU64 (ab 0 + 324#64) .full (BitVec.ofNat 64 rcCap) ∗ ptsToU64 (ab 0 + 324#64 + 8#64) .full rcBuf) by
    rw [show ab 0 + 300#64 + 24#64 = ab 0 + 324#64 by bv_omega, ptsToU128_eq_pair64, extractLsb_lo64, extractLsb_hi64]]
  ir_sep_rw [← hrc128]; ir_steps
  have hrc_empty : (ptsToU64 (statePtr + 72#64) .full 0#64 ∗
      ptsToU64 (statePtr + 72#64 + 8#64) .full (BitVec.zeroExtend 64 8#32) ∗
      ptsToU64 (statePtr + 72#64 + 16#64) .full 0#64) ⊢ VecProtoChainOwn m.Block (statePtr + 0x48#64) .full [] := by
    rw [show BitVec.zeroExtend 64 8#32 = 8#64 by decide, show statePtr + 72#64 = statePtr + 0x48#64 from rfl]
    dsimp only [ptsToU64]; rw [← AtomSep.sepConj_assoc, ptsTo_join_step (len_le64 _) (by decide)]
    exact pack_empty_vec_chain m.Block (statePtr + 0x48#64) (by bv_omega)
  have hrc_heap : (if rcCap = 0 then emp
      else ProtoChainSliceOwn m.Block rcBuf .full sd.receiverChains ∗
        ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * sd.receiverChains.length)) (104 * (rcCap - sd.receiverChains.length)) ∗
        m.Block rcBuf (104 * rcCap)) ⊢ VecProtoChainHeap m.Block rcCap rcBuf sd.receiverChains := by
    dsimp only [VecProtoChainHeap]; rw [pure_eq_emp hrc_p.2, emp_sepConj]; exact Entails.rfl
  have hvc_pack : (ptsToU64 (ab 0 + 324#64) .full (BitVec.ofNat 64 rcCap) ∗
      ptsToU64 (ab 0 + 324#64 + 8#64) .full rcBuf ∗
      ptsToU64 (ab 0 + 340#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗
      VecProtoChainHeap m.Block rcCap rcBuf sd.receiverChains) ⊢
      VecProtoChainOwn m.Block (ab 0 + 324#64) .full sd.receiverChains := by
    simpa [BitVec.add_assoc, BitVec.reduceAdd] using
      vecProtoChainOwn_of_words m.Block (ab 0 + 324#64) rcCap rcBuf sd.receiverChains
        (tr_ab0_off_bound hab (off := 324) (len := 24) (by omega))
  have hrk_pack := vec_open_close (block := m.Block) (statePtr + 0x30#64) rkCap rkBuf sd.rootKey hrk_p
  ir_branch_bv hrk_ne_cond
  · ir_sep_apply hrc_empty; ir_sep_apply hrc_heap
    have hrk_ne : sd.rootKey.length ≠ 32 := fun h32 => by rw [h32] at hrk_ne_cond; revert hrk_ne_cond; decide
    have hrk_bne : (sd.rootKey.length == 32) = false := beq_eq_false_iff_ne.mpr hrk_ne
    have hextr : trExtract sd selfSession = .error (.invalidSessionStructure .missingSenderChain) := by unfold trExtract; simp [hrk_bne]
    have hsessAfter : trSessionAfter sd = { sd with receiverChains := [] } := by unfold trSessionAfter; simp [hrk_bne]
    ir_enter; ir_alloca_reclaim (ab 0), 324, [252, 8, 1, 7, 7, 49]
    ir_sep_apply hrk_pack; ir_sep_apply (tr_sess_close_empty_rc m.Block statePtr sd hsd344); ir_sep_apply hvc_pack
    exact IRReaches.conseq (by rw [hsessAfter]; sep_perm) (tr_err_b5 .missingSenderChain _ _ hsret264 hextr)
  · ir_sep_apply hrc_empty; ir_sep_apply hrc_heap
    have hrk32 := ofNat64_eq_32_ne hrk_p.2.1 hrk_p.2.2.1 hrk_ne_cond
    have hrk_cap_nz : rkCap ≠ 0 := by have := hrk_p.2.1; omega
    dsimp only [PqTail] at hrk_pack ⊢; simp only [hrk_cap_nz, ↓reduceIte] at hrk_pack ⊢
    rcases list_eq_ofFn_32 hrk32 with ⟨rk, hrk_eq⟩
    ir_enter
    ir_sep_rw [show ptsTo rkBuf .full sd.rootKey = ptsTo rkBuf .full (List.ofFn rk) by rw [hrk_eq]]
    ir_sep_rw [ptsTo_split_rk rkBuf .full rk]
    cases hsc : sd.senderChain with
    | none =>
      dsimp only [OptProtoChainOwn]; ir_exists scTail; ir_pure_left hsc_p
      ir_copy_7b_uninit rkBuf, (ab 0 + 268#64), rk
      rw [show List.take 3 (leBytes32 (word32OfBytesLE [rk 0, rk 1, rk 2, rk 3] 0)) = [rk 0, rk 1, rk 2] by rw [le32_w32]; rfl,
          show ab 0 + BitVec.ofInt 64 28 + 243#64 = ab 0 + 268#64 + 3#64 by bv_omega]
      ir_branch_bv hsc_eq
      · ir_sep_rw [← ptsTo_split_7b_hi rkBuf .full (rk 0) (rk 1) (rk 2) (rk 3) (rk 4) (rk 5) (rk 6)]
        ir_sep_rw [← ptsTo_split_rk rkBuf .full rk]; rw [← hrk_eq]
        ir_sep_rw [← ptsTo_split_7b_hi (ab 0 + 268#64) .full (rk 0) (rk 1) (rk 2) (rk 3) (rk 4) (rk 5) (rk 6)]
        rw [trunc8_zext32]; ir_enter; ir_undef uA; ir_undef uB; ir_undef uC; ir_undef uD; ir_undef uE; ir_undef uF
        have hsc_pack := pack_opt_sc_none (block := m.Block) (statePtr + 0x90#64) scTail hsc_p
        rw [← hsc] at hsc_pack
        ir_sep_apply hrk_pack; ir_sep_apply hsc_pack; ir_sep_apply (tr_sess_close_empty_rc m.Block statePtr sd hsd344)
        exact IRReaches.conseq (by dsimp only [trB9Base]; simp only [BitVec.add_assoc]; sep_perm)
          (tr_b9_none_ok rcCap rcBuf rk _ _ _ _ _ _ _ _ _ _ _ _ _ _ hab hsret264 hself hrk32 hrk_eq hsc hrc_p.2.2.1 hrcs)
      · exfalso; revert hsc_eq; decide
    | some ch =>
      dsimp only [OptProtoChainOwn, ProtoChainOwn]; ir_pure_left hch104
      replace hch104 : (statePtr + 0x90#64).toNat + 104 ≤ 2 ^ 64 := hch104
      ir_sep_apply (open_vec_at (statePtr + 0x90#64) ch.senderRatchetKey); ir_exists srCap; ir_exists srBuf; ir_pure_left hsr_p
      ir_copy_7b_uninit rkBuf, (ab 0 + 268#64), rk
      rw [show List.take 3 (leBytes32 (word32OfBytesLE [rk 0, rk 1, rk 2, rk 3] 0)) = [rk 0, rk 1, rk 2] by rw [le32_w32]; rfl,
          show ab 0 + BitVec.ofInt 64 28 + 243#64 = ab 0 + 268#64 + 3#64 by bv_omega]
      ir_branch_bv hsc_eq
      · exact False.elim (cap_add1_eq0_absurd hsr_p.2.2.1 hsc_eq)
      · ir_sep_rw [← ptsTo_split_7b_hi rkBuf .full (rk 0) (rk 1) (rk 2) (rk 3) (rk 4) (rk 5) (rk 6)]
        ir_sep_rw [← ptsTo_split_rk rkBuf .full rk]; rw [← hrk_eq]; ir_sep_apply hrk_pack
        ir_sep_rw [← ptsTo_split_7b_hi (ab 0 + 268#64) .full (rk 0) (rk 1) (rk 2) (rk 3) (rk 4) (rk 5) (rk 6)]
        ir_enter; ir_alloca_split (ab 0), [28, 40, 184]; ir_steps
        ir_sep_apply (vec_slice_open (block := m.Block) srCap srBuf ch.senderRatchetKey hsr_p.2.1)
        refine wpOps_call_deser_gen 2 0 1 5 (ab 0 + 28#64) srBuf .full ch.senderRatchetKey
          ⟨ab 0 + 28#64, srBuf, .full, ch.senderRatchetKey, rfl⟩ rfl rfl rfl
          ⟨by have := hsr_p.2.1; have := hsr_p.2.2.1; omega, tr_ab0_off_bound hab (off := 28) (len := 40) (by omega),
           by have := hsr_p.2.1; have := hsr_p.2.2.2.2; omega⟩ (by sep_frame; exact Entails.rfl) ?_
        ir_sep_apply (vec_slice_close (block := m.Block) (statePtr + 0x90#64) srCap srBuf ch.senderRatchetKey hsr_p)
        cases hdes_sr : PublicKey.deserialize ch.senderRatchetKey with
        | error eSr =>
          have hrk_beq : (sd.rootKey.length == 32) = true := beq_iff_eq.mpr hrk32
          have hdec_err : protoOptSenderChainDecode sd.senderChain = .error (.invalidSessionStructure .missingSenderChain) := by
            simp [hsc, protoOptSenderChainDecode, protoSenderChainDecode, curveKeyPairDecode, hdes_sr]
          have hextr : trExtract sd selfSession = .error (.invalidSessionStructure .missingSenderChain) := by unfold trExtract; simp [hrk_beq, hdec_err]
          have hsessAfter : trSessionAfter sd = { sd with receiverChains := [] } := by unfold trSessionAfter; simp [hrk_beq, hdec_err]
          ir_sep_apply (curvePubKeyResultOwn_forget_err (ab 0 + 28#64) eSr); ir_bupd; ir_steps; ir_branch_bv hne
          · exfalso; revert hne; decide
          · ir_enter; ir_alloca_reclaim (ab 0), 324, [28, 1, 39, 184, 8, 1, 7, 7, 49]
            have hclose_sc := pack_opt_sc_some (block := m.Block) (statePtr + 0x90#64) ch hch104
            rw [← hsc] at hclose_sc
            ir_sep_apply hclose_sc; ir_sep_apply (tr_sess_close_empty_rc m.Block statePtr sd hsd344); ir_sep_apply hvc_pack
            exact IRReaches.conseq (by rw [hsessAfter]; sep_perm) (tr_err_b5 .missingSenderChain _ _ hsret264 hextr)
        | ok srPk =>
          rcases list_eq_ofFn_32 (show srPk.bytes.toList.length = 32 by simp) with ⟨sr, hsr_eq⟩
          dsimp only [CurvePubKeyResultOwn, PublicKeyAt]; ir_exists pad7sr; ir_pure_left ⟨_, hpad7sr⟩; ir_pure_left _
          ir_steps; ir_branch_bv hne
          · exact IRReaches.conseq (by dsimp only [trSrCore]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
              (tr_ir_sr_ok rcCap rcBuf rk sr ch srPk pad7sr hab hsret264 hsd344 hch104 hself hrk32 hrk_eq hsc
                hdes_sr hsr_eq hpad7sr hrc_p.2.2.1 hrcs)
          · exfalso; revert hne; decide

end TrProofs

/-! ## 3. Callee Environment & Top-Level `AbiCallOk` Contracts (`P117`) -/

private theorem tr_callees_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (statePtr : BitVec 64) (sd : ProtoSessionData) (mcs : Nat)
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hRemoteIk : ∀ remSret : BitVec 64,
      AbiCallOk onExit (pl.symAddr sessionStateRemoteIkSym) ctx
        (sessionStateRemoteIkExactSpec pl m.Block remSret statePtr .full (trSessionAfter sd) 176))
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64)
    (hmcs_drop : 96 + m.freeStackNeed ≤ mcs) (hmcs_176 : 176 ≤ mcs) :
    VDec.Lift.CalleeAbiEnv onExit trFromSessionStateAtom pl ctx mcs
      tripleRatchetFromSessMachCFG.symSigs
      (trCallees m statePtr sd) tripleRatchetFromSessMachCFG.sretSyms := by
  have hnv : ∀ {t} r, r ∈ trFromSessionStateAtom.relocs →
      (r.kind = Arm64.Obj.RelocKind.call26 ∨ r.kind = Arm64.Obj.RelocKind.jump26) →
      r.target = t → pl.veneerAt trFromSessionStateAtom.id r.offset = none :=
    fun r _ _ _ => hpl.no_veneers trFromSessionStateAtom.id r.offset
  refine calleeAbiEnv_ofList fun i _ hp => ?_
  match i with
  | 0 => cases hp; exact calleeEntryOk_abi rfl hnv fun _ ⟨ptr, req, pa, sa, hs⟩ =>
      ⟨_, hs, {}, by dsimp only [freeBlockNoRefundSpec]; omega, dealloc_no_refund_in_runtime_ctx m ptr req pa sa hpl hrt hm⟩
  | 1 => cases hp; exact calleeEntryOk_abi_sret rfl hnv fun _ ⟨remSret, hs⟩ =>
      ⟨_, hs, {}, hmcs_176, hRemoteIk remSret⟩
  | 2 => cases hp; exact calleeEntryOk_abi_sret rfl hnv fun _ ⟨sretPtr, slicePtr, dqSlice, bs, hs⟩ =>
      ⟨_, hs, {}, Nat.zero_le _, public_key_deserialize_sym_ok sretPtr slicePtr dqSlice bs hpl hcore hlog hlog_align hlog_bnd⟩
  | 3 => cases hp; exact calleeEntryOk_abi_sret rfl hnv fun _ ⟨sretPtr, slicePtr, dqSlice, bs, hs⟩ =>
      ⟨_, hs, {}, Nat.zero_le _, public_key_try_from_sym_ok sretPtr slicePtr dqSlice bs hpl hcore hlog hlog_align hlog_bnd⟩
  | 4 => cases hp; exact calleeEntryOk_abi_atom rfl hnv fun _ ⟨hdrPtr, chs, pa, sa, hs⟩ =>
      ⟨_, hs, {}, hmcs_drop, drop_glue_vec_chain_atom_ok m hdrPtr chs pa sa hpl hdrop hrt hm⟩
  | 5 => cases hp; exact calleeEntryOk_abi_atom rfl hnv fun _ ⟨selfPtr, tag, payload40, hs⟩ =>
      ⟨_, hs, {}, by dsimp only [dropGlueSpeCopySpec]; omega, drop_glue_spe_copy_le27_atom_ok selfPtr tag payload40 hdrop⟩
  | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 => cases hp; exact calleeEntryOk_data
  | _ + 14 => simp at hp

/-- Full `AbiCallOk` for `P117` (`trFromSessionStateAtom`) parameterized
by exact `SessionState::remote_identity_key`. -/
public theorem tr_from_session_state_of_exact_remote_ik_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr statePtr : BitVec 64)
    (sd : ProtoSessionData) (selfSession : Bool)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hrat : ctx ⊢ ProtocolRatchetCoreCtx pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl) (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hRemoteIk : ∀ remSret : BitVec 64,
      AbiCallOk onExit (pl.symAddr sessionStateRemoteIkSym) ctx
        (sessionStateRemoteIkExactSpec pl m.Block remSret statePtr .full (trSessionAfter sd) 176))
    (hrcs : (∃ tr, trExtract sd selfSession = .ok tr) → ProtoReceiverChainsWf sd.receiverChains := by intro _; simp)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide)
    (hphys : trFromPhysNeed ≤ physNeed := by omega)
    (hslots : trFromSlotsNeed ≤ slotsNeed := by omega)
    (hstack : trFromStackNeed m ≤ stackNeed := by omega) :
    AbiCallOk onExit (pl.atomAddr trFromSessionStateAtom.id) ctx
      (trFromSessionStateSpec m.Heap m.Block trExtract trSessionAfter
        sretPtr statePtr sd selfSession physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  have _ := hphys; have _ := hslots
  have hcode : ctx ⊢ CodeAtomLoaded trFromSessionStateAtom pl :=
    Entails.trans hrat (by unfold ProtocolRatchetCoreCtx; sep_cancel)
  have hcst3a0 : ctx ⊢ cst3a0 pl :=
    Entails.trans hro (Entails.trans (by unfold ProtocolMergedRoCtx; sep_cancel) (cst16_off3a0_ptsTo hpl))
  have hmcs_176 : 176 ≤ stackNeed - 496 := by unfold trFromStackNeed at hstack; omega
  have hmcs_drop : 96 + m.freeStackNeed ≤ stackNeed - 496 := by unfold trFromStackNeed at hstack; omega
  refine abiCallOk_absorb_pers hcst3a0 ?_
  refine liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds_mod16
    trFromSessionStateAtom tripleRatchetFromSessMachCFG
    tripleRatchetFromSessHints tripleRatchetFromSessIR
    (trCallees m statePtr sd)
    ((trFromSessionStateSpec m.Heap m.Block trExtract trSessionAfter
        sretPtr statePtr sd selfSession physAvail slotsAvail physNeed slotsNeed stackNeed).frame (cst3a0 pl))
    5 0 (stackNeed - 496) hcode tripleRatchetFromSess_decompiled
    tripleRatchetFromSess_all64 rfl rfl rfl
    (by unfold trFromStackNeed at hstack; dsimp only [AtomSep.AbiSpec.frame, trFromSessionStateSpec,
          tripleRatchetFromSessHints]; omega)
    {}
    (tr_callees_ok m statePtr sd (stackNeed - 496) hpl hcore hdrop hlog hrt hm hRemoteIk
      hlog_align hlog_bnd hmcs_drop hmcs_176)
    ?_
    (hnonnull := FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by omega))
  intro ab args hab
  cases hpack : VDec.Lift.packArgsSret 5 args with
  | none =>
    simp only [abiCallSpecSret, VDec.Lift.abiCallPreSret, hpack, Option.elim]
    ir_pure_left h; exact False.elim h
  | some regs =>
    obtain ⟨sretV, stateV, selfV, x2V, x3V, x4V, rfl⟩ := packArgsSret_5_some hpack
    ir_sep_rw [tr_allocas_uninit_eq ab]
    ir_sep_rw [show (abiCallSpecSret 5 0
        ((trFromSessionStateSpec m.Heap m.Block trExtract trSessionAfter
            sretPtr statePtr sd selfSession physAvail slotsAvail physNeed slotsNeed stackNeed).frame
          (cst3a0 pl))).pre [.i64 sretV, .i64 stateV, .i64 selfV, .i64 x2V, .i64 x3V, .i64 x4V] =
      (⌜sretV = sretPtr ∧ stateV = statePtr ∧ (selfV.truncate 32 != 0#32) = selfSession ∧
          sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 264 ≤ 2 ^ 64 ∧
          physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
        ptsToUninit sretPtr 264 ∗ SessionStructureOwn m.Block statePtr .full sd ∗
        m.Heap physAvail slotsAvail) ∗ cst3a0 pl by
      dsimp only [abiCallSpecSret]; rw [VDec.Lift.abiCallPreSret_5]
      dsimp only [AtomSep.AbiSpec.frame, trFromSessionStateSpec]]
    ir_pure_left ⟨hsret_eq, hstate_eq, hself, _, hsret264, _, _⟩; subst sretV stateV
    exact IRReaches.conseq (by sep_perm) (tr_ir_ok hab hsret264 hself hrcs)

/-- Self-contained `AbiCallOk` for `P117` (`trFromSessionStateAtom`) discharging
`SessionState::remote_identity_key` via `Protocol.SessionBuild3`. -/
public theorem tr_from_session_state_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr statePtr : BitVec 64)
    (sd : ProtoSessionData) (selfSession : Bool)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hrat : ctx ⊢ ProtocolRatchetCoreCtx pl) (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hrcs : (∃ tr, trExtract sd selfSession = .ok tr) → ProtoReceiverChainsWf sd.receiverChains := by intro _; simp)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide)
    (hphys : trFromPhysNeed ≤ physNeed := by omega)
    (hslots : trFromSlotsNeed ≤ slotsNeed := by omega)
    (hstack : trFromStackNeed m ≤ stackNeed := by omega) :
    AbiCallOk onExit (pl.atomAddr trFromSessionStateAtom.id) ctx
      (trFromSessionStateSpec m.Heap m.Block trExtract trSessionAfter
        sretPtr statePtr sd selfSession physAvail slotsAvail physNeed slotsNeed stackNeed) :=
  tr_from_session_state_of_exact_remote_ik_atom_ok m sretPtr statePtr sd selfSession
    physAvail slotsAvail physNeed slotsNeed stackNeed hpl hcore hrat hdrop hro hlog hrt hm
    (fun remSret => session_state_remote_ik_exact_sym_ok m.Block remSret statePtr .full
      (trSessionAfter sd) 176 hpl hcore hsess hdrop hlog (by omega) hlog_align hlog_bnd)
    hrcs hlog_align hlog_bnd hphys hslots hstack

/-- Symbol-level `AbiCallOk` for `P117` (`trFromSessionStateSym`, `hpl.sym_38`). -/
public theorem tr_from_session_state_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr statePtr : BitVec 64)
    (sd : ProtoSessionData) (selfSession : Bool)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hrat : ctx ⊢ ProtocolRatchetCoreCtx pl) (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hrcs : (∃ tr, trExtract sd selfSession = .ok tr) → ProtoReceiverChainsWf sd.receiverChains := by intro _; simp)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide)
    (hphys : trFromPhysNeed ≤ physNeed := by omega)
    (hslots : trFromSlotsNeed ≤ slotsNeed := by omega)
    (hstack : trFromStackNeed m ≤ stackNeed := by omega) :
    AbiCallOk onExit (pl.symAddr trFromSessionStateSym) ctx
      (trFromSessionStateSpec m.Heap m.Block trExtract trSessionAfter
        sretPtr statePtr sd selfSession physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  rw [show pl.symAddr trFromSessionStateSym = _ from hpl.sym_38]
  exact tr_from_session_state_atom_ok m sretPtr statePtr sd selfSession
    physAvail slotsAvail physNeed slotsNeed stackNeed
    hpl hcore hsess hrat hdrop hro hlog hrt hm hrcs hlog_align hlog_bnd hphys hslots hstack

/-- Lifts `DefsSpecsHkdf.sessionStateRemoteIkSpec` (when `sd.remoteIdentityPublic` is valid or
empty) to `trFromSessionStateSpec` without requiring `ProtocolSessionCoreCtx`. -/
public theorem tr_from_session_state_of_remote_ik_spec_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr statePtr : BitVec 64)
    (sd : ProtoSessionData) (selfSession : Bool)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hok : sd.remoteIdentityPublic.isEmpty = true ∨ ∃ ik, decodeIdentityKey sd.remoteIdentityPublic = .ok ik)
    (hpl : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hrat : ctx ⊢ ProtocolRatchetCoreCtx pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl) (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hRemoteIkSpec : ∀ remSret : BitVec 64,
      AbiCallOk onExit (pl.symAddr sessionStateRemoteIkSym) ctx
        (sessionStateRemoteIkSpec m.Block remSret statePtr .full (trSessionAfter sd) 176))
    (hrcs : (∃ tr, trExtract sd selfSession = .ok tr) → ProtoReceiverChainsWf sd.receiverChains := by intro _; simp)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide)
    (hphys : trFromPhysNeed ≤ physNeed := by omega)
    (hslots : trFromSlotsNeed ≤ slotsNeed := by omega)
    (hstack : trFromStackNeed m ≤ stackNeed := by omega) :
    AbiCallOk onExit (pl.symAddr trFromSessionStateSym) ctx
      (trFromSessionStateSpec m.Heap m.Block trExtract trSessionAfter
        sretPtr statePtr sd selfSession physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  rw [show pl.symAddr trFromSessionStateSym = _ from hpl.sym_38]
  have hrem_eq : (trSessionAfter sd).remoteIdentityPublic = sd.remoteIdentityPublic := by
    rcases TripleRatchet10a.tr_session_after_eq sd with h | h <;> rw [h]
  exact tr_from_session_state_of_exact_remote_ik_atom_ok m sretPtr statePtr sd selfSession
    physAvail slotsAvail physNeed slotsNeed stackNeed hpl hcore hrat hdrop hro hlog hrt hm
    (fun remSret => remote_ik_spec_lift_exact hrem_eq hok (hRemoteIkSpec remSret))
    hrcs hlog_align hlog_bnd hphys hslots hstack

end LibsignalBinary.Proofs.Protocol.TripleRatchet11
