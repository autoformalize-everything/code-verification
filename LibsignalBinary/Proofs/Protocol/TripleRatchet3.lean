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
public import LibsignalBinary.Proofs.Protocol.TripleRatchet1 -- proof-setup: allow-public-import
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.IR.Ergonomics
import ProofLib.VDec.Lift.FnSound
import ProofLib.VDec.Lift.AbiBridge
import GeneratedLean.ProtocolAtoms
import GeneratedLean.VDec.ProtoTripleApplyDecomp
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionMutators1
import LibsignalBinary.Proofs.Protocol.TripleRatchetV1Common

/-!
# `TripleRatchet::apply_to_session_state` VDec Verification (`Protocol.TripleRatchet3`, `P119`)

Proves `tr_apply_to_session_state_atom_ok` and `tr_apply_to_session_state_sym_ok` (`P119`,
`0x268f60`) via `ProofLib.VDec` over `GeneratedLean.VDec.ProtoTripleApplyDecomp` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Protocol.TripleRatchet3

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk AbiSpec Dfrac Entails SepPersistent SepProp
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add ptsToUninit_zero
  bupd_intro bupd_mono bupd_frame_r
  emp_sepConj sepConj_assoc sepConj_mono_left sepConj_mono_right
  sepExists_intro pure_sepConj_intro_left
)
open AtomSep.ObjLink (CodeAtomLoaded LinkPlacement)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (SenderChain TripleRatchet)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rdlAllocSpec rustNoAllocShimSpec)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolCoreCtx ProtocolAllocDropCtx ProtocolSessionCoreCtx
  ro_alias_cst16_off3b0
)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (ProtocolRatchetCoreCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord RustVecU8Own ProtoChainKeyData ProtoChainData ProtoChainOwn VecProtoChainOwn
  OptProtoChainKeyOwn OptProtoChainOwn OptPendingPreKeyOwn OptPendingKyberOwn
  ProtoSessionData SessionStructureOwn PublicKeyAt PrivateKeyAt KeyPairAt IdentityKeyAt
  ChainKeyAt OptSenderChainAt RatchetStateOwn TripleRatchetOwn
)
open LibsignalBinary.Proofs.Protocol.DropGlue (
  freeBlockNoRefundSpec dropGlueVecMkSpec dropGlueVecChainSpec
  drop_glue_vec_message_key_atom_ok drop_glue_vec_chain_atom_ok
)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  BoxSliceRegsOwn publicKeySerializeSpec public_key_serialize_sym_ok
  privateKeySerializeSpec private_key_serialize_sym_ok
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  ofNat64_eq_zero_iff ofNat64_add_one_ne_zero memcpy_in_rt
)
open LibsignalBinary.Proofs.Protocol.SessionMutators1 (
  dealloc_no_refund_in_runtime_ctx slt_one_eq_true_iff
)
open LibsignalBinary.Proofs.Protocol.TripleRatchet1 (
  trApplyToSessionStateAtom trApplyToSessionStateSym applyTrProto
  trApplyPhysNeed trApplySlotsNeed trApplyStackNeed trApplyToSessionStateSpec
  orr_4_of_align16 cst16_off3b0_extract cst16_off3b0_le128 tr_forget_iks tr_forget_rs_tail
  someScBytes someScBytes_len optSenderChain_some_eq
)
open LibsignalBinary.Proofs.Protocol.TripleRatchetV1Common (
  uninit_join_eq ptsTo_split_n ptsTo_join_u64_3 open_vec_at vec_open_close
  pack_opt_sc_none pack_opt_sc_some pack_opt_ck_some
)
open LibsignalBinary.Generated.Protocol (cst16_off3b0Atom cst16_off3b0AtomId)
open GeneratedLean.VDec.ProtoTripleApplyDecomp (
  protoTripleApplyMachCFG protoTripleApplyHints protoTripleApplyIR
  protoTripleApply_decompiled protoTripleApply_all64
  protoTripleApply_ir_0 protoTripleApply_ir_1 protoTripleApply_ir_2 protoTripleApply_ir_3
  protoTripleApply_ir_4 protoTripleApply_ir_7 protoTripleApply_ir_8 protoTripleApply_ir_9
  protoTripleApply_ir_10 protoTripleApply_ir_11 protoTripleApply_ir_12 protoTripleApply_ir_13
  protoTripleApply_ir_14 protoTripleApply_ir_15 protoTripleApply_ir_16 protoTripleApply_ir_17
  protoTripleApply_ir_18 protoTripleApply_ir_19 protoTripleApply_ir_20 protoTripleApply_ir_21
  protoTripleApply_ir_25 protoTripleApply_ir_26 protoTripleApply_ir_27 protoTripleApply_ir_28
  protoTripleApply_ir_29 protoTripleApply_ir_30 protoTripleApply_ir_31
)
open VDec.IR (CalleeEnv IRReaches Val)
open VDec.Lift (
  abiCallPost abiCallSpec abiCallSpecSret abiCallOk_conseq_bupd_ctx irFnOkWith_abi2
  calleeEnvOfList calleeAbiEnv_ofList CalleeAbiEnv
  calleeEntryOk_abi calleeEntryOk_abi_atom calleeEntryOk_abi_sret calleeEntryOk_data
  liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds_mod16
)

attribute [local irreducible]
  RustVecU8Own VecProtoChainOwn OptPendingPreKeyOwn OptPendingKyberOwn IdentityKeyAt

local macro "ir_blk" b:term : tactic => `(tactic| (
  refine IRReaches.step rfl ?_; dsimp only [VDec.IR.wpBlock, $b:term]; ir_steps))

/-! ## 1. Frame Definitions & Spatial Helpers -/

private def TrSessionFrame (block : BitVec 64 → Nat → SepProp) (statePtr : BitVec 64)
    (sd : ProtoSessionData) : SepProp :=
  RustVecU8Own block statePtr .full sd.localIdentityPublic ∗
  RustVecU8Own block (statePtr + 0x18#64) .full sd.remoteIdentityPublic ∗
  RustVecU8Own block (statePtr + 0x60#64) .full sd.aliceBaseKey ∗
  OptPendingPreKeyOwn block (statePtr + 0xf8#64) .full sd.pendingPreKey ∗
  OptPendingKyberOwn block (statePtr + 0x128#64) .full sd.pendingKyberPreKey ∗
  ptsToU32 (statePtr + 0x148#64) .full sd.sessionVersion ∗
  ptsToU32 (statePtr + 0x150#64) .full sd.remoteRegistrationId ∗
  ptsToU32 (statePtr + 0x154#64) .full sd.localRegistrationId

private def TrMidFrame (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp)
    (ab0 trPtr statePtr : BitVec 64) (tr : TripleRatchet (List (BitVec 8)))
    (sd : ProtoSessionData) : SepProp :=
  ptsTo (pl.atomAddr cst16_off3b0AtomId) .discarded cst16_off3b0Atom.bytes ∗
  ptsToUninit ab0 128 ∗
  VecProtoChainOwn block trPtr .full (tr.ratchet.receiverChains.map .ofReceiverChain) ∗
  ptsToUninit (trPtr + 0x18#64) 152 ∗
  RustVecU8Own block (trPtr + 0xb0#64) .full tr.pqrState ∗ ptsToUninit (trPtr + 0xc8#64) 64 ∗
  TrSessionFrame block statePtr sd ∗
  RustVecU8Own block (statePtr + 0x30#64) .full (keyToBytes32 tr.ratchet.rootKey) ∗
  VecProtoChainOwn block (statePtr + 0x48#64) .full sd.receiverChains ∗
  RustVecU8Own block (statePtr + 0x78#64) .full sd.pqRatchetState ∗
  ptsToU32 (statePtr + 0x14c#64) .full tr.ratchet.previousCounter

private def TrB3Frame (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp)
    (ab0 trPtr statePtr newRkBuf oldRkBuf : BitVec 64) (oldRkCap : Nat)
    (tr : TripleRatchet (List (BitVec 8))) (sd : ProtoSessionData) (scBs : List (BitVec 8)) : SepProp :=
  ptsTo (pl.atomAddr cst16_off3b0AtomId) .discarded cst16_off3b0Atom.bytes ∗
  ptsTo ab0 .full scBs ∗ ptsToUninit (ab0 + 104#64) 24 ∗
  VecProtoChainOwn block trPtr .full (tr.ratchet.receiverChains.map .ofReceiverChain) ∗
  ptsTo (trPtr + 0x18#64) .full scBs ∗ ptsToUninit (trPtr + 0x80#64) 48 ∗
  RustVecU8Own block (trPtr + 0xb0#64) .full tr.pqrState ∗ ptsToUninit (trPtr + 0xc8#64) 64 ∗
  TrSessionFrame block statePtr sd ∗
  ptsToU64 (statePtr + 0x30#64) .full (BitVec.ofNat 64 oldRkCap) ∗
  ptsToU64 (statePtr + 0x38#64) .full oldRkBuf ∗
  ptsToU64 (statePtr + 0x40#64) .full (BitVec.ofNat 64 sd.rootKey.length) ∗
  ptsTo newRkBuf .full (keyToBytes32 tr.ratchet.rootKey) ∗ block newRkBuf 32 ∗
  VecProtoChainOwn block (statePtr + 0x48#64) .full sd.receiverChains ∗
  RustVecU8Own block (statePtr + 0x78#64) .full sd.pqRatchetState ∗
  OptProtoChainOwn block (statePtr + 0x90#64) .full sd.senderChain ∗
  ptsToU32 (statePtr + 0x14c#64) .full sd.previousCounter

private def ScWords (statePtr w21 w22 w23 w24 w25 : BitVec 64) (w28 : BitVec 32)
    (ckPad : List (BitVec 8)) : SepProp :=
  ptsToU64 (statePtr + 0x90#64) .full w21 ∗ ptsToU64 (statePtr + 0x98#64) .full w22 ∗
  ptsToU64 (statePtr + 0xa0#64) .full w21 ∗ ptsToU64 (statePtr + 0xa8#64) .full w23 ∗
  ptsToU64 (statePtr + 0xb0#64) .full w24 ∗ ptsToU64 (statePtr + 0xb8#64) .full w23 ∗
  ptsToU64 (statePtr + 0xc0#64) .full 0#64 ∗ ptsToU64 (statePtr + 0xc8#64) .full 8#64 ∗
  ptsToU64 (statePtr + 0xd0#64) .full 0#64 ∗ ptsToU64 (statePtr + 0xd8#64) .full 32#64 ∗
  ptsToU64 (statePtr + 0xe0#64) .full w25 ∗ ptsToU64 (statePtr + 0xe8#64) .full 32#64 ∗
  ptsToU32 (statePtr + 0xf0#64) .full w28 ∗ ptsTo (statePtr + 0xf4#64) .full ckPad

private theorem ofNat64_ne_zero {n : Nat} (h64 : n < 2 ^ 64) (hne : n ≠ 0) :
    (BitVec.ofNat 64 n == 0#64) = false :=
  Bool.eq_false_iff.mpr fun hz => hne ((ofNat64_eq_zero_iff h64).mp hz)

private theorem vecBuf_clear (ptr : BitVec 64) (cap : Nat) (v : List (BitVec 8))
    (hle : v.length ≤ cap) (hbd : ptr.toNat + cap ≤ 2 ^ 64) :
    (ptsTo ptr .full v ∗ ptsToUninit (ptr + BitVec.ofNat 64 v.length) (cap - v.length)) ⊢
      |==> ptsToUninit ptr cap :=
  Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full ptr v))
    (Entails.trans (bupd_frame_r _ _) (bupd_mono (by
      rw [← ptsToUninit_add (by omega), Nat.add_sub_of_le hle]; exact Entails.rfl)))

private theorem forget_hdr24 (p w0 w1 w2 : BitVec 64) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) ⊢
      |==> ptsToUninit p 24 := by
  rw [ptsTo_join_u64_3]
  exact (show (leBytes64 w0 ++ leBytes64 w1 ++ leBytes64 w2).length = 24 by simp) ▸ ptsTo_uninit_of_full p _

private theorem forget_ck32 (p w0 w1 w2 : BitVec 64) (w3 : BitVec 32)
    (pad : List (BitVec 8)) (hpad : pad.length = 4) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2 ∗
      ptsToU32 (p + 24#64) .full w3 ∗ ptsTo (p + 28#64) .full pad) ⊢ |==> ptsToUninit p 32 := by
  have h1 := ptsTo_join_u64_3 p w0 w1 w2
  have h2 : (ptsToU32 (p + 24#64) .full w3 ∗ ptsTo (p + 28#64) .full pad) =
      ptsTo (p + 24#64) .full (leBytes32 w3 ++ pad) := by
    dsimp only [ptsToU32]
    simpa [BitVec.add_assoc, BitVec.reduceAdd] using (ptsTo_append (addr := p + 24#64) (dq := .full) (bs1 := leBytes32 w3) (bs2 := pad) (by simp [hpad])).symm
  have hlen24 : (leBytes64 w0 ++ leBytes64 w1 ++ leBytes64 w2).length = 24 := by simp
  have h12 : (ptsTo p .full (leBytes64 w0 ++ leBytes64 w1 ++ leBytes64 w2) ∗
      ptsTo (p + 24#64) .full (leBytes32 w3 ++ pad)) =
      ptsTo p .full ((leBytes64 w0 ++ leBytes64 w1 ++ leBytes64 w2) ++ (leBytes32 w3 ++ pad)) := by
    simpa [hlen24] using (ptsTo_append (addr := p) (dq := .full)
      (bs1 := leBytes64 w0 ++ leBytes64 w1 ++ leBytes64 w2) (bs2 := leBytes32 w3 ++ pad) (by simp [hpad])).symm
  rw [show (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2 ∗
      ptsToU32 (p + 24#64) .full w3 ∗ ptsTo (p + 28#64) .full pad) =
      ((ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) ∗
       (ptsToU32 (p + 24#64) .full w3 ∗ ptsTo (p + 28#64) .full pad)) by simp only [sepConj_assoc],
      h1, h2, h12]
  exact (show ((leBytes64 w0 ++ leBytes64 w1 ++ leBytes64 w2) ++ (leBytes32 w3 ++ pad)).length = 32 by simp [hpad]) ▸
    ptsTo_uninit_of_full p _

private theorem pair_le128_eq (p w0 w1 : BitVec 64) :
    ptsTo p .full (leBytes128 (w1 ++ w0)) = (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1) := by
  rw [AtomSep.Pure.leBytes128_append, ← SessionClone0.ptsToU64_pair_eq p]

private theorem pack_rustVecU8_exact {block : BitVec 64 → Nat → SepProp}
    {hdrPtr buf : BitVec 64} {v : List (BitVec 8)}
    (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) (h63 : v.length < 2 ^ 63) (hnz : v.length ≠ 0)
    (hne : buf ≠ 0#64) (hbnd : buf.toNat + v.length ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 v.length) ∗ ptsToU64 (hdrPtr + 8#64) .full buf ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 v.length) ∗
      ptsTo buf .full v ∗ block buf v.length) ⊢ RustVecU8Own block hdrPtr .full v := by
  refine Entails.trans ?_ (vec_open_close hdrPtr v.length buf v ⟨hhdr, Nat.le_refl _, h63, hne, hbnd⟩)
  dsimp only [TripleRatchetV1Common.PqTail]
  simp only [hnz, ↓reduceIte, Nat.sub_self, ptsToUninit_zero, emp_sepConj]; sep_cancel

private theorem pack_rk32 {block : BitVec 64 → Nat → SepProp} {statePtr newRkBuf : BitVec 64}
    (rk : List (BitVec 8)) (hrk32 : rk.length = 32)
    (hrk24 : (statePtr + 0x30#64).toNat + 24 ≤ 2 ^ 64) (hne : newRkBuf ≠ 0#64) (hbd : newRkBuf.toNat + 32 ≤ 2 ^ 64) :
    (ptsToU64 (statePtr + 0x30#64) .full 32#64 ∗ ptsToU64 (statePtr + 0x38#64) .full newRkBuf ∗
      ptsToU64 (statePtr + 0x40#64) .full 32#64 ∗ ptsTo newRkBuf .full rk ∗ block newRkBuf 32) ⊢
      RustVecU8Own block (statePtr + 0x30#64) .full rk := by
  have h := pack_rustVecU8_exact (block := block) (hdrPtr := statePtr + 0x30#64) (buf := newRkBuf) (v := rk)
    hrk24 (by omega) (by omega) hne (by omega)
  rw [hrk32] at h; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; exact h

private theorem pack_none_sc {block : BitVec 64 → Nat → SepProp}
    {statePtr w22 w23 w24 w25 : BitVec 64} {w28 : BitVec 32} {ckPad : List (BitVec 8)}
    (hst344 : statePtr.toNat + 344 ≤ 2 ^ 64) (hckPad : ckPad.length = 4) :
    ScWords statePtr vecNoneNicheWord w22 w23 w24 w25 w28 ckPad ⊢
      OptProtoChainOwn block (statePtr + 0x90#64) .full none := by
  let tailBs : List (BitVec 8) :=
    leBytes64 w22 ++ (leBytes64 vecNoneNicheWord ++ (leBytes64 w23 ++ (leBytes64 w24 ++
    (leBytes64 w23 ++ (leBytes64 0#64 ++ (leBytes64 8#64 ++ (leBytes64 0#64 ++
    (leBytes64 32#64 ++ (leBytes64 w25 ++ (leBytes64 32#64 ++ (leBytes32 w28 ++ ckPad)))))))))))
  refine Entails.trans ?_ (pack_opt_sc_none (block := block) (statePtr + 0x90#64) tailBs
    ⟨by bv_omega, by simp [tailBs, hckPad]⟩)
  unfold ScWords ptsToU64 ptsToU32; dsimp only [tailBs]
  repeat rw [ptsTo_append (by simp [hckPad])]
  simp only [AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes32_length, BitVec.add_assoc, BitVec.reduceAdd]
  sep_cancel

private theorem pack_some_sc {block : BitVec 64 → Nat → SepProp}
    {statePtr pubBuf privBuf ckBuf : BitVec 64} {sc : SenderChain} {ckPad : List (BitVec 8)}
    (hst344 : statePtr.toNat + 344 ≤ 2 ^ 64) (hckPad : ckPad.length = 4)
    (hpubNe : pubBuf ≠ 0#64) (hpubBd : pubBuf.toNat + 33 ≤ 2 ^ 64)
    (hprivNe : privBuf ≠ 0#64) (hprivBd : privBuf.toNat + 32 ≤ 2 ^ 64)
    (hckNe : ckBuf ≠ 0#64) (hckBd : ckBuf.toNat + 32 ≤ 2 ^ 64) :
    (ptsTo pubBuf .full sc.ratchetKey.publicKey.serialize ∗ block pubBuf 33 ∗
      ptsTo privBuf .full sc.ratchetKey.privateKey.bytes.toList ∗ block privBuf 32 ∗
      ptsTo ckBuf .full (keyToBytes32 sc.chainKey.key) ∗ block ckBuf 32 ∗
      ScWords statePtr 33#64 pubBuf 32#64 privBuf ckBuf sc.chainKey.index ckPad) ⊢
      OptProtoChainOwn block (statePtr + 0x90#64) .full (some (.ofSenderChain sc)) := by
  have hpubLen : sc.ratchetKey.publicKey.serialize.length = 33 := by
    simp [CryptoGames.LibsignalSession.PublicKey.serialize, sc.ratchetKey.publicKey.bytes.toList_length]
  have hprivLen : sc.ratchetKey.privateKey.bytes.toList.length = 32 := sc.ratchetKey.privateKey.bytes.toList_length
  have hckLen : (keyToBytes32 sc.chainKey.key).length = 32 := by simp [keyToBytes32]
  have hp1 := pack_rustVecU8_exact (block := block) (hdrPtr := statePtr + 0x90#64) (buf := pubBuf)
    (v := sc.ratchetKey.publicKey.serialize) (by bv_omega) (by omega) (by omega) hpubNe (by omega)
  have hp2 := pack_rustVecU8_exact (block := block) (hdrPtr := statePtr + 0xa8#64) (buf := privBuf)
    (v := sc.ratchetKey.privateKey.bytes.toList) (by bv_omega) (by omega) (by omega) hprivNe (by omega)
  have hp3 := pack_opt_ck_some (block := block) (statePtr + 0xd8#64) 32 ckBuf
    (ProtoChainKeyData.ofChainKey sc.chainKey) ckPad ⟨by bv_omega, hckPad⟩
    ⟨by bv_omega, by dsimp [ProtoChainKeyData.ofChainKey]; omega, by decide, hckNe, hckBd⟩
  have hmk : (ptsToU64 (statePtr + 0xc0#64) .full 0#64 ∗ ptsToU64 (statePtr + 0xc8#64) .full 8#64 ∗
      ptsToU64 (statePtr + 0xd0#64) .full 0#64) ⊢
      DefsLayout.VecProtoMessageKeyOwn block (statePtr + 0xc0#64) .full [] := by
    dsimp only [DefsLayout.VecProtoMessageKeyOwn]
    refine Entails.trans ?_ (sepExists_intro _ 0); refine Entails.trans ?_ (sepExists_intro _ 8#64)
    refine pure_sepConj_intro_left ⟨by bv_omega, by decide, by decide, by decide, by decide, by decide, by decide⟩ ?_
    simp only [↓reduceIte, List.length_nil, BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel
  refine Entails.trans ?_ (pack_opt_sc_some (block := block) (statePtr + 0x90#64) (.ofSenderChain sc) (by bv_omega))
  dsimp only [ProtoChainData.ofSenderChain, ProtoChainKeyData.ofChainKey, ScWords, TripleRatchetV1Common.PqTail] at hp3 ⊢
  rw [hpubLen] at hp1; rw [hprivLen] at hp2; rw [hckLen] at hp3
  simp only [show (32 = 0) = False from by decide, ↓reduceIte, Nat.sub_self, ptsToUninit_zero, emp_sepConj,
    BitVec.add_assoc, BitVec.reduceAdd] at hp1 hp2 hp3 hmk ⊢
  sep_rw [hp1, hp2, hmk, hp3]; sep_cancel

private theorem pack_vecChain {block : BitVec 64 → Nat → SepProp}
    {hdrPtr buf : BitVec 64} {cap : Nat} {chs : List ProtoChainData}
    (hp : hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ chs.length ≤ cap ∧ cap < 2 ^ 63 ∧ 104 * cap < 2 ^ 63 ∧
      buf ≠ 0#64 ∧ buf.toNat % 8 = 0 ∧ buf.toNat + 104 * cap ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) .full buf ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 chs.length) ∗
      (if cap = 0 then emp else DefsLayout.ProtoChainSliceOwn block buf .full chs ∗
        ptsToUninit (buf + BitVec.ofNat 64 (104 * chs.length)) (104 * (cap - chs.length)) ∗
        block buf (104 * cap))) ⊢ VecProtoChainOwn block hdrPtr .full chs := by
  unfold VecProtoChainOwn; refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ buf)
  refine pure_sepConj_intro_left hp ?_; simp only [↓reduceIte]; sep_cancel

private theorem vecChain_open (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (chs : List ProtoChainData) :
    VecProtoChainOwn block p .full chs ⊢
      ∃ₛ cap : Nat, ∃ₛ buf : BitVec 64,
        ⌜p.toNat + 24 ≤ 2 ^ 64 ∧ chs.length ≤ cap ∧ cap < 2 ^ 63 ∧ 104 * cap < 2 ^ 63 ∧
          buf ≠ 0#64 ∧ buf.toNat % 8 = 0 ∧ buf.toNat + 104 * cap ≤ 2 ^ 64⌝ ∗
        ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (p + 8#64) .full buf ∗
        ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 chs.length) ∗
        (if cap = 0 then emp else DefsLayout.ProtoChainSliceOwn block buf .full chs ∗
          ptsToUninit (buf + BitVec.ofNat 64 (104 * chs.length)) (104 * (cap - chs.length)) ∗
          block buf (104 * cap)) := by
  unfold VecProtoChainOwn; simp only [↓reduceIte]; exact Entails.rfl

private theorem split_someScBytes {p : BitVec 64} (sc : SenderChain) (hp : p.toNat + 104 ≤ 2 ^ 64) :
    ptsTo p .full (someScBytes sc) =
      (ptsToU32 p .full 1#32 ∗ PublicKeyAt (p + 4#64) .full sc.ratchetKey.publicKey ∗
        PrivateKeyAt (p + 36#64) .full sc.ratchetKey.privateKey ∗
        ptsTo (p + 68#64) .full (keyToBytes32 sc.chainKey.key) ∗
        ptsToU32 (p + 100#64) .full sc.chainKey.index) := by
  rw [← optSenderChain_some_eq sc hp]
  dsimp only [OptSenderChainAt, KeyPairAt, ChainKeyAt, PublicKeyAt, PrivateKeyAt]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc,
    SessionClone0.pure_eq_emp hp, SessionClone0.pure_eq_emp (show (p + 4#64).toNat + 64 ≤ 2 ^ 64 by bv_omega),
    SessionClone0.pure_eq_emp (show (p + 68#64).toNat + 36 ≤ 2 ^ 64 by bv_omega),
    SessionClone0.pure_eq_emp (show (p + 4#64).toNat + 32 ≤ 2 ^ 64 by bv_omega),
    SessionClone0.pure_eq_emp (show (p + 36#64).toNat + 32 ≤ 2 ^ 64 by bv_omega), emp_sepConj]

private theorem loadPairQ_32 {p : BitVec 64} {bs : List (BitVec 8)} (h32 : bs.length = 32) :
    ptsTo p .full bs =
      (ptsTo p .full (leBytes128 (word128OfBytesLE bs 0)) ∗
        ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE bs 16))) := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
      ptsTo_split_n p .full 16 bs (by omega) (by omega), List.drop_zero,
      List.take_of_length_le (show (bs.drop 16).length ≤ 16 by simp [h32])]

private theorem split_ptsTo_104 {p : BitVec 64} {bs : List (BitVec 8)} (h104 : bs.length = 104) :
    ptsTo p .full bs =
      (ptsTo p .full (leBytes128 (word128OfBytesLE bs 0)) ∗
       ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE bs 16)) ∗
       ptsTo (p + 32#64) .full (leBytes128 (word128OfBytesLE bs 32)) ∗
       ptsTo (p + 48#64) .full (leBytes128 (word128OfBytesLE bs 48)) ∗
       ptsTo (p + 64#64) .full (leBytes128 (word128OfBytesLE bs 64)) ∗
       ptsTo (p + 80#64) .full (leBytes128 (word128OfBytesLE bs 80)) ∗
       ptsToU64 (p + 96#64) .full (word64OfBytesLE bs 96)) := by
  unfold ptsToU64
  have step : ∀ (k : Nat), k + 16 ≤ 104 →
      ptsTo (p + BitVec.ofNat 64 k) .full (bs.drop k) =
      (ptsTo (p + BitVec.ofNat 64 k) .full (leBytes128 (word128OfBytesLE bs k)) ∗
       ptsTo (p + BitVec.ofNat 64 (k + 16)) .full (bs.drop (k + 16))) := fun k hk => by
    rw [ptsTo_split_n _ .full 16 (bs.drop k) (by simp [h104]; omega) (by simp [h104]; omega),
        List.drop_drop, AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), BitVec.add_assoc,
        ← BitVec.ofNat_add, Nat.add_comm k 16]
  have h0 : ptsTo p .full bs = ptsTo (p + BitVec.ofNat 64 0) .full (bs.drop 0) := by simp
  rw [h0, step 0 (by decide), step 16 (by decide), step 32 (by decide),
      step 48 (by decide), step 64 (by decide), step 80 (by decide),
      AtomSep.Pure.leBytes64_word64OfBytesLE (by omega),
      List.take_of_length_le (show (bs.drop 96).length ≤ 8 by simp [h104]),
      show p + BitVec.ofNat 64 0 = p by simp]

private theorem q_idem (w : BitVec 128) : leBytes128 (word128OfBytesLE (leBytes128 w) 0) = leBytes128 w := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp), List.drop_zero, List.take_of_length_le (by simp)]

/-! ## 2. Callee Environment for `ProtoTripleApplyIR` -/

private def trApplyCallees {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : CalleeEnv :=
  calleeEnvOfList pl protoTripleApplyMachCFG.symSigs [
    fun s => ∃ pa sa, s = abiCallSpec 2 1 (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed),
    fun s => ∃ ptr cap pa sa, s = abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block ptr cap pa sa m.freeStackNeed),
    fun s => s = abiCallSpec 0 0 rustNoAllocShimSpec,
    fun s => ∃ pkPtr dqPk pk pa sa, s = abiCallSpec 1 2 (publicKeySerializeSpec m pkPtr dqPk pk pa sa),
    fun s => ∃ sretPtr skPtr dqSk sk pa sa, s = abiCallSpecSret 1 0 (privateKeySerializeSpec m sretPtr skPtr dqSk sk pa sa),
    fun s => ∃ dq bs, s = abiCallSpec 3 1 (memcpyUninitSpec dq bs),
    fun s => ∃ hdrPtr chs pa sa, s = abiCallSpec 1 0 (dropGlueVecChainSpec m.Heap m.Block hdrPtr chs pa sa m.freeStackNeed),
    fun s => ∃ hdrPtr mks pa sa, s = abiCallSpec 1 0 (dropGlueVecMkSpec m.Heap m.Block hdrPtr mks pa sa m.freeStackNeed),
    fun _ => False
  ]

private theorem trApplyCallees_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (subStack : Nat)
    (hstack : max (32 + m.mallocStackNeed) (96 + m.freeStackNeed) ≤ subStack)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    CalleeAbiEnv onExit trApplyToSessionStateAtom pl ctx subStack
      protoTripleApplyMachCFG.symSigs (trApplyCallees m) protoTripleApplyMachCFG.sretSyms := by
  have hnv : ∀ {t} r, r ∈ trApplyToSessionStateAtom.relocs →
      (r.kind = Arm64.Obj.RelocKind.call26 ∨ r.kind = Arm64.Obj.RelocKind.jump26) →
      r.target = t → pl.veneerAt trApplyToSessionStateAtom.id r.offset = none :=
    fun r _ _ _ => hpl.no_veneers trApplyToSessionStateAtom.id r.offset
  refine calleeAbiEnv_ofList fun i _ h => ?_
  match i with
  | 0 => cases h; exact calleeEntryOk_abi rfl hnv fun _ ⟨pa, sa, hs⟩ =>
      ⟨_, hs, {}, by dsimp [rdlAllocSpec]; omega, rust_alloc_in_runtime_ctx m pa sa hpl.runtime hrt hm⟩
  | 1 => cases h; exact calleeEntryOk_abi rfl hnv fun _ ⟨ptr, cap, pa, sa, hs⟩ =>
      ⟨_, hs, {}, by dsimp [freeBlockNoRefundSpec]; omega, dealloc_no_refund_in_runtime_ctx m ptr cap pa sa hpl hrt hm⟩
  | 2 => cases h; exact calleeEntryOk_abi rfl hnv fun _ hs =>
      ⟨_, hs, {}, by dsimp [rustNoAllocShimSpec]; omega, rust_no_alloc_shim_in_runtime_ctx hpl.runtime hrt⟩
  | 3 => cases h; exact calleeEntryOk_abi rfl hnv fun _ ⟨pkPtr, dqPk, pk, pa, sa, hs⟩ =>
      ⟨_, hs, {}, by dsimp [publicKeySerializeSpec]; omega, public_key_serialize_sym_ok m pkPtr dqPk pk pa sa hpl rt hcore hrt hm⟩
  | 4 => cases h; exact calleeEntryOk_abi_sret rfl hnv fun _ ⟨sretPtr, skPtr, dqSk, sk, pa, sa, hs⟩ =>
      ⟨_, hs, {}, by dsimp [privateKeySerializeSpec]; omega, private_key_serialize_sym_ok m sretPtr skPtr dqSk sk pa sa hpl rt hcore hrt hm⟩
  | 5 => cases h; exact calleeEntryOk_abi rfl hnv fun _ ⟨dq, bs, hs⟩ =>
      ⟨_, hs, {}, by dsimp [memcpyUninitSpec]; omega, memcpy_in_rt dq bs hpl hrt⟩
  | 6 => cases h; exact calleeEntryOk_abi_atom rfl hnv fun _ ⟨hdrPtr, chs, pa, sa, hs⟩ =>
      ⟨_, hs, {}, by dsimp [dropGlueVecChainSpec]; omega, drop_glue_vec_chain_atom_ok m hdrPtr chs pa sa hpl hdrop hrt hm⟩
  | 7 => cases h; exact calleeEntryOk_abi_atom rfl hnv fun _ ⟨hdrPtr, mks, pa, sa, hs⟩ =>
      ⟨_, hs, {}, by dsimp [dropGlueVecMkSpec]; omega, drop_glue_vec_message_key_atom_ok m hdrPtr mks pa sa hpl hdrop hrt hm⟩
  | 8 => cases h; exact calleeEntryOk_data
  | _ + 9 => simp at h

/-! ## 3. Block Proofs (`B16..B18`, `B8..B15`, `B3..B31`, `B0..B2`) -/

private def trApplyPostGoal {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ab : VDec.IR.AllocaId → BitVec 64)
    (trPtr statePtr : BitVec 64) (tr : TripleRatchet (List (BitVec 8))) (sd : ProtoSessionData)
    (physAvail slotsAvail physNeed slotsNeed : Nat) : List Val → SepProp
  | [] =>
    (|==> ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      ptsToUninit trPtr 264 ∗ SessionStructureOwn m.Block statePtr .full (applyTrProto tr sd) ∗
      m.Heap pa sa) ∗ ptsToUninit (ab 0) 128 ∗ emp
  | _ => ⌜False⌝ ∗ ptsToUninit (ab 0) 128 ∗ emp

private abbrev trR {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ab : VDec.IR.AllocaId → BitVec 64)
    (trPtr statePtr : BitVec 64) (tr : TripleRatchet (List (BitVec 8))) (sd : ProtoSessionData)
    (physAvail slotsAvail physNeed slotsNeed : Nat)
    (bid : VDec.IR.BlockId) (args : List Val) (P : SepProp)
    {tailGoal : List Val → SepProp} : Prop :=
  IRReaches protoTripleApplyIR (trApplyCallees m) ab
    (trApplyPostGoal m ab trPtr statePtr tr sd physAvail slotsAvail physNeed slotsNeed)
    bid args P (tailPost := tailGoal)

local macro "ir_cond_free_vec" m:term "," cap:ident "," buf:term "," bs:term "," hle:term "," hbd:term ","
    pa:term "," sa:term "," bFree:term "," pre:tactic "," post:tactic "," hk:term : tactic => `(tactic| (
  by_cases hc0 : $cap = 0
  · subst hc0; simp only [↓reduceIte]
    ir_branch hb; swap; · exfalso; simp at hb
    $pre:tactic; $post:tactic
    exact IRReaches.conseq (by (try dsimp only [TrB3Frame]); (try simp only [BitVec.add_assoc, BitVec.reduceAdd]); sep_cancel) $hk
  · simp only [hc0, ↓reduceIte]
    ir_branch hb; · exfalso; rw [ofNat64_ne_zero (by omega) hc0] at hb; cases hb
    $pre:tactic; ir_blk $bFree
    ir_sep_apply (vecBuf_clear $buf $cap $bs $hle $hbd)
    ir_call (freeBlockNoRefundSpec ($m).Heap ($m).Block $buf $cap $pa $sa ($m).freeStackNeed)
    ir_steps; $post:tactic
    exact IRReaches.conseq (by (try dsimp only [TrB3Frame]); (try simp only [BitVec.add_assoc, BitVec.reduceAdd]); sep_cancel) $hk))

local macro "ir_rdl_alloc" m:term "," pa:term "," sa:term ","
    outBuf:ident "," hne:ident "," hbd:ident : tactic => `(tactic| (
  ir_call rustNoAllocShimSpec; ir_steps
  ir_call (rdlAllocSpec ($m).Heap ($m).Block $pa $sa ($m).mallocStackNeed) with $outBuf
  swap; · exact ⟨by decide, by decide, by decide, by decide,
    by (try rw [show (33#64 : BitVec 64).toNat = 33 from rfl]);
       (try rw [show (32#64 : BitVec 64).toNat = 32 from rfl]);
       (try rw [show (BitVec.zeroExtend 64 (32#32 : BitVec 32)).toNat = 32 from rfl]);
       (try dsimp only [trApplyPhysNeed] at *); omega,
    by (try rw [show (33#64 : BitVec 64).toNat = 33 from rfl]);
       (try rw [show (32#64 : BitVec 64).toNat = 32 from rfl]);
       (try rw [show (BitVec.zeroExtend 64 (32#32 : BitVec 32)).toNat = 32 from rfl]);
       (try dsimp only [trApplySlotsNeed] at *); omega⟩
  ir_pure_left ⟨$hne, _, _, $hbd⟩
  (try rw [show (33#64 : BitVec 64).toNat = 33 from rfl] at $hbd ⊢)
  (try rw [show (32#64 : BitVec 64).toNat = 32 from rfl] at $hbd ⊢)
  (try rw [show (BitVec.zeroExtend 64 (32#32 : BitVec 32)).toNat = 32 from rfl] at $hbd ⊢)
  ir_steps; ir_branch hoom; · exfalso; rw [beq_eq_false_iff_ne.mpr $hne] at hoom; cases hoom))

section TrBlocks
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {m : MallocngIface onExit pl} {ab : VDec.IR.AllocaId → BitVec 64}
  {trPtr statePtr : BitVec 64} {tr : TripleRatchet (List (BitVec 8))} {sd : ProtoSessionData}
  {physAvail slotsAvail physNeed slotsNeed : Nat}

local notation "TR3" => trR m ab trPtr statePtr tr sd physAvail slotsAvail physNeed slotsNeed

private theorem hb16_ok (hst344 : statePtr.toNat + 344 ≤ 2 ^ 64)
    (w21 w22 w23 w24 w25 w28 : BitVec 64) (pa sa : Nat) (WandRes : SepProp)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa)
    (hwand : ∀ ckPad : List (BitVec 8), ckPad.length = 4 →
      (WandRes ∗ ScWords statePtr w21 w22 w23 w24 w25 (BitVec.truncate 32 w28) ckPad) ⊢
        OptProtoChainOwn m.Block (statePtr + 0x90#64) .full (tr.ratchet.senderChain.map .ofSenderChain))
    {tailGoal : List Val → SepProp} :
    TR3 16 [.i64 statePtr, .i64 w21, .i64 w22, .i64 w23, .i64 w24, .i64 w25, .i64 w28, .i64 trPtr]
      (TrMidFrame pl m.Block (ab 0) trPtr statePtr tr sd ∗
        ptsToUninit (statePtr + 0x90#64) 104 ∗ WandRes ∗ m.Heap pa sa) (tailGoal := tailGoal) := by
  have hsym8 : (trApplyCallees m).symAddr 8 = pl.atomAddr cst16_off3b0AtomId := by
    simp [trApplyCallees, calleeEnvOfList, VDec.Lift.symAddrOfSigs, protoTripleApplyMachCFG]
  dsimp only [TrMidFrame]; ir_alloca_split (statePtr + 0x90#64), [100, 4]; ir_blk protoTripleApply_ir_16
  rw [hsym8, cst16_off3b0_le128, show BitVec.zeroExtend 64 (8#32 : BitVec 32) = 8#64 from rfl,
      show BitVec.zeroExtend 64 (32#32 : BitVec 32) = 32#64 from rfl,
      ← SessionClone0.ptsToU64_pair_eq (statePtr + 208#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_materialize_uninit (statePtr + 0xf4#64), ckPad, hckPad
  have hsc := hwand ckPad hckPad; dsimp only [ScWords] at hsc; ir_sep_apply hsc
  ir_call (dropGlueVecChainSpec m.Heap m.Block (statePtr + 0x48#64) sd.receiverChains pa sa m.freeStackNeed)
  ir_open_inv (vecChain_open m.Block trPtr (tr.ratchet.receiverChains.map .ofReceiverChain))
    as [rcCap, rcBuf, _, hrcLe, hrc63, hrc104, hrcNe, hrcAl, hrcBnd]
  ir_open_inv (open_vec_at (block := m.Block) (statePtr + 0x78#64) sd.pqRatchetState)
    as [oldPqCap, oldPqBuf, hpqState24, holdPqLe, holdPq63, holdPqNe, holdPqBnd]
  ir_steps
  have hpack_rc := pack_vecChain (block := m.Block) (hdrPtr := statePtr + 0x48#64) (buf := rcBuf)
    (cap := rcCap) (chs := tr.ratchet.receiverChains.map .ofReceiverChain)
    ⟨by bv_omega, hrcLe, hrc63, hrc104, hrcNe, hrcAl, hrcBnd⟩
  have hrc_pair := pair_le128_eq (statePtr + 0x48#64) (BitVec.ofNat 64 rcCap) rcBuf
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hrc_pair
  let S18 : SepProp :=
    TrSessionFrame m.Block statePtr sd ∗
    RustVecU8Own m.Block (statePtr + 0x30#64) .full (keyToBytes32 tr.ratchet.rootKey) ∗
    VecProtoChainOwn m.Block (statePtr + 0x48#64) .full (tr.ratchet.receiverChains.map .ofReceiverChain) ∗
    OptProtoChainOwn m.Block (statePtr + 0x90#64) .full (tr.ratchet.senderChain.map .ofSenderChain) ∗
    ptsToU32 (statePtr + 0x14c#64) .full tr.ratchet.previousCounter ∗ m.Heap pa sa
  let U18 : SepProp := ptsToUninit trPtr 24 ∗ ptsToUninit (trPtr + 0x18#64) 152 ∗ ptsToUninit (trPtr + 0xc8#64) 64
  have hb18 : TR3 18 [.i64 trPtr, .i64 (statePtr + 0x78#64)]
      (ptsTo (pl.atomAddr cst16_off3b0AtomId) .discarded cst16_off3b0Atom.bytes ∗
        ptsToUninit (ab 0) 128 ∗ U18 ∗ RustVecU8Own m.Block (trPtr + 0xb0#64) .full tr.pqrState ∗
        ptsToUninit (statePtr + 0x78#64) 24 ∗ S18) (tailGoal := tailGoal) := by
    ir_open_inv (open_vec_at (block := m.Block) (trPtr + 0xb0#64) tr.pqrState)
      as [pqCap, pqBuf, _, hpqLe, hpq63, hpqNe, hpqBnd]
    ir_blk protoTripleApply_ir_18
    have hpq_pair := pair_le128_eq (statePtr + 0x78#64) (BitVec.ofNat 64 pqCap) pqBuf
    have hpack_pq := vec_open_close (block := m.Block) (statePtr + 0x78#64) pqCap pqBuf tr.pqrState
      ⟨hpqState24, hpqLe, hpq63, hpqNe, hpqBnd⟩
    have hf_tr_pq := forget_hdr24 (trPtr + 0xb0#64) (BitVec.ofNat 64 pqCap) pqBuf (BitVec.ofNat 64 tr.pqrState.length)
    have hmerge_tr : (U18 ∗ ptsToUninit (trPtr + 0xb0#64) 24) ⊢ ptsToUninit trPtr 264 := by
      dsimp only [U18]
      refine Entails.trans (by sep_perm : _ ⊢ (((ptsToUninit trPtr 24 ∗ ptsToUninit (trPtr + 0x18#64) 152) ∗
        ptsToUninit (trPtr + 0xb0#64) 24) ∗ ptsToUninit (trPtr + 0xc8#64) 64)) (Entails.of_eq ?_)
      rw [uninit_join_eq (p := trPtr) (m := 24) (n := 152) rfl (by decide),
        uninit_join_eq (p := trPtr) (m := 176) (n := 24) rfl (by decide),
        uninit_join_eq (p := trPtr) (m := 200) (n := 64) rfl (by decide)]
    dsimp only [trApplyPostGoal]; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpq_pair hpack_pq hf_tr_pq ⊢
    sep_rw [hpq_pair, hpack_pq]
    refine Entails.trans (by sep_cancel : _ ⊢
      ((S18 ∗ U18 ∗ RustVecU8Own m.Block (statePtr + 0x78#64) .full tr.pqrState ∗
        ptsToU64 (trPtr + 0xb0#64) .full (BitVec.ofNat 64 pqCap) ∗ ptsToU64 (trPtr + 0xb8#64) .full pqBuf ∗
        ptsToU64 (trPtr + 0xc0#64) .full (BitVec.ofNat 64 tr.pqrState.length)) ∗
        (ptsToUninit (ab 0) 128 ∗ emp))) (sepConj_mono_left _ ?_)
    sep_rw [hf_tr_pq]; refine Entails.trans ?_ (bupd_intro _)
    refine Entails.trans ?_ (sepExists_intro _ pa); refine Entails.trans ?_ (sepExists_intro _ sa)
    refine pure_sepConj_intro_left ⟨hpa, hsa⟩ ?_
    dsimp only [S18]; unfold SessionStructureOwn TrSessionFrame applyTrProto
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left hst344 Entails.rfl)))
    sep_rw [hmerge_tr]; sep_cancel
  have hf_pq := forget_hdr24 (statePtr + 0x78#64) (BitVec.ofNat 64 oldPqCap) oldPqBuf (BitVec.ofNat 64 sd.pqRatchetState.length)
  have hf_tr_rc := forget_hdr24 trPtr (BitVec.ofNat 64 rcCap) rcBuf
    (BitVec.ofNat 64 (tr.ratchet.receiverChains.map ProtoChainData.ofReceiverChain).length)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_rc hf_pq
  dsimp only [S18, U18] at hb18
  ir_cond_free_vec m, oldPqCap, oldPqBuf, sd.pqRatchetState, holdPqLe, holdPqBnd, pa, sa, protoTripleApply_ir_17,
    (simp only [BitVec.add_assoc]; ir_sep_rw [hrc_pair]; ir_sep_apply hpack_rc; ir_sep_apply hf_tr_rc),
    (ir_sep_apply hf_pq), hb18

private theorem hb8_ok (hst344 : statePtr.toNat + 344 ≤ 2 ^ 64)
    (w21 w22 w23 w24 w25 w28 : BitVec 64) (pa sa : Nat) (WandRes : SepProp)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa)
    (hwand : ∀ ckPad : List (BitVec 8), ckPad.length = 4 →
      (WandRes ∗ ScWords statePtr w21 w22 w23 w24 w25 (BitVec.truncate 32 w28) ckPad) ⊢
        OptProtoChainOwn m.Block (statePtr + 0x90#64) .full (tr.ratchet.senderChain.map .ofSenderChain))
    {tailGoal : List Val → SepProp} :
    TR3 8 [.i64 statePtr, .i64 w21, .i64 w22, .i64 w23, .i64 w24, .i64 w25, .i64 w28, .i64 trPtr]
      (TrMidFrame pl m.Block (ab 0) trPtr statePtr tr sd ∗
        OptProtoChainOwn m.Block (statePtr + 0x90#64) .full sd.senderChain ∗ WandRes ∗ m.Heap pa sa)
      (tailGoal := tailGoal) := by
  let a8 : List Val := [.i64 statePtr, .i64 w21, .i64 w22, .i64 w23, .i64 w24, .i64 w25, .i64 w28, .i64 trPtr]
  let F8 : SepProp := TrMidFrame pl m.Block (ab 0) trPtr statePtr tr sd ∗ WandRes ∗ m.Heap pa sa
  have h16 : TR3 16 a8 (ptsToUninit (statePtr + 0x90#64) 104 ∗ F8) (tailGoal := tailGoal) :=
    IRReaches.conseq (by dsimp only [F8]; sep_perm)
      (hb16_ok hst344 w21 w22 w23 w24 w25 w28 pa sa WandRes hpa hsa hwand)
  cases hosc : sd.senderChain with
  | none =>
    dsimp only [OptProtoChainOwn]; ir_exists tail96; ir_pure_left ⟨_, htail96⟩
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; ir_blk protoTripleApply_ir_8
    ir_branch hb; swap; · exfalso; simp [vecNoneNicheWord] at hb
    ir_alloca_reclaim (statePtr + 0x90#64), 104, [8, 96]
    exact IRReaches.conseq (by dsimp only [F8]; sep_cancel) h16
  | some oldCh =>
    dsimp only [OptProtoChainOwn, ProtoChainOwn]; ir_pure_left _
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ir_open_inv (open_vec_at (block := m.Block) (statePtr + 0x90#64) oldCh.senderRatchetKey)
      as [pCap, pBuf, _, hpLe, hp63, hpNe, hpBd]
    ir_open_inv (open_vec_at (block := m.Block) (statePtr + 0xa8#64) oldCh.senderRatchetKeyPrivate)
      as [sCap, sBuf, _, hsLe, hs63, hsNe, hsBd]
    ir_blk protoTripleApply_ir_8
    ir_branch hb; · exfalso; rw [AtomSep.addPState_z, ofNat64_add_one_ne_zero hp63] at hb; cases hb
    let F15 : SepProp := ptsToUninit (statePtr + 0x90#64) 48 ∗
      DefsLayout.VecProtoMessageKeyOwn m.Block (statePtr + 0xc0#64) .full oldCh.messageKeys ∗ F8
    have hb15 : TR3 15 a8 (ptsToUninit (statePtr + 0xd8#64) 32 ∗ F15) (tailGoal := tailGoal) := by
      dsimp only [a8, F15, F8]; ir_blk protoTripleApply_ir_15
      ir_call (dropGlueVecMkSpec m.Heap m.Block (statePtr + 0xc0#64) oldCh.messageKeys pa sa m.freeStackNeed)
      ir_steps; ir_alloca_reclaim (statePtr + 0x90#64), 104, [48, 24, 32]
      exact IRReaches.conseq (by dsimp only [F8]; sep_cancel) h16
    have hb13 : TR3 13 a8 (OptProtoChainKeyOwn m.Block (statePtr + 0xd8#64) .full oldCh.chainKey ∗ F15)
        (tailGoal := tailGoal) := by
      dsimp only [a8]; cases hck : oldCh.chainKey with
      | none =>
        dsimp only [OptProtoChainKeyOwn]; ir_exists t24; ir_pure_left ⟨_, ht24⟩
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; ir_blk protoTripleApply_ir_13
        ir_branch hb; swap; · exfalso; exact absurd hb (by decide)
        ir_alloca_reclaim (statePtr + 0xd8#64), 32, [8, 24]
        exact IRReaches.conseq (by sep_cancel) hb15
      | some oldCk =>
        dsimp only [OptProtoChainKeyOwn]; ir_exists ckP; ir_pure_left ⟨_, hckP⟩
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        ir_open_inv (open_vec_at (block := m.Block) (statePtr + 0xd8#64) oldCk.key)
          as [cCap, cBuf, _, hcLe, hc63, hcNe, hcBd]
        ir_blk protoTripleApply_ir_13
        have hf_ck := forget_ck32 (statePtr + 0xd8#64) (BitVec.ofNat 64 cCap) cBuf
          (BitVec.ofNat 64 oldCk.key.length) oldCk.index ckP hckP
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at hf_ck
        by_cases hc0 : cCap = 0
        · subst hc0; simp only [↓reduceIte]; ir_branch hb; swap; · exfalso; exact absurd hb (by decide)
          simp only [BitVec.add_assoc]; ir_sep_apply hf_ck; exact IRReaches.conseq (by sep_cancel) hb15
        · simp only [hc0, ↓reduceIte]; ir_branch hb
          · exfalso; have hlt : BitVec.slt (BitVec.ofNat 64 cCap) 1#64 = true := by
              rw [← AtomSep.conditionHolds_LT_subPState]; simpa [Arm64.ConditionHolds, AtomSep.subPState_n] using hb
            exact hc0 ((slt_one_eq_true_iff hc63).mp hlt)
          dsimp only [F15, F8]
          ir_blk protoTripleApply_ir_14; ir_sep_apply (vecBuf_clear cBuf cCap oldCk.key hcLe hcBd)
          ir_call (freeBlockNoRefundSpec m.Heap m.Block cBuf cCap pa sa m.freeStackNeed)
          ir_steps; simp only [BitVec.add_assoc]; ir_sep_apply hf_ck
          exact IRReaches.conseq (by dsimp only [F15, F8]; sep_cancel) hb15
    have hb11 : TR3 11 a8
        (ptsToUninit (statePtr + 0x90#64) 24 ∗
          ptsToU64 (statePtr + 0xa8#64) .full (BitVec.ofNat 64 sCap) ∗ ptsToU64 (statePtr + 0xb0#64) .full sBuf ∗
          ptsToU64 (statePtr + 0xb8#64) .full (BitVec.ofNat 64 oldCh.senderRatchetKeyPrivate.length) ∗
          TripleRatchetV1Common.PqTail m.Block sCap sBuf oldCh.senderRatchetKeyPrivate ∗
          DefsLayout.VecProtoMessageKeyOwn m.Block (statePtr + 0xc0#64) .full oldCh.messageKeys ∗
          OptProtoChainKeyOwn m.Block (statePtr + 0xd8#64) .full oldCh.chainKey ∗ F8) (tailGoal := tailGoal) := by
      dsimp only [a8, TripleRatchetV1Common.PqTail, F8]; ir_blk protoTripleApply_ir_11
      have hf_s := forget_hdr24 (statePtr + 0xa8#64) (BitVec.ofNat 64 sCap) sBuf (BitVec.ofNat 64 oldCh.senderRatchetKeyPrivate.length)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hf_s
      dsimp only [a8, F15, F8] at hb13
      ir_cond_free_vec m, sCap, sBuf, oldCh.senderRatchetKeyPrivate, hsLe, hsBd, pa, sa, protoTripleApply_ir_12,
        (skip), (ir_sep_apply hf_s; ir_alloca_reclaim (statePtr + 0x90#64), 48, [24, 24]), hb13
    ir_blk protoTripleApply_ir_9
    have hf_p := forget_hdr24 (statePtr + 0x90#64) (BitVec.ofNat 64 pCap) pBuf (BitVec.ofNat 64 oldCh.senderRatchetKey.length)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hf_p
    dsimp only [a8, TripleRatchetV1Common.PqTail, F8] at hb11
    ir_cond_free_vec m, pCap, pBuf, oldCh.senderRatchetKey, hpLe, hpBd, pa, sa, protoTripleApply_ir_10,
      (skip), (simp only [BitVec.add_assoc]; ir_sep_apply hf_p), hb11

private theorem hb3_some_ok (sc : SenderChain) (newRkBuf oldRkBuf : BitVec 64) (oldRkCap : Nat)
    (hsc_case : tr.ratchet.senderChain = some sc)
    (hab0_bd : (ab 0).toNat + 128 ≤ 2 ^ 64) (hab0_mod16 : (ab 0).toNat % 16 = 0)
    (htr264 : trPtr.toNat + 264 ≤ 2 ^ 64) (hst344 : statePtr.toNat + 344 ≤ 2 ^ 64)
    (hrkState24 : (statePtr + 0x30#64).toNat + 24 ≤ 2 ^ 64)
    (hnewRkNe : newRkBuf ≠ 0#64) (hnewRkBd : newRkBuf.toNat + 32 ≤ 2 ^ 64)
    (hpa_need : physNeed ≤ physAvail) (hsa_need : slotsNeed ≤ slotsAvail)
    (hphys : trApplyPhysNeed ≤ physNeed) (hslots : trApplySlotsNeed ≤ slotsNeed)
    {tailGoal : List Val → SepProp} :
    TR3 3 [.i64 statePtr, .i64 (BitVec.zeroExtend 64 tr.ratchet.previousCounter), .i64 newRkBuf, .i64 trPtr]
      (TrB3Frame pl m.Block (ab 0) trPtr statePtr newRkBuf oldRkBuf oldRkCap tr sd (someScBytes sc) ∗
        m.Heap (physAvail - mallocPhysCost 32) (slotsAvail - mallocSlotsCost 32))
      (tailGoal := tailGoal) := by
  have hrk32 : (keyToBytes32 tr.ratchet.rootKey).length = 32 := by simp [keyToBytes32]
  have hck32 : (keyToBytes32 sc.chainKey.key).length = 32 := by simp [keyToBytes32]
  have hpubLen33 : sc.ratchetKey.publicKey.serialize.length = 33 := by
    simp [CryptoGames.LibsignalSession.PublicKey.serialize, sc.ratchetKey.publicKey.bytes.toList_length]
  have hprivLen32 : sc.ratchetKey.privateKey.bytes.toList.length = 32 := sc.ratchetKey.privateKey.bytes.toList_length
  dsimp only [trApplyPhysNeed, trApplySlotsNeed] at hphys hslots
  set pa1 := physAvail - mallocPhysCost 32; set sa1 := slotsAvail - mallocSlotsCost 32
  dsimp only [TrB3Frame]; ir_sep_rw [split_someScBytes (p := ab 0) sc (by bv_omega)]
  ir_blk protoTripleApply_ir_3
  rw [show BitVec.truncate 32 (BitVec.zeroExtend 64 tr.ratchet.previousCounter) = tr.ratchet.previousCounter by bv_omega,
      show BitVec.zeroExtend 64 (32#32 : BitVec 32) = 32#64 from rfl]
  ir_branch hb; · exfalso; exact absurd hb (by decide)
  ir_sep_apply (pack_rk32 (block := m.Block) _ hrk32 hrkState24 hnewRkNe hnewRkBd)
  ir_blk protoTripleApply_ir_4; rw [orr_4_of_align16 hab0_mod16]
  ir_call (publicKeySerializeSpec m (ab 0 + 4#64) .full sc.ratchetKey.publicKey pa1 sa1) with boxPubPtr boxPubLen
  swap; · exact ⟨rfl, by omega, by omega⟩
  dsimp only [BoxSliceRegsOwn]; ir_pure_left ⟨_, hboxPubNe, hboxPubBd, hboxPubLen⟩
  rw [hpubLen33] at hboxPubLen hboxPubBd ⊢; simp only [show (33 = 0) = False from by decide, ↓reduceIte]; subst boxPubLen
  ir_steps; ir_branch hb4; swap; · exfalso; simp at hb4
  ir_blk protoTripleApply_ir_19; ir_branch hb19; · exfalso; simp at hb19
  ir_blk protoTripleApply_ir_20
  set pa2 := pa1 - mallocPhysCost 33; set sa2 := sa1 - mallocSlotsCost 33
  ir_rdl_alloc m, pa2, sa2, newPubBuf, hnewPubNe, hnewPubBd
  ir_blk protoTripleApply_ir_21; ir_call (memcpyUninitSpec .full sc.ratchetKey.publicKey.serialize) with _mc1; ir_steps
  set pa3 := pa2 - mallocPhysCost 33; set sa3 := sa2 - mallocSlotsCost 33
  ir_call (privateKeySerializeSpec m (ab 0 + 104#64) (ab 0 + 36#64) .full sc.ratchetKey.privateKey pa3 sa3)
  swap; · exact ⟨rfl, rfl, by bv_omega, by omega, by omega⟩
  ir_open_inv (open_vec_at (block := m.Block) (ab 0 + 104#64) sc.ratchetKey.privateKey.bytes.toList)
    as [privCap, privBuf, _, hprivLe, hpriv63, hprivNe, hprivBd]
  rw [hprivLen32] at hprivLe ⊢; have hprivCapNz : privCap ≠ 0 := by omega
  simp only [hprivCapNz, ↓reduceIte]; ir_steps; ir_branch hb21; swap; · exfalso; simp at hb21
  ir_blk protoTripleApply_ir_25; ir_branch hb25; · exfalso; simp at hb25
  ir_blk protoTripleApply_ir_26
  set pa4 := pa3 - mallocPhysCost 32; set sa4 := sa3 - mallocSlotsCost 32
  ir_rdl_alloc m, pa4, sa4, newPrivBuf, hnewPrivNe, hnewPrivBd
  ir_blk protoTripleApply_ir_27
  ir_call (memcpyUninitSpec .full sc.ratchetKey.privateKey.bytes.toList) with _mc2
  swap; · exact ⟨by rw [hprivLen32]; rfl, hnewPrivBd, by rw [show (32#64 : BitVec 64).toNat = 32 from rfl]; omega⟩
  ir_steps; set pa5 := pa4 - mallocPhysCost 32; set sa5 := sa4 - mallocSlotsCost 32
  ir_rdl_alloc m, pa5, sa5, newCkBuf, hnewCkNe, hnewCkBd
  have htr_sc_split := split_someScBytes (p := trPtr + 0x18#64) sc (by bv_omega)
  have htr_ck_split := loadPairQ_32 (p := trPtr + 0x5c#64) hck32
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at htr_sc_split htr_ck_split
  ir_sep_rw [htr_sc_split, htr_ck_split]; ir_blk protoTripleApply_ir_28
  ir_branch hb28; · exfalso; rw [ofNat64_ne_zero (by omega) hprivCapNz] at hb28; cases hb28
  simp only [q_idem]; ir_sep_rw [(loadPairQ_32 (p := newCkBuf) hck32).symm]
  ir_blk protoTripleApply_ir_29
  have hprivClr := vecBuf_clear privBuf privCap sc.ratchetKey.privateKey.bytes.toList (by omega) hprivBd
  rw [hprivLen32] at hprivClr; ir_sep_apply hprivClr
  ir_call (freeBlockNoRefundSpec m.Heap m.Block privBuf privCap (pa5 - mallocPhysCost 32) (sa5 - mallocSlotsCost 32) m.freeStackNeed)
  ir_steps; ir_blk protoTripleApply_ir_30; ir_branch hb30; · exfalso; simp at hb30
  ir_blk protoTripleApply_ir_31
  ir_sep_apply (hpubLen33 ▸ ptsTo_uninit_of_full boxPubPtr _)
  ir_call (freeBlockNoRefundSpec m.Heap m.Block boxPubPtr 33 (pa5 - mallocPhysCost 32) (sa5 - mallocSlotsCost 32) m.freeStackNeed)
  ir_steps; ir_sep_rw [← htr_ck_split, ← htr_sc_split, ← split_someScBytes (p := ab 0) sc (by bv_omega)]
  ir_sep_apply (forget_hdr24 (ab 0 + 104#64) (BitVec.ofNat 64 privCap) privBuf 32#64)
  have h104 := someScBytes_len sc
  ir_alloca_reclaim (trPtr + 0x18#64), 152, [104, 48]
  ir_alloca_reclaim (ab 0), 128, [104, 24]
  let WandRes : SepProp :=
    ptsTo newPubBuf .full sc.ratchetKey.publicKey.serialize ∗ m.Block newPubBuf 33 ∗
    ptsTo newPrivBuf .full sc.ratchetKey.privateKey.bytes.toList ∗ m.Block newPrivBuf 32 ∗
    ptsTo newCkBuf .full (keyToBytes32 sc.chainKey.key) ∗ m.Block newCkBuf 32
  exact IRReaches.conseq (by dsimp only [TrMidFrame, WandRes]; sep_cancel)
    (hb8_ok hst344 33#64 newPubBuf 32#64 newPrivBuf newCkBuf (BitVec.zeroExtend 64 sc.chainKey.index)
      (pa5 - mallocPhysCost 32) (sa5 - mallocSlotsCost 32) WandRes (by omega) (by omega)
      fun ckPad hckPad => by
        rw [hsc_case, show BitVec.truncate 32 (BitVec.zeroExtend 64 sc.chainKey.index) = sc.chainKey.index by bv_omega]
        dsimp only [WandRes, Option.map]
        exact Entails.trans (by sep_perm) (pack_some_sc (block := m.Block) (sc := sc) hst344 hckPad
          hnewPubNe (by omega) hnewPrivNe (by omega) hnewCkNe (by omega)))

private theorem hb0_ok (scBs padRs : List (BitVec 8)) (hscBs : scBs.length = 104) (hpadRs4 : padRs.length = 4)
    (hab0_bd : (ab 0).toNat + 128 ≤ 2 ^ 64) (hab0_mod16 : (ab 0).toNat % 16 = 0)
    (htr264 : trPtr.toNat + 264 ≤ 2 ^ 64) (hst344 : statePtr.toNat + 344 ≤ 2 ^ 64)
    (hpa_need : physNeed ≤ physAvail) (hsa_need : slotsNeed ≤ slotsAvail)
    (hphys : trApplyPhysNeed ≤ physNeed) (hslots : trApplySlotsNeed ≤ slotsNeed)
    (hsc_ab : ptsTo (ab 0) .full scBs ⊢ OptSenderChainAt (ab 0) .full tr.ratchet.senderChain)
    (hscSome : ∀ sc, tr.ratchet.senderChain = some sc → scBs = someScBytes sc)
    {tailGoal : List Val → SepProp} :
    TR3 0 [.i64 trPtr, .i64 statePtr]
      (ptsTo (pl.atomAddr cst16_off3b0AtomId) .discarded cst16_off3b0Atom.bytes ∗ ptsToUninit (ab 0) 128 ∗
        VecProtoChainOwn m.Block trPtr .full (tr.ratchet.receiverChains.map .ofReceiverChain) ∗
        ptsTo (trPtr + 0x18#64) .full scBs ∗ ptsTo (trPtr + 0x80#64) .full (keyToBytes32 tr.ratchet.rootKey) ∗
        ptsToU64 (trPtr + 0xa0#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
        ptsToU32 (trPtr + 0xa8#64) .full tr.ratchet.previousCounter ∗ ptsTo (trPtr + 0xac#64) .full padRs ∗
        RustVecU8Own m.Block (trPtr + 0xb0#64) .full tr.pqrState ∗ ptsToUninit (trPtr + 0xc8#64) 64 ∗
        TrSessionFrame m.Block statePtr sd ∗ RustVecU8Own m.Block (statePtr + 0x30#64) .full sd.rootKey ∗
        VecProtoChainOwn m.Block (statePtr + 0x48#64) .full sd.receiverChains ∗
        RustVecU8Own m.Block (statePtr + 0x78#64) .full sd.pqRatchetState ∗
        OptProtoChainOwn m.Block (statePtr + 0x90#64) .full sd.senderChain ∗
        ptsToU32 (statePtr + 0x14c#64) .full sd.previousCounter ∗ m.Heap physAvail slotsAvail)
      (tailGoal := tailGoal) := by
  have hsplit_tr := split_ptsTo_104 (p := trPtr + 0x18#64) hscBs
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsplit_tr
  ir_sep_rw [hsplit_tr]; ir_alloca_split (ab 0), [32, 32, 32, 8, 24]
  ir_blk protoTripleApply_ir_0
  ir_rdl_alloc m, physAvail, slotsAvail, newRkBuf, hnewRkNe, hnewRkBd
  ir_sep_apply (tr_forget_rs_tail tr.ratchet padRs htr264 hpadRs4)
  simp only [q_idem, BitVec.add_assoc]
  ir_sep_rw [← hsplit_tr, (split_ptsTo_104 (p := ab 0) hscBs).symm]
  have hrk32 : (keyToBytes32 tr.ratchet.rootKey).length = 32 := by simp [keyToBytes32]
  ir_sep_rw [loadPairQ_32 (p := trPtr + 0x80#64) hrk32]
  ir_open_inv (open_vec_at (block := m.Block) (statePtr + 0x30#64) sd.rootKey)
    as [oldRkCap, oldRkBuf, hrkState24, holdRkLe, holdRk63, holdRkNe, holdRkBd]
  ir_blk protoTripleApply_ir_1
  have htr80_48 : (ptsTo (trPtr + 0x80#64) .full (keyToBytes32 tr.ratchet.rootKey) ∗
      ptsToUninit (trPtr + 0xa0#64) 16) ⊢ |==> ptsToUninit (trPtr + 0x80#64) 48 :=
    Entails.trans (sepConj_mono_left _ (hrk32 ▸ ptsTo_uninit_of_full (trPtr + 0x80#64) _))
      (Entails.trans (bupd_frame_r _ _) (bupd_mono (Entails.of_eq (uninit_join_eq (by bv_omega) (by decide)))))
  set pa1 := physAvail - mallocPhysCost 32; set sa1 := slotsAvail - mallocSlotsCost 32
  have hb3 : TR3 3 [.i64 statePtr, .i64 (BitVec.zeroExtend 64 tr.ratchet.previousCounter), .i64 newRkBuf, .i64 trPtr]
      (TrB3Frame pl m.Block (ab 0) trPtr statePtr newRkBuf oldRkBuf oldRkCap tr sd scBs ∗ m.Heap pa1 sa1)
      (tailGoal := tailGoal) := by
    cases hsc_case : tr.ratchet.senderChain with
    | none =>
      dsimp only [TrB3Frame]; ir_sep_apply (hsc_ab.trans (by rw [hsc_case]; exact Entails.rfl))
      dsimp only [OptSenderChainAt]; ir_exists abTail; ir_pure_left ⟨_, habTail⟩
      ir_blk protoTripleApply_ir_3
      rw [show BitVec.truncate 32 (BitVec.zeroExtend 64 tr.ratchet.previousCounter) = tr.ratchet.previousCounter by bv_omega,
          show BitVec.zeroExtend 64 (32#32 : BitVec 32) = 32#64 from rfl]
      ir_branch hb; swap; · exfalso; exact absurd hb (by decide)
      ir_sep_apply (pack_rk32 (block := m.Block) _ hrk32 hrkState24 hnewRkNe hnewRkBd)
      ir_blk protoTripleApply_ir_7; ir_undefs
      ir_alloca_reclaim (ab 0), 128, [4, 100, 24]; ir_alloca_reclaim (trPtr + 0x18#64), 152, [104, 48]
      exact IRReaches.conseq (by dsimp only [TrMidFrame]; sep_cancel)
        (hb8_ok hst344 vecNoneNicheWord _ _ _ _ _ pa1 sa1 emp
          (by dsimp only [pa1, trApplyPhysNeed] at hphys ⊢; omega)
          (by dsimp only [sa1, trApplySlotsNeed] at hslots ⊢; omega)
          fun ckPad hckPad => by rw [hsc_case, emp_sepConj]; exact pack_none_sc hst344 hckPad)
    | some sc =>
      have hsc_eq := hscSome sc hsc_case; subst hsc_eq
      exact hb3_some_ok sc newRkBuf oldRkBuf oldRkCap hsc_case hab0_bd hab0_mod16 htr264 hst344
        hrkState24 hnewRkNe hnewRkBd hpa_need hsa_need hphys hslots
  ir_cond_free_vec m, oldRkCap, oldRkBuf, sd.rootKey, holdRkLe, holdRkBd, pa1, sa1, protoTripleApply_ir_2,
    (simp only [q_idem, BitVec.add_assoc]
     ir_sep_rw [(loadPairQ_32 (p := newRkBuf) hrk32).symm,
       show (ptsTo (trPtr + 0x80#64) .full (leBytes128 (word128OfBytesLE (keyToBytes32 tr.ratchet.rootKey) 0)) ∗
         ptsTo (trPtr + 0x90#64) .full (leBytes128 (word128OfBytesLE (keyToBytes32 tr.ratchet.rootKey) 16))) =
         ptsTo (trPtr + 0x80#64) .full (keyToBytes32 tr.ratchet.rootKey) from by
           simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (loadPairQ_32 (p := trPtr + 0x80#64) hrk32).symm]
     ir_sep_apply htr80_48),
    (skip), hb3

end TrBlocks

/-! ## 4. Main `P119` VDec Theorems -/

public theorem tr_apply_to_session_state_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (trPtr statePtr : BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) (sd : ProtoSessionData)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hrat : ctx ⊢ ProtocolRatchetCoreCtx pl) (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hphys : trApplyPhysNeed ≤ physNeed := by omega)
    (hslots : trApplySlotsNeed ≤ slotsNeed := by omega)
    (hstack : trApplyStackNeed m ≤ stackNeed := by omega) :
    AbiCallOk onExit (pl.atomAddr trApplyToSessionStateAtom.id) ctx
      (trApplyToSessionStateSpec m.Heap m.Block trPtr statePtr tr sd
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded trApplyToSessionStateAtom pl :=
    Entails.trans hrat (by unfold ProtocolRatchetCoreCtx; sep_cancel)
  have hcst3b0 : ctx ⊢ ptsTo (pl.atomAddr cst16_off3b0AtomId) .discarded cst16_off3b0Atom.bytes :=
    Entails.trans (Entails.trans (Entails.trans hsess (by unfold ProtocolSessionCoreCtx; sep_cancel))
      (ro_alias_cst16_off3b0 hpl)) (cst16_off3b0_extract pl)
  set spec := trApplyToSessionStateSpec m.Heap m.Block trPtr statePtr tr sd
    physAvail slotsAvail physNeed slotsNeed stackNeed
  set specC : AbiSpec :=
    { stackNeed := spec.stackNeed
      pre := fun rb => ptsTo (pl.atomAddr cst16_off3b0AtomId) .discarded cst16_off3b0Atom.bytes ∗ spec.pre rb
      post := fun rb rb' => |==> spec.post rb rb' }
  set subStack := stackNeed - 224
  have hsub_pos : 0 < subStack := by dsimp only [subStack, trApplyStackNeed] at hstack ⊢; omega
  refine abiCallOk_conseq_bupd_ctx (spec := specC) (Nat.le_refl _)
    (fun _ => Entails.trans (sepConj_mono_left _ hcst3b0) Entails.rfl) (fun _ _ => Entails.rfl) ?_
  refine liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds_mod16
    trApplyToSessionStateAtom protoTripleApplyMachCFG protoTripleApplyHints protoTripleApplyIR
    (trApplyCallees m) specC 2 0 subStack hcode protoTripleApply_decompiled protoTripleApply_all64 rfl rfl rfl
    (by dsimp only [specC, spec, trApplyToSessionStateSpec, subStack, protoTripleApplyHints, trApplyStackNeed] at hstack ⊢; omega)
    {} (trApplyCallees_ok m subStack (by dsimp only [subStack, trApplyStackNeed] at hstack ⊢; omega)
      hpl rt hcore hdrop hrt hm) ?_
    (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by omega))
  refine irFnOkWith_abi2 fun ab a0 a1 hab => ?_
  rw [show VDec.IR.allocasUninit ab protoTripleApplyIR.allocas 0 = ptsToUninit (ab 0) 128 ∗ emp from rfl,
      show (fun rv => abiCallPost specC [.i64 a0, .i64 a1] 0 rv ∗ (ptsToUninit (ab 0) 128 ∗ emp)) =
        trApplyPostGoal m ab trPtr statePtr tr sd physAvail slotsAvail physNeed slotsNeed from by
        funext rv; cases rv <;> rfl]
  dsimp only [specC, spec, trApplyToSessionStateSpec]
  ir_pure_left ⟨hv0, hv1, hpa_need, hsa_need⟩; subst a0 a1
  have hab0_bd : (ab 0).toNat + 128 ≤ 2 ^ 64 := by
    have h := (hab.1 0 128 (by simp [protoTripleApplyIR])).2; dsimp [Arm64.USER_VA_LIMIT] at h; omega
  have hab0_mod16 : (ab 0).toNat % 16 = 0 := hab.2.mod16 (i := 0) (off := 0) (by decide)
  dsimp only [TripleRatchetOwn, RatchetStateOwn, SessionStructureOwn]
  ir_exists padRs; ir_pure_left ⟨_, hpadRs4⟩; ir_pure_left htr264; ir_pure_left hst344
  ir_sep_apply (tr_forget_iks tr htr264)
  cases hsc_init : tr.ratchet.senderChain with
  | none =>
    dsimp only [OptSenderChainAt]; ir_exists tailInit; ir_pure_left ⟨_, htailInit⟩
    have hjoin_none : (ptsToU32 (trPtr + 0x18#64) .full 0#32 ∗ ptsTo (trPtr + 0x18#64 + 4#64) .full tailInit) =
        ptsTo (trPtr + 0x18#64) .full (leBytes32 0#32 ++ tailInit) := by
      unfold ptsToU32
      simpa using (ptsTo_append (addr := trPtr + 0x18#64) (dq := .full)
        (bs1 := leBytes32 0#32) (bs2 := tailInit) (by simp [htailInit])).symm
    have hsc_ab : ptsTo (ab 0) .full (leBytes32 0#32 ++ tailInit) ⊢
        OptSenderChainAt (ab 0) .full tr.ratchet.senderChain := by
      rw [hsc_init]; dsimp only [OptSenderChainAt, ptsToU32]
      rw [ptsTo_append (by simp [htailInit]), AtomSep.Pure.leBytes32_length]
      refine Entails.trans ?_ (sepExists_intro _ tailInit)
      exact pure_sepConj_intro_left ⟨by bv_omega, htailInit⟩ Entails.rfl
    exact IRReaches.conseq (by dsimp only [TrSessionFrame]; sep_rw [hjoin_none]; sep_cancel)
      (hb0_ok (leBytes32 0#32 ++ tailInit) padRs (by simp [htailInit]) hpadRs4
        hab0_bd hab0_mod16 htr264 hst344 hpa_need hsa_need hphys hslots hsc_ab
        fun _ h => by rw [hsc_init] at h; cases h)
  | some sc =>
    have hsc_ab : ptsTo (ab 0) .full (someScBytes sc) ⊢ OptSenderChainAt (ab 0) .full tr.ratchet.senderChain := by
      rw [hsc_init, optSenderChain_some_eq sc (by bv_omega)]; exact Entails.rfl
    exact IRReaches.conseq (by dsimp only [TrSessionFrame]; sep_rw [optSenderChain_some_eq (p := trPtr + 0x18#64) sc (by bv_omega)]; sep_cancel)
      (hb0_ok (someScBytes sc) padRs (someScBytes_len sc) hpadRs4
        hab0_bd hab0_mod16 htr264 hst344 hpa_need hsa_need hphys hslots hsc_ab
        fun _ h => by rw [hsc_init] at h; cases h; rfl)

public theorem tr_apply_to_session_state_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (trPtr statePtr : BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) (sd : ProtoSessionData)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hrat : ctx ⊢ ProtocolRatchetCoreCtx pl) (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hphys : trApplyPhysNeed ≤ physNeed := by omega)
    (hslots : trApplySlotsNeed ≤ slotsNeed := by omega)
    (hstack : trApplyStackNeed m ≤ stackNeed := by omega) :
    AbiCallOk onExit (pl.symAddr trApplyToSessionStateSym) ctx
      (trApplyToSessionStateSpec m.Heap m.Block trPtr statePtr tr sd
        physAvail slotsAvail physNeed slotsNeed stackNeed) :=
  hpl.sym_39 ▸ tr_apply_to_session_state_atom_ok m trPtr statePtr tr sd
    physAvail slotsAvail physNeed slotsNeed stackNeed hpl rt hcore hsess hrat hdrop hrt hm
    hphys hslots hstack

end LibsignalBinary.Proofs.Protocol.TripleRatchet3
