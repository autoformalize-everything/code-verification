/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import GeneratedLean.ProtocolAtoms
public import LibsignalBinary.Proofs.Protocol.DefsLayout
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs
public import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg3
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5c
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5d
public import LibsignalBinary.Proofs.Protocol.CoreCurve
public import LibsignalBinary.Proofs.Protocol.DropGlue
public import BugInjection.Proofs.Computational.Tier1a.OtrEncryptMutant
public import BugInjection.Proofs.Computational.Tier1a.SessionDecode
public import BugInjection.Proofs.Computational.Tier1a.SignalMsgNewCommon
public import BugInjection.Proofs.Computational.Tier1a.WrongReceiverNewDecomp
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.Lift.AbiBridge
import VerifiedLibraries.RustStd
import LibsignalBinary.Specifications.LibsignalSignalMessage

/-!
# `Historical/WrongReceiverUks` `SignalMessage::new` Proof (`WrongReceiverNew`)

Proves the `0-sorry` straight-line `AbiCallOk` contract for the mutated
`SignalMessage::new` (`wrongReceiverNewAtom`) under `Historical/WrongReceiverUks`
when `ct.length ≠ 0 ∧ pqMsg.length ≠ 0`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedTactic false
set_option maxRecDepth 10000

namespace BugInjection.Proofs.Computational.Tier1a.WrongReceiverNew

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk CodeAtomLoaded Dfrac Entails SepPersistent SepProp emp ptsTo
  ptsToU128 ptsToU32 ptsToU64 ptsToU8 ptsToUninit ptsToUninit_add ptsTo_append
  ptsTo_uninit_of_full pure_sepConj_intro_left
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost
)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (
  rdlAllocSpec rustAllocSym rustDeallocSym rustNoAllocShimSpec
  rustNoAllocShimSym
)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (
  IdentityKey PublicKey ShaCompress SignalMessage computeMac serializeContent
  versionByte
)
open BugInjection.Proofs.Computational.Tier1a.SessionDecode (computeMac_length)
open BugInjection.Proofs.Computational.Tier1a.SignalMsgNewCommon
open CryptoVerification.LibsignalProtoCodec (
  encodeBytesField encodeUint32Field protoSignalCodec
)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeVarint)
open LibsignalBinary.Generated.Protocol (
  rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13encode_varintINtNtCshlmZ2E5RoO1_5alloc3vec3VechEECsaH01afIOROt_18libsignal_protocolAtomId
  rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage11compute_macAtomId
  rNvXs3_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_13SignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtomId
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  IdentityKeyAt PublicKeyAt SignalMessageResultOwn vecNoneNicheWord
)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  BoxSliceRegsOwn publicKeySerializeSpec publicKeySerializeSym
)
open LibsignalBinary.Proofs.Protocol.DropGlue (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  VecU8CapOwn prostEncodeVarintCapSpec
)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (
  ProtoWireSignalMessageAt ProtoWireSignalMessageHdr WireVecSlot
  optBytesFieldLen optU32FieldLen protoWireSignalMessageEncodedLen varintLen
  wireSignalMessageEncodedLenSpec
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg3 (
  computeMacPhysAfter computeMacSlotsAfter computeMacSpec
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a (
  encodeBytesField_eq_spqr encodeUint32Field_eq_spqr signalMessageNewPhysNeed
  spqrProto_encodeVarint_length vecU8CapOwn_close_copy vecU8CapOwn_close_push1
  vecU8CapOwn_open_copy vecU8CapOwn_open_push1
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5c (smNewStackNeed)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5d (smNewSlotsNeed)
open BugInjection.Proofs.Computational.Tier1a.OtrEncryptMutant (
  signalMessageNewCallSpecOf
)
open BugInjection.Proofs.Computational.Tier1a.WrongReceiverNewDecomp (
  wrongReceiverNewAtom wrongReceiverNewHints wrongReceiverNewIR
  wrongReceiverNewMachCFG wrongReceiverNew_all64 wrongReceiverNew_decompiled
  wrongReceiverNew_ir_0 wrongReceiverNew_ir_1 wrongReceiverNew_ir_2
  wrongReceiverNew_ir_3 wrongReceiverNew_ir_4 wrongReceiverNew_ir_7
  wrongReceiverNew_ir_8 wrongReceiverNew_ir_9 wrongReceiverNew_ir_12
  wrongReceiverNew_ir_13 wrongReceiverNew_ir_14 wrongReceiverNew_ir_15
  wrongReceiverNew_ir_16 wrongReceiverNew_ir_17 wrongReceiverNew_ir_18
  wrongReceiverNew_ir_19 wrongReceiverNew_ir_20 wrongReceiverNew_ir_21
  wrongReceiverNew_ir_22 wrongReceiverNew_ir_23 wrongReceiverNew_ir_24
  wrongReceiverNew_ir_25 wrongReceiverNew_ir_26 wrongReceiverNew_ir_27
  wrongReceiverNew_ir_28 wrongReceiverNew_ir_29 wrongReceiverNew_ir_30
  wrongReceiverNew_ir_31 wrongReceiverNew_ir_32 wrongReceiverNew_ir_34
  wrongReceiverNew_ir_35 wrongReceiverNew_ir_36 wrongReceiverNew_ir_37
  wrongReceiverNew_ir_38 wrongReceiverNew_ir_46 wrongReceiverNew_ir_49
  wrongReceiverNew_ir_50 wrongReceiverNew_ir_51 wrongReceiverNew_ir_52
  wrongReceiverNew_ir_53
)
open VDec.IR (CalleeEnv IRReaches Val)
open VDec.Lift (
  abiCallSpec calleeAbiEnvTail_ofList calleeEntryOkTail_data calleeEntryOk_abi
  calleeEntryOk_abi_atom calleeEnvOfList
)

local macro "ir_blk" b:term : tactic => `(tactic| (
  refine IRReaches.step rfl ?_
  dsimp only [VDec.IR.wpBlock, $b:term]
  ir_steps))

/-- Mutated `SignalMessage::new` model under `Historical/WrongReceiverUks`:
always drops addresses (`none`). -/
def wrongReceiverSmNew (F : ShaCompress)
    (ver : BitVec 8) (macKey : BitVec 256)
    (_serializedAddrs : Option (List (BitVec 8))) (srk : PublicKey)
    (counter prevCounter : BitVec 32) (ct : List (BitVec 8))
    (localIk remoteIk : IdentityKey) (pqMsg : List (BitVec 8)) :
    SignalMessage × Option (List (BitVec 8)) :=
  (SignalMessage.new F protoSignalCodec ver macKey none srk counter prevCounter
    ct localIk remoteIk pqMsg, none)

/-! ## 1. Callee Environment -/

private def wrCallees {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (m : MallocngIface onExit pl) : CalleeEnv :=
  calleeEnvOfList pl wrongReceiverNewMachCFG.symSigs [
    fun s => ∃ pa sa,
      s = abiCallSpec 2 1 (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed),
    fun s => ∃ ptr size pa sa,
      s = abiCallSpec 3 0
        (freeBlockNoRefundSpec m.Heap m.Block ptr size pa sa m.freeStackNeed),
    fun _ => False,
    fun s => s = abiCallSpec 0 0 rustNoAllocShimSpec,
    fun s => ∃ pkPtr dq pk pa sa,
      s = abiCallSpec 1 2 (publicKeySerializeSpec m pkPtr dq pk pa sa),
    fun s => ∃ dq srcBs, s = abiCallSpec 3 1 (memcpyUninitSpec dq srcBs),
    fun s => ∃ val vecPtr bufPtr cap bs,
      s = abiCallSpec 2 1 (prostEncodeVarintCapSpec val vecPtr bufPtr cap bs),
    fun _ => False,
    fun s => ∃ sretPtr sIkPtr rIkPtr mkPtr msgPtr dqS dqR dqK dqM sIk rIk mk
        msg pa sa,
      s = abiCallSpec 7 1
        (computeMacSpec F m sretPtr sIkPtr rIkPtr mkPtr msgPtr dqS dqR dqK dqM
          sIk rIk mk msg pa sa),
    fun s => ∃ ptr dq hdr,
      s = abiCallSpec 1 1 (wireSignalMessageEncodedLenSpec ptr dq hdr)
  ]

private theorem wrCallees_hasCall_shim {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (F : ShaCompress) (m : MallocngIface onExit pl) :
    (wrCallees F m).hasCall 3 (abiCallSpec 0 0 rustNoAllocShimSpec) := rfl

private theorem wr_callees_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (m : MallocngIface onExit pl)
    (hnoVen : ∀ off, pl.veneerAt wrongReceiverNewAtom.id off = none)
    (halloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed))
    (hdealloc : ∀ ptr size pa sa,
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockNoRefundSpec m.Heap m.Block ptr size pa sa m.freeStackNeed))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx
      rustNoAllocShimSpec)
    (hpkSer : ∀ pkPtr dq pk pa sa,
      AbiCallOk onExit (pl.symAddr publicKeySerializeSym) ctx
        (publicKeySerializeSpec m pkPtr dq pk pa sa))
    (hmemcpy : ∀ dq srcBs,
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hencVar : ∀ val vecPtr bufPtr cap bs,
      AbiCallOk onExit
        (pl.atomAddr
          rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13encode_varintINtNtCshlmZ2E5RoO1_5alloc3vec3VechEECsaH01afIOROt_18libsignal_protocolAtomId)
        ctx (prostEncodeVarintCapSpec val vecPtr bufPtr cap bs))
    (hmacOk : ∀ sretPtr sIkPtr rIkPtr mkPtr msgPtr dqS dqR dqK dqM sIk rIk mk
        msg pa sa,
      AbiCallOk onExit
        (pl.atomAddr
          rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage11compute_macAtomId)
        ctx
        (computeMacSpec F m sretPtr sIkPtr rIkPtr mkPtr msgPtr dqS dqR dqK dqM
          sIk rIk mk msg pa sa))
    (hencLen : ∀ ptr dq hdr,
      AbiCallOk onExit
        (pl.atomAddr
          rNvXs3_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_13SignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtomId)
        ctx (wireSignalMessageEncodedLenSpec ptr dq hdr)) :
    VDec.Lift.CalleeAbiEnvTail onExit wrongReceiverNewAtom pl ctx
      (smNewStackNeed m - 384) (384 + (smNewStackNeed m - 384))
      wrongReceiverNewMachCFG.symSigs (wrCallees F m)
      wrongReceiverNewMachCFG.sretSyms := by
  obtain ⟨hleTail, halloc_stk, hfree_stk, _, _, hmac_stk, hpk_stk, h64_stk⟩ :=
    smNew_stackNeed_bounds m 384 (by decide)
  refine calleeAbiEnvTail_ofList fun i _ h => ?_
  match i with
  | 0 =>
    cases h
    exact (calleeEntryOk_abi rfl (fun r _ _ _ => hnoVen r.offset)
      fun _ ⟨pa, sa, hs⟩ => ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩,
        halloc_stk, halloc pa sa⟩).toTail hleTail
  | 1 =>
    cases h
    exact (calleeEntryOk_abi rfl (fun r _ _ _ => hnoVen r.offset)
      fun _ ⟨ptr, size, pa, sa, hs⟩ => ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩,
        hfree_stk, hdealloc ptr size pa sa⟩).toTail hleTail
  | 2 => cases h; exact calleeEntryOkTail_data
  | 3 =>
    cases h
    exact (calleeEntryOk_abi rfl (fun r _ _ _ => hnoVen r.offset)
      fun _ hs => ⟨rustNoAllocShimSpec, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩,
        by dsimp [rustNoAllocShimSpec]; omega, hshim⟩).toTail hleTail
  | 4 =>
    cases h
    exact (calleeEntryOk_abi rfl (fun r _ _ _ => hnoVen r.offset)
      fun _ ⟨pkPtr, dq, pk, pa, sa, hs⟩ => ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩,
        by dsimp [publicKeySerializeSpec]; omega, hpkSer pkPtr dq pk pa sa⟩).toTail hleTail
  | 5 =>
    cases h
    exact (calleeEntryOk_abi rfl (fun r _ _ _ => hnoVen r.offset)
      fun _ ⟨dq, srcBs, hs⟩ => ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩,
        by dsimp [memcpyUninitSpec]; omega, hmemcpy dq srcBs⟩).toTail hleTail
  | 6 =>
    cases h
    exact (calleeEntryOk_abi_atom rfl (fun r _ _ _ => hnoVen r.offset)
      fun _ ⟨val, vecPtr, bufPtr, cap, bs, hs⟩ => ⟨_, hs,
        ⟨fun _ => rfl, fun _ _ => rfl⟩,
        by dsimp [prostEncodeVarintCapSpec]; omega,
        hencVar val vecPtr bufPtr cap bs⟩).toTail hleTail
  | 7 => cases h; exact calleeEntryOkTail_data
  | 8 =>
    cases h
    exact (calleeEntryOk_abi_atom rfl (fun r _ _ _ => hnoVen r.offset)
      fun _ ⟨sretPtr, sIkPtr, rIkPtr, mkPtr, msgPtr, dqS, dqR, dqK, dqM,
          sIk, rIk, mk, msg, pa, sa, hs⟩ => ⟨_, hs,
        ⟨fun _ => rfl, fun _ _ => rfl⟩, hmac_stk,
        hmacOk sretPtr sIkPtr rIkPtr mkPtr msgPtr dqS dqR dqK dqM sIk rIk mk
          msg pa sa⟩).toTail hleTail
  | 9 =>
    cases h
    exact (calleeEntryOk_abi_atom rfl (fun r _ _ _ => hnoVen r.offset)
      fun _ ⟨ptr, dq, hdr, hs⟩ => ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩,
        by dsimp [wireSignalMessageEncodedLenSpec]; omega,
        hencLen ptr dq hdr⟩).toTail hleTail

/-! ## 2. Main `WrongReceiverUks` `SignalMessage::new` Theorem (`0-sorry`) -/

attribute [local irreducible]
  wrongReceiverSmNew serializeContent protoSignalCodec signalMessageNewPhysNeed
  PublicKey.serialize versionByte encodeVarint
  computeMac keyToBytes32 encodeBytesField encodeUint32Field

private theorem wr_b30_to_ret {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (m : MallocngIface onExit pl)
    (ab : VDec.IR.AllocaId → BitVec 64)
    (macKeyPtr srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr
      rkPtr ctTmpPtr pqTmpPtr serPtr : BitVec 64)
    (dqMac dqSrk dqCt dqLik dqRik dqPq : Dfrac)
    (ver : BitVec 8) (macKey : BitVec 256) (addrOwn : SepProp)
    (serializedAddrs : Option (List (BitVec 8))) (srk : PublicKey)
    (counter prevCounter : BitVec 32) (ct pqMsg content : List (BitVec 8))
    (localIk remoteIk : IdentityKey)
    (physAvail slotsAvail cap : Nat) (hdr : ProtoWireSignalMessageHdr)
    (post : List Val → SepProp)
    (hab0_bd : (ab 0).toNat + 252 ≤ 2 ^ 64)
    (hmacNw : macKeyPtr.toNat + 32 ≤ 2 ^ 64)
    (hctNw : ctPtr.toNat + ct.length ≤ 2 ^ 64)
    (hpqNw : pqMsgPtr.toNat + pqMsg.length ≤ 2 ^ 64)
    (hsret120 : sretPtr.toNat + 120 ≤ 2 ^ 64)
    (hctNz : ct.length ≠ 0) (hpqNz : pqMsg.length ≠ 0)
    (hctMax : ct.length ≤ MAX_MALLOC_REQ) (hpqMax : pqMsg.length ≤ MAX_MALLOC_REQ)
    (hmax63 : MAX_MALLOC_REQ < 2 ^ 58)
    (hcap63 : cap < 2 ^ 63) (hcapEq : cap = content.length + 8)
    (hcontent58 : content.length < 2 ^ 58)
    (hserNe : serPtr ≠ 0#64) (hserBd : serPtr.toNat + cap ≤ 2 ^ 64)
    (hpqTmpNe : pqTmpPtr ≠ 0#64) (hctTmpNe : ctTmpPtr ≠ 0#64)
    (hrkNe : rkPtr ≠ 0#64)
    (hhdrC : hdr.counter = some counter) (hhdrPC : hdr.previousCounter = some prevCounter)
    (hcontent_eq : content = serializeContent protoSignalCodec ver srk counter
      prevCounter ct pqMsg none)
    (hbud : SmNewBudgets ct.length pqMsg.length cap physAvail slotsAvail 0 0) :
    let smPair := wrongReceiverSmNew F ver macKey serializedAddrs srk counter
      prevCounter ct localIk remoteIk pqMsg
    let paEnc := physAvail - mallocPhysCost 33 - mallocPhysCost ct.length -
      mallocPhysCost pqMsg.length - mallocPhysCost cap
    let saEnc := slotsAvail - mallocSlotsCost 33 - mallocSlotsCost ct.length -
      mallocSlotsCost pqMsg.length - mallocSlotsCost cap
    IRReaches wrongReceiverNewIR (wrCallees F m) ab post 30
      [.i64 (BitVec.ofNat 64 content.length), .i64 sretPtr, .i64 rkPtr, .i64 33#64,
       .i64 (BitVec.ofNat 64 ct.length), .i64 (BitVec.ofNat 64 pqMsg.length),
       .i64 ctTmpPtr, .i64 (BitVec.ofNat 64 pqMsg.length), .i64 pqTmpPtr,
       .i64 ctPtr, .i64 pqMsgPtr]
      (VecU8CapOwn (ab 0 + 172#64) serPtr cap content ∗
        ptsTo pqTmpPtr .full pqMsg ∗ ptsTo ctTmpPtr .full ct ∗
        ptsToU32 (ab 0) .full (BitVec.truncate 32 (BitVec.zeroExtend 64 prevCounter)) ∗
        ptsToU32 (ab 0 + 56#64) .full counter ∗ ptsTo rkPtr .full srk.serialize ∗
        ptsToU64 (ab 0 + 4#64) .full (BitVec.ofNat 64 pqMsg.length) ∗
        ProtoWireSignalMessageAt (ab 0 + 60#64) .full hdr ∗
        ptsToU32 (ab 0 + 52#64) .full (ver.zeroExtend 32) ∗
        m.Block serPtr cap ∗ m.Heap paEnc saEnc ∗
        ptsTo pqMsgPtr dqPq pqMsg ∗ m.Block pqTmpPtr pqMsg.length ∗
        ptsTo ctPtr dqCt ct ∗ m.Block ctTmpPtr ct.length ∗
        ptsToU64 (ab 0 + 12#64) .full srkPtr ∗ m.Block rkPtr 33 ∗
        PublicKeyAt srkPtr dqSrk srk ∗
        ptsToU64 (ab 0 + 20#64) .full localIkPtr ∗
        ptsToU64 (ab 0 + 28#64) .full remoteIkPtr ∗
        ptsToU64 (ab 0 + 36#64) .full macKeyPtr ∗
        ptsToU64 (ab 0 + 36#64 + 8#64) .full 32#64 ∗
        ptsToUninit (ab 0 + 196#64) 48 ∗ ptsToUninit (ab 0 + 244#64) 8 ∗
        ptsToUninit sretPtr 120 ∗
        ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗ addrOwn ∗
        IdentityKeyAt localIkPtr dqLik localIk ∗ IdentityKeyAt remoteIkPtr dqRik remoteIk)
      (tailPost := fun rv =>
        ⌜rv = []⌝ ∗ ∃ₛ pa' sa' : Nat,
          ⌜physAvail - signalMessageNewPhysNeed ct.length pqMsg.length ≤ pa' ∧
            slotsAvail - smNewSlotsNeed ≤ sa'⌝ ∗
          SignalMessageResultOwn m.Block sretPtr .full (.ok smPair) ∗
          ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗ addrOwn ∗
          PublicKeyAt srkPtr dqSrk srk ∗ ptsTo ctPtr dqCt ct ∗
          IdentityKeyAt localIkPtr dqLik localIk ∗
          IdentityKeyAt remoteIkPtr dqRik remoteIk ∗
          ptsTo pqMsgPtr dqPq pqMsg ∗ m.Heap pa' sa') := by
  intro smPair paEnc saEnc
  have h33 : srk.serialize.length = 33 := smNew_pkSer_len srk
  have hct_toNat : (BitVec.ofNat 64 ct.length).toNat = ct.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hpq_toNat : (BitVec.ofNat 64 pqMsg.length).toNat = pqMsg.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  ir_sep_apply (vecU8CapOwn_open_copy (ab 0 + 172#64) serPtr cap 8 content (by omega))
  ir_pure_left _
  ir_blk wrongReceiverNew_ir_30
  ir_call (computeMacSpec F m (ab 0 + 196#64) localIkPtr remoteIkPtr macKeyPtr
    serPtr dqLik dqRik dqMac .full localIk remoteIk macKey content paEnc saEnc)
    with _cm
  swap; · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by bv_omega, hmacNw,
    by bv_omega, by omega,
    by have h := hbud.paMac; simp only [smNewPaD, smNewPaC, smNewPaB, Nat.sub_zero, hctNz, hpqNz, ↓reduceIte] at h; dsimp only [paEnc]; clear * - h; omega,
    by have h := hbud.saMac; simp only [smNewSaD, smNewSaC, smNewSaB, Nat.sub_zero, hctNz, hpqNz, ↓reduceIte] at h; dsimp only [saEnc]; clear * - h; omega⟩
  have hml := computeMac_length F localIk remoteIk macKey content
  ir_sep_rw [smNew_ptsToU64_of_len8 (ab 0 + 196#64 + 8#64) _ hml]
  ir_steps
  ir_branch hmacErr
  · exfalso; revert hmacErr; decide
  -- B31 → B32: store 8B MAC
  ir_blk wrongReceiverNew_ir_31
  ir_branch hgrow31
  · exfalso
    rw [smNew_sub_ge_check cap content.length 7 hcap63 (by decide) (by omega)] at hgrow31
    simp at hgrow31
  ir_blk wrongReceiverNew_ir_32
  rw [show BitVec.ofNat 64 content.length + 8#64 = BitVec.ofNat 64 cap by
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by omega)]
  ir_branch hre32
  swap; · exfalso; simp at hre32
  ir_sep_rw [show (ptsTo serPtr .full content ∗
      ptsToU64 (serPtr + BitVec.ofNat 64 content.length) .full
        (word64OfBytesLE (computeMac F localIk remoteIk macKey content) 0)) =
      ptsTo serPtr .full (content ++ computeMac F localIk remoteIk macKey content) by
    rw [← smNew_ptsToU64_of_len8 _ _ hml,
      ← ptsTo_append (by rw [hml]; change content.length + 8 ≤ 2 ^ 64; omega)]]
  -- B34 → B36: clone ctOutPtr
  ir_blk wrongReceiverNew_ir_34
  ir_branch hctz34
  · exfalso; rw [smNew_ofNat_ne_zero ct.length (by omega) hctNz] at hctz34; cases hctz34
  ir_blk wrongReceiverNew_ir_35
  ir_call (wrCallees_hasCall_shim F m)
  ir_steps
  let paMac := computeMacPhysAfter paEnc
  let saMac := computeMacSlotsAfter saEnc
  ir_call (rdlAllocSpec m.Heap m.Block paMac saMac m.mallocStackNeed) with ctOutPtr
  swap; · exact ⟨by rw [hct_toNat]; omega, by rw [hct_toNat]; exact hctMax,
    by decide, by rw [hct_toNat]; change 1 ≤ ct.length; omega,
    by rw [hct_toNat]; simpa [paMac, paEnc, smNewPaD, smNewPaC, smNewPaB, hctNz, hpqNz] using hbud.paOutCt,
    by rw [hct_toNat]; simpa [saMac, saEnc, smNewSaD, smNewSaC, smNewSaB, hctNz, hpqNz] using hbud.saOutCt⟩
  simp only [hct_toNat]
  ir_pure_left ⟨hctOutNe, _, _, hctOutBd⟩
  ir_steps
  ir_branch hctOutNull
  · exfalso; exact hctOutNe (by simpa using hctOutNull)
  ir_blk wrongReceiverNew_ir_36
  ir_sep_rw [show ptsToUninit ctOutPtr ct.length =
    ptsToUninit ctOutPtr (BitVec.ofNat 64 ct.length).toNat by rw [hct_toNat]]
  ir_call (memcpyUninitSpec dqCt ct) with _mcOutCt
  ir_pure_left _
  ir_steps
  ir_branch hpqz36
  · exfalso; rw [smNew_ofNat_ne_zero pqMsg.length (by omega) hpqNz] at hpqz36; cases hpqz36
  -- B37 → B38: clone pqOutPtr
  ir_blk wrongReceiverNew_ir_37
  ir_call (wrCallees_hasCall_shim F m)
  ir_steps
  ir_call (rdlAllocSpec m.Heap m.Block (paMac - mallocPhysCost ct.length)
    (saMac - mallocSlotsCost ct.length) m.mallocStackNeed) with pqOutPtr
  swap; · exact ⟨by rw [hpq_toNat]; omega, by rw [hpq_toNat]; exact hpqMax,
    by decide, by rw [hpq_toNat]; change 1 ≤ pqMsg.length; omega,
    by rw [hpq_toNat]; simpa [paMac, paEnc, smNewPaD, smNewPaC, smNewPaB, hctNz, hpqNz] using hbud.paOutPq,
    by rw [hpq_toNat]; simpa [saMac, saEnc, smNewSaD, smNewSaC, smNewSaB, hctNz, hpqNz] using hbud.saOutPq⟩
  simp only [hpq_toNat]
  ir_pure_left ⟨hpqOutNe, _, _, hpqOutBd⟩
  ir_steps
  ir_branch hpqOutNull
  · exfalso; exact hpqOutNe (by simpa using hpqOutNull)
  ir_blk wrongReceiverNew_ir_38
  ir_sep_rw [show ptsToUninit pqOutPtr pqMsg.length =
    ptsToUninit pqOutPtr (BitVec.ofNat 64 pqMsg.length).toNat by rw [hpq_toNat]]
  ir_call (memcpyUninitSpec dqPq pqMsg) with _mcOutPq
  ir_pure_left _
  ir_steps
  -- B49: write SignalMessageResultOwn to sretPtr
  ir_alloca_split sretPtr, [8, 8, 8, 8, 8, 8, 8, 16, 16, 8, 8, 8, 1, 7]
  ir_materialize_uninit (sretPtr + 96#64), addrPad8, haddrPad8
  ir_materialize_uninit (sretPtr + 113#64), pad7, hpad7
  have hsrk32 : srk.bytes.toList.length = 32 := srk.bytes.toList_length
  ir_sep_rw [show PublicKeyAt srkPtr dqSrk srk =
    (⌜srkPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo srkPtr dqSrk srk.bytes.toList) from rfl]
  ir_pure_left hsrkBd
  ir_sep_rw [smNew_ptsTo_split32_2Q srkPtr dqSrk srk.bytes.toList hsrk32]
  ir_blk wrongReceiverNew_ir_49
  rw [smNew_ver_trunc8_zext32,
    show BitVec.truncate 32 (BitVec.zeroExtend 64 prevCounter) = prevCounter by bv_omega]
  ir_branch hrk33
  · exfalso; revert hrk33; decide
  ir_sep_rw [← smNew_ptsTo_split32_2Q srkPtr dqSrk srk.bytes.toList hsrk32]
  ir_sep_rw [show (ptsToU128 (sretPtr + 56#64) .full (word128OfBytesLE srk.bytes.toList 0) ∗
      ptsToU128 (sretPtr + 72#64) .full (word128OfBytesLE srk.bytes.toList 16)) =
      ptsTo (sretPtr + 56#64) .full srk.bytes.toList by
    rw [smNew_ptsTo_split32_2Q (sretPtr + 56#64) .full srk.bytes.toList hsrk32,
      BitVec.add_assoc]; rfl]
  ir_sep_rw [smNew_ptsToU64_of_len8 (sretPtr + 96#64) addrPad8 haddrPad8]
  have hsm_eq : smPair = (
      { messageVersion := ver, senderRatchetKey := srk, counter := counter,
        previousCounter := prevCounter, ciphertext := ct, pqRatchet := pqMsg,
        addresses := none,
        serialized := content ++ computeMac F localIk remoteIk macKey content },
      none) := by
    dsimp only [smPair]; unfold wrongReceiverSmNew SignalMessage.new; rw [← hcontent_eq]
  have hsm_own := smNew_pack_resultOwn m.Block sretPtr ver srk counter prevCounter
    ct pqMsg content (computeMac F localIk remoteIk macKey content)
    none 0 pqOutPtr ctOutPtr serPtr 0#64 (word64OfBytesLE addrPad8 0) pad7 hsret120
    hpad7 (by omega) (by omega) (by omega) hml (fun h => absurd h hctNz)
    (fun _ => ⟨hctOutNe, hctOutBd⟩) (fun h => absurd h hpqNz)
    (fun _ => ⟨hpqOutNe, hpqOutBd⟩) hserNe (by omega) (fun _ => rfl)
    (fun _ h => by cases h)
  simp only [hpqNz, hctNz, ↓reduceIte, smNewOptAddrBufOwn] at hsm_own
  rw [← hsm_eq, ← hcapEq] at hsm_own
  ir_sep_apply hsm_own
  ir_sep_apply (show ptsTo srkPtr dqSrk srk.bytes.toList ⊢ PublicKeyAt srkPtr dqSrk srk from
    pure_sepConj_intro_left hsrkBd Entails.rfl)
  -- B50: free rkPtr
  ir_blk wrongReceiverNew_ir_50
  ir_sep_apply (show ptsTo rkPtr .full srk.serialize ⊢ |==> ptsToUninit rkPtr 33 by
    rw [show (33 : Nat) = srk.serialize.length from h33.symm]
    exact ptsTo_uninit_of_full _ _)
  let paFin := paMac - mallocPhysCost ct.length - mallocPhysCost pqMsg.length
  let saFin := saMac - mallocSlotsCost ct.length - mallocSlotsCost pqMsg.length
  ir_call (freeBlockNoRefundSpec m.Heap m.Block rkPtr 33 paFin saFin m.freeStackNeed)
  ir_steps
  -- B51 → B52: free ctTmpPtr
  ir_blk wrongReceiverNew_ir_51
  ir_branch hctz51
  · exfalso; rw [smNew_ofNat_ne_zero ct.length (by omega) hctNz] at hctz51; cases hctz51
  ir_blk wrongReceiverNew_ir_52
  ir_sep_apply (ptsTo_uninit_of_full ctTmpPtr ct)
  ir_call (freeBlockNoRefundSpec m.Heap m.Block ctTmpPtr ct.length paFin saFin m.freeStackNeed)
  ir_steps
  -- B53 → B46: reclaim ab 0 and tailCall dealloc(pqTmpPtr)
  ir_blk wrongReceiverNew_ir_53
  ir_branch hpq53
  swap; · exfalso; rw [smNew_add_one_z_false pqMsg.length (by omega)] at hpq53; cases hpq53
  ir_sep_apply (smNew_protoWire_uninit (ab 0 + 60#64) hdr counter prevCounter hhdrC hhdrPC)
  ir_alloca_reclaim (ab 0), 252
  ir_sep_apply (ptsTo_uninit_of_full pqTmpPtr pqMsg)
  ir_blk wrongReceiverNew_ir_46
  dsimp only [VDec.IR.wpTerm, VDec.IR.envGetList, VDec.IR.envGet, List.getD,
    wrongReceiverNewIR, VDec.IR.allocasUninit]
  rw [show BitVec.zeroExtend 64 1#32 = 1#64 from rfl,
    show cap - (content.length + 8) = 0 by omega, AtomSep.ptsToUninit_zero]
  refine smNew_tail_dealloc_ok (callees := wrCallees F m) (symId := 1)
    (SignalMessageResultOwn m.Block sretPtr .full (.ok smPair) ∗
      ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗ addrOwn ∗
      PublicKeyAt srkPtr dqSrk srk ∗ ptsTo ctPtr dqCt ct ∗
      IdentityKeyAt localIkPtr dqLik localIk ∗
      IdentityKeyAt remoteIkPtr dqRik remoteIk ∗ ptsTo pqMsgPtr dqPq pqMsg)
    ⟨pqTmpPtr, pqMsg.length, paFin, saFin, rfl⟩ hpqTmpNe
    (by simpa [paFin, paMac, paEnc, smNewPaD, smNewPaC, smNewPaB, hctNz, hpqNz] using hbud.paFin)
    (by simpa [saFin, saMac, saEnc, smNewSaD, smNewSaC, smNewSaB, hctNz, hpqNz] using hbud.saFin)
    ?_ ?_
  · sep_cancel
  · intro _ _; sep_perm

private theorem wr_b14_to_b30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (m : MallocngIface onExit pl)
    (ab : VDec.IR.AllocaId → BitVec 64)
    (sretPtr rkPtr ctTmpPtr pqTmpPtr ctPtr pqMsgPtr serPtr : BitVec 64)
    (ver : BitVec 8) (srk : PublicKey) (counter prevCounter : BitVec 32)
    (ct pqMsg : List (BitVec 8)) (wireLen cap : Nat)
    (frameP : SepProp) (post tailPost : List Val → SepProp)
    (hab0_bd : (ab 0).toNat + 252 ≤ 2 ^ 64)
    (hctNz : ct.length ≠ 0) (hpqNz : pqMsg.length ≠ 0)
    (hcapEq : cap = wireLen + 9) (hcap63 : cap < 2 ^ 63)
    (hserNe : serPtr ≠ 0#64) (hserBd : serPtr.toNat + cap ≤ 2 ^ 64)
    (hrkBd : rkPtr.toNat + 33 ≤ 2 ^ 64)
    (hctTmpBd : ctTmpPtr.toNat + ct.length ≤ 2 ^ 64)
    (hpqTmpBd : pqTmpPtr.toNat + pqMsg.length ≤ 2 ^ 64)
    (hwire_eq : wireLen = 35 + (1 + varintLen (counter.zeroExtend 64)) +
      (1 + varintLen (prevCounter.zeroExtend 64)) +
      (1 + varintLen (BitVec.ofNat 64 ct.length) + ct.length) +
      (1 + varintLen (BitVec.ofNat 64 pqMsg.length) + pqMsg.length))
    (hcont : ∀ content : List (BitVec 8),
      content = serializeContent protoSignalCodec ver srk counter prevCounter ct pqMsg none →
      content.length = 1 + wireLen →
      IRReaches wrongReceiverNewIR (wrCallees F m) ab post 30
        [.i64 (BitVec.ofNat 64 content.length), .i64 sretPtr, .i64 rkPtr, .i64 33#64,
         .i64 (BitVec.ofNat 64 ct.length), .i64 (BitVec.ofNat 64 pqMsg.length),
         .i64 ctTmpPtr, .i64 (BitVec.ofNat 64 pqMsg.length), .i64 pqTmpPtr,
         .i64 ctPtr, .i64 pqMsgPtr]
        (VecU8CapOwn (ab 0 + 172#64) serPtr cap content ∗
          ptsTo pqTmpPtr .full pqMsg ∗ ptsTo ctTmpPtr .full ct ∗
          ptsToU32 (ab 0) .full (BitVec.truncate 32 (BitVec.zeroExtend 64 prevCounter)) ∗
          ptsToU32 (ab 0 + 56#64) .full counter ∗ ptsTo rkPtr .full srk.serialize ∗
          ptsToU64 (ab 0 + 4#64) .full (BitVec.ofNat 64 pqMsg.length) ∗ frameP)
        (tailPost := tailPost)) :
    IRReaches wrongReceiverNewIR (wrCallees F m) ab post 14
      [.i64 (BitVec.ofNat 64 cap), .i64 serPtr, .i64 33#64, .i64 rkPtr,
       .i64 (BitVec.ofNat 64 ct.length), .i64 ctTmpPtr, .i64 sretPtr,
       .i64 (BitVec.ofNat 64 pqMsg.length), .i64 pqTmpPtr, .i64 ctPtr, .i64 pqMsgPtr]
      (VecU8CapOwn (ab 0 + 172#64) serPtr cap [versionByte ver] ∗
        ptsToU64 (ab 0 + 4#64) .full (BitVec.ofNat 64 pqMsg.length) ∗
        ptsToU32 (ab 0) .full (BitVec.truncate 32 (BitVec.zeroExtend 64 prevCounter)) ∗
        ptsToU32 (ab 0 + 56#64) .full counter ∗ ptsTo pqTmpPtr .full pqMsg ∗
        ptsTo ctTmpPtr .full ct ∗ ptsTo rkPtr .full srk.serialize ∗ frameP)
      (tailPost := tailPost) := by
  have h33 : srk.serialize.length = 33 := smNew_pkSer_len srk
  have hpqEmpty : pqMsg.isEmpty = false := by
    cases pqMsg with | nil => exact absurd rfl hpqNz | cons _ _ => rfl
  have hct_toNat : (BitVec.ofNat 64 ct.length).toNat = ct.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hpq_toNat : (BitVec.ofNat 64 pqMsg.length).toNat = pqMsg.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hv172 : (ab 0 + 172#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
  have hcapPos : 0 < cap := by omega
  have hvc := spqrProto_encodeVarint_length (counter.zeroExtend 64)
  have hvpc := spqrProto_encodeVarint_length (prevCounter.zeroExtend 64)
  have hvct := spqrProto_encodeVarint_length (BitVec.ofNat 64 ct.length)
  have hvpq := spqrProto_encodeVarint_length (BitVec.ofNat 64 pqMsg.length)
  -- B14 → B18: field 1 ratchetKey
  ir_blk wrongReceiverNew_ir_14
  ir_branch hb14
  · exfalso; rw [smNew_sub_ne_zero cap 1 hcap63 (by omega)] at hb14; cases hb14
  ir_blk wrongReceiverNew_ir_15
  have hbs0 : [versionByte ver].length = 1 := rfl
  ir_sep_apply (vecU8CapOwn_open_push1 (ab 0 + 172#64) serPtr cap [versionByte ver] (by omega))
  ir_pure_left _
  ir_blk wrongReceiverNew_ir_16
  ir_sep_apply (vecU8CapOwn_close_push1 (ab 0 + 172#64) serPtr cap
    [versionByte ver] 0x0a#8 hv172 (by omega) hcap63 hserNe hserBd)
  ir_call (prostEncodeVarintCapSpec 33#64 (ab 0 + 172#64) serPtr cap
    ([versionByte ver] ++ [0x0a#8])) with _ev1
  swap; · exact ⟨rfl, rfl, by simp [smNew_encVar33_len]; omega⟩
  set bs1a := [versionByte ver] ++ [0x0a#8] ++ encodeVarint 33#64
  have hbs1a_len : bs1a.length = 3 := by simp [bs1a, smNew_encVar33_len]
  ir_sep_apply (vecU8CapOwn_open_copy (ab 0 + 172#64) serPtr cap 33 bs1a (by omega))
  ir_pure_left _
  ir_steps
  ir_branch hgrow16
  · exfalso
    rw [smNew_append_bytes_check cap bs1a.length 33 hcap63 (by omega)] at hgrow16
    cases hgrow16
  ir_blk wrongReceiverNew_ir_17
  ir_branch h33z
  · exfalso; revert h33z; decide
  ir_blk wrongReceiverNew_ir_18
  ir_sep_rw [show ptsToUninit (serPtr + BitVec.ofNat 64 bs1a.length) 33 =
    ptsToUninit (serPtr + BitVec.ofNat 64 bs1a.length) (33#64 : BitVec 64).toNat from rfl]
  ir_call (memcpyUninitSpec .full srk.serialize) with _mc1
  swap; · exact ⟨by rw [h33]; rfl, by bv_omega, hrkBd⟩
  ir_pure_left _
  ir_steps
  set bs1 := bs1a ++ srk.serialize
  have hbs1_len : bs1.length = 36 := by simp [bs1, hbs1a_len, h33]
  rw [show BitVec.ofNat 64 bs1a.length + 33#64 =
      BitVec.ofNat 64 (bs1a.length + srk.serialize.length) by rw [h33]; bv_omega,
    show bs1a.length + 33 = bs1a.length + srk.serialize.length by rw [h33]]
  ir_sep_apply (vecU8CapOwn_close_copy (ab 0 + 172#64) serPtr cap bs1a srk.serialize
    hv172 (by omega) hcapPos hcap63 hserNe hserBd)
  have hbs1_sum : bs1a.length + srk.serialize.length = bs1.length := (List.length_append ..).symm
  rw [hbs1_sum]
  have hbs1_eq : bs1 = [versionByte ver] ++ encodeBytesField 1 srk.serialize := by
    dsimp only [bs1, bs1a]
    rw [encodeBytesField_eq_spqr (tag := 1) (tagByte := 0x0a#8) (by decide), h33]
    simp only [List.append_assoc]
  -- B19 → B20: field 2 counter
  ir_blk wrongReceiverNew_ir_19
  ir_branch hb19
  · exfalso; rw [smNew_sub_ne_zero cap bs1.length hcap63 (by omega)] at hb19; cases hb19
  ir_sep_apply (vecU8CapOwn_open_push1 (ab 0 + 172#64) serPtr cap bs1 (by omega))
  ir_pure_left _
  ir_blk wrongReceiverNew_ir_20
  rw [show BitVec.ofNat 64 bs1.length + 1#64 = BitVec.ofNat 64 (bs1.length + 1) by bv_omega]
  ir_sep_apply (vecU8CapOwn_close_push1 (ab 0 + 172#64) serPtr cap bs1 0x10#8
    hv172 (by omega) hcap63 hserNe hserBd)
  ir_call (prostEncodeVarintCapSpec (counter.zeroExtend 64) (ab 0 + 172#64)
    serPtr cap (bs1 ++ [0x10#8])) with _ev2
  swap; · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton, hvc]; omega⟩
  set bs2 := bs1 ++ [0x10#8] ++ encodeVarint (counter.zeroExtend 64)
  have hbs2_len : bs2.length = 37 + varintLen (counter.zeroExtend 64) := by
    simp only [bs2, List.length_append, List.length_singleton, hbs1_len, hvc]
  have hbs2_eq : bs2 = bs1 ++ encodeUint32Field 2 counter := by
    dsimp only [bs2]
    rw [encodeUint32Field_eq_spqr (tag := 2) (tagByte := 0x10#8) (by decide)]
    simp only [List.append_assoc]
  ir_sep_apply (vecU8CapOwn_open_push1 (ab 0 + 172#64) serPtr cap bs2 (by omega))
  ir_pure_left _
  ir_steps
  ir_branch hb20
  · exfalso; rw [smNew_sub_ne_zero cap bs2.length hcap63 (by omega)] at hb20; cases hb20
  -- B21: field 3 prevCounter
  ir_blk wrongReceiverNew_ir_21
  rw [show BitVec.ofNat 64 bs2.length + 1#64 = BitVec.ofNat 64 (bs2.length + 1) by bv_omega]
  ir_sep_apply (vecU8CapOwn_close_push1 (ab 0 + 172#64) serPtr cap bs2 0x18#8
    hv172 (by omega) hcap63 hserNe hserBd)
  ir_call (prostEncodeVarintCapSpec (prevCounter.zeroExtend 64) (ab 0 + 172#64)
    serPtr cap (bs2 ++ [0x18#8])) with _ev3
  swap; · exact ⟨by bv_omega, rfl, by simp only [List.length_append, List.length_singleton, hvpc]; omega⟩
  set bs3 := bs2 ++ [0x18#8] ++ encodeVarint (prevCounter.zeroExtend 64)
  have hbs3_len : bs3.length = 38 + varintLen (counter.zeroExtend 64) +
      varintLen (prevCounter.zeroExtend 64) := by
    simp only [bs3, List.length_append, List.length_singleton, hbs2_len, hvpc]; omega
  have hbs3_eq : bs3 = bs2 ++ encodeUint32Field 3 prevCounter := by
    dsimp only [bs3]
    rw [encodeUint32Field_eq_spqr (tag := 3) (tagByte := 0x18#8) (by decide)]
    simp only [List.append_assoc]
  ir_sep_apply (vecU8CapOwn_open_push1 (ab 0 + 172#64) serPtr cap bs3 (by omega))
  ir_pure_left _
  ir_steps
  ir_branch hb21
  · exfalso; rw [smNew_sub_ne_zero cap bs3.length hcap63 (by omega)] at hb21; cases hb21
  -- B22 → B24: field 4 ciphertext
  ir_blk wrongReceiverNew_ir_22
  rw [show BitVec.ofNat 64 bs3.length + 1#64 = BitVec.ofNat 64 (bs3.length + 1) by bv_omega]
  ir_sep_apply (vecU8CapOwn_close_push1 (ab 0 + 172#64) serPtr cap bs3 0x22#8
    hv172 (by omega) hcap63 hserNe hserBd)
  ir_call (prostEncodeVarintCapSpec (BitVec.ofNat 64 ct.length) (ab 0 + 172#64)
    serPtr cap (bs3 ++ [0x22#8])) with _ev4
  swap; · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton, hvct]; omega⟩
  set bs4a := bs3 ++ [0x22#8] ++ encodeVarint (BitVec.ofNat 64 ct.length)
  have hbs4a_len : bs4a.length = 39 + varintLen (counter.zeroExtend 64) +
      varintLen (prevCounter.zeroExtend 64) + varintLen (BitVec.ofNat 64 ct.length) := by
    simp only [bs4a, List.length_append, List.length_singleton, hbs3_len, hvct]; omega
  ir_sep_apply (vecU8CapOwn_open_copy (ab 0 + 172#64) serPtr cap ct.length bs4a (by omega))
  ir_pure_left _
  ir_steps
  ir_branch hgrow22
  · exfalso
    rw [smNew_append_bytes_check cap bs4a.length ct.length hcap63 (by omega)] at hgrow22
    cases hgrow22
  ir_blk wrongReceiverNew_ir_23
  ir_branch hctz23
  · exfalso; rw [smNew_ofNat_ne_zero ct.length (by omega) hctNz] at hctz23; cases hctz23
  ir_blk wrongReceiverNew_ir_24
  ir_sep_rw [show ptsToUninit (serPtr + BitVec.ofNat 64 bs4a.length) ct.length =
    ptsToUninit (serPtr + BitVec.ofNat 64 bs4a.length) (BitVec.ofNat 64 ct.length).toNat by
    rw [hct_toNat]]
  ir_call (memcpyUninitSpec .full ct) with _mc4
  swap; · exact ⟨by rw [hct_toNat], by rw [hct_toNat]; bv_omega, by rw [hct_toNat]; exact hctTmpBd⟩
  ir_pure_left _
  ir_steps
  set bs4 := bs4a ++ ct
  have hbs4_len : bs4.length = bs4a.length + ct.length := List.length_append ..
  rw [show BitVec.ofNat 64 bs4a.length + BitVec.ofNat 64 ct.length =
    BitVec.ofNat 64 (bs4a.length + ct.length) by bv_omega]
  ir_sep_apply (vecU8CapOwn_close_copy (ab 0 + 172#64) serPtr cap bs4a ct
    hv172 (by omega) hcapPos hcap63 hserNe hserBd)
  rw [hbs4_len.symm]
  have hbs4_eq : bs4 = bs3 ++ encodeBytesField 4 ct := by
    dsimp only [bs4, bs4a]
    rw [encodeBytesField_eq_spqr (tag := 4) (tagByte := 0x22#8) (by decide)]
    simp only [List.append_assoc]
  -- B25 → B29: field 5 pqRatchet
  ir_blk wrongReceiverNew_ir_25
  ir_branch hpqNone25
  · exfalso; rw [smNew_add_one_z_false pqMsg.length (by omega)] at hpqNone25; cases hpqNone25
  ir_sep_apply (vecU8CapOwn_open_push1 (ab 0 + 172#64) serPtr cap bs4 (by omega))
  ir_pure_left _
  ir_blk wrongReceiverNew_ir_26
  ir_branch hb26
  · exfalso; rw [smNew_sub_ne_zero cap bs4.length hcap63 (by omega)] at hb26; cases hb26
  ir_blk wrongReceiverNew_ir_27
  rw [show BitVec.ofNat 64 bs4.length + 1#64 = BitVec.ofNat 64 (bs4.length + 1) by bv_omega]
  ir_sep_apply (vecU8CapOwn_close_push1 (ab 0 + 172#64) serPtr cap bs4 0x2a#8
    hv172 (by omega) hcap63 hserNe hserBd)
  ir_call (prostEncodeVarintCapSpec (BitVec.ofNat 64 pqMsg.length)
    (ab 0 + 172#64) serPtr cap (bs4 ++ [0x2a#8])) with _ev5
  swap; · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton, hvpq]; omega⟩
  set bs5a := bs4 ++ [0x2a#8] ++ encodeVarint (BitVec.ofNat 64 pqMsg.length)
  have hbs5a_len : bs5a.length + pqMsg.length = 1 + wireLen := by
    simp only [bs5a, List.length_append, List.length_singleton, hvpq]; omega
  ir_sep_apply (vecU8CapOwn_open_copy (ab 0 + 172#64) serPtr cap pqMsg.length bs5a (by omega))
  ir_pure_left _
  ir_steps
  ir_branch hgrow27
  · exfalso
    rw [smNew_append_bytes_check cap bs5a.length pqMsg.length hcap63 (by omega)] at hgrow27
    cases hgrow27
  ir_blk wrongReceiverNew_ir_28
  ir_branch hpqz28
  · exfalso; rw [smNew_ofNat_ne_zero pqMsg.length (by omega) hpqNz] at hpqz28; cases hpqz28
  ir_blk wrongReceiverNew_ir_29
  ir_sep_rw [show ptsToUninit (serPtr + BitVec.ofNat 64 bs5a.length) pqMsg.length =
    ptsToUninit (serPtr + BitVec.ofNat 64 bs5a.length) (BitVec.ofNat 64 pqMsg.length).toNat by
    rw [hpq_toNat]]
  ir_call (memcpyUninitSpec .full pqMsg) with _mc5
  swap; · exact ⟨by rw [hpq_toNat], by rw [hpq_toNat]; bv_omega, by rw [hpq_toNat]; exact hpqTmpBd⟩
  ir_pure_left _
  ir_steps
  set content := bs5a ++ pqMsg
  have hcnt_len_sum : bs5a.length + pqMsg.length = content.length :=
    (List.length_append ..).symm
  rw [show BitVec.ofNat 64 bs5a.length + BitVec.ofNat 64 pqMsg.length =
    BitVec.ofNat 64 (bs5a.length + pqMsg.length) by bv_omega]
  ir_sep_apply (vecU8CapOwn_close_copy (ab 0 + 172#64) serPtr cap bs5a pqMsg
    hv172 (by omega) hcapPos hcap63 hserNe hserBd)
  rw [hcnt_len_sum]
  have hcontent_eq : content = serializeContent protoSignalCodec ver srk counter
      prevCounter ct pqMsg none := by
    have h5 : content = bs4 ++ encodeBytesField 5 pqMsg := by
      dsimp only [content, bs5a]
      rw [encodeBytesField_eq_spqr (tag := 5) (tagByte := 0x2a#8) (by decide)]
      simp only [List.append_assoc]
    rw [h5, hbs4_eq, hbs3_eq, hbs2_eq, hbs1_eq]
    unfold serializeContent protoSignalCodec CryptoVerification.LibsignalProtoCodec.encode
    simp only [hpqEmpty, Bool.false_eq_true, ↓reduceIte, List.cons_append,
      List.nil_append, List.append_assoc]
    rw [show encodeBytesField 6 none = [] by unfold encodeBytesField; rfl, List.append_nil]
  exact IRReaches.conseq (by sep_cancel) (hcont content hcontent_eq (by omega))

set_option maxRecDepth 20000 in
theorem wrong_receiver_signal_message_new_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (m : MallocngIface onExit pl)
    (macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr
      remoteIkPtr pqMsgPtr sretPtr : BitVec 64)
    (dqMac dqSrk dqCt dqLik dqRik dqPq : Dfrac)
    (ver : BitVec 8) (macKey : BitVec 256)
    (addrOwn : SepProp) (serializedAddrs : Option (List (BitVec 8)))
    (srk : PublicKey) (counter prevCounter : BitVec 32)
    (ct pqMsg : List (BitVec 8)) (localIk remoteIk : IdentityKey)
    (physAvail slotsAvail : Nat)
    (hctNz : ct.length ≠ 0) (hpqNz : pqMsg.length ≠ 0)
    (hcode : ctx ⊢ CodeAtomLoaded wrongReceiverNewAtom pl)
    (hnoVen : ∀ off, pl.veneerAt wrongReceiverNewAtom.id off = none)
    (halloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed))
    (hdealloc : ∀ ptr size pa sa,
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockNoRefundSpec m.Heap m.Block ptr size pa sa m.freeStackNeed))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx
      rustNoAllocShimSpec)
    (hpkSer : ∀ pkPtr dq pk pa sa,
      AbiCallOk onExit (pl.symAddr publicKeySerializeSym) ctx
        (publicKeySerializeSpec m pkPtr dq pk pa sa))
    (hmemcpy : ∀ dq srcBs,
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hencVar : ∀ val vecPtr bufPtr cap bs,
      AbiCallOk onExit
        (pl.atomAddr
          rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13encode_varintINtNtCshlmZ2E5RoO1_5alloc3vec3VechEECsaH01afIOROt_18libsignal_protocolAtomId)
        ctx (prostEncodeVarintCapSpec val vecPtr bufPtr cap bs))
    (hmacOk : ∀ sretPtr sIkPtr rIkPtr mkPtr msgPtr dqS dqR dqK dqM sIk rIk mk
        msg pa sa,
      AbiCallOk onExit
        (pl.atomAddr
          rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage11compute_macAtomId)
        ctx
        (computeMacSpec F m sretPtr sIkPtr rIkPtr mkPtr msgPtr dqS dqR dqK dqM
          sIk rIk mk msg pa sa))
    (hencLen : ∀ ptr dq hdr,
      AbiCallOk onExit
        (pl.atomAddr
          rNvXs3_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_13SignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtomId)
        ctx (wireSignalMessageEncodedLenSpec ptr dq hdr)) :
    AbiCallOk onExit (pl.atomAddr wrongReceiverNewAtom.id) ctx
      (signalMessageNewCallSpecOf (wrongReceiverSmNew F) m.Heap m.Block
        macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr
        ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr
        dqMac dqSrk dqCt dqLik dqRik dqPq
        ver macKey addrOwn serializedAddrs srk counter prevCounter ct pqMsg
        localIk remoteIk physAvail slotsAvail
        (signalMessageNewPhysNeed ct.length pqMsg.length)
        smNewSlotsNeed (smNewStackNeed m)) := by
  let smPair := wrongReceiverSmNew F ver macKey serializedAddrs srk counter
    prevCounter ct localIk remoteIk pqMsg
  refine smNew_lift_mod4_ok m wrongReceiverNewAtom wrongReceiverNewMachCFG
    wrongReceiverNewHints wrongReceiverNewIR (wrCallees F m) (wrongReceiverSmNew F)
    macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr
    remoteIkPtr pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey
    addrOwn serializedAddrs srk counter prevCounter ct pqMsg localIk remoteIk
    physAvail slotsAvail 384 36 252 (wrongReceiverNewHints.blockIns[0]'(by decide))
    hcode wrongReceiverNew_decompiled wrongReceiverNew_all64 rfl rfl rfl rfl rfl
    rfl rfl rfl (by unfold smNewStackNeed; omega) (by decide) (by decide) rfl
    (fun _ => rfl) (by decide)
    (wr_callees_ok F m hnoVen halloc hdealloc hshim hpkSer hmemcpy hencVar
      hmacOk hencLen)
    (fun _ _ h => h) ?_
  intro ab args ⟨habMod4, habVa⟩
  dsimp only [smNewIRSpec]
  have hab0_bd : (ab 0).toNat + 252 ≤ 2 ^ 64 := by
    dsimp [Arm64.USER_VA_LIMIT] at habVa; omega
  rw [show VDec.IR.allocasUninit ab wrongReceiverNewIR.allocas 0 =
    ptsToUninit (ab 0) 252 ∗ emp from rfl]
  ir_exists w6; ir_exists w7
  ir_pure_left ⟨hargs, hw6, hw7, hmacNw, hctNw, hpqNw, hsretAl, hsret120,
    hlenMax, hphys, hslots⟩
  subst hargs
  have hmax63 : MAX_MALLOC_REQ < 2 ^ 58 := by decide
  have hctMax : ct.length ≤ MAX_MALLOC_REQ := by omega
  have hpqMax : pqMsg.length ≤ MAX_MALLOC_REQ := by omega
  -- B0: save args on stack, serialize senderRatchetKey
  ir_alloca_split (ab 0), [4, 8, 8, 8, 8, 16, 8, 112, 24, 48, 8]
  ir_blk wrongReceiverNew_ir_0
  have hbud0 := smNew_budgets_ok ct.length pqMsg.length
    (ct.length + pqMsg.length + 144) physAvail slotsAvail 0 0
    (by decide) (by decide) (by omega) hphys hslots
  ir_call (publicKeySerializeSpec m srkPtr dqSrk srk physAvail slotsAvail)
    with rkPtr rkLen
  ir_sep_rw [show BoxSliceRegsOwn m.Block rkPtr rkLen srk.serialize =
    (⌜srk.serialize.length < 2 ^ 63 ∧ rkPtr ≠ 0#64 ∧
      rkPtr.toNat + srk.serialize.length ≤ 2 ^ 64 ∧
      rkLen = BitVec.ofNat 64 srk.serialize.length⌝ ∗
    (if srk.serialize.length = 0 then emp else
      ptsTo rkPtr .full srk.serialize ∗ m.Block rkPtr srk.serialize.length)) from rfl]
  ir_pure_left ⟨_, hrkNe, hrkBd, hrkLen⟩
  have h33 : srk.serialize.length = 33 := smNew_pkSer_len srk
  rw [h33] at hrkBd hrkLen ⊢; subst hrkLen
  simp only [show (33 : Nat) ≠ 0 by decide, ↓reduceIte]
  ir_steps
  ir_branch hct0
  · exfalso; rw [smNew_ofNat_ne_zero ct.length (by omega) hctNz] at hct0; cases hct0
  -- B1 → B2: alloc ctTmpPtr & memcpy
  have hct_toNat : (BitVec.ofNat 64 ct.length).toNat = ct.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hpq_toNat : (BitVec.ofNat 64 pqMsg.length).toNat = pqMsg.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  ir_blk wrongReceiverNew_ir_1
  ir_call (wrCallees_hasCall_shim F m)
  ir_steps
  ir_call (rdlAllocSpec m.Heap m.Block (physAvail - mallocPhysCost 33)
    (slotsAvail - mallocSlotsCost 33) m.mallocStackNeed) with ctTmpPtr
  swap; · exact ⟨by rw [hct_toNat]; omega, by rw [hct_toNat]; exact hctMax,
    by decide, by rw [hct_toNat]; change 1 ≤ ct.length; omega,
    by rw [hct_toNat]; simpa [smNewPaB] using hbud0.paCt,
    by rw [hct_toNat]; simpa [smNewSaB] using hbud0.saCt⟩
  simp only [hct_toNat]
  ir_pure_left ⟨hctTmpNe, _, _, hctTmpBd⟩
  ir_steps
  ir_branch hctNull
  · exfalso; exact hctTmpNe (by simpa using hctNull)
  ir_blk wrongReceiverNew_ir_2
  ir_sep_rw [show ptsToUninit ctTmpPtr ct.length =
    ptsToUninit ctTmpPtr (BitVec.ofNat 64 ct.length).toNat by rw [hct_toNat]]
  ir_call (memcpyUninitSpec dqCt ct) with _mcCt
  ir_pure_left _
  ir_steps
  ir_branch hpq0
  · exfalso; rw [smNew_ofNat_ne_zero pqMsg.length (by omega) hpqNz] at hpq0; cases hpq0
  -- B3 → B4: alloc pqTmpPtr & memcpy
  ir_blk wrongReceiverNew_ir_3
  ir_call (wrCallees_hasCall_shim F m)
  ir_steps
  ir_call (rdlAllocSpec m.Heap m.Block
    (physAvail - mallocPhysCost 33 - mallocPhysCost ct.length)
    (slotsAvail - mallocSlotsCost 33 - mallocSlotsCost ct.length)
    m.mallocStackNeed) with pqTmpPtr
  swap; · exact ⟨by rw [hpq_toNat]; omega, by rw [hpq_toNat]; exact hpqMax,
    by decide, by rw [hpq_toNat]; change 1 ≤ pqMsg.length; omega,
    by rw [hpq_toNat]; simpa [smNewPaC, smNewPaB, hctNz] using hbud0.paPq,
    by rw [hpq_toNat]; simpa [smNewSaC, smNewSaB, hctNz] using hbud0.saPq⟩
  simp only [hpq_toNat]
  ir_pure_left ⟨hpqTmpNe, _, _, hpqTmpBd⟩
  ir_steps
  ir_branch hpqNull
  · exfalso; exact hpqTmpNe (by simpa using hpqNull)
  ir_blk wrongReceiverNew_ir_4
  ir_sep_rw [show ptsToUninit pqTmpPtr pqMsg.length =
    ptsToUninit pqTmpPtr (BitVec.ofNat 64 pqMsg.length).toNat by rw [hpq_toNat]]
  ir_call (memcpyUninitSpec dqPq pqMsg) with _mcPq
  ir_pure_left _
  ir_steps
  -- B7: build ProtoWireSignalMessageAt at ab 0 + 60, call encoded_len
  have hpqEmpty : pqMsg.isEmpty = false := by
    cases pqMsg with | nil => exact absurd rfl hpqNz | cons _ _ => rfl
  let hdr : ProtoWireSignalMessageHdr :=
    { ratchetKey := some ⟨33, rkPtr, 33⟩
      ciphertext := some ⟨ct.length, ctTmpPtr, ct.length⟩
      pqRatchet := some ⟨pqMsg.length, pqTmpPtr, pqMsg.length⟩
      addresses := none, counter := some counter, previousCounter := some prevCounter }
  have hwire_le : protoWireSignalMessageEncodedLen hdr ≤ ct.length + pqMsg.length + 135 :=
    smNew_wireLen_le hdr ct.length pqMsg.length rfl rfl
      (by simp [hdr, hpqNz]) (fun _ hs => by cases hs)
  set wireLen := protoWireSignalMessageEncodedLen hdr
  set cap := wireLen + 9
  have hcap_le : cap ≤ ct.length + pqMsg.length + 144 := by omega
  have hcap63 : cap < 2 ^ 63 := by omega
  have hbud := smNew_budgets_ok ct.length pqMsg.length cap physAvail slotsAvail
    0 0 (by decide) (by decide) (by omega) hphys hslots
  clear hbud0
  have hcontent_len : (serializeContent protoSignalCodec ver srk counter
      prevCounter ct pqMsg none).length = 1 + wireLen := by
    simpa [hdr, hpqEmpty] using smNew_content_len_eq ver srk counter prevCounter
      ct pqMsg none 0 rkPtr ctTmpPtr pqTmpPtr 0#64 (fun _ h => by cases h)
  have hvc := spqrProto_encodeVarint_length (counter.zeroExtend 64)
  have hvpc := spqrProto_encodeVarint_length (prevCounter.zeroExtend 64)
  have hvct := spqrProto_encodeVarint_length (BitVec.ofNat 64 ct.length)
  have hvpq := spqrProto_encodeVarint_length (BitVec.ofNat 64 pqMsg.length)
  have hwire_eq : wireLen = 35 + (1 + varintLen (counter.zeroExtend 64)) +
      (1 + varintLen (prevCounter.zeroExtend 64)) +
      (1 + varintLen (BitVec.ofNat 64 ct.length) + ct.length) +
      (1 + varintLen (BitVec.ofNat 64 pqMsg.length) + pqMsg.length) := by
    unfold wireLen protoWireSignalMessageEncodedLen
    dsimp only [hdr, Option.map, optBytesFieldLen, optU32FieldLen]
    have : varintLen 33#64 = 1 := by decide
    omega
  ir_sep_rw [show ptsToU64 (ab 0 + 52#64) .full
      ((((ver.zeroExtend 64).truncate 32).zeroExtend 64) |||
        ((w6.truncate 32).zeroExtend 64 <<< 32)) =
      (ptsToU32 (ab 0 + 52#64) .full (ver.zeroExtend 32) ∗
        ptsToU32 (ab 0 + 56#64) .full counter) by
    rw [smNew_u32_pair_of_pack, hw6, smNew_ver_trunc32_zext64,
      show (ab 0 + 52#64) + 4#64 = ab 0 + 56#64 by bv_omega]]
  ir_alloca_split (ab 0 + 60#64), [16, 16, 16, 16, 16, 16, 8, 8]
  ir_materialize_uninit (ab 0 + 140#64), addrTail16, haddrTail16
  ir_blk wrongReceiverNew_ir_7
  rw [hw7, show BitVec.zeroExtend 64 1#32 = 1#64 from rfl,
    show BitVec.truncate 32 (BitVec.zeroExtend 64 prevCounter) = prevCounter by bv_omega]
  have hhdr_at : (ptsToU64 (ab 0 + 60#64) .full 33#64 ∗
      ptsToU64 (ab 0 + 60#64 + 8#64) .full rkPtr ∗
      ptsToU64 (ab 0 + 60#64 + 16#64) .full 33#64 ∗
      ptsToU64 (ab 0 + 60#64 + 16#64 + 8#64) .full (BitVec.ofNat 64 ct.length) ∗
      ptsToU64 (ab 0 + 60#64 + 32#64) .full ctTmpPtr ∗
      ptsToU64 (ab 0 + 60#64 + 32#64 + 8#64) .full (BitVec.ofNat 64 ct.length) ∗
      ptsToU64 (ab 0 + 60#64 + 48#64) .full (BitVec.ofNat 64 pqMsg.length) ∗
      ptsToU64 (ab 0 + 60#64 + 48#64 + 8#64) .full pqTmpPtr ∗
      ptsToU64 (ab 0 + 60#64 + 64#64) .full (BitVec.ofNat 64 pqMsg.length) ∗
      ptsToU64 (ab 0 + 60#64 + 64#64 + 8#64) .full 18446744073709551615#64 ∗
      ptsTo (ab 0 + 60#64 + 80#64) .full addrTail16 ∗
      ptsToU64 (ab 0 + 60#64 + 96#64) .full (1#64 ||| (counter.zeroExtend 64 <<< 32)) ∗
      ptsToU64 (ab 0 + 60#64 + 104#64) .full (1#64 ||| (prevCounter.zeroExtend 64 <<< 32))) ⊢
      ProtoWireSignalMessageAt (ab 0 + 60#64) .full hdr := by
    unfold ProtoWireSignalMessageAt
    refine pure_sepConj_intro_left (by bv_omega) ?_
    have h1 := smNew_pack_optSlot_some (ab 0 + 60#64) rkPtr 33 (by bv_omega) (by decide)
    have h2 := smNew_pack_optSlot_some (ab 0 + 60#64 + 0x18#64) ctTmpPtr ct.length
      (by bv_omega) (by omega)
    have h3 := smNew_pack_optSlot_some (ab 0 + 60#64 + 0x30#64) pqTmpPtr pqMsg.length
      (by bv_omega) (by omega)
    have h4 := smNew_pack_optSlot_none_bytes (ab 0 + 60#64 + 0x48#64) addrTail16
      (by bv_omega) haddrTail16
    have h5 := smNew_pack_optU32 (ab 0 + 60#64 + 0x60#64) counter (by bv_omega)
    have h6 := smNew_pack_optU32 (ab 0 + 60#64 + 0x68#64) prevCounter (by bv_omega)
    simp only [BitVec.add_assoc, BitVec.reduceAdd, vecNoneNicheWord] at h1 h2 h3 h4 h5 h6 ⊢
    sep_rw [h1, h2, h3, h4, h5, h6]; sep_perm
  ir_sep_apply hhdr_at
  ir_call (wireSignalMessageEncodedLenSpec (ab 0 + 60#64) .full hdr) with encLen1
  swap; · exact ⟨rfl, by omega⟩
  ir_pure_left henc1; subst henc1
  ir_steps
  ir_branch hov1
  · exfalso; rw [smNew_addPState_c_false wireLen (by omega)] at hov1; cases hov1
  -- B8 → B9 → B12: cap = wireLen + 9, alloc serPtr
  ir_blk wrongReceiverNew_ir_8
  ir_branch hov2
  · exfalso
    rw [smNew_subPState_add9_c_true wireLen (by omega)] at hov2; cases hov2
  ir_blk wrongReceiverNew_ir_9
  rw [show BitVec.ofNat 64 wireLen + 9#64 = BitVec.ofNat 64 cap by
    rw [show (9#64 : BitVec 64) = BitVec.ofNat 64 9 from rfl, ← BitVec.ofNat_add]]
  ir_branch hneg
  swap; · exfalso; rw [smNew_ofNat64_getLsbD63_false hcap63] at hneg; simp at hneg
  have hcap_toNat : (BitVec.ofNat 64 cap).toNat = cap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  ir_blk wrongReceiverNew_ir_12
  ir_call (wrCallees_hasCall_shim F m)
  ir_steps
  ir_call (rdlAllocSpec m.Heap m.Block
    (physAvail - mallocPhysCost 33 - mallocPhysCost ct.length -
      mallocPhysCost pqMsg.length)
    (slotsAvail - mallocSlotsCost 33 - mallocSlotsCost ct.length -
      mallocSlotsCost pqMsg.length) m.mallocStackNeed) with serPtr
  swap; · exact ⟨by rw [hcap_toNat]; omega, by rw [hcap_toNat]; omega,
    by decide, by rw [hcap_toNat]; change 1 ≤ cap; omega,
    by rw [hcap_toNat]; simpa [smNewPaD, smNewPaC, smNewPaB, hctNz, hpqNz] using hbud.paCap,
    by rw [hcap_toNat]; simpa [smNewSaD, smNewSaC, smNewSaB, hctNz, hpqNz] using hbud.saCap⟩
  simp only [hcap_toNat]
  ir_pure_left ⟨hserNe, _, _, hserBd⟩
  ir_steps
  ir_branch hserNull
  · exfalso; exact hserNe (by simpa using hserNull)
  -- B13: init VecU8CapOwn at ab 0 + 172
  ir_alloca_split (ab 0 + 172#64), [16, 8]
  have hser_sp1 := ptsToUninit_add (addr := serPtr) (m := 1) (n := cap - 1) (by omega)
  rw [show 1 + (cap - 1) = cap by omega] at hser_sp1
  ir_sep_rw [hser_sp1]
  ir_blk wrongReceiverNew_ir_13
  ir_call (wireSignalMessageEncodedLenSpec (ab 0 + 60#64) .full hdr) with encLen2
  swap; · exact ⟨rfl, by omega⟩
  ir_pure_left henc2; subst henc2
  ir_steps
  ir_branch hmax13
  · exfalso; rw [smNew_subPState_hi_false wireLen (by omega)] at hmax13; cases hmax13
  rw [smNew_versionByte_eq]
  have hv172 : (ab 0 + 172#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
  ir_sep_apply (smNew_init_vec0 (ab 0 + 172#64) serPtr cap ver hv172
    (by omega) hcap63 hserNe hserBd)
  let frameP : SepProp :=
    ProtoWireSignalMessageAt (ab 0 + 60#64) .full hdr ∗
    ptsToU32 (ab 0 + 52#64) .full (ver.zeroExtend 32) ∗
    m.Block serPtr cap ∗
    m.Heap (physAvail - mallocPhysCost 33 - mallocPhysCost ct.length -
      mallocPhysCost pqMsg.length - mallocPhysCost cap)
      (slotsAvail - mallocSlotsCost 33 - mallocSlotsCost ct.length -
      mallocSlotsCost pqMsg.length - mallocSlotsCost cap) ∗
    ptsTo pqMsgPtr dqPq pqMsg ∗ m.Block pqTmpPtr pqMsg.length ∗
    ptsTo ctPtr dqCt ct ∗ m.Block ctTmpPtr ct.length ∗
    ptsToU64 (ab 0 + 12#64) .full srkPtr ∗ m.Block rkPtr 33 ∗
    PublicKeyAt srkPtr dqSrk srk ∗
    ptsToU64 (ab 0 + 20#64) .full localIkPtr ∗
    ptsToU64 (ab 0 + 28#64) .full remoteIkPtr ∗
    ptsToU64 (ab 0 + 36#64) .full macKeyPtr ∗
    ptsToU64 (ab 0 + 36#64 + 8#64) .full 32#64 ∗
    ptsToUninit (ab 0 + 196#64) 48 ∗ ptsToUninit (ab 0 + 244#64) 8 ∗
    ptsToUninit sretPtr 120 ∗
    ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗ addrOwn ∗
    IdentityKeyAt localIkPtr dqLik localIk ∗ IdentityKeyAt remoteIkPtr dqRik remoteIk
  refine IRReaches.conseq (by dsimp only [frameP]; sep_cancel)
    (wr_b14_to_b30 F m ab sretPtr rkPtr ctTmpPtr pqTmpPtr ctPtr pqMsgPtr serPtr
      ver srk counter prevCounter ct pqMsg wireLen cap frameP _ _ hab0_bd hctNz hpqNz
      rfl hcap63 hserNe hserBd hrkBd hctTmpBd hpqTmpBd hwire_eq
      fun content hcontent_eq hclen => IRReaches.conseq (by dsimp only [frameP]; sep_cancel)
        (wr_b30_to_ret F m ab macKeyPtr srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr
          sretPtr rkPtr ctTmpPtr pqTmpPtr serPtr dqMac dqSrk dqCt dqLik dqRik dqPq
          ver macKey addrOwn serializedAddrs srk counter prevCounter ct pqMsg content
          localIk remoteIk physAvail slotsAvail cap hdr _ hab0_bd hmacNw hctNw hpqNw
          hsret120 hctNz hpqNz hctMax hpqMax hmax63 hcap63 (by omega) (by omega)
          hserNe hserBd hpqTmpNe hctTmpNe hrkNe rfl rfl hcontent_eq hbud))

end BugInjection.Proofs.Computational.Tier1a.WrongReceiverNew
