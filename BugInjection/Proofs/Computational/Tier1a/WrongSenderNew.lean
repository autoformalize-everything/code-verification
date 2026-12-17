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
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg1
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg3
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5c
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5d
public import LibsignalBinary.Proofs.Protocol.CoreCurve
public import LibsignalBinary.Proofs.Protocol.CoreKeysAddr
public import LibsignalBinary.Proofs.Protocol.DropGlue
public import BugInjection.Proofs.Computational.Tier1a.OtrEncryptMutant
public import BugInjection.Proofs.Computational.Tier1a.SessionDecode
public import BugInjection.Proofs.Computational.Tier1a.SignalMsgNewCommon
public import BugInjection.Proofs.Computational.Tier1a.WrongSenderNewDecomp
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.Lift.AbiBridge
import VerifiedLibraries.RustStd
import LibsignalBinary.Specifications.LibsignalSignalMessage

/-!
# `Historical/WrongSenderUks` `SignalMessage::new` Proof (`WrongSenderNew`)

Proves the `0-sorry` straight-line `AbiCallOk` contract for the mutated
`SignalMessage::new` (`wrongSenderNewAtom`) under `Historical/WrongSenderUks`
when `localAddrOptPtr ≠ 0 ∧ serializedAddrs = some bs36 ∧ ct.length ≠ 0 ∧
pqMsg.length ≠ 0`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedTactic false
set_option maxRecDepth 10000

namespace BugInjection.Proofs.Computational.Tier1a.WrongSenderNew

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk CodeAtomLoaded Dfrac Entails SepPersistent SepProp emp ptsTo
  ptsToU128 ptsToU32 ptsToU64 ptsToU8 ptsToUninit ptsToUninit_add ptsTo_append
  ptsTo_uninit_of_full pure_sepConj_intro_left sepExists_intro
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
open CryptoVerification.LibsignalTripleRatchetRepr (
  addrBytes kindByte serviceIdParse uuidTryParse
)
open LibsignalBinary.Generated.Protocol (
  rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13encode_varintINtNtCshlmZ2E5RoO1_5alloc3vec3VechEECsaH01afIOROt_18libsignal_protocolAtomId
  rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage11compute_macAtomId
  rNvXs3_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_13SignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtomId
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  IdentityKeyAt ProtocolAddressOwn PublicKeyAt RustVecU8Own
  SignalMessageResultOwn
)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  BoxSliceRegsOwn publicKeySerializeSpec publicKeySerializeSym
)
open LibsignalBinary.Proofs.Protocol.CoreKeysAddr (
  ServiceIdOptOwn serviceIdParseSpec serviceIdParseSym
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
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg1 (serializeProtocolAddresses)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg3 (
  computeMacPhysAfter computeMacSlotsAfter computeMacSpec
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a (
  encodeBytesField_eq_spqr encodeUint32Field_eq_spqr mallocSlotsCost_le_32
  signalMessageNewPhysNeed spqrProto_encodeVarint_length vecU8CapOwn_close_copy
  vecU8CapOwn_close_push1 vecU8CapOwn_open_copy vecU8CapOwn_open_push1
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5c (smNewStackNeed)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5d (smNewSlotsNeed)
open BugInjection.Proofs.Computational.Tier1a.OtrEncryptMutant (
  signalMessageNewCallSpecOf
)
open BugInjection.Proofs.Computational.Tier1a.WrongSenderNewDecomp (
  wrongSenderNewAtom wrongSenderNewHints wrongSenderNewIR wrongSenderNewMachCFG
  wrongSenderNew_all64 wrongSenderNew_decompiled wrongSenderNew_ir_0
  wrongSenderNew_ir_1 wrongSenderNew_ir_3 wrongSenderNew_ir_4
  wrongSenderNew_ir_5 wrongSenderNew_ir_6 wrongSenderNew_ir_7
  wrongSenderNew_ir_8 wrongSenderNew_ir_9 wrongSenderNew_ir_12
  wrongSenderNew_ir_13 wrongSenderNew_ir_14 wrongSenderNew_ir_17
  wrongSenderNew_ir_18 wrongSenderNew_ir_19 wrongSenderNew_ir_20
  wrongSenderNew_ir_21 wrongSenderNew_ir_22 wrongSenderNew_ir_23
  wrongSenderNew_ir_24 wrongSenderNew_ir_25 wrongSenderNew_ir_26
  wrongSenderNew_ir_27 wrongSenderNew_ir_28 wrongSenderNew_ir_29
  wrongSenderNew_ir_30 wrongSenderNew_ir_31 wrongSenderNew_ir_32
  wrongSenderNew_ir_33 wrongSenderNew_ir_34 wrongSenderNew_ir_35
  wrongSenderNew_ir_36 wrongSenderNew_ir_37 wrongSenderNew_ir_38
  wrongSenderNew_ir_39 wrongSenderNew_ir_41 wrongSenderNew_ir_42
  wrongSenderNew_ir_43 wrongSenderNew_ir_45 wrongSenderNew_ir_46
  wrongSenderNew_ir_47 wrongSenderNew_ir_48 wrongSenderNew_ir_49
  wrongSenderNew_ir_62 wrongSenderNew_ir_63 wrongSenderNew_ir_64
  wrongSenderNew_ir_65 wrongSenderNew_ir_66 wrongSenderNew_ir_67
  wrongSenderNew_ir_68
)
open VDec.IR (CalleeEnv IRReaches Val)
open VDec.Lift (
  abiCallSpec abiCallSpecSret calleeAbiEnvTail_ofList calleeEntryOkTail_data
  calleeEntryOk_abi calleeEntryOk_abi_atom calleeEntryOk_abi_sret
  calleeEnvOfList
)

local macro "ir_blk" b:term : tactic => `(tactic| (
  refine IRReaches.step rfl ?_
  dsimp only [VDec.IR.wpBlock, $b:term]
  ir_steps))

/-- Mutated `SignalMessage::new` model under `Historical/WrongSenderUks`:
keeps only the 18-byte recipient address (`serializedAddrs.map (·.drop 18)`). -/
def wrongSenderSmNew (F : ShaCompress)
    (ver : BitVec 8) (macKey : BitVec 256)
    (serializedAddrs : Option (List (BitVec 8))) (srk : PublicKey)
    (counter prevCounter : BitVec 32) (ct : List (BitVec 8))
    (localIk remoteIk : IdentityKey) (pqMsg : List (BitVec 8)) :
    SignalMessage × Option (List (BitVec 8)) :=
  let recipOnly := serializedAddrs.map (·.drop 18)
  (SignalMessage.new F protoSignalCodec ver macKey recipOnly srk counter
    prevCounter ct localIk remoteIk pqMsg, recipOnly)

/-! ## 1. Callee Environment -/

private def wsCallees {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (m : MallocngIface onExit pl) : CalleeEnv :=
  calleeEnvOfList pl wrongSenderNewMachCFG.symSigs [
    fun s => ∃ pa sa,
      s = abiCallSpec 2 1 (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed),
    fun s => ∃ ptr size pa sa,
      s = abiCallSpec 3 0
        (freeBlockNoRefundSpec m.Heap m.Block ptr size pa sa m.freeStackNeed),
    fun _ => False,
    fun s => s = abiCallSpec 0 0 rustNoAllocShimSpec,
    fun s => ∃ pkPtr dq pk pa sa,
      s = abiCallSpec 1 2 (publicKeySerializeSpec m pkPtr dq pk pa sa),
    fun s => ∃ sretPtr strPtr dqStr str,
      s = abiCallSpecSret 2 0 (serviceIdParseSpec sretPtr strPtr dqStr str),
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

private theorem wsCallees_hasCall_shim {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (F : ShaCompress) (m : MallocngIface onExit pl) :
    (wsCallees F m).hasCall 3 (abiCallSpec 0 0 rustNoAllocShimSpec) := rfl

private theorem ws_callees_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (m : MallocngIface onExit pl)
    (hnoVen : ∀ off, pl.veneerAt wrongSenderNewAtom.id off = none)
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
    (hsidParse : ∀ sretPtr strPtr dqStr str,
      AbiCallOk onExit (pl.symAddr serviceIdParseSym) ctx
        (serviceIdParseSpec sretPtr strPtr dqStr str))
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
    VDec.Lift.CalleeAbiEnvTail onExit wrongSenderNewAtom pl ctx
      (smNewStackNeed m - 400) (400 + (smNewStackNeed m - 400))
      wrongSenderNewMachCFG.symSigs (wsCallees F m)
      wrongSenderNewMachCFG.sretSyms := by
  obtain ⟨hleTail, halloc_stk, hfree_stk, hsid_stk, _, hmac_stk, hpk_stk, h64_stk⟩ :=
    smNew_stackNeed_bounds m 400 (by decide)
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
    exact (calleeEntryOk_abi_sret rfl (fun r _ _ _ => hnoVen r.offset)
      fun _ ⟨sretPtr, strPtr, dqStr, str, hs⟩ => ⟨_, hs,
        ⟨fun _ => rfl, fun _ _ => rfl⟩, hsid_stk,
        hsidParse sretPtr strPtr dqStr str⟩).toTail hleTail
  | 6 =>
    cases h
    exact (calleeEntryOk_abi rfl (fun r _ _ _ => hnoVen r.offset)
      fun _ ⟨dq, srcBs, hs⟩ => ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩,
        by dsimp [memcpyUninitSpec]; omega, hmemcpy dq srcBs⟩).toTail hleTail
  | 7 =>
    cases h
    exact (calleeEntryOk_abi_atom rfl (fun r _ _ _ => hnoVen r.offset)
      fun _ ⟨val, vecPtr, bufPtr, cap, bs, hs⟩ => ⟨_, hs,
        ⟨fun _ => rfl, fun _ _ => rfl⟩,
        by dsimp [prostEncodeVarintCapSpec]; omega,
        hencVar val vecPtr bufPtr cap bs⟩).toTail hleTail
  | 8 => cases h; exact calleeEntryOkTail_data
  | 9 =>
    cases h
    exact (calleeEntryOk_abi_atom rfl (fun r _ _ _ => hnoVen r.offset)
      fun _ ⟨sretPtr, sIkPtr, rIkPtr, mkPtr, msgPtr, dqS, dqR, dqK, dqM,
          sIk, rIk, mk, msg, pa, sa, hs⟩ => ⟨_, hs,
        ⟨fun _ => rfl, fun _ _ => rfl⟩, hmac_stk,
        hmacOk sretPtr sIkPtr rIkPtr mkPtr msgPtr dqS dqR dqK dqM sIk rIk mk
          msg pa sa⟩).toTail hleTail
  | 10 =>
    cases h
    exact (calleeEntryOk_abi_atom rfl (fun r _ _ _ => hnoVen r.offset)
      fun _ ⟨ptr, dq, hdr, hs⟩ => ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩,
        by dsimp [wireSignalMessageEncodedLenSpec]; omega,
        hencLen ptr dq hdr⟩).toTail hleTail

/-! ## 2. Main `WrongSenderUks` `SignalMessage::new` Theorem (`0-sorry`) -/

attribute [local irreducible]
  wrongSenderSmNew serializeContent protoSignalCodec signalMessageNewPhysNeed
  PublicKey.serialize versionByte encodeVarint
  computeMac keyToBytes32 encodeBytesField encodeUint32Field

private theorem ws_b41_to_ret {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (m : MallocngIface onExit pl)
    (ab : VDec.IR.AllocaId → BitVec 64)
    (macKeyPtr srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr
      addrBufPtr rkPtr ctTmpPtr pqTmpPtr serPtr : BitVec 64)
    (dqMac dqSrk dqCt dqLik dqRik dqPq : Dfrac)
    (ver : BitVec 8) (macKey : BitVec 256) (addrOwn : SepProp)
    (serializedAddrs : Option (List (BitVec 8))) (recip18 : List (BitVec 8))
    (srk : PublicKey) (counter prevCounter : BitVec 32)
    (ct pqMsg content : List (BitVec 8)) (localIk remoteIk : IdentityKey)
    (physAvail slotsAvail cap : Nat) (hdr : ProtoWireSignalMessageHdr)
    (post : List Val → SepProp)
    (hab0_bd : (ab 0).toNat + 300 ≤ 2 ^ 64)
    (hmacNw : macKeyPtr.toNat + 32 ≤ 2 ^ 64)
    (hctNw : ctPtr.toNat + ct.length ≤ 2 ^ 64)
    (hpqNw : pqMsgPtr.toNat + pqMsg.length ≤ 2 ^ 64)
    (hsret120 : sretPtr.toNat + 120 ≤ 2 ^ 64)
    (hctNz : ct.length ≠ 0) (hpqNz : pqMsg.length ≠ 0)
    (hctMax : ct.length ≤ MAX_MALLOC_REQ) (hpqMax : pqMsg.length ≤ MAX_MALLOC_REQ)
    (hmax63 : MAX_MALLOC_REQ < 2 ^ 58)
    (hcap63 : cap < 2 ^ 63) (hcapEq : cap = content.length + 8)
    (hcontent58 : content.length < 2 ^ 58)
    (habNe : addrBufPtr ≠ 0#64) (habBd : addrBufPtr.toNat + 18 ≤ 2 ^ 64)
    (hrecip18_len : recip18.length = 18)
    (hdrop18 : Option.map (fun x => List.drop 18 x) serializedAddrs = some recip18)
    (hserNe : serPtr ≠ 0#64) (hserBd : serPtr.toNat + cap ≤ 2 ^ 64)
    (hpqTmpNe : pqTmpPtr ≠ 0#64) (hctTmpNe : ctTmpPtr ≠ 0#64)
    (hrkNe : rkPtr ≠ 0#64)
    (hhdrC : hdr.counter = some counter) (hhdrPC : hdr.previousCounter = some prevCounter)
    (hcontent_eq : content = serializeContent protoSignalCodec ver srk counter
      prevCounter ct pqMsg (some recip18))
    (hbud : SmNewBudgets ct.length pqMsg.length cap physAvail slotsAvail
      (mallocPhysCost 18) (mallocSlotsCost 18)) :
    let smPair := wrongSenderSmNew F ver macKey serializedAddrs srk counter
      prevCounter ct localIk remoteIk pqMsg
    let paEnc := physAvail - mallocPhysCost 18 - mallocPhysCost 33 -
      mallocPhysCost ct.length - mallocPhysCost pqMsg.length - mallocPhysCost cap
    let saEnc := slotsAvail - mallocSlotsCost 18 - mallocSlotsCost 33 -
      mallocSlotsCost ct.length - mallocSlotsCost pqMsg.length - mallocSlotsCost cap
    IRReaches wrongSenderNewIR (wsCallees F m) ab post 41
      [.i64 serPtr, .i64 (BitVec.ofNat 64 content.length), .i64 sretPtr, .i64 33#64,
       .i64 (BitVec.ofNat 64 ct.length), .i64 ctTmpPtr,
       .i64 (BitVec.ofNat 64 pqMsg.length), .i64 pqTmpPtr]
      (ptsTo serPtr .full content ∗ ptsTo addrBufPtr .full recip18 ∗
        ptsToU64 (ab 0 + 212#64 + 16#64) .full (BitVec.ofNat 64 content.length) ∗
        ptsToU64 (ab 0 + 212#64 + 8#64) .full serPtr ∗
        ptsToU64 (ab 0 + 12#64) .full addrBufPtr ∗
        ptsToU64 (ab 0 + 212#64) .full (BitVec.ofNat 64 cap) ∗
        ptsToUninit (serPtr + BitVec.ofNat 64 content.length) (cap - content.length) ∗
        ptsTo pqTmpPtr .full pqMsg ∗
        ptsToU64 (ab 0 + 84#64) .full (BitVec.ofNat 64 pqMsg.length) ∗
        ptsTo ctTmpPtr .full ct ∗
        ptsToU32 (ab 0) .full (BitVec.truncate 32 (BitVec.zeroExtend 64 prevCounter)) ∗
        ptsToU32 (ab 0 + 60#64) .full counter ∗ ptsTo rkPtr .full srk.serialize ∗
        ptsToU64 (ab 0 + 92#64) .full rkPtr ∗ ptsToU64 (ab 0 + 20#64) .full 18#64 ∗
        ProtoWireSignalMessageAt (ab 0 + 100#64) .full hdr ∗
        ptsToU32 (ab 0 + 64#64) .full (ver.zeroExtend 32) ∗
        m.Block serPtr cap ∗ m.Heap paEnc saEnc ∗
        ptsTo pqMsgPtr dqPq pqMsg ∗ ptsToU64 (ab 0 + 68#64) .full pqMsgPtr ∗
        m.Block pqTmpPtr pqMsg.length ∗ ptsTo ctPtr dqCt ct ∗
        ptsToU64 (ab 0 + 76#64) .full ctPtr ∗ m.Block ctTmpPtr ct.length ∗
        m.Block rkPtr 33 ∗ PublicKeyAt srkPtr dqSrk srk ∗
        ptsToU64 (ab 0 + 4#64) .full srkPtr ∗ ptsToU64 (ab 0 + 28#64) .full 32#64 ∗
        ptsToUninit (ab 0 + 236#64) 48 ∗ ptsToUninit (ab 0 + 284#64) 16 ∗
        addrOwn ∗ m.Block addrBufPtr 18 ∗
        ptsToU64 (ab 0 + 36#64) .full localIkPtr ∗
        ptsToU64 (ab 0 + 36#64 + 8#64) .full remoteIkPtr ∗
        ptsToU64 (ab 0 + 52#64) .full macKeyPtr ∗ ptsToUninit sretPtr 120 ∗
        ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗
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
  have hct_toNat : (BitVec.ofNat 64 ct.length).toNat = ct.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hpq_toNat : (BitVec.ofNat 64 pqMsg.length).toNat = pqMsg.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  -- B41: call compute_mac on content
  ir_blk wrongSenderNew_ir_41
  ir_call (computeMacSpec F m (ab 0 + 236#64) localIkPtr remoteIkPtr macKeyPtr
    serPtr dqLik dqRik dqMac .full localIk remoteIk macKey content paEnc saEnc)
    with _cm
  swap; · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by bv_omega, hmacNw,
    by bv_omega, by omega,
    by have h := hbud.paMac; simp only [smNewPaD, smNewPaC, smNewPaB, hctNz, hpqNz, ↓reduceIte] at h; dsimp only [paEnc]; clear * - h; omega,
    by have h := hbud.saMac; simp only [smNewSaD, smNewSaC, smNewSaB, hctNz, hpqNz, ↓reduceIte] at h; dsimp only [saEnc]; clear * - h; omega⟩
  have hml := computeMac_length F localIk remoteIk macKey content
  ir_sep_rw [smNew_ptsToU64_of_len8 (ab 0 + 236#64 + 8#64) _ hml]
  ir_steps
  ir_branch hmacErr
  · exfalso; revert hmacErr; decide
  -- B42 → B43: store 8B MAC
  ir_blk wrongSenderNew_ir_42
  ir_branch hgrow42
  · exfalso
    rw [smNew_sub_ge_check cap content.length 7 hcap63 (by decide) (by omega)] at hgrow42
    simp at hgrow42
  ir_sep_rw [show ptsToUninit (serPtr + BitVec.ofNat 64 content.length)
      (cap - content.length) =
    ptsToUninit (serPtr + BitVec.ofNat 64 content.length) 8 by
    rw [show cap - content.length = 8 by omega]]
  ir_blk wrongSenderNew_ir_43
  rw [show BitVec.ofNat 64 content.length + 8#64 = BitVec.ofNat 64 cap by
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by omega)]
  ir_branch hre43
  swap; · exfalso; simp at hre43
  ir_sep_rw [show (ptsTo serPtr .full content ∗
      ptsToU64 (serPtr + BitVec.ofNat 64 content.length) .full
        (word64OfBytesLE (computeMac F localIk remoteIk macKey content) 0)) =
      ptsTo serPtr .full (content ++ computeMac F localIk remoteIk macKey content) by
    rw [← smNew_ptsToU64_of_len8 _ _ hml,
      ← ptsTo_append (by rw [hml]; change content.length + 8 ≤ 2 ^ 64; omega)]]
  -- B45 → B47: clone ctOutPtr
  ir_blk wrongSenderNew_ir_45
  ir_branch hctz45
  · exfalso; rw [smNew_ofNat_ne_zero ct.length (by omega) hctNz] at hctz45; cases hctz45
  ir_blk wrongSenderNew_ir_46
  ir_call (wsCallees_hasCall_shim F m)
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
  ir_blk wrongSenderNew_ir_47
  ir_sep_rw [show ptsToUninit ctOutPtr ct.length =
    ptsToUninit ctOutPtr (BitVec.ofNat 64 ct.length).toNat by rw [hct_toNat]]
  ir_call (memcpyUninitSpec dqCt ct) with _mcOutCt
  ir_pure_left _
  ir_steps
  ir_branch hpqz47
  · exfalso; rw [smNew_ofNat_ne_zero pqMsg.length (by omega) hpqNz] at hpqz47; cases hpqz47
  -- B48 → B49: clone pqOutPtr
  ir_blk wrongSenderNew_ir_48
  ir_call (wsCallees_hasCall_shim F m)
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
  ir_blk wrongSenderNew_ir_49
  ir_sep_rw [show ptsToUninit pqOutPtr pqMsg.length =
    ptsToUninit pqOutPtr (BitVec.ofNat 64 pqMsg.length).toNat by rw [hpq_toNat]]
  ir_call (memcpyUninitSpec dqPq pqMsg) with _mcOutPq
  ir_pure_left _
  ir_steps
  -- B62: write SignalMessageResultOwn to sretPtr
  ir_alloca_split sretPtr, [8, 8, 8, 8, 8, 8, 8, 16, 16, 8, 8, 8, 1, 7]
  ir_materialize_uninit (sretPtr + 113#64), pad7, hpad7
  have hsrk32 : srk.bytes.toList.length = 32 := srk.bytes.toList_length
  ir_sep_rw [show PublicKeyAt srkPtr dqSrk srk =
    (⌜srkPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo srkPtr dqSrk srk.bytes.toList) from rfl]
  ir_pure_left hsrkBd
  ir_sep_rw [smNew_ptsTo_split32_2Q srkPtr dqSrk srk.bytes.toList hsrk32]
  ir_blk wrongSenderNew_ir_62
  have hcsel18 : (if ConditionHolds CondCode.EQ
      (AtomSep.addPState (18 : BitVec 64) 1#64) = true
      then 0#64 else addrBufPtr) = addrBufPtr := by
    have : ConditionHolds CondCode.EQ (AtomSep.addPState (18 : BitVec 64) 1#64) = false := by
      decide
    rw [this]; rfl
  rw [smNew_ver_trunc8_zext32,
    show BitVec.truncate 32 (BitVec.zeroExtend 64 prevCounter) = prevCounter by bv_omega,
    hcsel18, show BitVec.zeroExtend 64 18#32 = 18#64 from rfl]
  ir_branch hrk33
  · exfalso; revert hrk33; decide
  ir_sep_rw [← smNew_ptsTo_split32_2Q srkPtr dqSrk srk.bytes.toList hsrk32]
  ir_sep_rw [show (ptsToU128 (sretPtr + 56#64) .full (word128OfBytesLE srk.bytes.toList 0) ∗
      ptsToU128 (sretPtr + 72#64) .full (word128OfBytesLE srk.bytes.toList 16)) =
      ptsTo (sretPtr + 56#64) .full srk.bytes.toList by
    rw [smNew_ptsTo_split32_2Q (sretPtr + 56#64) .full srk.bytes.toList hsrk32,
      BitVec.add_assoc]; rfl]
  have hsm_eq : smPair = (
      { messageVersion := ver, senderRatchetKey := srk, counter := counter,
        previousCounter := prevCounter, ciphertext := ct, pqRatchet := pqMsg,
        addresses := some recip18,
        serialized := content ++ computeMac F localIk remoteIk macKey content },
      some recip18) := by
    dsimp only [smPair]; unfold wrongSenderSmNew SignalMessage.new
    rw [hdrop18]; dsimp only; rw [← hcontent_eq]
  have hsm_own := smNew_pack_resultOwn m.Block sretPtr ver srk counter prevCounter
    ct pqMsg content (computeMac F localIk remoteIk macKey content)
    (some recip18) 18 pqOutPtr ctOutPtr serPtr addrBufPtr 18#64 pad7 hsret120
    hpad7 (by omega) (by omega) (by omega) hml (fun h => absurd h hctNz)
    (fun _ => ⟨hctOutNe, hctOutBd⟩) (fun h => absurd h hpqNz)
    (fun _ => ⟨hpqOutNe, hpqOutBd⟩) hserNe (by omega) (fun h => by cases h)
    (fun ab_ h => by cases h; exact ⟨by decide, by decide, habNe, habBd, hrecip18_len, rfl⟩)
  simp only [hpqNz, hctNz, ↓reduceIte, smNewOptAddrBufOwn] at hsm_own
  rw [← hsm_eq, ← hcapEq] at hsm_own
  ir_sep_apply hsm_own
  ir_sep_apply (show ptsTo srkPtr dqSrk srk.bytes.toList ⊢ PublicKeyAt srkPtr dqSrk srk from
    pure_sepConj_intro_left hsrkBd Entails.rfl)
  -- B63: free rkPtr
  ir_blk wrongSenderNew_ir_63
  ir_sep_apply (show ptsTo rkPtr .full srk.serialize ⊢ |==> ptsToUninit rkPtr 33 by
    rw [show (33 : Nat) = srk.serialize.length by simp [PublicKey.serialize]]
    exact ptsTo_uninit_of_full _ _)
  let paFin := paMac - mallocPhysCost ct.length - mallocPhysCost pqMsg.length
  let saFin := saMac - mallocSlotsCost ct.length - mallocSlotsCost pqMsg.length
  ir_call (freeBlockNoRefundSpec m.Heap m.Block rkPtr 33 paFin saFin m.freeStackNeed)
  ir_steps
  -- B64 → B65: free ctTmpPtr
  ir_blk wrongSenderNew_ir_64
  ir_branch hctz64
  · exfalso; rw [smNew_ofNat_ne_zero ct.length (by omega) hctNz] at hctz64; cases hctz64
  ir_blk wrongSenderNew_ir_65
  ir_sep_apply (ptsTo_uninit_of_full ctTmpPtr ct)
  ir_call (freeBlockNoRefundSpec m.Heap m.Block ctTmpPtr ct.length paFin saFin m.freeStackNeed)
  ir_steps
  -- B66 → B68: reclaim ab 0 and tailCall dealloc(pqTmpPtr)
  ir_blk wrongSenderNew_ir_66
  ir_branch hpq66
  · exfalso; rw [smNew_add_one_z_false pqMsg.length (by omega)] at hpq66; cases hpq66
  ir_sep_apply (smNew_protoWire_uninit (ab 0 + 100#64) hdr counter prevCounter hhdrC hhdrPC)
  ir_alloca_reclaim (ab 0), 300
  ir_blk wrongSenderNew_ir_67
  ir_sep_apply (ptsTo_uninit_of_full pqTmpPtr pqMsg)
  ir_blk wrongSenderNew_ir_68
  dsimp only [VDec.IR.wpTerm, VDec.IR.envGetList, VDec.IR.envGet, List.getD,
    wrongSenderNewIR, VDec.IR.allocasUninit]
  rw [show BitVec.zeroExtend 64 1#32 = 1#64 from rfl]
  refine smNew_tail_dealloc_ok (callees := wsCallees F m) (symId := 1)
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

private theorem ws_b19_to_b41 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (m : MallocngIface onExit pl)
    (ab : VDec.IR.AllocaId → BitVec 64)
    (sretPtr addrBufPtr rkPtr ctTmpPtr pqTmpPtr serPtr : BitVec 64)
    (ver : BitVec 8) (srk : PublicKey) (counter prevCounter : BitVec 32)
    (ct pqMsg recip18 : List (BitVec 8)) (wireLen cap : Nat)
    (frameP : SepProp) (post tailPost : List Val → SepProp)
    (hab0_bd : (ab 0).toNat + 300 ≤ 2 ^ 64)
    (hctNz : ct.length ≠ 0) (hpqNz : pqMsg.length ≠ 0)
    (hrecip18_len : recip18.length = 18)
    (hcapEq : cap = wireLen + 9) (hcap63 : cap < 2 ^ 63)
    (hserNe : serPtr ≠ 0#64) (hserBd : serPtr.toNat + cap ≤ 2 ^ 64)
    (hrkBd : rkPtr.toNat + 33 ≤ 2 ^ 64)
    (hctTmpBd : ctTmpPtr.toNat + ct.length ≤ 2 ^ 64)
    (hpqTmpBd : pqTmpPtr.toNat + pqMsg.length ≤ 2 ^ 64)
    (hwire_eq : wireLen = 35 + (1 + varintLen (counter.zeroExtend 64)) +
      (1 + varintLen (prevCounter.zeroExtend 64)) +
      (1 + varintLen (BitVec.ofNat 64 ct.length) + ct.length) +
      (1 + varintLen (BitVec.ofNat 64 pqMsg.length) + pqMsg.length) + 20)
    (hcont : ∀ content : List (BitVec 8),
      content = serializeContent protoSignalCodec ver srk counter prevCounter ct pqMsg (some recip18) →
      content.length = 1 + wireLen →
      IRReaches wrongSenderNewIR (wsCallees F m) ab post 41
        [.i64 serPtr, .i64 (BitVec.ofNat 64 content.length), .i64 sretPtr, .i64 33#64,
         .i64 (BitVec.ofNat 64 ct.length), .i64 ctTmpPtr,
         .i64 (BitVec.ofNat 64 pqMsg.length), .i64 pqTmpPtr]
        (ptsTo serPtr .full content ∗ ptsTo addrBufPtr .full recip18 ∗
          ptsToU64 (ab 0 + 212#64 + 16#64) .full (BitVec.ofNat 64 content.length) ∗
          ptsToU64 (ab 0 + 212#64 + 8#64) .full serPtr ∗
          ptsToU64 (ab 0 + 12#64) .full addrBufPtr ∗
          ptsToU64 (ab 0 + 212#64) .full (BitVec.ofNat 64 cap) ∗
          ptsToUninit (serPtr + BitVec.ofNat 64 content.length) (cap - content.length) ∗
          ptsTo pqTmpPtr .full pqMsg ∗
          ptsToU64 (ab 0 + 84#64) .full (BitVec.ofNat 64 pqMsg.length) ∗
          ptsTo ctTmpPtr .full ct ∗
          ptsToU32 (ab 0) .full (BitVec.truncate 32 (BitVec.zeroExtend 64 prevCounter)) ∗
          ptsToU32 (ab 0 + 60#64) .full counter ∗ ptsTo rkPtr .full srk.serialize ∗
          ptsToU64 (ab 0 + 92#64) .full rkPtr ∗ ptsToU64 (ab 0 + 20#64) .full 18#64 ∗
          frameP)
        (tailPost := tailPost)) :
    IRReaches wrongSenderNewIR (wsCallees F m) ab post 19
      [.i64 (BitVec.ofNat 64 cap), .i64 serPtr, .i64 33#64, .i64 addrBufPtr,
       .i64 (BitVec.ofNat 64 ct.length), .i64 ctTmpPtr,
       .i64 (BitVec.ofNat 64 pqMsg.length), .i64 sretPtr, .i64 pqTmpPtr]
      (VecU8CapOwn (ab 0 + 212#64) serPtr cap [versionByte ver] ∗
        ptsToU32 (ab 0) .full (BitVec.truncate 32 (BitVec.zeroExtend 64 prevCounter)) ∗
        ptsToU64 (ab 0 + 20#64) .full 18#64 ∗
        ptsToU64 (ab 0 + 84#64) .full (BitVec.ofNat 64 pqMsg.length) ∗
        ptsToU32 (ab 0 + 60#64) .full counter ∗ ptsToU64 (ab 0 + 92#64) .full rkPtr ∗
        ptsTo pqTmpPtr .full pqMsg ∗ ptsTo ctTmpPtr .full ct ∗
        ptsTo rkPtr .full srk.serialize ∗ ptsTo addrBufPtr .full recip18 ∗
        ptsToUninit (ab 0 + 12#64) 8 ∗ frameP)
      (tailPost := tailPost) := by
  have h33 : srk.serialize.length = 33 := smNew_pkSer_len srk
  have hpqEmpty : pqMsg.isEmpty = false := by
    cases pqMsg with | nil => exact absurd rfl hpqNz | cons _ _ => rfl
  have hct_toNat : (BitVec.ofNat 64 ct.length).toNat = ct.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hpq_toNat : (BitVec.ofNat 64 pqMsg.length).toNat = pqMsg.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hv212 : (ab 0 + 212#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
  have hcapPos : 0 < cap := by omega
  have hvc := spqrProto_encodeVarint_length (counter.zeroExtend 64)
  have hvpc := spqrProto_encodeVarint_length (prevCounter.zeroExtend 64)
  have hvct := spqrProto_encodeVarint_length (BitVec.ofNat 64 ct.length)
  have hvpq := spqrProto_encodeVarint_length (BitVec.ofNat 64 pqMsg.length)
  -- B19 → B23: field 1 ratchetKey
  ir_blk wrongSenderNew_ir_19
  ir_branch hb19
  · exfalso; rw [smNew_sub_ne_zero cap 1 hcap63 (by omega)] at hb19; cases hb19
  ir_blk wrongSenderNew_ir_20
  have hbs0 : [versionByte ver].length = 1 := rfl
  ir_sep_apply (vecU8CapOwn_open_push1 (ab 0 + 212#64) serPtr cap [versionByte ver] (by omega))
  ir_pure_left _
  ir_blk wrongSenderNew_ir_21
  ir_sep_apply (vecU8CapOwn_close_push1 (ab 0 + 212#64) serPtr cap
    [versionByte ver] 0x0a#8 hv212 (by omega) hcap63 hserNe hserBd)
  ir_call (prostEncodeVarintCapSpec 33#64 (ab 0 + 212#64) serPtr cap
    ([versionByte ver] ++ [0x0a#8])) with _ev1
  swap; · exact ⟨rfl, rfl, by simp [smNew_encVar33_len]; omega⟩
  set bs1a := [versionByte ver] ++ [0x0a#8] ++ encodeVarint 33#64
  have hbs1a_len : bs1a.length = 3 := by simp [bs1a, smNew_encVar33_len]
  ir_sep_apply (vecU8CapOwn_open_copy (ab 0 + 212#64) serPtr cap 33 bs1a (by omega))
  ir_pure_left _
  ir_steps
  ir_branch hgrow21
  · exfalso
    rw [smNew_append_bytes_check cap bs1a.length 33 hcap63 (by omega)] at hgrow21
    cases hgrow21
  ir_blk wrongSenderNew_ir_22
  ir_branch h33z
  · exfalso; revert h33z; decide
  ir_blk wrongSenderNew_ir_23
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
  ir_sep_apply (vecU8CapOwn_close_copy (ab 0 + 212#64) serPtr cap bs1a srk.serialize
    hv212 (by omega) hcapPos hcap63 hserNe hserBd)
  have hbs1_sum : bs1a.length + srk.serialize.length = bs1.length := (List.length_append ..).symm
  rw [hbs1_sum]
  have hbs1_eq : bs1 = [versionByte ver] ++ encodeBytesField 1 srk.serialize := by
    dsimp only [bs1, bs1a]
    rw [encodeBytesField_eq_spqr (tag := 1) (tagByte := 0x0a#8) (by decide), h33]
    simp only [List.append_assoc]
  -- B24 → B25: field 2 counter
  ir_blk wrongSenderNew_ir_24
  ir_branch hb24
  · exfalso; rw [smNew_sub_ne_zero cap bs1.length hcap63 (by omega)] at hb24; cases hb24
  ir_sep_apply (vecU8CapOwn_open_push1 (ab 0 + 212#64) serPtr cap bs1 (by omega))
  ir_pure_left _
  ir_blk wrongSenderNew_ir_25
  rw [show BitVec.ofNat 64 bs1.length + 1#64 = BitVec.ofNat 64 (bs1.length + 1) by bv_omega]
  ir_sep_apply (vecU8CapOwn_close_push1 (ab 0 + 212#64) serPtr cap bs1 0x10#8
    hv212 (by omega) hcap63 hserNe hserBd)
  ir_call (prostEncodeVarintCapSpec (counter.zeroExtend 64) (ab 0 + 212#64)
    serPtr cap (bs1 ++ [0x10#8])) with _ev2
  swap; · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton, hvc]; omega⟩
  set bs2 := bs1 ++ [0x10#8] ++ encodeVarint (counter.zeroExtend 64)
  have hbs2_len : bs2.length = 37 + varintLen (counter.zeroExtend 64) := by
    simp only [bs2, List.length_append, List.length_singleton, hbs1_len, hvc]
  have hbs2_eq : bs2 = bs1 ++ encodeUint32Field 2 counter := by
    dsimp only [bs2]
    rw [encodeUint32Field_eq_spqr (tag := 2) (tagByte := 0x10#8) (by decide)]
    simp only [List.append_assoc]
  ir_sep_apply (vecU8CapOwn_open_push1 (ab 0 + 212#64) serPtr cap bs2 (by omega))
  ir_pure_left _
  ir_steps
  ir_branch hb25
  · exfalso; rw [smNew_sub_ne_zero cap bs2.length hcap63 (by omega)] at hb25; cases hb25
  -- B26: field 3 prevCounter
  ir_blk wrongSenderNew_ir_26
  rw [show BitVec.ofNat 64 bs2.length + 1#64 = BitVec.ofNat 64 (bs2.length + 1) by bv_omega]
  ir_sep_apply (vecU8CapOwn_close_push1 (ab 0 + 212#64) serPtr cap bs2 0x18#8
    hv212 (by omega) hcap63 hserNe hserBd)
  ir_call (prostEncodeVarintCapSpec (prevCounter.zeroExtend 64) (ab 0 + 212#64)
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
  ir_sep_apply (vecU8CapOwn_open_push1 (ab 0 + 212#64) serPtr cap bs3 (by omega))
  ir_pure_left _
  ir_steps
  ir_branch hb26
  · exfalso; rw [smNew_sub_ne_zero cap bs3.length hcap63 (by omega)] at hb26; cases hb26
  -- B27 → B29: field 4 ciphertext
  ir_blk wrongSenderNew_ir_27
  rw [show BitVec.ofNat 64 bs3.length + 1#64 = BitVec.ofNat 64 (bs3.length + 1) by bv_omega]
  ir_sep_apply (vecU8CapOwn_close_push1 (ab 0 + 212#64) serPtr cap bs3 0x22#8
    hv212 (by omega) hcap63 hserNe hserBd)
  ir_call (prostEncodeVarintCapSpec (BitVec.ofNat 64 ct.length) (ab 0 + 212#64)
    serPtr cap (bs3 ++ [0x22#8])) with _ev4
  swap; · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton, hvct]; omega⟩
  set bs4a := bs3 ++ [0x22#8] ++ encodeVarint (BitVec.ofNat 64 ct.length)
  have hbs4a_len : bs4a.length = 39 + varintLen (counter.zeroExtend 64) +
      varintLen (prevCounter.zeroExtend 64) + varintLen (BitVec.ofNat 64 ct.length) := by
    simp only [bs4a, List.length_append, List.length_singleton, hbs3_len, hvct]; omega
  ir_sep_apply (vecU8CapOwn_open_copy (ab 0 + 212#64) serPtr cap ct.length bs4a (by omega))
  ir_pure_left _
  ir_steps
  ir_branch hgrow27
  · exfalso
    rw [smNew_append_bytes_check cap bs4a.length ct.length hcap63 (by omega)] at hgrow27
    cases hgrow27
  ir_blk wrongSenderNew_ir_28
  ir_branch hctz28
  · exfalso; rw [smNew_ofNat_ne_zero ct.length (by omega) hctNz] at hctz28; cases hctz28
  ir_blk wrongSenderNew_ir_29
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
  ir_sep_apply (vecU8CapOwn_close_copy (ab 0 + 212#64) serPtr cap bs4a ct
    hv212 (by omega) hcapPos hcap63 hserNe hserBd)
  rw [hbs4_len.symm]
  have hbs4_eq : bs4 = bs3 ++ encodeBytesField 4 ct := by
    dsimp only [bs4, bs4a]
    rw [encodeBytesField_eq_spqr (tag := 4) (tagByte := 0x22#8) (by decide)]
    simp only [List.append_assoc]
  -- B30 → B34: field 5 pqRatchet
  ir_blk wrongSenderNew_ir_30
  ir_branch hpqNone30
  · exfalso; rw [smNew_add_one_z_false pqMsg.length (by omega)] at hpqNone30; cases hpqNone30
  ir_sep_apply (vecU8CapOwn_open_push1 (ab 0 + 212#64) serPtr cap bs4 (by omega))
  ir_pure_left _
  ir_blk wrongSenderNew_ir_31
  ir_branch hb31
  · exfalso; rw [smNew_sub_ne_zero cap bs4.length hcap63 (by omega)] at hb31; cases hb31
  ir_blk wrongSenderNew_ir_32
  rw [show BitVec.ofNat 64 bs4.length + 1#64 = BitVec.ofNat 64 (bs4.length + 1) by bv_omega]
  ir_sep_apply (vecU8CapOwn_close_push1 (ab 0 + 212#64) serPtr cap bs4 0x2a#8
    hv212 (by omega) hcap63 hserNe hserBd)
  ir_call (prostEncodeVarintCapSpec (BitVec.ofNat 64 pqMsg.length)
    (ab 0 + 212#64) serPtr cap (bs4 ++ [0x2a#8])) with _ev5
  swap; · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton, hvpq]; omega⟩
  set bs5a := bs4 ++ [0x2a#8] ++ encodeVarint (BitVec.ofNat 64 pqMsg.length)
  have hbs5a_len : bs5a.length + pqMsg.length + 20 = 1 + wireLen := by
    simp only [bs5a, List.length_append, List.length_singleton, hvpq]; omega
  ir_sep_apply (vecU8CapOwn_open_copy (ab 0 + 212#64) serPtr cap pqMsg.length bs5a (by omega))
  ir_pure_left _
  ir_steps
  ir_branch hgrow32
  · exfalso
    rw [smNew_append_bytes_check cap bs5a.length pqMsg.length hcap63 (by omega)] at hgrow32
    cases hgrow32
  ir_blk wrongSenderNew_ir_33
  ir_branch hpqz33
  · exfalso; rw [smNew_ofNat_ne_zero pqMsg.length (by omega) hpqNz] at hpqz33; cases hpqz33
  ir_blk wrongSenderNew_ir_34
  ir_sep_rw [show ptsToUninit (serPtr + BitVec.ofNat 64 bs5a.length) pqMsg.length =
    ptsToUninit (serPtr + BitVec.ofNat 64 bs5a.length) (BitVec.ofNat 64 pqMsg.length).toNat by
    rw [hpq_toNat]]
  ir_call (memcpyUninitSpec .full pqMsg) with _mc5
  swap; · exact ⟨by rw [hpq_toNat], by rw [hpq_toNat]; bv_omega, by rw [hpq_toNat]; exact hpqTmpBd⟩
  ir_pure_left _
  ir_steps
  set bs5 := bs5a ++ pqMsg
  have hbs5_len : bs5.length = bs5a.length + pqMsg.length := List.length_append ..
  rw [show BitVec.ofNat 64 bs5a.length + BitVec.ofNat 64 pqMsg.length =
    BitVec.ofNat 64 (bs5a.length + pqMsg.length) by bv_omega]
  ir_sep_apply (vecU8CapOwn_close_copy (ab 0 + 212#64) serPtr cap bs5a pqMsg
    hv212 (by omega) hcapPos hcap63 hserNe hserBd)
  rw [hbs5_len.symm]
  have hbs5_eq : bs5 = bs4 ++ encodeBytesField 5 pqMsg := by
    dsimp only [bs5, bs5a]
    rw [encodeBytesField_eq_spqr (tag := 5) (tagByte := 0x2a#8) (by decide)]
    simp only [List.append_assoc]
  -- B35 → B39: field 6 addresses (18B)
  ir_blk wrongSenderNew_ir_35
  ir_branch ha35
  · exfalso; revert ha35; decide
  ir_sep_apply (vecU8CapOwn_open_push1 (ab 0 + 212#64) serPtr cap bs5 (by omega))
  ir_pure_left _
  ir_blk wrongSenderNew_ir_36
  ir_branch hb36
  · exfalso; rw [smNew_sub_ne_zero cap bs5.length hcap63 (by omega)] at hb36; cases hb36
  ir_blk wrongSenderNew_ir_37
  rw [show BitVec.ofNat 64 bs5.length + 1#64 = BitVec.ofNat 64 (bs5.length + 1) by bv_omega]
  ir_sep_apply (vecU8CapOwn_close_push1 (ab 0 + 212#64) serPtr cap bs5 0x32#8
    hv212 (by omega) hcap63 hserNe hserBd)
  ir_call (prostEncodeVarintCapSpec 18#64 (ab 0 + 212#64) serPtr cap
    (bs5 ++ [0x32#8])) with _ev6
  swap; · exact ⟨rfl, rfl, by simp [smNew_encVar18_len]; omega⟩
  set bs6a := bs5 ++ [0x32#8] ++ encodeVarint 18#64
  have hbs6a_len : bs6a.length + 18 = 1 + wireLen := by
    simp [bs6a, smNew_encVar18_len]; omega
  ir_sep_apply (vecU8CapOwn_open_copy (ab 0 + 212#64) serPtr cap 18 bs6a (by omega))
  ir_pure_left _
  ir_steps
  ir_branch hgrow37
  · exfalso
    rw [smNew_sub_ge_check cap bs6a.length 17 hcap63 (by decide) (by omega)] at hgrow37
    simp at hgrow37
  ir_blk wrongSenderNew_ir_38
  ir_alloca_split (serPtr + BitVec.ofNat 64 bs6a.length), [16, 2]
  ir_sep_rw [smNew_ptsTo_split18_Q_H addrBufPtr .full recip18 hrecip18_len]
  ir_blk wrongSenderNew_ir_39
  ir_sep_rw [← smNew_ptsTo_split18_Q_H addrBufPtr .full recip18 hrecip18_len]
  rw [show BitVec.truncate 16 (BitVec.zeroExtend 32 (word16OfBytesLE recip18 16)) =
    word16OfBytesLE recip18 16 by bv_omega]
  ir_sep_rw [show ptsTo (serPtr + BitVec.ofNat 64 bs6a.length) .full
      (leBytes128 (word128OfBytesLE recip18 0)) =
    ptsToU128 (serPtr + BitVec.ofNat 64 bs6a.length) .full
      (word128OfBytesLE recip18 0) from rfl]
  ir_sep_rw [← smNew_ptsTo_split18_Q_H (serPtr + BitVec.ofNat 64 bs6a.length)
    .full recip18 hrecip18_len]
  ir_sep_rw [show (ptsTo serPtr .full bs6a ∗
      ptsTo (serPtr + BitVec.ofNat 64 bs6a.length) .full recip18) =
      ptsTo serPtr .full (bs6a ++ recip18) by rw [← ptsTo_append (by omega)]]
  set content := bs6a ++ recip18
  have hcontent_eq : content = serializeContent protoSignalCodec ver srk counter
      prevCounter ct pqMsg (some recip18) := by
    have h6 : content = bs5 ++ encodeBytesField 6 recip18 := by
      dsimp only [content, bs6a]
      rw [encodeBytesField_eq_spqr (tag := 6) (tagByte := 0x32#8) (by decide), hrecip18_len]
      simp only [List.append_assoc]
    rw [h6, hbs5_eq, hbs4_eq, hbs3_eq, hbs2_eq, hbs1_eq]
    unfold serializeContent protoSignalCodec CryptoVerification.LibsignalProtoCodec.encode
    simp only [hpqEmpty, Bool.false_eq_true, ↓reduceIte, List.cons_append,
      List.nil_append, List.append_assoc]
  have hclen : content.length = 1 + wireLen := by
    simp only [content, List.length_append, hrecip18_len]; omega
  rw [show bs6a.length + 18 = content.length by omega,
    show BitVec.ofNat 64 bs6a.length + (18 : BitVec 64) = BitVec.ofNat 64 content.length by
      rw [show (18 : BitVec 64) = BitVec.ofNat 64 18 from rfl, ← BitVec.ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by omega),
    show BitVec.ofNat 64 bs6a.length + 18#64 = BitVec.ofNat 64 content.length by
      rw [show (18#64 : BitVec 64) = BitVec.ofNat 64 18 from rfl, ← BitVec.ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by omega)]
  exact IRReaches.conseq (by sep_cancel) (hcont content hcontent_eq hclen)

set_option maxRecDepth 20000 in
theorem wrong_sender_signal_message_new_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (m : MallocngIface onExit pl)
    (macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr
      remoteIkPtr pqMsgPtr sretPtr : BitVec 64)
    (dqMac dqSrk dqCt dqLik dqRik dqPq dqL dqR : Dfrac)
    (lName rName : List (BitVec 8)) (lDev rDev : BitVec 32)
    (ver : BitVec 8) (macKey : BitVec 256)
    (serializedAddrs : Option (List (BitVec 8)))
    (srk : PublicKey) (counter prevCounter : BitVec 32)
    (ct pqMsg : List (BitVec 8)) (localIk remoteIk : IdentityKey)
    (physAvail slotsAvail : Nat)
    (hlocalNz : localAddrOptPtr ≠ 0#64)
    (hserEq : serializedAddrs =
      serializeProtocolAddresses uuidTryParse lName lDev rName rDev)
    (haddrSome : serializedAddrs.isSome = true)
    (hctNz : ct.length ≠ 0) (hpqNz : pqMsg.length ≠ 0)
    (hcode : ctx ⊢ CodeAtomLoaded wrongSenderNewAtom pl)
    (hnoVen : ∀ off, pl.veneerAt wrongSenderNewAtom.id off = none)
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
    (hsidParse : ∀ sretPtr strPtr dqStr str,
      AbiCallOk onExit (pl.symAddr serviceIdParseSym) ctx
        (serviceIdParseSpec sretPtr strPtr dqStr str))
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
    AbiCallOk onExit (pl.atomAddr wrongSenderNewAtom.id) ctx
      (signalMessageNewCallSpecOf (wrongSenderSmNew F) m.Heap m.Block
        macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr
        ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr
        dqMac dqSrk dqCt dqLik dqRik dqPq
        ver macKey
        (ProtocolAddressOwn m.Block localAddrOptPtr dqL lName lDev ∗
          ProtocolAddressOwn m.Block remoteAddrPtr dqR rName rDev)
        serializedAddrs srk counter prevCounter ct pqMsg
        localIk remoteIk physAvail slotsAvail
        (signalMessageNewPhysNeed ct.length pqMsg.length)
        smNewSlotsNeed (smNewStackNeed m)) := by
  let addrOwn := ProtocolAddressOwn m.Block localAddrOptPtr dqL lName lDev ∗
    ProtocolAddressOwn m.Block remoteAddrPtr dqR rName rDev
  let smPair := wrongSenderSmNew F ver macKey serializedAddrs srk counter
    prevCounter ct localIk remoteIk pqMsg
  refine smNew_lift_mod4_ok m wrongSenderNewAtom wrongSenderNewMachCFG
    wrongSenderNewHints wrongSenderNewIR (wsCallees F m) (wrongSenderSmNew F)
    macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr
    remoteIkPtr pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey
    addrOwn serializedAddrs srk counter prevCounter ct pqMsg localIk remoteIk
    physAvail slotsAvail 400 4 300 (wrongSenderNewHints.blockIns[0]'(by decide))
    hcode wrongSenderNew_decompiled wrongSenderNew_all64 rfl rfl rfl rfl rfl
    rfl rfl rfl (by unfold smNewStackNeed; omega) (by decide) (by decide) rfl
    (fun _ => rfl) (by decide)
    (ws_callees_ok F m hnoVen halloc hdealloc hshim hpkSer hsidParse hmemcpy
      hencVar hmacOk hencLen)
    (fun _ _ h => h) ?_
  intro ab args ⟨habMod4, habVa⟩
  dsimp only [smNewIRSpec]
  have hab0_bd : (ab 0).toNat + 300 ≤ 2 ^ 64 := by
    dsimp [Arm64.USER_VA_LIMIT] at habVa; omega
  rw [show VDec.IR.allocasUninit ab wrongSenderNewIR.allocas 0 =
    ptsToUninit (ab 0) 300 ∗ emp from rfl]
  ir_exists w6; ir_exists w7
  ir_pure_left ⟨hargs, hw6, hw7, hmacNw, hctNw, hpqNw, hsretAl, hsret120,
    hlenMax, hphys, hslots⟩
  subst hargs
  have hmax63 : MAX_MALLOC_REQ < 2 ^ 58 := by decide
  have hctMax : ct.length ≤ MAX_MALLOC_REQ := by omega
  have hpqMax : pqMsg.length ≤ MAX_MALLOC_REQ := by omega
  have hparse_both : ∃ sSid rSid,
      serviceIdParse uuidTryParse lName = some sSid ∧
      serviceIdParse uuidTryParse rName = some rSid ∧
      serializedAddrs =
        some (addrBytes sSid (lDev.truncate 8) ++
          addrBytes rSid (rDev.truncate 8)) := by
    rw [hserEq] at haddrSome ⊢
    unfold serializeProtocolAddresses at haddrSome ⊢
    cases hs : serviceIdParse uuidTryParse lName with
    | none => simp [hs] at haddrSome
    | some sSid =>
      cases hr : serviceIdParse uuidTryParse rName with
      | none => simp [hs, hr] at haddrSome
      | some rSid => exact ⟨sSid, rSid, rfl, rfl, rfl⟩
  obtain ⟨sSid, rSid, _hsParse, hrParse, hserSome⟩ := hparse_both
  set recip18 := addrBytes rSid (rDev.truncate 8)
  have hrecip18_len : recip18.length = 18 := by
    dsimp only [recip18, addrBytes]; simp [rSid.2.toList_length]
  have hdrop18 : serializedAddrs.map (·.drop 18) = some recip18 := by
    rw [hserSome]; dsimp only [Option.map]
    refine congrArg some ?_
    have hs18 : (addrBytes sSid (lDev.truncate 8)).length = 18 := by
      dsimp only [addrBytes]; simp [sSid.2.toList_length]
    rw [List.drop_append, ← hs18]; simp
  have hpackAddr :
      (ProtocolAddressOwn m.Block localAddrOptPtr dqL lName lDev ∗
        ProtocolAddressOwn m.Block remoteAddrPtr dqR rName rDev) ⊢ addrOwn :=
    Entails.rfl
  ir_sep_rw [show addrOwn =
    (ProtocolAddressOwn m.Block localAddrOptPtr dqL lName lDev ∗
      ProtocolAddressOwn m.Block remoteAddrPtr dqR rName rDev) from rfl]
  ir_sep_rw [show ProtocolAddressOwn m.Block remoteAddrPtr dqR rName rDev =
    (∃ₛ rPad : List (BitVec 8),
      ⌜remoteAddrPtr.toNat + 32 ≤ 2 ^ 64 ∧ rPad.length = 4⌝ ∗
      RustVecU8Own m.Block remoteAddrPtr dqR rName ∗
      ptsToU32 (remoteAddrPtr + 24#64) dqR rDev ∗
      ptsTo (remoteAddrPtr + 28#64) dqR rPad) from rfl]
  ir_exists rPad; ir_pure_left ⟨hrAddrBd, hrPadLen⟩
  ir_sep_rw [show RustVecU8Own m.Block remoteAddrPtr dqR rName =
    (∃ₛ rCap : Nat, ∃ₛ rBufPtr : BitVec 64,
      ⌜remoteAddrPtr.toNat + 24 ≤ 2 ^ 64 ∧ rName.length ≤ rCap ∧
        rCap < 2 ^ 63 ∧ rBufPtr ≠ 0#64 ∧ rBufPtr.toNat + rCap ≤ 2 ^ 64⌝ ∗
      ptsToU64 remoteAddrPtr dqR (BitVec.ofNat 64 rCap) ∗
      ptsToU64 (remoteAddrPtr + 8#64) dqR rBufPtr ∗
      ptsToU64 (remoteAddrPtr + 16#64) dqR (BitVec.ofNat 64 rName.length) ∗
      (if rCap = 0 then emp else
        ptsTo rBufPtr dqR rName ∗
        (if dqR = .full then
          ptsToUninit (rBufPtr + BitVec.ofNat 64 rName.length)
            (rCap - rName.length) ∗ m.Block rBufPtr rCap
         else emp))) from rfl]
  ir_exists rCap; ir_exists rBufPtr
  ir_pure_left ⟨hrVecBd, hrLenLe, hrCap63, hrBufNe, hrBufBd⟩
  have hrLen63 : rName.length < 2 ^ 63 := by omega
  have hrNameNz : rCap ≠ 0 := by
    intro h0; have hrEmpty : rName = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hrEmpty] at hrParse
    have : serviceIdParse uuidTryParse [] = none := by
      simp [serviceIdParse,
        CryptoVerification.LibsignalTripleRatchetRepr.tryParseHyphenated,
        CryptoVerification.LibsignalTripleRatchetRepr.pniPrefix_word,
        CryptoVerification.LibsignalTripleRatchetRepr.hyphenatedLength]
    rw [this] at hrParse; cases hrParse
  simp only [hrNameNz, ↓reduceIte]
  -- B0: save args on stack, branch on localAddrOptPtr == 0
  ir_alloca_split (ab 0), [4, 8, 8, 8, 8, 16, 8, 4, 4, 8, 8, 8, 8, 17, 95,
    24, 16, 48]
  ir_blk wrongSenderNew_ir_0
  ir_undef _u35; ir_steps
  ir_branch hloc0
  · exfalso; exact hlocalNz (by simpa using hloc0)
  -- B1: parse remoteAddr.name via ServiceId::parse_from_service_id_string
  ir_blk wrongSenderNew_ir_1
  ir_call (abiCallSpecSret 2 0
    (serviceIdParseSpec (ab 0 + 100#64) rBufPtr dqR rName))
  swap; · exact ⟨rfl, rfl, rfl, hrLen63, by bv_omega, by omega⟩
  rw [hrParse]
  ir_sep_rw [show ServiceIdOptOwn (ab 0 + 100#64) .full (some rSid) =
    (⌜(ab 0 + 100#64).toNat + 17 ≤ 2 ^ 64⌝ ∗
      ptsTo (ab 0 + 100#64) .full (kindByte rSid.1 :: rSid.2.toList)) from rfl]
  ir_pure_left _hsidBd
  ir_sep_rw [smNew_ptsTo_sid17 (ab 0 + 100#64) .full rSid]
  ir_steps
  have hkindNe2 : ((kindByte rSid.1).zeroExtend 32 == 2#32) = false := by
    cases rSid.1 <;> decide
  ir_branch hsidOk
  swap; · exfalso; rw [hkindNe2] at hsidOk; cases hsidOk
  -- B3: alloc 18B addrBufPtr
  have hbud0 := smNew_budgets_ok ct.length pqMsg.length
    (ct.length + pqMsg.length + 144) physAvail slotsAvail
    (mallocPhysCost 18) (mallocSlotsCost 18) smNew_mallocPhys18_le
    (mallocSlotsCost_le_32 18) (by omega) hphys hslots
  ir_blk wrongSenderNew_ir_3
  ir_call (wsCallees_hasCall_shim F m)
  ir_steps
  ir_call (rdlAllocSpec m.Heap m.Block physAvail slotsAvail m.mallocStackNeed)
    with addrBufPtr
  swap; · exact ⟨by decide, by decide, by decide, by decide, hbud0.paAddr, hbud0.saAddr⟩
  ir_pure_left ⟨habNe, _, _, habBd⟩
  ir_steps
  ir_branch habNull
  · exfalso; exact habNe (by simpa using habNull)
  -- B4: write 18-byte addrBytes rSid (rDev.truncate 8) into addrBufPtr
  ir_sep_rw [show ptsToUninit addrBufPtr (18#64 : BitVec 64).toNat =
    ptsToUninit addrBufPtr 18 from rfl]
  ir_alloca_split addrBufPtr, [1, 16, 1]
  ir_sep_rw [smNew_ptsToU32_lowByte (remoteAddrPtr + 24#64) dqR rDev]
  ir_blk wrongSenderNew_ir_4
  ir_sep_rw [← smNew_ptsToU32_lowByte (remoteAddrPtr + 24#64) dqR rDev]
  have hrepackR :
      (ptsToU64 remoteAddrPtr dqR (BitVec.ofNat 64 rCap) ∗
        ptsToU64 (remoteAddrPtr + 8#64) dqR rBufPtr ∗
        ptsToU64 (remoteAddrPtr + 16#64) dqR (BitVec.ofNat 64 rName.length) ∗
        ptsTo rBufPtr dqR rName ∗
        (if dqR = .full then
          ptsToUninit (rBufPtr + BitVec.ofNat 64 rName.length)
            (rCap - rName.length) ∗ m.Block rBufPtr rCap else emp) ∗
        ptsToU32 (remoteAddrPtr + 24#64) dqR rDev ∗
        ptsTo (remoteAddrPtr + 28#64) dqR rPad) ⊢
      ProtocolAddressOwn m.Block remoteAddrPtr dqR rName rDev := by
    unfold ProtocolAddressOwn
    refine Entails.trans ?_ (sepExists_intro _ rPad)
    refine pure_sepConj_intro_left ⟨hrAddrBd, hrPadLen⟩ ?_
    have hvec : (ptsToU64 remoteAddrPtr dqR (BitVec.ofNat 64 rCap) ∗
        ptsToU64 (remoteAddrPtr + 8#64) dqR rBufPtr ∗
        ptsToU64 (remoteAddrPtr + 16#64) dqR (BitVec.ofNat 64 rName.length) ∗
        ptsTo rBufPtr dqR rName ∗
        (if dqR = .full then
          ptsToUninit (rBufPtr + BitVec.ofNat 64 rName.length)
            (rCap - rName.length) ∗ m.Block rBufPtr rCap else emp)) ⊢
        RustVecU8Own m.Block remoteAddrPtr dqR rName := by
      unfold RustVecU8Own
      refine Entails.trans ?_ (sepExists_intro _ rCap)
      refine Entails.trans ?_ (sepExists_intro _ rBufPtr)
      refine pure_sepConj_intro_left ⟨hrVecBd, hrLenLe, hrCap63, hrBufNe, hrBufBd⟩ ?_
      simp only [hrNameNz, ↓reduceIte]; sep_perm
    sep_rw [hvec]; sep_perm
  ir_sep_apply hrepackR
  ir_sep_apply hpackAddr
  clear hrepackR hpackAddr hrAddrBd hrPadLen hrVecBd hrLenLe hrCap63 hrBufNe hrBufBd hrLen63 hrNameNz hkindNe2 _hsidBd _hsParse hrParse hserSome hserEq haddrSome hlocalNz
  rw [show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32
        (kindByte rSid.1))) = kindByte rSid.1 by cases rSid.1 <;> decide,
      show BitVec.truncate 8 (BitVec.zeroExtend 32 (rDev.truncate 8)) =
        rDev.truncate 8 by bv_omega,
      AtomSep.Pure.word128OfBytesLE_leBytes128]
  ir_sep_rw [show ptsTo (addrBufPtr + 1#64) .full
      (leBytes128 (word128OfBytesLE rSid.2.toList 0)) =
    ptsToU128 (addrBufPtr + 1#64) .full
      (word128OfBytesLE rSid.2.toList 0) from rfl]
  ir_sep_rw [smNew_ptsTo_addr18 addrBufPtr rSid (rDev.truncate 8)]
  ir_sep_apply (show (ptsToU8 (ab 0 + 100#64) .full (kindByte rSid.1) ∗
      ptsToU128 (ab 0 + 100#64 + 1#64) .full
        (word128OfBytesLE rSid.2.toList 0)) ⊢ |==> ptsToUninit (ab 0 + 100#64) 17 by
    rw [← smNew_ptsTo_sid17 (ab 0 + 100#64) .full rSid,
      show (17 : Nat) = (kindByte rSid.1 :: rSid.2.toList).length by
        simp [rSid.2.toList_length]]
    exact ptsTo_uninit_of_full _ _)
  ir_sep_apply (ptsTo_uninit_of_full (ab 0 + 236#64)
    (leBytes128 (word128OfBytesLE rSid.2.toList 0)))
  ir_sep_rw [show (ptsToUninit (ab 0 + 100#64) 17 ∗
      ptsToUninit (ab 0 + 117#64) 95) = ptsToUninit (ab 0 + 100#64) 112 by
    have h := ptsToUninit_add (addr := ab 0 + 100#64) (m := 17) (n := 95) (by decide)
    rw [show (ab 0 + 100#64) + 17#64 = ab 0 + 117#64 by bv_omega] at h; exact h.symm]
  ir_sep_rw [show (ptsToUninit (ab 0 + 236#64) 16 ∗
      ptsToUninit (ab 0 + 252#64) 48) =
      (ptsToUninit (ab 0 + 236#64) 48 ∗ ptsToUninit (ab 0 + 284#64) 16) by
    have ha := ptsToUninit_add (addr := ab 0 + 236#64) (m := 16) (n := 48) (by decide)
    have hb := ptsToUninit_add (addr := ab 0 + 236#64) (m := 48) (n := 16) (by decide)
    rw [show (ab 0 + 236#64) + 16#64 = ab 0 + 252#64 by bv_omega] at ha
    rw [show (ab 0 + 236#64) + 48#64 = ab 0 + 284#64 by bv_omega] at hb
    exact ha.symm.trans hb]
  -- B5: serialize senderRatchetKey
  ir_blk wrongSenderNew_ir_5
  ir_call (publicKeySerializeSpec m srkPtr dqSrk srk
    (physAvail - mallocPhysCost 18) (slotsAvail - mallocSlotsCost 18))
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
  -- B6 → B7: alloc ctTmpPtr & memcpy
  have hct_toNat : (BitVec.ofNat 64 ct.length).toNat = ct.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hpq_toNat : (BitVec.ofNat 64 pqMsg.length).toNat = pqMsg.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  ir_blk wrongSenderNew_ir_6
  ir_call (wsCallees_hasCall_shim F m)
  ir_steps
  ir_call (rdlAllocSpec m.Heap m.Block
    (physAvail - mallocPhysCost 18 - mallocPhysCost 33)
    (slotsAvail - mallocSlotsCost 18 - mallocSlotsCost 33) m.mallocStackNeed)
    with ctTmpPtr
  swap; · exact ⟨by rw [hct_toNat]; omega, by rw [hct_toNat]; exact hctMax,
    by decide, by rw [hct_toNat]; change 1 ≤ ct.length; omega,
    by rw [hct_toNat]; exact hbud0.paCt, by rw [hct_toNat]; exact hbud0.saCt⟩
  simp only [hct_toNat]
  ir_pure_left ⟨hctTmpNe, _, _, hctTmpBd⟩
  ir_steps
  ir_branch hctNull
  · exfalso; exact hctTmpNe (by simpa using hctNull)
  ir_blk wrongSenderNew_ir_7
  ir_sep_rw [show ptsToUninit ctTmpPtr ct.length =
    ptsToUninit ctTmpPtr (BitVec.ofNat 64 ct.length).toNat by rw [hct_toNat]]
  ir_call (memcpyUninitSpec dqCt ct) with _mcCt
  ir_pure_left _
  ir_steps
  ir_branch hpq0
  · exfalso; rw [smNew_ofNat_ne_zero pqMsg.length (by omega) hpqNz] at hpq0; cases hpq0
  -- B8 → B9: alloc pqTmpPtr & memcpy
  ir_blk wrongSenderNew_ir_8
  ir_call (wsCallees_hasCall_shim F m)
  ir_steps
  ir_call (rdlAllocSpec m.Heap m.Block
    (physAvail - mallocPhysCost 18 - mallocPhysCost 33 - mallocPhysCost ct.length)
    (slotsAvail - mallocSlotsCost 18 - mallocSlotsCost 33 - mallocSlotsCost ct.length)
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
  ir_blk wrongSenderNew_ir_9
  ir_sep_rw [show ptsToUninit pqTmpPtr pqMsg.length =
    ptsToUninit pqTmpPtr (BitVec.ofNat 64 pqMsg.length).toNat by rw [hpq_toNat]]
  ir_call (memcpyUninitSpec dqPq pqMsg) with _mcPq
  ir_pure_left _
  ir_steps
  -- B12: build ProtoWireSignalMessageAt at ab 0 + 100
  have hpqEmpty : pqMsg.isEmpty = false := by
    cases pqMsg with | nil => exact absurd rfl hpqNz | cons _ _ => rfl
  let hdr : ProtoWireSignalMessageHdr :=
    { ratchetKey := some ⟨33, rkPtr, 33⟩
      ciphertext := some ⟨ct.length, ctTmpPtr, ct.length⟩
      pqRatchet := some ⟨pqMsg.length, pqTmpPtr, pqMsg.length⟩
      addresses := some ⟨18, addrBufPtr, 18⟩
      counter := some counter, previousCounter := some prevCounter }
  have hwire_le : protoWireSignalMessageEncodedLen hdr ≤ ct.length + pqMsg.length + 135 :=
    smNew_wireLen_le hdr ct.length pqMsg.length rfl rfl
      (by simp [hdr, hpqNz]) (fun s hs => by cases hs; simp)
  set wireLen := protoWireSignalMessageEncodedLen hdr
  set cap := wireLen + 9
  have hcap_le : cap ≤ ct.length + pqMsg.length + 144 := by omega
  have hcap63 : cap < 2 ^ 63 := by omega
  have hbud := smNew_budgets_ok ct.length pqMsg.length cap physAvail slotsAvail
    (mallocPhysCost 18) (mallocSlotsCost 18) smNew_mallocPhys18_le
    (mallocSlotsCost_le_32 18) (by omega) hphys hslots
  clear hbud0
  have hcontent_len : (serializeContent protoSignalCodec ver srk counter
      prevCounter ct pqMsg (some recip18)).length = 1 + wireLen := by
    simpa [hdr, hpqEmpty] using smNew_content_len_eq ver srk counter prevCounter
      ct pqMsg (some recip18) 18 rkPtr ctTmpPtr pqTmpPtr addrBufPtr
      (fun _ h => by cases h; exact hrecip18_len)
  have hvc := spqrProto_encodeVarint_length (counter.zeroExtend 64)
  have hvpc := spqrProto_encodeVarint_length (prevCounter.zeroExtend 64)
  have hvct := spqrProto_encodeVarint_length (BitVec.ofNat 64 ct.length)
  have hvpq := spqrProto_encodeVarint_length (BitVec.ofNat 64 pqMsg.length)
  have hwire_eq : wireLen = 35 + (1 + varintLen (counter.zeroExtend 64)) +
      (1 + varintLen (prevCounter.zeroExtend 64)) +
      (1 + varintLen (BitVec.ofNat 64 ct.length) + ct.length) +
      (1 + varintLen (BitVec.ofNat 64 pqMsg.length) + pqMsg.length) + 20 := by
    unfold wireLen protoWireSignalMessageEncodedLen
    dsimp only [hdr, Option.map, optBytesFieldLen, optU32FieldLen]
    have : varintLen 33#64 = 1 := by decide
    have : varintLen 18#64 = 1 := by decide
    omega
  ir_alloca_split (ab 0 + 100#64), [16, 16, 16, 16, 16, 16, 8, 8]
  ir_blk wrongSenderNew_ir_12
  rw [hw6, hw7, show BitVec.zeroExtend 64 18#32 = 18#64 from rfl,
    show BitVec.zeroExtend 64 1#32 = 1#64 from rfl,
    show BitVec.truncate 32 (BitVec.zeroExtend 64 counter) = counter by bv_omega,
    show BitVec.truncate 32 (BitVec.zeroExtend 64 prevCounter) = prevCounter by bv_omega]
  have hhdr_at : (ptsToU64 (ab 0 + 100#64) .full 33#64 ∗
      ptsToU64 (ab 0 + 108#64) .full rkPtr ∗ ptsToU64 (ab 0 + 116#64) .full 33#64 ∗
      ptsToU64 (ab 0 + 124#64) .full (BitVec.ofNat 64 ct.length) ∗
      ptsToU64 (ab 0 + 132#64) .full ctTmpPtr ∗
      ptsToU64 (ab 0 + 140#64) .full (BitVec.ofNat 64 ct.length) ∗
      ptsToU64 (ab 0 + 148#64) .full (BitVec.ofNat 64 pqMsg.length) ∗
      ptsToU64 (ab 0 + 156#64) .full pqTmpPtr ∗
      ptsToU64 (ab 0 + 164#64) .full (BitVec.ofNat 64 pqMsg.length) ∗
      ptsToU64 (ab 0 + 172#64) .full 18#64 ∗
      ptsToU64 (ab 0 + 180#64) .full addrBufPtr ∗
      ptsToU64 (ab 0 + 188#64) .full 18#64 ∗
      ptsToU64 (ab 0 + 196#64) .full (1#64 ||| (counter.zeroExtend 64 <<< 32)) ∗
      ptsToU64 (ab 0 + 204#64) .full (1#64 ||| (prevCounter.zeroExtend 64 <<< 32))) ⊢
      ProtoWireSignalMessageAt (ab 0 + 100#64) .full hdr := by
    unfold ProtoWireSignalMessageAt
    refine pure_sepConj_intro_left (by bv_omega) ?_
    have h1 := smNew_pack_optSlot_some (ab 0 + 100#64) rkPtr 33 (by bv_omega) (by decide)
    have h2 := smNew_pack_optSlot_some (ab 0 + 100#64 + 0x18#64) ctTmpPtr ct.length
      (by bv_omega) (by omega)
    have h3 := smNew_pack_optSlot_some (ab 0 + 100#64 + 0x30#64) pqTmpPtr pqMsg.length
      (by bv_omega) (by omega)
    have h4 := smNew_pack_optSlot_some (ab 0 + 100#64 + 0x48#64) addrBufPtr 18
      (by bv_omega) (by decide)
    have h5 := smNew_pack_optU32 (ab 0 + 100#64 + 0x60#64) counter (by bv_omega)
    have h6 := smNew_pack_optU32 (ab 0 + 100#64 + 0x68#64) prevCounter (by bv_omega)
    simp only [BitVec.add_assoc, BitVec.reduceAdd, hdr] at h1 h2 h3 h4 h5 h6 ⊢
    sep_rw [h1, h2, h3, h4, h5, h6]; sep_perm
  ir_sep_apply hhdr_at
  ir_call (wireSignalMessageEncodedLenSpec (ab 0 + 100#64) .full hdr) with encLen1
  swap; · exact ⟨rfl, by omega⟩
  ir_pure_left henc1; subst henc1
  ir_steps
  ir_branch hov1
  · exfalso; rw [smNew_addPState_c_false wireLen (by omega)] at hov1; cases hov1
  -- B13 → B14 → B17: cap = wireLen + 9, alloc serPtr
  ir_blk wrongSenderNew_ir_13
  ir_branch hov2
  · exfalso
    rw [smNew_subPState_add9_c_true wireLen (by omega)] at hov2; cases hov2
  ir_blk wrongSenderNew_ir_14
  have hcap_eq : BitVec.ofNat 64 wireLen + 9#64 = BitVec.ofNat 64 cap := by
    rw [show (9#64 : BitVec 64) = BitVec.ofNat 64 9 from rfl, ← BitVec.ofNat_add]
  rw [hcap_eq]
  ir_branch hneg
  swap; · exfalso; rw [smNew_ofNat64_getLsbD63_false hcap63] at hneg; simp at hneg
  have hcap_toNat : (BitVec.ofNat 64 cap).toNat = cap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  ir_blk wrongSenderNew_ir_17
  ir_call (wsCallees_hasCall_shim F m)
  ir_steps
  ir_call (rdlAllocSpec m.Heap m.Block
    (physAvail - mallocPhysCost 18 - mallocPhysCost 33 -
      mallocPhysCost ct.length - mallocPhysCost pqMsg.length)
    (slotsAvail - mallocSlotsCost 18 - mallocSlotsCost 33 -
      mallocSlotsCost ct.length - mallocSlotsCost pqMsg.length)
    m.mallocStackNeed) with serPtr
  swap; · exact ⟨by rw [hcap_toNat]; omega, by rw [hcap_toNat]; omega,
    by decide, by rw [hcap_toNat]; change 1 ≤ cap; omega,
    by rw [hcap_toNat]; simpa [smNewPaD, smNewPaC, smNewPaB, hctNz, hpqNz] using hbud.paCap,
    by rw [hcap_toNat]; simpa [smNewSaD, smNewSaC, smNewSaB, hctNz, hpqNz] using hbud.saCap⟩
  simp only [hcap_toNat]
  ir_pure_left ⟨hserNe, _, _, hserBd⟩
  ir_steps
  ir_branch hserNull
  · exfalso; exact hserNe (by simpa using hserNull)
  -- B18: init VecU8CapOwn at ab 0 + 212
  ir_alloca_split (ab 0 + 212#64), [16, 8]
  have hser_sp1 := ptsToUninit_add (addr := serPtr) (m := 1) (n := cap - 1) (by omega)
  rw [show 1 + (cap - 1) = cap by omega] at hser_sp1
  ir_sep_rw [hser_sp1]
  ir_blk wrongSenderNew_ir_18
  ir_call (wireSignalMessageEncodedLenSpec (ab 0 + 100#64) .full hdr) with encLen2
  swap; · exact ⟨rfl, by omega⟩
  ir_pure_left henc2; subst henc2
  ir_steps
  ir_branch hmax18
  · exfalso; rw [smNew_subPState_hi_false wireLen (by omega)] at hmax18; cases hmax18
  rw [smNew_ver_trunc32_zext64, smNew_versionByte_eq]
  have hv212 : (ab 0 + 212#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
  have hcapPos : 0 < cap := by omega
  ir_sep_apply (smNew_init_vec0 (ab 0 + 212#64) serPtr cap ver hv212
    (by omega) hcap63 hserNe hserBd)
  let frameP : SepProp :=
    ProtoWireSignalMessageAt (ab 0 + 100#64) .full hdr ∗
    ptsToU32 (ab 0 + 64#64) .full (ver.zeroExtend 32) ∗
    m.Block serPtr cap ∗
    m.Heap (physAvail - mallocPhysCost 18 - mallocPhysCost 33 -
      mallocPhysCost ct.length - mallocPhysCost pqMsg.length - mallocPhysCost cap)
      (slotsAvail - mallocSlotsCost 18 - mallocSlotsCost 33 -
      mallocSlotsCost ct.length - mallocSlotsCost pqMsg.length - mallocSlotsCost cap) ∗
    ptsTo pqMsgPtr dqPq pqMsg ∗ ptsToU64 (ab 0 + 68#64) .full pqMsgPtr ∗
    m.Block pqTmpPtr pqMsg.length ∗ ptsTo ctPtr dqCt ct ∗
    ptsToU64 (ab 0 + 76#64) .full ctPtr ∗ m.Block ctTmpPtr ct.length ∗
    m.Block rkPtr 33 ∗ PublicKeyAt srkPtr dqSrk srk ∗
    ptsToU64 (ab 0 + 4#64) .full srkPtr ∗ ptsToU64 (ab 0 + 28#64) .full 32#64 ∗
    ptsToUninit (ab 0 + 236#64) 48 ∗ ptsToUninit (ab 0 + 284#64) 16 ∗
    addrOwn ∗ m.Block addrBufPtr 18 ∗
    ptsToU64 (ab 0 + 36#64) .full localIkPtr ∗
    ptsToU64 (ab 0 + 36#64 + 8#64) .full remoteIkPtr ∗
    ptsToU64 (ab 0 + 52#64) .full macKeyPtr ∗ ptsToUninit sretPtr 120 ∗
    ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗
    IdentityKeyAt localIkPtr dqLik localIk ∗ IdentityKeyAt remoteIkPtr dqRik remoteIk
  refine IRReaches.conseq (by dsimp only [frameP]; sep_cancel)
    (ws_b19_to_b41 F m ab sretPtr addrBufPtr rkPtr ctTmpPtr pqTmpPtr serPtr
      ver srk counter prevCounter ct pqMsg recip18 wireLen cap frameP _ _ hab0_bd
      hctNz hpqNz hrecip18_len rfl hcap63 hserNe hserBd hrkBd hctTmpBd hpqTmpBd
      hwire_eq fun content hcontent_eq hclen => IRReaches.conseq (by dsimp only [frameP]; sep_cancel)
        (ws_b41_to_ret F m ab macKeyPtr srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr
          sretPtr addrBufPtr rkPtr ctTmpPtr pqTmpPtr serPtr dqMac dqSrk dqCt dqLik
          dqRik dqPq ver macKey addrOwn serializedAddrs recip18 srk counter
          prevCounter ct pqMsg content localIk remoteIk physAvail slotsAvail cap hdr
          _ hab0_bd hmacNw hctNw hpqNw hsret120 hctNz hpqNz hctMax hpqMax hmax63
          hcap63 (by omega) (by omega) habNe habBd hrecip18_len hdrop18 hserNe
          hserBd hpqTmpNe hctTmpNe hrkNe rfl rfl hcontent_eq hbud))

end BugInjection.Proofs.Computational.Tier1a.WrongSenderNew
